/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Algebra.Star.StarPolynomial
public import TauCeti.Analysis.CStarAlgebra.Completion

import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# C⋆-seminorms, enveloping C⋆-completions, and spectral contractivity

C⋆-seminorms on (possibly non-unital) complex ⋆-algebras, automatic involution invariance, null
⋆-ideals, unital dichotomy, bounded suprema, separated uniform C⋆-completions, universal
enveloping C⋆-algebras, spectral domination, and automatic contractivity on Banach ⋆-algebras.

## Main declarations

* `CStarSeminorm`, `CStarSeminorm.map_star`, `CStarSeminorm.kerSubmodule`,
  `CStarSeminorm.kerTwoSidedIdeal`, `CStarSeminorm.comp`, `CStarSeminorm.ofStarHom`,
  `CStarSeminorm.instSupSet`: C⋆-seminorms, automatic involution isometry, null ideals, suprema.
* `CStarSeminorm.WithSeminorm`, `CStarSeminorm.Completion`, `CStarSeminorm.toCompletion`,
  `CStarSeminorm.toCompletionAlgHom`, `CStarSeminorm.liftNonUnital`, `CStarSeminorm.lift`:
  separated C⋆-completion and universal lifting.
* `StarAlgebra.IsCStarBounded`, `StarAlgebra.envelopingSeminorm`,
  `StarAlgebra.EnvelopingCStarAlgebra`, `StarAlgebra.toEnvelopingNonUnital`,
  `StarAlgebra.toEnveloping`, `StarAlgebra.envelopingNonUnitalLiftEquiv`,
  `StarAlgebra.envelopingLiftEquiv`: enveloping C⋆-seminorm and universal enveloping C⋆-algebra.
* `StarAlgebra.nnnorm_starHom_sq_le_spectralRadius_star_mul_self`,
  `CStarSeminorm.ofReal_sq_le_spectralRadius_star_mul_self`,
  `StarAlgebra.instIsCStarBoundedOfCompleteSpace`, `StarAlgebra.norm_starHom_le_norm`,
  `StarAlgebra.continuous_starHom`, `CStarSeminorm.fstProdSeminorm`,
  `StarAlgebra.not_isCStarBounded_starPolynomial_unit`: spectral bounds, Banach contractivity, and
  nontrivial witnesses.
-/

@[expose] public section
open scoped ENNReal NNReal
/-- A C⋆-seminorm on a (possibly non-unital) complex ⋆-algebra `A` is a `ℂ`-seminorm `p : A → ℝ`
satisfying submultiplicativity `p (a * b) ≤ p a * p b` and Gelfand–Naimark's quadratic identity
`p (star a * a) = p a * p a`. Involution invariance `p (star a) = p a` holds automatically. -/
structure CStarSeminorm (A : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A] extends
    Seminorm ℂ A where
  /-- Submultiplicativity `p (a * b) ≤ p a * p b`. -/
  mul_le' : ∀ a b : A, toSeminorm (a * b) ≤ toSeminorm a * toSeminorm b
  /-- The C⋆-identity `p (star a * a) = p a * p a`. -/
  cstar_eq' : ∀ a : A, toSeminorm (star a * a) = toSeminorm a * toSeminorm a
namespace CStarSeminorm
section Basic
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
/-- Coercion of a `CStarSeminorm` to a real-valued function on `A`. -/
instance instFunLike : FunLike (CStarSeminorm A) A ℝ where
  coe p := p.toSeminorm
  coe_injective p q h := by cases p; cases q; congr 1; exact DFunLike.coe_injective h

/-- Every `CStarSeminorm A` is a `ℂ`-seminorm on `A`. -/
instance instSeminormClass : SeminormClass (CStarSeminorm A) ℂ A where
  map_zero p := map_zero p.toSeminorm
  map_add_le_add p := map_add_le_add p.toSeminorm
  map_neg_eq_map p := map_neg_eq_map p.toSeminorm
  map_smul_eq_mul p := map_smul_eq_mul p.toSeminorm

/-- Evaluating the underlying `Seminorm ℂ A` agrees with evaluating the `CStarSeminorm`. -/
@[simp, grind =] theorem toSeminorm_apply (p : CStarSeminorm A) (a : A) :
    p.toSeminorm a = p a := rfl

/-- The coercion of `p.toSeminorm` to `A → ℝ` equals the coercion of `p`. -/
theorem coe_toSeminorm (p : CStarSeminorm A) : (p.toSeminorm : A → ℝ) = p := rfl

/-- Two C⋆-seminorms are equal if and only if they agree on every element of `A`. -/
@[ext] theorem ext {p q : CStarSeminorm A} (h : ∀ a : A, p a = q a) : p = q := DFunLike.ext p q h

/-- Evaluation of a `CStarSeminorm` constructed directly from its fields. -/
@[simp, grind =] theorem mk_apply (p : Seminorm ℂ A) (hmul : ∀ a b : A, p (a * b) ≤ p a * p b)
    (hcstar : ∀ a : A, p (star a * a) = p a * p a) (a : A) :
    ({ toSeminorm := p, mul_le' := hmul, cstar_eq' := hcstar } : CStarSeminorm A) a = p a := rfl

/-- Every C⋆-seminorm takes nonnegative real values. -/
protected theorem apply_nonneg (p : CStarSeminorm A) (a : A) : 0 ≤ p a :=
  NonnegHomClass.apply_nonneg p a

/-- Every C⋆-seminorm vanishes at `0`. -/
protected theorem map_zero (p : CStarSeminorm A) : p 0 = 0 := ZeroHomClass.map_zero p

/-- Triangle inequality `p (a + b) ≤ p a + p b` for a C⋆-seminorm. -/
protected theorem map_add_le_add (p : CStarSeminorm A) (a b : A) : p (a + b) ≤ p a + p b :=
  SubadditiveHomClass.map_add_le_add p a b

/-- Complex homogeneity `p (c • a) = ‖c‖ * p a` of a C⋆-seminorm. -/
protected theorem map_smul_eq_mul (p : CStarSeminorm A) (c : ℂ) (a : A) :
    p (c • a) = ‖c‖ * p a := SeminormClass.map_smul_eq_mul p c a

/-- Evenness `p (-a) = p a` of a C⋆-seminorm. -/
protected theorem map_neg_eq_map (p : CStarSeminorm A) (a : A) : p (-a) = p a :=
  AddGroupSeminormClass.map_neg_eq_map p a

/-- Subadditivity of a C⋆-seminorm on differences: `p (a - b) ≤ p a + p b`. -/
protected theorem map_sub_le_add (p : CStarSeminorm A) (a b : A) : p (a - b) ≤ p a + p b :=
  _root_.map_sub_le_add p a b

/-- Submultiplicativity `p (a * b) ≤ p a * p b` of a C⋆-seminorm. -/
theorem map_mul_le_mul (p : CStarSeminorm A) (a b : A) : p (a * b) ≤ p a * p b := p.mul_le' a b

/-- The Gelfand–Naimark C⋆-identity `p (star a * a) = p a * p a`. -/
@[simp, grind =] theorem map_star_mul_self (p : CStarSeminorm A) (a : A) :
    p (star a * a) = p a * p a := p.cstar_eq' a

private lemma le_map_star (p : CStarSeminorm A) (a : A) : p a ≤ p (star a) := by
  have h : p a * p a ≤ p (star a) * p a :=
    (p.map_star_mul_self a).symm.trans_le (p.map_mul_le_mul (star a) a)
  rcases eq_or_lt_of_le (p.apply_nonneg a) with ha | ha
  · exact ha ▸ p.apply_nonneg (star a)
  · exact le_of_mul_le_mul_right h ha

/-- **Automatic involution isometry**: every C⋆-seminorm satisfies `p (star a) = p a` purely from
submultiplicativity and `p (star a * a) = p a * p a`. -/
@[simp, grind =] theorem map_star (p : CStarSeminorm A) (a : A) : p (star a) = p a :=
  le_antisymm (by simpa only [star_star] using p.le_map_star (star a)) (p.le_map_star a)

/-- Dual C⋆-identity `p (a * star a) = p a * p a`. -/
@[simp, grind =] theorem map_mul_star_self (p : CStarSeminorm A) (a : A) :
    p (a * star a) = p a * p a := by
  simpa only [star_star, p.map_star] using p.map_star_mul_self (star a)

/-- The null space `ker p = {a : A | p a = 0}` of a C⋆-seminorm as a `ℂ`-linear submodule. -/
def kerSubmodule (p : CStarSeminorm A) : Submodule ℂ A where
  carrier := {a : A | p a = 0}
  zero_mem' := p.map_zero
  add_mem' {a b} ha hb :=
    le_antisymm ((p.map_add_le_add a b).trans_eq (by rw [ha, hb, add_zero])) (p.apply_nonneg _)
  smul_mem' c {a} ha := by change p (c • a) = 0; rw [p.map_smul_eq_mul, ha, mul_zero]

/-- Underlying set of the null submodule `p.kerSubmodule`. -/
theorem kerSubmodule_def (p : CStarSeminorm A) : (p.kerSubmodule : Set A) = {a : A | p a = 0} := rfl

/-- Membership characterization of `p.kerSubmodule`. -/
@[simp, grind =] theorem mem_kerSubmodule_iff {p : CStarSeminorm A} {a : A} :
    a ∈ p.kerSubmodule ↔ p a = 0 := Iff.rfl

/-- Left ideal absorption of `p.kerSubmodule`. -/
theorem mul_mem_kerSubmodule_left {p : CStarSeminorm A} (a : A) {b : A}
    (hb : b ∈ p.kerSubmodule) : a * b ∈ p.kerSubmodule :=
  le_antisymm ((p.map_mul_le_mul a b).trans_eq (by rw [mem_kerSubmodule_iff.mp hb, mul_zero]))
    (p.apply_nonneg _)

/-- Right ideal absorption of `p.kerSubmodule`. -/
theorem mul_mem_kerSubmodule_right {p : CStarSeminorm A} {a : A}
    (ha : a ∈ p.kerSubmodule) (b : A) : a * b ∈ p.kerSubmodule :=
  le_antisymm ((p.map_mul_le_mul a b).trans_eq (by rw [mem_kerSubmodule_iff.mp ha, zero_mul]))
    (p.apply_nonneg _)

/-- Involution closure of `p.kerSubmodule`. -/
theorem star_mem_kerSubmodule {p : CStarSeminorm A} {a : A} (ha : a ∈ p.kerSubmodule) :
    star a ∈ p.kerSubmodule := by rw [mem_kerSubmodule_iff, p.map_star]; exact ha

/-- Involution invariance of membership in `p.kerSubmodule`. -/
@[grind =] theorem star_mem_kerSubmodule_iff {p : CStarSeminorm A} {a : A} :
    star a ∈ p.kerSubmodule ↔ a ∈ p.kerSubmodule := by
  rw [mem_kerSubmodule_iff, mem_kerSubmodule_iff, p.map_star]

/-- The null space `ker p = {a : A | p a = 0}` bundled as a two-sided ideal of `A`. -/
def kerTwoSidedIdeal (p : CStarSeminorm A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a : A | p a = 0} p.kerSubmodule.zero_mem
    (fun ha hb ↦ p.kerSubmodule.add_mem ha hb) (fun ha ↦ p.kerSubmodule.neg_mem ha)
    (fun {a _} hb ↦ p.mul_mem_kerSubmodule_left a hb)
    (fun {_ b} ha ↦ p.mul_mem_kerSubmodule_right ha b)

/-- Underlying set of the null two-sided ideal `p.kerTwoSidedIdeal`. -/
theorem kerTwoSidedIdeal_def (p : CStarSeminorm A) :
    (p.kerTwoSidedIdeal : Set A) = {a : A | p a = 0} := TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership characterization of `p.kerTwoSidedIdeal`. -/
@[simp, grind =] theorem mem_kerTwoSidedIdeal_iff {p : CStarSeminorm A} {a : A} :
    a ∈ p.kerTwoSidedIdeal ↔ p a = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

/-- Involution invariance of membership in `p.kerTwoSidedIdeal`. -/
@[grind =] theorem star_mem_kerTwoSidedIdeal_iff {p : CStarSeminorm A} {a : A} :
    star a ∈ p.kerTwoSidedIdeal ↔ a ∈ p.kerTwoSidedIdeal := by
  rw [mem_kerTwoSidedIdeal_iff, mem_kerTwoSidedIdeal_iff, p.map_star]

/-- The identically zero C⋆-seminorm on `A`. -/
noncomputable instance instZero : Zero (CStarSeminorm A) where
  zero := { toSeminorm := 0, mul_le' := fun _ _ ↦ by simp, cstar_eq' := fun _ ↦ by simp }

/-- `CStarSeminorm A` is inhabited by `0`. -/
noncomputable instance instInhabited : Inhabited (CStarSeminorm A) := ⟨0⟩

/-- Pointwise evaluation of the zero C⋆-seminorm. -/
@[simp, grind =] theorem zero_apply (a : A) : (0 : CStarSeminorm A) a = 0 := rfl

/-- The underlying `Seminorm ℂ A` of the zero C⋆-seminorm is `0`. -/
@[simp] theorem toSeminorm_zero : (0 : CStarSeminorm A).toSeminorm = 0 := rfl

/-- A C⋆-seminorm equals `0` iff it vanishes at every element of `A`. -/
theorem eq_zero_iff {p : CStarSeminorm A} : p = 0 ↔ ∀ a : A, p a = 0 :=
  ⟨fun h a ↦ by simp [h], fun h ↦ ext h⟩

/-- Pointwise partial order `p ≤ q ↔ ∀ a, p a ≤ q a` on `CStarSeminorm A`. -/
instance instPartialOrder : PartialOrder (CStarSeminorm A) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective

/-- Characterization of the pointwise order `p ≤ q` on `CStarSeminorm A`. -/
theorem le_def {p q : CStarSeminorm A} : p ≤ q ↔ ∀ a : A, p a ≤ q a := Iff.rfl

/-- Characterization of the strict pointwise order `p < q` on `CStarSeminorm A`. -/
theorem lt_def {p q : CStarSeminorm A} : p < q ↔ p ≤ q ∧ ∃ a : A, p a < q a := Pi.lt_def

/-- The zero C⋆-seminorm is the least element of `CStarSeminorm A`. -/
noncomputable instance instOrderBot : OrderBot (CStarSeminorm A) where
  bot := 0
  bot_le p := p.apply_nonneg

/-- The bottom element of `CStarSeminorm A` equals `0`. -/
@[simp, grind =] theorem bot_eq_zero : (⊥ : CStarSeminorm A) = 0 := rfl

/-- Pointwise evaluation of the bottom C⋆-seminorm `⊥`. -/
@[grind =] theorem bot_apply (a : A) : (⊥ : CStarSeminorm A) a = 0 := rfl

/-- Pointwise binary maximum of two C⋆-seminorms. -/
noncomputable instance instMax : Max (CStarSeminorm A) where
  max p q :=
    { toSeminorm := p.toSeminorm ⊔ q.toSeminorm
      mul_le' a b := max_le
        ((p.map_mul_le_mul a b).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
          (p.apply_nonneg b) ((p.apply_nonneg a).trans (le_max_left _ _))))
        ((q.map_mul_le_mul a b).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
          (q.apply_nonneg b) ((p.apply_nonneg a).trans (le_max_left _ _))))
      cstar_eq' a := by
        simp only [Seminorm.sup_apply, toSeminorm_apply, map_star_mul_self]
        rcases le_total (p a) (q a) with hpq | hqp
        · rw [max_eq_right hpq, max_eq_right (mul_self_le_mul_self (p.apply_nonneg a) hpq)]
        · rw [max_eq_left hqp, max_eq_left (mul_self_le_mul_self (q.apply_nonneg a) hqp)] }

/-- Pointwise evaluation of the join `p ⊔ q` of two C⋆-seminorms. -/
@[simp, grind =] theorem sup_apply (p q : CStarSeminorm A) (a : A) :
    (p ⊔ q) a = max (p a) (q a) := rfl

/-- `CStarSeminorm A` forms a join-semilattice under pointwise maximum. -/
noncomputable instance instSemilatticeSup : SemilatticeSup (CStarSeminorm A) :=
  DFunLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

/-- Pullback `q ∘ f` of a C⋆-seminorm `q` along a non-unital ⋆-algebra homomorphism `f`. -/
noncomputable def comp {B F : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (q : CStarSeminorm B) (f : F) : CStarSeminorm A where
  toSeminorm := q.toSeminorm.comp (LinearMap.ofClass f)
  mul_le' a b := by
    simpa only [Seminorm.comp_apply, LinearMap.coe_ofClass, toSeminorm_apply, map_mul] using
      q.map_mul_le_mul (f a) (f b)
  cstar_eq' a := by
    simpa only [Seminorm.comp_apply, LinearMap.coe_ofClass, toSeminorm_apply, map_mul,
      StarHomClass.map_star] using q.map_star_mul_self (f a)

/-- Underlying function of the pullback C⋆-seminorm `q.comp f`. -/
theorem comp_def {B F : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (q : CStarSeminorm B) (f : F) : (q.comp f : A → ℝ) = q ∘ f := rfl

/-- Pointwise evaluation of the pullback C⋆-seminorm `q.comp f`. -/
@[simp, grind =] theorem comp_apply {B F : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (q : CStarSeminorm B) (f : F) (a : A) : q.comp f a = q (f a) := rfl

/-- Pulling back a C⋆-seminorm along the identity homomorphism leaves it unchanged. -/
@[simp] theorem comp_id (p : CStarSeminorm A) :
    p.comp (NonUnitalStarAlgHom.id ℂ A) = p := ext fun _ ↦ rfl

/-- Contravariant functoriality of C⋆-seminorm pullbacks under homomorphism composition. -/
theorem comp_comp {B C F G : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [NonUnitalRing C] [StarRing C] [Module ℂ C]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    [FunLike G B C] [NonUnitalAlgHomClass G ℂ B C] [StarHomClass G B C]
    (r : CStarSeminorm C) (g : G) (f : F) :
    (r.comp g).comp f = r.comp ((NonUnitalStarAlgHom.ofClass g : B →⋆ₙₐ[ℂ] C).comp
      (NonUnitalStarAlgHom.ofClass f : A →⋆ₙₐ[ℂ] B)) := ext fun _ ↦ rfl

/-- The norm on a non-unital C⋆-algebra `B` bundled as a `CStarSeminorm B`. -/
noncomputable def cstarNorm (B : Type*) [NonUnitalCStarAlgebra B] : CStarSeminorm B where
  toSeminorm := normSeminorm ℂ B
  mul_le' := norm_mul_le
  cstar_eq' b := CStarRing.norm_star_mul_self (x := b)

/-- Underlying function of `cstarNorm B`. -/
theorem cstarNorm_def (B : Type*) [NonUnitalCStarAlgebra B] : (cstarNorm B : B → ℝ) = norm := rfl

/-- Pointwise evaluation `cstarNorm B b = ‖b‖`. -/
@[simp, grind =] theorem cstarNorm_apply {B : Type*} [NonUnitalCStarAlgebra B] (b : B) :
    cstarNorm B b = ‖b‖ := rfl

/-- The C⋆-seminorm `a ↦ ‖f a‖` induced on `A` by any non-unital ⋆-homomorphism `f : A → B` into a
non-unital C⋆-algebra `B`. -/
noncomputable def ofStarHom {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) :
    CStarSeminorm A := (cstarNorm B).comp f

/-- Definitional equality unfolding `ofStarHom f` as `(cstarNorm B).comp f`. -/
theorem ofStarHom_def {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) :
    ofStarHom f = (cstarNorm B).comp f := rfl

/-- Pointwise evaluation `ofStarHom f a = ‖f a‖`. -/
@[simp, grind =] theorem ofStarHom_apply {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) (a : A) :
    ofStarHom f a = ‖f a‖ := rfl
end Basic
end CStarSeminorm
end

public section
namespace CStarSeminorm
section SupSetAndOrder
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
/-- Pointwise supremum `sSup` on `CStarSeminorm A`: `(sSup s) a = sSup (insert 0 ((· a) '' s))`
when `s` is pointwise bounded above on `A`, and `0` otherwise. -/
noncomputable instance instSupSet : SupSet (CStarSeminorm A) where
  sSup s := @dite _ (∀ a : A, BddAbove ((· a) '' s)) (Classical.dec _) (fun hs ↦
    let f : A → ℝ := fun a ↦ sSup (insert 0 ((· a) '' s))
    have h0 (a : A) : 0 ≤ f a := _root_.le_csSup ((hs a).insert 0) (Set.mem_insert 0 _)
    have hm {p : CStarSeminorm A} (hp : p ∈ s) (a : A) : p a ≤ f a :=
      _root_.le_csSup ((hs a).insert 0) (Set.mem_insert_of_mem 0 (Set.mem_image_of_mem (· a) hp))
    have hl {a : A} {c : ℝ} (hc : 0 ≤ c) (h : ∀ p ∈ s, p a ≤ c) : f a ≤ c :=
      _root_.csSup_le (Set.insert_nonempty 0 _)
        (Set.forall_insert_of_forall (by rintro _ ⟨p, hp, rfl⟩; exact h p hp) hc)
    { toSeminorm := Seminorm.ofSMulLE f (le_antisymm (hl le_rfl fun p _ ↦ p.map_zero.le) (h0 0))
        (fun a b ↦ hl (add_nonneg (h0 a) (h0 b)) fun p hp ↦
          (p.map_add_le_add a b).trans (add_le_add (hm hp a) (hm hp b)))
        (fun c a ↦ hl (mul_nonneg (norm_nonneg c) (h0 a)) fun p hp ↦
          (p.map_smul_eq_mul c a).trans_le (mul_le_mul_of_nonneg_left (hm hp a) (norm_nonneg c)))
      mul_le' a b := hl (mul_nonneg (h0 a) (h0 b)) fun p hp ↦
        (p.map_mul_le_mul a b).trans (mul_le_mul (hm hp a) (hm hp b) (p.apply_nonneg b) (h0 a))
      cstar_eq' a := le_antisymm
        (hl (mul_nonneg (h0 a) (h0 a)) fun p hp ↦
          (p.map_star_mul_self a).trans_le
            (mul_le_mul (hm hp a) (hm hp a) (p.apply_nonneg a) (h0 a)))
        (by
          have hsq : f a ≤ √(f (star a * a)) := hl (Real.sqrt_nonneg _) fun p hp ↦
            Real.le_sqrt_of_sq_le (by rw [sq, ← p.map_star_mul_self a]; exact hm hp (star a * a))
          exact (mul_le_mul hsq hsq (h0 a) (Real.sqrt_nonneg _)).trans_eq
            (Real.mul_self_sqrt (h0 (star a * a)))) }) (fun _ ↦ 0)

private lemma apply_le_sSup_insert_zero {s : Set (CStarSeminorm A)}
    (hs : ∀ a : A, BddAbove ((· a) '' s)) {p : CStarSeminorm A} (hp : p ∈ s) (a : A) :
    p a ≤ sSup (insert 0 ((· a) '' s)) :=
  _root_.le_csSup ((hs a).insert 0) (Set.mem_insert_of_mem 0 (Set.mem_image_of_mem (· a) hp))

private lemma sSup_insert_zero_le {s : Set (CStarSeminorm A)} {a : A} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ p ∈ s, p a ≤ c) : sSup (insert 0 ((· a) '' s)) ≤ c :=
  _root_.csSup_le (Set.insert_nonempty 0 _)
    (Set.forall_insert_of_forall (by rintro _ ⟨p, hp, rfl⟩; exact h p hp) hc)

/-- Boundedness above in `CStarSeminorm A` is equivalent to pointwise boundedness above on `A`. -/
theorem bddAbove_iff {s : Set (CStarSeminorm A)} :
    BddAbove s ↔ ∀ a : A, BddAbove ((· a) '' s) := by
  refine ⟨fun ⟨q, hq⟩ a ↦ ⟨q a, ?_⟩, fun hs ↦ ⟨sSup s, fun p hp a ↦ ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hq hp a
  · dsimp only [sSup]; rw [dite_eq_left hs]; exact apply_le_sSup_insert_zero hs hp a

/-- Pointwise evaluation `(sSup s) a = sSup (insert 0 ((· a) '' s))` for bounded-above `s`. -/
theorem sSup_apply {s : Set (CStarSeminorm A)} (hs : BddAbove s) (a : A) :
    sSup s a = sSup (insert 0 ((· a) '' s)) := by
  dsimp only [sSup]; rw [dite_eq_left (bddAbove_iff.mp hs)]; rfl

/-- Pointwise evaluation `(sSup s) a = sSup ((· a) '' s)` for nonempty bounded-above `s`. -/
theorem sSup_apply_of_nonempty {s : Set (CStarSeminorm A)} (hs : BddAbove s) (hne : s.Nonempty)
    (a : A) : sSup s a = sSup ((· a) '' s) := by
  rw [sSup_apply hs a]; obtain ⟨p₀, hp₀⟩ := hne
  have hb : BddAbove ((· a) '' s) := bddAbove_iff.mp hs a
  refine le_antisymm ?_ (_root_.csSup_le_csSup (hb.insert 0)
    ⟨p₀ a, Set.mem_image_of_mem (· a) hp₀⟩ (Set.subset_insert 0 _))
  refine _root_.csSup_le (Set.insert_nonempty 0 _) (Set.forall_insert_of_forall ?_ ?_)
  · exact fun _ hr ↦ _root_.le_csSup hb hr
  · exact (p₀.apply_nonneg a).trans (_root_.le_csSup hb (Set.mem_image_of_mem (· a) hp₀))

/-- The supremum of the empty set of C⋆-seminorms is `0`. -/
@[simp] theorem sSup_empty : sSup (∅ : Set (CStarSeminorm A)) = 0 := by
  ext a; simp [sSup_apply bddAbove_empty]

/-- Every member of a bounded-above family `s` is dominated by `sSup s`. -/
protected theorem le_csSup {s : Set (CStarSeminorm A)} (hs : BddAbove s) {p : CStarSeminorm A}
    (hp : p ∈ s) : p ≤ sSup s := fun a ↦ by
  rw [sSup_apply hs a]; exact apply_le_sSup_insert_zero (bddAbove_iff.mp hs) hp a

/-- Any upper bound `q` of `s` dominates `sSup s` (including `s = ∅`). -/
protected theorem csSup_le {s : Set (CStarSeminorm A)} {q : CStarSeminorm A}
    (h : ∀ p ∈ s, p ≤ q) : sSup s ≤ q := fun a ↦ by
  rw [sSup_apply ⟨q, h⟩ a]; exact sSup_insert_zero_le (q.apply_nonneg a) fun p hp ↦ h p hp a

/-- Least-upper-bound characterization `sSup s ≤ q ↔ ∀ p ∈ s, p ≤ q`. -/
protected theorem csSup_le_iff {s : Set (CStarSeminorm A)} (hs : BddAbove s)
    {q : CStarSeminorm A} : sSup s ≤ q ↔ ∀ p ∈ s, p ≤ q :=
  ⟨fun h _ hp ↦ (CStarSeminorm.le_csSup hs hp).trans h, CStarSeminorm.csSup_le⟩

/-- `sSup s` is the least upper bound of `s` in `CStarSeminorm A`. -/
theorem isLUB_sSup {s : Set (CStarSeminorm A)} (hs : BddAbove s) : IsLUB s (sSup s) :=
  ⟨fun _ hp ↦ CStarSeminorm.le_csSup hs hp, fun _ hq ↦ CStarSeminorm.csSup_le hq⟩
end SupSetAndOrder
end CStarSeminorm
end

@[expose] public section
namespace CStarSeminorm
section UnitalDichotomy
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
/-- **Unital C⋆-seminorm dichotomy**: on a unital complex ⋆-algebra, `p 1 = 0` or `p 1 = 1`. -/
theorem map_one_eq_zero_or_one (p : CStarSeminorm A) : p 1 = 0 ∨ p 1 = 1 := by
  have h1 : p 1 * p 1 = p 1 := by simpa only [star_one, one_mul] using (p.map_star_mul_self 1).symm
  rcases eq_or_ne (p 1) 0 with h | h
  · exact Or.inl h
  · exact Or.inr (mul_left_cancel₀ h (h1.trans (mul_one (p 1)).symm))

/-- On a unital complex ⋆-algebra, every C⋆-seminorm satisfies `p 1 ≤ 1`. -/
theorem map_one_le_one (p : CStarSeminorm A) : p 1 ≤ 1 := by
  rcases p.map_one_eq_zero_or_one with h | h <;> linarith

/-- A C⋆-seminorm on a unital complex ⋆-algebra vanishes at `1` if and only if `p = 0`. -/
@[simp, grind =] theorem map_one_eq_zero_iff {p : CStarSeminorm A} : p 1 = 0 ↔ p = 0 := by
  refine ⟨fun h1 ↦ ext fun a ↦ ?_, fun hp ↦ by simp [hp]⟩
  have ha : p a ≤ p a * p 1 := by simpa only [mul_one] using p.map_mul_le_mul a 1
  rw [zero_apply]; exact le_antisymm (ha.trans_eq (by rw [h1, mul_zero])) (p.apply_nonneg a)

/-- Every nonzero C⋆-seminorm on a unital complex ⋆-algebra takes the value `1` at `1`. -/
theorem map_one_of_ne_zero {p : CStarSeminorm A} (hp : p ≠ 0) : p 1 = 1 :=
  p.map_one_eq_zero_or_one.resolve_left (mt map_one_eq_zero_iff.mp hp)
end UnitalDichotomy

/-- Type copy of `A` endowed with the seminorm topology and pseudometric `d_p(a, b) = p(a - b)`
induced by `p : CStarSeminorm A`. -/
def WithSeminorm {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    (_p : CStarSeminorm A) : Type _ := A
section CompletionNonUnital
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
/-- Regard an element of `A` as an element of `p.WithSeminorm`. -/
def toWithSeminorm (p : CStarSeminorm A) : A ≃ p.WithSeminorm := Equiv.refl A

/-- Extract the underlying element of `A` from `p.WithSeminorm`. -/
def ofWithSeminorm {p : CStarSeminorm A} : p.WithSeminorm ≃ A := Equiv.refl A

/-- Left inverse identity `p.ofWithSeminorm (p.toWithSeminorm a) = a`. -/
@[simp] theorem ofWithSeminorm_toWithSeminorm (p : CStarSeminorm A) (a : A) :
    p.ofWithSeminorm (p.toWithSeminorm a) = a := rfl

/-- Right inverse identity `p.toWithSeminorm (p.ofWithSeminorm x) = x`. -/
@[simp] theorem toWithSeminorm_ofWithSeminorm (p : CStarSeminorm A) (x : p.WithSeminorm) :
    p.toWithSeminorm (p.ofWithSeminorm x) = x := rfl

/-- `p.WithSeminorm` inherits `NonUnitalRing` from `A`. -/
instance instNonUnitalRingWithSeminorm (p : CStarSeminorm A) :
    NonUnitalRing p.WithSeminorm := inferInstanceAs (NonUnitalRing A)

/-- `p.WithSeminorm` inherits `StarRing` from `A`. -/
instance instStarRingWithSeminorm (p : CStarSeminorm A) :
    StarRing p.WithSeminorm := inferInstanceAs (StarRing A)

/-- `p.WithSeminorm` inherits `Module ℂ` from `A`. -/
instance instModuleWithSeminorm (p : CStarSeminorm A) :
    Module ℂ p.WithSeminorm := inferInstanceAs (Module ℂ A)

/-- `p.WithSeminorm` inherits `StarModule ℂ` from `A`. -/
instance instStarModuleWithSeminorm (p : CStarSeminorm A) [StarModule ℂ A] :
    StarModule ℂ p.WithSeminorm := inferInstanceAs (StarModule ℂ A)

/-- `p.WithSeminorm` inherits `IsScalarTower ℂ` from `A`. -/
instance instIsScalarTowerWithSeminorm (p : CStarSeminorm A) [IsScalarTower ℂ A A] :
    IsScalarTower ℂ p.WithSeminorm p.WithSeminorm := inferInstanceAs (IsScalarTower ℂ A A)

/-- `p.WithSeminorm` inherits `SMulCommClass ℂ` from `A`. -/
instance instSMulCommClassWithSeminorm (p : CStarSeminorm A) [SMulCommClass ℂ A A] :
    SMulCommClass ℂ p.WithSeminorm p.WithSeminorm := inferInstanceAs (SMulCommClass ℂ A A)

/-- Seminormed additive commutative group structure on `p.WithSeminorm` with norm `p`. -/
noncomputable instance instSeminormedAddCommGroupWithSeminorm (p : CStarSeminorm A) :
    SeminormedAddCommGroup p.WithSeminorm :=
  @AddGroupSeminorm.toSeminormedAddCommGroup p.WithSeminorm _ p.toSeminorm.toAddGroupSeminorm

/-- The norm of `p.toWithSeminorm a` equals `p a`. -/
@[simp, grind =] theorem norm_toWithSeminorm (p : CStarSeminorm A) (a : A) :
    ‖p.toWithSeminorm a‖ = p a := rfl

/-- The norm on `p.WithSeminorm` is given by `p (p.ofWithSeminorm x)`. -/
theorem norm_withSeminorm_def (p : CStarSeminorm A) (x : p.WithSeminorm) :
    ‖x‖ = p (p.ofWithSeminorm x) := rfl

/-- `p.WithSeminorm` is a normed `ℂ`-vector space. -/
instance instNormedSpaceWithSeminorm (p : CStarSeminorm A) : NormedSpace ℂ p.WithSeminorm where
  __ : Module ℂ p.WithSeminorm := inferInstance
  norm_smul_le c x := (p.map_smul_eq_mul c (p.ofWithSeminorm x)).le

/-- Submultiplicativity makes `p.WithSeminorm` a non-unital seminormed ring. -/
noncomputable instance instNonUnitalSeminormedRingWithSeminorm (p : CStarSeminorm A) :
    NonUnitalSeminormedRing p.WithSeminorm where
  __ : SeminormedAddCommGroup p.WithSeminorm := inferInstance
  __ : NonUnitalRing p.WithSeminorm := inferInstance
  norm_mul_le x y := p.map_mul_le_mul (p.ofWithSeminorm x) (p.ofWithSeminorm y)

/-- Automatic involution invariance makes `star` isometric on `p.WithSeminorm`. -/
instance instNormedStarGroupWithSeminorm (p : CStarSeminorm A) :
    NormedStarGroup p.WithSeminorm where
  norm_star_le x := (p.map_star (p.ofWithSeminorm x)).le

/-- The Hausdorff uniform completion `A_p` of `A` with respect to `p : CStarSeminorm A`. -/
def Completion (p : CStarSeminorm A) : Type _ := UniformSpace.Completion p.WithSeminorm

/-- Complete non-unital normed ring structure on `p.Completion`. -/
noncomputable instance instNonUnitalNormedRingCompletion (p : CStarSeminorm A) :
    NonUnitalNormedRing p.Completion :=
  inferInstanceAs (NonUnitalNormedRing (UniformSpace.Completion p.WithSeminorm))

/-- Continuous involution `StarRing` structure on `p.Completion`. -/
noncomputable instance instStarRingCompletion (p : CStarSeminorm A) :
    StarRing p.Completion :=
  inferInstanceAs (StarRing (UniformSpace.Completion p.WithSeminorm))

/-- Completeness of `p.Completion`. -/
instance instCompleteSpaceCompletion (p : CStarSeminorm A) : CompleteSpace p.Completion :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion p.WithSeminorm))

/-- Normed `ℂ`-space structure on `p.Completion`. -/
noncomputable instance instNormedSpaceCompletion (p : CStarSeminorm A) :
    NormedSpace ℂ p.Completion :=
  inferInstanceAs (NormedSpace ℂ (UniformSpace.Completion p.WithSeminorm))

/-- `CStarRing` structure on `p.Completion` inherited by continuity from `p.WithSeminorm`. -/
instance instCStarRingCompletion (p : CStarSeminorm A) : CStarRing p.Completion :=
  UniformSpace.Completion.cstarRing (E := p.WithSeminorm) fun x ↦
    (p.map_star_mul_self (p.ofWithSeminorm x)).ge

/-- Scalar associativity on `p.Completion`. -/
instance instIsScalarTowerCompletion (p : CStarSeminorm A) [IsScalarTower ℂ A A] :
    IsScalarTower ℂ p.Completion p.Completion :=
  inferInstanceAs (IsScalarTower ℂ (UniformSpace.Completion p.WithSeminorm)
    (UniformSpace.Completion p.WithSeminorm))

/-- Scalar commutativity on `p.Completion`. -/
instance instSMulCommClassCompletion (p : CStarSeminorm A) [SMulCommClass ℂ A A] :
    SMulCommClass ℂ p.Completion p.Completion :=
  inferInstanceAs (SMulCommClass ℂ (UniformSpace.Completion p.WithSeminorm)
    (UniformSpace.Completion p.WithSeminorm))

/-- Conjugate-linear involution `StarModule ℂ` on `p.Completion`. -/
instance instStarModuleCompletion (p : CStarSeminorm A) [StarModule ℂ A] :
    StarModule ℂ p.Completion :=
  inferInstanceAs (StarModule ℂ (UniformSpace.Completion p.WithSeminorm))

/-- **Non-unital C⋆-completion**: `p.Completion` is a non-unital C⋆-algebra. -/
noncomputable instance instNonUnitalCStarAlgebraCompletion (p : CStarSeminorm A)
    [StarModule ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :
    NonUnitalCStarAlgebra p.Completion where

/-- Canonical non-unital ⋆-homomorphism `ι_p : A →⋆ₙₐ[ℂ] p.Completion` into `p.Completion`. -/
noncomputable def toCompletion (p : CStarSeminorm A) : A →⋆ₙₐ[ℂ] p.Completion where
  toFun a := (p.toWithSeminorm a : UniformSpace.Completion p.WithSeminorm)
  map_smul' c a := UniformSpace.Completion.coe_smul c (p.toWithSeminorm a)
  map_zero' := UniformSpace.Completion.coe_zero
  map_add' a b := UniformSpace.Completion.coe_add (p.toWithSeminorm a) (p.toWithSeminorm b)
  map_mul' a b := UniformSpace.Completion.coe_mul' (p.toWithSeminorm a) (p.toWithSeminorm b)
  map_star' a := UniformSpace.Completion.coe_star (p.toWithSeminorm a)

/-- The norm on `p.Completion` pulls back along `p.toCompletion` to `p`. -/
@[simp, grind =] theorem norm_toCompletion (p : CStarSeminorm A) (a : A) :
    ‖p.toCompletion a‖ = p a := UniformSpace.Completion.norm_coe (p.toWithSeminorm a)

/-- The kernel of `p.toCompletion` equals the null space `{a : A | p a = 0}` of `p`. -/
@[simp, grind =] theorem toCompletion_eq_zero_iff {p : CStarSeminorm A} {a : A} :
    p.toCompletion a = 0 ↔ p a = 0 := by rw [← norm_eq_zero, norm_toCompletion]

/-- `p.toCompletion` is injective iff `p` separates every nonzero element from `0`. -/
theorem toCompletion_injective_iff {p : CStarSeminorm A} :
    Function.Injective p.toCompletion ↔ ∀ a : A, p a = 0 → a = 0 := by
  rw [injective_iff_map_eq_zero]; exact forall_congr' fun _ ↦ by rw [toCompletion_eq_zero_iff]

/-- `p.toCompletion : A →⋆ₙₐ[ℂ] p.Completion` has dense range. -/
theorem denseRange_toCompletion (p : CStarSeminorm A) : DenseRange p.toCompletion :=
  UniformSpace.Completion.denseRange_coe.comp p.toWithSeminorm.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

/-- Closed-predicate induction principle on `p.Completion` along the dense map `p.toCompletion`. -/
@[elab_as_elim]
theorem completion_induction_on {p : CStarSeminorm A} {motive : p.Completion → Prop}
    (x : p.Completion) (hclosed : IsClosed {x | motive x})
    (ih : ∀ a : A, motive (p.toCompletion a)) : motive x :=
  UniformSpace.Completion.induction_on (p := motive) x hclosed fun y ↦ ih (p.ofWithSeminorm y)

open scoped CStarAlgebra in
/-- Non-unital ⋆-homomorphisms out of `p.Completion` into a C⋆-algebra are determined on `A`. -/
@[ext] theorem starAlgHom_ext {p : CStarSeminorm A} [StarModule ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : p.Completion →⋆ₙₐ[ℂ] B} (h : φ.comp p.toCompletion = ψ.comp p.toCompletion) : φ = ψ :=
  NonUnitalStarAlgHom.ext fun x ↦
    completion_induction_on x (isClosed_eq (map_continuous φ) (map_continuous ψ)) fun a ↦
      congr($h a)
end CompletionNonUnital
end CStarSeminorm
end

public section
namespace CStarSeminorm
section LiftNonUnital
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
/-- **Universal non-unital lifting**: every non-unital ⋆-homomorphism `f : A →⋆ₙₐ[ℂ] B` into a
non-unital C⋆-algebra `B` dominated by `p` (`∀ a, ‖f a‖ ≤ p a`) extends to `p.Completion`. -/
noncomputable def liftNonUnital {B : Type*} [NonUnitalCStarAlgebra B] (p : CStarSeminorm A)
    (f : A →⋆ₙₐ[ℂ] B) (hf : ∀ a : A, ‖f a‖ ≤ p a) : p.Completion →⋆ₙₐ[ℂ] B :=
  let L : p.WithSeminorm →ₗ[ℂ] B :=
    { toFun x := f (p.ofWithSeminorm x), map_add' x y := map_add f _ _,
      map_smul' c x := map_smul f c _ }
  let Lc : p.WithSeminorm →L[ℂ] B := L.mkContinuous 1 fun x ↦ by
    change ‖f (p.ofWithSeminorm x)‖ ≤ 1 * ‖x‖; rw [one_mul]; exact hf (p.ofWithSeminorm x)
  have hcoe : ∀ a : A, Lc.fromCompletion (p.toCompletion a) = f a := fun a ↦
    (ContinuousLinearMap.fromCompletion_apply_coe Lc (p.toWithSeminorm a)).trans rfl
  { toFun := Lc.fromCompletion, map_smul' := map_smul Lc.fromCompletion,
    map_zero' := map_zero Lc.fromCompletion, map_add' := map_add Lc.fromCompletion,
    map_mul' x y := completion_induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦
      completion_induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun b ↦ by
        simp only [← map_mul, hcoe]
    map_star' x := completion_induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ by
      simp only [← StarHomClass.map_star, hcoe] }

/-- `p.liftNonUnital f hf` agrees with `f` on the image of `p.toCompletion`. -/
@[simp, grind =] theorem liftNonUnital_toCompletion {B : Type*} [NonUnitalCStarAlgebra B]
    (p : CStarSeminorm A) (f : A →⋆ₙₐ[ℂ] B) (hf : ∀ a : A, ‖f a‖ ≤ p a) (a : A) :
    p.liftNonUnital f hf (p.toCompletion a) = f a := by
  dsimp only [liftNonUnital]
  exact (ContinuousLinearMap.fromCompletion_apply_coe _ (p.toWithSeminorm a)).trans rfl

/-- Composition of `p.liftNonUnital f hf` with `p.toCompletion` recovers `f`. -/
@[simp] theorem liftNonUnital_comp_toCompletion {B : Type*} [NonUnitalCStarAlgebra B]
    (p : CStarSeminorm A) (f : A →⋆ₙₐ[ℂ] B) (hf : ∀ a : A, ‖f a‖ ≤ p a) :
    (p.liftNonUnital f hf).comp p.toCompletion = f :=
  NonUnitalStarAlgHom.ext (p.liftNonUnital_toCompletion f hf)

/-- Any non-unital ⋆-homomorphism on `p.Completion` extending `f` equals `p.liftNonUnital f hf`. -/
theorem eq_liftNonUnital_of_comp_eq [StarModule ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {B : Type*} [NonUnitalCStarAlgebra B] {p : CStarSeminorm A} {f : A →⋆ₙₐ[ℂ] B}
    (hf : ∀ a : A, ‖f a‖ ≤ p a) {g : p.Completion →⋆ₙₐ[ℂ] B} (hg : g.comp p.toCompletion = f) :
    g = p.liftNonUnital f hf :=
  starAlgHom_ext (hg.trans (p.liftNonUnital_comp_toCompletion f hf).symm)

/-- Existence and uniqueness of the non-unital ⋆-homomorphism on `p.Completion` extending `f`. -/
theorem existsUnique_liftNonUnital [StarModule ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {B : Type*} [NonUnitalCStarAlgebra B] (p : CStarSeminorm A) (f : A →⋆ₙₐ[ℂ] B)
    (hf : ∀ a : A, ‖f a‖ ≤ p a) :
    ∃! g : p.Completion →⋆ₙₐ[ℂ] B, g.comp p.toCompletion = f :=
  ⟨p.liftNonUnital f hf, p.liftNonUnital_comp_toCompletion f hf,
    fun _ hg ↦ eq_liftNonUnital_of_comp_eq hf hg⟩
end LiftNonUnital
end CStarSeminorm
end

@[expose] public section
namespace CStarSeminorm
section CompletionUnital
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
/-- `p.WithSeminorm` inherits `Ring` from `A`. -/
instance instRingWithSeminorm (p : CStarSeminorm A) : Ring p.WithSeminorm :=
  inferInstanceAs (Ring A)

/-- `p.WithSeminorm` inherits `Algebra ℂ` from `A`. -/
instance instAlgebraWithSeminorm (p : CStarSeminorm A) : Algebra ℂ p.WithSeminorm :=
  inferInstanceAs (Algebra ℂ A)

/-- `p.WithSeminorm` is a unital seminormed ring. -/
noncomputable instance instSeminormedRingWithSeminorm (p : CStarSeminorm A) :
    SeminormedRing p.WithSeminorm where
  __ : NonUnitalSeminormedRing p.WithSeminorm := inferInstance
  __ : Ring p.WithSeminorm := inferInstance

/-- `p.WithSeminorm` is a seminormed `ℂ`-algebra (`p 1 ≤ 1`). -/
instance instNormedAlgebraWithSeminorm (p : CStarSeminorm A) :
    NormedAlgebra ℂ p.WithSeminorm where
  __ : Algebra ℂ p.WithSeminorm := inferInstance
  norm_smul_le := norm_smul_le

/-- Unital Banach ring structure on `p.Completion`. -/
noncomputable instance instNormedRingCompletion (p : CStarSeminorm A) :
    NormedRing p.Completion :=
  inferInstanceAs (NormedRing (UniformSpace.Completion p.WithSeminorm))

/-- Unital `ℂ`-algebra structure on `p.Completion`. -/
noncomputable instance instAlgebraCompletion (p : CStarSeminorm A) :
    Algebra ℂ p.Completion :=
  inferInstanceAs (Algebra ℂ (UniformSpace.Completion p.WithSeminorm))

/-- Unital normed `ℂ`-algebra structure on `p.Completion`. -/
noncomputable instance instNormedAlgebraCompletion (p : CStarSeminorm A) :
    NormedAlgebra ℂ p.Completion where
  __ : Algebra ℂ p.Completion := inferInstance
  norm_smul_le := norm_smul_le

/-- **Unital C⋆-completion**: when `A` is unital, `p.Completion` is a unital C⋆-algebra whose
underlying `NonUnitalCStarAlgebra` agrees definitionally with `NonUnitalCStarAlgebra`. -/
noncomputable instance instCStarAlgebraCompletion (p : CStarSeminorm A) [StarModule ℂ A] :
    CStarAlgebra p.Completion where

/-- Canonical unital ⋆-homomorphism `ι_p : A →⋆ₐ[ℂ] p.Completion` into `p.Completion`. -/
noncomputable def toCompletionAlgHom (p : CStarSeminorm A) : A →⋆ₐ[ℂ] p.Completion where
  __ := p.toCompletion
  map_one' := UniformSpace.Completion.coe_one p.WithSeminorm
  commutes' c := by
    change p.toCompletion (algebraMap ℂ A c) = algebraMap ℂ p.Completion c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one]; rfl

/-- The underlying non-unital ⋆-homomorphism of `p.toCompletionAlgHom` is `p.toCompletion`. -/
theorem toNonUnitalStarAlgHom_toCompletionAlgHom (p : CStarSeminorm A) :
    p.toCompletionAlgHom.toNonUnitalStarAlgHom = p.toCompletion := rfl

/-- The norm on `p.Completion` pulls back along `p.toCompletionAlgHom` to `p`. -/
@[simp, grind =] theorem norm_toCompletionAlgHom (p : CStarSeminorm A) (a : A) :
    ‖p.toCompletionAlgHom a‖ = p a := p.norm_toCompletion a

/-- The kernel of `p.toCompletionAlgHom` equals the null space `{a : A | p a = 0}` of `p`. -/
@[simp, grind =] theorem toCompletionAlgHom_eq_zero_iff {p : CStarSeminorm A} {a : A} :
    p.toCompletionAlgHom a = 0 ↔ p a = 0 := p.toCompletion_eq_zero_iff

/-- `p.toCompletionAlgHom : A →⋆ₐ[ℂ] p.Completion` has dense range. -/
theorem denseRange_toCompletionAlgHom (p : CStarSeminorm A) : DenseRange p.toCompletionAlgHom :=
  p.denseRange_toCompletion

/-- Unital ⋆-homomorphisms out of `p.Completion` into a C⋆-algebra are determined on `A`. -/
@[ext] theorem unitalStarAlgHom_ext {p : CStarSeminorm A} [StarModule ℂ A]
    {B : Type*} [CStarAlgebra B] {φ ψ : p.Completion →⋆ₐ[ℂ] B}
    (h : φ.comp p.toCompletionAlgHom = ψ.comp p.toCompletionAlgHom) : φ = ψ := by
  have hnu : φ.toNonUnitalStarAlgHom.comp p.toCompletion =
      ψ.toNonUnitalStarAlgHom.comp p.toCompletion :=
    NonUnitalStarAlgHom.ext fun a ↦ congr($h a)
  exact StarAlgHom.ext fun x ↦ congr($(starAlgHom_ext hnu) x)

/-- **Universal unital lifting**: every unital ⋆-homomorphism `f : A →⋆ₐ[ℂ] B` into a unital
C⋆-algebra `B` dominated by `p` (`∀ a, ‖f a‖ ≤ p a`) extends uniquely to `p.Completion`. -/
noncomputable def lift {B : Type*} [CStarAlgebra B] (p : CStarSeminorm A)
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a : A, ‖f a‖ ≤ p a) : p.Completion →⋆ₐ[ℂ] B :=
  let g : p.Completion →⋆ₙₐ[ℂ] B := p.liftNonUnital f.toNonUnitalStarAlgHom (fun a ↦ hf a)
  have hg1 : g 1 = 1 :=
    (p.liftNonUnital_toCompletion f.toNonUnitalStarAlgHom (fun a ↦ hf a) 1).trans (map_one f)
  { toFun := g, map_one' := hg1, map_mul' := map_mul g, map_zero' := map_zero g,
    map_add' := map_add g, map_star' := StarHomClass.map_star g,
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul g c 1, hg1, Algebra.algebraMap_eq_smul_one] }

/-- `p.lift f hf` agrees with `f` on the image of `p.toCompletionAlgHom`. -/
@[simp, grind =] theorem lift_toCompletionAlgHom {B : Type*} [CStarAlgebra B]
    (p : CStarSeminorm A) (f : A →⋆ₐ[ℂ] B) (hf : ∀ a : A, ‖f a‖ ≤ p a) (a : A) :
    p.lift f hf (p.toCompletionAlgHom a) = f a :=
  p.liftNonUnital_toCompletion f.toNonUnitalStarAlgHom (fun b ↦ hf b) a

/-- Composition of `p.lift f hf` with `p.toCompletionAlgHom` recovers `f`. -/
@[simp] theorem lift_comp_toCompletionAlgHom {B : Type*} [CStarAlgebra B] (p : CStarSeminorm A)
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a : A, ‖f a‖ ≤ p a) :
    (p.lift f hf).comp p.toCompletionAlgHom = f := StarAlgHom.ext (p.lift_toCompletionAlgHom f hf)

/-- Any unital ⋆-homomorphism from `p.Completion` extending `f` equals `p.lift f hf`. -/
theorem eq_lift_of_comp_eq [StarModule ℂ A] {B : Type*} [CStarAlgebra B] {p : CStarSeminorm A}
    {f : A →⋆ₐ[ℂ] B} (hf : ∀ a : A, ‖f a‖ ≤ p a) {g : p.Completion →⋆ₐ[ℂ] B}
    (hg : g.comp p.toCompletionAlgHom = f) : g = p.lift f hf :=
  unitalStarAlgHom_ext (hg.trans (p.lift_comp_toCompletionAlgHom f hf).symm)

/-- Existence and uniqueness of the unital ⋆-homomorphism on `p.Completion` extending `f`. -/
theorem existsUnique_lift [StarModule ℂ A] {B : Type*} [CStarAlgebra B] (p : CStarSeminorm A)
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a : A, ‖f a‖ ≤ p a) :
    ∃! g : p.Completion →⋆ₐ[ℂ] B, g.comp p.toCompletionAlgHom = f :=
  ⟨p.lift f hf, p.lift_comp_toCompletionAlgHom f hf, fun _ hg ↦ eq_lift_of_comp_eq hf hg⟩
end CompletionUnital
end CStarSeminorm
namespace StarAlgebra
/-- A (possibly non-unital) complex ⋆-algebra `A` is *C⋆-bounded* (or a *BG⋆-algebra*) if for
every `a : A` the set `{p a | p : CStarSeminorm A}` is bounded above in `ℝ`. -/
class IsCStarBounded (A : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A] : Prop where
  /-- Pointwise boundedness above of all C⋆-seminorms on `A`. -/
  bddAbove_range : ∀ a : A, BddAbove (Set.range fun p : CStarSeminorm A ↦ p a)

/-- Characterization of `IsCStarBounded A` as pointwise upper boundedness of C⋆-seminorms. -/
theorem isCStarBounded_iff {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] :
    IsCStarBounded A ↔ ∀ a : A, BddAbove (Set.range fun p : CStarSeminorm A ↦ p a) :=
  ⟨fun h ↦ h.bddAbove_range, fun h ↦ ⟨h⟩⟩

/-- A pointwise upper bound on all C⋆-seminorms establishes `IsCStarBounded A`. -/
theorem IsCStarBounded.of_le {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    (bound : A → ℝ) (h : ∀ (p : CStarSeminorm A) (a : A), p a ≤ bound a) : IsCStarBounded A where
  bddAbove_range a := ⟨bound a, by rintro _ ⟨p, rfl⟩; exact h p a⟩
section EnvelopingNonUnital
variable (A : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A]
/-- On a C⋆-bounded ⋆-algebra `A`, `Set.univ : Set (CStarSeminorm A)` is bounded above. -/
theorem bddAbove_univ [IsCStarBounded A] : BddAbove (Set.univ : Set (CStarSeminorm A)) := by
  rw [CStarSeminorm.bddAbove_iff]; intro a; rw [Set.image_univ]
  exact IsCStarBounded.bddAbove_range (A := A) a

/-- The enveloping C⋆-seminorm `‖·‖_{C*(A)}` on a C⋆-bounded ⋆-algebra `A`, defined as the
supremum `sSup Set.univ` of all C⋆-seminorms on `A`. -/
@[nolint unusedArguments]
noncomputable def envelopingSeminorm [IsCStarBounded A] : CStarSeminorm A :=
  sSup Set.univ

/-- The universal enveloping C⋆-algebra `C*(A) = (envelopingSeminorm A).Completion`. -/
abbrev EnvelopingCStarAlgebra [IsCStarBounded A] : Type _ := (envelopingSeminorm A).Completion

/-- Canonical non-unital ⋆-homomorphism `ι_{C*(A)} : A →⋆ₙₐ[ℂ] EnvelopingCStarAlgebra A`. -/
noncomputable def toEnvelopingNonUnital [IsCStarBounded A] : A →⋆ₙₐ[ℂ] EnvelopingCStarAlgebra A :=
  (envelopingSeminorm A).toCompletion
end EnvelopingNonUnital
section EnvelopingNonUnitalDefEq
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsCStarBounded A]
/-- Definitional unfolding `envelopingSeminorm A = sSup Set.univ`. -/
theorem envelopingSeminorm_def : envelopingSeminorm A = sSup Set.univ := rfl

/-- Pointwise formula `envelopingSeminorm A a = ⨆ p : CStarSeminorm A, p a`. -/
theorem envelopingSeminorm_apply (a : A) :
    envelopingSeminorm A a = sSup (Set.range fun p : CStarSeminorm A ↦ p a) := by
  rw [envelopingSeminorm_def,
    CStarSeminorm.sSup_apply_of_nonempty (bddAbove_univ A) Set.univ_nonempty a, Set.image_univ]
end EnvelopingNonUnitalDefEq
end StarAlgebra

namespace CStarSeminorm
section OrderTop
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarAlgebra.IsCStarBounded A]
/-- `StarAlgebra.envelopingSeminorm A` is the greatest element of `CStarSeminorm A`. -/
noncomputable instance instOrderTop : OrderTop (CStarSeminorm A) where
  top := StarAlgebra.envelopingSeminorm A
  le_top p := CStarSeminorm.le_csSup (StarAlgebra.bddAbove_univ A) (Set.mem_univ p)

/-- The top element of `CStarSeminorm A` is `StarAlgebra.envelopingSeminorm A`. -/
@[simp] theorem top_eq_envelopingSeminorm :
    (⊤ : CStarSeminorm A) = StarAlgebra.envelopingSeminorm A := rfl
end OrderTop
end CStarSeminorm

namespace StarAlgebra
section EnvelopingNonUnitalAPI
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsCStarBounded A]
/-- Every C⋆-seminorm on `A` is bounded pointwise by `envelopingSeminorm A`. -/
theorem le_envelopingSeminorm (p : CStarSeminorm A) (a : A) : p a ≤ envelopingSeminorm A a :=
  (le_top : p ≤ ⊤) a

/-- Least-upper-bound characterization `envelopingSeminorm A a ≤ c ↔ ∀ p, p a ≤ c`. -/
theorem envelopingSeminorm_le_iff {a : A} {c : ℝ} :
    envelopingSeminorm A a ≤ c ↔ ∀ p : CStarSeminorm A, p a ≤ c := by
  refine ⟨fun h p ↦ (le_envelopingSeminorm p a).trans h, fun h ↦ ?_⟩
  rw [envelopingSeminorm_apply]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact h p)

/-- Every non-unital ⋆-homomorphism `f : A → B` into a C⋆-algebra `B` satisfies
`‖f a‖ ≤ envelopingSeminorm A a`. -/
theorem norm_starHom_le_envelopingSeminorm {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) (a : A) :
    ‖f a‖ ≤ envelopingSeminorm A a := by
  simpa only [CStarSeminorm.ofStarHom_apply] using
    le_envelopingSeminorm (CStarSeminorm.ofStarHom f) a

/-- The norm on `EnvelopingCStarAlgebra A` pulls back along `toEnvelopingNonUnital A` to
`envelopingSeminorm A`. -/
@[simp, grind =] theorem norm_toEnvelopingNonUnital (a : A) :
    ‖toEnvelopingNonUnital A a‖ = envelopingSeminorm A a :=
  (envelopingSeminorm A).norm_toCompletion a

/-- An element lies in the kernel of `toEnvelopingNonUnital A` iff its enveloping seminorm
vanishes. -/
@[simp, grind =] theorem toEnvelopingNonUnital_eq_zero_iff {a : A} :
    toEnvelopingNonUnital A a = 0 ↔ envelopingSeminorm A a = 0 :=
  (envelopingSeminorm A).toCompletion_eq_zero_iff

/-- `toEnvelopingNonUnital A` has dense range in `EnvelopingCStarAlgebra A`. -/
theorem denseRange_toEnvelopingNonUnital : DenseRange (toEnvelopingNonUnital A) :=
  (envelopingSeminorm A).denseRange_toCompletion

/-- Non-unital ⋆-homomorphisms out of `EnvelopingCStarAlgebra A` are determined on `A`. -/
@[ext] theorem envelopingNonUnital_hom_ext [StarModule ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : EnvelopingCStarAlgebra A →⋆ₙₐ[ℂ] B}
    (h : φ.comp (toEnvelopingNonUnital A) = ψ.comp (toEnvelopingNonUnital A)) : φ = ψ :=
  CStarSeminorm.starAlgHom_ext h

/-- **Universal property of `EnvelopingCStarAlgebra A` (non-unital)**: precomposition with
`toEnvelopingNonUnital A` identifies `(EnvelopingCStarAlgebra A →⋆ₙₐ[ℂ] B) ≃ (A →⋆ₙₐ[ℂ] B)`. -/
noncomputable def envelopingNonUnitalLiftEquiv [StarModule ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {B : Type*} [NonUnitalCStarAlgebra B] :
    (EnvelopingCStarAlgebra A →⋆ₙₐ[ℂ] B) ≃ (A →⋆ₙₐ[ℂ] B) where
  toFun g := g.comp (toEnvelopingNonUnital A)
  invFun f := (envelopingSeminorm A).liftNonUnital f (norm_starHom_le_envelopingSeminorm f)
  left_inv g := (CStarSeminorm.eq_liftNonUnital_of_comp_eq
    (norm_starHom_le_envelopingSeminorm (g.comp (toEnvelopingNonUnital A))) rfl).symm
  right_inv f := (envelopingSeminorm A).liftNonUnital_comp_toCompletion f
    (norm_starHom_le_envelopingSeminorm f)

/-- Evaluation of `envelopingNonUnitalLiftEquiv g` at `a` is `g (toEnvelopingNonUnital A a)`. -/
@[simp, grind =] theorem envelopingNonUnitalLiftEquiv_apply [StarModule ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {B : Type*} [NonUnitalCStarAlgebra B]
    (g : EnvelopingCStarAlgebra A →⋆ₙₐ[ℂ] B) (a : A) :
    envelopingNonUnitalLiftEquiv g a = g (toEnvelopingNonUnital A a) := rfl

/-- The lifted morphism `envelopingNonUnitalLiftEquiv.symm f` agrees with `f` on `A`. -/
@[simp, grind =] theorem envelopingNonUnitalLiftEquiv_symm_apply [StarModule ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {B : Type*} [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) (a : A) :
    envelopingNonUnitalLiftEquiv.symm f (toEnvelopingNonUnital A a) = f a :=
  (envelopingSeminorm A).liftNonUnital_toCompletion f (norm_starHom_le_envelopingSeminorm f) a

/-- Composing `envelopingNonUnitalLiftEquiv.symm f` with `toEnvelopingNonUnital A` yields `f`. -/
@[simp] theorem envelopingNonUnitalLiftEquiv_symm_comp [StarModule ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] {B : Type*} [NonUnitalCStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B) :
    (envelopingNonUnitalLiftEquiv.symm f).comp (toEnvelopingNonUnital A) = f :=
  envelopingNonUnitalLiftEquiv.apply_symm_apply f
end EnvelopingNonUnitalAPI
section EnvelopingUnitalDef
variable (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [IsCStarBounded A]
/-- Canonical unital ⋆-homomorphism `ι_{C*(A)} : A →⋆ₐ[ℂ] EnvelopingCStarAlgebra A`. -/
noncomputable def toEnveloping : A →⋆ₐ[ℂ] EnvelopingCStarAlgebra A :=
  (envelopingSeminorm A).toCompletionAlgHom
end EnvelopingUnitalDef
section EnvelopingUnitalAPI
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [IsCStarBounded A]
/-- The norm on `EnvelopingCStarAlgebra A` pulls back along `toEnveloping A` to
`envelopingSeminorm A`. -/
@[simp, grind =] theorem norm_toEnveloping (a : A) : ‖toEnveloping A a‖ = envelopingSeminorm A a :=
  (envelopingSeminorm A).norm_toCompletionAlgHom a

/-- An element lies in the kernel of `toEnveloping A` iff its enveloping seminorm vanishes. -/
@[simp, grind =] theorem toEnveloping_eq_zero_iff {a : A} :
    toEnveloping A a = 0 ↔ envelopingSeminorm A a = 0 :=
  (envelopingSeminorm A).toCompletionAlgHom_eq_zero_iff

/-- `toEnveloping A` is injective iff `envelopingSeminorm A` separates nonzero elements from `0`. -/
theorem toEnveloping_injective_iff :
    Function.Injective (toEnveloping A) ↔ ∀ a : A, envelopingSeminorm A a = 0 → a = 0 :=
  (envelopingSeminorm A).toCompletion_injective_iff

/-- `toEnveloping A` has dense range in `EnvelopingCStarAlgebra A`. -/
theorem denseRange_toEnveloping : DenseRange (toEnveloping A) :=
  (envelopingSeminorm A).denseRange_toCompletionAlgHom

/-- The underlying non-unital ⋆-homomorphism of `toEnveloping A` is `toEnvelopingNonUnital A`. -/
theorem toNonUnitalStarAlgHom_toEnveloping :
    (toEnveloping A).toNonUnitalStarAlgHom = toEnvelopingNonUnital A := rfl
variable [StarModule ℂ A]
/-- Unital ⋆-homomorphisms out of `EnvelopingCStarAlgebra A` are determined on `A`. -/
@[ext] theorem enveloping_hom_ext {B : Type*} [CStarAlgebra B]
    {φ ψ : EnvelopingCStarAlgebra A →⋆ₐ[ℂ] B}
    (h : φ.comp (toEnveloping A) = ψ.comp (toEnveloping A)) : φ = ψ :=
  CStarSeminorm.unitalStarAlgHom_ext h

/-- **Universal property of `EnvelopingCStarAlgebra A` (unital)**: precomposition with
`toEnveloping A` identifies `(EnvelopingCStarAlgebra A →⋆ₐ[ℂ] B) ≃ (A →⋆ₐ[ℂ] B)`. -/
noncomputable def envelopingLiftEquiv {B : Type*} [CStarAlgebra B] :
    (EnvelopingCStarAlgebra A →⋆ₐ[ℂ] B) ≃ (A →⋆ₐ[ℂ] B) where
  toFun g := g.comp (toEnveloping A)
  invFun f := (envelopingSeminorm A).lift f (norm_starHom_le_envelopingSeminorm f)
  left_inv g := (CStarSeminorm.eq_lift_of_comp_eq
    (norm_starHom_le_envelopingSeminorm (g.comp (toEnveloping A))) rfl).symm
  right_inv f := (envelopingSeminorm A).lift_comp_toCompletionAlgHom f
    (norm_starHom_le_envelopingSeminorm f)

/-- Evaluation of `envelopingLiftEquiv g` at `a` is `g (toEnveloping A a)`. -/
@[simp, grind =] theorem envelopingLiftEquiv_apply {B : Type*} [CStarAlgebra B]
    (g : EnvelopingCStarAlgebra A →⋆ₐ[ℂ] B) (a : A) :
    envelopingLiftEquiv g a = g (toEnveloping A a) := rfl

/-- The lifted unital morphism `envelopingLiftEquiv.symm f` agrees with `f` on `A`. -/
@[simp, grind =] theorem envelopingLiftEquiv_symm_apply {B : Type*} [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (a : A) :
    envelopingLiftEquiv.symm f (toEnveloping A a) = f a :=
  (envelopingSeminorm A).lift_toCompletionAlgHom f (norm_starHom_le_envelopingSeminorm f) a

/-- Composing `envelopingLiftEquiv.symm f` with `toEnveloping A` yields `f`. -/
@[simp] theorem envelopingLiftEquiv_symm_comp {B : Type*} [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) :
    (envelopingLiftEquiv.symm f).comp (toEnveloping A) = f := envelopingLiftEquiv.apply_symm_apply f
end EnvelopingUnitalAPI
end StarAlgebra
end

public section
open scoped ENNReal NNReal
section SpectralDomination
private def sqIter {E : Type*} [Mul E] : ℕ → E → E
  | 0, x => x
  | n + 1, x => sqIter n x * sqIter n x

private lemma isSelfAdjoint_sqIter {E : Type*} [NonUnitalRing E] [StarRing E]
    {x : E} (hx : IsSelfAdjoint x) : ∀ n : ℕ, IsSelfAdjoint (sqIter n x)
  | 0 => hx
  | n + 1 => by
    have ih := isSelfAdjoint_sqIter hx n; rw [IsSelfAdjoint, sqIter, star_mul, ih.star_eq]

private lemma nnnorm_sqIter {E : Type*} [NonUnitalNormedRing E] [StarRing E] [CStarRing E]
    {x : E} (hx : IsSelfAdjoint x) : ∀ n : ℕ, ‖sqIter n x‖₊ = ‖x‖₊ ^ (2 ^ n)
  | 0 => by simp [sqIter]
  | n + 1 => by
    rw [sqIter, (isSelfAdjoint_sqIter hx n).nnNorm_mul_self, nnnorm_sqIter hx n, ← pow_mul,
      ← pow_succ]

private lemma toLp_inr_sqIter {E : Type*} [NonUnitalNormedRing E] [NormedSpace ℂ E]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] (x : E) :
    ∀ n : ℕ, WithLp.toLp 1 ((sqIter n x : E) : Unitization ℂ E) =
      (WithLp.toLp 1 (x : Unitization ℂ E)) ^ (2 ^ n)
  | 0 => by simp [sqIter]
  | n + 1 => by
    rw [pow_succ, mul_two, pow_add, ← toLp_inr_sqIter x n]
    exact WithLp.ofLp_injective 1 (by simp [sqIter])

private lemma cstarRing_spectralRadius_eq_nnnorm {E : Type*} [NonUnitalNormedRing E] [StarRing E]
    [CStarRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [CompleteSpace E]
    {x : E} (hx : IsSelfAdjoint x) : spectralRadius ℂ x = ‖x‖₊ := by
  let u : WithLp 1 (Unitization ℂ E) := WithLp.toLp 1 (x : Unitization ℂ E)
  rw [TauCeti.spectralRadius_eq_gelfandRadius_toLp_inr, ← spectrum.spectralRadius_eq_gelfandRadius]
  refine tendsto_nhds_unique_of_forall
    ((spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius u).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) tendsto_const_nhds fun n ↦ ?_
  rw [Function.comp_apply, ← toLp_inr_sqIter x n, WithLp.unitization_nnNorm_inr,
    nnnorm_sqIter hx n, ENNReal.coe_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp

namespace StarAlgebra
/-- **Algebraic spectral domination of ⋆-homomorphisms**: for any complex ⋆-algebra `A`, any
non-unital C⋆-algebra `B`, and any (not necessarily continuous) non-unital ⋆-homomorphism
`f : A → B`, `((‖f a‖₊ : ℝ≥0∞) ^ 2) ≤ spectralRadius ℂ (star a * a)`. -/
theorem nnnorm_starHom_sq_le_spectralRadius_star_mul_self
    {A B F : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalCStarAlgebra B] [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (f : F) (a : A) : ((‖f a‖₊ : ℝ≥0∞) ^ 2) ≤ spectralRadius ℂ (star a * a) := by
  have h1 : ((‖f a‖₊ : ℝ≥0∞) ^ 2) = (‖f (star a * a)‖₊ : ℝ≥0∞) := by
    rw [map_mul, StarHomClass.map_star, CStarRing.nnNorm_star_mul_self, sq, ENNReal.coe_mul]
  have h2 : (‖f (star a * a)‖₊ : ℝ≥0∞) = spectralRadius ℂ (f (star a * a)) := by
    rw [map_mul, StarHomClass.map_star]
    exact (cstarRing_spectralRadius_eq_nnnorm (IsSelfAdjoint.star_mul_self (f a))).symm
  rw [h1, h2]; exact NonUnitalAlgHom.spectralRadius_apply_le f (star a * a)

/-- Real-norm form of `nnnorm_starHom_sq_le_spectralRadius_star_mul_self` in `ℝ≥0∞`. -/
theorem ofReal_norm_starHom_sq_le_spectralRadius_star_mul_self
    {A B F : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalCStarAlgebra B] [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (f : F) (a : A) : ENNReal.ofReal (‖f a‖ ^ 2) ≤ spectralRadius ℂ (star a * a) := by
  rw [ENNReal.ofReal_pow (norm_nonneg (f a)), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  exact nnnorm_starHom_sq_le_spectralRadius_star_mul_self f a
end StarAlgebra

namespace CStarSeminorm
/-- **Algebraic spectral domination of C⋆-seminorms**: every `p : CStarSeminorm A` satisfies
`ENNReal.ofReal (p a ^ 2) ≤ spectralRadius ℂ (star a * a)` in `ℝ≥0∞`. -/
theorem ofReal_sq_le_spectralRadius_star_mul_self
    {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] (p : CStarSeminorm A) (a : A) :
    ENNReal.ofReal (p a ^ 2) ≤ spectralRadius ℂ (star a * a) := by
  have h1 : ENNReal.ofReal (p a ^ 2) = (‖p.toCompletion (star a * a)‖₊ : ℝ≥0∞) := by
    rw [← p.norm_toCompletion a, ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm,
      ENNReal.ofReal_coe_nnreal, map_mul, StarHomClass.map_star, CStarRing.nnNorm_star_mul_self,
      sq, ENNReal.coe_mul]
  have h2 : (‖p.toCompletion (star a * a)‖₊ : ℝ≥0∞) =
      spectralRadius ℂ (p.toCompletion (star a * a)) := by
    rw [map_mul, StarHomClass.map_star]
    exact (cstarRing_spectralRadius_eq_nnnorm
      (IsSelfAdjoint.star_mul_self (p.toCompletion a))).symm
  rw [h1, h2]; exact NonUnitalAlgHom.spectralRadius_apply_le p.toCompletion (star a * a)
end CStarSeminorm
end SpectralDomination
section BanachStarAlgebra
variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
namespace CStarSeminorm
/-- On any complete normed complex ⋆-algebra `A` (without assuming continuity of `star`), every
`p : CStarSeminorm A` satisfies `p a ^ 2 ≤ ‖star a * a‖`. -/
theorem sq_le_norm_star_mul_self (p : CStarSeminorm A) (a : A) :
    p a ^ 2 ≤ ‖star a * a‖ := by
  have h : ENNReal.ofReal (p a ^ 2) ≤ ENNReal.ofReal ‖star a * a‖ :=
    (p.ofReal_sq_le_spectralRadius_star_mul_self a).trans <| by
      rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      exact spectralRadius_le_eNorm (𝕜 := ℂ) (star a * a)
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg (star a * a))).mp h

/-- On any complete normed complex ⋆-algebra `A`, `p a ^ 2 ≤ ‖star a‖ * ‖a‖`. -/
theorem sq_le_norm_star_mul_norm (p : CStarSeminorm A) (a : A) :
    p a ^ 2 ≤ ‖star a‖ * ‖a‖ := (p.sq_le_norm_star_mul_self a).trans (norm_mul_le (star a) a)

/-- Square-root form of `sq_le_norm_star_mul_self`: `p a ≤ √‖star a * a‖`. -/
theorem apply_le_sqrt_norm_star_mul_self (p : CStarSeminorm A) (a : A) :
    p a ≤ √‖star a * a‖ := Real.le_sqrt_of_sq_le (p.sq_le_norm_star_mul_self a)
end CStarSeminorm

namespace StarAlgebra
/-- On any complete normed complex ⋆-algebra `A` (without assuming continuity of `star`), every
algebraic non-unital ⋆-homomorphism `f : A → B` into a C⋆-algebra `B` satisfies
`‖f a‖ ^ 2 ≤ ‖star a * a‖`. -/
theorem norm_starHom_sq_le_norm_star_mul_self {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) (a : A) :
    ‖f a‖ ^ 2 ≤ ‖star a * a‖ := (CStarSeminorm.ofStarHom f).sq_le_norm_star_mul_self a

/-- On any complete normed complex ⋆-algebra `A`, every non-unital ⋆-homomorphism `f : A → B`
into a C⋆-algebra satisfies `‖f a‖ ^ 2 ≤ ‖star a‖ * ‖a‖`. -/
theorem norm_starHom_sq_le_norm_star_mul_norm {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) (a : A) :
    ‖f a‖ ^ 2 ≤ ‖star a‖ * ‖a‖ := (CStarSeminorm.ofStarHom f).sq_le_norm_star_mul_norm a

/-- **Every Banach ⋆-algebra is C⋆-bounded** (without assuming continuity of `star`). -/
instance instIsCStarBoundedOfCompleteSpace : IsCStarBounded A :=
  .of_le (fun a ↦ √‖star a * a‖) fun p a ↦ p.apply_le_sqrt_norm_star_mul_self a

/-- On any complete normed complex ⋆-algebra `A`, `envelopingSeminorm A a ≤ √‖star a * a‖`. -/
theorem envelopingSeminorm_le_sqrt_norm_star_mul_self (a : A) :
    envelopingSeminorm A a ≤ √‖star a * a‖ :=
  envelopingSeminorm_le_iff.mpr fun p ↦ p.apply_le_sqrt_norm_star_mul_self a
end StarAlgebra
section IsometricStar
variable [NormedStarGroup A]
namespace CStarSeminorm
/-- On a Banach ⋆-algebra with isometric involution, every C⋆-seminorm satisfies `p a ≤ ‖a‖`. -/
theorem apply_le_norm (p : CStarSeminorm A) (a : A) : p a ≤ ‖a‖ :=
  nonneg_le_nonneg_of_sq_le_sq (norm_nonneg a)
    (by simpa only [norm_star, sq] using p.sq_le_norm_star_mul_norm a)

/-- Every C⋆-seminorm on a Banach ⋆-algebra with isometric involution is continuous. -/
theorem continuous (p : CStarSeminorm A) : Continuous p :=
  Seminorm.continuous_of_le (q := normSeminorm ℂ A) continuous_norm fun a ↦ p.apply_le_norm a
end CStarSeminorm

namespace StarAlgebra
/-- On a Banach ⋆-algebra with isometric involution, `envelopingSeminorm A a ≤ ‖a‖`. -/
theorem envelopingSeminorm_le_norm (a : A) :
    envelopingSeminorm A a ≤ ‖a‖ :=
  envelopingSeminorm_le_iff.mpr fun p ↦ p.apply_le_norm a

/-- **Automatic contractivity**: every algebraic non-unital (or unital) ⋆-homomorphism `f : A → B`
from a Banach ⋆-algebra with isometric involution into a C⋆-algebra `B` satisfies `‖f a‖ ≤ ‖a‖`. -/
theorem norm_starHom_le_norm {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) (a : A) :
    ‖f a‖ ≤ ‖a‖ := (CStarSeminorm.ofStarHom f).apply_le_norm a

/-- **Automatic continuity**: every algebraic non-unital (or unital) ⋆-homomorphism `f : A → B`
from a Banach ⋆-algebra with isometric involution into any C⋆-algebra `B` is continuous. -/
theorem continuous_starHom {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B] (f : F) :
    Continuous f :=
  AddMonoidHomClass.continuous_of_bound f 1 fun a ↦ by
    simpa only [one_mul] using norm_starHom_le_norm f a
end StarAlgebra
end IsometricStar
end BanachStarAlgebra
section CStarAlgebraIdentity
namespace StarAlgebra
/-- On any non-unital (or unital) C⋆-algebra `A`, `envelopingSeminorm A = cstarNorm A`. -/
theorem envelopingSeminorm_eq_cstarNorm (A : Type*) [NonUnitalCStarAlgebra A] :
    envelopingSeminorm A = CStarSeminorm.cstarNorm A :=
  CStarSeminorm.ext fun a ↦ le_antisymm
    (envelopingSeminorm_le_norm a)
    (le_envelopingSeminorm (CStarSeminorm.cstarNorm A) a)

/-- On any non-unital (or unital) C⋆-algebra `A`, `envelopingSeminorm A a = ‖a‖`. -/
theorem envelopingSeminorm_eq_norm {A : Type*} [NonUnitalCStarAlgebra A] (a : A) :
    envelopingSeminorm A a = ‖a‖ :=
  DFunLike.congr_fun (envelopingSeminorm_eq_cstarNorm A) a
end StarAlgebra
end CStarAlgebraIdentity
end

@[expose] public section
section Witnesses
namespace CStarSeminorm
/-- First-coordinate projection C⋆-seminorm `(z, w) ↦ ‖z‖` on `[Nontrivial (ℂ × ℂ)]`. -/
noncomputable def fstProdSeminorm : CStarSeminorm (ℂ × ℂ) :=
  ofStarHom (StarAlgHom.fst ℂ ℂ ℂ)

/-- Pointwise evaluation of `fstProdSeminorm` on `ℂ × ℂ`. -/
@[simp, grind =] theorem fstProdSeminorm_apply (x : ℂ × ℂ) :
    fstProdSeminorm x = ‖x.1‖ := rfl

/-- Nontrivial separation witness `0 < fstProdSeminorm < envelopingSeminorm (ℂ × ℂ)` with a
nonzero element `(0, 1)` in `fstProdSeminorm.kerSubmodule`. -/
theorem bot_lt_fstProdSeminorm_lt_envelopingSeminorm :
    (0 : CStarSeminorm (ℂ × ℂ)) < fstProdSeminorm ∧
      fstProdSeminorm < StarAlgebra.envelopingSeminorm (ℂ × ℂ) ∧
      ((0, 1) : ℂ × ℂ) ∈ fstProdSeminorm.kerSubmodule ∧
      ((0, 1) : ℂ × ℂ) ≠ 0 := by
  refine ⟨lt_def.mpr ⟨bot_le, ⟨(1, 0), by simp⟩⟩,
    lt_def.mpr ⟨le_top, ⟨(0, 1), ?_⟩⟩, by simp, by simp⟩
  rw [fstProdSeminorm_apply, StarAlgebra.envelopingSeminorm_eq_norm]
  simp [Prod.norm_def]
end CStarSeminorm

namespace TauCeti.StarPolynomial
/-- Over a nontrivial commutative semiring `R`, `TauCeti.StarPolynomial R ι` is nontrivial. -/
instance instNontrivial {R ι : Type*} [CommSemiring R] [Nontrivial R] :
    Nontrivial (TauCeti.StarPolynomial R ι) :=
  (TauCeti.StarPolynomial.toFreeAlgebra R ι).toEquiv.nontrivial
end TauCeti.StarPolynomial

namespace StarAlgebra
/-- **Non-tautology witness**: for any nonempty index type `ι`, `TauCeti.StarPolynomial ℂ ι` is
not C⋆-bounded (`¬ IsCStarBounded`). -/
theorem not_isCStarBounded_starPolynomial (ι : Type*) [Nonempty ι] :
    ¬ IsCStarBounded (TauCeti.StarPolynomial ℂ ι) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro h
  obtain ⟨M, hM⟩ := h.bddAbove_range (TauCeti.StarPolynomial.X i₀)
  let c : ℝ := max M 0 + 1
  have hc : 0 ≤ c := by positivity
  let ev : TauCeti.StarPolynomial ℂ ι →⋆ₐ[ℂ] ℂ := TauCeti.StarPolynomial.lift fun _ ↦ (c : ℂ)
  have hle : CStarSeminorm.ofStarHom ev (TauCeti.StarPolynomial.X i₀) ≤ M :=
    hM ⟨CStarSeminorm.ofStarHom ev, rfl⟩
  simp only [CStarSeminorm.ofStarHom_apply, ev, TauCeti.StarPolynomial.lift_X,
    Complex.norm_of_nonneg hc] at hle
  linarith [lt_of_le_of_lt (le_max_left M 0) (lt_add_one (max M 0))]

/-- Concrete non-tautology witness on `[Nontrivial (TauCeti.StarPolynomial ℂ Unit)]`. -/
theorem not_isCStarBounded_starPolynomial_unit :
    ¬ IsCStarBounded (TauCeti.StarPolynomial ℂ Unit) :=
  not_isCStarBounded_starPolynomial Unit
end StarAlgebra
end Witnesses
end
