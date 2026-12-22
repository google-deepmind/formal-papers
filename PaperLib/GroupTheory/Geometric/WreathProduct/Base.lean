module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Group.Support
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Countable

/-!
# Restricted Direct Product Base Group and Shift Action

Given a discrete group `A` and an index type `I`, this module constructs the restricted direct
product subgroup `Subgroup.restrictedPi I A` of finitely supported functions `I → A`, its subtype
group `RestrictedBase A I = ↥(Subgroup.restrictedPi I A)`, finite multiplicative supports
`RestrictedBase.support`, coordinate inclusions `RestrictedBase.single`, the universal lift
`RestrictedBase.lift`, the left shift automorphism action `RestrictedBase.shiftHom A Γ I` for a
`MulAction Γ I`, and countability, nontriviality, finiteness, and finite-index `equivFun`
characterizations.

## Main declarations

- `Subgroup.restrictedPi`, `RestrictedBase`, `RestrictedBase.support`, `RestrictedBase.single`,
  `RestrictedBase.noncommProd_support_single`, `RestrictedBase.noncommProd_single_eq_iff`,
  `RestrictedBase.iSup_range_single`, `RestrictedBase.hom_ext`.
- `RestrictedBase.lift`, `RestrictedBase.shiftHom`, `RestrictedBase.mulSupport_shiftHom`,
  `RestrictedBase.shiftHom_single`.
- `RestrictedBase.instCountable`, `RestrictedBase.nontrivial_iff`, `RestrictedBase.equivFun`,
  `RestrictedBase.instFinite`, `RestrictedBase.finite_iff`.
-/

public section

open scoped Function

/-! ### 1. Restricted Direct Product Base Group and Shift Action -/

namespace Subgroup

/-- The restricted direct product subgroup `{f : I → A | (Function.mulSupport f).Finite}` of
functions with finite multiplicative support into a group `A`. -/
def restrictedPi (I A : Type*) [Group A] : Subgroup (I → A) where
  carrier := {f : I → A | (Function.mulSupport f).Finite}
  one_mem' := by simp
  mul_mem' {f₁ f₂} hf₁ hf₂ := (hf₁.union hf₂).subset (Function.mulSupport_mul f₁ f₂)
  inv_mem' {f} hf := by simpa using hf

/-- Carrier characterization of `Subgroup.restrictedPi I A`. -/
theorem restrictedPi_def (I A : Type*) [Group A] :
    (restrictedPi I A : Set (I → A)) = {f : I → A | (Function.mulSupport f).Finite} := by rfl

/-- Membership in `Subgroup.restrictedPi I A` is finiteness of multiplicative support. -/
@[simp, grind =]
theorem mem_restrictedPi {I A : Type*} [Group A] {f : I → A} :
    f ∈ restrictedPi I A ↔ (Function.mulSupport f).Finite := by rfl

end Subgroup

/-- The restricted base group `B_{A, I} = ⨁_{i ∈ I} A` of finitely supported functions `I → A`
under pointwise multiplication. -/
abbrev RestrictedBase (A I : Type*) [Group A] := ↥(Subgroup.restrictedPi I A)

namespace RestrictedBase

section GroupOnly

variable {A I : Type*} [Group A]

/-- Two elements of `RestrictedBase A I` are equal iff they agree at every coordinate. -/
theorem ext {f₁ f₂ : RestrictedBase A I} (h : ∀ i : I, (f₁ : I → A) i = (f₂ : I → A) i) :
    f₁ = f₂ :=
  Subtype.ext (funext h)

/-- Every element of `RestrictedBase A I` has finite multiplicative support. -/
theorem mulSupport_finite (f : RestrictedBase A I) :
    (Function.mulSupport (f : I → A)).Finite :=
  f.property

/-- The finite multiplicative support `{i : I | f i ≠ 1}` of `f : RestrictedBase A I`. -/
noncomputable def support (f : RestrictedBase A I) : Finset I :=
  (mulSupport_finite f).toFinset

/-- Definitional equation for `RestrictedBase.support`. -/
theorem support_def (f : RestrictedBase A I) : f.support = (mulSupport_finite f).toFinset := by rfl

/-- An index `i` lies in `f.support` iff the `i`-th coordinate of `f` is non-identity. -/
@[simp, grind =]
theorem mem_support_iff {f : RestrictedBase A I} {i : I} :
    i ∈ f.support ↔ (f : I → A) i ≠ 1 := by simp [support_def]

/-- Coercion of `f.support` to `Set I` equals `Function.mulSupport f`. -/
@[simp]
theorem coe_support (f : RestrictedBase A I) :
    (f.support : Set I) = Function.mulSupport (f : I → A) := by ext i; simp

/-- The identity element of `RestrictedBase A I` has empty support. -/
@[simp]
theorem support_one : (1 : RestrictedBase A I).support = ∅ := by ext i; simp

/-- Inversion preserves the finite support of an element of `RestrictedBase A I`. -/
@[simp]
theorem support_inv (f : RestrictedBase A I) : f⁻¹.support = f.support := by ext i; simp

/-- An element of `RestrictedBase A I` has empty support iff it is the identity. -/
@[simp]
theorem support_eq_empty_iff {f : RestrictedBase A I} : f.support = ∅ ↔ f = 1 := by
  refine ⟨fun h ↦ ext fun i ↦ ?_, fun h ↦ h ▸ support_one⟩
  have hi : i ∉ f.support := by simp [h]
  simpa using hi

/-- The `i`-th coordinate inclusion homomorphism `ι_i : A →* RestrictedBase A I`, sending `a` to
the function taking value `a` at `i` and `1` elsewhere. -/
noncomputable def single (i : I) : A →* RestrictedBase A I where
  toFun a := ⟨by classical exact Pi.mulSingle i a, by
    classical exact (Set.finite_singleton i).subset Pi.mulSupport_mulSingle_subset⟩
  map_one' := by classical exact ext fun j ↦ by simp
  map_mul' a b := by classical exact ext fun j ↦ by simp [Pi.mulSingle_mul]

/-- Underlying function of the coordinate inclusion `RestrictedBase.single i a`. -/
theorem single_def (i : I) (a : A) :
    ((single i a : RestrictedBase A I) : I → A) = by classical exact Pi.mulSingle i a := by rfl

/-- Evaluation of `RestrictedBase.single i a` at its own coordinate `i`. -/
@[simp, grind =]
theorem single_apply_self (i : I) (a : A) :
    ((single i a : RestrictedBase A I) : I → A) i = a := by classical simp [single_def]

/-- Evaluation of `RestrictedBase.single i a` at any coordinate `j ≠ i`. -/
@[simp, grind =]
theorem single_apply_of_ne {i j : I} (h : j ≠ i) (a : A) :
    ((single i a : RestrictedBase A I) : I → A) j = 1 := by classical simp [single_def, h]

/-- Each coordinate inclusion `single i : A →* RestrictedBase A I` is injective. -/
theorem single_injective (i : I) : Function.Injective (single i : A → RestrictedBase A I) :=
  fun _ _ hab ↦ by simpa using congrFun (congrArg Subtype.val hab) i

/-- Equality of two coordinate inclusions at the same index reduces to equality of values. -/
@[simp]
theorem single_inj {i : I} {a b : A} :
    (single i a : RestrictedBase A I) = single i b ↔ a = b :=
  (single_injective i).eq_iff

/-- `RestrictedBase.single i a = 1` iff `a = 1`. -/
@[simp]
theorem single_eq_one_iff {i : I} {a : A} :
    (single i a : RestrictedBase A I) = 1 ↔ a = 1 := by rw [← map_one (single i), single_inj]

/-- For `a ≠ 1`, the support of `RestrictedBase.single i a` is `{i}`. -/
@[simp]
theorem support_single_of_ne {i : I} {a : A} (ha : a ≠ 1) : (single i a).support = {i} := by
  ext j; by_cases hji : j = i
  · subst hji; simp [ha]
  · simp [hji]

/-- Coordinate inclusions at distinct indices commute in `RestrictedBase A I`. -/
theorem commute_single_of_ne {i j : I} (hij : i ≠ j) (a b : A) :
    Commute (single i a) (single j b) := by
  rw [commute_iff_eq]; refine ext fun k ↦ ?_
  simp only [Subgroup.coe_mul, Pi.mul_apply]
  by_cases hki : k = i
  · subst hki; rw [single_apply_self, single_apply_of_ne hij, mul_one, one_mul]
  · by_cases hkj : k = j
    · subst hkj; rw [single_apply_of_ne hij.symm, single_apply_self, one_mul, mul_one]
    · simp [hki, hkj]

/-- Conjugating `single j a` by `f` conjugates its `j`-th coordinate by `f j`. -/
theorem conj_single (f : RestrictedBase A I) (j : I) (a : A) :
    f * single j a * f⁻¹ = single j ((f : I → A) j * a * ((f : I → A) j)⁻¹) := by
  refine ext fun k ↦ ?_; by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-- Pairwise commutativity of coordinate inclusions over any finite set of indices. -/
theorem pairwise_commute_single (S : Finset I) (a : I → A) :
    (S : Set I).Pairwise (Commute on fun i ↦ single i (a i)) :=
  fun _ _ _ _ hij ↦ commute_single_of_ne hij _ _

private lemma noncommProd_single_apply_of_notMem {S : Finset I} {a : I → A} {j : I}
    (hj : j ∉ S) (comm : (S : Set I).Pairwise (Commute on fun i ↦ single i (a i))) :
    ((S.noncommProd (fun i ↦ single i (a i)) comm : RestrictedBase A I) : I → A) j = 1 :=
  Finset.noncommProd_induction S (fun i ↦ single i (a i)) comm
    (fun g : RestrictedBase A I ↦ (g : I → A) j = 1) (fun _ _ hx hy ↦ by simp [hx, hy]) rfl
    (fun i hi ↦ single_apply_of_ne (fun h : j = i ↦ hj (h ▸ hi)) (a i))

private lemma noncommProd_single_apply_of_mem {S : Finset I} {a : I → A} {j : I} (hj : j ∈ S) :
    ((S.noncommProd (fun i ↦ single i (a i)) (pairwise_commute_single S a) :
        RestrictedBase A I) : I → A) j = a j := by
  classical
  let comm' : ((S.erase j : Finset I) : Set I).Pairwise
      (Commute on fun i ↦ single i (a i)) :=
    pairwise_commute_single (S.erase j) a
  have heq := Finset.mul_noncommProd_erase S hj (fun i ↦ single i (a i))
    (pairwise_commute_single S a) comm'
  rw [← heq, Subgroup.coe_mul, Pi.mul_apply, single_apply_self,
    noncommProd_single_apply_of_notMem (Finset.notMem_erase j S) comm', mul_one]

/-- Every `f : RestrictedBase A I` equals the unordered finite product of its nontrivial coordinate
components over `f.support`. -/
@[simp]
theorem noncommProd_support_single (f : RestrictedBase A I) :
    f.support.noncommProd (fun i ↦ single i ((f : I → A) i))
      (pairwise_commute_single f.support _) = f := by
  refine ext fun j ↦ ?_; by_cases hj : j ∈ f.support
  · exact noncommProd_single_apply_of_mem hj
  · rw [noncommProd_single_apply_of_notMem hj]; rw [mem_support_iff, not_not] at hj; exact hj.symm

/-- Uniqueness of the unordered finite coordinate representation in `RestrictedBase A I`. -/
theorem noncommProd_single_eq_iff {S : Finset I} {a : I → A} (ha : ∀ i ∈ S, a i ≠ 1)
    (f : RestrictedBase A I) :
    S.noncommProd (fun i ↦ single i (a i)) (pairwise_commute_single S a) = f ↔
      S = f.support ∧ ∀ i ∈ S, a i = (f : I → A) i := by
  refine ⟨fun h ↦ ⟨Finset.ext fun j ↦ ?_, fun i hi ↦ by
      rw [← h, noncommProd_single_apply_of_mem hi]⟩, ?_⟩
  · rw [mem_support_iff]; by_cases hj : j ∈ S
    · rw [← h, noncommProd_single_apply_of_mem hj]; exact ⟨fun _ ↦ ha j hj, fun _ ↦ hj⟩
    · rw [← h, noncommProd_single_apply_of_notMem hj]; simp [hj]
  · rintro ⟨rfl, ha'⟩
    exact (Finset.noncommProd_congr rfl (fun i hi ↦ by rw [ha' i hi]) _).trans
      (noncommProd_support_single f)

/-- `RestrictedBase A I` is generated by the union of its coordinate subgroups. -/
theorem iSup_range_single : (⨆ i : I, (single i : A →* RestrictedBase A I).range) = ⊤ := by
  rw [eq_top_iff]; intro f _; rw [← noncommProd_support_single f]
  exact Finset.noncommProd_induction f.support (fun i ↦ single i ((f : I → A) i)) _
    (fun g ↦ g ∈ ⨆ i : I, (single i : A →* RestrictedBase A I).range) (fun _ _ ↦ mul_mem)
    (one_mem _) (fun i _ ↦ Subgroup.mem_iSup_of_mem i ⟨(f : I → A) i, rfl⟩)

/-- Homomorphisms out of `RestrictedBase A I` are determined by their coordinate restrictions. -/
theorem hom_ext {H : Type*} [Group H] {Φ₁ Φ₂ : RestrictedBase A I →* H}
    (h : ∀ i : I, Φ₁.comp (single i) = Φ₂.comp (single i)) : Φ₁ = Φ₂ := by
  have htop : MonoidHom.eqLocus Φ₁ Φ₂ = ⊤ := by
    rw [eq_top_iff, ← iSup_range_single, iSup_le_iff]
    rintro i _ ⟨a, rfl⟩; exact DFunLike.congr_fun (h i) a
  ext f; exact (SetLike.ext_iff.1 htop f).2 trivial

end GroupOnly

section Lift

variable {A I H : Type*} [Group A] [Group H]

private lemma noncommProd_mul_distrib (s : Finset I) (u v : I → H)
    (hu : (s : Set I).Pairwise (Commute on u)) (hv : (s : Set I).Pairwise (Commute on v))
    (huv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (u i) (v j))
    (huv' : (s : Set I).Pairwise (Commute on fun i ↦ u i * v i)) :
    s.noncommProd u hu * s.noncommProd v hv = s.noncommProd (fun i ↦ u i * v i) huv' := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a t ha ih =>
    simp only [Finset.noncommProd_cons]
    let hu' := hu.mono (fun _ ↦ Finset.mem_cons.2 ∘ .inr)
    let hv' := hv.mono (fun _ ↦ Finset.mem_cons.2 ∘ .inr)
    let huv'' := huv'.mono (fun _ ↦ Finset.mem_cons.2 ∘ .inr)
    have hcomm_va : Commute (v a) (t.noncommProd u hu') :=
      Finset.noncommProd_commute t u hu' (v a) fun x hx ↦
        (huv x (Finset.mem_cons_of_mem hx) a (Finset.mem_cons_self a t)
          (fun h ↦ ha (h.symm ▸ hx))).symm
    have heq := ih hu' hv'
      (fun i hi j hj hij ↦ huv i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij)
      huv''
    calc
      (u a * t.noncommProd u hu') * (v a * t.noncommProd v hv')
        = u a * (t.noncommProd u hu' * v a) * t.noncommProd v hv' := by simp only [mul_assoc]
      _ = u a * (v a * t.noncommProd u hu') * t.noncommProd v hv' := by rw [hcomm_va.eq]
      _ = u a * v a * (t.noncommProd u hu' * t.noncommProd v hv') := by simp only [mul_assoc]
      _ = u a * v a * t.noncommProd (fun i ↦ u i * v i) huv'' := by rw [heq]

private lemma noncommProd_subset_of_eq_one {s F : Finset I} (hsF : s ⊆ F) (g : I → H)
    (hF : (F : Set I).Pairwise (Commute on g)) (hone : ∀ i ∈ F, i ∉ s → g i = 1) :
    s.noncommProd g (hF.mono (Finset.coe_subset.2 hsF)) = F.noncommProd g hF := by
  classical
  have hunion : s ∪ F \ s = F := Finset.union_sdiff_of_subset hsF
  have hF' : (↑(s ∪ F \ s) : Set I).Pairwise (Commute on g) := by simpa only [hunion] using hF
  have hstep := Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff g hF'
  have hsdiff : (F \ s).noncommProd g
      (hF'.mono (Finset.coe_subset.2 Finset.subset_union_right)) = 1 := by
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1 (fun i hi ↦
      hone i (Finset.sdiff_subset hi) (Finset.mem_sdiff.1 hi).2), one_pow]
  rw [hsdiff, mul_one] at hstep
  exact hstep.symm.trans (Finset.noncommProd_congr hunion (fun _ _ ↦ rfl) _)

/-- Universal lift of pairwise-commuting coordinate homomorphisms `φ : I → A →* H` to a group
homomorphism `RestrictedBase A I →* H`. -/
noncomputable def lift (φ : I → A →* H)
    (hcomm : ∀ ⦃i j : I⦄, i ≠ j → ∀ a b : A, Commute (φ i a) (φ j b)) :
    RestrictedBase A I →* H where
  toFun f := f.support.noncommProd (fun i ↦ φ i ((f : I → A) i))
    (fun ⦃_⦄ _ ⦃_⦄ _ hij ↦ hcomm hij _ _)
  map_one' := by simp
  map_mul' f₁ f₂ := by
    classical
    let F := f₁.support ∪ f₂.support
    have pw : ∀ g : I → A, (F : Set I).Pairwise (Commute on fun i ↦ φ i (g i)) :=
      fun _ ⦃_⦄ _ ⦃_⦄ _ hij ↦ hcomm hij _ _
    have h12 : (f₁ * f₂).support ⊆ F := fun i hi ↦ by
      rw [Finset.mem_union, mem_support_iff, mem_support_iff]
      rw [mem_support_iff, Subgroup.coe_mul, Pi.mul_apply] at hi
      by_contra! h; exact hi (by simp [h.1, h.2])
    rw [noncommProd_subset_of_eq_one Finset.subset_union_left (F := F)
        (fun i ↦ φ i ((f₁ : I → A) i)) (pw _)
        (fun i _ hi ↦ by rw [mem_support_iff, not_not] at hi; simp [hi]),
      noncommProd_subset_of_eq_one Finset.subset_union_right (F := F)
        (fun i ↦ φ i ((f₂ : I → A) i)) (pw _)
        (fun i _ hi ↦ by rw [mem_support_iff, not_not] at hi; simp [hi]),
      noncommProd_subset_of_eq_one h12
        (fun i ↦ φ i (((f₁ * f₂ : RestrictedBase A I) : I → A) i)) (pw _)
        (fun i _ hi ↦ by rw [mem_support_iff, not_not] at hi; simp [hi])]
    symm
    refine (noncommProd_mul_distrib F (fun i ↦ φ i ((f₁ : I → A) i))
      (fun i ↦ φ i ((f₂ : I → A) i)) (pw _) (pw _) (fun _ _ _ _ hij ↦ hcomm hij _ _)
      (fun ⦃i⦄ _ ⦃j⦄ _ hij ↦ ((hcomm hij _ _).mul_right (hcomm hij _ _)).mul_left
        ((hcomm hij.symm _ _).symm.mul_right (hcomm hij _ _)))).trans ?_
    exact Finset.noncommProd_congr rfl (fun i _ ↦ by simp [map_mul]) _

/-- Evaluation formula for `RestrictedBase.lift`. -/
theorem lift_apply (φ : I → A →* H)
    (hcomm : ∀ ⦃i j : I⦄, i ≠ j → ∀ a b : A, Commute (φ i a) (φ j b))
    (f : RestrictedBase A I) :
    lift φ hcomm f = f.support.noncommProd (fun i ↦ φ i ((f : I → A) i))
      (fun ⦃_⦄ _ ⦃_⦄ _ hij ↦ hcomm hij _ _) := by rfl

/-- Evaluating `RestrictedBase.lift` on a coordinate inclusion recovers the coordinate map. -/
@[simp]
theorem lift_single (φ : I → A →* H)
    (hcomm : ∀ ⦃i j : I⦄, i ≠ j → ∀ a b : A, Commute (φ i a) (φ j b)) (i : I) (a : A) :
    lift φ hcomm (single i a) = φ i a := by
  by_cases ha : a = 1
  · subst ha; simp
  · rw [lift_apply, support_single_of_ne ha, Finset.noncommProd_singleton, single_apply_self]

/-- Composing `RestrictedBase.lift` with `single i` equals `φ i`. -/
@[simp]
theorem lift_comp_single (φ : I → A →* H)
    (hcomm : ∀ ⦃i j : I⦄, i ≠ j → ∀ a b : A, Commute (φ i a) (φ j b)) (i : I) :
    (lift φ hcomm).comp (single i) = φ i := by ext a; exact lift_single φ hcomm i a

end Lift

section Shift

private lemma mulSupport_shift_eq {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]
    {γ : Γ} (f : I → A) :
    Function.mulSupport (fun i : I ↦ f (γ⁻¹ • i)) = (γ • ·) '' Function.mulSupport f := by
  ext i; simp only [Function.mem_mulSupport, Set.mem_image]
  exact ⟨fun hi ↦ ⟨γ⁻¹ • i, hi, smul_inv_smul γ i⟩,
    fun ⟨_, hj, hji⟩ ↦ hji ▸ by simpa [inv_smul_smul] using hj⟩

/-- The left shift automorphism action `σ : Γ →* MulAut (RestrictedBase A I)` defined by
`(σ_γ(f))(i) = f(γ⁻¹ • i)`. -/
def shiftHom (A Γ I : Type*) [Group A] [Group Γ] [MulAction Γ I] :
    Γ →* MulAut (RestrictedBase A I) where
  toFun γ :=
    { toFun := fun f ↦ ⟨fun i ↦ (f : I → A) (γ⁻¹ • i), by
        rw [Subgroup.mem_restrictedPi, mulSupport_shift_eq]; exact f.property.image _⟩
      invFun := fun f ↦ ⟨fun i ↦ (f : I → A) (γ • i), by
        have h := mulSupport_shift_eq (γ := γ⁻¹) (f : I → A)
        rw [inv_inv] at h; rw [Subgroup.mem_restrictedPi, h]; exact f.property.image _⟩
      left_inv := fun f ↦ ext fun i ↦ by simp [inv_smul_smul]
      right_inv := fun f ↦ ext fun i ↦ by simp [smul_inv_smul]
      map_mul' := fun _ _ ↦ ext fun _ ↦ rfl }
  map_one' := by ext f : 1; exact ext fun i ↦ by simp
  map_mul' γ₁ γ₂ := by ext f : 1; exact ext fun i ↦ by simp [mul_inv_rev, mul_smul]

variable {A Γ I : Type*} [Group A] [Group Γ] [MulAction Γ I]

/-- Definitional formula for the underlying function of `RestrictedBase.shiftHom`. -/
theorem shiftHom_def (γ : Γ) (f : RestrictedBase A I) :
    ((shiftHom A Γ I γ f : RestrictedBase A I) : I → A) = fun i ↦ (f : I → A) (γ⁻¹ • i) := by rfl

/-- Coordinate evaluation of the left shift `RestrictedBase.shiftHom`. -/
@[simp, grind =]
theorem shiftHom_apply_coe (γ : Γ) (f : RestrictedBase A I) (i : I) :
    ((shiftHom A Γ I γ f : RestrictedBase A I) : I → A) i = (f : I → A) (γ⁻¹ • i) := by rfl

/-- Coordinate evaluation of the inverse left shift `(RestrictedBase.shiftHom A Γ I γ).symm`. -/
@[simp]
theorem shiftHom_symm_apply_coe (γ : Γ) (f : RestrictedBase A I) (i : I) :
    (((shiftHom A Γ I γ).symm f : RestrictedBase A I) : I → A) i = (f : I → A) (γ • i) := by rfl

/-- Support equivariance `supp(σ_γ(f)) = γ • supp(f)` for the left shift action. -/
theorem mulSupport_shiftHom (γ : Γ) (f : RestrictedBase A I) :
    Function.mulSupport ((shiftHom A Γ I γ f : RestrictedBase A I) : I → A) =
      (γ • ·) '' Function.mulSupport (f : I → A) :=
  mulSupport_shift_eq (f : I → A)

/-- Support membership under left shift `shiftHom`. -/
theorem mem_support_shiftHom_iff {γ : Γ} {f : RestrictedBase A I} {i : I} :
    i ∈ (shiftHom A Γ I γ f).support ↔ γ⁻¹ • i ∈ f.support := by simp

/-- Coordinate inclusion equivariance `σ_γ(ι_j(a)) = ι_{γ • j}(a)`. -/
@[simp, grind =]
theorem shiftHom_single (γ : Γ) (j : I) (a : A) :
    shiftHom A Γ I γ (single j a) = single (γ • j) a := by
  refine ext fun i ↦ ?_; by_cases hij : i = γ • j
  · subst hij; simp [inv_smul_smul]
  · have hij' : γ⁻¹ • i ≠ j := fun h ↦ hij (by rw [← h, smul_inv_smul])
    simp [hij, hij']

end Shift

section Cardinality

variable {A I : Type*} [Group A]

/-- When `A` and `I` are countable, `RestrictedBase A I` is countable. -/
instance instCountable [Countable A] [Countable I] : Countable (RestrictedBase A I) := by
  classical
  let encode : RestrictedBase A I → Finset (I × A) :=
    fun f ↦ f.support.image fun i ↦ (i, (f : I → A) i)
  refine Function.Injective.countable (f := encode) fun f₁ f₂ h ↦ ext fun i ↦ ?_
  by_cases hi₁ : i ∈ f₁.support
  · have hm : (i, (f₁ : I → A) i) ∈ encode f₂ := by
      rw [← h]; exact Finset.mem_image_of_mem _ hi₁
    rcases Finset.mem_image.1 hm with ⟨_, _, hj⟩
    rcases Prod.mk.inj hj with ⟨rfl, hval⟩; exact hval.symm
  · by_cases hi₂ : i ∈ f₂.support
    · have hm : (i, (f₂ : I → A) i) ∈ encode f₁ := by
        rw [h]; exact Finset.mem_image_of_mem _ hi₂
      rcases Finset.mem_image.1 hm with ⟨_, hj_mem, hj⟩
      rcases Prod.mk.inj hj with ⟨rfl, _⟩; exact absurd hj_mem hi₁
    · rw [mem_support_iff, not_not] at hi₁ hi₂; rw [hi₁, hi₂]

/-- When `A` is trivial, `RestrictedBase A I` has a unique element. -/
instance instUniqueOfSubsingleton [Subsingleton A] : Unique (RestrictedBase A I) where
  default := 1
  uniq f := ext fun i ↦ Subsingleton.elim ((f : I → A) i) 1

/-- Over an empty index set, `RestrictedBase A I` has a unique element. -/
instance instUniqueOfIsEmpty [IsEmpty I] : Unique (RestrictedBase A I) where
  default := 1
  uniq f := Subtype.ext (Subsingleton.elim (f : I → A) 1)

/-- When `A` is nontrivial and `I` is nonempty, `RestrictedBase A I` is nontrivial. -/
instance instNontrivial [Nontrivial A] [Nonempty I] : Nontrivial (RestrictedBase A I) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : A); obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨⟨single i a, 1, by simpa using ha⟩⟩

/-- `RestrictedBase A I` is nontrivial iff `A` is nontrivial and `I` is nonempty. -/
theorem nontrivial_iff : Nontrivial (RestrictedBase A I) ↔ Nontrivial A ∧ Nonempty I := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨f, g, hfg⟩ := exists_pair_ne (RestrictedBase A I)
  have hex : ∃ i : I, (f : I → A) i ≠ (g : I → A) i := by by_contra! hall; exact hfg (ext hall)
  rcases hex with ⟨i, hi⟩; exact ⟨⟨⟨(f : I → A) i, (g : I → A) i, hi⟩⟩, ⟨i⟩⟩

/-- Over a finite index type `I`, `RestrictedBase A I` is canonically isomorphic to `I → A`. -/
def equivFun [Finite I] : RestrictedBase A I ≃* (I → A) where
  toFun f := f.val
  invFun g := ⟨g, Set.toFinite _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `RestrictedBase.equivFun` returns the underlying function `I → A`. -/
@[simp]
theorem equivFun_apply [Finite I] (f : RestrictedBase A I) : equivFun f = (f : I → A) := by rfl

/-- The underlying function of `RestrictedBase.equivFun.symm g` is `g`. -/
@[simp]
theorem equivFun_symm_apply [Finite I] (g : I → A) :
    ((equivFun.symm g : RestrictedBase A I) : I → A) = g := by rfl

/-- When `A` and `I` are finite, `RestrictedBase A I` is finite. -/
instance instFinite [Finite A] [Finite I] : Finite (RestrictedBase A I) :=
  Finite.of_equiv (I → A) equivFun.toEquiv.symm

/-- `RestrictedBase A I` is finite iff `A` is trivial, `I` is empty, or both `A` and `I` are
finite. -/
theorem finite_iff :
    Finite (RestrictedBase A I) ↔ Subsingleton A ∨ IsEmpty I ∨ (Finite A ∧ Finite I) := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · by_cases hA : Subsingleton A
    · exact .inl hA
    · by_cases hI : IsEmpty I
      · exact .inr (.inl hI)
      · rw [not_subsingleton_iff_nontrivial] at hA; rw [not_isEmpty_iff] at hI
        obtain ⟨i₀⟩ := hI; obtain ⟨a₀, ha₀⟩ := exists_ne (1 : A)
        have hinjI : Function.Injective (fun i : I ↦ single i a₀) := fun i j hij ↦ by
          by_contra hne
          have heval := congrFun (congrArg Subtype.val hij) i
          rw [single_apply_self, single_apply_of_ne hne] at heval
          exact ha₀ heval
        exact .inr (.inr ⟨Finite.of_injective _ (single_injective (I := I) i₀),
          Finite.of_injective _ hinjI⟩)
  · rintro (hA | hI | ⟨_, _⟩)
    · exact @Finite.of_subsingleton _ inferInstance
    · exact @Finite.of_subsingleton _ inferInstance
    · infer_instance

end Cardinality

end RestrictedBase
