module

public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveMem
public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.Benign
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FinitelyPresentedGroup

import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE

/-!
# Effective Amalgamated Free Products, Alternating Normal Forms, and Greedy Subgroup Joins

Computable alternating normal forms, uniqueness up to amalgamated-base cosets, finite-presentation
closure, word-problem and factor-membership decidability, and the greedy subgroup-join membership
theorem for binary amalgamated free products `ClaphamEmbedding.AmalgProd` (re-exporting
`Group.AmalgProd` from `PaperLib.GroupTheory.Presentation.HigmanEmbedding.Benign`).

## Main declarations

* `AmalgProd`, `AmalgProd.{inl,inr,lift,hom_ext,induction_on,swap,inl_injective,inr_injective,
  inf_range_eq,IsAlternatingReduced,eval,eval_not_mem_base_range,exists_base_mul_alternatingReduced,
  alternatingReduced_unique}`, `isFinitelyPresented_{coprod,amalgProd}`.
* `amalgSurj`, `exists_computable_amalgReduce`, `hasSolvableWordProblem_{amalgProd,coprod}`,
  `hasDecidableMem_amalgProd_{base,inl,inr}_range`, `hasDecidableMem_coprod_{inl,inr}_range`.
* `inf_base_range_sup_amalgProd`, `hasDecidableMem_sup_amalgProd`.
-/

public section

open scoped Monoid.Coprod Pointwise
universe u₁ u₂ u₃

namespace PaperLib.ClaphamEmbedding

/-! ### 1. Binary Amalgamated Free Products, Normal Forms, and Finite Presentation -/

section AmalgProdCore
variable {G₁ : Type u₁} {G₂ : Type u₂} {H : Type u₃} [Group G₁] [Group G₂] [Group H]

/-- Binary amalgamated free product $G_1 *_H G_2$ as `Group.AmalgProd f₁ f₂`. -/
abbrev AmalgProd (f₁ : H →* G₁) (f₂ : H →* G₂) : Type (max u₁ u₂) :=
  Group.AmalgProd f₁ f₂

namespace AmalgProd
/-- Canonical inclusion of the left factor $G_1$ into `AmalgProd f₁ f₂`. -/
abbrev inl (f₁ : H →* G₁) (f₂ : H →* G₂) : G₁ →* AmalgProd f₁ f₂ :=
  Group.AmalgProd.inl f₁ f₂
/-- Definitional unfolding of `AmalgProd.inl`. -/
theorem inl_def (f₁ : H →* G₁) (f₂ : H →* G₂) :
    inl f₁ f₂ = (QuotientGroup.mk' (Group.amalgamationRel f₁ f₂)).comp Monoid.Coprod.inl := rfl
/-- Canonical inclusion of the right factor $G_2$ into `AmalgProd f₁ f₂`. -/
abbrev inr (f₁ : H →* G₁) (f₂ : H →* G₂) : G₂ →* AmalgProd f₁ f₂ :=
  Group.AmalgProd.inr f₁ f₂
/-- Definitional unfolding of `AmalgProd.inr`. -/
theorem inr_def (f₁ : H →* G₁) (f₂ : H →* G₂) :
    inr f₁ f₂ = (QuotientGroup.mk' (Group.amalgamationRel f₁ f₂)).comp Monoid.Coprod.inr := rfl
/-- Amalgamation identity `inl f₁ f₂ ∘ f₁ = inr f₁ f₂ ∘ f₂`. -/
theorem inl_comp (f₁ : H →* G₁) (f₂ : H →* G₂) :
    (inl f₁ f₂).comp f₁ = (inr f₁ f₂).comp f₂ := Group.AmalgProd.inl_comp f₁ f₂
/-- Pointwise amalgamation identity `inl f₁ f₂ (f₁ h) = inr f₁ f₂ (f₂ h)`. -/
theorem inl_apply_eq_inr (f₁ : H →* G₁) (f₂ : H →* G₂) (h : H) :
    inl f₁ f₂ (f₁ h) = inr f₁ f₂ (f₂ h) := Group.AmalgProd.inl_apply_eq_inr f₁ f₂ h
/-- Universal property of `AmalgProd f₁ f₂`. -/
abbrev lift {K : Type*} [Group K] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (g₁ : G₁ →* K) (g₂ : G₂ →* K) (hcomm : g₁.comp f₁ = g₂.comp f₂) : AmalgProd f₁ f₂ →* K :=
  Group.AmalgProd.lift g₁ g₂ hcomm
/-- Definitional unfolding of `AmalgProd.lift`. -/
theorem lift_def {K : Type*} [Group K] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (g₁ : G₁ →* K) (g₂ : G₂ →* K) (hcomm : g₁.comp f₁ = g₂.comp f₂) :
    lift g₁ g₂ hcomm = QuotientGroup.lift (Group.amalgamationRel f₁ f₂) (Monoid.Coprod.lift g₁ g₂)
      ((Group.amalgamationRel_le_ker_iff f₁ f₂ g₁ g₂).mpr hcomm) := rfl
/-- Evaluation of `AmalgProd.lift` on left-factor elements. -/
@[grind =] theorem lift_inl {K : Type*} [Group K] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (g₁ : G₁ →* K) (g₂ : G₂ →* K) (hcomm : g₁.comp f₁ = g₂.comp f₂) (x : G₁) :
    lift g₁ g₂ hcomm (inl f₁ f₂ x) = g₁ x := Group.AmalgProd.lift_inl g₁ g₂ hcomm x
/-- Evaluation of `AmalgProd.lift` on right-factor elements. -/
@[grind =] theorem lift_inr {K : Type*} [Group K] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (g₁ : G₁ →* K) (g₂ : G₂ →* K) (hcomm : g₁.comp f₁ = g₂.comp f₂) (y : G₂) :
    lift g₁ g₂ hcomm (inr f₁ f₂ y) = g₂ y := Group.AmalgProd.lift_inr g₁ g₂ hcomm y
/-- Extensionality for homomorphisms out of `AmalgProd f₁ f₂`. -/
@[ext] theorem hom_ext {K : Type*} [Group K] {f₁ : H →* G₁} {f₂ : H →* G₂}
    {φ ψ : AmalgProd f₁ f₂ →* K} (h₁ : φ.comp (inl f₁ f₂) = ψ.comp (inl f₁ f₂))
    (h₂ : φ.comp (inr f₁ f₂) = ψ.comp (inr f₁ f₂)) : φ = ψ :=
  Group.AmalgProd.hom_ext h₁ h₂
/-- Structural induction on `AmalgProd f₁ f₂` from factor inclusions and multiplication. -/
@[elab_as_elim] theorem induction_on {f₁ : H →* G₁} {f₂ : H →* G₂}
    {motive : AmalgProd f₁ f₂ → Prop} (x : AmalgProd f₁ f₂)
    (inl : ∀ g₁, motive (inl f₁ f₂ g₁)) (inr : ∀ g₂, motive (inr f₁ f₂ g₂))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) : motive x :=
  Group.AmalgProd.induction_on x inl inr mul
/-- Canonical factor-swapping isomorphism `AmalgProd f₁ f₂ ≃* AmalgProd f₂ f₁`. -/
@[expose] def swap (f₁ : H →* G₁) (f₂ : H →* G₂) : AmalgProd f₁ f₂ ≃* AmalgProd f₂ f₁ :=
  let toS := lift (inr f₂ f₁) (inl f₂ f₁) (inl_comp f₂ f₁).symm
  let ofS := lift (inr f₁ f₂) (inl f₁ f₂) (inl_comp f₁ f₂).symm
  { toFun := toS, invFun := ofS, map_mul' := map_mul toS
    left_inv := DFunLike.congr_fun (hom_ext (φ := ofS.comp toS) (ψ := MonoidHom.id _)
      (by ext; simp [toS, ofS]) (by ext; simp [toS, ofS]))
    right_inv := DFunLike.congr_fun (hom_ext (φ := toS.comp ofS) (ψ := MonoidHom.id _)
      (by ext; simp [toS, ofS]) (by ext; simp [toS, ofS])) }
/-- `swap` sends left-factor elements to right-factor elements. -/
@[simp, grind =] theorem swap_inl (f₁ : H →* G₁) (f₂ : H →* G₂) (x : G₁) :
    swap f₁ f₂ (inl f₁ f₂ x) = inr f₂ f₁ x :=
  lift_inl (inr f₂ f₁) (inl f₂ f₁) (inl_comp f₂ f₁).symm x
/-- `swap` sends right-factor elements to left-factor elements. -/
@[simp, grind =] theorem swap_inr (f₁ : H →* G₁) (f₂ : H →* G₂) (y : G₂) :
    swap f₁ f₂ (inr f₁ f₂ y) = inl f₂ f₁ y :=
  lift_inr (inr f₂ f₁) (inl f₂ f₁) (inl_comp f₂ f₁).symm y

/-- Schreier left-factor injectivity for `AmalgProd f₁ f₂`. -/
theorem inl_injective {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    Function.Injective (inl f₁ f₂) := Group.AmalgProd.inl_injective hf₁ hf₂
/-- Schreier right-factor injectivity for `AmalgProd f₁ f₂`. -/
theorem inr_injective {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) : Function.Injective (inr f₁ f₂) :=
  Group.AmalgProd.inr_injective hf₁ hf₂

/-- Factor intersection theorem for `AmalgProd f₁ f₂` across arbitrary universes. -/
theorem inf_range_eq {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    (inl f₁ f₂).range ⊓ (inr f₁ f₂).range = ((inl f₁ f₂).comp f₁).range :=
  Group.AmalgProd.inf_range_eq hf₁ hf₂

/-- Alternating-reduced list of factor elements with respect to `(f₁, f₂)`. -/
abbrev IsAlternatingReduced (f₁ : H →* G₁) (f₂ : H →* G₂)
    (l : List (G₁ ⊕ G₂)) : Prop :=
  Group.AmalgProd.IsAlternatingReduced f₁ f₂ l
/-- Definitional unfolding of `AmalgProd.IsAlternatingReduced`. -/
theorem isAlternatingReduced_def (f₁ : H →* G₁) (f₂ : H →* G₂) (l : List (G₁ ⊕ G₂)) :
    IsAlternatingReduced f₁ f₂ l = (l.IsChain (fun a b ↦ a.isLeft ≠ b.isLeft) ∧
      ∀ x ∈ l, Sum.elim (· ∉ f₁.range) (· ∉ f₂.range) x) := rfl
/-- Characterization of `AmalgProd.IsAlternatingReduced`. -/
@[grind =] theorem isAlternatingReduced_iff (f₁ : H →* G₁) (f₂ : H →* G₂)
    (l : List (G₁ ⊕ G₂)) : IsAlternatingReduced f₁ f₂ l ↔
      l.IsChain (fun a b ↦ a.isLeft ≠ b.isLeft) ∧
        ∀ x ∈ l, Sum.elim (· ∉ f₁.range) (· ∉ f₂.range) x := Iff.rfl
/-- Product of a list of factor elements in `AmalgProd f₁ f₂`. -/
abbrev eval (f₁ : H →* G₁) (f₂ : H →* G₂) (l : List (G₁ ⊕ G₂)) :
    AmalgProd f₁ f₂ := Group.AmalgProd.eval f₁ f₂ l
/-- Definitional unfolding of `AmalgProd.eval`. -/
theorem eval_def (f₁ : H →* G₁) (f₂ : H →* G₂) (l : List (G₁ ⊕ G₂)) :
    eval f₁ f₂ l = (l.map (Sum.elim (inl f₁ f₂) (inr f₁ f₂))).prod := rfl
/-- Evaluation of the empty list is `1`. -/
@[simp, grind =] theorem eval_nil (f₁ : H →* G₁) (f₂ : H →* G₂) : eval f₁ f₂ [] = 1 := rfl
/-- Evaluation of a cons list splits off the head factor element. -/
@[simp, grind =] theorem eval_cons (f₁ : H →* G₁) (f₂ : H →* G₂) (x : G₁ ⊕ G₂)
    (l : List (G₁ ⊕ G₂)) :
    eval f₁ f₂ (x :: l) = Sum.elim (inl f₁ f₂) (inr f₁ f₂) x * eval f₁ f₂ l := rfl
/-- Evaluation is multiplicative under list concatenation. -/
@[grind =] theorem eval_append (f₁ : H →* G₁) (f₂ : H →* G₂) (l₁ l₂ : List (G₁ ⊕ G₂)) :
    eval f₁ f₂ (l₁ ++ l₂) = eval f₁ f₂ l₁ * eval f₁ f₂ l₂ :=
  Group.AmalgProd.eval_append f₁ f₂ l₁ l₂
private lemma swap_eval (f₁ : H →* G₁) (f₂ : H →* G₂) (l : List (G₁ ⊕ G₂)) :
    swap f₁ f₂ (eval f₁ f₂ l) = eval f₂ f₁ (l.map Sum.swap) := by
  induction l with | nil => simp | cons x _ ih => cases x <;> simp [ih]
private lemma isAlternatingReduced_map_swap {f₁ : H →* G₁} {f₂ : H →* G₂} {l : List (G₁ ⊕ G₂)}
    (hl : IsAlternatingReduced f₁ f₂ l) : IsAlternatingReduced f₂ f₁ (l.map Sum.swap) := by
  refine ⟨List.isChain_map_of_isChain (R := fun a b ↦ a.isLeft ≠ b.isLeft) Sum.swap
    (fun a b hab ↦ by cases a <;> cases b <;> simp_all) hl.1, ?_⟩
  intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; cases y <;> exact hl.2 _ hy

/-- **Alternating-product normal form theorem**: when `f₁` and `f₂` are injective, the product of
any nonempty alternating-reduced list does not belong to `((inl f₁ f₂).comp f₁).range`. -/
theorem eval_not_mem_base_range {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {l : List (G₁ ⊕ G₂)} (hne : l ≠ []) (hred : IsAlternatingReduced f₁ f₂ l) :
    eval f₁ f₂ l ∉ ((inl f₁ f₂).comp f₁).range :=
  Group.AmalgProd.eval_not_mem_base_range hf₁ hf₂ hne hred

/-- Every element of `AmalgProd f₁ f₂` decomposes as `inl (f₁ h) * eval l` with `l`
alternating-reduced. -/
theorem exists_base_mul_alternatingReduced {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (x : AmalgProd f₁ f₂) :
    ∃ (h : H) (l : List (G₁ ⊕ G₂)),
      IsAlternatingReduced f₁ f₂ l ∧ inl f₁ f₂ (f₁ h) * eval f₁ f₂ l = x :=
  Group.AmalgProd.exists_base_mul_alternatingReduced hf₁ hf₂ x

private def invList (l : List (G₁ ⊕ G₂)) : List (G₁ ⊕ G₂) := l.reverse.map (Sum.map Inv.inv Inv.inv)
private lemma eval_invList (f₁ : H →* G₁) (f₂ : H →* G₂) (l : List (G₁ ⊕ G₂)) :
    eval f₁ f₂ (invList l) = (eval f₁ f₂ l)⁻¹ := by
  induction l with
  | nil => simp [invList]
  | cons x _ ih =>
    simp only [invList, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      eval_append, eval_cons, eval_nil, mul_one, mul_inv_rev] at ih ⊢
    rw [ih]; cases x <;> simp
private lemma isAlternatingReduced_invList {f₁ : H →* G₁} {f₂ : H →* G₂} {l : List (G₁ ⊕ G₂)}
    (hl : IsAlternatingReduced f₁ f₂ l) : IsAlternatingReduced f₁ f₂ (invList l) := by
  have hrev : l.reverse.IsChain (fun a b ↦ a.isLeft ≠ b.isLeft) := by
    simpa [List.isChain_reverse] using hl.1.imp fun _ _ h ↦ h.symm
  refine ⟨List.isChain_map_of_isChain (R := fun a b ↦ a.isLeft ≠ b.isLeft)
    (Sum.map Inv.inv Inv.inv) (fun a b hab ↦ by cases a <;> cases b <;> simp_all) hrev, ?_⟩
  intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  cases y <;> exact fun h ↦ hl.2 _ (List.mem_reverse.mp hy) (by simpa using inv_mem h)
private lemma isAlternatingReduced_tail {f₁ : H →* G₁} {f₂ : H →* G₂} {x : G₁ ⊕ G₂}
    {t : List (G₁ ⊕ G₂)} (h : IsAlternatingReduced f₁ f₂ (x :: t)) : IsAlternatingReduced f₁ f₂ t :=
  ⟨h.1.tail, fun z hz ↦ h.2 z (List.mem_cons_of_mem x hz)⟩
private lemma isAlternatingReduced_replace_head {f₁ : H →* G₁} {f₂ : H →* G₂} {x x' : G₁ ⊕ G₂}
    {t : List (G₁ ⊕ G₂)} (h : IsAlternatingReduced f₁ f₂ (x :: t))
    (hside : x'.isLeft = x.isLeft) (hnot : Sum.elim (· ∉ f₁.range) (· ∉ f₂.range) x') :
    IsAlternatingReduced f₁ f₂ (x' :: t) := by
  refine ⟨?_, fun z hz ↦
    (List.mem_cons.mp hz).elim (· ▸ hnot) (fun hz ↦ h.2 z (List.mem_cons_of_mem x hz))⟩
  cases t with
  | nil => simp
  | cons _ _ =>
    have hc := List.isChain_cons_cons.mp h.1
    exact List.isChain_cons_cons.mpr ⟨by simpa [hside] using hc.1, hc.2⟩
private lemma isAlternatingReduced_append_cons {f₁ : H →* G₁} {f₂ : H →* G₂}
    {l₁ l₂ : List (G₁ ⊕ G₂)} {x : G₁ ⊕ G₂} (h₁ : IsAlternatingReduced f₁ f₂ l₁)
    (h₂ : IsAlternatingReduced f₁ f₂ (x :: l₂))
    (hlink : ∀ a, l₁.getLast? = some a → a.isLeft ≠ x.isLeft) :
    IsAlternatingReduced f₁ f₂ (l₁ ++ x :: l₂) := by
  refine ⟨List.isChain_append.mpr ⟨h₁.1, h₂.1, fun a ha b hb ↦ ?_⟩,
    fun z hz ↦ (List.mem_append.mp hz).elim (h₁.2 z) (h₂.2 z)⟩
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; exact hb ▸ hlink a ha

private lemma alternatingReduced_cons_inl_eq {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {h : H} {a : G₁} {y : G₁ ⊕ G₂} {t₁ t₂ : List (G₁ ⊕ G₂)}
    (hr₁ : IsAlternatingReduced f₁ f₂ (Sum.inl a :: t₁))
    (hr₂ : IsAlternatingReduced f₁ f₂ (y :: t₂))
    (heq : inl f₁ f₂ (f₁ h) * eval f₁ f₂ (Sum.inl a :: t₁) = eval f₁ f₂ (y :: t₂)) :
    ∃ u : H, (∃ b, y = Sum.inl b ∧ f₁ h * a = b * f₁ u) ∧
      inl f₁ f₂ (f₁ u) * eval f₁ f₂ t₁ = eval f₁ f₂ t₂ := by
  have h1 : (eval f₁ f₂ (y :: t₂))⁻¹ * (inl f₁ f₂ (f₁ h) * eval f₁ f₂ (Sum.inl a :: t₁)) = 1 := by
    rw [heq, inv_mul_cancel]
  cases y with
  | inl b =>
    by_cases hmem : b⁻¹ * (f₁ h * a) ∈ f₁.range
    · obtain ⟨u, hu⟩ := hmem; have hab : f₁ h * a = b * f₁ u := by rw [hu]; group
      refine ⟨u, ⟨b, rfl, hab⟩, ?_⟩
      have hstep : inl f₁ f₂ (f₁ h) * inl f₁ f₂ a = inl f₁ f₂ b * inl f₁ f₂ (f₁ u) := by
        rw [← map_mul, ← map_mul, hab]
      simp only [eval_cons, Sum.elim_inl] at heq; rw [← mul_assoc, hstep, mul_assoc] at heq
      exact mul_left_cancel heq
    · exfalso; let z : G₁ ⊕ G₂ := Sum.inl (b⁻¹ * (f₁ h * a))
      have hall : IsAlternatingReduced f₁ f₂ (invList t₂ ++ z :: t₁) := by
        refine isAlternatingReduced_append_cons
          (isAlternatingReduced_invList (isAlternatingReduced_tail hr₂))
          (isAlternatingReduced_replace_head hr₁ rfl hmem) fun w hw ↦ ?_
        cases t₂ with
        | nil => simp [invList] at hw
        | cons v t₂' =>
          have hlast : (invList (v :: t₂')).getLast? = some (Sum.map Inv.inv Inv.inv v) := by
            simp [invList]
          rw [hlast, Option.some.injEq] at hw; subst hw
          have hv : (Sum.inl b : G₁ ⊕ G₂).isLeft ≠ v.isLeft := (List.isChain_cons_cons.mp hr₂.1).1
          cases v <;> simp_all [z]
      have heval : eval f₁ f₂ (invList t₂ ++ z :: t₁) = 1 := by
        rw [eval_append, eval_invList, eval_cons]; simp only [z, Sum.elim_inl, map_mul, map_inv]
        simp only [eval_cons, Sum.elim_inl, mul_inv_rev] at h1; simpa [mul_assoc] using h1
      exact eval_not_mem_base_range hf₁ hf₂ (by simp) hall (heval ▸ one_mem _)
  | inr b =>
    exfalso
    have hnot : f₁ h * a ∉ f₁.range := fun hm ↦ hr₁.2 _ (List.mem_cons_self ..) <| by
      simpa [mul_assoc] using mul_mem (inv_mem (⟨h, rfl⟩ : f₁ h ∈ f₁.range)) hm
    have hall : IsAlternatingReduced f₁ f₂
        (invList (Sum.inr b :: t₂) ++ Sum.inl (f₁ h * a) :: t₁) :=
      isAlternatingReduced_append_cons (isAlternatingReduced_invList hr₂)
        (isAlternatingReduced_replace_head hr₁ rfl hnot) fun w hw ↦ by
        have hlast : (invList (Sum.inr b :: t₂)).getLast? = some (Sum.inr b⁻¹) := by simp [invList]
        rw [hlast, Option.some.injEq] at hw; subst hw; simp
    have heval : eval f₁ f₂ (invList (Sum.inr b :: t₂) ++ Sum.inl (f₁ h * a) :: t₁) = 1 := by
      rw [eval_append, eval_invList, eval_cons]; simpa [eval_cons, map_mul, mul_assoc] using h1
    exact eval_not_mem_base_range hf₁ hf₂ (by simp) hall (heval ▸ one_mem _)

/-- Head-matching step lemma for uniqueness of alternating reduced forms. -/
theorem alternatingReduced_cons_eq_cons {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {h : H} {x y : G₁ ⊕ G₂} {t₁ t₂ : List (G₁ ⊕ G₂)}
    (hr₁ : IsAlternatingReduced f₁ f₂ (x :: t₁)) (hr₂ : IsAlternatingReduced f₁ f₂ (y :: t₂))
    (heq : inl f₁ f₂ (f₁ h) * eval f₁ f₂ (x :: t₁) = eval f₁ f₂ (y :: t₂)) :
    ∃ u : H,
      ((∃ a b, x = Sum.inl a ∧ y = Sum.inl b ∧ f₁ h * a = b * f₁ u) ∨
        (∃ a b, x = Sum.inr a ∧ y = Sum.inr b ∧ f₂ h * a = b * f₂ u)) ∧
      inl f₁ f₂ (f₁ u) * eval f₁ f₂ t₁ = eval f₁ f₂ t₂ := by
  cases x with
  | inl a =>
    obtain ⟨u, ⟨b, rfl, hab⟩, htail⟩ := alternatingReduced_cons_inl_eq hf₁ hf₂ hr₁ hr₂ heq
    exact ⟨u, Or.inl ⟨a, b, rfl, rfl, hab⟩, htail⟩
  | inr a =>
    have heqS : inl f₂ f₁ (f₂ h) * eval f₂ f₁ (Sum.inl a :: t₁.map Sum.swap) =
        eval f₂ f₁ (y.swap :: t₂.map Sum.swap) := by
      have := congrArg (swap f₁ f₂) heq
      rw [map_mul, inl_apply_eq_inr, swap_inr, swap_eval, swap_eval] at this; simpa using this
    obtain ⟨u, ⟨b, hyS, hab⟩, htail⟩ := alternatingReduced_cons_inl_eq hf₂ hf₁
      (by simpa using isAlternatingReduced_map_swap hr₁)
      (by simpa using isAlternatingReduced_map_swap hr₂) heqS
    have hy : y = Sum.inr b := by cases y <;> simp_all
    refine ⟨u, Or.inr ⟨a, b, rfl, hy, hab⟩, (swap f₁ f₂).injective ?_⟩
    rw [map_mul, inl_apply_eq_inr, swap_inr, swap_eval, swap_eval]; exact htail

/-- **Uniqueness of alternating reduced forms up to `H`-cosets**: equal elements of
`AmalgProd f₁ f₂` represented by alternating-reduced lists have equal lengths, matching factor
sides, and a chain `u : Fin (l₁.length + 1) → H` from `h₂⁻¹ * h₁` to `1` linking every syllable. -/
theorem alternatingReduced_unique {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {h₁ h₂ : H} {l₁ l₂ : List (G₁ ⊕ G₂)}
    (hr₁ : IsAlternatingReduced f₁ f₂ l₁) (hr₂ : IsAlternatingReduced f₁ f₂ l₂)
    (heq : inl f₁ f₂ (f₁ h₁) * eval f₁ f₂ l₁ = inl f₁ f₂ (f₁ h₂) * eval f₁ f₂ l₂) :
    ∃ (hlen : l₁.length = l₂.length),
      (∀ i : Fin l₁.length, (l₁[i]).isLeft = (l₂[i.cast hlen]).isLeft) ∧
      ∃ u : Fin (l₁.length + 1) → H, u 0 = h₂⁻¹ * h₁ ∧ u (Fin.last l₁.length) = 1 ∧
        ∀ i : Fin l₁.length,
          (∃ a b, l₁[i] = Sum.inl a ∧ l₂[i.cast hlen] = Sum.inl b ∧
            f₁ (u i.castSucc) * a = b * f₁ (u i.succ)) ∨
          (∃ a b, l₁[i] = Sum.inr a ∧ l₂[i.cast hlen] = Sum.inr b ∧
            f₂ (u i.castSucc) * a = b * f₂ (u i.succ)) := by
  induction l₁ generalizing l₂ h₁ h₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp only [eval_nil, mul_one] at heq
      have hh : h₁ = h₂ := hf₁ (inl_injective hf₁ hf₂ heq)
      exact ⟨rfl, fun i ↦ i.elim0, fun _ ↦ 1, by simp [hh], rfl, fun i ↦ i.elim0⟩
    | cons _ _ =>
      simp only [eval_nil, mul_one] at heq
      exact (eval_not_mem_base_range hf₁ hf₂ (by simp) hr₂ ⟨h₂⁻¹ * h₁, by
        change inl f₁ f₂ (f₁ (h₂⁻¹ * h₁)) = _
        rw [map_mul, map_inv, map_mul, map_inv, heq, inv_mul_cancel_left]⟩).elim
  | cons x t₁ ih =>
    cases l₂ with
    | nil =>
      simp only [eval_nil, mul_one] at heq
      exact (eval_not_mem_base_range hf₁ hf₂ (by simp) hr₁ ⟨h₁⁻¹ * h₂, by
        change inl f₁ f₂ (f₁ (h₁⁻¹ * h₂)) = _
        rw [map_mul, map_inv, map_mul, map_inv, ← heq, inv_mul_cancel_left]⟩).elim
    | cons y t₂ =>
      have heq' : inl f₁ f₂ (f₁ (h₂⁻¹ * h₁)) * eval f₁ f₂ (x :: t₁) = eval f₁ f₂ (y :: t₂) := by
        rw [map_mul, map_inv, map_mul, map_inv, mul_assoc, heq, inv_mul_cancel_left]
      obtain ⟨u₁, hxy, htail⟩ := alternatingReduced_cons_eq_cons hf₁ hf₂ hr₁ hr₂ heq'
      obtain ⟨hlen', hside', u', hu'0, hu'last, hlink'⟩ :=
        ih (h₁ := u₁) (h₂ := 1) (isAlternatingReduced_tail hr₁) (isAlternatingReduced_tail hr₂)
          (by simpa using htail)
      have hlen : (x :: t₁).length = (y :: t₂).length := by simp [hlen']
      have hu0 : u' 0 = u₁ := by simpa using hu'0
      let u : Fin ((x :: t₁).length + 1) → H := Fin.cons (α := fun _ ↦ H) (h₂⁻¹ * h₁) u'
      have hlast : u (Fin.last (x :: t₁).length) = 1 := by
        simpa [u, List.length_cons, ← Fin.succ_last] using hu'last
      refine ⟨hlen, fun i ↦ ?_, u, rfl, hlast, fun i ↦ ?_⟩
      · refine Fin.cases ?_ (fun j ↦ hside' j) i
        rcases hxy with ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩ <;> rfl
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · have hu1 : u (Fin.succ 0) = u₁ := by dsimp only [u]; rw [Fin.cons_succ, hu0]
          change (∃ a b, x = Sum.inl a ∧ y = Sum.inl b ∧
            f₁ (h₂⁻¹ * h₁) * a = b * f₁ (u (Fin.succ 0))) ∨
            (∃ a b, x = Sum.inr a ∧ y = Sum.inr b ∧ f₂ (h₂⁻¹ * h₁) * a = b * f₂ (u (Fin.succ 0)))
          rwa [hu1]
        · have hcast : Fin.cast hlen j.succ = (Fin.cast hlen' j).succ := by ext; rfl
          have h1 : (x :: t₁)[j.succ] = t₁[j] := rfl
          have h2 : (y :: t₂)[(Fin.cast hlen' j).succ] = t₂[Fin.cast hlen' j] := rfl
          simpa only [u, hcast, Fin.castSucc_succ, Fin.cons_succ, h1, h2] using hlink' j

end AmalgProd

/-- The free product `G₁ ∗ G₂` of two finitely presented groups is finitely presented. -/
theorem isFinitelyPresented_coprod [Group.IsFinitelyPresented G₁] [Group.IsFinitelyPresented G₂] :
    Group.IsFinitelyPresented (G₁ ∗ G₂) := Group.IsFinitelyPresented.coprod

/-- `AmalgProd f₁ f₂` of finitely presented `G₁, G₂` over f.g. `H` is finitely presented. -/
theorem isFinitelyPresented_amalgProd [Group.IsFinitelyPresented G₁] [Group.IsFinitelyPresented G₂]
    [hH : Group.FG H] (f₁ : H →* G₁) (f₂ : H →* G₂) :
    Group.IsFinitelyPresented (AmalgProd f₁ f₂) := Group.IsFinitelyPresented.amalgProd f₁ f₂

end AmalgProdCore

/-! ### 2. Effective Alternating Normal Form Reduction and Decidability Corollaries -/

section EffectiveAmalgReduce
open AmalgProd

private def listSplit {α β : Type*} (l : List α) (nilVal : β) (consVal : α → List α → β) : β :=
  match l with | [] => nilVal | x :: t => consVal x t
private lemma computable_listSplit {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → β → List β → σ} (hf : Computable f)
    (hg : Computable g) (hh : Computable fun p : α × β × List β ↦ h p.1 p.2.1 p.2.2) :
    Computable fun a ↦ listSplit (f a) (g a) (h a) :=
  (Computable.option_casesOn (Primrec.list_head?.to_comp.comp hf) hg
    (hh.comp (Computable.fst.pair (Computable.snd.pair
      (Primrec.list_tail.to_comp.comp (hf.comp Computable.fst))))).to₂).of_eq fun a ↦ by
    cases hfa : f a <;> simp [hfa, listSplit]

variable {G₁ : Type u₁} {G₂ : Type u₂} {H : Type u₃} [Group G₁] [Group G₂] [Group H]

/-- Canonical surjection `FreeGroup (Fin n₁ ⊕ Fin n₂) →* AmalgProd f₁ f₂`. -/
@[expose] def amalgSurj {n₁ n₂ : ℕ} (f₁ : H →* G₁) (f₂ : H →* G₂)
    (φ₁ : FreeGroup (Fin n₁) →* G₁) (φ₂ : FreeGroup (Fin n₂) →* G₂) :
    FreeGroup (Fin n₁ ⊕ Fin n₂) →* AmalgProd f₁ f₂ :=
  FreeGroup.lift (Sum.elim (fun i ↦ inl f₁ f₂ (φ₁ (FreeGroup.of i)))
    (fun j ↦ inr f₁ f₂ (φ₂ (FreeGroup.of j))))
/-- Definitional unfolding of `amalgSurj`. -/
theorem amalgSurj_def {n₁ n₂ : ℕ} (f₁ : H →* G₁) (f₂ : H →* G₂)
    (φ₁ : FreeGroup (Fin n₁) →* G₁) (φ₂ : FreeGroup (Fin n₂) →* G₂) :
    amalgSurj f₁ f₂ φ₁ φ₂ = FreeGroup.lift (Sum.elim (fun i ↦ inl f₁ f₂ (φ₁ (FreeGroup.of i)))
      (fun j ↦ inr f₁ f₂ (φ₂ (FreeGroup.of j)))) := rfl
/-- Evaluation of `amalgSurj` on a left generator. -/
@[simp, grind =] theorem amalgSurj_of_inl {n₁ n₂ : ℕ} (f₁ : H →* G₁) (f₂ : H →* G₂)
    (φ₁ : FreeGroup (Fin n₁) →* G₁) (φ₂ : FreeGroup (Fin n₂) →* G₂) (i : Fin n₁) :
    amalgSurj f₁ f₂ φ₁ φ₂ (FreeGroup.of (Sum.inl i)) = inl f₁ f₂ (φ₁ (FreeGroup.of i)) := rfl
/-- Evaluation of `amalgSurj` on a right generator. -/
@[simp, grind =] theorem amalgSurj_of_inr {n₁ n₂ : ℕ} (f₁ : H →* G₁) (f₂ : H →* G₂)
    (φ₁ : FreeGroup (Fin n₁) →* G₁) (φ₂ : FreeGroup (Fin n₂) →* G₂) (j : Fin n₂) :
    amalgSurj f₁ f₂ φ₁ φ₂ (FreeGroup.of (Sum.inr j)) = inr f₁ f₂ (φ₂ (FreeGroup.of j)) := rfl

/-- `amalgSurj` is surjective whenever `φ₁` and `φ₂` are surjective. -/
theorem amalgSurj_surjective {n₁ n₂ : ℕ} {f₁ : H →* G₁} {f₂ : H →* G₂}
    {φ₁ : FreeGroup (Fin n₁) →* G₁} {φ₂ : FreeGroup (Fin n₂) →* G₂}
    (hφ₁ : Function.Surjective φ₁) (hφ₂ : Function.Surjective φ₂) :
    Function.Surjective (amalgSurj f₁ f₂ φ₁ φ₂) := by
  have h1 : (amalgSurj f₁ f₂ φ₁ φ₂).comp (FreeGroup.map Sum.inl) = (inl f₁ f₂).comp φ₁ := by
    ext i; simp
  have h2 : (amalgSurj f₁ f₂ φ₁ φ₂).comp (FreeGroup.map Sum.inr) = (inr f₁ f₂).comp φ₂ := by
    ext j; simp
  intro x
  induction x using AmalgProd.induction_on with
  | inl g₁ => obtain ⟨w, rfl⟩ := hφ₁ g₁; exact ⟨FreeGroup.map Sum.inl w, DFunLike.congr_fun h1 w⟩
  | inr g₂ => obtain ⟨w, rfl⟩ := hφ₂ g₂; exact ⟨FreeGroup.map Sum.inr w, DFunLike.congr_fun h2 w⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂; exact ⟨w₁ * w₂, map_mul _ w₁ w₂⟩

private lemma exists_computable_amalg_lifts {n₁ n₂ : ℕ}
    {φ₁ : FreeGroup (Fin n₁) →* G₁} {φ₂ : FreeGroup (Fin n₂) →* G₂}
    (hφ₁ : Function.Surjective φ₁) (hφ₂ : Function.Surjective φ₂)
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂)
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    [Group.FG H] (hmem₁ : Group.HasDecidableMem (f₁.range : Set G₁))
    (hmem₂ : Group.HasDecidableMem (f₂.range : Set G₂)) :
    ∃ (g₁₂ : FreeGroup (Fin n₁) → FreeGroup (Fin n₂))
      (g₂₁ : FreeGroup (Fin n₂) → FreeGroup (Fin n₁)), Computable g₁₂ ∧ Computable g₂₁ ∧
      (∀ w h, φ₁ w = f₁ h → φ₂ (g₁₂ w) = f₂ h) ∧ (∀ w h, φ₂ w = f₂ h → φ₁ (g₂₁ w) = f₁ h) := by
  have : Group.FG f₁.range := Group.fg_of_surjective f₁.rangeRestrict_surjective
  have : Group.FG f₂.range := Group.fg_of_surjective f₂.rangeRestrict_surjective
  let iso₁₂ : f₁.range →* G₂ := f₂.comp (MonoidHom.ofInjective hf₁).symm.toMonoidHom
  let iso₂₁ : f₂.range →* G₁ := f₁.comp (MonoidHom.ofInjective hf₂).symm.toMonoidHom
  obtain ⟨g₁₂, hg₁₂_c, hg₁₂⟩ := Group.exists_computable_lift_of_fg hφ₁ hφ₂ hWP₁ hmem₁ iso₁₂
  obtain ⟨g₂₁, hg₂₁_c, hg₂₁⟩ := Group.exists_computable_lift_of_fg hφ₂ hφ₁ hWP₂ hmem₂ iso₂₁
  refine ⟨g₁₂, g₂₁, hg₁₂_c, hg₂₁_c, fun w h hw ↦ ?_, fun w h hw ↦ ?_⟩
  · have hm : φ₁ w ∈ f₁.range := ⟨h, hw.symm⟩
    rw [hg₁₂ w hm, show (⟨φ₁ w, hm⟩ : f₁.range) = MonoidHom.ofInjective hf₁ h from Subtype.ext hw]
    simp [iso₁₂]
  · have hm : φ₂ w ∈ f₂.range := ⟨h, hw.symm⟩
    rw [hg₂₁ w hm, show (⟨φ₂ w, hm⟩ : f₂.range) = MonoidHom.ofInjective hf₂ h from Subtype.ext hw]
    simp [iso₂₁]

private def swapState {α β : Type*} (g : α → β) (st : α × List (α ⊕ β)) : β × List (β ⊕ α) :=
  (g st.1, st.2.map Sum.swap)
private lemma computable_swapState {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α → β} (hg : Computable g) : Computable (swapState g) :=
  (hg.comp Computable.fst).pair (Computable.list_map Computable.snd
    (((Computable.sumCasesOn Computable.id (Computable.sumInr.comp Computable.snd).to₂
      (Computable.sumInl.comp Computable.snd).to₂).of_eq
      fun s ↦ by cases s <;> rfl).comp Computable.snd).to₂)

private def prependL {n₁ n₂ : ℕ} (inH₁ : FreeGroup (Fin n₁) → Bool) (u : FreeGroup (Fin n₁))
    (st : FreeGroup (Fin n₁) × List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂))) :
    FreeGroup (Fin n₁) × List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂)) :=
  let u' := u * st.1
  cond (inH₁ u') (u', st.2) <| listSplit st.2 (1, [Sum.inl u']) fun s t ↦
    Sum.casesOn s (fun x ↦ cond (inH₁ (u' * x)) (u' * x, t) (1, Sum.inl (u' * x) :: t))
      (fun y ↦ (1, Sum.inl u' :: Sum.inr y :: t))

private def absorbHead {n₁ n₂ : ℕ} (g₁₂ : FreeGroup (Fin n₁) → FreeGroup (Fin n₂))
    (st : FreeGroup (Fin n₁) × List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂))) :
    FreeGroup (Fin n₁) × List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂)) :=
  listSplit st.2 (st.1, []) fun s t ↦
    Sum.casesOn s (fun x ↦ (1, Sum.inl (st.1 * x) :: t)) (fun y ↦ (1, Sum.inr (g₁₂ st.1 * y) :: t))

private lemma computable_prependL {n₁ n₂ : ℕ} {inH₁ : FreeGroup (Fin n₁) → Bool}
    (hinH₁ : Computable inH₁) : Computable₂ (prependL (n₂ := n₂) inH₁) := by
  let F₁ := FreeGroup (Fin n₁); let F₂ := FreeGroup (Fin n₂); let P := F₁ × (F₁ × List (F₁ ⊕ F₂))
  have hu' : Computable fun p : P ↦ p.1 * p.2.1 :=
    Computable.fst.mul (Computable.fst.comp Computable.snd)
  have hl : Computable fun p : P ↦ p.2.2 := Computable.snd.comp Computable.snd
  have hu'' : Computable fun q : (P × (F₁ ⊕ F₂) × List (F₁ ⊕ F₂)) × F₁ ↦
      (q.1.1.1 * q.1.1.2.1) * q.2 :=
        (hu'.comp (Computable.fst.comp Computable.fst)).mul Computable.snd
  have ht₁ : Computable fun q : (P × (F₁ ⊕ F₂) × List (F₁ ⊕ F₂)) × F₁ ↦ q.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  refine Computable.cond (hinH₁.comp hu') (hu'.pair hl)
    (computable_listSplit hl ((Computable.const (1 : F₁)).pair
      (Computable.list_cons.comp (Computable.sumInl.comp hu') (Computable.const []))) ?_)
  exact Computable.sumCasesOn (Computable.fst.comp Computable.snd)
    (Computable.cond (hinH₁.comp hu'') (hu''.pair ht₁) ((Computable.const (1 : F₁)).pair
      (Computable.list_cons.comp (Computable.sumInl.comp hu'') ht₁))).to₂
    ((Computable.const (1 : F₁)).pair <| Computable.list_cons.comp
      (Computable.sumInl.comp (hu'.comp (Computable.fst.comp Computable.fst)))
      (Computable.list_cons.comp (Computable.sumInr.comp Computable.snd)
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂

private lemma computable_absorbHead {n₁ n₂ : ℕ}
    {g₁₂ : FreeGroup (Fin n₁) → FreeGroup (Fin n₂)} (hg₁₂ : Computable g₁₂) :
    Computable (absorbHead g₁₂) := by
  let F₁ := FreeGroup (Fin n₁)
  refine computable_listSplit Computable.snd (Computable.fst.pair (Computable.const [])) ?_
  exact Computable.sumCasesOn (Computable.fst.comp Computable.snd)
    ((Computable.const (1 : F₁)).pair <| Computable.list_cons.comp
      (Computable.sumInl.comp
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).mul Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
    ((Computable.const (1 : F₁)).pair <| Computable.list_cons.comp
      (Computable.sumInr.comp ((hg₁₂.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst))).mul Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂

private lemma prependL_spec {n₁ n₂ : ℕ} {f₁ : H →* G₁} {f₂ : H →* G₂}
    {φ₁ : FreeGroup (Fin n₁) →* G₁} {φ₂ : FreeGroup (Fin n₂) →* G₂}
    {inH₁ : FreeGroup (Fin n₁) → Bool} (hinH₁ : ∀ u, inH₁ u = true ↔ φ₁ u ∈ f₁.range)
    (u : FreeGroup (Fin n₁))
    (st : FreeGroup (Fin n₁) × List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂)))
    (hred : IsAlternatingReduced f₁ f₂ (st.2.map (Sum.map φ₁ φ₂))) :
    let st' := prependL inH₁ u st
    inl f₁ f₂ (φ₁ st'.1) * eval f₁ f₂ (st'.2.map (Sum.map φ₁ φ₂)) =
      inl f₁ f₂ (φ₁ u) * (inl f₁ f₂ (φ₁ st.1) * eval f₁ f₂ (st.2.map (Sum.map φ₁ φ₂))) ∧
    IsAlternatingReduced f₁ f₂ (st'.2.map (Sum.map φ₁ φ₂)) ∧ φ₁ st'.1 ∈ f₁.range := by
  rcases st with ⟨h₀, l⟩; dsimp only [prependL]
  cases hc : inH₁ (u * h₀)
  · simp only [Bool.cond_false]
    have hnot : φ₁ (u * h₀) ∉ f₁.range := fun hm ↦ absurd ((hinH₁ _).mpr hm) (by simp [hc])
    cases l with
    | nil =>
      dsimp only [listSplit]; exact ⟨by simp [map_mul], ⟨by simp, by simpa using hnot⟩, by simp⟩
    | cons s t =>
      cases s with
      | inl x =>
        dsimp only [listSplit]
        cases hc2 : inH₁ (u * h₀ * x)
        · simp only [Bool.cond_false]
          have hnot2 : φ₁ (u * h₀ * x) ∉ f₁.range :=
            fun hm ↦ absurd ((hinH₁ _).mpr hm) (by simp [hc2])
          exact ⟨by simp [map_mul, mul_assoc],
            isAlternatingReduced_replace_head hred rfl (by simpa using hnot2), by simp⟩
        · simp only [Bool.cond_true]
          exact ⟨by simp [map_mul, mul_assoc], isAlternatingReduced_tail hred, (hinH₁ _).mp hc2⟩
      | inr y =>
        dsimp only [listSplit]
        exact ⟨by simp [map_mul, mul_assoc],
          ⟨List.isChain_cons_cons.mpr ⟨by simp, hred.1⟩,
            fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hnot) (hred.2 z)⟩, by simp⟩
  · simp only [Bool.cond_true]; exact ⟨by simp [map_mul, mul_assoc], hred, (hinH₁ _).mp hc⟩

private lemma swapState_spec {n₁ n₂ : ℕ} {f₁ : H →* G₁} {f₂ : H →* G₂}
    {φ₁ : FreeGroup (Fin n₁) →* G₁} {φ₂ : FreeGroup (Fin n₂) →* G₂}
    {g₁₂ : FreeGroup (Fin n₁) → FreeGroup (Fin n₂)}
    (hg₁₂ : ∀ u h, φ₁ u = f₁ h → φ₂ (g₁₂ u) = f₂ h)
    (st : FreeGroup (Fin n₁) × List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂)))
    (hred : IsAlternatingReduced f₁ f₂ (st.2.map (Sum.map φ₁ φ₂))) (hbase : φ₁ st.1 ∈ f₁.range) :
    let st' := swapState g₁₂ st
    inl f₂ f₁ (φ₂ st'.1) * eval f₂ f₁ (st'.2.map (Sum.map φ₂ φ₁)) =
      swap f₁ f₂ (inl f₁ f₂ (φ₁ st.1) * eval f₁ f₂ (st.2.map (Sum.map φ₁ φ₂))) ∧
    IsAlternatingReduced f₂ f₁ (st'.2.map (Sum.map φ₂ φ₁)) ∧ φ₂ st'.1 ∈ f₂.range := by
  obtain ⟨h, hh⟩ := hbase; have hg : φ₂ (g₁₂ st.1) = f₂ h := hg₁₂ st.1 h hh.symm
  have hmap : (st.2.map Sum.swap).map (Sum.map φ₂ φ₁) =
    (st.2.map (Sum.map φ₁ φ₂)).map Sum.swap := by
    simp only [List.map_map]; congr 1; ext s; cases s <;> rfl
  refine ⟨?_, hmap ▸ isAlternatingReduced_map_swap hred, ⟨h, hg.symm⟩⟩
  dsimp only [swapState]
  rw [hmap, map_mul, ← hh, swap_inl, ← inl_apply_eq_inr f₂ f₁ h, ← hg, swap_eval]

private lemma absorbHead_spec {n₁ n₂ : ℕ} {f₁ : H →* G₁} {f₂ : H →* G₂}
    {φ₁ : FreeGroup (Fin n₁) →* G₁} {φ₂ : FreeGroup (Fin n₂) →* G₂}
    {g₁₂ : FreeGroup (Fin n₁) → FreeGroup (Fin n₂)}
    (hg₁₂ : ∀ u h, φ₁ u = f₁ h → φ₂ (g₁₂ u) = f₂ h)
    (st : FreeGroup (Fin n₁) × List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂)))
    (hred : IsAlternatingReduced f₁ f₂ (st.2.map (Sum.map φ₁ φ₂))) (hbase : φ₁ st.1 ∈ f₁.range) :
    let st' := absorbHead g₁₂ st
    inl f₁ f₂ (φ₁ st'.1) * eval f₁ f₂ (st'.2.map (Sum.map φ₁ φ₂)) =
      inl f₁ f₂ (φ₁ st.1) * eval f₁ f₂ (st.2.map (Sum.map φ₁ φ₂)) ∧
    IsAlternatingReduced f₁ f₂ (st'.2.map (Sum.map φ₁ φ₂)) ∧
    (st'.2 = [] → φ₁ st'.1 ∈ f₁.range) ∧ (st'.2 ≠ [] → st'.1 = 1) := by
  rcases st with ⟨h₀, l⟩; obtain ⟨h, hh⟩ := hbase
  cases l with
  | nil => exact ⟨rfl, hred, fun _ ↦ ⟨h, hh⟩, by simp [absorbHead, listSplit]⟩
  | cons s t =>
    cases s with
    | inl x =>
      have hnot : φ₁ (h₀ * x) ∉ f₁.range := fun hm ↦ by
        have hx : φ₁ x ∉ f₁.range := by simpa using hred.2 _ (List.mem_cons_self ..)
        rw [map_mul, ← hh] at hm
        exact hx (by simpa [mul_assoc] using mul_mem (inv_mem (⟨h, rfl⟩ : f₁ h ∈ f₁.range)) hm)
      exact ⟨by simp [absorbHead, listSplit, map_mul, mul_assoc],
        isAlternatingReduced_replace_head hred rfl (by simpa using hnot),
        by simp [absorbHead, listSplit], fun _ ↦ rfl⟩
    | inr y =>
      have hg0 : φ₂ (g₁₂ h₀) = f₂ h := hg₁₂ h₀ h hh.symm
      have hnot : φ₂ (g₁₂ h₀ * y) ∉ f₂.range := fun hm ↦ by
        have hy : φ₂ y ∉ f₂.range := by simpa using hred.2 _ (List.mem_cons_self ..)
        rw [map_mul, hg0] at hm
        exact hy (by simpa [mul_assoc] using mul_mem (inv_mem (⟨h, rfl⟩ : f₂ h ∈ f₂.range)) hm)
      refine ⟨?_, isAlternatingReduced_replace_head hred rfl (by simpa using hnot),
        by simp [absorbHead, listSplit], fun _ ↦ rfl⟩
      simp only [absorbHead, listSplit, List.map_cons, Sum.map_inr, eval_cons,
        Sum.elim_inr, map_one, one_mul, map_mul, hg0, ← hh, inl_apply_eq_inr, mul_assoc]

/-- **Effective alternating normal-form reduction**: total computable reducer from
`FreeGroup (Fin n₁ ⊕ Fin n₂)` to alternating reduced forms in `AmalgProd f₁ f₂`. -/
theorem exists_computable_amalgReduce {n₁ n₂ : ℕ}
    {φ₁ : FreeGroup (Fin n₁) →* G₁} {φ₂ : FreeGroup (Fin n₂) →* G₂}
    (hφ₁ : Function.Surjective φ₁) (hφ₂ : Function.Surjective φ₂)
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂)
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    [Group.FG H] (hmem₁ : Group.HasDecidableMem (f₁.range : Set G₁))
    (hmem₂ : Group.HasDecidableMem (f₂.range : Set G₂)) :
    ∃ red : FreeGroup (Fin n₁ ⊕ Fin n₂) →
        FreeGroup (Fin n₁) × List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂)),
      Computable red ∧ ∀ w : FreeGroup (Fin n₁ ⊕ Fin n₂),
        inl f₁ f₂ (φ₁ (red w).1) * eval f₁ f₂ ((red w).2.map (Sum.map φ₁ φ₂)) =
          amalgSurj f₁ f₂ φ₁ φ₂ w ∧
        IsAlternatingReduced f₁ f₂ ((red w).2.map (Sum.map φ₁ φ₂)) ∧
        ((red w).2 = [] → φ₁ (red w).1 ∈ f₁.range) ∧ ((red w).2 ≠ [] → (red w).1 = 1) := by
  classical
  obtain ⟨g₁₂, g₂₁, hg₁₂_c, hg₂₁_c, hg₁₂, hg₂₁⟩ :=
    exists_computable_amalg_lifts hφ₁ hφ₂ hWP₁ hWP₂ hf₁ hf₂ hmem₁ hmem₂
  let inH₁ := fun u : FreeGroup (Fin n₁) ↦ decide (φ₁ u ∈ f₁.range)
  let inH₂ := fun v : FreeGroup (Fin n₂) ↦ decide (φ₂ v ∈ f₂.range)
  have hinH₁_c : Computable inH₁ := ((Group.hasDecidableMem_iff_of_surjective hφ₁).mp hmem₁).decide
  have hinH₂_c : Computable inH₂ := ((Group.hasDecidableMem_iff_of_surjective hφ₂).mp hmem₂).decide
  let St := FreeGroup (Fin n₁) × List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂))
  let step : St → ((Fin n₁ ⊕ Fin n₂) × Bool) → St := fun st p ↦
    Sum.casesOn p.1 (fun i ↦ prependL inH₁ (cond p.2 (FreeGroup.of i) (FreeGroup.of i)⁻¹) st)
      (fun j ↦ swapState g₂₁
        (prependL inH₂ (cond p.2 (FreeGroup.of j) (FreeGroup.of j)⁻¹) (swapState g₁₂ st)))
  have hstep_c : Computable₂ step := Computable.sumCasesOn (Computable.fst.comp Computable.snd)
    ((computable_prependL (n₂ := n₂) hinH₁_c).comp
      (Computable.cond (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (FreeGroup.computable_of.comp Computable.snd)
        (FreeGroup.computable_of.comp Computable.snd).inv) (Computable.fst.comp Computable.fst)).to₂
    ((computable_swapState hg₂₁_c).comp <| (computable_prependL (n₂ := n₁) hinH₂_c).comp
      (Computable.cond (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (FreeGroup.computable_of.comp Computable.snd)
        (FreeGroup.computable_of.comp Computable.snd).inv)
      ((computable_swapState hg₁₂_c).comp (Computable.fst.comp Computable.fst))).to₂
  let redRaw := fun w : FreeGroup (Fin n₁ ⊕ Fin n₂) ↦ w.primToWord.reverse.foldl step (1, [])
  refine ⟨fun w ↦ absorbHead g₁₂ (redRaw w),
    (computable_absorbHead hg₁₂_c).comp <|
      Computable.list_foldl (Computable.list_reverse.comp FreeGroup.computable_primToWord)
        (Computable.const (1, [])) (hstep_c.comp (Computable.fst.comp Computable.snd)
          (Computable.snd.comp Computable.snd)).to₂, fun w ↦ ?_⟩
  suffices hL : ∀ L : List ((Fin n₁ ⊕ Fin n₂) × Bool),
      let st := L.reverse.foldl step (1, [])
      inl f₁ f₂ (φ₁ st.1) * eval f₁ f₂ (st.2.map (Sum.map φ₁ φ₂)) =
        amalgSurj f₁ f₂ φ₁ φ₂ (FreeGroup.mk L) ∧
      IsAlternatingReduced f₁ f₂ (st.2.map (Sum.map φ₁ φ₂)) ∧ φ₁ st.1 ∈ f₁.range by
    obtain ⟨he, hr, hb⟩ := hL w.primToWord; rw [FreeGroup.mk_primToWord] at he
    have hab := absorbHead_spec hg₁₂ (redRaw w) hr hb
    exact ⟨hab.1.trans he, hab.2.1, hab.2.2.1, hab.2.2.2⟩
  intro L
  induction L with
  | nil => exact ⟨by change inl f₁ f₂ (φ₁ 1) * eval f₁ f₂ [] = amalgSurj f₁ f₂ φ₁ φ₂ 1; simp,
      by simp, by simp⟩
  | cons p L' ih =>
    rcases ih with ⟨heval, hred, hbase⟩
    have hfold : (p :: L').reverse.foldl step (1, []) = step (L'.reverse.foldl step (1, [])) p := by
      simp [List.reverse_cons, List.foldl_append]
    have hmk : FreeGroup.mk (p :: L') = FreeGroup.mk [p] * FreeGroup.mk L' := rfl
    rcases p with ⟨i | j, b⟩
    · have hlet : amalgSurj f₁ f₂ φ₁ φ₂ (FreeGroup.mk [(Sum.inl i, b)]) =
          inl f₁ f₂ (φ₁ (cond b (FreeGroup.of i) (FreeGroup.of i)⁻¹)) := by
        cases b; · change amalgSurj f₁ f₂ φ₁ φ₂ (FreeGroup.of (Sum.inl i))⁻¹ = _; simp
        · rfl
      have hsp := prependL_spec (inH₁ := inH₁) (fun _ ↦ by simp [inH₁])
        (cond b (FreeGroup.of i) (FreeGroup.of i)⁻¹) (L'.reverse.foldl step (1, [])) hred
      rw [hfold]; exact ⟨by rw [hsp.1, hmk, map_mul, hlet, heval], hsp.2.1, hsp.2.2⟩
    · have hlet : amalgSurj f₁ f₂ φ₁ φ₂ (FreeGroup.mk [(Sum.inr j, b)]) =
          inr f₁ f₂ (φ₂ (cond b (FreeGroup.of j) (FreeGroup.of j)⁻¹)) := by
        cases b; · change amalgSurj f₁ f₂ φ₁ φ₂ (FreeGroup.of (Sum.inr j))⁻¹ = _; simp
        · rfl
      have hs1 := swapState_spec hg₁₂ (L'.reverse.foldl step (1, [])) hred hbase
      have hs2 := prependL_spec (inH₁ := inH₂) (fun _ ↦ by simp [inH₂])
        (cond b (FreeGroup.of j) (FreeGroup.of j)⁻¹) _ hs1.2.1
      have hs3 := swapState_spec hg₂₁ _ hs2.2.1 hs2.2.2
      rw [hfold]; refine ⟨?_, hs3.2.1, hs3.2.2⟩
      have hsw : ∀ z, swap f₂ f₁ (swap f₁ f₂ z) = z := (swap f₁ f₂).symm_apply_apply
      rw [hs3.1, hs2.1, hs1.1, map_mul, swap_inl, hsw, hmk, map_mul, hlet, heval]

/-- `AmalgProd f₁ f₂` has solvable word problem under decidable amalgamated-subgroup hypotheses. -/
theorem hasSolvableWordProblem_amalgProd
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂)
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    [Group.FG H] (hmem₁ : Group.HasDecidableMem (f₁.range : Set G₁))
    (hmem₂ : Group.HasDecidableMem (f₂.range : Set G₂)) :
    Group.HasSolvableWordProblem (AmalgProd f₁ f₂) := by
  have ⟨n₁, φ₁, hφ₁, hwp₁⟩ := hWP₁; have ⟨n₂, φ₂, hφ₂, _⟩ := hWP₂
  obtain ⟨red, hred_c, hred⟩ := exists_computable_amalgReduce hφ₁ hφ₂ hWP₁ hWP₂ hf₁ hf₂ hmem₁ hmem₂
  rw [Group.hasSolvableWordProblem_iff_of_surjective (amalgSurj_surjective hφ₁ hφ₂)]
  refine (((Computable.snd.comp hred_c).computablePred_eq (Computable.const [])).and
    (ComputablePred.computable_of_manyOneReducible
      ⟨fun w ↦ (red w).1, Computable.fst.comp hred_c, fun _ ↦ Iff.rfl⟩ hwp₁)).of_eq fun w ↦ ?_
  obtain ⟨heval, harnf, _, hne⟩ := hred w
  refine ⟨fun ⟨hnil, hone⟩ ↦ by rw [← heval, hnil, hone]; simp, fun hw ↦ ?_⟩
  have hnil : (red w).2 = [] := by
    by_contra hne'
    have h1' := hne hne'; rw [h1', map_one, map_one, one_mul, hw] at heval
    exact eval_not_mem_base_range hf₁ hf₂ (by simp [hne']) harnf (heval ▸ one_mem _)
  refine ⟨hnil, inl_injective hf₁ hf₂ ?_⟩
  rw [hnil, List.map_nil, eval_nil, mul_one, hw] at heval; simpa using heval

/-- The amalgamated base `((AmalgProd.inl f₁ f₂).comp f₁).range` has decidable membership. -/
theorem hasDecidableMem_amalgProd_base_range
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂)
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    [Group.FG H] (hmem₁ : Group.HasDecidableMem (f₁.range : Set G₁))
    (hmem₂ : Group.HasDecidableMem (f₂.range : Set G₂)) :
    Group.HasDecidableMem (((inl f₁ f₂).comp f₁).range : Set (AmalgProd f₁ f₂)) := by
  have ⟨n₁, φ₁, hφ₁, _⟩ := hWP₁; have ⟨n₂, φ₂, hφ₂, _⟩ := hWP₂
  obtain ⟨red, hred_c, hred⟩ := exists_computable_amalgReduce hφ₁ hφ₂ hWP₁ hWP₂ hf₁ hf₂ hmem₁ hmem₂
  rw [Group.hasDecidableMem_iff_of_surjective (amalgSurj_surjective hφ₁ hφ₂)]
  refine ((Computable.snd.comp hred_c).computablePred_eq (Computable.const [])).of_eq fun w ↦ ?_
  obtain ⟨heval, harnf, hnil, hne⟩ := hred w
  refine ⟨fun hnil' ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨h, hh⟩ := hnil hnil'
    exact ⟨h, by change inl f₁ f₂ (f₁ h) = _; rw [hh, ← heval, hnil']; simp⟩
  · by_contra hne'
    have h1' := hne hne'; rw [h1', map_one, map_one, one_mul] at heval
    exact eval_not_mem_base_range hf₁ hf₂ (by simp [hne']) harnf (heval ▸ hw)

/-- The left factor `(AmalgProd.inl f₁ f₂).range` has decidable membership in `AmalgProd f₁ f₂`. -/
theorem hasDecidableMem_amalgProd_inl_range
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂)
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    [Group.FG H] (hmem₁ : Group.HasDecidableMem (f₁.range : Set G₁))
    (hmem₂ : Group.HasDecidableMem (f₂.range : Set G₂)) :
    Group.HasDecidableMem ((inl f₁ f₂).range : Set (AmalgProd f₁ f₂)) := by
  have ⟨n₁, φ₁, hφ₁, _⟩ := hWP₁; have ⟨n₂, φ₂, hφ₂, _⟩ := hWP₂
  obtain ⟨red, hred_c, hred⟩ := exists_computable_amalgReduce hφ₁ hφ₂ hWP₁ hWP₂ hf₁ hf₂ hmem₁ hmem₂
  rw [Group.hasDecidableMem_iff_of_surjective (amalgSurj_surjective hφ₁ hφ₂)]
  have hnil_c : ComputablePred fun w : FreeGroup (Fin n₁ ⊕ Fin n₂) ↦ (red w).2 = [] :=
    (Computable.snd.comp hred_c).computablePred_eq (Computable.const [])
  have hlen1_c : ComputablePred fun w : FreeGroup (Fin n₁ ⊕ Fin n₂) ↦ (red w).2.length = 1 :=
    (Computable.list_length.comp (Computable.snd.comp hred_c)).computablePred_eq
      (Computable.const 1)
  have hisL : Computable (Sum.isLeft : FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂) → Bool) :=
    (Computable.sumCasesOn Computable.id (Computable.const true).to₂
      (Computable.const false).to₂).of_eq fun s ↦ by cases s <;> rfl
  have hheadL_c : ComputablePred fun w : FreeGroup (Fin n₁ ⊕ Fin n₂) ↦
      (red w).2.head?.map Sum.isLeft = some true :=
    (Computable.option_map (Primrec.list_head?.to_comp.comp (Computable.snd.comp hred_c))
      (hisL.comp Computable.snd).to₂).computablePred_eq (Computable.const (some true))
  refine (hnil_c.not.and (hlen1_c.and hheadL_c).not).not.of_eq fun w ↦ ?_
  rw [not_and_or, not_not, not_not]
  obtain ⟨heval, harnf, hnil, hne⟩ := hred w
  refine ⟨?_, ?_⟩
  · rintro (hnil' | ⟨hlen1, hhead⟩)
    · exact ⟨φ₁ (red w).1, by rw [← heval, hnil']; simp⟩
    · rcases List.length_eq_one_iff.mp hlen1 with ⟨s, hs⟩
      have h1' := hne (by simp [hs])
      cases s with | inl x => exact ⟨φ₁ x, by simp [← heval, hs, h1']⟩ | inr _ => simp [hs] at hhead
  · rintro ⟨g₁, hg₁⟩
    by_cases hmem : g₁ ∈ f₁.range
    · left; by_contra hne'
      have h1' := hne hne'; rw [h1', map_one, map_one, one_mul, ← hg₁] at heval
      obtain ⟨h, hh⟩ := hmem
      exact eval_not_mem_base_range hf₁ hf₂ (by simp [hne']) harnf
        ⟨h, by simpa [hh] using heval.symm⟩
    · right
      have hne' : (red w).2 ≠ [] := fun hnil' ↦ by
        obtain ⟨h, hh⟩ := hnil hnil'
        rw [hnil', List.map_nil, eval_nil, mul_one, ← hg₁] at heval
        exact hmem ⟨h, hh.trans (inl_injective hf₁ hf₂ heval)⟩
      have h1' := hne hne'; rw [h1', map_one, map_one, one_mul] at heval
      obtain ⟨hlen, hside, _⟩ := alternatingReduced_unique hf₁ hf₂ (h₁ := 1) (h₂ := 1)
        harnf (⟨by simp, by simpa using hmem⟩ : IsAlternatingReduced f₁ f₂ [Sum.inl g₁])
        (by simp [heval, hg₁])
      have hlen1 : (red w).2.length = 1 := by simpa using hlen
      rcases List.length_eq_one_iff.mp hlen1 with ⟨s, hs⟩
      have hs0 := hside ⟨0, by simp [hs]⟩
      cases s with | inl _ => exact ⟨hlen1, by simp [hs]⟩ | inr _ => simp [hs] at hs0

private lemma hasDecidableMem_range_of_mulEquiv {A B C : Type*} [Group A] [Group B] [Group C]
    (e : A ≃* B) {g : C →* A} {g' : C →* B} (hcomp : ∀ c, e (g c) = g' c)
    (hg : Group.HasDecidableMem (g.range : Set A)) : Group.HasDecidableMem (g'.range : Set B) := by
  have himg : e '' (g.range : Set A) = (g'.range : Set B) := by
    ext x
    exact ⟨fun ⟨_, ⟨c, rfl⟩, hx⟩ ↦ ⟨c, by rw [← hcomp, hx]⟩,
      fun ⟨c, hc⟩ ↦ ⟨g c, ⟨c, rfl⟩, by rw [hcomp, hc]⟩⟩
  rw [← himg]; exact hg.of_mulEquiv e

/-- The right factor `(AmalgProd.inr f₁ f₂).range` has decidable membership in `AmalgProd f₁ f₂`. -/
theorem hasDecidableMem_amalgProd_inr_range
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂)
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    [Group.FG H] (hmem₁ : Group.HasDecidableMem (f₁.range : Set G₁))
    (hmem₂ : Group.HasDecidableMem (f₂.range : Set G₂)) :
    Group.HasDecidableMem ((AmalgProd.inr f₁ f₂).range : Set (AmalgProd f₁ f₂)) :=
  hasDecidableMem_range_of_mulEquiv (AmalgProd.swap f₂ f₁) (fun _ ↦ by simp)
    (hasDecidableMem_amalgProd_inl_range hWP₂ hWP₁ hf₂ hf₁ hmem₂ hmem₁)

private noncomputable def coprodEquivAmalgProdPUnit (A : Type u₁) (B : Type u₂)
    [Group A] [Group B] :
    (A ∗ B) ≃* AmalgProd (1 : PUnit.{1} →* A) (1 : PUnit.{1} →* B) :=
  let toA := Monoid.Coprod.lift (AmalgProd.inl (1 : PUnit.{1} →* A) (1 : PUnit.{1} →* B))
    (AmalgProd.inr 1 1)
  let ofA := AmalgProd.lift (f₁ := (1 : PUnit.{1} →* A)) (f₂ := (1 : PUnit.{1} →* B))
    Monoid.Coprod.inl Monoid.Coprod.inr (by ext; simp)
  { toFun := toA, invFun := ofA, map_mul' := map_mul toA
    left_inv := DFunLike.congr_fun (Monoid.Coprod.hom_ext (f := ofA.comp toA) (g := MonoidHom.id _)
      (by ext; simp [toA, ofA]) (by ext; simp [toA, ofA]))
    right_inv := DFunLike.congr_fun (AmalgProd.hom_ext (φ := toA.comp ofA) (ψ := MonoidHom.id _)
      (by ext; simp [toA, ofA]) (by ext; simp [toA, ofA])) }

private lemma punit_amalg_hyps (G : Type*) [Group G] (hWP : Group.HasSolvableWordProblem G) :
    Group.FG PUnit.{1} ∧
      Group.HasDecidableMem (((1 : PUnit.{1} →* G).range : Subgroup G) : Set G) := by
  refine ⟨Group.fg_iff.mpr ⟨∅, by ext x; simp, Set.finite_empty⟩, ?_⟩
  rw [show (((1 : PUnit.{1} →* G).range : Subgroup G) : Set G) = {1} by ext; simp]
  exact Group.hasDecidableMem_singleton_one_iff.mpr hWP

/-- The free product `G₁ ∗ G₂` of groups with solvable word problem has solvable word problem. -/
theorem hasSolvableWordProblem_coprod
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂) :
    Group.HasSolvableWordProblem (G₁ ∗ G₂) := by
  obtain ⟨_, hm₁⟩ := punit_amalg_hyps G₁ hWP₁; obtain ⟨_, hm₂⟩ := punit_amalg_hyps G₂ hWP₂
  exact (coprodEquivAmalgProdPUnit G₁ G₂).hasSolvableWordProblem_iff.mpr
    (hasSolvableWordProblem_amalgProd hWP₁ hWP₂ (Function.injective_of_subsingleton _)
      (Function.injective_of_subsingleton _) hm₁ hm₂)

/-- The left factor `Monoid.Coprod.inl.range` has decidable membership in `G₁ ∗ G₂`. -/
theorem hasDecidableMem_coprod_inl_range
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂) :
    Group.HasDecidableMem ((Monoid.Coprod.inl : G₁ →* G₁ ∗ G₂).range : Set (G₁ ∗ G₂)) := by
  obtain ⟨_, hm₁⟩ := punit_amalg_hyps G₁ hWP₁; obtain ⟨_, hm₂⟩ := punit_amalg_hyps G₂ hWP₂
  exact hasDecidableMem_range_of_mulEquiv (coprodEquivAmalgProdPUnit G₁ G₂).symm
    (fun _ ↦ by simp [coprodEquivAmalgProdPUnit])
    (hasDecidableMem_amalgProd_inl_range hWP₁ hWP₂ (Function.injective_of_subsingleton _)
      (Function.injective_of_subsingleton _) hm₁ hm₂)

/-- The right factor `Monoid.Coprod.inr.range` has decidable membership in `G₁ ∗ G₂`. -/
theorem hasDecidableMem_coprod_inr_range
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂) :
    Group.HasDecidableMem ((Monoid.Coprod.inr : G₂ →* G₁ ∗ G₂).range : Set (G₁ ∗ G₂)) := by
  obtain ⟨_, hm₁⟩ := punit_amalg_hyps G₁ hWP₁; obtain ⟨_, hm₂⟩ := punit_amalg_hyps G₂ hWP₂
  exact hasDecidableMem_range_of_mulEquiv (coprodEquivAmalgProdPUnit G₁ G₂).symm
    (fun _ ↦ by simp [coprodEquivAmalgProdPUnit])
    (hasDecidableMem_amalgProd_inr_range hWP₁ hWP₂ (Function.injective_of_subsingleton _)
      (Function.injective_of_subsingleton _) hm₁ hm₂)

end EffectiveAmalgReduce

/-! ### 3. Greedy Subgroup-Join Membership Theorem -/

section GreedySubgroupJoin
open AmalgProd
variable {G₁ : Type u₁} {G₂ : Type u₂} {H : Type u₃} [Group G₁] [Group G₂] [Group H]

private def InSupReduced (f₁ : H →* G₁) (f₂ : H →* G₂)
    (D₁ : Subgroup G₁) (D₂ : Subgroup G₂) (H₀ : Subgroup H) (x : AmalgProd f₁ f₂) : Prop :=
  ∃ (h : H) (l : List (G₁ ⊕ G₂)), h ∈ H₀ ∧ IsAlternatingReduced f₁ f₂ l ∧
    (∀ s ∈ l, Sum.elim (· ∈ D₁) (· ∈ D₂) s) ∧ inl f₁ f₂ (f₁ h) * eval f₁ f₂ l = x

private lemma inSupReduced_mul_inl {f₁ : H →* G₁} {f₂ : H →* G₂}
    {D₁ : Subgroup G₁} {D₂ : Subgroup G₂} {H₀ : Subgroup H}
    (hD₁_inf : D₁ ⊓ f₁.range = H₀.map f₁) {d₁ : G₁} (hd₁ : d₁ ∈ D₁) {y : AmalgProd f₁ f₂}
    (hy : InSupReduced f₁ f₂ D₁ D₂ H₀ y) : InSupReduced f₁ f₂ D₁ D₂ H₀ (inl f₁ f₂ d₁ * y) := by
  obtain ⟨h, l, hh, hred, hlD, rfl⟩ := hy
  have ha₀ : d₁ * f₁ h ∈ D₁ := mul_mem hd₁ (show f₁ h ∈ D₁ ⊓ f₁.range from hD₁_inf ▸ ⟨h, hh, rfl⟩).1
  cases l with
  | nil =>
    by_cases hm : d₁ * f₁ h ∈ f₁.range
    · obtain ⟨h', hh', heq⟩ : d₁ * f₁ h ∈ H₀.map f₁ := hD₁_inf ▸ ⟨ha₀, hm⟩
      exact ⟨h', [], hh', by simp, by simp, by simp [heq, map_mul]⟩
    · exact ⟨1, [Sum.inl (d₁ * f₁ h)], one_mem _, ⟨by simp, by simpa using hm⟩,
        by simp [ha₀], by simp [map_mul]⟩
  | cons s t =>
    cases s with
    | inl a =>
      have ha' : d₁ * f₁ h * a ∈ D₁ := mul_mem ha₀ (hlD _ (List.mem_cons_self ..))
      by_cases hm : d₁ * f₁ h * a ∈ f₁.range
      · obtain ⟨h', hh', heq⟩ : d₁ * f₁ h * a ∈ H₀.map f₁ := hD₁_inf ▸ ⟨ha', hm⟩
        exact ⟨h', t, hh', isAlternatingReduced_tail hred,
          fun z hz ↦ hlD z (List.mem_cons_of_mem _ hz), by simp [heq, map_mul, mul_assoc]⟩
      · exact ⟨1, Sum.inl (d₁ * f₁ h * a) :: t, one_mem _,
          isAlternatingReduced_replace_head hred rfl hm, fun z hz ↦ (List.mem_cons.mp hz).elim
            (· ▸ ha') (fun hz ↦ hlD z (List.mem_cons_of_mem _ hz)), by simp [map_mul, mul_assoc]⟩
    | inr b =>
      by_cases hm : d₁ * f₁ h ∈ f₁.range
      · obtain ⟨h', hh', heq⟩ : d₁ * f₁ h ∈ H₀.map f₁ := hD₁_inf ▸ ⟨ha₀, hm⟩
        exact ⟨h', Sum.inr b :: t, hh', hred, hlD, by simp [heq, map_mul, mul_assoc]⟩
      · exact ⟨1, Sum.inl (d₁ * f₁ h) :: Sum.inr b :: t, one_mem _,
          ⟨List.isChain_cons_cons.mpr ⟨by simp, hred.1⟩,
            fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hm) (hred.2 z)⟩,
          fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ ha₀) (hlD z), by simp [map_mul, mul_assoc]⟩

private lemma inSupReduced_swap {f₁ : H →* G₁} {f₂ : H →* G₂}
    {D₁ : Subgroup G₁} {D₂ : Subgroup G₂} {H₀ : Subgroup H} {x : AmalgProd f₁ f₂}
    (hx : InSupReduced f₁ f₂ D₁ D₂ H₀ x) : InSupReduced f₂ f₁ D₂ D₁ H₀ (swap f₁ f₂ x) := by
  obtain ⟨h, l, hh, hred, hlD, rfl⟩ := hx
  refine ⟨h, l.map Sum.swap, hh, isAlternatingReduced_map_swap hred, fun s hs ↦ ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs; cases y <;> exact hlD _ hy
  · rw [map_mul, swap_inl, ← inl_apply_eq_inr f₂ f₁ h, swap_eval]

private lemma mem_sup_iff_inSupReduced {f₁ : H →* G₁} {f₂ : H →* G₂}
    {D₁ : Subgroup G₁} {D₂ : Subgroup G₂} {H₀ : Subgroup H}
    (hD₁_inf : D₁ ⊓ f₁.range = H₀.map f₁) (hD₂_inf : D₂ ⊓ f₂.range = H₀.map f₂)
    (x : AmalgProd f₁ f₂) :
    x ∈ D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂) ↔ InSupReduced f₁ f₂ D₁ D₂ H₀ x := by
  constructor
  · intro hx
    have hmulR : ∀ d₂ ∈ D₂, ∀ y, InSupReduced f₁ f₂ D₁ D₂ H₀ y →
        InSupReduced f₁ f₂ D₁ D₂ H₀ (inr f₁ f₂ d₂ * y) := fun d₂ hd₂ y hy ↦ by
      have hS2 := inSupReduced_swap (inSupReduced_mul_inl hD₂_inf hd₂ (inSupReduced_swap hy))
      have hback : swap f₂ f₁ (inl f₂ f₁ d₂ * swap f₁ f₂ y) = inr f₁ f₂ d₂ * y := by
        rw [map_mul, swap_inl]; congr 1; exact (swap f₁ f₂).symm_apply_apply y
      exact hback ▸ hS2
    let K : Subgroup (AmalgProd f₁ f₂) :=
      { carrier := {g | (∀ y, InSupReduced f₁ f₂ D₁ D₂ H₀ y → InSupReduced f₁ f₂ D₁ D₂ H₀ (g * y)) ∧
          (∀ y, InSupReduced f₁ f₂ D₁ D₂ H₀ y → InSupReduced f₁ f₂ D₁ D₂ H₀ (g⁻¹ * y))}
        one_mem' := ⟨fun _ hy ↦ by simpa using hy, fun _ hy ↦ by simpa using hy⟩
        mul_mem' := fun ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ ↦
          ⟨fun y hy ↦ by rw [mul_assoc]; exact ha₁ _ (hb₁ y hy),
            fun y hy ↦ by rw [mul_inv_rev, mul_assoc]; exact hb₂ _ (ha₂ y hy)⟩
        inv_mem' := fun ⟨ha₁, ha₂⟩ ↦ ⟨ha₂, fun y hy ↦ by simpa using ha₁ y hy⟩ }
    have hDK : D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂) ≤ K := sup_le
      (by rintro _ ⟨d₁, hd₁, rfl⟩; exact ⟨fun _ ↦ inSupReduced_mul_inl hD₁_inf hd₁,
        fun _ hy ↦ by rw [← map_inv]; exact inSupReduced_mul_inl hD₁_inf (inv_mem hd₁) hy⟩)
      (by rintro _ ⟨d₂, hd₂, rfl⟩; exact ⟨hmulR d₂ hd₂,
        fun _ hy ↦ by rw [← map_inv]; exact hmulR d₂⁻¹ (inv_mem hd₂) _ hy⟩)
    simpa using (hDK hx).1 1 ⟨1, [], one_mem _, by simp, by simp,
      by simp⟩
  · rintro ⟨h, l, hh, -, hlD, rfl⟩
    have hf₁h : f₁ h ∈ D₁ := (show f₁ h ∈ D₁ ⊓ f₁.range from hD₁_inf ▸ ⟨h, hh, rfl⟩).1
    refine mul_mem (Subgroup.mem_sup_left ⟨f₁ h, hf₁h, rfl⟩) ?_
    induction l with
    | nil => exact one_mem _
    | cons s t ih =>
      refine mul_mem ?_ (ih fun z hz ↦ hlD z (List.mem_cons_of_mem _ hz))
      cases s with
      | inl a => exact Subgroup.mem_sup_left ⟨a, hlD _ (List.mem_cons_self ..), rfl⟩
      | inr b => exact Subgroup.mem_sup_right ⟨b, hlD _ (List.mem_cons_self ..), rfl⟩

/-- Intersection of the amalgamated base subgroup with `D₁.map inl ⊔ D₂.map inr` equals
`H₀.map (inl ∘ f₁)` whenever `D₁ ⊓ f₁.range = H₀.map f₁` and `D₂ ⊓ f₂.range = H₀.map f₂`. -/
theorem inf_base_range_sup_amalgProd {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {D₁ : Subgroup G₁} {D₂ : Subgroup G₂} {H₀ : Subgroup H}
    (hD₁_inf : D₁ ⊓ f₁.range = H₀.map f₁) (hD₂_inf : D₂ ⊓ f₂.range = H₀.map f₂) :
    ((inl f₁ f₂).comp f₁).range ⊓ (D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂)) =
      H₀.map ((inl f₁ f₂).comp f₁) := by
  apply le_antisymm
  · rintro _ ⟨⟨h', rfl⟩, hxD⟩
    obtain ⟨h, l, hh, hred, _, heq⟩ := (mem_sup_iff_inSupReduced hD₁_inf hD₂_inf _).mp hxD
    cases l with
    | nil =>
      simp only [eval_nil, mul_one] at heq
      exact ⟨h, hh, by simp [hf₁ (inl_injective hf₁ hf₂ heq)]⟩
    | cons s t =>
      rw [MonoidHom.comp_apply] at heq
      exact (eval_not_mem_base_range hf₁ hf₂ (by simp) hred ⟨h⁻¹ * h', by
        change inl f₁ f₂ (f₁ (h⁻¹ * h')) = eval f₁ f₂ (s :: t)
        rw [map_mul, map_inv, map_mul, map_inv, ← heq, inv_mul_cancel_left]⟩).elim
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨⟨h, rfl⟩, Subgroup.mem_sup_left
      ⟨f₁ h, (show f₁ h ∈ D₁ ⊓ f₁.range from hD₁_inf ▸ ⟨h, hh, rfl⟩).1, rfl⟩⟩

private def HasChain (f₁ : H →* G₁) (f₂ : H →* G₂)
    (D₁ : Subgroup G₁) (D₂ : Subgroup G₂) (P : H → Prop) : H → List (G₁ ⊕ G₂) → Prop
  | h, [] => P h
  | h, Sum.inl a :: t => ∃ u : H, f₁ h * a * (f₁ u)⁻¹ ∈ D₁ ∧ HasChain f₁ f₂ D₁ D₂ P u t
  | h, Sum.inr b :: t => ∃ u : H, f₂ h * b * (f₂ u)⁻¹ ∈ D₂ ∧ HasChain f₁ f₂ D₁ D₂ P u t

private lemma coset_mul_mem_iff {G : Type*} [Group G] {f : H →* G} {D : Subgroup G}
    {H₀ : Subgroup H}
    (hD_inf : D ⊓ f.range = H₀.map f) {h₁ h₂ u : H} (hh : h₁ * h₂⁻¹ ∈ H₀) (a : G) :
    f h₁ * a * (f u)⁻¹ ∈ D ↔ f h₂ * a * (f u)⁻¹ ∈ D := by
  have hc : f (h₁ * h₂⁻¹) ∈ D := (show f _ ∈ D ⊓ f.range from hD_inf ▸ ⟨_, hh, rfl⟩).1
  rw [show f h₁ * a * (f u)⁻¹ = f (h₁ * h₂⁻¹) * (f h₂ * a * (f u)⁻¹) by
    simp [map_mul, map_inv, mul_assoc]]
  exact ⟨fun hm ↦ by simpa [mul_assoc] using D.mul_mem (D.inv_mem hc) hm, D.mul_mem hc⟩

private lemma hasChain_coset_iff {f₁ : H →* G₁} {f₂ : H →* G₂}
    {D₁ : Subgroup G₁} {D₂ : Subgroup G₂} {H₀ : Subgroup H} {P : H → Prop}
    (hD₁_inf : D₁ ⊓ f₁.range = H₀.map f₁) (hD₂_inf : D₂ ⊓ f₂.range = H₀.map f₂)
    (hP : ∀ {h₁ h₂}, h₁ * h₂⁻¹ ∈ H₀ → (P h₁ ↔ P h₂))
    {h₁ h₂ : H} (hh : h₁ * h₂⁻¹ ∈ H₀) (l : List (G₁ ⊕ G₂)) :
    HasChain f₁ f₂ D₁ D₂ P h₁ l ↔ HasChain f₁ f₂ D₁ D₂ P h₂ l := by
  cases l with
  | nil => exact hP hh
  | cons s _ =>
    cases s with
    | inl a => exact exists_congr fun u ↦ and_congr_left fun _ ↦ coset_mul_mem_iff hD₁_inf hh a
    | inr b => exact exists_congr fun u ↦ and_congr_left fun _ ↦ coset_mul_mem_iff hD₂_inf hh b

private lemma hasChain_imp {f₁ : H →* G₁} {f₂ : H →* G₂}
    {D₁ : Subgroup G₁} {D₂ : Subgroup G₂} {P : H → Prop} (l : List (G₁ ⊕ G₂)) (h : H)
    (hc : HasChain f₁ f₂ D₁ D₂ P h l) :
    ∃ d ∈ D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂),
      ∃ u : H, P u ∧ inl f₁ f₂ (f₁ h) * eval f₁ f₂ l = d * inl f₁ f₂ (f₁ u) := by
  induction l generalizing h with
  | nil => exact ⟨1, one_mem _, h, hc, by simp⟩
  | cons s t ih =>
    cases s with
    | inl a =>
      obtain ⟨u, hd, hct⟩ := hc; obtain ⟨d, hd', v, hv, heq⟩ := ih u hct
      refine ⟨inl f₁ f₂ (f₁ h * a * (f₁ u)⁻¹) * d,
        mul_mem (Subgroup.mem_sup_left ⟨_, hd, rfl⟩) hd', v, hv, ?_⟩
      have hstep : inl f₁ f₂ (f₁ h) * inl f₁ f₂ a =
          inl f₁ f₂ (f₁ h * a * (f₁ u)⁻¹) * inl f₁ f₂ (f₁ u) := by
        rw [← map_mul, ← map_mul]; simp [mul_assoc]
      rw [eval_cons, Sum.elim_inl, ← mul_assoc, hstep, mul_assoc, heq, ← mul_assoc]
    | inr b =>
      obtain ⟨u, hd, hct⟩ := hc; obtain ⟨d, hd', v, hv, heq⟩ := ih u hct
      refine ⟨inr f₁ f₂ (f₂ h * b * (f₂ u)⁻¹) * d,
        mul_mem (Subgroup.mem_sup_right ⟨_, hd, rfl⟩) hd', v, hv, ?_⟩
      have hstep : inl f₁ f₂ (f₁ h) * inr f₁ f₂ b =
          inr f₁ f₂ (f₂ h * b * (f₂ u)⁻¹) * inl f₁ f₂ (f₁ u) := by
        rw [inl_apply_eq_inr, inl_apply_eq_inr, ← map_mul, ← map_mul]; simp [mul_assoc]
      rw [eval_cons, Sum.elim_inr, ← mul_assoc, hstep, mul_assoc, heq, ← mul_assoc]

private lemma greedy_diff_mem_H₀ {G : Type*} [Group G] {f : H →* G} (hf : Function.Injective f)
    {D : Subgroup G} {H₀ : Subgroup H} (hD_inf : D ⊓ f.range = H₀.map f)
    {h u₀ u : H} {a : G} (hu₀ : f h * a * (f u₀)⁻¹ ∈ D) (hu : f h * a * (f u)⁻¹ ∈ D) :
    u₀ * u⁻¹ ∈ H₀ := by
  have hid : f (u₀ * u⁻¹) = (f h * a * (f u₀)⁻¹)⁻¹ * (f h * a * (f u)⁻¹) := by
    rw [map_mul, map_inv]; group
  obtain ⟨k, hk, heq⟩ : f (u₀ * u⁻¹) ∈ H₀.map f :=
    hD_inf ▸ ⟨hid ▸ D.mul_mem (D.inv_mem hu₀) hu, ⟨u₀ * u⁻¹, rfl⟩⟩
  exact hf heq ▸ hk

private def mulLastBase (f₁ : H →* G₁) (f₂ : H →* G₂) (h : H) : List (G₁ ⊕ G₂) → List (G₁ ⊕ G₂)
  | [] => []
  | [x] => [Sum.map (· * f₁ h) (· * f₂ h) x]
  | x :: y :: t => x :: mulLastBase f₁ f₂ h (y :: t)

private lemma eval_mulLastBase (f₁ : H →* G₁) (f₂ : H →* G₂) (h : H) :
    ∀ {l : List (G₁ ⊕ G₂)}, l ≠ [] →
      eval f₁ f₂ (mulLastBase f₁ f₂ h l) = eval f₁ f₂ l * inl f₁ f₂ (f₁ h)
  | [], hne => (hne rfl).elim
  | [Sum.inl _], _ => by simp [mulLastBase, map_mul]
  | [Sum.inr _], _ => by simp [mulLastBase, map_mul, inl_apply_eq_inr]
  | _ :: y :: t, _ => by
    simp only [mulLastBase, eval_cons, eval_mulLastBase f₁ f₂ h (l := y :: t) (by simp), mul_assoc]

private lemma isAlternatingReduced_mulLastBase {f₁ : H →* G₁} {f₂ : H →* G₂} (h : H) :
    ∀ {l : List (G₁ ⊕ G₂)}, IsAlternatingReduced f₁ f₂ l →
      IsAlternatingReduced f₁ f₂ (mulLastBase f₁ f₂ h l)
  | [], hl => hl
  | [Sum.inl _], hl => ⟨by simp [mulLastBase], by
    simp only [mulLastBase, Sum.map_inl, List.mem_singleton, forall_eq, Sum.elim_inl]
    exact fun hm ↦ hl.2 _ (List.mem_cons_self ..)
      (by simpa [mul_assoc] using mul_mem hm (inv_mem (⟨h, rfl⟩ : f₁ h ∈ f₁.range)))⟩
  | [Sum.inr _], hl => ⟨by simp [mulLastBase], by
    simp only [mulLastBase, Sum.map_inr, List.mem_singleton, forall_eq, Sum.elim_inr]
    exact fun hm ↦ hl.2 _ (List.mem_cons_self ..)
      (by simpa [mul_assoc] using mul_mem hm (inv_mem (⟨h, rfl⟩ : f₂ h ∈ f₂.range)))⟩
  | x :: y :: t, hl => by
    have htail := isAlternatingReduced_mulLastBase h (isAlternatingReduced_tail hl)
    have hhead : ∀ z, (mulLastBase f₁ f₂ h (y :: t)).head? = some z → z.isLeft = y.isLeft := by
      cases t with | nil => cases y <;> simp [mulLastBase] | cons _ _ => simp [mulLastBase]
    rw [show mulLastBase f₁ f₂ h (x :: y :: t) = x :: mulLastBase f₁ f₂ h (y :: t) from rfl]
    refine ⟨?_, fun s hs ↦
      (List.mem_cons.mp hs).elim (fun e ↦ e ▸ hl.2 x (List.mem_cons_self ..)) (htail.2 s)⟩
    cases hml : mulLastBase f₁ f₂ h (y :: t) with
    | nil => simp
    | cons z t' =>
      rw [hml] at htail
      exact List.isChain_cons_cons.mpr
        ⟨by simpa [hhead z (by simp [hml])] using (List.isChain_cons_cons.mp hl.1).1, htail.1⟩

private lemma hasChain_of_eval_eq_mul_base {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {D₁ : Subgroup G₁} {D₂ : Subgroup G₂} {P : H → Prop} {hend : H} (hP : P hend) :
    ∀ (l₁ l₂ : List (G₁ ⊕ G₂)) (h : H),
      IsAlternatingReduced f₁ f₂ l₁ → IsAlternatingReduced f₁ f₂ l₂ →
      (∀ s ∈ l₂, Sum.elim (· ∈ D₁) (· ∈ D₂) s) →
      inl f₁ f₂ (f₁ h) * eval f₁ f₂ l₁ = eval f₁ f₂ l₂ * inl f₁ f₂ (f₁ hend) →
      HasChain f₁ f₂ D₁ D₂ P h l₁
  | [], [], _, _, _, _, he => by
    simp only [eval_nil, mul_one, one_mul] at he; exact (hf₁ (inl_injective hf₁ hf₂ he)) ▸ hP
  | [], _ :: _, h, _, hr₂, _, he => by
    simp only [eval_nil, mul_one] at he
    exact (eval_not_mem_base_range hf₁ hf₂ (by simp) hr₂ ⟨h * hend⁻¹, by
      change inl f₁ f₂ (f₁ (h * hend⁻¹)) = _
      rw [map_mul, map_inv, map_mul, map_inv, he, mul_inv_cancel_right]⟩).elim
  | _ :: _, [], h, hr₁, _, _, he => by
    simp only [eval_nil, one_mul] at he
    exact (eval_not_mem_base_range hf₁ hf₂ (by simp) hr₁ ⟨h⁻¹ * hend, by
      change inl f₁ f₂ (f₁ (h⁻¹ * hend)) = _
      rw [map_mul, map_inv, map_mul, map_inv, ← he, inv_mul_cancel_left]⟩).elim
  | x :: t₁, [y], h, hr₁, hr₂, hD₂', he => by
    have hml := isAlternatingReduced_mulLastBase hend hr₂
    obtain ⟨u, hxy, htail⟩ := alternatingReduced_cons_eq_cons hf₁ hf₂ hr₁ hml
      (he.trans (eval_mulLastBase f₁ f₂ hend (by simp)).symm)
    have ht₁ : t₁ = [] := by
      by_contra hne₁; simp only [eval_nil] at htail
      exact eval_not_mem_base_range hf₁ hf₂ hne₁ (isAlternatingReduced_tail hr₁)
        ⟨u⁻¹, by simp [eq_inv_mul_of_mul_eq htail]⟩
    subst ht₁
    have hu : u = 1 := hf₁ (inl_injective hf₁ hf₂ (by simpa [map_one] using htail))
    cases y with
    | inl b =>
      rcases hxy with ⟨_, _, rfl, hb', hab⟩ | ⟨_, _, _, hb', _⟩
      · cases hb'; exact ⟨hend, by simpa [hab, hu] using hD₂' _ (List.mem_cons_self ..), hP⟩
      · cases hb'
    | inr b =>
      rcases hxy with ⟨_, _, _, hb', _⟩ | ⟨_, _, rfl, hb', hab⟩
      · cases hb'
      · cases hb'; exact ⟨hend, by simpa [hab, hu] using hD₂' _ (List.mem_cons_self ..), hP⟩
  | x :: t₁, y :: z :: t₂', h, hr₁, hr₂, hD₂', he => by
    have hml : IsAlternatingReduced f₁ f₂ (y :: mulLastBase f₁ f₂ hend (z :: t₂')) :=
      isAlternatingReduced_mulLastBase hend hr₂
    obtain ⟨u, hxy, htail⟩ := alternatingReduced_cons_eq_cons hf₁ hf₂ hr₁ hml
      (he.trans (eval_mulLastBase f₁ f₂ hend (l := y :: z :: t₂') (by simp)).symm)
    rw [eval_mulLastBase f₁ f₂ hend (by simp)] at htail
    have iht := hasChain_of_eval_eq_mul_base hf₁ hf₂ hP t₁ (z :: t₂') u
      (isAlternatingReduced_tail hr₁) (isAlternatingReduced_tail hr₂)
      (fun s hs ↦ hD₂' s (List.mem_cons_of_mem _ hs)) htail
    rcases hxy with ⟨_, _, rfl, rfl, hab⟩ | ⟨_, _, rfl, rfl, hab⟩ <;>
      exact ⟨u, by simpa [hab] using hD₂' _ (List.mem_cons_self ..), iht⟩

private lemma hasChain_of_eval_eq_sup_mul {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {D₁ : Subgroup G₁} {D₂ : Subgroup G₂} {H₀ : Subgroup H} {P : H → Prop}
    (hD₁_inf : D₁ ⊓ f₁.range = H₀.map f₁) (hD₂_inf : D₂ ⊓ f₂.range = H₀.map f₂)
    (hP : ∀ {a b}, a * b⁻¹ ∈ H₀ → (P a ↔ P b)) {l : List (G₁ ⊕ G₂)}
    (hl : IsAlternatingReduced f₁ f₂ l) {d : AmalgProd f₁ f₂}
    (hd : d ∈ D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂))
    {hend : H} (hPend : P hend) (heq : d * inl f₁ f₂ (f₁ hend) = eval f₁ f₂ l) :
    HasChain f₁ f₂ D₁ D₂ P 1 l := by
  obtain ⟨h₀, l', hh₀, hl', hl'D, hd_eq⟩ := (mem_sup_iff_inSupReduced hD₁_inf hD₂_inf d).mp hd
  have heq' : inl f₁ f₂ (f₁ h₀⁻¹) * eval f₁ f₂ l = eval f₁ f₂ l' * inl f₁ f₂ (f₁ hend) := by
    rw [map_inv, map_inv, ← heq, ← hd_eq, mul_assoc, inv_mul_cancel_left]
  exact (hasChain_coset_iff hD₁_inf hD₂_inf hP (h₁ := 1) (h₂ := h₀⁻¹) (by simpa using hh₀) l).mpr
    (hasChain_of_eval_eq_mul_base hf₁ hf₂ hPend l l' h₀⁻¹ hl hl' hl'D heq')

section GreedyFold
variable {n₁ n₂ : ℕ} (inD₁H : FreeGroup (Fin n₁) → Bool) (inD₂H : FreeGroup (Fin n₂) → Bool)
  (split₁ : FreeGroup (Fin n₁) → FreeGroup (Fin n₁))
  (split₂ : FreeGroup (Fin n₂) → FreeGroup (Fin n₂))
  (g₁₂ : FreeGroup (Fin n₁) → FreeGroup (Fin n₂)) (g₂₁ : FreeGroup (Fin n₂) → FreeGroup (Fin n₁))

private def greedyStep (st : Bool × FreeGroup (Fin n₁))
    (s : FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂)) : Bool × FreeGroup (Fin n₁) :=
  cond st.1 (Sum.casesOn s
    (fun w₁ ↦ cond (inD₁H (st.2 * w₁)) (true, split₁ (st.2 * w₁)) (false, 1))
    (fun w₂ ↦ cond (inD₂H (g₁₂ st.2 * w₂)) (true, g₂₁ (split₂ (g₁₂ st.2 * w₂))) (false, 1)))
    (false, 1)

private lemma computable_greedyStep (hin₁ : Computable inD₁H) (hin₂ : Computable inD₂H)
    (hs₁ : Computable split₁) (hs₂ : Computable split₂) (hg₁₂ : Computable g₁₂)
    (hg₂₁ : Computable g₂₁) : Computable₂ (greedyStep inD₁H inD₂H split₁ split₂ g₁₂ g₂₁) := by
  let F₁ := FreeGroup (Fin n₁); let F₂ := FreeGroup (Fin n₂)
  have hz₁ : Computable fun q : ((Bool × F₁) × (F₁ ⊕ F₂)) × F₁ ↦ q.1.1.2 * q.2 :=
    (Computable.snd.comp (Computable.fst.comp Computable.fst)).mul Computable.snd
  have hz₂ : Computable fun q : ((Bool × F₁) × (F₁ ⊕ F₂)) × F₂ ↦ g₁₂ q.1.1.2 * q.2 :=
    (hg₁₂.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).mul Computable.snd
  refine Computable.cond (Computable.fst.comp Computable.fst) ?_ (Computable.const (false, 1))
  exact Computable.sumCasesOn Computable.snd
    (Computable.cond (hin₁.comp hz₁) ((Computable.const true).pair (hs₁.comp hz₁))
      (Computable.const (false, 1))).to₂
    (Computable.cond (hin₂.comp hz₂) ((Computable.const true).pair (hg₂₁.comp (hs₂.comp hz₂)))
      (Computable.const (false, 1))).to₂

private lemma foldl_greedyStep_false (c : FreeGroup (Fin n₁))
    (l : List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂))) :
    (l.foldl (greedyStep inD₁H inD₂H split₁ split₂ g₁₂ g₂₁) (false, c)).1 = false := by
  induction l generalizing c with | nil => rfl | cons _ _ ih => simpa [greedyStep] using ih 1

private lemma greedy_branch_spec {G : Type*} [Group G] {f : H →* G}
    (hf : Function.Injective f) {D : Subgroup G} {H₀ : Subgroup H}
    (hD_inf : D ⊓ f.range = H₀.map f) {P₁ P₂ : H → Prop}
    (hP₁ : ∀ {a b}, a * b⁻¹ ∈ H₀ → (P₁ a ↔ P₁ b)) (hP₂ : ∀ {a b}, a * b⁻¹ ∈ H₀ → (P₂ a ↔ P₂ b))
    {b : Bool} {resT resF : Bool × FreeGroup (Fin n₁)} {φ₁ : FreeGroup (Fin n₁) →* G₁}
    {D₁ : Subgroup G₁} {h : H} {a : G} (hresF : resF.1 = false)
    (hb : b = true ↔ f h * a ∈ (D : Set G) * (f.range : Set G))
    (hT : b = true → ∃ u₀ : H, f h * a * (f u₀)⁻¹ ∈ D ∧
      (resT.1 = true ↔ P₁ u₀) ∧ (resT.1 = true ∧ φ₁ resT.2 ∈ D₁ ↔ P₂ u₀)) :
    let res := cond b resT resF
    (res.1 = true ↔ ∃ u : H, f h * a * (f u)⁻¹ ∈ D ∧ P₁ u) ∧
    (res.1 = true ∧ φ₁ res.2 ∈ D₁ ↔ ∃ u : H, f h * a * (f u)⁻¹ ∈ D ∧ P₂ u) := by
  cases hc : b
  · have hnot : f h * a ∉ (D : Set G) * (f.range : Set G) :=
      fun hm ↦ absurd (hb.mpr hm) (by simp [hc])
    have hno : ∀ {Q : H → Prop}, ¬ ∃ u : H, f h * a * (f u)⁻¹ ∈ D ∧ Q u := by
      rintro _ ⟨u, hu, _⟩; exact hnot ⟨f h * a * (f u)⁻¹, hu, f u, ⟨u, rfl⟩, by group⟩
    exact ⟨by simp [hresF, hno], by simp [hresF, hno]⟩
  · obtain ⟨u₀, hu₀, h1, h2⟩ := hT hc; simp only [Bool.cond_true]
    exact ⟨h1.trans ⟨fun ht ↦ ⟨u₀, hu₀, ht⟩,
        fun ⟨_, hu, ht⟩ ↦ (hP₁ (greedy_diff_mem_H₀ hf hD_inf hu₀ hu)).mpr ht⟩,
      h2.trans ⟨fun ht ↦ ⟨u₀, hu₀, ht⟩,
        fun ⟨_, hu, ht⟩ ↦ (hP₂ (greedy_diff_mem_H₀ hf hD_inf hu₀ hu)).mpr ht⟩⟩

private lemma foldl_greedyStep_spec {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {φ₁ : FreeGroup (Fin n₁) →* G₁} {φ₂ : FreeGroup (Fin n₂) →* G₂}
    {D₁ : Subgroup G₁} {D₂ : Subgroup G₂} {H₀ : Subgroup H}
    (hD₁_inf : D₁ ⊓ f₁.range = H₀.map f₁) (hD₂_inf : D₂ ⊓ f₂.range = H₀.map f₂)
    (hin₁ : ∀ z, inD₁H z = true ↔ φ₁ z ∈ (D₁ : Set G₁) * (f₁.range : Set G₁))
    (hin₂ : ∀ z, inD₂H z = true ↔ φ₂ z ∈ (D₂ : Set G₂) * (f₂.range : Set G₂))
    (hs₁ : ∀ z, φ₁ z ∈ (D₁ : Set G₁) * (f₁.range : Set G₁) →
      φ₁ (split₁ z) ∈ f₁.range ∧ φ₁ z * (φ₁ (split₁ z))⁻¹ ∈ D₁)
    (hs₂ : ∀ z, φ₂ z ∈ (D₂ : Set G₂) * (f₂.range : Set G₂) →
      φ₂ (split₂ z) ∈ f₂.range ∧ φ₂ z * (φ₂ (split₂ z))⁻¹ ∈ D₂)
    (hg₁₂ : ∀ u h, φ₁ u = f₁ h → φ₂ (g₁₂ u) = f₂ h)
    (hg₂₁ : ∀ v h, φ₂ v = f₂ h → φ₁ (g₂₁ v) = f₁ h)
    (l : List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂))) :
    ∀ (cur : FreeGroup (Fin n₁)) (h : H), φ₁ cur = f₁ h →
      let res := l.foldl (greedyStep inD₁H inD₂H split₁ split₂ g₁₂ g₂₁) (true, cur)
      (res.1 = true ↔ HasChain f₁ f₂ D₁ D₂ (fun _ ↦ True) h (l.map (Sum.map φ₁ φ₂))) ∧
      (res.1 = true ∧ φ₁ res.2 ∈ D₁ ↔
        HasChain f₁ f₂ D₁ D₂ (· ∈ H₀) h (l.map (Sum.map φ₁ φ₂))) := by
  have hP_H₀ : ∀ {a b : H}, a * b⁻¹ ∈ H₀ → (a ∈ H₀ ↔ b ∈ H₀) := fun hab ↦
    ⟨fun ha ↦ by simpa using mul_mem (inv_mem hab) ha, fun hb ↦ by simpa using mul_mem hab hb⟩
  induction l with
  | nil =>
    intro cur h hcur; refine ⟨by simp [HasChain], ?_⟩
    simp only [List.foldl_nil, List.map_nil, true_and, HasChain, hcur]
    exact ⟨fun hd ↦ by
        obtain ⟨k, hk, heq⟩ : f₁ h ∈ H₀.map f₁ := hD₁_inf ▸ ⟨hd, ⟨h, rfl⟩⟩; exact hf₁ heq ▸ hk,
      fun hh ↦ (show f₁ h ∈ D₁ ⊓ f₁.range from hD₁_inf ▸ ⟨h, hh, rfl⟩).1⟩
  | cons s t ih =>
    intro cur h hcur; have hF := foldl_greedyStep_false inD₁H inD₂H split₁ split₂ g₁₂ g₂₁ 1 t
    cases s with
    | inl w₁ =>
      have hbr := greedy_branch_spec hf₁ hD₁_inf
        (fun hab ↦ hasChain_coset_iff hD₁_inf hD₂_inf (fun _ ↦ Iff.rfl) hab _)
        (fun hab ↦ hasChain_coset_iff hD₁_inf hD₂_inf hP_H₀ hab _)
        (φ₁ := φ₁) (D₁ := D₁) (a := φ₁ w₁) hF (by simpa [map_mul, hcur] using hin₁ (cur * w₁))
        fun hc ↦ by
          obtain ⟨⟨u₀, hu₀⟩, huD⟩ := hs₁ (cur * w₁) ((hin₁ _).mp hc)
          exact ⟨u₀, by simpa [map_mul, hcur, hu₀] using huD, ih (split₁ (cur * w₁)) u₀ hu₀.symm⟩
      cases hb : inD₁H (cur * w₁) <;> simpa [List.foldl_cons, greedyStep, HasChain, hb] using hbr
    | inr w₂ =>
      have hgcur : φ₂ (g₁₂ cur) = f₂ h := hg₁₂ cur h hcur
      have hbr := greedy_branch_spec hf₂ hD₂_inf
        (fun hab ↦ hasChain_coset_iff hD₁_inf hD₂_inf (fun _ ↦ Iff.rfl) hab _)
        (fun hab ↦ hasChain_coset_iff hD₁_inf hD₂_inf hP_H₀ hab _)
        (φ₁ := φ₁) (D₁ := D₁) (a := φ₂ w₂) hF (by simpa [map_mul, hgcur] using hin₂ (g₁₂ cur * w₂))
        fun hc ↦ by
          obtain ⟨⟨u₀, hu₀⟩, huD⟩ := hs₂ (g₁₂ cur * w₂) ((hin₂ _).mp hc)
          exact ⟨u₀, by simpa [map_mul, hgcur, hu₀] using huD,
            ih (g₂₁ (split₂ (g₁₂ cur * w₂))) u₀ (hg₂₁ _ u₀ hu₀.symm)⟩
      cases hb : inD₂H (g₁₂ cur * w₂) <;>
        simpa [List.foldl_cons, greedyStep, HasChain, hb] using hbr
end GreedyFold

/-- **Greedy Subgroup-Join Membership Theorem**: in `AmalgProd f₁ f₂`, let `D₁ ≤ G₁`, `D₂ ≤ G₂`,
`H₀ ≤ H` satisfy `D₁ ⊓ f₁.range = H₀.map f₁` and `D₂ ⊓ f₂.range = H₀.map f₂` with decidable
membership in `D₁`, `D₂`, `D₁ * f₁.range`, and `D₂ * f₂.range`. Then for
`D := D₁.map inl ⊔ D₂.map inr` and `ιH := inl ∘ f₁`:
1. `ιH.range ⊓ D = H₀.map ιH`,
2. `D` has decidable membership in `AmalgProd f₁ f₂`, and
3. `(ιH.range : Set _) * (D : Set _)` has decidable membership in `AmalgProd f₁ f₂`. -/
theorem hasDecidableMem_sup_amalgProd
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂)
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    [Group.FG H] (hmem₁ : Group.HasDecidableMem (f₁.range : Set G₁))
    (hmem₂ : Group.HasDecidableMem (f₂.range : Set G₂))
    {D₁ : Subgroup G₁} {D₂ : Subgroup G₂} {H₀ : Subgroup H}
    (hD₁_inf : D₁ ⊓ f₁.range = H₀.map f₁) (hD₂_inf : D₂ ⊓ f₂.range = H₀.map f₂)
    (hD₁ : Group.HasDecidableMem (D₁ : Set G₁)) (hD₂ : Group.HasDecidableMem (D₂ : Set G₂))
    (hD₁H : Group.HasDecidableMem ((D₁ : Set G₁) * (f₁.range : Set G₁)))
    (hD₂H : Group.HasDecidableMem ((D₂ : Set G₂) * (f₂.range : Set G₂))) :
    let D := D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂)
    let ιH := (inl f₁ f₂).comp f₁
    ιH.range ⊓ D = H₀.map ιH ∧ Group.HasDecidableMem (D : Set (AmalgProd f₁ f₂)) ∧
      Group.HasDecidableMem ((ιH.range : Set (AmalgProd f₁ f₂)) * (D : Set (AmalgProd f₁ f₂))) := by
  classical
  dsimp only; set D := D₁.map (inl f₁ f₂) ⊔ D₂.map (inr f₁ f₂); set ιH := (inl f₁ f₂).comp f₁
  have hinf : ιH.range ⊓ D = H₀.map ιH := inf_base_range_sup_amalgProd hf₁ hf₂ hD₁_inf hD₂_inf
  have ⟨n₁, φ₁, hφ₁, _⟩ := hWP₁; have ⟨n₂, φ₂, hφ₂, _⟩ := hWP₂
  obtain ⟨red, hred_c, hred⟩ := exists_computable_amalgReduce hφ₁ hφ₂ hWP₁ hWP₂ hf₁ hf₂ hmem₁ hmem₂
  obtain ⟨g₁₂, g₂₁, hg₁₂_c, hg₂₁_c, hg₁₂, hg₂₁⟩ :=
    exists_computable_amalg_lifts hφ₁ hφ₂ hWP₁ hWP₂ hf₁ hf₂ hmem₁ hmem₂
  have : Group.FG f₁.range := Group.fg_of_surjective f₁.rangeRestrict_surjective
  have : Group.FG f₂.range := Group.fg_of_surjective f₂.rangeRestrict_surjective
  obtain ⟨split₁, hs₁_c, hs₁⟩ := Group.exists_computable_factor_mul_fg hφ₁ hD₁ hD₁H
  obtain ⟨split₂, hs₂_c, hs₂⟩ := Group.exists_computable_factor_mul_fg hφ₂ hD₂ hD₂H
  let inD₁H := fun z : FreeGroup (Fin n₁) ↦ decide (φ₁ z ∈ (D₁ : Set G₁) * (f₁.range : Set G₁))
  let inD₂H := fun z : FreeGroup (Fin n₂) ↦ decide (φ₂ z ∈ (D₂ : Set G₂) * (f₂.range : Set G₂))
  have hstep_c := computable_greedyStep inD₁H inD₂H split₁ split₂ g₁₂ g₂₁
    ((Group.hasDecidableMem_iff_of_surjective hφ₁).mp hD₁H).decide
    ((Group.hasDecidableMem_iff_of_surjective hφ₂).mp hD₂H).decide hs₁_c hs₂_c hg₁₂_c hg₂₁_c
  let step := greedyStep inD₁H inD₂H split₁ split₂ g₁₂ g₂₁
  let run := fun w : FreeGroup (Fin n₁ ⊕ Fin n₂) ↦ (red w).2.foldl step (true, (red w).1)
  have hrun_c : Computable run :=
    Computable.list_foldl (Computable.snd.comp hred_c)
      ((Computable.const true).pair (Computable.fst.comp hred_c))
      (hstep_c.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂
  have hok_c : ComputablePred fun w : FreeGroup (Fin n₁ ⊕ Fin n₂) ↦ (run w).1 = true :=
    (Computable.fst.comp hrun_c).computablePred_eq (Computable.const true)
  have hD₁_c : ComputablePred fun w : FreeGroup (Fin n₁ ⊕ Fin n₂) ↦ φ₁ (run w).2 ∈ D₁ :=
    ComputablePred.computable_of_manyOneReducible
      ⟨fun w ↦ (run w).2, Computable.snd.comp hrun_c, fun _ ↦ Iff.rfl⟩
      ((Group.hasDecidableMem_iff_of_surjective hφ₁).mp hD₁)
  have hrun_spec : ∀ w,
      ((run w).1 = true ∧ φ₁ (run w).2 ∈ D₁ ↔ amalgSurj f₁ f₂ φ₁ φ₂ w ∈ (D : Set _)) ∧
      ((run w).1 = true ↔
        amalgSurj f₁ f₂ φ₁ φ₂ w ∈ (D : Set _) * (ιH.range : Set (AmalgProd f₁ f₂))) := fun w ↦ by
    obtain ⟨heval, harnf, hnil, hne⟩ := hred w
    by_cases hl : (red w).2 = []
    · obtain ⟨h, hh⟩ := hnil hl
      have hpsi : amalgSurj f₁ f₂ φ₁ φ₂ w = ιH h := by
        rw [← heval, hl, List.map_nil, eval_nil, mul_one, ← hh]; rfl
      rw [hpsi, show run w = (true, (red w).1) by simp [run, hl]]
      refine ⟨?_, ⟨fun _ ↦ ⟨1, one_mem _, ιH h, ⟨h, rfl⟩, one_mul _⟩, fun _ ↦ rfl⟩⟩
      simp only [true_and, ← hh, SetLike.mem_coe]
      exact ⟨fun hf₁h ↦ Subgroup.mem_sup_left ⟨f₁ h, hf₁h, rfl⟩, fun hmem ↦ by
        obtain ⟨k, hk, heq⟩ : ιH h ∈ H₀.map ιH := hinf ▸ ⟨⟨h, rfl⟩, hmem⟩
        exact (show f₁ h ∈ D₁ ⊓ f₁.range from
          hD₁_inf ▸ ⟨h, hf₁ (inl_injective hf₁ hf₂ heq) ▸ hk, rfl⟩).1⟩
    · have h1 := hne hl
      have hpsi : amalgSurj f₁ f₂ φ₁ φ₂ w = eval f₁ f₂ ((red w).2.map (Sum.map φ₁ φ₂)) := by
        rw [← heval, h1, map_one, map_one, one_mul]
      have hsp := foldl_greedyStep_spec inD₁H inD₂H split₁ split₂ g₁₂ g₂₁ hf₁ hf₂ hD₁_inf hD₂_inf
        (fun _ ↦ decide_eq_true_iff) (fun _ ↦ decide_eq_true_iff) hs₁ hs₂ hg₁₂ hg₂₁
        (red w).2 (red w).1 1 (by simp [h1])
      rw [hpsi]
      refine ⟨hsp.2.trans ⟨fun hc ↦ ?_, fun hm ↦ ?_⟩, hsp.1.trans ⟨fun hc ↦ ?_, fun hm ↦ ?_⟩⟩
      · obtain ⟨d, hd, u, hu, he⟩ := hasChain_imp _ 1 hc
        have hfu : f₁ u ∈ D₁ := (show f₁ u ∈ D₁ ⊓ f₁.range from hD₁_inf ▸ ⟨u, hu, rfl⟩).1
        exact (show eval f₁ f₂ _ = d * inl f₁ f₂ (f₁ u) by simpa using he) ▸
          mul_mem hd (Subgroup.mem_sup_left ⟨f₁ u, hfu, rfl⟩)
      · exact hasChain_of_eval_eq_sup_mul hf₁ hf₂ hD₁_inf hD₂_inf
          (fun hab ↦ ⟨fun ha ↦ by simpa using mul_mem (inv_mem hab) ha,
            fun hb ↦ by simpa using mul_mem hab hb⟩) harnf hm (one_mem H₀) (by simp)
      · obtain ⟨d, hd, u, _, he⟩ := hasChain_imp _ 1 hc
        exact ⟨d, hd, ιH u, ⟨u, rfl⟩, by simpa [ιH] using he.symm⟩
      · rcases hm with ⟨d, hd, _, ⟨hend, rfl⟩, he⟩; dsimp only at he
        exact hasChain_of_eval_eq_sup_mul hf₁ hf₂ hD₁_inf hD₂_inf (fun _ ↦ Iff.rfl) harnf hd
          trivial he
  have hsurj := amalgSurj_surjective (f₁ := f₁) (f₂ := f₂) hφ₁ hφ₂
  have hmemD : Group.HasDecidableMem (D : Set (AmalgProd f₁ f₂)) :=
    (Group.hasDecidableMem_iff_of_surjective hsurj).mpr
      ((hok_c.and hD₁_c).of_eq fun w ↦ (hrun_spec w).1)
  have hmemDH : Group.HasDecidableMem
      ((D : Set (AmalgProd f₁ f₂)) * (ιH.range : Set (AmalgProd f₁ f₂))) :=
    (Group.hasDecidableMem_iff_of_surjective hsurj).mpr (hok_c.of_eq fun w ↦ (hrun_spec w).2)
  exact ⟨hinf, hmemD, (Group.hasDecidableMem_mul_subgroup_comm D ιH.range).mp hmemDH⟩

end GreedySubgroupJoin

end PaperLib.ClaphamEmbedding

end
