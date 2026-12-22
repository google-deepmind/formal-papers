module

public import PaperLib.RingTheory.RotaBaxter.ComTriAlgebra
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multilinear Subset Monomials in Commutative Triassociative Algebras

This module develops order-independent head-and-tail multiset evaluation
`RotaBaxter.ComTriAlgebra.evalHeadTail` and the $R$-multilinear subset-monomial operations
`RotaBaxter.ComTriAlgebra.subsetMonomial` on arbitrary commutative triassociative algebras
(`ComTriAs`, following Loday–Vallette, *Algebraic Operads*, 2012, and Chapoton, 2001), together
with morphism naturality, explicit low-degree formulas ($n = 1, 2, 3$), left/right boundary laws,
inner contraction identities along `Fin.contractNth`, and concrete non-vacuity witnesses on
`Prod.comTriAlgebra ℤ`, all under standard Lean axioms.

## Main declarations

- `RotaBaxter.ComTriAlgebra.evalHeadTail`, `RotaBaxter.ComTriAlgebra.evalHeadTail_singleton_zero`,
  `RotaBaxter.ComTriAlgebra.star_evalHeadTail`, `RotaBaxter.ComTriAlgebra.bullet_evalHeadTail`,
  `RotaBaxter.ComTriHom.map_evalHeadTail`: order-independent evaluation of a nonempty $\bullet$-head
  multiset and right $\ast$-tail multiset, multiplicative laws, and `ComTriHom` naturality.
- `RotaBaxter.ComTriAlgebra.subsetMonomial`,
  `RotaBaxter.ComTriAlgebra.subsetMonomial_apply_evalHeadTail`,
  `RotaBaxter.ComTriHom.map_subsetMonomial`: $R$-multilinear subset-monomial evaluation for
  nonempty $I \subseteq \mathrm{Fin}(n)$ and `ComTriHom` intertwining.
- `RotaBaxter.ComTriAlgebra.subsetMonomial_one`, `RotaBaxter.ComTriAlgebra.subsetMonomial_two_zero`,
  `RotaBaxter.ComTriAlgebra.subsetMonomial_two_univ`,
  `RotaBaxter.ComTriAlgebra.subsetMonomial_three_zero`,
  `RotaBaxter.ComTriAlgebra.subsetMonomial_three_univ`: low-degree formulas ($n = 1, 2, 3$).
- `RotaBaxter.ComTriAlgebra.star_zero_subsetMonomial_tail`,
  `RotaBaxter.ComTriAlgebra.bullet_zero_subsetMonomial_tail`,
  `RotaBaxter.ComTriAlgebra.subsetMonomial_init_star_last`,
  `RotaBaxter.ComTriAlgebra.subsetMonomial_contractNth_star_of_notMem`,
  `RotaBaxter.ComTriAlgebra.subsetMonomial_contractNth_star_of_mem`,
  `RotaBaxter.ComTriAlgebra.subsetMonomial_contractNth_bullet_of_mem`: left/right boundary and
  inner contraction identities.
- `RotaBaxter.prod_subsetMonomial_two_injective`, `RotaBaxter.prod_subsetMonomial_two_ne_zero`:
  concrete non-vacuity separation on `Prod.comTriAlgebra ℤ`.

## References

* Hassan Alhussein, *A New Approach to Defining Cochain Complexes for Tri-dendriform algebra*,
  arXiv:2512.19322 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace RotaBaxter

/-! ### 1. Order-independent multiset head-and-tail evaluation -/

section HeadTailEval

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]

private def optBullet (C : ComTriAlgebra R A) : Option A → Option A → Option A
  | none, y => y | x, none => x | some a, some b => some (C.bullet a b)

private lemma optBullet_comm (C : ComTriAlgebra R A) (x y : Option A) :
    optBullet C x y = optBullet C y x := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp [optBullet, C.bullet_comm]

private lemma optBullet_assoc (C : ComTriAlgebra R A) (x y z : Option A) :
    optBullet C (optBullet C x y) z = optBullet C x (optBullet C y z) := by
  rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c <;>
    simp [optBullet, C.bullet_assoc]

private def foldOptBullet (C : ComTriAlgebra R A) (s : Multiset A) : Option A :=
  @Multiset.fold (Option A) (optBullet C) ⟨optBullet_comm C⟩ ⟨optBullet_assoc C⟩ none (s.map some)

private lemma foldOptBullet_cons (C : ComTriAlgebra R A) (a : A) (s : Multiset A) :
    foldOptBullet C (a ::ₘ s) = optBullet C (some a) (foldOptBullet C s) := by
  let hc : Std.Commutative (optBullet C) := ⟨optBullet_comm C⟩
  let ha : Std.Associative (optBullet C) := ⟨optBullet_assoc C⟩
  change @Multiset.fold (Option A) (optBullet C) hc ha none ((a ::ₘ s).map some) = _
  rw [Multiset.map_cons, @Multiset.fold_cons_left (Option A) (optBullet C) hc ha]; rfl

private lemma foldOptBullet_singleton (C : ComTriAlgebra R A) (a : A) :
    foldOptBullet C {a} = some a := by rw [← Multiset.cons_zero, foldOptBullet_cons]; rfl

private lemma foldOptBullet_add (C : ComTriAlgebra R A) (s₁ s₂ : Multiset A) :
    foldOptBullet C (s₁ + s₂) = optBullet C (foldOptBullet C s₁) (foldOptBullet C s₂) := by
  let hc : Std.Commutative (optBullet C) := ⟨optBullet_comm C⟩
  let ha : Std.Associative (optBullet C) := ⟨optBullet_assoc C⟩
  change @Multiset.fold (Option A) (optBullet C) hc ha (optBullet C none none)
    ((s₁ + s₂).map some) = _
  rw [Multiset.map_add, @Multiset.fold_add (Option A) (optBullet C) hc ha]; rfl

private def bulletMultiset (C : ComTriAlgebra R A) (s : Multiset A) : A :=
  (foldOptBullet C s).getD 0

private lemma bulletMultiset_eq (C : ComTriAlgebra R A) (s : Multiset A) :
    bulletMultiset C s = (foldOptBullet C s).getD 0 := rfl

private lemma foldOptBullet_eq_some_bulletMultiset (C : ComTriAlgebra R A) {s : Multiset A}
    (hs : s ≠ 0) : foldOptBullet C s = some (bulletMultiset C s) := by
  rw [bulletMultiset_eq]; induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t _ => rw [foldOptBullet_cons]; cases foldOptBullet C t <;> rfl

private lemma bulletMultiset_singleton (C : ComTriAlgebra R A) (a : A) :
    bulletMultiset C {a} = a := by rw [bulletMultiset_eq, foldOptBullet_singleton]; rfl

private lemma bulletMultiset_add (C : ComTriAlgebra R A) {s₁ s₂ : Multiset A}
    (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) :
    bulletMultiset C (s₁ + s₂) = C.bullet (bulletMultiset C s₁) (bulletMultiset C s₂) := by
  rw [bulletMultiset_eq, foldOptBullet_add, foldOptBullet_eq_some_bulletMultiset C h₁,
    foldOptBullet_eq_some_bulletMultiset C h₂]; rfl

private lemma bulletMultiset_cons_of_ne_zero (C : ComTriAlgebra R A) (a : A) {s : Multiset A}
    (hs : s ≠ 0) : bulletMultiset C (a ::ₘ s) = C.bullet a (bulletMultiset C s) := by
  rw [← Multiset.singleton_add, bulletMultiset_add C (Multiset.singleton_ne_zero a) hs,
    bulletMultiset_singleton]

private def starTail (C : ComTriAlgebra R A) (x : A) (t : Multiset A) : A :=
  @Multiset.foldl A A (fun u y ↦ C.star u y) ⟨C.star_star_right_comm⟩ x t

private lemma starTail_zero (C : ComTriAlgebra R A) (x : A) : starTail C x 0 = x := rfl

private lemma starTail_cons (C : ComTriAlgebra R A) (x y : A) (t : Multiset A) :
    starTail C x (y ::ₘ t) = starTail C (C.star x y) t :=
  @Multiset.foldl_cons A A (fun u z ↦ C.star u z) ⟨C.star_star_right_comm⟩ x y t

private lemma starTail_add (C : ComTriAlgebra R A) (x : A) (t₁ t₂ : Multiset A) :
    starTail C x (t₁ + t₂) = starTail C (starTail C x t₁) t₂ :=
  @Multiset.foldl_add A A (fun u z ↦ C.star u z) ⟨C.star_star_right_comm⟩ x t₁ t₂

private lemma starTail_singleton (C : ComTriAlgebra R A) (x y : A) :
    starTail C x {y} = C.star x y := rfl

private lemma starTail_cons_eq_star (C : ComTriAlgebra R A) (x y : A) (t : Multiset A) :
    starTail C x (y ::ₘ t) = C.star (starTail C x t) y := by
  rw [← Multiset.singleton_add, add_comm, starTail_add, starTail_singleton]

private lemma starTail_add_left (C : ComTriAlgebra R A) (x₁ x₂ : A) (t : Multiset A) :
    starTail C (x₁ + x₂) t = starTail C x₁ t + starTail C x₂ t := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons y s ih =>
    rw [starTail_cons_eq_star, starTail_cons_eq_star, starTail_cons_eq_star, ih,
      map_add, LinearMap.add_apply]

private lemma starTail_smul_left (C : ComTriAlgebra R A) (r : R) (x : A) (t : Multiset A) :
    starTail C (r • x) t = r • starTail C x t := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons y s ih =>
    rw [starTail_cons_eq_star, starTail_cons_eq_star, ih, map_smul, LinearMap.smul_apply]

private lemma star_starTail (C : ComTriAlgebra R A) (x y : A) (t : Multiset A) :
    C.star x (starTail C y t) = starTail C x (y ::ₘ t) := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons z s ih =>
    rw [starTail_cons_eq_star, ← C.star_star, ih, ← starTail_cons_eq_star, Multiset.cons_swap]

private lemma star_bulletMultiset (C : ComTriAlgebra R A) (x : A) {s : Multiset A} (hs : s ≠ 0) :
    C.star x (bulletMultiset C s) = starTail C x s := by
  induction s using Multiset.induction_on generalizing x with
  | empty => exact absurd rfl hs
  | cons y t ih =>
    rcases eq_or_ne t 0 with rfl | ht
    · rw [Multiset.cons_zero, bulletMultiset_singleton, starTail_singleton]
    · rw [bulletMultiset_cons_of_ne_zero C y ht, C.star_bullet, ← C.star_star,
        ih (C.star x y) ht, starTail_cons]

private lemma bullet_starTail_left (C : ComTriAlgebra R A) (x y : A) (t : Multiset A) :
    C.bullet (starTail C x t) y = starTail C (C.bullet x y) t := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons z s ih => rw [starTail_cons_eq_star, C.bullet_star_left, ih, starTail_cons_eq_star]

private lemma bullet_starTail_right (C : ComTriAlgebra R A) (x y : A) (t : Multiset A) :
    C.bullet x (starTail C y t) = starTail C (C.bullet x y) t := by
  rw [C.bullet_comm x, bullet_starTail_left, C.bullet_comm y x]

namespace ComTriAlgebra

/-- Order-independent evaluation of a head multiset `h` (folded via `C.bullet`, defaulting to `0`
when `h = 0`) followed by a tail multiset `t` (left-folded on the right via `C.star`). -/
def evalHeadTail (C : ComTriAlgebra R A) (h t : Multiset A) : A :=
  starTail C (bulletMultiset C h) t

private lemma evalHeadTail_eq (C : ComTriAlgebra R A) (h t : Multiset A) :
    C.evalHeadTail h t = starTail C (bulletMultiset C h) t := rfl

/-- Evaluating a singleton head `{x}` and empty tail `0` recovers `x`. -/
theorem evalHeadTail_singleton_zero (C : ComTriAlgebra R A) (x : A) :
    C.evalHeadTail {x} 0 = x := by rw [evalHeadTail_eq, bulletMultiset_singleton, starTail_zero]

/-- Perm product of two head-and-tail evaluations with `h₂ ≠ 0` absorbs `h₂` and `t₂` into the
right tail. -/
theorem star_evalHeadTail (C : ComTriAlgebra R A) {h₁ h₂ : Multiset A}
    (hh₂ : h₂ ≠ 0) (t₁ t₂ : Multiset A) :
    C.star (C.evalHeadTail h₁ t₁) (C.evalHeadTail h₂ t₂) = C.evalHeadTail h₁ (t₁ + h₂ + t₂) := by
  simp only [evalHeadTail_eq]
  rw [star_starTail, starTail_cons, star_bulletMultiset C _ hh₂, ← starTail_add, ← starTail_add,
    add_assoc]

/-- Commutative associative product of two head-and-tail evaluations with nonempty heads adds heads
and tails componentwise. -/
theorem bullet_evalHeadTail (C : ComTriAlgebra R A) {h₁ h₂ : Multiset A}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (t₁ t₂ : Multiset A) :
    C.bullet (C.evalHeadTail h₁ t₁) (C.evalHeadTail h₂ t₂) =
      C.evalHeadTail (h₁ + h₂) (t₁ + t₂) := by
  simp only [evalHeadTail_eq]
  rw [bullet_starTail_left, bullet_starTail_right, ← starTail_add, add_comm t₂ t₁,
    bulletMultiset_add C hh₁ hh₂]

end ComTriAlgebra

private lemma map_bulletMultiset {C₁ : ComTriAlgebra R A} {C₂ : ComTriAlgebra R B}
    (φ : ComTriHom C₁ C₂) {s : Multiset A} (hs : s ≠ 0) :
    φ (bulletMultiset C₁ s) = bulletMultiset C₂ (s.map φ) := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [Multiset.cons_zero, Multiset.map_singleton, bulletMultiset_singleton]
    · have hmt : t.map φ ≠ 0 := by simpa only [ne_eq, Multiset.map_eq_zero] using ht
      simp only [Multiset.map_cons, bulletMultiset_cons_of_ne_zero C₁ a ht,
        bulletMultiset_cons_of_ne_zero C₂ (φ a) hmt, φ.map_bullet, ih ht]

private lemma map_starTail {C₁ : ComTriAlgebra R A} {C₂ : ComTriAlgebra R B}
    (φ : ComTriHom C₁ C₂) (x : A) (t : Multiset A) :
    φ (starTail C₁ x t) = starTail C₂ (φ x) (t.map φ) := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons y s ih =>
    rw [starTail_cons_eq_star, φ.map_star, ih, Multiset.map_cons, starTail_cons_eq_star]

/-- Every `ComTriHom` intertwines `ComTriAlgebra.evalHeadTail` on nonempty head multisets. -/
theorem ComTriHom.map_evalHeadTail {C₁ : ComTriAlgebra R A} {C₂ : ComTriAlgebra R B}
    (φ : ComTriHom C₁ C₂) {h : Multiset A} (hh : h ≠ 0) (t : Multiset A) :
    φ (C₁.evalHeadTail h t) = C₂.evalHeadTail (h.map φ) (t.map φ) := by
  rw [ComTriAlgebra.evalHeadTail_eq, ComTriAlgebra.evalHeadTail_eq, map_starTail,
    map_bulletMultiset φ hh]

end HeadTailEval

/-! ### 2. Multilinear subset-monomial evaluation and algebraic identities -/

section SubsetMonomial

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]

private lemma finset_val_map_update_of_notMem {α β : Type*} [DecidableEq α]
    {S : Finset α} {k : α} (hk : k ∉ S) (a : α → β) (u : β) :
    S.val.map (Function.update a k u) = S.val.map a :=
  Multiset.map_congr rfl fun r hr ↦
    Function.update_of_ne (by rintro rfl; exact hk (Finset.mem_def.mpr hr)) u a

private lemma finset_val_map_update_of_mem {α β : Type*} [DecidableEq α]
    {S : Finset α} {k : α} (hk : k ∈ S) (a : α → β) (u : β) :
    S.val.map (Function.update a k u) = u ::ₘ (S.erase k).val.map a := by
  rw [show S.val = k ::ₘ (S.erase k).val by rw [Finset.erase_val, Multiset.cons_erase hk],
    Multiset.map_cons, Function.update_self,
    finset_val_map_update_of_notMem (Finset.notMem_erase k S)]

private lemma finset_val_ne_zero_of_nonempty {α : Type*} {S : Finset α} (hS : S.Nonempty) :
    S.val ≠ 0 := by rcases hS with ⟨x, hx⟩; exact Multiset.ne_zero_iff_exists_mem.mpr ⟨x, hx⟩

private lemma finset_map_val_ne_zero_of_nonempty {α β : Type*} {S : Finset α}
    (hS : S.Nonempty) (a : α → β) : S.val.map a ≠ 0 := by
  simpa only [ne_eq, Multiset.map_eq_zero] using finset_val_ne_zero_of_nonempty hS

namespace ComTriAlgebra

/-- Multilinear subset-monomial evaluation on a commutative triassociative algebra $C$: for any
nonempty subset $I \subseteq \mathrm{Fin}(n)$, evaluates $a : \mathrm{Fin}(n) \to A$ to
$\bigl(\prod^\bullet_{i \in I} a_i\bigr) \ast \bigl(\prod^\ast_{j \notin I} a_j\bigr)$. -/
def subsetMonomial (C : ComTriAlgebra R A) {n : ℕ} (I : {S : Finset (Fin n) // S.Nonempty}) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) A where
  toFun a := C.evalHeadTail (I.val.val.map a) ((Finset.univ \ I.val).val.map a)
  map_update_add' := by
    intro inst a k x y; obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    by_cases hk : k ∈ I.val
    · have hkJ : k ∉ Finset.univ \ I.val := fun h ↦ (Finset.mem_sdiff.mp h).2 hk
      simp only [evalHeadTail_eq, finset_val_map_update_of_mem hk,
        finset_val_map_update_of_notMem hkJ]
      rcases eq_or_ne ((I.val.erase k).val.map a) 0 with hrest | hrest
      · simp only [hrest, Multiset.cons_zero, bulletMultiset_singleton, starTail_add_left]
      · rw [bulletMultiset_cons_of_ne_zero C (x + y) hrest,
          bulletMultiset_cons_of_ne_zero C x hrest, bulletMultiset_cons_of_ne_zero C y hrest,
          map_add, LinearMap.add_apply, starTail_add_left]
    · have hkJ : k ∈ Finset.univ \ I.val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
      simp only [evalHeadTail_eq, finset_val_map_update_of_notMem hk,
        finset_val_map_update_of_mem hkJ, starTail_cons_eq_star, map_add]
  map_update_smul' := by
    intro inst a k c x; obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    by_cases hk : k ∈ I.val
    · have hkJ : k ∉ Finset.univ \ I.val := fun h ↦ (Finset.mem_sdiff.mp h).2 hk
      simp only [evalHeadTail_eq, finset_val_map_update_of_mem hk,
        finset_val_map_update_of_notMem hkJ]
      rcases eq_or_ne ((I.val.erase k).val.map a) 0 with hrest | hrest
      · simp only [hrest, Multiset.cons_zero, bulletMultiset_singleton, starTail_smul_left,
          RingHom.id_apply]
      · rw [bulletMultiset_cons_of_ne_zero C (c • x) hrest,
          bulletMultiset_cons_of_ne_zero C x hrest,
          map_smul, LinearMap.smul_apply, starTail_smul_left, RingHom.id_apply]
    · have hkJ : k ∈ Finset.univ \ I.val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
      simp only [evalHeadTail_eq, finset_val_map_update_of_notMem hk,
        finset_val_map_update_of_mem hkJ, starTail_cons_eq_star, map_smul, RingHom.id_apply]

/-- Pointwise formula expressing `ComTriAlgebra.subsetMonomial` via `evalHeadTail`. -/
theorem subsetMonomial_apply_evalHeadTail (C : ComTriAlgebra R A) {n : ℕ}
    (I : {S : Finset (Fin n) // S.Nonempty}) (a : Fin n → A) :
    C.subsetMonomial I a = C.evalHeadTail (I.val.val.map a) ((Finset.univ \ I.val).val.map a) := by
  rfl

/-! #### 2.1. Low-degree formulas ($n = 1, 2, 3$) -/

/-- For $n = 1$, every nonempty subset $I \subseteq \mathrm{Fin}(1)$ evaluates to $a_0$. -/
@[simp, grind =] theorem subsetMonomial_one (C : ComTriAlgebra R A)
    (I : {S : Finset (Fin 1) // S.Nonempty}) (a : Fin 1 → A) : C.subsetMonomial I a = a 0 := by
  have hI : I.val = {0} := by
    ext x; fin_cases x; rcases I.property with ⟨y, hy⟩; fin_cases y; simpa using hy
  rw [subsetMonomial_apply_evalHeadTail, show Finset.univ \ I.val = ∅ by rw [hI]; decide, hI]
  exact evalHeadTail_singleton_zero C (a 0)

private lemma pair_val {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j) :
    ({i, j} : Finset α).val = i ::ₘ {j} := by
  rw [← Finset.cons_eq_insert i {j} (by simp [hij]), Finset.cons_val]; rfl

/-- For $n = 2$ and $I = \{0\}$, `subsetMonomial` evaluates to $a_0 \ast a_1$. -/
@[simp, grind =] theorem subsetMonomial_two_zero (C : ComTriAlgebra R A) (a : Fin 2 → A)
    {h : ({0} : Finset (Fin 2)).Nonempty} : C.subsetMonomial ⟨{0}, h⟩ a = C.star (a 0) (a 1) := by
  rw [subsetMonomial_apply_evalHeadTail, show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide]
  simp [evalHeadTail_eq, bulletMultiset_singleton, starTail_singleton]

/-- For $n = 2$ and $I = \{1\}$, `subsetMonomial` evaluates to $a_1 \ast a_0$. -/
@[simp, grind =] theorem subsetMonomial_two_one (C : ComTriAlgebra R A) (a : Fin 2 → A)
    {h : ({1} : Finset (Fin 2)).Nonempty} : C.subsetMonomial ⟨{1}, h⟩ a = C.star (a 1) (a 0) := by
  rw [subsetMonomial_apply_evalHeadTail, show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide]
  simp [evalHeadTail_eq, bulletMultiset_singleton, starTail_singleton]

/-- For $n = 2$ and $I = \{0, 1\}$, `subsetMonomial` evaluates to $a_0 \bullet a_1$. -/
@[simp, grind =] theorem subsetMonomial_two_univ (C : ComTriAlgebra R A) (a : Fin 2 → A)
    {h : ({0, 1} : Finset (Fin 2)).Nonempty} :
    C.subsetMonomial ⟨{0, 1}, h⟩ a = C.bullet (a 0) (a 1) := by
  rw [subsetMonomial_apply_evalHeadTail,
    show (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ by decide, pair_val (by decide)]
  simp [evalHeadTail_eq, bulletMultiset_cons_of_ne_zero C (a 0) (Multiset.singleton_ne_zero (a 1)),
    bulletMultiset_singleton, starTail_zero]

private lemma subsetMonomial_three_singleton_helper (C : ComTriAlgebra R A) (a : Fin 3 → A)
    (i j k : Fin 3) (hjk : j ≠ k) {hi : ({i} : Finset (Fin 3)).Nonempty}
    (hJ : (Finset.univ : Finset (Fin 3)) \ {i} = {j, k}) :
    C.subsetMonomial ⟨{i}, hi⟩ a = C.star (C.star (a i) (a j)) (a k) := by
  rw [subsetMonomial_apply_evalHeadTail, hJ, pair_val hjk]
  simp only [evalHeadTail_eq, Finset.singleton_val, Multiset.map_singleton, Multiset.map_cons,
    bulletMultiset_singleton, starTail_cons, starTail_singleton]

private lemma subsetMonomial_three_pair_helper (C : ComTriAlgebra R A) (a : Fin 3 → A)
    (i j k : Fin 3) (hij : i ≠ j) {hij_ne : ({i, j} : Finset (Fin 3)).Nonempty}
    (hJ : (Finset.univ : Finset (Fin 3)) \ {i, j} = {k}) :
    C.subsetMonomial ⟨{i, j}, hij_ne⟩ a = C.star (C.bullet (a i) (a j)) (a k) := by
  rw [subsetMonomial_apply_evalHeadTail, hJ, pair_val hij]
  simp only [evalHeadTail_eq, Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton,
    bulletMultiset_cons_of_ne_zero C (a i) (Multiset.singleton_ne_zero (a j)),
    bulletMultiset_singleton, starTail_singleton]

/-- For $n = 3$ and $I = \{0\}$, `subsetMonomial` evaluates to $a_0 \ast (a_1 \ast a_2)$. -/
@[simp, grind =] theorem subsetMonomial_three_zero (C : ComTriAlgebra R A) (a : Fin 3 → A)
    {h : ({0} : Finset (Fin 3)).Nonempty} :
    C.subsetMonomial ⟨{0}, h⟩ a = C.star (a 0) (C.star (a 1) (a 2)) := by
  rw [subsetMonomial_three_singleton_helper C a 0 1 2 (by decide) (by decide), C.star_star]

/-- For $n = 3$ and $I = \{1\}$, `subsetMonomial` evaluates to $(a_1 \ast a_0) \ast a_2$. -/
@[simp, grind =] theorem subsetMonomial_three_one (C : ComTriAlgebra R A) (a : Fin 3 → A)
    {h : ({1} : Finset (Fin 3)).Nonempty} :
    C.subsetMonomial ⟨{1}, h⟩ a = C.star (C.star (a 1) (a 0)) (a 2) :=
  subsetMonomial_three_singleton_helper C a 1 0 2 (by decide) (by decide)

/-- For $n = 3$ and $I = \{2\}$, `subsetMonomial` evaluates to $(a_2 \ast a_1) \ast a_0$. -/
@[simp, grind =] theorem subsetMonomial_three_two (C : ComTriAlgebra R A) (a : Fin 3 → A)
    {h : ({2} : Finset (Fin 3)).Nonempty} :
    C.subsetMonomial ⟨{2}, h⟩ a = C.star (C.star (a 2) (a 1)) (a 0) :=
  subsetMonomial_three_singleton_helper C a 2 1 0 (by decide) (by decide)

/-- For $n = 3$ and $I = \{0, 1\}$, `subsetMonomial` evaluates to $(a_0 \bullet a_1) \ast a_2$. -/
@[simp, grind =] theorem subsetMonomial_three_zero_one (C : ComTriAlgebra R A) (a : Fin 3 → A)
    {h : ({0, 1} : Finset (Fin 3)).Nonempty} :
    C.subsetMonomial ⟨{0, 1}, h⟩ a = C.star (C.bullet (a 0) (a 1)) (a 2) :=
  subsetMonomial_three_pair_helper C a 0 1 2 (by decide) (by decide)

/-- For $n = 3$ and $I = \{0, 2\}$, `subsetMonomial` evaluates to $(a_0 \bullet a_2) \ast a_1$. -/
@[simp, grind =] theorem subsetMonomial_three_zero_two (C : ComTriAlgebra R A) (a : Fin 3 → A)
    {h : ({0, 2} : Finset (Fin 3)).Nonempty} :
    C.subsetMonomial ⟨{0, 2}, h⟩ a = C.star (C.bullet (a 0) (a 2)) (a 1) :=
  subsetMonomial_three_pair_helper C a 0 2 1 (by decide) (by decide)

/-- For $n = 3$ and $I = \{1, 2\}$, `subsetMonomial` evaluates to $(a_1 \bullet a_2) \ast a_0$. -/
@[simp, grind =] theorem subsetMonomial_three_one_two (C : ComTriAlgebra R A) (a : Fin 3 → A)
    {h : ({1, 2} : Finset (Fin 3)).Nonempty} :
    C.subsetMonomial ⟨{1, 2}, h⟩ a = C.star (C.bullet (a 1) (a 2)) (a 0) :=
  subsetMonomial_three_pair_helper C a 1 2 0 (by decide) (by decide)

/-- For $n = 3$ and $I = \{0, 1, 2\}$, evaluates to $a_0 \bullet (a_1 \bullet a_2)$. -/
@[simp, grind =] theorem subsetMonomial_three_univ (C : ComTriAlgebra R A) (a : Fin 3 → A)
    {h : ({0, 1, 2} : Finset (Fin 3)).Nonempty} :
    C.subsetMonomial ⟨{0, 1, 2}, h⟩ a = C.bullet (a 0) (C.bullet (a 1) (a 2)) := by
  have hI : ({0, 1, 2} : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ {2} := by
    rw [← Finset.cons_eq_insert 0 {1, 2} (by decide), Finset.cons_val, pair_val (by decide)]
  rw [subsetMonomial_apply_evalHeadTail, show (Finset.univ : Finset (Fin 3)) \ {0, 1, 2} = ∅ by
    decide]; dsimp only; rw [hI]
  simp only [evalHeadTail_eq, Finset.empty_val, Multiset.map_cons, Multiset.map_singleton,
    Multiset.map_zero, bulletMultiset_cons_of_ne_zero C (a 0) Multiset.cons_ne_zero,
    bulletMultiset_cons_of_ne_zero C (a 1) (Multiset.singleton_ne_zero (a 2)),
    bulletMultiset_singleton, starTail_zero]

/-! #### 2.2. Left and right boundary identities (`Fin.tail` and `Fin.init`) -/

private lemma union_val_of_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  ext x; rw [Multiset.count_add, Multiset.count_eq_of_nodup (s ∪ t).nodup,
    Multiset.count_eq_of_nodup s.nodup, Multiset.count_eq_of_nodup t.nodup]
  by_cases hxs : x ∈ s
  · simp [hxs, Finset.disjoint_left.mp h hxs]
  · simp [hxs]

private lemma finset_val_add_sdiff_univ {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    S.val + (Finset.univ \ S).val = (Finset.univ : Finset α).val := by
  rw [← union_val_of_disjoint disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ S)]

private lemma insert_val_of_notMem {α : Type*} [DecidableEq α] {x : α} {S : Finset α}
    (hx : x ∉ S) : (insert x S).val = x ::ₘ S.val := by
  rw [← Finset.cons_eq_insert x S hx, Finset.cons_val]

private lemma boundary_star_left (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (a : Fin (n + 1) → A) (p : Fin (n + 1))
    (e : Fin n ↪ Fin (n + 1))
    (hs : (Finset.univ : Finset (Fin (n + 1))) \ {p} = Finset.univ.map e) :
    C.star (a p) (C.subsetMonomial I' (a ∘ e)) =
      C.subsetMonomial ⟨{p}, Finset.singleton_nonempty p⟩ a := by
  rw [subsetMonomial_apply_evalHeadTail, subsetMonomial_apply_evalHeadTail]
  conv_lhs => rw [← evalHeadTail_singleton_zero C (a p)]
  rw [star_evalHeadTail C (finset_map_val_ne_zero_of_nonempty I'.property (a ∘ e))]; congr 1
  rw [zero_add, ← Multiset.map_add, finset_val_add_sdiff_univ I'.val, hs, Finset.map_val,
    Multiset.map_map]

private lemma boundary_star_right (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (a : Fin (n + 1) → A)
    (p : Fin (n + 1)) (e : Fin n ↪ Fin (n + 1)) (hp : p ∉ (Finset.univ \ I'.val).map e)
    (hsdiff : (Finset.univ : Finset (Fin (n + 1))) \ (I'.val.map e) =
      insert p ((Finset.univ \ I'.val).map e)) :
    C.star (C.subsetMonomial I' (a ∘ e)) (a p) =
        C.subsetMonomial ⟨I'.val.map e, I'.property.map⟩ a := by
  rw [subsetMonomial_apply_evalHeadTail, subsetMonomial_apply_evalHeadTail]
  conv_lhs => rw [← evalHeadTail_singleton_zero C (a p)]
  rw [star_evalHeadTail C (Multiset.singleton_ne_zero (a p))]; congr 1
  · rw [Finset.map_val, Multiset.map_map]
  · rw [add_zero, hsdiff, insert_val_of_notMem hp, Finset.map_val, Multiset.map_cons,
      Multiset.map_map, ← Multiset.singleton_add, add_comm]

private lemma boundary_bullet_left (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (a : Fin (n + 1) → A)
    (p : Fin (n + 1)) (e : Fin n ↪ Fin (n + 1)) (hp : p ∉ I'.val.map e)
    (hsdiff : (Finset.univ : Finset (Fin (n + 1))) \ insert p (I'.val.map e) =
      (Finset.univ \ I'.val).map e) :
    C.bullet (a p) (C.subsetMonomial I' (a ∘ e)) =
      C.subsetMonomial ⟨insert p (I'.val.map e), Finset.insert_nonempty _ _⟩ a := by
  rw [subsetMonomial_apply_evalHeadTail, subsetMonomial_apply_evalHeadTail]
  conv_lhs => rw [← evalHeadTail_singleton_zero C (a p)]
  rw [bullet_evalHeadTail C (Multiset.singleton_ne_zero (a p))
    (finset_map_val_ne_zero_of_nonempty I'.property (a ∘ e))]; congr 1
  · rw [insert_val_of_notMem hp, Finset.map_val, Multiset.map_cons, Multiset.map_map,
      Multiset.singleton_add]
  · rw [zero_add, hsdiff, Finset.map_val, Multiset.map_map]

/-- Left boundary `star` identity $a_0 \ast P_C(I')(\mathrm{tail}(a)) = P_C(\{0\})(a)$. -/
theorem star_zero_subsetMonomial_tail (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (a : Fin (n + 1) → A) :
    C.star (a 0) (C.subsetMonomial I' (Fin.tail a)) =
      C.subsetMonomial ⟨{0}, Finset.singleton_nonempty 0⟩ a :=
  boundary_star_left C I' a 0 (Fin.succEmb n)
    (by ext x; refine Fin.cases ?_ (fun i ↦ ?_) x <;> simp)

/-- Right `star` by $a_0$: $P_C(I')(\mathrm{tail}(a)) \ast a_0 = P_C(\sigma_0(I'))(a)$. -/
theorem subsetMonomial_tail_star_zero (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (a : Fin (n + 1) → A) :
    C.star (C.subsetMonomial I' (Fin.tail a)) (a 0) =
      C.subsetMonomial ⟨I'.val.map (Fin.succEmb n), I'.property.map⟩ a :=
  boundary_star_right C I' a 0 (Fin.succEmb n) (by simp)
    (by ext x; refine Fin.cases ?_ (fun i ↦ ?_) x <;> simp)

/-- Left boundary `bullet` identity:
$a_0 \bullet P_C(I')(\mathrm{tail}(a)) = P_C(\{0\} \cup \sigma_0(I'))(a)$. -/
theorem bullet_zero_subsetMonomial_tail (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (a : Fin (n + 1) → A) :
    C.bullet (a 0) (C.subsetMonomial I' (Fin.tail a)) =
      C.subsetMonomial ⟨insert 0 (I'.val.map (Fin.succEmb n)), Finset.insert_nonempty _ _⟩ a :=
  boundary_bullet_left C I' a 0 (Fin.succEmb n) (by simp)
    (by ext x; refine Fin.cases ?_ (fun i ↦ ?_) x <;> simp)

/-- Right boundary `star` identity $P_C(I')(\mathrm{init}(a)) \ast a_n = P_C(\iota_n(I'))(a)$. -/
theorem subsetMonomial_init_star_last (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (a : Fin (n + 1) → A) :
    C.star (C.subsetMonomial I' (Fin.init a)) (a (Fin.last n)) =
      C.subsetMonomial ⟨I'.val.map Fin.castSuccEmb, I'.property.map⟩ a :=
  boundary_star_right C I' a (Fin.last n) Fin.castSuccEmb (by simp)
    (by ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp)

/-- Left `star` by $a_n$: $a_n \ast P_C(I')(\mathrm{init}(a)) = P_C(\{n\})(a)$. -/
theorem star_last_subsetMonomial_init (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (a : Fin (n + 1) → A) :
    C.star (a (Fin.last n)) (C.subsetMonomial I' (Fin.init a)) =
      C.subsetMonomial ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ a :=
  boundary_star_left C I' a (Fin.last n) Fin.castSuccEmb
    (by ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp)

/-- Right boundary `bullet` identity:
$P_C(I')(\mathrm{init}(a)) \bullet a_n = P_C(\{n\} \cup \iota_n(I'))(a)$. -/
theorem bullet_subsetMonomial_init_last (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (a : Fin (n + 1) → A) :
    C.bullet (C.subsetMonomial I' (Fin.init a)) (a (Fin.last n)) =
      C.subsetMonomial
        ⟨insert (Fin.last n) (I'.val.map Fin.castSuccEmb), Finset.insert_nonempty _ _⟩ a := by
  rw [C.bullet_comm]
  exact boundary_bullet_left C I' a (Fin.last n) Fin.castSuccEmb (by simp)
    (by ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp)

/-! #### 2.3. Inner contraction identities (`Fin.contractNth`) -/

private lemma contractNth_castSucc_apply_of_ne {α : Type*} {n : ℕ} (j k : Fin n) (hk : k ≠ j)
    (op : α → α → α) (a : Fin (n + 1) → α) :
    Fin.contractNth j.castSucc op a k = a (j.succ.succAboveEmb k) := by
  rcases lt_trichotomy (k : ℕ) (j : ℕ) with hlt | heq | hgt
  · rw [Fin.contractNth_apply_of_lt j.castSucc op a k (by simpa using hlt),
      Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt _ _
        (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))]
  · exact absurd (Fin.ext heq) hk
  · rw [Fin.contractNth_apply_of_gt j.castSucc op a k (by simpa using hgt),
      Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc _ _
        (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))]

private lemma finset_map_contractNth_of_notMem {α : Type*} {n : ℕ} {S : Finset (Fin n)}
    {j : Fin n} (hj : j ∉ S) (op : α → α → α) (a : Fin (n + 1) → α) :
    S.val.map (Fin.contractNth j.castSucc op a) = (S.map j.succ.succAboveEmb).val.map a := by
  rw [Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun k hk ↦
    contractNth_castSucc_apply_of_ne j k (fun h ↦ hj (h ▸ Finset.mem_def.mpr hk)) op a

private lemma finset_map_contractNth_of_mem {α : Type*} {n : ℕ} {S : Finset (Fin n)}
    {j : Fin n} (hj : j ∈ S) (op : α → α → α) (a : Fin (n + 1) → α) :
    S.val.map (Fin.contractNth j.castSucc op a) =
      op (a j.castSucc) (a j.succ) ::ₘ ((S.erase j).map j.succ.succAboveEmb).val.map a := by
  rw [show S.val = j ::ₘ (S.erase j).val by rw [Finset.erase_val, Multiset.cons_erase hj],
    Multiset.map_cons, Fin.contractNth_apply_of_eq j.castSucc op a j (Fin.val_castSucc j).symm,
    finset_map_contractNth_of_notMem (Finset.notMem_erase j S)]

private lemma succAboveEmb_succ_self {n : ℕ} (j : Fin n) :
    j.succ.succAboveEmb j = j.castSucc := by
  rw [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt]
  exact Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)

private lemma castSucc_notMem_map_succAboveEmb {n : ℕ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ S) : j.castSucc ∉ S.map j.succ.succAboveEmb := by
  rw [← succAboveEmb_succ_self j, Finset.mem_map']; exact hj

private lemma succ_notMem_map_succAboveEmb {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    j.succ ∉ S.map j.succ.succAboveEmb := by
  intro h; rcases Finset.mem_map.mp h with ⟨k, _, hk⟩; exact Fin.succAbove_ne j.succ k hk

private lemma castSucc_ne_succ {n : ℕ} (j : Fin n) : j.castSucc ≠ j.succ := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega

private lemma sdiff_univ_map_succAboveEmb_of_notMem {n : ℕ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∉ S) :
    (Finset.univ : Finset (Fin (n + 1))) \ (S.map j.succ.succAboveEmb) =
      insert j.castSucc (insert j.succ (((Finset.univ \ S).erase j).map j.succ.succAboveEmb)) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hxs : x = j.succ
  · subst hxs; simp
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hxs
    rw [← Fin.succAboveEmb_apply] at hk; subst hk
    rw [← succAboveEmb_succ_self j, j.succ.succAboveEmb.injective.eq_iff, Finset.mem_map',
      Finset.mem_map', Finset.mem_erase, Finset.mem_sdiff]
    have hne : j.succ.succAboveEmb k ≠ j.succ := Fin.succAbove_ne j.succ k
    simp only [hne, false_or, Finset.mem_univ, true_and]
    by_cases hkj : k = j <;> simp [hkj, hj]

private lemma tail_val_sdiff_map_succAboveEmb_of_notMem {α : Type*} {n : ℕ}
    {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) (a : Fin (n + 1) → α) :
    ((Finset.univ : Finset (Fin (n + 1))) \ (S.map j.succ.succAboveEmb)).val.map a =
      a j.castSucc ::ₘ a j.succ ::ₘ
        (((Finset.univ \ S).erase j).map j.succ.succAboveEmb).val.map a := by
  let U := ((Finset.univ \ S).erase j).map j.succ.succAboveEmb
  have h2 : j.castSucc ∉ insert j.succ U := fun hm ↦
    (Finset.mem_insert.mp hm).elim (castSucc_ne_succ j)
      (castSucc_notMem_map_succAboveEmb (Finset.notMem_erase j _))
  rw [sdiff_univ_map_succAboveEmb_of_notMem hj, insert_val_of_notMem h2,
    insert_val_of_notMem (succ_notMem_map_succAboveEmb _ j), Multiset.map_cons, Multiset.map_cons]

private lemma subsetMonomial_contractNth_of_notMem_helper (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (j : Fin n) (hj : j ∉ I'.val)
    (op : A → A → A) (a : Fin (n + 1) → A)
    (hop : ∀ u : A, C.star u (op (a j.castSucc) (a j.succ)) =
      C.star (C.star u (a j.castSucc)) (a j.succ)) :
    C.subsetMonomial I' (Fin.contractNth j.castSucc op a) =
      C.subsetMonomial ⟨I'.val.map j.succ.succAboveEmb, I'.property.map⟩ a := by
  have hjJ : j ∈ Finset.univ \ I'.val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  rw [subsetMonomial_apply_evalHeadTail, subsetMonomial_apply_evalHeadTail,
    finset_map_contractNth_of_notMem hj, finset_map_contractNth_of_mem hjJ]; dsimp only
  rw [tail_val_sdiff_map_succAboveEmb_of_notMem hj a, evalHeadTail_eq, evalHeadTail_eq,
    starTail_cons, hop, ← starTail_cons, ← starTail_cons]

/-- Inner contraction at $j \notin I'$ with `op = C.star`. -/
theorem subsetMonomial_contractNth_star_of_notMem (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (j : Fin n) (hj : j ∉ I'.val) (a : Fin (n + 1) → A) :
    C.subsetMonomial I' (Fin.contractNth j.castSucc (fun x y ↦ C.star x y) a) =
      C.subsetMonomial ⟨I'.val.map j.succ.succAboveEmb, I'.property.map⟩ a :=
  subsetMonomial_contractNth_of_notMem_helper C I' j hj _ a fun u ↦ (C.star_star u _ _).symm

/-- Inner contraction at $j \notin I'$ with `op = fun x y ↦ C.star y x`. -/
theorem subsetMonomial_contractNth_star_flip_of_notMem (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (j : Fin n) (hj : j ∉ I'.val) (a : Fin (n + 1) → A) :
    C.subsetMonomial I' (Fin.contractNth j.castSucc (fun x y ↦ C.star y x) a) =
      C.subsetMonomial ⟨I'.val.map j.succ.succAboveEmb, I'.property.map⟩ a :=
  subsetMonomial_contractNth_of_notMem_helper C I' j hj _ a fun u ↦
    (C.star_right_comm u _ _).trans (C.star_star u _ _).symm

/-- Inner contraction at $j \notin I'$ with `op = C.bullet`. -/
theorem subsetMonomial_contractNth_bullet_of_notMem (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (j : Fin n) (hj : j ∉ I'.val) (a : Fin (n + 1) → A) :
    C.subsetMonomial I' (Fin.contractNth j.castSucc (fun x y ↦ C.bullet x y) a) =
      C.subsetMonomial ⟨I'.val.map j.succ.succAboveEmb, I'.property.map⟩ a :=
  subsetMonomial_contractNth_of_notMem_helper C I' j hj _ a fun u ↦
    (C.star_bullet u _ _).trans (C.star_star u _ _).symm

private lemma sdiff_erase_of_mem {n : ℕ} {I : Finset (Fin n)} {j : Fin n} (hj : j ∈ I) :
    (Finset.univ \ (I.erase j)).erase j = Finset.univ \ I := by
  ext k; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases hkj : k = j <;> simp [hkj, hj]

private lemma sdiff_univ_erase_of_mem {n : ℕ} {I : Finset (Fin n)} {j : Fin n} (hj : j ∈ I) :
    (Finset.univ : Finset (Fin (n + 1))) \ ((I.erase j).map j.succ.succAboveEmb) =
      insert j.castSucc (insert j.succ ((Finset.univ \ I).map j.succ.succAboveEmb)) := by
  rw [sdiff_univ_map_succAboveEmb_of_notMem (Finset.notMem_erase j I), sdiff_erase_of_mem hj]

private lemma evalHeadTail_star_head_cons (C : ComTriAlgebra R A) (x y : A) (r t : Multiset A) :
    C.evalHeadTail (C.star x y ::ₘ r) t = C.evalHeadTail (x ::ₘ r) (y ::ₘ t) := by
  simp only [evalHeadTail_eq]; rcases eq_or_ne r 0 with rfl | hr0
  · rw [Multiset.cons_zero, Multiset.cons_zero, bulletMultiset_singleton,
      bulletMultiset_singleton, starTail_cons]
  · rw [bulletMultiset_cons_of_ne_zero C _ hr0, bulletMultiset_cons_of_ne_zero C _ hr0,
      C.bullet_star_left, starTail_cons]

private lemma contractNth_star_mem_helper (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (j : Fin n) (hj : j ∈ I'.val)
    (op : A → A → A) (a : Fin (n + 1) → A) (p q : Fin (n + 1)) (hpq : p ≠ q)
    (hop : op (a j.castSucc) (a j.succ) = C.star (a p) (a q))
    (hp_rest : p ∉ (I'.val.erase j).map j.succ.succAboveEmb)
    (hp_tail : p ∉ (Finset.univ \ I'.val).map j.succ.succAboveEmb)
    (hq_tail : q ∉ (Finset.univ \ I'.val).map j.succ.succAboveEmb)
    (hpair : ({p, q} : Finset (Fin (n + 1))) = {j.castSucc, j.succ}) :
    C.subsetMonomial I' (Fin.contractNth j.castSucc op a) =
      C.subsetMonomial
        ⟨insert p ((I'.val.erase j).map j.succ.succAboveEmb), Finset.insert_nonempty _ _⟩ a := by
  let rest := (I'.val.erase j).map j.succ.succAboveEmb
  let tailJ := (Finset.univ \ I'.val).map j.succ.succAboveEmb
  have hjJ : j ∉ Finset.univ \ I'.val := fun h ↦ (Finset.mem_sdiff.mp h).2 hj
  have hsdiff : (Finset.univ : Finset (Fin (n + 1))) \ insert p rest = insert q tailJ := by
    ext x; have hx := Finset.ext_iff.mp (sdiff_univ_erase_of_mem hj) x
    have hpair_x := Finset.ext_iff.mp hpair x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx hpair_x ⊢
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨fun h1 ↦ (h1 ▸ h).elim hpq hp_tail, ?_⟩⟩
    · rcases hx.mp h2 with hcs | hsu | ht
      · exact Or.inl ((hpair_x.mpr (Or.inl hcs)).resolve_left h1)
      · exact Or.inl ((hpair_x.mpr (Or.inr hsu)).resolve_left h1)
      · exact Or.inr ht
    · rcases h with rfl | ht
      · exact (hpair_x.mp (Or.inr rfl)).elim (fun h1 ↦ hx.mpr (Or.inl h1))
          (fun h2 ↦ hx.mpr (Or.inr (Or.inl h2)))
      · exact hx.mpr (Or.inr (Or.inr ht))
  rw [subsetMonomial_apply_evalHeadTail, subsetMonomial_apply_evalHeadTail,
    finset_map_contractNth_of_mem hj, finset_map_contractNth_of_notMem hjJ, hop]
  change C.evalHeadTail (C.star (a p) (a q) ::ₘ rest.val.map a) (tailJ.val.map a) =
    C.evalHeadTail ((insert p rest).val.map a)
      (((Finset.univ : Finset (Fin (n + 1))) \ insert p rest).val.map a)
  rw [insert_val_of_notMem hp_rest, hsdiff, insert_val_of_notMem hq_tail, Multiset.map_cons,
    Multiset.map_cons, evalHeadTail_star_head_cons]

/-- Inner contraction at $j \in I'$ with `op = C.star`. -/
theorem subsetMonomial_contractNth_star_of_mem (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (j : Fin n) (hj : j ∈ I'.val) (a : Fin (n + 1) → A) :
    C.subsetMonomial I' (Fin.contractNth j.castSucc (fun x y ↦ C.star x y) a) =
      C.subsetMonomial
        ⟨insert j.castSucc ((I'.val.erase j).map j.succ.succAboveEmb), Finset.insert_nonempty _ _⟩
        a :=
  contractNth_star_mem_helper C I' j hj _ a j.castSucc j.succ (castSucc_ne_succ j) rfl
    (castSucc_notMem_map_succAboveEmb (Finset.notMem_erase j I'.val))
    (castSucc_notMem_map_succAboveEmb fun h ↦ (Finset.mem_sdiff.mp h).2 hj)
    (succ_notMem_map_succAboveEmb _ j) rfl

/-- Inner contraction at $j \in I'$ with `op = fun x y ↦ C.star y x`. -/
theorem subsetMonomial_contractNth_star_flip_of_mem (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (j : Fin n) (hj : j ∈ I'.val) (a : Fin (n + 1) → A) :
    C.subsetMonomial I' (Fin.contractNth j.castSucc (fun x y ↦ C.star y x) a) =
      C.subsetMonomial
        ⟨insert j.succ ((I'.val.erase j).map j.succ.succAboveEmb), Finset.insert_nonempty _ _⟩ a :=
  contractNth_star_mem_helper C I' j hj _ a j.succ j.castSucc (castSucc_ne_succ j).symm rfl
    (succ_notMem_map_succAboveEmb _ j) (succ_notMem_map_succAboveEmb _ j)
    (castSucc_notMem_map_succAboveEmb fun h ↦ (Finset.mem_sdiff.mp h).2 hj) (Finset.pair_comm _ _)

/-- Inner contraction at $j \in I'$ with `op = C.bullet`. -/
theorem subsetMonomial_contractNth_bullet_of_mem (C : ComTriAlgebra R A) {n : ℕ}
    (I' : {S : Finset (Fin n) // S.Nonempty}) (j : Fin n) (hj : j ∈ I'.val) (a : Fin (n + 1) → A) :
    C.subsetMonomial I' (Fin.contractNth j.castSucc (fun x y ↦ C.bullet x y) a) =
      C.subsetMonomial
        ⟨insert j.castSucc (insert j.succ ((I'.val.erase j).map j.succ.succAboveEmb)),
          Finset.insert_nonempty _ _⟩ a := by
  let rest := (I'.val.erase j).map j.succ.succAboveEmb
  let tailJ := (Finset.univ \ I'.val).map j.succ.succAboveEmb
  have hjJ : j ∉ Finset.univ \ I'.val := fun h ↦ (Finset.mem_sdiff.mp h).2 hj
  have hsu_not : j.succ ∉ rest := succ_notMem_map_succAboveEmb _ j
  have hcs_not : j.castSucc ∉ insert j.succ rest := fun hm ↦
    (Finset.mem_insert.mp hm).elim (castSucc_ne_succ j)
      (castSucc_notMem_map_succAboveEmb (Finset.notMem_erase j I'.val))
  have hsdiff : (Finset.univ : Finset (Fin (n + 1))) \
      insert j.castSucc (insert j.succ rest) = tailJ := by
    ext x; have hx := Finset.ext_iff.mp (sdiff_univ_erase_of_mem hj) x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hx ⊢
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ((hx.mp h3).resolve_left h1).resolve_left h2,
      fun h ↦ ⟨fun h1 ↦ castSucc_notMem_map_succAboveEmb hjJ (h1 ▸ h),
        fun h2 ↦ succ_notMem_map_succAboveEmb _ j (h2 ▸ h), hx.mpr (Or.inr (Or.inr h))⟩⟩
  rw [subsetMonomial_apply_evalHeadTail, subsetMonomial_apply_evalHeadTail,
    finset_map_contractNth_of_mem hj, finset_map_contractNth_of_notMem hjJ]
  change C.evalHeadTail (C.bullet (a j.castSucc) (a j.succ) ::ₘ rest.val.map a)
      (tailJ.val.map a) =
    C.evalHeadTail ((insert j.castSucc (insert j.succ rest)).val.map a)
      (((Finset.univ : Finset (Fin (n + 1))) \ insert j.castSucc (insert j.succ rest)).val.map a)
  rw [insert_val_of_notMem hcs_not, insert_val_of_notMem hsu_not, hsdiff, Multiset.map_cons,
    Multiset.map_cons, evalHeadTail_eq, evalHeadTail_eq]
  rcases eq_or_ne (rest.val.map a) 0 with hr0 | hr0
  · simp only [hr0, Multiset.cons_zero]
    rw [bulletMultiset_singleton,
      bulletMultiset_cons_of_ne_zero C (a j.castSucc) (Multiset.singleton_ne_zero (a j.succ)),
      bulletMultiset_singleton]
  · rw [bulletMultiset_cons_of_ne_zero C _ hr0,
      bulletMultiset_cons_of_ne_zero C (a j.castSucc) Multiset.cons_ne_zero,
      bulletMultiset_cons_of_ne_zero C (a j.succ) hr0, C.bullet_assoc]

end ComTriAlgebra

/-- Every `ComTriHom` intertwines `ComTriAlgebra.subsetMonomial`. -/
@[simp, grind =] theorem ComTriHom.map_subsetMonomial {C₁ : ComTriAlgebra R A}
    {C₂ : ComTriAlgebra R B} (φ : ComTriHom C₁ C₂) {n : ℕ}
    (I : {S : Finset (Fin n) // S.Nonempty}) (a : Fin n → A) :
    φ (C₁.subsetMonomial I a) = C₂.subsetMonomial I (φ ∘ a) := by
  rw [ComTriAlgebra.subsetMonomial_apply_evalHeadTail,
    ComTriAlgebra.subsetMonomial_apply_evalHeadTail,
    ComTriHom.map_evalHeadTail φ (finset_map_val_ne_zero_of_nonempty I.property a),
    Multiset.map_map, Multiset.map_map]

end SubsetMonomial

/-! ### 3. Concrete non-vacuity benchmarks on `Prod.comTriAlgebra ℤ` -/

section ProdBenchmarks

private lemma finset_fin2_nonempty_cases (S : Finset (Fin 2)) (hS : S.Nonempty) :
    S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · rcases hS with ⟨x, hx⟩; fin_cases x <;> contradiction

/-- On `Prod.comTriAlgebra ℤ`, the three nonempty subsets $\{0\}, \{1\}, \{0, 1\} \subseteq
\mathrm{Fin}(2)$ evaluate at $((1, 1), (2, 1))$ to $(2, 2)$, $(2, 1)$, and $(2, 0)$. -/
theorem prod_subsetMonomial_two_injective :
    Function.Injective (fun I : {S : Finset (Fin 2) // S.Nonempty} ↦
      (Prod.comTriAlgebra ℤ).subsetMonomial I ![((1 : ℤ), 1), (2, 1)]) := by
  rintro ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ heq
  rcases finset_fin2_nonempty_cases S₁ h₁ with rfl | rfl | rfl <;>
    rcases finset_fin2_nonempty_cases S₂ h₂ with rfl | rfl | rfl <;>
    simp_all [Prod.comTriAlgebra_star, Prod.comTriAlgebra_bullet]

/-- Every nonempty subset of $\mathrm{Fin}(2)$ evaluates to a nonzero element of
$\mathbb{Z} \times \mathbb{Z}$ at $((1, 1), (2, 1))$ in `Prod.comTriAlgebra ℤ`. -/
theorem prod_subsetMonomial_two_ne_zero (I : {S : Finset (Fin 2) // S.Nonempty}) :
    (Prod.comTriAlgebra ℤ).subsetMonomial I ![((1 : ℤ), 1), (2, 1)] ≠ 0 := by
  rcases I with ⟨S, hS⟩
  rcases finset_fin2_nonempty_cases S hS with rfl | rfl | rfl <;>
    simp [Prod.comTriAlgebra_star, Prod.comTriAlgebra_bullet]

end ProdBenchmarks

end RotaBaxter
