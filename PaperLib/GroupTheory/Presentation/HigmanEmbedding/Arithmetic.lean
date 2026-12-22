module

public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.Benign
public import Mathlib.GroupTheory.FreeGroup.Basic

import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.GroupTheory.HNNExtension.Basic
import TauCeti.GroupTheory.HNNExtension.Centralizer
import TauCeti.GroupTheory.HNNExtension.DehnTwist
import TauCeti.GroupTheory.HNNExtension.Double
import TauCeti.GroupTheory.HNNExtension.FreeFactor
import TauCeti.GroupTheory.HNNExtension.Map
import TauCeti.GroupTheory.HNNExtension.Torsion

/-!
# Arithmetic of Benign Sets and Partial-Automorphism Closure for Higman's Embedding Theorem

Benign-set arithmetic on `Fin m → ℤ` inside the finitely presented base group
`HigmanBase m := Multiplicative ℤ ∗ (Fin m → Multiplicative ℤ)`, together with the benign
partial-automorphism closure theorem used to encode recursive enumerability into benign subgroups.

## Main declarations

* `HigmanEmbedding.HigmanBase`, `instIsFinitelyPresented_higmanBase`, `baseC`, `baseVec`, `conjC`,
  `conjCHom`, `conjCHom_injective`, `conjSubgroup`, `conjSubgroup_union`, `conjSubgroup_inter`,
  `conjC_mem_conjSubgroup_iff`, `IsBenignSet`.
* `HigmanEmbedding.translateAut`, `linearAut`, `inclSnoc`, `inclSnoc_injective`,
  `conjSubgroup_comap_inclSnoc`, `IsBenignSet.{empty,singleton,of_finite,union,inter,
  image_addEquiv,preimage_addEquiv,translate,add_zsmul,snoc_zero,of_snoc_zero,cylinder,
  exists_last,univ}`.
* `HigmanEmbedding.isBenignSet_mul`, `isBenignSet_sq`, `isBenignSet_nonneg_one`,
  `IsBenignSet.{coord_nonneg,coord_pos,coord_eq}`.
* `HigmanEmbedding.partialAutClosure`, `isBenign_partialAutClosure`.
* `HigmanEmbedding.conjSubgroup_nonneg_one_ne_bot`, `conjSubgroup_nonneg_one_ne_top`,
  `exists_nontrivial_isBenignSet`.

## References

* Igor Dolinka, Robert D. Gray, *Prefix monoids of groups and right units of special inverse
  monoids*, arXiv:2304.08084 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u
open scoped Monoid.Coprod

namespace HigmanEmbedding

/-! ### 1. The Finitely Presented Base Group `HigmanBase m` and Free Basis `conjC` -/

section BaseGroup

/-- The finitely presented base group $\mathbb{Z} * \mathbb{Z}^m$ carrying the free basis
`conjC m` indexed by `Fin m → ℤ`. -/
abbrev HigmanBase (m : ℕ) : Type := Multiplicative ℤ ∗ (Fin m → Multiplicative ℤ)

private def piSnocEquiv (m : ℕ) :
    (Fin m → Multiplicative ℤ) × Multiplicative ℤ ≃* (Fin (m + 1) → Multiplicative ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last m))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv f := Fin.snoc_init_self f
  map_mul' p q := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma fp_fin_pi_mint : ∀ m : ℕ, Group.IsFinitelyPresented (Fin m → Multiplicative ℤ)
  | 0 => Group.IsFinitelyPresented.of_surjective (1 : FreeGroup (Fin 0) →* _)
      (fun _ ↦ ⟨1, Subsingleton.elim _ _⟩)
      ⟨∅, Set.finite_empty, le_antisymm (by simp) fun w _ ↦ by
        have hw : w = 1 := by
          rw [← FreeGroup.mk_toWord (x := w)]
          cases w.toWord with
          | nil => rfl
          | cons p _ => exact Fin.elim0 p.1
        exact hw ▸ one_mem _⟩
  | m + 1 => by have := fp_fin_pi_mint m; exact Group.IsFinitelyPresented.equiv (piSnocEquiv m)

/-- `HigmanBase m` is finitely presented for every `m : ℕ`. -/
instance instIsFinitelyPresented_higmanBase (m : ℕ) : Group.IsFinitelyPresented (HigmanBase m) := by
  have := fp_fin_pi_mint m; exact Group.IsFinitelyPresented.coprod

/-- The generator $c \in \mathbb{Z}$ embedded into the left factor of `HigmanBase m`. -/
def baseC (m : ℕ) : HigmanBase m := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ℤ))

/-- Definitional unfolding of `baseC`. -/
lemma baseC_def (m : ℕ) : baseC m = Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ℤ)) := rfl

/-- The vector $v \in \mathbb{Z}^m$ embedded into the right factor of `HigmanBase m`. -/
def baseVec (m : ℕ) (v : Fin m → ℤ) : HigmanBase m :=
  Monoid.Coprod.inr (fun i ↦ Multiplicative.ofAdd (v i))

/-- Definitional unfolding of `baseVec`. -/
lemma baseVec_def (m : ℕ) (v : Fin m → ℤ) :
    baseVec m v = Monoid.Coprod.inr (fun i ↦ Multiplicative.ofAdd (v i)) := rfl

@[simp, grind =] lemma baseVec_zero (m : ℕ) : baseVec m 0 = 1 := by
  rw [baseVec_def]; exact map_one _

@[simp, grind =] lemma baseVec_add (m : ℕ) (u v : Fin m → ℤ) :
    baseVec m (u + v) = baseVec m u * baseVec m v := by
  rw [baseVec_def, baseVec_def, baseVec_def, ← map_mul]; rfl

@[simp, grind =] lemma baseVec_neg (m : ℕ) (v : Fin m → ℤ) :
    baseVec m (-v) = (baseVec m v)⁻¹ := by rw [baseVec_def, baseVec_def, ← map_inv]; rfl

@[simp, grind =] lemma baseVec_sub (m : ℕ) (u v : Fin m → ℤ) :
    baseVec m (u - v) = baseVec m u * (baseVec m v)⁻¹ := by
  rw [sub_eq_add_neg, baseVec_add, baseVec_neg]

lemma baseC_zpow (m : ℕ) (k : ℤ) : (baseC m) ^ k = Monoid.Coprod.inl (Multiplicative.ofAdd k) := by
  rw [baseC_def, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- The conjugate generator $c_v = b(v)^{-1} c b(v) \in \mathrm{HigmanBase}\,m$. -/
def conjC (m : ℕ) (v : Fin m → ℤ) : HigmanBase m := (baseVec m v)⁻¹ * baseC m * baseVec m v

/-- Definitional unfolding of `conjC`. -/
lemma conjC_def (m : ℕ) (v : Fin m → ℤ) :
    conjC m v = (baseVec m v)⁻¹ * baseC m * baseVec m v := rfl

lemma conjC_zpow (m : ℕ) (v : Fin m → ℤ) (k : ℤ) :
    (conjC m v) ^ k = (baseVec m v)⁻¹ * (baseC m) ^ k * baseVec m v := by
  rw [conjC_def]
  simpa [MulAut.conj_apply] using (map_zpow (MulAut.conj ((baseVec m v)⁻¹)) (baseC m) k).symm

/-- The homomorphism `FreeGroup (Fin m → ℤ) →* HigmanBase m` sending `FreeGroup.of v` to
`conjC m v`. -/
def conjCHom (m : ℕ) : FreeGroup (Fin m → ℤ) →* HigmanBase m := FreeGroup.lift (conjC m)

/-- Definitional unfolding of `conjCHom`. -/
lemma conjCHom_def (m : ℕ) : conjCHom m = FreeGroup.lift (conjC m) := rfl

@[simp, grind =]
lemma conjCHom_of (m : ℕ) (v : Fin m → ℤ) : conjCHom m (FreeGroup.of v) = conjC m v := by
  simp [conjCHom_def]

/-! #### Freeness of `conjCHom` via Alternating Coproduct Normal Form -/

private lemma coprod_alt_prod_ne_one {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (l : List (G₁ ⊕ G₂)) (hne : l ≠ [])
    (hchain : l.IsChain (fun a b ↦ a.isLeft ≠ b.isLeft))
    (hne1 : ∀ x ∈ l, Sum.elim (· ≠ 1) (· ≠ 1) x) :
    (l.map (Sum.elim Monoid.Coprod.inl Monoid.Coprod.inr)).prod ≠ 1 := by
  let f₁ : Unit →* G₁ := 1; let f₂ : Unit →* G₂ := 1
  have hf₁ : Function.Injective f₁ := fun _ _ _ ↦ rfl
  have hf₂ : Function.Injective f₂ := fun _ _ _ ↦ rfl
  let ψ : G₁ ∗ G₂ →* Group.AmalgProd f₁ f₂ :=
    Monoid.Coprod.lift (Group.AmalgProd.inl f₁ f₂) (Group.AmalgProd.inr f₁ f₂)
  intro h1
  have hmem : Group.AmalgProd.eval f₁ f₂ l ∈ ((Group.AmalgProd.inl f₁ f₂).comp f₁).range :=
    ⟨(), by
      rw [MonoidHom.comp_apply, map_one, map_one, Group.AmalgProd.eval_def]
      have hψ := congrArg ψ h1; rw [map_one, map_list_prod, List.map_map] at hψ
      exact ((congrArg List.prod (List.map_congr_left fun x _ ↦ by cases x <;> rfl)).trans hψ).symm⟩
  refine Group.AmalgProd.eval_not_mem_base_range hf₁ hf₂ hne ⟨hchain, fun x hx ↦ ?_⟩ hmem
  cases x <;> rintro ⟨⟨⟩, rfl⟩ <;> exact hne1 _ hx rfl

private lemma freeGroup_mk_cons {α : Type*} (a : α) (b : Bool) (l : List (α × Bool)) :
    FreeGroup.mk ((a, b) :: l) = (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) *
      FreeGroup.mk l := by
  cases b
  · change FreeGroup.mk ([(a, false)] ++ l) = (FreeGroup.mk [(a, true)])⁻¹ * FreeGroup.mk l
    rw [← FreeGroup.mul_mk, FreeGroup.inv_mk]; rfl
  · change FreeGroup.mk ([(a, true)] ++ l) = FreeGroup.mk [(a, true)] * FreeGroup.mk l
    exact FreeGroup.mul_mk.symm

private def runExp (b : Bool) (n : ℕ) : ℤ := if b then (n + 1 : ℤ) else -((n + 1 : ℤ))

private lemma runExp_ne_zero (b : Bool) (n : ℕ) : runExp b n ≠ 0 := by
  cases b <;> simp [runExp] <;> omega

private def compressWord {α : Type*} [DecidableEq α] : List (α × Bool) → List (α × Bool × ℕ)
  | [] => []
  | (a, b) :: rest =>
    match compressWord rest with
    | [] => [(a, b, 0)]
    | (a', b', n) :: tl =>
      if a = a' ∧ b = b' then (a, b, n + 1) :: tl else (a, b, 0) :: (a', b', n) :: tl

private lemma compressWord_eq_nil_iff {α : Type*} [DecidableEq α] (w : List (α × Bool)) :
    compressWord w = [] ↔ w = [] := by
  cases w with
  | nil => simp [compressWord]
  | cons p rest =>
    rcases p with ⟨a, b⟩; simp only [compressWord]
    cases compressWord rest with
    | nil => simp
    | cons q tl => rcases q with ⟨a', b', n⟩; dsimp only; split_ifs <;> simp

private lemma compressWord_head_eq {α : Type*} [DecidableEq α] (a : α) (b : Bool)
    (rest : List (α × Bool)) : ∃ n tl, compressWord ((a, b) :: rest) = (a, b, n) :: tl := by
  simp only [compressWord]
  cases compressWord rest with
  | nil => exact ⟨0, [], rfl⟩
  | cons q tl =>
    rcases q with ⟨a', b', n⟩; dsimp only
    split_ifs <;> [exact ⟨n + 1, tl, rfl⟩; exact ⟨0, (a', b', n) :: tl, rfl⟩]

private lemma compressWord_chain_ne {α : Type*} [DecidableEq α] :
    ∀ {w : List (α × Bool)}, FreeGroup.IsReduced w →
      (compressWord w).IsChain (fun p q ↦ p.1 ≠ q.1)
  | [], _ => List.isChain_nil
  | [(_, _)], _ => by simp [compressWord]
  | (a₁, b₁) :: (a₂, b₂) :: rest, hred => by
    have h12 : a₁ = a₂ → b₁ = b₂ := (List.isChain_cons_cons.mp hred).1
    have ih := compressWord_chain_ne (List.isChain_cons.mp hred).2
    obtain ⟨n, tl, hcw⟩ := compressWord_head_eq a₂ b₂ rest
    rw [compressWord, hcw]; rw [hcw] at ih; dsimp only
    by_cases ha : a₁ = a₂
    · have hb : b₁ = b₂ := h12 ha; subst ha hb; simp only [and_self, ↓reduceIte]
      cases tl with
      | nil => exact List.isChain_singleton _
      | cons q tl' =>
        exact List.isChain_cons_cons.mpr
          ⟨(List.isChain_cons_cons.mp ih).1, (List.isChain_cons.mp ih).2⟩
    · simp only [ha, false_and, ↓reduceIte]; exact List.isChain_cons_cons.mpr ⟨ha, ih⟩

private lemma prod_compressWord {α : Type*} [DecidableEq α] :
    ∀ w : List (α × Bool),
      ((compressWord w).map fun p ↦ FreeGroup.of p.1 ^ runExp p.2.1 p.2.2).prod = FreeGroup.mk w
  | [] => rfl
  | (a, b) :: rest => by
    rw [freeGroup_mk_cons, ← prod_compressWord rest, compressWord]
    cases compressWord rest with
    | nil => cases b <;> simp [runExp]
    | cons q tl =>
      rcases q with ⟨a', b', n⟩; dsimp only
      by_cases h : a = a' ∧ b = b'
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, ↓reduceIte, List.map_cons, List.prod_cons, ← mul_assoc]
        congr 1; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, runExp]
          rw [show (FreeGroup.of a)⁻¹ * FreeGroup.of a ^ (-((n : ℤ) + 1)) =
            FreeGroup.of a ^ ((-1 : ℤ) + -((n : ℤ) + 1)) by rw [zpow_add, zpow_neg_one]]
          congr 1; omega
        · simp only [↓reduceIte, runExp]; rw [← zpow_one_add]; congr 1; omega
      · simp only [h, ↓reduceIte, List.map_cons, List.prod_cons]; cases b <;> simp [runExp]

private def midAltList (m : ℕ) :
    List ((Fin m → ℤ) × Bool × ℕ) → List (Multiplicative ℤ ⊕ (Fin m → Multiplicative ℤ))
  | [] => []
  | [(_, b, n)] => [Sum.inl (Multiplicative.ofAdd (runExp b n))]
  | (v₁, b₁, n₁) :: (v₂, b₂, n₂) :: rest =>
    Sum.inl (Multiplicative.ofAdd (runExp b₁ n₁)) ::
      Sum.inr (fun i ↦ Multiplicative.ofAdd (v₁ i - v₂ i)) ::
      midAltList m ((v₂, b₂, n₂) :: rest)

private lemma midAltList_props (m : ℕ) :
    ∀ (r : List ((Fin m → ℤ) × Bool × ℕ)) (v₁ : Fin m → ℤ) (b₁ : Bool) (n₁ : ℕ)
      (tail : List ((Fin m → ℤ) × Bool × ℕ)),
      r = (v₁, b₁, n₁) :: tail → r.IsChain (fun p q ↦ p.1 ≠ q.1) →
      ∃ (vLast : Fin m → ℤ),
        (midAltList m r).IsChain (fun a b ↦ a.isLeft ≠ b.isLeft) ∧
        (∀ x ∈ midAltList m r, Sum.elim (· ≠ 1) (· ≠ 1) x) ∧
        (∃ a, (midAltList m r).head? = some (Sum.inl a)) ∧
        (∃ a, (midAltList m r).getLast? = some (Sum.inl a)) ∧
        (baseVec m v₁)⁻¹ *
          ((midAltList m r).map (Sum.elim Monoid.Coprod.inl Monoid.Coprod.inr)).prod *
          baseVec m vLast =
        (r.map fun p ↦ (conjC m p.1) ^ runExp p.2.1 p.2.2).prod := by
  intro r; induction r with
  | nil => intro _ _ _ _ h; cases h
  | cons p₁ rest ih =>
    intro v₁ b₁ n₁ tail hEq hch; obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
    cases rest with
    | nil =>
      refine ⟨v₁, List.isChain_singleton _, fun x hx ↦ ?_, ⟨_, rfl⟩, ⟨_, rfl⟩,
        by simp [midAltList, conjC_zpow, baseC_zpow]⟩
      obtain rfl := List.mem_singleton.mp hx
      exact fun h0 ↦ runExp_ne_zero b₁ n₁ (congrArg Multiplicative.toAdd h0)
    | cons p₂ rest' =>
      rcases p₂ with ⟨v₂, b₂, n₂⟩
      have hv12 : v₁ ≠ v₂ := (List.isChain_cons_cons.mp hch).1
      obtain ⟨vLast, hch', hne', ⟨aH, haH⟩, ⟨aL, haL⟩, hprod⟩ :=
        ih v₂ b₂ n₂ rest' rfl (List.isChain_cons.mp hch).2
      refine ⟨vLast, ?_, ?_, ⟨_, rfl⟩,
        ⟨aL, by simp only [midAltList, List.getLast?_cons, haL]; rfl⟩, ?_⟩
      · simp only [midAltList]
        refine List.isChain_cons_cons.mpr ⟨by simp, List.isChain_cons.mpr ⟨fun y hy ↦ ?_, hch'⟩⟩
        rw [haH] at hy; obtain rfl := Option.some.inj hy; simp
      · intro x hx; simp only [midAltList, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx'
        · exact fun h0 ↦ runExp_ne_zero b₁ n₁ (congrArg Multiplicative.toAdd h0)
        · intro h0; apply hv12; ext i
          exact sub_eq_zero.mp (congrArg Multiplicative.toAdd (congrFun h0 i))
        · exact hne' x hx'
      · have hL : midAltList m ((v₁, b₁, n₁) :: (v₂, b₂, n₂) :: rest') =
            Sum.inl (Multiplicative.ofAdd (runExp b₁ n₁)) ::
              Sum.inr (fun i ↦ Multiplicative.ofAdd (v₁ i - v₂ i)) ::
              midAltList m ((v₂, b₂, n₂) :: rest') := rfl
        rw [hL, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Sum.elim_inl,
          Sum.elim_inr, List.map_cons, List.prod_cons, ← hprod, ← baseC_zpow m (runExp b₁ n₁),
          show Monoid.Coprod.inr (fun i ↦ Multiplicative.ofAdd (v₁ i - v₂ i)) =
            baseVec m (v₁ - v₂) from rfl, baseVec_sub, conjC_zpow]; group

/-- The conjugates `conjC m v` (`v : Fin m → ℤ`) freely generate a free subgroup of `HigmanBase m`:
`conjCHom m` is injective. -/
theorem conjCHom_injective (m : ℕ) : Function.Injective (conjCHom m) := by
  classical
  rw [injective_iff_map_eq_one]; intro x hx; by_contra hx1
  have hrcne : compressWord x.toWord ≠ [] := fun h ↦
    hx1 (FreeGroup.toWord_eq_nil_iff.mp ((compressWord_eq_nil_iff _).mp h))
  rcases hrc : compressWord x.toWord with _ | ⟨⟨v₁, b₁, n₁⟩, tail⟩
  · exact hrcne hrc
  obtain ⟨vLast, hch, hne1, ⟨aH, haH⟩, ⟨aL, haL⟩, hprod⟩ :=
    midAltList_props m ((v₁, b₁, n₁) :: tail) v₁ b₁ n₁ tail rfl
      (hrc ▸ compressWord_chain_ne FreeGroup.isReduced_toWord)
  let mid := midAltList m ((v₁, b₁, n₁) :: tail)
  have hmid_ne : mid ≠ [] := fun h0 ↦ by
    rw [show midAltList m ((v₁, b₁, n₁) :: tail) = [] from h0] at haH; cases haH
  have hx_eq : conjCHom m x = (baseVec m v₁)⁻¹ *
      (mid.map (Sum.elim Monoid.Coprod.inl Monoid.Coprod.inr)).prod * baseVec m vLast := by
    rw [hprod, ← FreeGroup.mk_toWord (x := x), ← prod_compressWord x.toWord, hrc, map_list_prod,
      List.map_map]
    exact congrArg List.prod (List.map_congr_left fun p _ ↦ by simp [map_zpow])
  let pre : List (Multiplicative ℤ ⊕ (Fin m → Multiplicative ℤ)) :=
    if v₁ = 0 then [] else [Sum.inr (fun i ↦ Multiplicative.ofAdd (-v₁ i))]
  let post : List (Multiplicative ℤ ⊕ (Fin m → Multiplicative ℤ)) :=
    if vLast = 0 then [] else [Sum.inr (fun i ↦ Multiplicative.ofAdd (vLast i))]
  have hpre_prod : (pre.map (Sum.elim Monoid.Coprod.inl Monoid.Coprod.inr)).prod =
      (baseVec m v₁)⁻¹ := by
    dsimp only [pre]; split_ifs with h0
    · simp [h0]
    · simp only [List.map_singleton, List.prod_singleton, Sum.elim_inr]
      exact (baseVec_neg m v₁).symm ▸ rfl
  have hpost_prod : (post.map (Sum.elim Monoid.Coprod.inl Monoid.Coprod.inr)).prod =
      baseVec m vLast := by
    dsimp only [post]; split_ifs with h0
    · simp [h0]
    · simp [baseVec_def]
  have hpre_mid_ch : (pre ++ mid).IsChain (fun a b ↦ a.isLeft ≠ b.isLeft) := by
    dsimp only [pre]; split_ifs
    · simpa using hch
    · refine List.isChain_cons.mpr ⟨fun y hy ↦ ?_, hch⟩
      change mid.head? = some y at hy; rw [show mid.head? = some (Sum.inl aH) from haH] at hy
      obtain rfl := Option.some.inj hy; simp
  have hfull_ch : (pre ++ mid ++ post).IsChain (fun a b ↦ a.isLeft ≠ b.isLeft) := by
    dsimp only [post]; split_ifs
    · simpa using hpre_mid_ch
    · refine List.isChain_append.mpr ⟨hpre_mid_ch, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
      rw [List.getLast?_append_of_ne_nil _ hmid_ne, haL] at hx
      obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy; simp
  have hfull_ne1 : ∀ z ∈ pre ++ mid ++ post, Sum.elim (· ≠ 1) (· ≠ 1) z := by
    intro z hz; simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · dsimp only [pre] at hz; split_ifs at hz with h0
      · cases hz
      · obtain rfl := List.mem_singleton.mp hz; intro h1; apply h0; ext i
        exact neg_eq_zero.mp (congrArg Multiplicative.toAdd (congrFun h1 i))
    · exact hne1 z hz
    · dsimp only [post] at hz; split_ifs at hz with h0
      · cases hz
      · obtain rfl := List.mem_singleton.mp hz; intro h1; apply h0; ext i
        exact congrArg Multiplicative.toAdd (congrFun h1 i)
  refine coprod_alt_prod_ne_one (pre ++ mid ++ post)
    (fun h0 ↦ hmid_ne (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h0).1).2)
    hfull_ch hfull_ne1 ?_
  simp only [List.map_append, List.prod_append, hpre_prod, hpost_prod]
  exact hx_eq.symm.trans hx

/-! #### Lattice Correspondence for `conjSubgroup` and `IsBenignSet` -/

/-- The subgroup of `HigmanBase m` generated by `{conjC m v | v ∈ X}`. -/
def conjSubgroup (m : ℕ) (X : Set (Fin m → ℤ)) : Subgroup (HigmanBase m) :=
  Subgroup.closure (conjC m '' X)

/-- Definitional unfolding of `conjSubgroup`. -/
lemma conjSubgroup_def (m : ℕ) (X : Set (Fin m → ℤ)) :
    conjSubgroup m X = Subgroup.closure (conjC m '' X) := rfl

lemma conjSubgroup_eq_map (m : ℕ) (X : Set (Fin m → ℤ)) :
    conjSubgroup m X = (Subgroup.closure (FreeGroup.of '' X)).map (conjCHom m) := by
  rw [conjSubgroup_def, MonoidHom.map_closure, ← Set.image_comp]; rfl

private lemma conjSubgroup_map_eq {m n : ℕ} (f : HigmanBase m →* HigmanBase n)
    (g : (Fin m → ℤ) → (Fin n → ℤ)) (h : ∀ v, f (conjC m v) = conjC n (g v))
    (X : Set (Fin m → ℤ)) : (conjSubgroup m X).map f = conjSubgroup n (g '' X) := by
  rw [conjSubgroup_def, conjSubgroup_def, MonoidHom.map_closure, ← Set.image_comp,
    ← Set.image_comp]; congr 1; exact Set.image_congr fun v _ ↦ h v

private lemma mem_map_iff_of_injective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) (K : Subgroup G) (g : G) : f g ∈ K.map f ↔ g ∈ K :=
  ⟨by rintro ⟨x, hx, hEq⟩; exact hf hEq ▸ hx, fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma freeGroup_mem_closure_of_iff {α : Type*} [DecidableEq α] (S : Set α)
    (w : FreeGroup α) :
    w ∈ Subgroup.closure (FreeGroup.of '' S) ↔ ∀ p ∈ w.toWord, p.1 ∈ S := by
  constructor
  · intro hw
    let K : Subgroup (FreeGroup α) :=
      { carrier := {x | ∀ p ∈ x.toWord, p.1 ∈ S}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy p hp ↦
          (List.mem_append.mp ((FreeGroup.toWord_mul_sublist x y).subset hp)).elim (hx p) (hy p)
        inv_mem' := fun {x} hx p hp ↦ by
          rw [FreeGroup.toWord_inv] at hp
          simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp; exact hx q hq }
    have hle : Subgroup.closure (FreeGroup.of '' S) ≤ K := by
      rw [Subgroup.closure_le]; rintro _ ⟨a, ha, rfl⟩ p hp
      simp only [FreeGroup.toWord_of, List.mem_singleton] at hp; exact hp ▸ ha
    exact hle hw
  · intro hw; rw [← FreeGroup.mk_toWord (x := w)]
    generalize w.toWord = l at hw; induction l with
    | nil => exact one_mem _
    | cons p rest ih =>
      rcases p with ⟨a, b⟩
      have ha : FreeGroup.of a ∈ Subgroup.closure (FreeGroup.of '' S) :=
        Subgroup.subset_closure ⟨a, hw (a, b) List.mem_cons_self, rfl⟩
      have hrest := ih (fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
      rw [freeGroup_mk_cons]; cases b
      · exact mul_mem (inv_mem ha) hrest
      · exact mul_mem ha hrest

/-- Union of index sets corresponds to join of conjugate subgroups. -/
theorem conjSubgroup_union (m : ℕ) (X Y : Set (Fin m → ℤ)) :
    conjSubgroup m (X ∪ Y) = conjSubgroup m X ⊔ conjSubgroup m Y := by
  simp [conjSubgroup_def, Set.image_union, Subgroup.closure_union]

/-- Indexed union of index sets corresponds to `iSup` of conjugate subgroups. -/
theorem conjSubgroup_iUnion {ι : Sort*} (m : ℕ) (X : ι → Set (Fin m → ℤ)) :
    conjSubgroup m (⋃ i, X i) = ⨆ i, conjSubgroup m (X i) := by
  simp [conjSubgroup_def, Set.image_iUnion, Subgroup.closure_iUnion]

/-- Intersection of index sets corresponds to meet of conjugate subgroups (by freeness of
`conjCHom m`). -/
theorem conjSubgroup_inter (m : ℕ) (X Y : Set (Fin m → ℤ)) :
    conjSubgroup m (X ∩ Y) = conjSubgroup m X ⊓ conjSubgroup m Y := by
  classical
  rw [conjSubgroup_eq_map, conjSubgroup_eq_map, conjSubgroup_eq_map,
    ← Subgroup.map_inf_eq _ _ _ (conjCHom_injective m)]
  congr 1; ext w
  simp only [Subgroup.mem_inf, freeGroup_mem_closure_of_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun p hp ↦ (h p hp).1, fun p hp ↦ (h p hp).2⟩,
    fun ⟨h₁, h₂⟩ p hp ↦ ⟨h₁ p hp, h₂ p hp⟩⟩

/-- A basis element `conjC m v` lies in `conjSubgroup m X` if and only if `v ∈ X`. -/
@[simp, grind =]
theorem conjC_mem_conjSubgroup_iff (m : ℕ) (X : Set (Fin m → ℤ)) (v : Fin m → ℤ) :
    conjC m v ∈ conjSubgroup m X ↔ v ∈ X := by
  classical
  rw [conjSubgroup_eq_map, ← conjCHom_of m v, mem_map_iff_of_injective (conjCHom_injective m),
    freeGroup_mem_closure_of_iff]; simp

/-- A subset `X ⊆ (Fin m → ℤ)` is **benign** if `conjSubgroup m X` is a benign subgroup of
`HigmanBase m`. -/
def IsBenignSet {m : ℕ} (X : Set (Fin m → ℤ)) : Prop := (conjSubgroup m X).IsBenign

/-- Definitional unfolding of `IsBenignSet`. -/
lemma isBenignSet_def {m : ℕ} (X : Set (Fin m → ℤ)) :
    IsBenignSet X = (conjSubgroup m X).IsBenign := rfl

@[simp, grind =]
lemma isBenignSet_iff {m : ℕ} (X : Set (Fin m → ℤ)) :
    IsBenignSet X ↔ (conjSubgroup m X).IsBenign := Iff.rfl

end BaseGroup

/-! ### 2. Benign Set Algebra on `Fin m → ℤ` -/

section BenignSetAlgebra

/-- Translation automorphism of `HigmanBase m` sending
`inl x ↦ (baseVec m v₀)⁻¹ * inl x * baseVec m v₀` and fixing `inr`, so that
`translateAut m v₀ (conjC m v) = conjC m (v + v₀)`. -/
def translateAut (m : ℕ) (v₀ : Fin m → ℤ) : MulAut (HigmanBase m) :=
  let fwd : HigmanBase m →* HigmanBase m :=
    Monoid.Coprod.lift ((MulAut.conj ((baseVec m v₀)⁻¹)).toMonoidHom.comp Monoid.Coprod.inl)
      Monoid.Coprod.inr
  let bwd : HigmanBase m →* HigmanBase m :=
    Monoid.Coprod.lift ((MulAut.conj ((baseVec m (-v₀))⁻¹)).toMonoidHom.comp Monoid.Coprod.inl)
      Monoid.Coprod.inr
  { toFun := fwd
    invFun := bwd
    map_mul' := fwd.map_mul
    left_inv := fun z ↦ DFunLike.congr_fun
      (Monoid.Coprod.hom_ext
        (MonoidHom.ext fun x ↦ by
          have hg : bwd (baseVec m v₀) = baseVec m v₀ := Monoid.Coprod.lift_apply_inr _ _ _
          have h1 : fwd (Monoid.Coprod.inl x) =
              (baseVec m v₀)⁻¹ * Monoid.Coprod.inl x * baseVec m v₀ := by
            simp only [fwd, Monoid.Coprod.lift_apply_inl, MonoidHom.comp_apply,
              MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
          have h2 : bwd (Monoid.Coprod.inl x) =
              baseVec m v₀ * Monoid.Coprod.inl x * (baseVec m v₀)⁻¹ := by
            simp only [bwd, Monoid.Coprod.lift_apply_inl, MonoidHom.comp_apply,
              MulEquiv.coe_toMonoidHom, MulAut.conj_apply, baseVec_neg, inv_inv]
          change bwd (fwd (Monoid.Coprod.inl x)) = Monoid.Coprod.inl x
          rw [h1, map_mul, map_mul, map_inv, hg, h2, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
            ← mul_assoc, inv_mul_cancel, one_mul])
        (MonoidHom.ext fun y ↦ by
          change bwd (fwd (Monoid.Coprod.inr y)) = Monoid.Coprod.inr y
          simp only [fwd, bwd, Monoid.Coprod.lift_apply_inr]) : bwd.comp fwd = MonoidHom.id _) z
    right_inv := fun z ↦ DFunLike.congr_fun
      (Monoid.Coprod.hom_ext
        (MonoidHom.ext fun x ↦ by
          have hf : fwd (baseVec m v₀) = baseVec m v₀ := Monoid.Coprod.lift_apply_inr _ _ _
          have h1 : fwd (Monoid.Coprod.inl x) =
              (baseVec m v₀)⁻¹ * Monoid.Coprod.inl x * baseVec m v₀ := by
            simp only [fwd, Monoid.Coprod.lift_apply_inl, MonoidHom.comp_apply,
              MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
          have h2 : bwd (Monoid.Coprod.inl x) =
              baseVec m v₀ * Monoid.Coprod.inl x * (baseVec m v₀)⁻¹ := by
            simp only [bwd, Monoid.Coprod.lift_apply_inl, MonoidHom.comp_apply,
              MulEquiv.coe_toMonoidHom, MulAut.conj_apply, baseVec_neg, inv_inv]
          change fwd (bwd (Monoid.Coprod.inl x)) = Monoid.Coprod.inl x
          rw [h2, map_mul, map_mul, map_inv, hf, h1, mul_assoc, mul_assoc, mul_inv_cancel, mul_one,
            ← mul_assoc, mul_inv_cancel, one_mul])
        (MonoidHom.ext fun y ↦ by
          change fwd (bwd (Monoid.Coprod.inr y)) = Monoid.Coprod.inr y
          simp only [fwd, bwd, Monoid.Coprod.lift_apply_inr]) : fwd.comp bwd = MonoidHom.id _) z }

private lemma translateAut_inl (m : ℕ) (v₀ : Fin m → ℤ) (x : Multiplicative ℤ) :
    translateAut m v₀ (Monoid.Coprod.inl x) =
      (baseVec m v₀)⁻¹ * Monoid.Coprod.inl x * baseVec m v₀ := by
  change Monoid.Coprod.lift ((MulAut.conj ((baseVec m v₀)⁻¹)).toMonoidHom.comp Monoid.Coprod.inl)
    Monoid.Coprod.inr (Monoid.Coprod.inl x) = _
  simp only [Monoid.Coprod.lift_apply_inl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]

private lemma translateAut_inr (m : ℕ) (v₀ : Fin m → ℤ) (y : Fin m → Multiplicative ℤ) :
    translateAut m v₀ (Monoid.Coprod.inr y) = Monoid.Coprod.inr y := by
  change Monoid.Coprod.lift ((MulAut.conj ((baseVec m v₀)⁻¹)).toMonoidHom.comp Monoid.Coprod.inl)
    Monoid.Coprod.inr (Monoid.Coprod.inr y) = _
  exact Monoid.Coprod.lift_apply_inr _ _ y

@[simp, grind =] lemma translateAut_baseC (m : ℕ) (v₀ : Fin m → ℤ) :
    translateAut m v₀ (baseC m) = (baseVec m v₀)⁻¹ * baseC m * baseVec m v₀ :=
  translateAut_inl m v₀ (Multiplicative.ofAdd 1)

@[simp, grind =] lemma translateAut_baseVec (m : ℕ) (v₀ v : Fin m → ℤ) :
    translateAut m v₀ (baseVec m v) = baseVec m v :=
  translateAut_inr m v₀ _

@[simp, grind =]
theorem translateAut_conjC (m : ℕ) (v₀ v : Fin m → ℤ) :
    translateAut m v₀ (conjC m v) = conjC m (v + v₀) := by
  rw [conjC_def, map_mul, map_mul, map_inv, translateAut_baseVec, translateAut_baseC,
    conjC_def, baseVec_add, mul_inv_rev]
  have h1 : baseVec m v₀ * baseVec m v = baseVec m v * baseVec m v₀ := by
    rw [← baseVec_add, ← baseVec_add, add_comm]
  have h2 : (baseVec m v)⁻¹ * (baseVec m v₀)⁻¹ = (baseVec m v₀)⁻¹ * (baseVec m v)⁻¹ := by
    rw [← mul_inv_rev, ← mul_inv_rev, h1]
  rw [← mul_assoc, ← mul_assoc, h2]; group; rw [mul_assoc, h1]; group

private lemma translateAut_zpow (m : ℕ) (v₀ : Fin m → ℤ) (k : ℤ) :
    (translateAut m v₀) ^ k = translateAut m (k • v₀) := by
  let f : Multiplicative (Fin m → ℤ) →* MulAut (HigmanBase m) :=
    { toFun := fun x ↦ translateAut m (Multiplicative.toAdd x)
      map_one' := MulEquiv.toMonoidHom_injective <| Monoid.Coprod.hom_ext
        (MonoidHom.ext fun x ↦ by
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.one_apply, toAdd_one,
            translateAut_inl, baseVec_zero, inv_one, one_mul, mul_one])
        (MonoidHom.ext fun y ↦ by
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.one_apply,
            translateAut_inr])
      map_mul' := fun x y ↦ MulEquiv.toMonoidHom_injective <| Monoid.Coprod.hom_ext
        (MonoidHom.ext fun a ↦ by
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.mul_apply, toAdd_mul,
            translateAut_inl, map_mul, map_inv, translateAut_baseVec, baseVec_add, mul_inv_rev]
          group)
        (MonoidHom.ext fun z ↦ by
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.mul_apply,
            translateAut_inr]) }
  simpa [f, ofAdd_zsmul] using (map_zpow f (Multiplicative.ofAdd v₀) k).symm

/-- Linear automorphism of `HigmanBase m` induced by `e : (Fin m → ℤ) ≃+ (Fin m → ℤ)`, fixing
`baseC m` and sending `conjC m v ↦ conjC m (e v)`. -/
def linearAut (m : ℕ) (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) : MulAut (HigmanBase m) :=
  MulEquiv.coprodCongr (MulEquiv.refl (Multiplicative ℤ))
    { toFun := fun y i ↦ Multiplicative.ofAdd (e (fun j ↦ Multiplicative.toAdd (y j)) i)
      invFun := fun y i ↦ Multiplicative.ofAdd (e.symm (fun j ↦ Multiplicative.toAdd (y j)) i)
      left_inv := fun y ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp
      map_mul' := fun y₁ y₂ ↦ by
        ext i; change Multiplicative.ofAdd (e ((fun j ↦ Multiplicative.toAdd (y₁ j)) +
          (fun j ↦ Multiplicative.toAdd (y₂ j))) i) = _
        rw [map_add, Pi.add_apply, ofAdd_add]; rfl }

@[simp, grind =] lemma linearAut_baseC (m : ℕ) (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) :
    linearAut m e (baseC m) = baseC m := rfl

@[simp, grind =] lemma linearAut_baseVec (m : ℕ) (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) (v : Fin m → ℤ) :
    linearAut m e (baseVec m v) = baseVec m (e v) := rfl

@[simp, grind =] theorem linearAut_conjC (m : ℕ) (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) (v : Fin m → ℤ) :
    linearAut m e (conjC m v) = conjC m (e v) := by simp [conjC_def]

/-- Canonical embedding `HigmanBase m →* HigmanBase (m + 1)` extending `v ↦ Fin.snoc v 0`. -/
def inclSnoc (m : ℕ) : HigmanBase m →* HigmanBase (m + 1) :=
  Monoid.Coprod.map (MonoidHom.id (Multiplicative ℤ))
    { toFun := fun f ↦ Fin.snoc f 1
      map_one' := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_mul' := fun f g ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }

/-- `inclSnoc m` is injective. -/
theorem inclSnoc_injective (m : ℕ) : Function.Injective (inclSnoc m) := by
  let proj : HigmanBase (m + 1) →* HigmanBase m :=
    Monoid.Coprod.map (MonoidHom.id (Multiplicative ℤ))
      { toFun := fun f ↦ Fin.init f, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  refine Function.LeftInverse.injective (g := proj) fun x ↦ ?_
  have hcomp : proj.comp (inclSnoc m) = MonoidHom.id _ := Monoid.Coprod.hom_ext rfl
    (MonoidHom.ext fun f ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, inclSnoc, proj,
        Monoid.Coprod.map_apply_inr, MonoidHom.coe_mk, OneHom.coe_mk]
      congr 1; ext i
      exact Fin.snoc_castSucc (α := fun _ ↦ Multiplicative ℤ) 1 f i)
  exact DFunLike.congr_fun hcomp x

@[simp, grind =] lemma inclSnoc_baseC (m : ℕ) : inclSnoc m (baseC m) = baseC (m + 1) := rfl

@[simp, grind =] lemma inclSnoc_baseVec (m : ℕ) (v : Fin m → ℤ) :
    inclSnoc m (baseVec m v) = baseVec (m + 1) (Fin.snoc v 0) := by
  simp only [inclSnoc, baseVec_def, Monoid.Coprod.map_apply_inr, MonoidHom.coe_mk, OneHom.coe_mk]
  congr 1

@[simp, grind =] theorem inclSnoc_conjC (m : ℕ) (v : Fin m → ℤ) :
    inclSnoc m (conjC m v) = conjC (m + 1) (Fin.snoc v 0) := by simp [conjC_def]

private def flipLastEquiv (m : ℕ) : (Fin (m + 1) → ℤ) ≃+ (Fin (m + 1) → ℤ) where
  toFun v := Fin.snoc (Fin.init v) (-v (Fin.last m))
  invFun v := Fin.snoc (Fin.init v) (-v (Fin.last m))
  left_inv v := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]
  right_inv v := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]
  map_add' u v := by
    ext i; refine Fin.lastCases (by simp [add_comm]) (fun j ↦ by simp [Fin.init]) i

private lemma freeGroup_map_mk {α β : Type*} (f : α → β) :
    ∀ l : List (α × Bool), FreeGroup.map f (FreeGroup.mk l) = FreeGroup.mk (l.map (Prod.map f id))
  | [] => map_one _
  | (a, b) :: rest => by
    rw [freeGroup_mk_cons, map_mul, freeGroup_map_mk f rest, List.map_cons, freeGroup_mk_cons]
    cases b <;> simp

private lemma toWord_freeGroup_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : FreeGroup α) :
    (FreeGroup.map f w).toWord = w.toWord.map (Prod.map f id) := by
  have hmk : FreeGroup.map f w = FreeGroup.mk (w.toWord.map (Prod.map f id)) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    exact freeGroup_map_mk f w.toWord
  rw [hmk, FreeGroup.toWord_mk]
  refine FreeGroup.IsReduced.reduce_eq ?_
  rw [FreeGroup.IsReduced, List.isChain_map]
  exact FreeGroup.isReduced_toWord.imp fun {a b} hab hEq ↦ hab (hf hEq)

/-- Preimage of `conjSubgroup (m + 1) X` under `inclSnoc m` is
`conjSubgroup m {v | Fin.snoc v 0 ∈ X}`. -/
theorem conjSubgroup_comap_inclSnoc (m : ℕ) (X : Set (Fin (m + 1) → ℤ)) :
    (conjSubgroup (m + 1) X).comap (inclSnoc m) = conjSubgroup m {v | Fin.snoc v 0 ∈ X} := by
  classical
  refine le_antisymm ?_ (by
    rw [conjSubgroup_def, Subgroup.closure_le]; rintro _ ⟨v, hv, rfl⟩
    change inclSnoc m (conjC m v) ∈ conjSubgroup (m + 1) X
    rw [inclSnoc_conjC, conjC_mem_conjSubgroup_iff]; exact hv)
  intro g hg; change inclSnoc m g ∈ conjSubgroup (m + 1) X at hg
  rw [conjSubgroup_eq_map] at hg; obtain ⟨w, hwX, hwg⟩ := hg
  let σ := flipLastEquiv m; let φ := linearAut (m + 1) σ
  have hφ_incl : φ.toMonoidHom.comp (inclSnoc m) = inclSnoc m :=
    Monoid.Coprod.hom_ext rfl (MonoidHom.ext fun f ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, inclSnoc,
        Monoid.Coprod.map_apply_inr, φ, linearAut, MulEquiv.coprodCongr_apply,
        MonoidHom.coe_mk, OneHom.coe_mk]
      congr 1; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
        simp [σ, flipLastEquiv, Fin.init])
  have hφ_conj : φ.toMonoidHom.comp (conjCHom (m + 1)) =
      (conjCHom (m + 1)).comp (FreeGroup.map σ) := by ext v; simp [φ]
  have hw_fix : FreeGroup.map σ w = w := conjCHom_injective (m + 1) <| by
    have h1 : φ (conjCHom (m + 1) w) = conjCHom (m + 1) w := by
      rw [hwg]; exact DFunLike.congr_fun hφ_incl g
    exact (DFunLike.congr_fun hφ_conj w).symm.trans h1
  have hlast_zero : ∀ p ∈ w.toWord, p.1 (Fin.last m) = 0 := by
    have htw := congrArg FreeGroup.toWord hw_fix
    rw [toWord_freeGroup_map_of_injective σ.injective] at htw
    have hall : ∀ (l : List ((Fin (m + 1) → ℤ) × Bool)),
        l.map (Prod.map σ id) = l → ∀ p ∈ l, σ p.1 = p.1 := by
      intro l; induction l with
      | nil => intro _ _ h; cases h
      | cons q tl ih =>
        intro h p hp; obtain ⟨h1, h2⟩ := List.cons.inj h
        exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ congrArg Prod.fst h1) (ih h2 p)
    intro p hp; have hσp := congrFun (hall w.toWord htw p hp) (Fin.last m)
    simp only [σ, flipLastEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Fin.snoc_last] at hσp; omega
  let S₀ : Set (Fin (m + 1) → ℤ) := {u | u ∈ X ∧ u (Fin.last m) = 0}
  have hw_in : w ∈ Subgroup.closure (FreeGroup.of '' S₀) :=
    (freeGroup_mem_closure_of_iff S₀ w).mpr fun p hp ↦
      ⟨(freeGroup_mem_closure_of_iff X w).mp hwX p hp, hlast_zero p hp⟩
  have hw'_in : FreeGroup.map Fin.init w ∈
      Subgroup.closure (FreeGroup.of '' {v | Fin.snoc v 0 ∈ X}) := by
    have hle : (Subgroup.closure (FreeGroup.of '' S₀)).map (FreeGroup.map Fin.init) ≤
        Subgroup.closure (FreeGroup.of '' {v | Fin.snoc v 0 ∈ X}) := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨u, ⟨huX, hu0⟩, rfl⟩, rfl⟩
      exact Subgroup.subset_closure ⟨Fin.init u, by
        change Fin.snoc (Fin.init u) 0 ∈ X; rw [← hu0, Fin.snoc_init_self]; exact huX, rfl⟩
    exact hle ⟨w, hw_in, rfl⟩
  have hcomm : inclSnoc m (conjCHom m (FreeGroup.map Fin.init w)) = conjCHom (m + 1) w := by
    have hloc : Subgroup.closure (FreeGroup.of '' S₀) ≤
        ((inclSnoc m).comp ((conjCHom m).comp (FreeGroup.map Fin.init))).eqLocus
          (conjCHom (m + 1)) := by
      rw [Subgroup.closure_le]; rintro _ ⟨u, ⟨_, hu0⟩, rfl⟩
      change inclSnoc m (conjCHom m (FreeGroup.map Fin.init (FreeGroup.of u))) =
        conjCHom (m + 1) (FreeGroup.of u)
      simp only [FreeGroup.map.of, conjCHom_of, inclSnoc_conjC]; rw [← hu0, Fin.snoc_init_self]
    exact hloc hw_in
  rw [conjSubgroup_eq_map]
  exact ⟨FreeGroup.map Fin.init w, hw'_in, inclSnoc_injective m (hcomm.trans hwg)⟩

namespace IsBenignSet

/-- The empty set is benign. -/
theorem empty (m : ℕ) : IsBenignSet (∅ : Set (Fin m → ℤ)) := by
  rw [isBenignSet_iff, conjSubgroup_def, Set.image_empty, Subgroup.closure_empty]
  exact Subgroup.IsBenign.bot

/-- Every singleton set `{v}` is benign. -/
theorem singleton {m : ℕ} (v : Fin m → ℤ) : IsBenignSet ({v} : Set (Fin m → ℤ)) := by
  rw [isBenignSet_iff, conjSubgroup_def, Set.image_singleton]
  exact Subgroup.IsBenign.of_fg

/-- Every finite subset of `Fin m → ℤ` is benign. -/
theorem of_finite {m : ℕ} {X : Set (Fin m → ℤ)} (hX : X.Finite) : IsBenignSet X := by
  rw [isBenignSet_iff, conjSubgroup_def]
  have : Group.FG (Subgroup.closure (conjC m '' X)) :=
    Subgroup.isMulFG_iff_finite.mpr ⟨_, hX.image _, rfl⟩
  exact Subgroup.IsBenign.of_fg

/-- The union of two benign sets is benign. -/
theorem union {m : ℕ} {X Y : Set (Fin m → ℤ)} (hX : IsBenignSet X) (hY : IsBenignSet Y) :
    IsBenignSet (X ∪ Y) := by rw [isBenignSet_iff, conjSubgroup_union]; exact hX.sup hY

/-- The intersection of two benign sets is benign. -/
theorem inter {m : ℕ} {X Y : Set (Fin m → ℤ)} (hX : IsBenignSet X) (hY : IsBenignSet Y) :
    IsBenignSet (X ∩ Y) := by rw [isBenignSet_iff, conjSubgroup_inter]; exact hX.inf hY

/-- Images of benign sets under `AddEquiv`s of `Fin m → ℤ` are benign. -/
theorem image_addEquiv {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSet X)
    (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) : IsBenignSet (e '' X) := by
  rw [isBenignSet_iff, ← conjSubgroup_map_eq (linearAut m e).toMonoidHom e (linearAut_conjC m e)]
  exact hX.of_mulEquiv (linearAut m e)

/-- Preimages of benign sets under `AddEquiv`s of `Fin m → ℤ` are benign. -/
theorem preimage_addEquiv {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSet X)
    (e : (Fin m → ℤ) ≃+ (Fin m → ℤ)) : IsBenignSet (e ⁻¹' X) := by
  have hpre : e ⁻¹' X = e.symm '' X := by
    ext v; exact ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨u, hu, rfl⟩; simpa using hu⟩
  rw [hpre]; exact hX.image_addEquiv e.symm

/-- Translates of benign sets by a fixed vector `v₀` are benign. -/
theorem translate {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSet X) (v₀ : Fin m → ℤ) :
    IsBenignSet ((· + v₀) '' X) := by
  rw [isBenignSet_iff,
    ← conjSubgroup_map_eq (translateAut m v₀).toMonoidHom (· + v₀) (translateAut_conjC m v₀)]
  exact hX.of_mulEquiv (translateAut m v₀)

/-- Translating a benign set `X` by all integer multiples `k • v₀` yields a benign set. -/
theorem add_zsmul {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSet X) (v₀ : Fin m → ℤ) :
    IsBenignSet {w : Fin m → ℤ | ∃ v ∈ X, ∃ k : ℤ, w = v + k • v₀} := by
  rw [isBenignSet_iff]
  have hset : {w : Fin m → ℤ | ∃ v ∈ X, ∃ k : ℤ, w = v + k • v₀} =
      ⋃ k : ℤ, (· + k • v₀) '' X := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨v, hv, k, h⟩ ↦ ⟨k, v, hv, h.symm⟩, fun ⟨k, v, hv, h⟩ ↦ ⟨v, hv, k, h.symm⟩⟩
  rw [hset, conjSubgroup_iUnion]
  simp_rw [show ∀ k : ℤ, conjSubgroup m ((· + k • v₀) '' X) =
      (conjSubgroup m X).map ((translateAut m v₀) ^ k).toMonoidHom from fun k ↦ by
    rw [translateAut_zpow]
    exact (conjSubgroup_map_eq (translateAut m (k • v₀)).toMonoidHom
      (· + k • v₀) (translateAut_conjC m (k • v₀)) X).symm]
  exact hX.iSup_mulAut_zpow (translateAut m v₀)

/-- Appending a trailing zero coordinate preserves benignness. -/
theorem snoc_zero {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSet X) :
    IsBenignSet ((fun v ↦ Fin.snoc v 0) '' X) := by
  rw [isBenignSet_iff]; have := Group.IsFinitelyPresented.fg (HigmanBase m)
  rw [← conjSubgroup_map_eq (inclSnoc m) (fun v ↦ Fin.snoc v 0) (inclSnoc_conjC m)]
  exact hX.map_of_injective (inclSnoc_injective m)

/-- Slicing a benign set at last coordinate `0` yields a benign set. -/
theorem of_snoc_zero {m : ℕ} {X : Set (Fin (m + 1) → ℤ)} (hX : IsBenignSet X) :
    IsBenignSet {v : Fin m → ℤ | Fin.snoc v 0 ∈ X} := by
  rw [isBenignSet_iff, ← conjSubgroup_comap_inclSnoc]
  exact hX.comap_of_injective (inclSnoc_injective m)

/-- Taking the cylinder `{v : Fin (m + 1) → ℤ | Fin.init v ∈ X}` over a benign set is benign. -/
theorem cylinder {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSet X) :
    IsBenignSet {v : Fin (m + 1) → ℤ | Fin.init v ∈ X} := by
  have hEq : {v : Fin (m + 1) → ℤ | Fin.init v ∈ X} =
      {w : Fin (m + 1) → ℤ | ∃ u ∈ (fun v ↦ Fin.snoc v 0) '' X, ∃ k : ℤ,
        w = u + k • Pi.single (Fin.last m) (1 : ℤ)} := by
    ext w; refine ⟨fun hw ↦ ⟨Fin.snoc (Fin.init w) 0, ⟨Fin.init w, hw, rfl⟩, w (Fin.last m), ?_⟩,
      ?_⟩
    · ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i
    · rintro ⟨_, ⟨v, hv, rfl⟩, k, rfl⟩
      have hinit : Fin.init ((Fin.snoc v 0 + k • Pi.single (Fin.last m) 1 : Fin (m + 1) → ℤ)) =
          v := by ext j; simp [Fin.init]
      change Fin.init ((Fin.snoc v 0 + k • Pi.single (Fin.last m) 1 : Fin (m + 1) → ℤ)) ∈ X
      rw [hinit]; exact hv
  rw [hEq]; exact (hX.snoc_zero).add_zsmul (Pi.single (Fin.last m) 1)

/-- Existential projection of the last coordinate preserves benignness. -/
theorem exists_last {m : ℕ} {X : Set (Fin (m + 1) → ℤ)} (hX : IsBenignSet X) :
    IsBenignSet {v : Fin m → ℤ | ∃ y : ℤ, Fin.snoc v y ∈ X} := by
  have hEq : {v : Fin m → ℤ | ∃ y : ℤ, Fin.snoc v y ∈ X} =
      {v : Fin m → ℤ | Fin.snoc v 0 ∈ {w : Fin (m + 1) → ℤ | ∃ u ∈ X, ∃ k : ℤ,
        w = u + k • Pi.single (Fin.last m) (1 : ℤ)}} := by
    ext v; constructor
    · rintro ⟨y, hy⟩; refine ⟨Fin.snoc v y, hy, -y, ?_⟩
      ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
    · rintro ⟨u, hu, k, heq⟩; refine ⟨-k, ?_⟩
      have hu_eq : Fin.snoc v (-k) = u := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have h := congrFun heq (Fin.last m); simp only [Fin.snoc_last, Pi.add_apply,
            Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h ⊢; omega
        · have h := congrFun heq j.castSucc; simp only [Fin.snoc_castSucc, Pi.add_apply,
            Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), smul_zero,
            add_zero] at h ⊢; exact h
      exact hu_eq ▸ hu
  rw [hEq]; exact (hX.add_zsmul (Pi.single (Fin.last m) 1)).of_snoc_zero

/-- The universal set `Set.univ : Set (Fin m → ℤ)` is benign for every `m : ℕ`. -/
theorem univ : ∀ m : ℕ, IsBenignSet (Set.univ : Set (Fin m → ℤ))
  | 0 => of_finite (Set.toFinite _)
  | m + 1 => by
    have hEq : (Set.univ : Set (Fin (m + 1) → ℤ)) =
        {v : Fin (m + 1) → ℤ | Fin.init v ∈ (Set.univ : Set (Fin m → ℤ))} := by ext; simp
    rw [hEq]; exact (univ m).cylinder

end IsBenignSet
end BenignSetAlgebra

/-! ### 3. Multiplication and Non-Negativity via Shear and Four-Square Theorem -/

section ArithmeticSets

private def permAddEquiv {m : ℕ} (σ : Fin m ≃ Fin m) : (Fin m → ℤ) ≃+ (Fin m → ℤ) where
  toFun v i := v (σ i); invFun v i := v (σ.symm i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl

private lemma isBenignSet_pad_right {m : ℕ} {X : Set (Fin m → ℤ)} (hX : IsBenignSet X) :
    ∀ k : ℕ, IsBenignSet {v : Fin (m + k) → ℤ | (fun i ↦ v (Fin.castAdd k i)) ∈ X}
  | 0 => by
    rw [show {v : Fin (m + 0) → ℤ | (fun i ↦ v (Fin.castAdd 0 i)) ∈ X} = X by ext v; simp]; exact hX
  | k + 1 => (isBenignSet_pad_right hX k).cylinder

private lemma isBenignSet_exists_tail {m : ℕ} :
    ∀ {k : ℕ} {X : Set (Fin (m + k) → ℤ)}, IsBenignSet X →
      IsBenignSet {v : Fin m → ℤ | ∃ u ∈ X, ∀ i : Fin m, u (Fin.castAdd k i) = v i}
  | 0, X, hX => by
    rw [show {v : Fin m → ℤ | ∃ u ∈ X, ∀ i : Fin m, u (Fin.castAdd 0 i) = v i} = X by
      ext v; simp [← funext_iff]]; exact hX
  | k + 1, X, hX => by
    rw [show {v : Fin m → ℤ | ∃ u ∈ X, ∀ i : Fin m, u (Fin.castAdd (k + 1) i) = v i} =
        {v : Fin m → ℤ | ∃ w ∈ {u : Fin (m + k) → ℤ | ∃ y : ℤ, Fin.snoc u y ∈ X},
          ∀ i : Fin m, w (Fin.castAdd k i) = v i} by
      ext v; refine ⟨fun ⟨u, huX, huv⟩ ↦ ⟨Fin.init u, ⟨u (Fin.last (m + k)), by simpa using huX⟩,
        fun i ↦ huv i⟩, fun ⟨w, ⟨y, hwy⟩, hwv⟩ ↦ ⟨Fin.snoc w y, hwy, fun i ↦ ?_⟩⟩
      change Fin.snoc (α := fun _ ↦ ℤ) w y (Fin.castSucc (Fin.castAdd k i)) = v i
      rw [Fin.snoc_castSucc]; exact hwv i]
    exact isBenignSet_exists_tail (m := m) (k := k) hX.exists_last

private def mulShearLin : (Fin 3 → ℤ) ≃+ (Fin 3 → ℤ) where
  toFun v := ![v 0, v 1, v 2 + v 1]; invFun v := ![v 0, v 1, v 2 - v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_assoc, add_left_comm]

private def mulShearFun (k : ℤ) (v : Fin 3 → ℤ) : Fin 3 → ℤ := ![v 0 + k, v 1, v 2 + k * v 1]

/-- The multiplication graph `{(x, y, x * y)}` in `Fin 3 → ℤ` is benign. -/
theorem isBenignSet_mul : IsBenignSet {v : Fin 3 → ℤ | v 2 = v 0 * v 1} := by
  let X₀ : Set (Fin 3 → ℤ) := {v : Fin 3 → ℤ | v 0 = 0 ∧ v 2 = 0}
  have hX₀ : IsBenignSet X₀ := by
    rw [show X₀ = {w : Fin 3 → ℤ | ∃ v ∈ ({0} : Set (Fin 3 → ℤ)), ∃ k : ℤ,
        w = v + k • ![0, 1, 0]} by
      ext w; refine ⟨fun ⟨h0, h2⟩ ↦ ⟨0, rfl, w 1, by ext i; fin_cases i <;> simp [h0, h2]⟩, ?_⟩
      rintro ⟨_, rfl, k, rfl⟩; exact ⟨by simp, by simp⟩]
    exact (IsBenignSet.singleton 0).add_zsmul ![0, 1, 0]
  let σ : MulAut (HigmanBase 3) := translateAut 3 ![1, 0, 0] * linearAut 3 mulShearLin
  have hσ_one : ∀ v, σ (conjC 3 v) = conjC 3 (mulShearFun 1 v) := fun v ↦ by
    change translateAut 3 ![1, 0, 0] (linearAut 3 mulShearLin (conjC 3 v)) = _
    rw [linearAut_conjC, translateAut_conjC]; congr 1
    ext i; fin_cases i <;> simp [mulShearLin, mulShearFun]
  have hσ_inv : ∀ v, σ⁻¹ (conjC 3 v) = conjC 3 (mulShearFun (-1) v) := fun v ↦ by
    apply σ.injective; rw [MulAut.apply_inv_self, hσ_one]; congr 1
    ext i; fin_cases i <;> simp [mulShearFun]
  have hσ_zpow : ∀ (k : ℤ) v, (σ ^ k) (conjC 3 v) = conjC 3 (mulShearFun k v) := fun k ↦ by
    induction k using Int.induction_on with
    | zero =>
      intro v; rw [zpow_zero, MulAut.one_apply]; congr 1; ext i; fin_cases i <;> simp [mulShearFun]
    | succ n ih =>
      intro v; rw [zpow_add_one, MulAut.mul_apply, hσ_one, ih]; congr 1
      ext i; fin_cases i <;> simp [mulShearFun] <;> ring
    | pred n ih =>
      intro v; rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulAut.mul_apply, hσ_inv, ih]; congr 1
      ext i; fin_cases i <;> simp [mulShearFun] <;> ring
  rw [isBenignSet_iff, show {v : Fin 3 → ℤ | v 2 = v 0 * v 1} = ⋃ k : ℤ, mulShearFun k '' X₀ by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun hv ↦ ⟨v 0, ![0, v 1, 0], ⟨rfl, rfl⟩,
        by ext i; fin_cases i <;> simp [mulShearFun, hv]⟩,
      by rintro ⟨k, u, ⟨hu0, hu2⟩, rfl⟩; simp [mulShearFun, hu0, hu2]⟩, conjSubgroup_iUnion]
  simp_rw [show ∀ k : ℤ, conjSubgroup 3 (mulShearFun k '' X₀) =
      (conjSubgroup 3 X₀).map (σ ^ k).toMonoidHom from fun k ↦
    (conjSubgroup_map_eq (σ ^ k).toMonoidHom (mulShearFun k) (hσ_zpow k) X₀).symm]
  exact hX₀.iSup_mulAut_zpow σ

/-- The squaring graph `{(x, x * x)}` in `Fin 2 → ℤ` is benign. -/
theorem isBenignSet_sq : IsBenignSet {v : Fin 2 → ℤ | v 1 = v 0 * v 0} := by
  let eEq : (Fin 3 → ℤ) ≃+ (Fin 3 → ℤ) :=
    { toFun := fun v ↦ ![v 0, v 2, v 1 - v 0], invFun := fun v ↦ ![v 0, v 2 + v 0, v 1]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring }
  have hdiag : IsBenignSet {v : Fin 3 → ℤ | v 0 = v 1} := by
    rw [show {v : Fin 3 → ℤ | v 0 = v 1} = eEq ⁻¹' ((fun u ↦ Fin.snoc u 0) '' Set.univ) by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and]
      refine ⟨fun h01 ↦ ⟨![v 0, v 2], by ext i; fin_cases i <;> simp [eEq, h01]⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      have h2 := congrFun hu (Fin.last 2); rw [Fin.snoc_last] at h2
      have : (0 : ℤ) = v 1 - v 0 := by simpa [eEq] using h2
      omega]
    exact ((IsBenignSet.univ 2).snoc_zero).preimage_addEquiv eEq
  let eSwap : (Fin 3 → ℤ) ≃+ (Fin 3 → ℤ) := permAddEquiv (Equiv.swap 1 2)
  rw [show {v : Fin 2 → ℤ | v 1 = v 0 * v 0} = {v : Fin 2 → ℤ | ∃ y : ℤ, Fin.snoc v y ∈ eSwap ⁻¹'
        ({w : Fin 3 → ℤ | w 2 = w 0 * w 1} ∩ {w : Fin 3 → ℤ | w 0 = w 1})} by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
    have hsw0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hsn0 : ∀ y : ℤ, Fin.snoc (α := fun _ ↦ ℤ) v y 0 = v 0 := fun y ↦
      Fin.snoc_castSucc (α := fun _ ↦ ℤ) y v 0
    have hsn1 : ∀ y : ℤ, Fin.snoc (α := fun _ ↦ ℤ) v y 1 = v 1 := fun y ↦
      Fin.snoc_castSucc (α := fun _ ↦ ℤ) y v 1
    have hsn2 : ∀ y : ℤ, Fin.snoc (α := fun _ ↦ ℤ) v y 2 = y := fun y ↦
      Fin.snoc_last (α := fun _ ↦ ℤ) y v
    refine ⟨fun hv ↦ ⟨v 0, by simp [eSwap, permAddEquiv, hsw0, hsn0, hsn1, hsn2, hv],
      by simp [eSwap, permAddEquiv, hsw0, hsn0, hsn2]⟩, fun ⟨y, h1, h2⟩ ↦ ?_⟩
    simp only [eSwap, permAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hsw0, hsn0, hsn1, hsn2] at h1 h2; rw [h1, h2]]
  exact ((isBenignSet_mul.inter hdiag).preimage_addEquiv eSwap).exists_last

private lemma isBenignSet_sq_coords {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    IsBenignSet {v : Fin m → ℤ | v j = v i * v i} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le
    (show 2 ≤ m by by_contra h; exact hij (Fin.ext (by omega)))
  let i0 : Fin (2 + k) := ⟨0, by omega⟩; let i1 : Fin (2 + k) := ⟨1, by omega⟩
  let σ₁ := Equiv.swap i0 i; let σ := σ₁.trans (Equiv.swap (σ₁ i1) j)
  have hσ0 : σ i0 = i := by
    change Equiv.swap (σ₁ i1) j (σ₁ i0) = i; have h1 : σ₁ i0 = i := Equiv.swap_apply_left i0 i
    rw [h1]; refine Equiv.swap_apply_of_ne_of_ne (fun hEq ↦ ?_) hij
    exact (show i0.val ≠ i1.val by simp [i0, i1]) (congrArg Fin.val (σ₁.injective (h1.trans hEq)))
  have hσ1 : σ i1 = j := Equiv.swap_apply_left (σ₁ i1) j
  rw [show {v : Fin (2 + k) → ℤ | v j = v i * v i} =
      permAddEquiv σ ⁻¹' {v : Fin (2 + k) → ℤ | v i1 = v i0 * v i0} by
    ext v; simp [permAddEquiv, hσ0, hσ1]]
  exact (isBenignSet_pad_right isBenignSet_sq k).preimage_addEquiv (permAddEquiv σ)

/-- The set of non-negative integers `{v : Fin 1 → ℤ | 0 ≤ v 0}` is benign (via Lagrange's
four-square theorem). -/
theorem isBenignSet_nonneg_one : IsBenignSet {v : Fin 1 → ℤ | 0 ≤ v 0} := by
  let eSum : (Fin 9 → ℤ) ≃+ (Fin 9 → ℤ) :=
    { toFun := fun v ↦ ![v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 0 - (v 5 + v 6 + v 7 + v 8)]
      invFun := fun v ↦ ![v 8 + (v 4 + v 5 + v 6 + v 7), v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring }
  have hlin : IsBenignSet {v : Fin 9 → ℤ | v 0 = v 5 + v 6 + v 7 + v 8} := by
    rw [show {v : Fin 9 → ℤ | v 0 = v 5 + v 6 + v 7 + v 8} =
        eSum ⁻¹' ((fun u ↦ Fin.snoc u 0) '' Set.univ) by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and]
      refine ⟨fun hv ↦ ⟨Fin.init (eSum v), by
        ext i; refine Fin.lastCases ?_ (fun j ↦ by simp [Fin.init]) i
        rw [Fin.snoc_last]; simp [eSum, hv]⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      have h8 := congrFun hu (Fin.last 8); rw [Fin.snoc_last] at h8
      have : (0 : ℤ) = v 0 - (v 5 + v 6 + v 7 + v 8) := by simpa [eSum] using h8
      omega]
    exact ((IsBenignSet.univ 8).snoc_zero).preimage_addEquiv eSum
  have hall : IsBenignSet {v : Fin (1 + 8) → ℤ |
      v 5 = v 1 * v 1 ∧ v 6 = v 2 * v 2 ∧ v 7 = v 3 * v 3 ∧
      v 8 = v 4 * v 4 ∧ v 0 = v 5 + v 6 + v 7 + v 8} := by
    simpa only [Set.inter_def, Set.mem_ofPred_eq, and_assoc] using
      (isBenignSet_sq_coords (m := 9) 1 5 (by decide)).inter
        ((isBenignSet_sq_coords (m := 9) 2 6 (by decide)).inter
          ((isBenignSet_sq_coords (m := 9) 3 7 (by decide)).inter
            ((isBenignSet_sq_coords (m := 9) 4 8 (by decide)).inter hlin)))
  rw [show {v : Fin 1 → ℤ | 0 ≤ v 0} = {v : Fin 1 → ℤ | ∃ u ∈ {u : Fin (1 + 8) → ℤ |
        u 5 = u 1 * u 1 ∧ u 6 = u 2 * u 2 ∧ u 7 = u 3 * u 3 ∧
        u 8 = u 4 * u 4 ∧ u 0 = u 5 + u 6 + u 7 + u 8},
        ∀ i : Fin 1, u (Fin.castAdd 8 i) = v i} by
    ext v; simp only [Set.mem_ofPred_eq]; constructor
    · intro hv; obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hv
      obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
      refine ⟨![v 0, (a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ),
        (a : ℤ) * a, (b : ℤ) * b, (c : ℤ) * c, (d : ℤ) * d], ⟨rfl, rfl, rfl, rfl, ?_⟩,
        fun i ↦ by fin_cases i; rfl⟩
      have hcast : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (n : ℤ) := by
        exact_mod_cast habcd
      change v 0 = (a : ℤ) * a + (b : ℤ) * b + (c : ℤ) * c + (d : ℤ) * d; rw [hn, ← hcast]; ring
    · rintro ⟨u, ⟨h5, h6, h7, h8, h0⟩, huv⟩
      have hv0 : u 0 = v 0 := huv 0; rw [← hv0, h0, h5, h6, h7, h8]
      linarith [mul_self_nonneg (u 1), mul_self_nonneg (u 2),
        mul_self_nonneg (u 3), mul_self_nonneg (u 4)]]
  exact isBenignSet_exists_tail (m := 1) (k := 8) hall

namespace IsBenignSet

/-- The half-space `{v : Fin m → ℤ | 0 ≤ v i}` is benign. -/
theorem coord_nonneg (m : ℕ) (i : Fin m) : IsBenignSet {v : Fin m → ℤ | 0 ≤ v i} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i))
  let i0 : Fin (1 + k) := ⟨0, by omega⟩
  rw [show {v : Fin (1 + k) → ℤ | 0 ≤ v i} =
      permAddEquiv (Equiv.swap i0 i) ⁻¹' {v : Fin (1 + k) → ℤ | 0 ≤ v i0} by
    ext v; simp [permAddEquiv]]
  exact (isBenignSet_pad_right isBenignSet_nonneg_one k).preimage_addEquiv
    (permAddEquiv (Equiv.swap i0 i))

/-- The strict half-space `{v : Fin m → ℤ | 1 ≤ v i}` is benign. -/
theorem coord_pos (m : ℕ) (i : Fin m) : IsBenignSet {v : Fin m → ℤ | 1 ≤ v i} := by
  rw [show {v : Fin m → ℤ | 1 ≤ v i} = (· + Pi.single i (1 : ℤ)) '' {v : Fin m → ℤ | 0 ≤ v i} by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hv ↦ ⟨v - Pi.single i 1, by simp only [Pi.sub_apply, Pi.single_eq_same]; omega,
      sub_add_cancel v _⟩, by
      rintro ⟨u, hu, rfl⟩; simp only [Pi.add_apply, Pi.single_eq_same]; omega⟩]
  exact (coord_nonneg m i).translate (Pi.single i 1)

/-- The affine hyperplane `{v : Fin m → ℤ | v i = c}` is benign. -/
theorem coord_eq (m : ℕ) (i : Fin m) (c : ℤ) : IsBenignSet {v : Fin m → ℤ | v i = c} := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hzero : IsBenignSet {v : Fin (k + 1) → ℤ | v (Fin.last k) = 0} := by
      rw [show {v : Fin (k + 1) → ℤ | v (Fin.last k) = 0} =
          (fun u ↦ Fin.snoc u 0) '' (Set.univ : Set (Fin k → ℤ)) by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
        exact ⟨fun h0 ↦ ⟨Fin.init v, by rw [← h0]; exact Fin.snoc_init_self v⟩,
          by rintro ⟨u, rfl⟩; simp⟩]
      exact (univ k).snoc_zero
    have hswap : IsBenignSet {v : Fin (k + 1) → ℤ | v i = 0} := by
      rw [show {v : Fin (k + 1) → ℤ | v i = 0} = permAddEquiv (Equiv.swap (Fin.last k) i) ⁻¹'
          {v : Fin (k + 1) → ℤ | v (Fin.last k) = 0} by ext v; simp [permAddEquiv]]
      exact hzero.preimage_addEquiv (permAddEquiv (Equiv.swap (Fin.last k) i))
    rw [show {v : Fin (k + 1) → ℤ | v i = c} =
        (· + Pi.single i c) '' {v : Fin (k + 1) → ℤ | v i = 0} by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hv ↦ ⟨v - Pi.single i c, by simp [hv], sub_add_cancel v _⟩,
        by rintro ⟨u, hu, rfl⟩; simp [hu]⟩]
    exact hswap.translate (Pi.single i c)

end IsBenignSet
end ArithmeticSets

/-! ### 4. Benign Partial-Automorphism Closure Theorem -/

section PartialAutClosure

/-- Smallest subgroup containing `S₀` closed under partial automorphisms `(A i, B i, θ i)` and
their inverses. -/
def partialAutClosure {G : Type u} [Group G] (S₀ : Subgroup G) {k : ℕ}
    (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G) : Subgroup G :=
  sInf {K : Subgroup G | S₀ ≤ K ∧
    ∀ i : Fin k, (K ⊓ A i).map (θ i).toMonoidHom ≤ K ∧
      (K ⊓ B i).map (θ i)⁻¹.toMonoidHom ≤ K}

/-- Definitional unfolding of `partialAutClosure`. -/
lemma partialAutClosure_def {G : Type u} [Group G] (S₀ : Subgroup G) {k : ℕ}
    (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G) :
    partialAutClosure S₀ A B θ = sInf {K : Subgroup G | S₀ ≤ K ∧
      ∀ i : Fin k, (K ⊓ A i).map (θ i).toMonoidHom ≤ K ∧
        (K ⊓ B i).map (θ i)⁻¹.toMonoidHom ≤ K} := rfl

/-- `S₀` is contained in `partialAutClosure S₀ A B θ`. -/
lemma le_partialAutClosure {G : Type u} [Group G] (S₀ : Subgroup G) {k : ℕ}
    (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G) :
    S₀ ≤ partialAutClosure S₀ A B θ := le_sInf fun _ hK ↦ hK.1

/-- `partialAutClosure S₀ A B θ` is closed under each forward partial automorphism `θ i` on
`A i`. -/
lemma partialAutClosure_map_le {G : Type u} [Group G] (S₀ : Subgroup G) {k : ℕ}
    (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G) (i : Fin k) :
    (partialAutClosure S₀ A B θ ⊓ A i).map (θ i).toMonoidHom ≤ partialAutClosure S₀ A B θ := by
  rintro _ ⟨g, ⟨hgS, hgA⟩, rfl⟩; rw [partialAutClosure_def, Subgroup.mem_sInf]
  exact fun K hK ↦ (hK.2 i).1 ⟨g, ⟨(Subgroup.mem_sInf.mp hgS) K hK, hgA⟩, rfl⟩

/-- `partialAutClosure S₀ A B θ` is closed under each inverse partial automorphism `(θ i)⁻¹` on
`B i`. -/
lemma partialAutClosure_map_inv_le {G : Type u} [Group G] (S₀ : Subgroup G) {k : ℕ}
    (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G) (i : Fin k) :
    (partialAutClosure S₀ A B θ ⊓ B i).map (θ i)⁻¹.toMonoidHom ≤
      partialAutClosure S₀ A B θ := by
  rintro _ ⟨g, ⟨hgS, hgB⟩, rfl⟩; rw [partialAutClosure_def, Subgroup.mem_sInf]
  exact fun K hK ↦ (hK.2 i).2 ⟨g, ⟨(Subgroup.mem_sInf.mp hgS) K hK, hgB⟩, rfl⟩

private lemma fg_sup_subgroup {G : Type*} [Group G] {H K : Subgroup G}
    (hH : Group.FG H) (hK : Group.FG K) : Group.FG ↥(H ⊔ K) := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp hH; obtain ⟨T, hT⟩ := Subgroup.isMulFG_iff.mp hK
  exact Subgroup.isMulFG_iff.mpr ⟨S ∪ T, by rw [Finset.coe_union, Subgroup.closure_union, hS, hT]⟩

private lemma comap_eq_of_inf_eq_map {G K : Type*} [Group G] [Group K]
    {ι : G →* K} (hι : Function.Injective ι) {H : Subgroup G} {L : Subgroup K}
    (hEq : ι.range ⊓ L = H.map ι) : L.comap ι = H := by
  ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ (hEq.ge ⟨g, hg, rfl⟩).2⟩
  obtain ⟨g', hg', hgg'⟩ : ι g ∈ H.map ι := hEq ▸ ⟨⟨g, rfl⟩, hg⟩; exact hι hgg' ▸ hg'

private lemma list_map_not_isChain_split {α β : Type*} {f : α → β} {R : β → β → Prop}
    {l : List α} (h : ¬ (l.map f).IsChain R) :
    ∃ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ ∧ ¬ R (f a) (f b) := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at h; push Not at h
  obtain ⟨a', b', l₁', l₂', hl'Eq, hbad⟩ := h
  have hlen : l.length = l₁'.length + (l₂'.length + 2) := by
    have := congrArg List.length hl'Eq; simp at this; omega
  let l₁ := l.take l₁'.length; let rest := l.drop l₁'.length
  have hrest_len : 2 ≤ rest.length := by simp [rest]; omega
  rcases hrest : rest with _ | ⟨a, _ | ⟨b, l₂⟩⟩
  · simp [hrest] at hrest_len
  · simp [hrest] at hrest_len
  have hlEq : l = l₁ ++ a :: b :: l₂ := by rw [← hrest]; exact (List.take_append_drop _ _).symm
  have hmapEq := congrArg (List.map f) hlEq; simp only [List.map_append, List.map_cons] at hmapEq
  have hlen1 : (l₁.map f).length = l₁'.length := by simp [l₁]; omega
  have htail : f a :: f b :: l₂.map f = a' :: b' :: l₂' := by
    simpa [List.drop_append, hlen1] using congrArg (List.drop l₁'.length) (hmapEq.symm.trans hl'Eq)
  obtain ⟨ha', hb', -⟩ := by simpa using htail
  exact ⟨l₁, a, b, l₂, hlEq, ha' ▸ hb' ▸ hbad⟩

private lemma hnn_word_mem_of_sup {G H : Type*} [Group G] [Group H]
    (ιH : G →* H) {U V : Subgroup H} (φ : U ≃* V) (S : Subgroup G) :
    let ιP : G →* HNNExtension H U V φ := HNNExtension.of.comp ιH
    let t : HNNExtension H U V φ := HNNExtension.t (φ := φ)
    ∀ x ∈ S.map ιP ⊔ Subgroup.zpowers t,
      ∃ (h : G) (l : List (ℤˣ × G)), h ∈ S ∧ (∀ p ∈ l, p.2 ∈ S) ∧
        ιP h * (l.map fun p ↦ t ^ (p.1 : ℤ) * ιP p.2).prod = x := by
  intro ιP t x hx
  let evalW : G → List (ℤˣ × G) → HNNExtension H U V φ :=
    fun h l ↦ ιP h * (l.map fun p ↦ t ^ (p.1 : ℤ) * ιP p.2).prod
  have hmulW : ∀ (h₁ h₂ : G) (l₁ l₂ : List (ℤˣ × G)),
      h₁ ∈ S → h₂ ∈ S → (∀ p ∈ l₁, p.2 ∈ S) → (∀ p ∈ l₂, p.2 ∈ S) →
      ∃ h l, h ∈ S ∧ (∀ p ∈ l, p.2 ∈ S) ∧ evalW h l = evalW h₁ l₁ * evalW h₂ l₂ := by
    intro h₁ h₂ l₁ l₂ hh₁ hh₂ hl₁ hl₂
    rcases l₁.eq_nil_or_concat with rfl | ⟨l₁', ⟨u, g⟩, rfl⟩
    · exact ⟨h₁ * h₂, l₂, S.mul_mem hh₁ hh₂, hl₂, by simp [evalW, map_mul, mul_assoc]⟩
    · refine ⟨h₁, l₁' ++ (u, g * h₂) :: l₂, hh₁, fun p hp ↦ ?_, by
        simp only [evalW, List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul, mul_assoc]⟩
      simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with hp | rfl | hp
      · exact hl₁ p (by simp [hp])
      · exact S.mul_mem (hl₁ (u, g) (by simp)) hh₂
      · exact hl₂ p hp
  let W : Subgroup (HNNExtension H U V φ) :=
    { carrier := {x | ∃ (h : G) (l : List (ℤˣ × G)), h ∈ S ∧ (∀ p ∈ l, p.2 ∈ S) ∧ evalW h l = x}
      one_mem' := ⟨1, [], S.one_mem, by simp, by simp [evalW]⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, l₁, hh₁, hl₁, rfl⟩ ⟨h₂, l₂, hh₂, hl₂, rfl⟩
        exact hmulW h₁ h₂ l₁ l₂ hh₁ hh₂ hl₁ hl₂
      inv_mem' := by
        rintro _ ⟨h, l, hh, hl, rfl⟩
        have hstep : ∀ l : List (ℤˣ × G), (∀ p ∈ l, p.2 ∈ S) → ∃ h' l', h' ∈ S ∧
            (∀ p ∈ l', p.2 ∈ S) ∧
              evalW h' l' = ((l.map fun p ↦ t ^ (p.1 : ℤ) * ιP p.2).prod)⁻¹ := by
          intro l; induction l with
          | nil => intro _; exact ⟨1, [], S.one_mem, by simp, by simp [evalW]⟩
          | cons p rest ih =>
            intro hpr; rcases p with ⟨u, g⟩
            obtain ⟨h', l', hh', hl', hEq⟩ := ih (fun q hq ↦ hpr q (List.mem_cons_of_mem _ hq))
            have h1 : evalW g⁻¹ [(-u, 1)] = (t ^ (u : ℤ) * ιP g)⁻¹ := by
              simp [evalW, mul_inv_rev, zpow_neg]
            obtain ⟨h'', l'', hh'', hl'', hEq''⟩ := hmulW h' g⁻¹ l' [(-u, 1)] hh'
              (S.inv_mem (hpr (u, g) List.mem_cons_self)) hl' (by simp)
            exact ⟨h'', l'', hh'', hl'', by rw [hEq'', hEq, h1]; simp [mul_inv_rev]⟩
        obtain ⟨h', l', hh', hl', hEq⟩ := hstep l hl
        obtain ⟨h'', l'', hh'', hl'', hEq''⟩ := hmulW h' h⁻¹ l' [] hh' (S.inv_mem hh) hl' (by simp)
        exact ⟨h'', l'', hh'', hl'', by rw [hEq'', hEq]; simp [evalW, mul_inv_rev]⟩ }
  exact (sup_le (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, [], hs, by simp, by simp [evalW]⟩)
    (Subgroup.zpowers_le.mpr ⟨1, [(1, 1)], S.one_mem, by simp, by simp [evalW]⟩) :
      S.map ιP ⊔ Subgroup.zpowers t ≤ W) hx

private lemma hnn_inf_of_range_sup_zpowers_eq {G H : Type*} [Group G] [Group H]
    {ιH : G →* H} {U V : Subgroup H} (φ : U ≃* V) {A B S : Subgroup G} {θ : MulAut G}
    (hUA : ∀ g : G, ιH g ∈ U ↔ g ∈ A) (hVB : ∀ g : G, ιH g ∈ V ↔ g ∈ B)
    (hφA : ∀ (g : G) (hg : g ∈ A), (φ ⟨ιH g, (hUA g).mpr hg⟩ : H) = ιH (θ g))
    (hφB : ∀ (g : G) (hg : g ∈ B), (φ.symm ⟨ιH g, (hVB g).mpr hg⟩ : H) = ιH (θ⁻¹ g))
    (hSA : (S ⊓ A).map θ.toMonoidHom ≤ S) (hSB : (S ⊓ B).map θ⁻¹.toMonoidHom ≤ S) :
    let ιP : G →* HNNExtension H U V φ := HNNExtension.of.comp ιH
    ιP.range ⊓ (S.map ιP ⊔ Subgroup.zpowers (HNNExtension.t (φ := φ))) = S.map ιP := by
  classical
  intro ιP; let t : HNNExtension H U V φ := HNNExtension.t (φ := φ)
  let evalW : G → List (ℤˣ × G) → HNNExtension H U V φ :=
    fun h l ↦ ιP h * (l.map fun p ↦ t ^ (p.1 : ℤ) * ιP p.2).prod
  have hred : ∀ (n : ℕ) (h : G) (l : List (ℤˣ × G)), l.length = n → h ∈ S →
      (∀ p ∈ l, p.2 ∈ S) → evalW h l ∈ ιP.range → evalW h l ∈ S.map ιP := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro h l hlen hh hl hrange
      let l' : List (ℤˣ × H) := l.map fun p ↦ (p.1, ιH p.2)
      by_cases hch : l'.IsChain (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup U V a.1 → a.1 = b.1)
      · let w : HNNExtension.NormalWord.ReducedWord H U V := ⟨ιH h, l', hch⟩
        have hwprod : w.prod φ = evalW h l := by
          simp only [w, HNNExtension.NormalWord.ReducedWord.prod, evalW, l', List.map_map]; rfl
        have hlnil : l = [] := List.map_eq_nil_iff.mp <|
          HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ w
            (by obtain ⟨g, hg⟩ := hrange; exact ⟨ιH g, hg.trans hwprod.symm⟩)
        subst hlnil; simpa [evalW] using ⟨h, hh, rfl⟩
      · obtain ⟨l₁, ⟨u₁, g₁⟩, ⟨u₂, g₂⟩, l₂, hlEq, hbad⟩ := list_map_not_isChain_split hch
        push Not at hbad; obtain ⟨hg1_mem, hu12⟩ := hbad
        have hg1S : g₁ ∈ S := hl (u₁, g₁) (by simp [hlEq])
        have hg2S : g₂ ∈ S := hl (u₂, g₂) (by simp [hlEq])
        have hpinch : ∃ g' ∈ S, (t ^ (u₁ : ℤ) * ιP g₁) * (t ^ (u₂ : ℤ) * ιP g₂) = ιP g' := by
          rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
            rcases Int.units_eq_one_or u₂ with rfl | rfl
          · exact (hu12 rfl).elim
          · have hg1A : g₁ ∈ A := (hUA g₁).mp hg1_mem
            refine ⟨θ g₁ * g₂, S.mul_mem (hSA ⟨g₁, ⟨hg1S, hg1A⟩, rfl⟩) hg2S, ?_⟩
            have hc := HNNExtension.equiv_eq_conj (φ := φ) ⟨ιH g₁, (hUA g₁).mpr hg1A⟩
            rw [hφA g₁ hg1A] at hc
            simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg, map_mul]
            rw [show t * ιP g₁ * (t⁻¹ * ιP g₂) = (t * HNNExtension.of (ιH g₁) * t⁻¹) * ιP g₂ by
              simp [ιP, t, mul_assoc], ← hc]; rfl
          · have hg1B : g₁ ∈ B := (hVB g₁).mp hg1_mem
            refine ⟨θ⁻¹ g₁ * g₂, S.mul_mem (hSB ⟨g₁, ⟨hg1S, hg1B⟩, rfl⟩) hg2S, ?_⟩
            have hc := HNNExtension.equiv_symm_eq_conj (φ := φ) ⟨ιH g₁, (hVB g₁).mpr hg1B⟩
            rw [hφB g₁ hg1B] at hc
            simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg, map_mul]
            rw [show t⁻¹ * ιP g₁ * (t * ιP g₂) = (t⁻¹ * HNNExtension.of (ιH g₁) * t) * ιP g₂ by
              simp [ιP, t, mul_assoc], ← hc]; rfl
          · exact (hu12 rfl).elim
        obtain ⟨g', hg'S, hpinchEq⟩ := hpinch
        rcases l₁.eq_nil_or_concat with rfl | ⟨l₁', ⟨u₀, g₀⟩, rfl⟩
        · have heval_eq : evalW (h * g') l₂ = evalW h l := by
            simp only [hlEq, evalW, List.nil_append, List.map_cons, List.prod_cons, map_mul]
            rw [← hpinchEq]; group
          rw [← heval_eq] at hrange ⊢
          exact ih l₂.length (by simp [hlEq] at hlen; omega) (h * g') l₂ rfl
            (S.mul_mem hh hg'S) (fun p hp ↦ hl p (by simp [hlEq, hp])) hrange
        · let lNew := l₁' ++ (u₀, g₀ * g') :: l₂
          have heval_eq : evalW h lNew = evalW h l := by
            simp only [lNew, hlEq, evalW, List.concat_eq_append, List.map_append, List.map_cons,
              List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul]
            rw [← hpinchEq]; group
          rw [← heval_eq] at hrange ⊢
          refine ih lNew.length (by simp [lNew, hlEq] at hlen ⊢; omega) h lNew rfl hh ?_ hrange
          intro p hp; simp only [lNew, List.mem_append, List.mem_cons] at hp
          rcases hp with hp | rfl | hp
          · exact hl p (by simp [hlEq, hp])
          · exact S.mul_mem (hl (u₀, g₀) (by simp [hlEq])) hg'S
          · exact hl p (by simp [hlEq, hp])
  refine le_antisymm ?_ (le_inf (Subgroup.map_le_range _ _) le_sup_left)
  rintro x ⟨hxR, hxSup⟩; obtain ⟨h, l, hh, hl, rfl⟩ := hnn_word_mem_of_sup ιH φ S x hxSup
  exact hred l.length h l rfl hh hl hxR

private lemma conj_hnn_mem_iff {G K H : Type*} [Group G] [Group K] [Group H]
    (L : Subgroup K) {ι : G →* K} (hι : Function.Injective ι) {A : Subgroup G}
    (hC : L.comap ι = A) {e : HNNExtension K L L (MulEquiv.refl L) →* H}
    (he : Function.Injective e) (g : G) :
    let ιH : G →* H := e.comp (HNNExtension.of.comp ι)
    let u : H := e (HNNExtension.t (φ := MulEquiv.refl L))
    ιH g ∈ ιH.range.map (MulAut.conj u⁻¹).toMonoidHom ↔ g ∈ A := by
  intro ιH u; let j : G →* HNNExtension K L L (MulEquiv.refl L) := HNNExtension.of.comp ι
  have hj : Function.Injective j := (HNNExtension.of_injective (φ := MulEquiv.refl L)).comp hι
  have hinf := HNNExtension.of_range_inf_conj_of_range L ι; rw [hC] at hinf
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hEq⟩
    have h1 : (HNNExtension.t (φ := MulEquiv.refl L))⁻¹ * j a * HNNExtension.t = j g :=
      he (by simpa [u, ιH, j, MulAut.conj_apply] using hEq)
    exact (mem_map_iff_of_injective hj A g).mp <|
      hinf ▸ ⟨⟨g, rfl⟩, j a, ⟨a, rfl⟩, by simpa [MulAut.conj_apply] using h1⟩
  · intro hgA; obtain ⟨_, ⟨a, rfl⟩, hEq⟩ := (hinf.ge ⟨g, hgA, rfl⟩).2
    exact ⟨ιH a, ⟨a, rfl⟩, by simpa [u, ιH, MulAut.conj_apply] using congrArg e hEq⟩

private lemma exists_single_partialAut_ext {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    (A B S : Subgroup G) (θ : MulAut G) (hA : A.IsBenign) (hB : B.IsBenign)
    (hθ : A.map θ.toMonoidHom = B)
    (hSA : (S ⊓ A).map θ.toMonoidHom ≤ S) (hSB : (S ⊓ B).map θ⁻¹.toMonoidHom ≤ S) :
    ∃ (P : Type u) (_ : Group P) (_ : Group.IsFinitelyPresented P) (ιP : G →* P) (tP : P),
      Function.Injective ιP ∧ (∀ g ∈ A, tP * ιP g * tP⁻¹ = ιP (θ g)) ∧
      (∀ g ∈ B, tP⁻¹ * ιP g * tP = ιP (θ⁻¹ g)) ∧
      ιP.range ⊓ (S.map ιP ⊔ Subgroup.zpowers tP) = S.map ιP := by
  have := Group.IsFinitelyPresented.fg G
  obtain ⟨K₁, _, _, ι₁, L₁, hι₁, hL₁, hEq₁⟩ := hA; obtain ⟨K₂, _, _, ι₂, L₂, hι₂, hL₂, hEq₂⟩ := hB
  have hC₁ : L₁.comap ι₁ = A := comap_eq_of_inf_eq_map hι₁ hEq₁
  have hC₂ : L₂.comap ι₂ = B := comap_eq_of_inf_eq_map hι₂ hEq₂
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L₁)
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L₂)
  let j₁ : G →* HNNExtension K₁ L₁ L₁ (MulEquiv.refl L₁) := HNNExtension.of.comp ι₁
  let j₂ : G →* HNNExtension K₂ L₂ L₂ (MulEquiv.refl L₂) := HNNExtension.of.comp ι₂
  have hj₁ : Function.Injective j₁ := (HNNExtension.of_injective (φ := MulEquiv.refl L₁)).comp hι₁
  have hj₂ : Function.Injective j₂ := (HNNExtension.of_injective (φ := MulEquiv.refl L₂)).comp hι₂
  let H := Group.AmalgProd j₁ j₂; have := Group.IsFinitelyPresented.amalgProd j₁ j₂
  let inlH := Group.AmalgProd.inl j₁ j₂; let inrH := Group.AmalgProd.inr j₁ j₂
  have hinlH := Group.AmalgProd.inl_injective hj₁ hj₂
  have hinrH := Group.AmalgProd.inr_injective hj₁ hj₂
  let ιH : G →* H := inlH.comp j₁; have hιH : Function.Injective ιH := hinlH.comp hj₁
  have hιH_eq : ιH = inrH.comp j₂ := Group.AmalgProd.inl_comp j₁ j₂
  let u : H := inlH (HNNExtension.t (φ := MulEquiv.refl L₁))
  let v : H := inrH (HNNExtension.t (φ := MulEquiv.refl L₂))
  let U : Subgroup H := ιH.range.map (MulAut.conj u⁻¹).toMonoidHom
  let V : Subgroup H := ιH.range.map (MulAut.conj v⁻¹).toMonoidHom
  let eU : G ≃* U := (MonoidHom.ofInjective ((MulAut.conj u⁻¹).injective.comp hιH)).trans
    (MulEquiv.subgroupCongr (MonoidHom.range_comp _ _))
  let eV : G ≃* V := (MonoidHom.ofInjective ((MulAut.conj v⁻¹).injective.comp hιH)).trans
    (MulEquiv.subgroupCongr (MonoidHom.range_comp _ _))
  let φ : U ≃* V := (eU.symm.trans θ).trans eV
  have hU_fg : Group.FG U := Group.fg_of_surjective (f := eU.toMonoidHom) eU.surjective
  have := Group.IsFinitelyPresented.hnnExtension φ
  have hUA : ∀ g : G, ιH g ∈ U ↔ g ∈ A := fun g ↦ conj_hnn_mem_iff L₁ hι₁ hC₁ hinlH g
  have hVB : ∀ g : G, ιH g ∈ V ↔ g ∈ B := fun g ↦ by
    have := conj_hnn_mem_iff L₂ hι₂ hC₂ hinrH g; rwa [← hιH_eq] at this
  have hu_fix : ∀ g ∈ A, (eU g : H) = ιH g := fun g hgA ↦ by
    change u⁻¹ * ιH g * u = ιH g
    simpa [u, ιH, j₁] using congrArg inlH
      (HNNExtension.equiv_symm_eq_conj (φ := MulEquiv.refl L₁) ⟨ι₁ g, hC₁.ge hgA⟩).symm
  have hv_fix : ∀ g ∈ B, (eV g : H) = ιH g := fun g hgB ↦ by
    change v⁻¹ * ιH g * v = ιH g
    simpa [v, hιH_eq, j₂] using congrArg inrH
      (HNNExtension.equiv_symm_eq_conj (φ := MulEquiv.refl L₂) ⟨ι₂ g, hC₂.ge hgB⟩).symm
  have hφA : ∀ (g : G) (hg : g ∈ A), (φ ⟨ιH g, (hUA g).mpr hg⟩ : H) = ιH (θ g) := fun g hgA ↦ by
    have hsymm : eU.symm ⟨ιH g, (hUA g).mpr hgA⟩ = g :=
      eU.injective (Subtype.ext ((congrArg Subtype.val (eU.apply_symm_apply _)).trans
        (hu_fix g hgA).symm))
    change (eV (θ (eU.symm ⟨ιH g, (hUA g).mpr hgA⟩)) : H) = ιH (θ g)
    rw [hsymm]; exact hv_fix (θ g) (hθ ▸ ⟨g, hgA, rfl⟩)
  have hφB : ∀ (g : G) (hg : g ∈ B), (φ.symm ⟨ιH g, (hVB g).mpr hg⟩ : H) = ιH (θ⁻¹ g) := by
    intro g hgB
    have hθinvA : θ⁻¹ g ∈ A := by
      obtain ⟨a, haA, haEq⟩ := (hθ ▸ hgB : g ∈ A.map θ.toMonoidHom)
      exact (show θ⁻¹ g = a by simp [← haEq]) ▸ haA
    have h2 : φ ⟨ιH (θ⁻¹ g), (hUA _).mpr hθinvA⟩ = ⟨ιH g, (hVB g).mpr hgB⟩ :=
      Subtype.ext ((hφA (θ⁻¹ g) hθinvA).trans (by simp))
    exact congrArg Subtype.val ((congrArg φ.symm h2).symm.trans (φ.symm_apply_apply _))
  refine ⟨HNNExtension H U V φ, inferInstance, inferInstance, HNNExtension.of.comp ιH,
    HNNExtension.t (φ := φ), (HNNExtension.of_injective (φ := φ)).comp hιH,
    fun g hgA ↦ by
      have hc := (HNNExtension.equiv_eq_conj (φ := φ) ⟨ιH g, (hUA g).mpr hgA⟩).symm
      rw [hφA g hgA] at hc; exact hc,
    fun g hgB ↦ by
      have hc := (HNNExtension.equiv_symm_eq_conj (φ := φ) ⟨ιH g, (hVB g).mpr hgB⟩).symm
      rw [hφB g hgB] at hc; exact hc,
    hnn_inf_of_range_sup_zpowers_eq φ hUA hVB hφA hφB hSA hSB⟩

private lemma exists_tower_partialAut_ext {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    (S : Subgroup G) :
    ∀ {k : ℕ} (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G),
      (∀ i, (A i).IsBenign) → (∀ i, (B i).IsBenign) →
      (∀ i, (A i).map (θ i).toMonoidHom = B i) →
      (∀ i, (S ⊓ A i).map (θ i).toMonoidHom ≤ S) →
      (∀ i, (S ⊓ B i).map (θ i)⁻¹.toMonoidHom ≤ S) →
      ∃ (Q : Type u) (_ : Group Q) (_ : Group.IsFinitelyPresented Q)
        (ιQ : G →* Q) (τ : Fin k → Q),
        Function.Injective ιQ ∧
        (∀ i, ∀ g ∈ A i, τ i * ιQ g * (τ i)⁻¹ = ιQ (θ i g)) ∧
        (∀ i, ∀ g ∈ B i, (τ i)⁻¹ * ιQ g * τ i = ιQ ((θ i)⁻¹ g)) ∧
        ιQ.range ⊓ (S.map ιQ ⊔ Subgroup.closure (Set.range τ)) = S.map ιQ
  | 0, _, _, _, _, _, _, _, _ =>
    ⟨G, inferInstance, inferInstance, MonoidHom.id G, Fin.elim0, Function.injective_id,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by
      rw [MonoidHom.range_eq_top.mpr Function.surjective_id, Set.range_eq_empty,
        Subgroup.closure_empty, sup_bot_eq, top_inf_eq, Subgroup.map_id]⟩
  | k + 1, A, B, θ, hA, hB, hθ, hSA, hSB => by
    have := Group.IsFinitelyPresented.fg G
    obtain ⟨Q₁, _, _, ι₁, τ₁, hι₁, hrelA₁, hrelB₁, hinf₁⟩ :=
      exists_tower_partialAut_ext S (Fin.init A) (Fin.init B) (Fin.init θ)
        (fun i ↦ hA i.castSucc) (fun i ↦ hB i.castSucc) (fun i ↦ hθ i.castSucc)
        (fun i ↦ hSA i.castSucc) (fun i ↦ hSB i.castSucc)
    obtain ⟨Q₂, _, _, ι₂, t₂, hι₂, hrelA₂, hrelB₂, hinf₂⟩ :=
      exists_single_partialAut_ext (A (Fin.last k)) (B (Fin.last k)) S (θ (Fin.last k))
        (hA (Fin.last k)) (hB (Fin.last k)) (hθ (Fin.last k))
        (hSA (Fin.last k)) (hSB (Fin.last k))
    let Q := Group.AmalgProd ι₁ ι₂; have := Group.IsFinitelyPresented.amalgProd ι₁ ι₂
    let inlQ := Group.AmalgProd.inl ι₁ ι₂; let inrQ := Group.AmalgProd.inr ι₁ ι₂
    let ιQ : G →* Q := inlQ.comp ι₁
    have hιQ : Function.Injective ιQ := (Group.AmalgProd.inl_injective hι₁ hι₂).comp hι₁
    have hιQ_inr : ιQ = inrQ.comp ι₂ := Group.AmalgProd.inl_comp ι₁ ι₂
    let τ : Fin (k + 1) → Q := Fin.snoc (inlQ ∘ τ₁) (inrQ t₂)
    refine ⟨Q, inferInstance, inferInstance, ιQ, τ, hιQ,
      fun i g hg ↦ Fin.lastCases
        (fun hg' ↦ by simpa [τ, hιQ_inr, inrQ] using congrArg inrQ (hrelA₂ g hg'))
        (fun j hg' ↦ by simpa [τ, ιQ, inlQ, Fin.init] using congrArg inlQ (hrelA₁ j g hg')) i hg,
      fun i g hg ↦ Fin.lastCases
        (fun hg' ↦ by simpa [τ, hιQ_inr, inrQ] using congrArg inrQ (hrelB₂ g hg'))
        (fun j hg' ↦ by simpa [τ, ιQ, inlQ, Fin.init] using congrArg inlQ (hrelB₁ j g hg')) i hg,
      ?_⟩
    let D₁ := S.map ι₁ ⊔ Subgroup.closure (Set.range τ₁)
    let D₂ := S.map ι₂ ⊔ Subgroup.zpowers t₂
    have hjoin : S.map ιQ ⊔ Subgroup.closure (Set.range τ) = D₁.map inlQ ⊔ D₂.map inrQ := by
      rw [Subgroup.map_sup, Subgroup.map_sup, Subgroup.map_map, Subgroup.map_map, ← hιQ_inr,
        MonoidHom.map_closure, ← Set.range_comp, Subgroup.zpowers_eq_closure,
        MonoidHom.map_closure, Set.image_singleton]
      rw [show Set.range τ = Set.range (inlQ ∘ τ₁) ∪ {inrQ t₂} by
        ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.lastCases (Or.inr (by simp [τ]))
          (fun j ↦ Or.inl ⟨j, by simp [τ]⟩) i, ?_⟩
        rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, by simp [τ]⟩
        · exact ⟨Fin.last k, by simp [τ]⟩, Subgroup.closure_union]
      change S.map ιQ ⊔ (Subgroup.closure (Set.range (inlQ ∘ τ₁)) ⊔ Subgroup.closure {inrQ t₂}) = _
      exact le_antisymm
        (sup_le (le_sup_of_le_left le_sup_left)
          (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_right le_sup_right)))
        (sup_le (sup_le le_sup_left (le_sup_of_le_right le_sup_left))
          (sup_le le_sup_left (le_sup_of_le_right le_sup_right)))
    rw [hjoin]
    exact Group.AmalgProd.inf_range_sup_of_le hι₁ hι₂ le_sup_left
      (inf_comm (a := D₁) (b := ι₁.range) ▸ hinf₁.le) le_sup_left
      (inf_comm (a := D₂) (b := ι₂.range) ▸ hinf₂.le)

/-- **Benign partial-automorphism closure theorem**: if `S₀` is a finitely generated subgroup of a
finitely presented group `G`, and `(A i, B i, θ i)` are benign subgroups linked by automorphisms
`θ i : MulAut G` with `(A i).map (θ i) = B i`, then `partialAutClosure S₀ A B θ` is benign. -/
theorem isBenign_partialAutClosure {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    {S₀ : Subgroup G} [Group.FG S₀] {k : ℕ}
    (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G)
    (hA : ∀ i, (A i).IsBenign) (hB : ∀ i, (B i).IsBenign)
    (hθ : ∀ i, (A i).map (θ i).toMonoidHom = B i) :
    (partialAutClosure S₀ A B θ).IsBenign := by
  classical
  set S := partialAutClosure S₀ A B θ
  obtain ⟨Q, _, _, ιQ, τ, hιQ, hrelA, hrelB, hinf⟩ :=
    exists_tower_partialAut_ext S A B θ hA hB hθ
      (partialAutClosure_map_le S₀ A B θ) (partialAutClosure_map_inv_le S₀ A B θ)
  let L : Subgroup Q := S₀.map ιQ ⊔ Subgroup.closure (Set.range τ)
  have hLfg : Group.FG L := fg_sup_subgroup inferInstance inferInstance
  refine (Subgroup.isBenign_iff S).mpr ⟨Q, inferInstance, inferInstance, ιQ, L, hιQ, hLfg,
    le_antisymm ((inf_le_inf_left ιQ.range
      (sup_le_sup_right (Subgroup.map_mono (le_partialAutClosure S₀ A B θ)) _)).trans hinf.le) ?_⟩
  have hSL : S ≤ L.comap ιQ := by
    dsimp only [S]; rw [partialAutClosure_def]
    refine sInf_le ⟨fun g hg ↦ Subgroup.mem_sup_left ⟨g, hg, rfl⟩, fun i ↦ ⟨?_, ?_⟩⟩
    · rintro _ ⟨g, ⟨hgL, hgA⟩, rfl⟩
      change ιQ (θ i g) ∈ L; rw [← hrelA i g hgA]
      have hτi : τ i ∈ L := Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i, rfl⟩)
      exact L.mul_mem (L.mul_mem hτi hgL) (L.inv_mem hτi)
    · rintro _ ⟨g, ⟨hgL, hgB⟩, rfl⟩
      change ιQ ((θ i)⁻¹ g) ∈ L; rw [← hrelB i g hgB]
      have hτi : τ i ∈ L := Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i, rfl⟩)
      exact L.mul_mem (L.mul_mem (L.inv_mem hτi) hgL) hτi
  exact le_inf (Subgroup.map_le_range _ _) (Subgroup.map_le_iff_le_comap.mpr hSL)

end PartialAutClosure

/-! ### 5. `[Nontrivial]` Witnesses -/

section Witnesses

/-- `conjSubgroup 1 {v : Fin 1 → ℤ | 0 ≤ v 0}` is nontrivial (contains `conjC 1 ![0] ≠ 1`). -/
theorem conjSubgroup_nonneg_one_ne_bot : conjSubgroup 1 {v : Fin 1 → ℤ | 0 ≤ v 0} ≠ ⊥ := by
  intro h
  have hmem : conjC 1 ![0] ∈ (⊥ : Subgroup (HigmanBase 1)) :=
    h ▸ (conjC_mem_conjSubgroup_iff 1 {v : Fin 1 → ℤ | 0 ≤ v 0} ![0]).mpr (by simp)
  exact FreeGroup.of_ne_one ![0] (conjCHom_injective 1 (by simpa [Subgroup.mem_bot] using hmem))

/-- `conjSubgroup 1 {v : Fin 1 → ℤ | 0 ≤ v 0}` is proper (does not contain `conjC 1 ![-1]`). -/
theorem conjSubgroup_nonneg_one_ne_top : conjSubgroup 1 {v : Fin 1 → ℤ | 0 ≤ v 0} ≠ ⊤ := by
  intro h
  have hmem : conjC 1 ![-1] ∈ conjSubgroup 1 {v : Fin 1 → ℤ | 0 ≤ v 0} := h ▸ Subgroup.mem_top _
  simp [conjC_mem_conjSubgroup_iff] at hmem

/-- Concrete `[Nontrivial]` witness: `{v : Fin 1 → ℤ | 0 ≤ v 0}` is benign, contains `![0]`,
omits `![-1]`, and its conjugate subgroup lies strictly between `⊥` and `⊤`. -/
theorem exists_nontrivial_isBenignSet :
    ∃ X : Set (Fin 1 → ℤ),
      IsBenignSet X ∧ ![0] ∈ X ∧ ![-1] ∉ X ∧
      conjSubgroup 1 X ≠ ⊥ ∧ conjSubgroup 1 X ≠ ⊤ :=
  ⟨{v : Fin 1 → ℤ | 0 ≤ v 0}, isBenignSet_nonneg_one, by simp, by simp,
    conjSubgroup_nonneg_one_ne_bot, conjSubgroup_nonneg_one_ne_top⟩

end Witnesses

end HigmanEmbedding
end
