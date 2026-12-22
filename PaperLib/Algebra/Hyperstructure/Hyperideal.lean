module

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.Algebra.Quotient
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.Ideal.Defs

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import Mathlib.Order.Zorn

/-!
# Subhypergroups, Hyperideals, and Quotient Krasner Hyperrings

This module develops additive canonical subhypergroups (`AddSubhypergroup`), Krasner subhyperrings
(`KrasnerSubhyperring`), one- and two-sided hyperideals (`LeftHyperideal`, `RightHyperideal`,
`Hyperideal`), hyperideal products, maximal and prime hyperideals, morphism preimages, kernels, and
images, quotient canonical hypergroups (`H ⧸ N`) and quotient Krasner hyperrings (`R ⧸ I`),
discrete ring-ideal order equivalences, and a proper nontrivial hyperideal on `NatSignHyper`.

## Main declarations
- `AddSubhypergroup`, `AddSubhypergroup.ofSub`, `AddSubhypergroup.instAddCanonicalHypergroup`,
  `AddSubhypergroup.instCompleteLattice`, `AddSubhypergroup.span`, `AddSubhypergroup.Quotient`,
  `AddSubhypergroup.mkQ`: canonical subhypergroups, complete lattice, and additive quotients.
- `KrasnerSubhyperring`, `KrasnerSubhyperring.instNonUnitalKrasnerHyperring`: subhyperrings of a
  non-unital Krasner hyperring.
- `LeftHyperideal`, `RightHyperideal`, `Hyperideal`, `Hyperideal.span`, `Hyperideal.giSpan`,
  `Hyperideal.instMul`: hyperideals, complete lattices, span, and hyperideal product.
- `RightHyperideal.IsMaximal`, `RightHyperideal.exists_le_isMaximal`, `Hyperideal.IsMaximal`,
  `Hyperideal.exists_le_isMaximal`, `Hyperideal.IsPrime`: maximal/prime hyperideals and Zorn.
- `Hyperideal.comap`, `Hyperideal.ker`, `Hyperideal.map`, `Hyperideal.Quotient`, `Hyperideal.mkQ`:
  functorial hyperideal operations and quotient Krasner hyperrings `R ⧸ I`.
- `DiscreteHyper.leftHyperidealOrderIso`, `DiscreteHyper.hyperidealOrderIso`,
  `exists_multivalued_proper_nontrivial_hyperideal`: discrete ideal equivalences and multivalued
  nontrivial proper hyperideal witness.

## References

* Bijan Davvaz, Amartya Goswami, Karin-Therese Howell, *Primitive hyperideals and hyperstructure
  spaces of hyperrings*, arXiv:2212.14770 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polygroup
variable {H : Type*} [Polygroup H]
@[simp, grind =] theorem haddLeft_zero (B : Set H) : haddLeft (0 : H) B = B := by ext z; simp

@[simp, grind =] theorem haddRight_zero (A : Set H) : haddRight A (0 : H) = A := by ext z; simp

/-- Concatenation of finite lists corresponds to `haddSet` of their finite-list hypersums. -/
theorem haddList_append (l₁ l₂ : List H) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) :=
  match l₁ with
  | [] => by simp
  | x :: xs => by
    rw [List.cons_append, haddList_cons, haddList_cons, haddList_append xs l₂,
      ← haddSet_singleton_left, ← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc]
end Polygroup

namespace AddCanonicalHypergroup
/-- Fourfold middle-exchange law `(A + B) + (C + D) = (A + C) + (B + D)` for `haddSet`. -/
theorem haddSet_haddSet_comm {H : Type*} [AddCanonicalHypergroup H] (A B C D : Set H) :
    haddSet (haddSet A B) (haddSet C D) = haddSet (haddSet A C) (haddSet B D) := by
  rw [AddMartyHypergroup.haddSet_assoc, ← AddMartyHypergroup.haddSet_assoc B, haddSet_comm B C,
    AddMartyHypergroup.haddSet_assoc, ← AddMartyHypergroup.haddSet_assoc]
end AddCanonicalHypergroup

/-! ### Section 1: `AddSubhypergroup` and Quotient Canonical Hypergroups `H ⧸ N` -/

/-- An additive (canonical) subhypergroup of an `AddCanonicalHypergroup H`. -/
@[ext] structure AddSubhypergroup (H : Type*) [AddCanonicalHypergroup H] where
  /-- Underlying subset of elements of `H`. -/
  carrier : Set H
  /-- Membership of `0`. -/
  zero_mem' : (0 : H) ∈ carrier
  /-- Setwise closure under binary hyperaddition. -/
  hadd_subset' : ∀ {a b : H}, a ∈ carrier → b ∈ carrier → HyperAdd.hadd a b ⊆ carrier
  /-- Closure under unary negation. -/
  neg_mem' : ∀ {a : H}, a ∈ carrier → -a ∈ carrier

namespace AddSubhypergroup
variable {H : Type*} [AddCanonicalHypergroup H] {N N₁ N₂ : AddSubhypergroup H} {x y a b : H}

/-- `SetLike` coercion from `AddSubhypergroup H` to `Set H`. -/
instance instSetLike : SetLike (AddSubhypergroup H) H where
  coe := AddSubhypergroup.carrier
  coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr

/-- Partial order on `AddSubhypergroup H` by subset inclusion. -/
instance instPartialOrder : PartialOrder (AddSubhypergroup H) := PartialOrder.ofSetLike _

@[simp, grind =] theorem mem_carrier : x ∈ N.carrier ↔ x ∈ N := Iff.rfl

@[simp] theorem zero_mem (N : AddSubhypergroup H) : (0 : H) ∈ N := N.zero_mem'

/-- Every canonical subhypergroup is closed under negation. -/
theorem neg_mem (N : AddSubhypergroup H) (ha : a ∈ N) : -a ∈ N := N.neg_mem' ha

@[simp, grind =] theorem neg_mem_iff : -a ∈ N ↔ a ∈ N :=
  ⟨fun h ↦ neg_neg a ▸ N.neg_mem h, N.neg_mem⟩

@[simp] theorem hadd_subset (N : AddSubhypergroup H) (ha : a ∈ N) (hb : b ∈ N) :
    HyperAdd.hadd a b ⊆ (N : Set H) := N.hadd_subset' ha hb

@[simp] theorem haddSet_subset (N : AddSubhypergroup H) {A B : Set H} (hA : A ⊆ N) (hB : B ⊆ N) :
    haddSet A B ⊆ (N : Set H) := fun _ hz ↦
  let ⟨_, ha, _, hb, hzab⟩ := mem_haddSet_iff.mp hz; N.hadd_subset (hA ha) (hB hb) hzab

@[simp] theorem haddList_subset (N : AddSubhypergroup H) {l : List H} (hl : ∀ x ∈ l, x ∈ N) :
    haddList l ⊆ (N : Set H) :=
  match l with
  | [] => Set.singleton_subset_iff.mpr N.zero_mem
  | x :: xs => by
    rw [Polygroup.haddList_cons, ← haddSet_singleton_left]
    exact N.haddSet_subset (Set.singleton_subset_iff.mpr (hl x List.mem_cons_self))
      (N.haddList_subset fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

/-- Subtraction criterion constructor for `AddSubhypergroup H`. -/
def ofSub (S : Set H) (hne : S.Nonempty)
    (hsub : ∀ ⦃a b : H⦄, a ∈ S → b ∈ S → HyperAdd.hadd a (-b) ⊆ S) : AddSubhypergroup H where
  carrier := S
  zero_mem' := let ⟨a, ha⟩ := hne; hsub ha ha (Polygroup.zero_mem_hadd_neg a)
  neg_mem' {b} hb := let ⟨a, ha⟩ := hne
    hsub (hsub ha ha (Polygroup.zero_mem_hadd_neg a)) hb (by simp)
  hadd_subset' {a b} ha hb := let ⟨a₀, ha₀⟩ := hne
    have hnb : -b ∈ S := hsub (hsub ha₀ ha₀ (Polygroup.zero_mem_hadd_neg a₀)) hb (by simp)
    by simpa only [neg_neg] using hsub ha hnb

@[simp, grind =] theorem mem_ofSub {S : Set H} {hne hsub} : x ∈ ofSub S hne hsub ↔ x ∈ S := Iff.rfl

/-- Zero element `⟨0, N.zero_mem⟩` on `↥N`. -/
instance instZeroSubtype (N : AddSubhypergroup H) : Zero N := ⟨⟨0, N.zero_mem⟩⟩

/-- Negation `x ↦ ⟨-x, N.neg_mem x.2⟩` on `↥N`. -/
instance instNegSubtype (N : AddSubhypergroup H) : Neg N := ⟨fun x ↦ ⟨-x.val, N.neg_mem x.property⟩⟩

/-- Restricted binary hyperaddition on `↥N`. -/
instance instHyperAddSubtype (N : AddSubhypergroup H) : HyperAdd N :=
  ⟨fun x y ↦ {z : N | (z : H) ∈ HyperAdd.hadd (x : H) (y : H)}⟩

@[simp] theorem coe_zero (N : AddSubhypergroup H) : ((0 : N) : H) = 0 := rfl

@[simp] theorem coe_neg (N : AddSubhypergroup H) (x : N) : ((-x : N) : H) = -x.val := rfl

@[simp, grind =] theorem mem_hadd_subtype_iff {x y z : N} :
    z ∈ HyperAdd.hadd x y ↔ (z : H) ∈ HyperAdd.hadd (x : H) (y : H) := Iff.rfl

/-- Every `N : AddSubhypergroup H` inherits an `AddCanonicalHypergroup` structure on `↥N`. -/
instance instAddCanonicalHypergroup (N : AddSubhypergroup H) : AddCanonicalHypergroup N where
  hadd_nonempty x y := let ⟨w, hw⟩ := Polygroup.hadd_nonempty (x : H) (y : H)
    ⟨⟨w, N.hadd_subset x.property y.property hw⟩, hw⟩
  hadd_assoc a b c := by
    ext z; simp only [mem_haddRight_iff, mem_haddLeft_iff, mem_hadd_subtype_iff]
    have hL : (∃ u : N, (u : H) ∈ HyperAdd.hadd a.val b.val ∧ z.val ∈ HyperAdd.hadd u.val c.val) ↔
        z.val ∈ haddRight (HyperAdd.hadd a.val b.val) c.val :=
      ⟨fun ⟨u, hu, hz⟩ ↦ mem_haddRight_iff.mpr ⟨u.val, hu, hz⟩, fun h ↦
        let ⟨u, hu, hz⟩ :=
            mem_haddRight_iff.mp h; ⟨⟨u, N.hadd_subset a.property b.property hu⟩, hu, hz⟩⟩
    have hR : (∃ v : N, (v : H) ∈ HyperAdd.hadd b.val c.val ∧ z.val ∈ HyperAdd.hadd a.val v.val) ↔
        z.val ∈ haddLeft a.val (HyperAdd.hadd b.val c.val) :=
      ⟨fun ⟨v, hv, hz⟩ ↦ mem_haddLeft_iff.mpr ⟨v.val, hv, hz⟩, fun h ↦
        let ⟨v, hv, hz⟩ := mem_haddLeft_iff.mp h
        ⟨⟨v, N.hadd_subset b.property c.property hv⟩, hv, hz⟩⟩
    rw [hL, hR, Polygroup.hadd_assoc]
  zero_hadd x := by ext z; simp only [mem_hadd_subtype_iff, coe_zero, Polygroup.zero_hadd,
    Set.mem_singleton_iff, Subtype.ext_iff]
  hadd_zero x := by ext z; simp only [mem_hadd_subtype_iff, coe_zero, Polygroup.hadd_zero,
    Set.mem_singleton_iff, Subtype.ext_iff]
  mem_hadd_rev hz := Polygroup.mem_hadd_rev hz
  hadd_comm x y := by ext z; simp [AddCanonicalHypergroup.hadd_comm]

/-- Indexed intersection of canonical subhypergroups over a set of indices. -/
def iInter₂ {α : Type*} (𝒮 : Set α) (f : α → AddSubhypergroup H) : AddSubhypergroup H :=
  ⟨⋂ I ∈ 𝒮, (f I : Set H), Set.mem_iInter₂.mpr fun I _ ↦ (f I).zero_mem,
    fun ha hb _ hz ↦ Set.mem_iInter₂.mpr fun I hI ↦
      (f I).hadd_subset (Set.mem_iInter₂.mp ha I hI) (Set.mem_iInter₂.mp hb I hI) hz,
    fun ha ↦ Set.mem_iInter₂.mpr fun I hI ↦ (f I).neg_mem (Set.mem_iInter₂.mp ha I hI)⟩

/-- Directed union of a nonempty chain of canonical subhypergroups. -/
def chainUnion {α : Type*} (c : Set α) (f : α → AddSubhypergroup H)
    (hchain : ∀ ⦃i⦄, i ∈ c → ∀ ⦃j⦄, j ∈ c → f i ≤ f j ∨ f j ≤ f i) {i₀ : α} (hi₀ : i₀ ∈ c) :
    AddSubhypergroup H :=
  ⟨⋃ i ∈ c, (f i : Set H), Set.mem_iUnion₂.mpr ⟨i₀, hi₀, (f i₀).zero_mem⟩,
    fun ha hb z hz ↦ by
      rcases Set.mem_iUnion₂.mp ha with ⟨i, hi, hai⟩
      rcases Set.mem_iUnion₂.mp hb with ⟨j, hj, hbj⟩
      exact (hchain hi hj).elim
        (fun hij ↦ Set.mem_iUnion₂.mpr ⟨j, hj, (f j).hadd_subset (hij hai) hbj hz⟩)
        (fun hji ↦ Set.mem_iUnion₂.mpr ⟨i, hi, (f i).hadd_subset hai (hji hbj) hz⟩),
    fun ha ↦ let ⟨i, hi, hai⟩ := Set.mem_iUnion₂.mp ha
      Set.mem_iUnion₂.mpr ⟨i, hi, (f i).neg_mem hai⟩⟩

/-- Complete lattice structure on `AddSubhypergroup H`. -/
instance instCompleteLattice : CompleteLattice (AddSubhypergroup H) where
  __ := instPartialOrder
  top := ⟨Set.univ, trivial, fun _ _ _ _ ↦ trivial, fun _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := ⟨{0}, rfl, fun ha hb ↦ by rw [ha, hb, Polygroup.zero_hadd],
    fun ha ↦ by rw [ha, Set.mem_singleton_iff, Polygroup.neg_zero]⟩
  bot_le N _ hx := (Set.mem_singleton_iff.mp hx) ▸ N.zero_mem
  inf N₁ N₂ := ⟨(N₁ : Set H) ∩ N₂, ⟨N₁.zero_mem, N₂.zero_mem⟩,
    fun ha hb _ hz ↦ ⟨N₁.hadd_subset ha.1 hb.1 hz, N₂.hadd_subset ha.2 hb.2 hz⟩,
    fun ha ↦ ⟨N₁.neg_mem ha.1, N₂.neg_mem ha.2⟩⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sup N₁ N₂ := ⟨haddSet (N₁ : Set H) N₂,
    mem_haddSet_iff.mpr ⟨0, N₁.zero_mem, 0, N₂.zero_mem, by simp⟩, fun {a b} ha hb ↦
      (haddSet_singleton_singleton a b ▸ haddSet_mono (Set.singleton_subset_iff.mpr ha)
        (Set.singleton_subset_iff.mpr hb)).trans
        ((AddCanonicalHypergroup.haddSet_haddSet_comm _ _ _ _).subset.trans
          (haddSet_mono (N₁.haddSet_subset Set.Subset.rfl Set.Subset.rfl)
            (N₂.haddSet_subset Set.Subset.rfl Set.Subset.rfl))),
    fun {a} ha ↦ by
      have hmem : -a ∈ (- ·) '' haddSet (N₁ : Set H) N₂ := ⟨a, ha, rfl⟩
      rw [AddCanonicalHypergroup.image_neg_haddSet] at hmem
      exact haddSet_mono (by rintro _ ⟨x, hx, rfl⟩; exact N₁.neg_mem hx)
        (by rintro _ ⟨y, hy, rfl⟩; exact N₂.neg_mem hy) hmem⟩
  le_sup_left N₁ N₂ x hx := mem_haddSet_iff.mpr ⟨x, hx, 0, N₂.zero_mem, by simp⟩
  le_sup_right N₁ N₂ x hx := mem_haddSet_iff.mpr ⟨0, N₁.zero_mem, x, hx, by simp⟩
  sup_le _ _ M h₁ h₂ := M.haddSet_subset h₁ h₂
  sInf 𝒮 := iInter₂ 𝒮 id
  isGLB_sInf _ := ⟨fun N hN _ hx ↦ Set.mem_iInter₂.mp hx N hN,
    fun _ hM _ hx ↦ Set.mem_iInter₂.mpr fun N hN ↦ hM hN hx⟩
  sSup 𝒮 := iInter₂ {M : AddSubhypergroup H | ∀ N ∈ 𝒮, N ≤ M} id
  isLUB_sSup _ := ⟨fun _ hN _ hx ↦ Set.mem_iInter₂.mpr fun _ hM ↦ hM _ hN hx,
    fun M hM _ hx ↦ Set.mem_iInter₂.mp hx M hM⟩

/-- Shared complete-lattice constructor lifting `AddSubhypergroup` lattice operations via a
faithful carrier projection. -/
@[instance_reducible] def mkCompleteLattice {α : Type*} [SetLike α H]
    [PartialOrder α] (toSub : α → AddSubhypergroup H) (hcoe : ∀ a : α, (toSub a : Set H) = a)
    (hle : ∀ {a b : α}, a ≤ b ↔ (a : Set H) ⊆ b)
    (top' : α) (htop : toSub top' = ⊤) (bot' : α) (hbot : toSub bot' = ⊥)
    (inf' : α → α → α) (hinf : ∀ a b, toSub (inf' a b) = toSub a ⊓ toSub b)
    (sup' : α → α → α) (hsup : ∀ a b, toSub (sup' a b) = toSub a ⊔ toSub b)
    (sInf' : Set α → α) (hsInf : ∀ 𝒮, toSub (sInf' 𝒮) = iInter₂ 𝒮 toSub)
    (sSup' : Set α → α)
    (hsSup : ∀ 𝒮, toSub (sSup' 𝒮) = iInter₂ {K : α | ∀ I ∈ 𝒮, I ≤ K} toSub) :
    CompleteLattice α where
  top := top'
  le_top a := hle.mpr fun x _ ↦
    hcoe top' ▸ htop ▸ (Set.mem_univ x : x ∈ ((⊤ : AddSubhypergroup H) : Set H))
  bot := bot'
  bot_le a := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub bot' : Set H) := (hcoe bot').symm ▸ hx
    rw [hbot] at h1; exact hcoe a ▸ ((Set.mem_singleton_iff.mp h1) ▸ (toSub a).zero_mem)
  inf := inf'
  inf_le_left a b := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub (inf' a b) : Set H) := (hcoe _).symm ▸ hx
    rw [hinf] at h1; exact hcoe a ▸ h1.1
  inf_le_right a b := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub (inf' a b) : Set H) := (hcoe _).symm ▸ hx
    rw [hinf] at h1; exact hcoe b ▸ h1.2
  le_inf a b c h₁ h₂ := hle.mpr fun x hx ↦ by
    rw [← hcoe, hinf]; exact ⟨(hcoe b).symm ▸ hle.mp h₁ hx, (hcoe c).symm ▸ hle.mp h₂ hx⟩
  sup := sup'
  le_sup_left a b := hle.mpr fun x hx ↦ by
    rw [← hcoe, hsup]
    have h1 : x ∈ (toSub a : Set H) := (hcoe a).symm ▸ hx
    exact (le_sup_left : toSub a ≤ toSub a ⊔ toSub b) h1
  le_sup_right a b := hle.mpr fun x hx ↦ by
    rw [← hcoe, hsup]
    have h1 : x ∈ (toSub b : Set H) := (hcoe b).symm ▸ hx
    exact (le_sup_right : toSub b ≤ toSub a ⊔ toSub b) h1
  sup_le a b c h₁ h₂ := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub (sup' a b) : Set H) := (hcoe _).symm ▸ hx
    rw [hsup] at h1
    have h₁' : toSub a ≤ toSub c := fun y hy ↦ by
      have hy' : y ∈ (c : Set H) := hle.mp h₁ (hcoe a ▸ hy)
      exact SetLike.mem_coe.mp ((hcoe c).symm ▸ hy')
    have h₂' : toSub b ≤ toSub c := fun y hy ↦ by
      have hy' : y ∈ (c : Set H) := hle.mp h₂ (hcoe b ▸ hy)
      exact SetLike.mem_coe.mp ((hcoe c).symm ▸ hy')
    exact hcoe c ▸ (sup_le h₁' h₂' h1)
  sInf := sInf'
  isGLB_sInf 𝒮 := ⟨fun I hI ↦ hle.mpr fun x hx ↦ by
      have h1 : x ∈ (toSub (sInf' 𝒮) : Set H) := (hcoe _).symm ▸ hx; rw [hsInf] at h1
      exact hcoe I ▸ Set.mem_iInter₂.mp h1 I hI,
    fun K hK ↦ hle.mpr fun x hx ↦ by
      rw [← hcoe, hsInf]; exact Set.mem_iInter₂.mpr fun I hI ↦ (hcoe I).symm ▸ hle.mp (hK hI) hx⟩
  sSup := sSup'
  isLUB_sSup 𝒮 := ⟨fun I hI ↦ hle.mpr fun x hx ↦ by
      rw [← hcoe, hsSup]; exact Set.mem_iInter₂.mpr fun K hK ↦ (hcoe K).symm ▸ hle.mp (hK I hI) hx,
    fun K hK ↦ hle.mpr fun x hx ↦ by
      have h1 : x ∈ (toSub (sSup' 𝒮) : Set H) := (hcoe _).symm ▸ hx; rw [hsSup] at h1
      exact hcoe K ▸ Set.mem_iInter₂.mp h1 K hK⟩

private lemma exists_le_isCoatom {α : Type*} [CompleteLattice α]
    (one_mem : α → Prop) (htop : ∀ a : α, a = ⊤ ↔ one_mem a)
    (mkBound : ∀ c : Set α, (∀ a ∈ c, a ≠ ⊤) → IsChain (· ≤ ·) c → ∀ a₀ ∈ c,
      {B : α // ¬ one_mem B ∧ ∀ a ∈ c, a ≤ B})
    {I : α} (hI : I ≠ ⊤) : ∃ M : α, IsCoatom M ∧ I ≤ M := by
  obtain ⟨M, hIM, hmax⟩ := zorn_le_nonempty₀ {J : α | J ≠ ⊤}
    (fun c hc hchain J₀ hJ₀ ↦ let ⟨B, hB, hle⟩ := mkBound c hc hchain J₀ hJ₀
      ⟨B, fun htopB ↦ hB ((htop B).mp htopB), hle⟩) I hI
  exact ⟨M, ⟨hmax.prop, fun J hMJ ↦ by by_contra h; exact hMJ.ne (hmax.eq_of_le h hMJ.le)⟩, hIM⟩

@[simp] theorem coe_bot : ((⊥ : AddSubhypergroup H) : Set H) = {0} := rfl

@[simp, grind =] theorem mem_bot : x ∈ (⊥ : AddSubhypergroup H) ↔ x = 0 := Iff.rfl

@[simp] theorem coe_top : ((⊤ : AddSubhypergroup H) : Set H) = Set.univ := rfl

@[simp] theorem mem_top (x : H) : x ∈ (⊤ : AddSubhypergroup H) := trivial

@[simp] theorem coe_inf (N₁ N₂ : AddSubhypergroup H) :
    ((N₁ ⊓ N₂ : AddSubhypergroup H) : Set H) = (N₁ : Set H) ∩ N₂ := rfl

@[simp, grind =] theorem mem_inf : x ∈ N₁ ⊓ N₂ ↔ x ∈ N₁ ∧ x ∈ N₂ := Iff.rfl

@[simp] theorem coe_sInf (𝒮 : Set (AddSubhypergroup H)) :
    ((sInf 𝒮 : AddSubhypergroup H) : Set H) = ⋂ N ∈ 𝒮, (N : Set H) := rfl

@[simp] theorem coe_iInf {ι : Sort*} (N : ι → AddSubhypergroup H) :
    ((⨅ i, N i : AddSubhypergroup H) : Set H) = ⋂ i, (N i : Set H) := by ext y; simp [iInf]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {N : ι → AddSubhypergroup H} :
    x ∈ ⨅ i, N i ↔ ∀ i, x ∈ N i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

/-- Membership in the binary supremum `N₁ ⊔ N₂` is given by binary hyperaddition. -/
theorem mem_sup_iff : x ∈ N₁ ⊔ N₂ ↔ ∃ a ∈ N₁, ∃ b ∈ N₂, x ∈ HyperAdd.hadd a b := mem_haddSet_iff

/-- Canonical finite-hypersum carrier for `⨆ i, f i`. -/
def iSupSub {ι : Sort*} (f : ι → AddSubhypergroup H) : AddSubhypergroup H :=
  ⟨{w : H | ∃ l : List H, (∀ y ∈ l, ∃ i, y ∈ f i) ∧ w ∈ haddList l},
    ⟨[], by simp, by simp⟩, fun ⟨l₁, hl₁, ha⟩ ⟨l₂, hl₂, hb⟩ _ hz ↦
      ⟨l₁ ++ l₂, fun y hy ↦ (List.mem_append.mp hy).elim (hl₁ y) (hl₂ y), by
        rw [Polygroup.haddList_append]; exact mem_haddSet_iff.mpr ⟨_, ha, _, hb, hz⟩⟩,
    fun ⟨l, hl, ha⟩ ↦ ⟨l.map (- ·), fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := hl y hy; exact ⟨i, (f i).neg_mem hi⟩, by
      rw [← AddCanonicalHypergroup.image_neg_haddList]; exact ⟨_, ha, rfl⟩⟩⟩

private lemma iSup_eq_iSupSub {α : Type*} {ι : Sort*} [CompleteLattice α] [SetLike α H]
    (toSub : α → AddSubhypergroup H) (hcoe : ∀ a : α, (toSub a : Set H) = a)
    (hle : ∀ {a b : α}, a ≤ b ↔ (a : Set H) ⊆ b)
    (I : ι → α) (S : α) (hS : toSub S = iSupSub (fun i ↦ toSub (I i))) :
    ⨆ i, I i = S := by
  refine le_antisymm (iSup_le fun i ↦ hle.mpr fun y hy ↦ ?_) (hle.mpr fun y hy ↦ ?_)
  · rw [← hcoe S, hS]
    exact ⟨[y], fun z hz ↦ by
      rw [List.mem_singleton] at hz; refine ⟨i, ?_⟩
      change z ∈ (toSub (I i) : Set H); rw [hcoe, hz]; exact hy, by simp⟩
  · have hy' : y ∈ (toSub S : Set H) := (hcoe S).symm ▸ hy
    rw [hS] at hy'
    rcases hy' with ⟨l, hl, hyl⟩
    rw [← hcoe]
    exact (toSub (⨆ i, I i)).haddList_subset (fun z hz ↦ by
      obtain ⟨i, hi⟩ := hl z hz
      change z ∈ (toSub (⨆ j, I j) : Set H); rw [hcoe]
      exact (hle.mp (le_iSup I i)) ((hcoe (I i)).symm ▸ hi)) hyl

/-- Membership in `⨆ i, N i` is witnessed by membership in `haddList l` for elements in `N`. -/
theorem mem_iSup_iff {ι : Sort*} {N : ι → AddSubhypergroup H} :
    x ∈ ⨆ i, N i ↔ ∃ l : List H, (∀ y ∈ l, ∃ i, y ∈ N i) ∧ x ∈ haddList l :=
  SetLike.ext_iff.mp (iSup_eq_iSupSub id (fun _ ↦ rfl) Iff.rfl N (iSupSub N) rfl) x

/-- Canonical subhypergroup generated by an arbitrary subset `X ⊆ H`. -/
def span (X : Set H) : AddSubhypergroup H := sInf {N : AddSubhypergroup H | X ⊆ N}

lemma span_def (X : Set H) : span X = sInf {N : AddSubhypergroup H | X ⊆ N} := rfl

theorem mem_span_iff {X : Set H} : x ∈ span X ↔ ∀ N : AddSubhypergroup H, X ⊆ N → x ∈ N := by
  rw [span_def, ← SetLike.mem_coe, coe_sInf]; simp

/-- `(HyperAdd.hadd x (-y) ∩ N).Nonempty` is equivalent to `x ∈ haddRight (N : Set H) y`. -/
theorem hadd_neg_inter_nonempty_iff :
    (HyperAdd.hadd x (-y) ∩ (N : Set H)).Nonempty ↔ x ∈ haddRight (N : Set H) y := by
  simp only [Set.Nonempty, Set.mem_inter_iff, mem_haddRight_iff, SetLike.mem_coe]
  exact ⟨fun ⟨a, ha, haN⟩ ↦ ⟨a, haN, by simpa only [neg_neg] using (Polygroup.mem_hadd_rev ha).1⟩,
    fun ⟨a, haN, hx⟩ ↦ ⟨a, (Polygroup.mem_hadd_rev hx).1, haN⟩⟩

/-- Coset congruence `Setoid H` associated to `N : AddSubhypergroup H`. -/
def quotientRel (N : AddSubhypergroup H) : Setoid H where
  r x y := (HyperAdd.hadd x (-y) ∩ (N : Set H)).Nonempty
  iseqv :=
    { refl x := ⟨0, Polygroup.zero_mem_hadd_neg x, N.zero_mem⟩
      symm hxy := by
        rcases mem_haddRight_iff.mp (hadd_neg_inter_nonempty_iff.mp hxy) with ⟨a, haN, hx⟩
        exact hadd_neg_inter_nonempty_iff.mpr
          (mem_haddRight_iff.mpr ⟨-a, N.neg_mem haN, (Polygroup.mem_hadd_rev hx).2⟩)
      trans {x _ z} hxy hyz := by
        rw [hadd_neg_inter_nonempty_iff] at hxy hyz ⊢
        have hx : x ∈ haddSet (N : Set H) (haddSet (N : Set H) {z}) := by
          rw [haddSet_singleton_right]; rw [← haddSet_singleton_right] at hxy
          exact haddSet_mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hyz) hxy
        rw [← AddMartyHypergroup.haddSet_assoc] at hx
        have hx' := haddSet_mono (N.haddSet_subset Set.Subset.rfl Set.Subset.rfl) Set.Subset.rfl hx
        rwa [haddSet_singleton_right] at hx' }

theorem quotientRel_iff : N.quotientRel x y ↔ (HyperAdd.hadd x (-y) ∩ (N : Set H)).Nonempty :=
  Iff.rfl

/-- `N.quotientRel x y` holds if and only if `x ∈ haddRight (N : Set H) y`. -/
theorem quotientRel_iff_mem_haddRight : N.quotientRel x y ↔ x ∈ haddRight (N : Set H) y :=
  hadd_neg_inter_nonempty_iff

/-- `HasQuotient` instance enabling `H ⧸ N` for `N : AddSubhypergroup H`. -/
instance instHasQuotient : HasQuotient H (AddSubhypergroup H) :=
  ⟨fun N ↦ _root_.Quotient N.quotientRel⟩

/-- Quotient carrier `H ⧸ N` of a canonical hypergroup modulo `N : AddSubhypergroup H`. -/
abbrev Quotient (N : AddSubhypergroup H) : Type _ := H ⧸ N

/-- Zero class on `H ⧸ N`. -/
instance instZeroQuotient (N : AddSubhypergroup H) : Zero (H ⧸ N) :=
  ⟨_root_.Quotient.mk N.quotientRel 0⟩

/-- Unary negation on `H ⧸ N`. -/
instance instNegQuotient (N : AddSubhypergroup H) : Neg (H ⧸ N) where
  neg := _root_.Quotient.map (- ·) fun x y ⟨a, ha, haN⟩ ↦
    ⟨-a, AddCanonicalHypergroup.image_neg_hadd x (-y) ▸ ⟨a, ha, rfl⟩, N.neg_mem haN⟩

/-- Quotient hyperaddition on `H ⧸ N`, sending `([x], [y])` to `mk '' (x + y)`. -/
instance instHyperAddQuotient (N : AddSubhypergroup H) : HyperAdd (H ⧸ N) where
  hadd := _root_.Quotient.lift₂
    (fun x y : H ↦ _root_.Quotient.mk N.quotientRel '' HyperAdd.hadd x y) fun _ _ _ _ hx hy ↦ by
      have hsub : ∀ {u₁ u₂ v₁ v₂ : H}, N.quotientRel u₁ u₂ → N.quotientRel v₁ v₂ →
          _root_.Quotient.mk N.quotientRel '' HyperAdd.hadd u₁ v₁ ⊆
            _root_.Quotient.mk N.quotientRel '' HyperAdd.hadd u₂ v₂ := by
        rintro u₁ u₂ v₁ v₂ hu hv _ ⟨z₁, hz₁, rfl⟩
        rw [quotientRel_iff_mem_haddRight, ← haddSet_singleton_right] at hu hv
        have hz : z₁ ∈ haddSet (haddSet (N : Set H) {u₂}) (haddSet (N : Set H) {v₂}) := by
          rw [← haddSet_singleton_singleton] at hz₁
          exact haddSet_mono (Set.singleton_subset_iff.mpr hu)
            (Set.singleton_subset_iff.mpr hv) hz₁
        rw [AddCanonicalHypergroup.haddSet_haddSet_comm, haddSet_singleton_singleton] at hz
        rcases mem_haddSet_iff.mp (haddSet_mono (N.haddSet_subset Set.Subset.rfl Set.Subset.rfl)
          Set.Subset.rfl hz) with ⟨a, haN, z₂, hz₂, hz₁₂⟩
        exact ⟨z₂, hz₂, (_root_.Quotient.sound (quotientRel_iff_mem_haddRight.mpr
          (mem_haddRight_iff.mpr ⟨a, haN, hz₁₂⟩))).symm⟩
      exact Set.Subset.antisymm (hsub hx hy) (hsub (N.quotientRel.symm hx) (N.quotientRel.symm hy))

/-- Canonical surjective good hypergroup homomorphism `H → H ⧸ N`. -/
def mkQ (N : AddSubhypergroup H) : HypergroupHom H (H ⧸ N) :=
  ⟨_root_.Quotient.mk N.quotientRel, rfl, fun _ _ ↦ rfl⟩

/-- Surjectivity of `AddSubhypergroup.mkQ N`. -/
theorem mkQ_surjective (N : AddSubhypergroup H) : Function.Surjective (mkQ N) :=
  _root_.Quotient.mk_surjective

/-- Equality of quotient classes in `H ⧸ N` is equivalent to `x ∈ haddRight (N : Set H) y`. -/
theorem mkQ_eq_iff : mkQ N x = mkQ N y ↔ x ∈ haddRight (N : Set H) y :=
  _root_.Quotient.eq.trans quotientRel_iff_mem_haddRight

/-- An element projects to `0 : H ⧸ N` if and only if it belongs to `N`. -/
@[simp, grind =] theorem mkQ_eq_zero_iff : mkQ N x = 0 ↔ x ∈ N := by
  change mkQ N x = mkQ N 0 ↔ x ∈ N; rw [mkQ_eq_iff, Polygroup.haddRight_zero, SetLike.mem_coe]

/-- Quotient canonical hypergroup structure on `H ⧸ N` for any `N : AddSubhypergroup H`. -/
instance instAddCanonicalHypergroupQuotient (N : AddSubhypergroup H) :
    AddCanonicalHypergroup (H ⧸ N) where
  hadd_nonempty := _root_.Quotient.ind₂ fun x y ↦ (Polygroup.hadd_nonempty x y).image (mkQ N)
  hadd_assoc := _root_.Quotient.ind₂ fun a b ↦ _root_.Quotient.ind fun c ↦ by
    change haddRight (⇑(mkQ N) '' HyperAdd.hadd a b) (mkQ N c) =
      haddLeft (mkQ N a) (⇑(mkQ N) '' HyperAdd.hadd b c)
    rw [← haddSet_singleton_right, ← haddSet_singleton_left,
      ← Set.image_singleton (f := mkQ N), ← Set.image_singleton (f := mkQ N),
      ← (mkQ N).image_haddSet, ← (mkQ N).image_haddSet,
      haddSet_singleton_right, haddSet_singleton_left, Polygroup.hadd_assoc]
  zero_hadd := _root_.Quotient.ind fun x ↦ by change ⇑(mkQ N) '' HyperAdd.hadd 0 x = {mkQ N x}; simp
  hadd_zero := _root_.Quotient.ind fun x ↦ by change ⇑(mkQ N) '' HyperAdd.hadd x 0 = {mkQ N x}; simp
  mem_hadd_rev {qx qy qz} hz := by
    obtain ⟨x, rfl⟩ := mkQ_surjective N qx; obtain ⟨y, rfl⟩ := mkQ_surjective N qy
    obtain ⟨z, rfl⟩ := mkQ_surjective N qz; rcases hz with ⟨z', hz', hzz'⟩
    rcases mem_haddRight_iff.mp (mkQ_eq_iff.mp hzz'.symm) with ⟨n, hn, hzn⟩
    have hzl : z ∈ haddLeft n (HyperAdd.hadd x y) := mem_haddLeft_iff.mpr ⟨z', hz', hzn⟩
    rw [← Polygroup.hadd_assoc] at hzl; rcases mem_haddRight_iff.mp hzl with ⟨x', hx', hzx'⟩
    have hmkx : mkQ N x' = mkQ N x := mkQ_eq_iff.mpr (mem_haddRight_iff.mpr ⟨n, hn, hx'⟩)
    have hrev := Polygroup.mem_hadd_rev hzx'
    exact ⟨hmkx ▸ ⟨x', hrev.1, rfl⟩,
      congrArg (- ·) hmkx ▸ (show mkQ N y ∈ HyperAdd.hadd (mkQ N (-x')) (mkQ N z) from
        ⟨y, hrev.2, rfl⟩)⟩
  hadd_comm := _root_.Quotient.ind₂ fun x y ↦ by
    change ⇑(mkQ N) '' HyperAdd.hadd x y = ⇑(mkQ N) '' HyperAdd.hadd y x
    rw [AddCanonicalHypergroup.hadd_comm]
end AddSubhypergroup

/-! ### Section 2: `KrasnerSubhyperring` -/

/-- A Krasner subhyperring of a non-unital Krasner hyperring `R`. -/
@[ext] structure KrasnerSubhyperring (R : Type*) [NonUnitalKrasnerHyperring R]
    extends AddSubhypergroup R where
  /-- Closure under binary multiplication. -/
  mul_mem' : ∀ {a b : R}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier

namespace KrasnerSubhyperring
variable {R : Type*} [NonUnitalKrasnerHyperring R] {S : KrasnerSubhyperring R} {x a b : R}

/-- `SetLike` coercion from `KrasnerSubhyperring R` to `Set R`. -/
instance instSetLike : SetLike (KrasnerSubhyperring R) R where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr; exact SetLike.coe_injective h

/-- Partial order on `KrasnerSubhyperring R` by subset inclusion. -/
instance instPartialOrder : PartialOrder (KrasnerSubhyperring R) := PartialOrder.ofSetLike _

@[grind =] theorem mem_carrier : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

@[simp, grind =] theorem mem_toAddSubhypergroup : x ∈ S.toAddSubhypergroup ↔ x ∈ S := Iff.rfl

@[simp] theorem zero_mem (S : KrasnerSubhyperring R) : (0 : R) ∈ S := S.toAddSubhypergroup.zero_mem

/-- Every Krasner subhyperring is closed under negation. -/
theorem neg_mem (S : KrasnerSubhyperring R) (ha : a ∈ S) : -a ∈ S := S.toAddSubhypergroup.neg_mem ha

@[simp, grind =] theorem neg_mem_iff : -a ∈ S ↔ a ∈ S := S.toAddSubhypergroup.neg_mem_iff

@[simp] theorem hadd_subset (S : KrasnerSubhyperring R) (ha : a ∈ S) (hb : b ∈ S) :
    HyperAdd.hadd a b ⊆ (S : Set R) := S.toAddSubhypergroup.hadd_subset ha hb

/-- Multiplication of elements of `S : KrasnerSubhyperring R` stays inside `S`. -/
theorem mul_mem (S : KrasnerSubhyperring R) (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S :=
  S.mul_mem' ha hb

/-- Zero element on `↥S` for `S : KrasnerSubhyperring R`. -/
instance instZeroSubtype (S : KrasnerSubhyperring R) : Zero S :=
  (inferInstance : Zero S.toAddSubhypergroup)

/-- Negation on `↥S` for `S : KrasnerSubhyperring R`. -/
instance instNegSubtype (S : KrasnerSubhyperring R) : Neg S :=
  (inferInstance : Neg S.toAddSubhypergroup)

/-- Restricted binary hyperaddition on `↥S` for `S : KrasnerSubhyperring R`. -/
instance instHyperAddSubtype (S : KrasnerSubhyperring R) : HyperAdd S :=
  (inferInstance : HyperAdd S.toAddSubhypergroup)

/-- Multiplication on `↥S` for `S : KrasnerSubhyperring R`. -/
instance instMulSubtype (S : KrasnerSubhyperring R) : Mul S :=
  ⟨fun a b ↦ ⟨a.val * b.val, S.mul_mem a.property b.property⟩⟩

@[simp] theorem coe_mul (S : KrasnerSubhyperring R) (a b : S) : ((a * b : S) : R) = a.val * b.val :=
  rfl

/-- Induced `NonUnitalKrasnerHyperring` structure on `↥S` for `S : KrasnerSubhyperring R`. -/
instance instNonUnitalKrasnerHyperring (S : KrasnerSubhyperring R) :
    NonUnitalKrasnerHyperring S where
  __ := (inferInstance : AddCanonicalHypergroup S.toAddSubhypergroup)
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  zero_mul a := Subtype.ext (zero_mul a.val)
  mul_zero a := Subtype.ext (mul_zero a.val)
  mul_hadd x y z := by
    ext w; simp only [Set.mem_image]
    have h := NonUnitalKrasnerHyperring.mul_hadd (x : R) y z
    change (∃ v : S, v.val ∈ HyperAdd.hadd y.val z.val ∧ ⟨x.val * v.val, _⟩ = w) ↔
      w.val ∈ HyperAdd.hadd (x.val * y.val) (x.val * z.val)
    rw [← h, Set.mem_image]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨v.val, hv, congrArg Subtype.val hvw⟩,
      fun ⟨u, hu, huw⟩ ↦ ⟨⟨u, S.hadd_subset y.property z.property hu⟩, hu, Subtype.ext huw⟩⟩
  hadd_mul x y z := by
    ext w; simp only [Set.mem_image]
    have h := NonUnitalKrasnerHyperring.hadd_mul (x : R) y z
    change (∃ v : S, v.val ∈ HyperAdd.hadd x.val y.val ∧ ⟨v.val * z.val, _⟩ = w) ↔
      w.val ∈ HyperAdd.hadd (x.val * z.val) (y.val * z.val)
    rw [← h, Set.mem_image]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨v.val, hv, congrArg Subtype.val hvw⟩,
      fun ⟨u, hu, huw⟩ ↦ ⟨⟨u, S.hadd_subset x.property y.property hu⟩, hu, Subtype.ext huw⟩⟩
end KrasnerSubhyperring

/-! ### Section 3: `LeftHyperideal`, `RightHyperideal`, and `Hyperideal` -/

/-- A left hyperideal of a non-unital Krasner hyperring `R`. -/
@[ext] structure LeftHyperideal (R : Type*) [NonUnitalKrasnerHyperring R]
    extends AddSubhypergroup R where
  /-- Left multiplicative absorption `a ∈ carrier → r * a ∈ carrier`. -/
  mul_left_mem' : ∀ r {a : R}, a ∈ carrier → r * a ∈ carrier

/-- A right hyperideal of a non-unital Krasner hyperring `R`. -/
@[ext] structure RightHyperideal (R : Type*) [NonUnitalKrasnerHyperring R]
    extends AddSubhypergroup R where
  /-- Right multiplicative absorption `a ∈ carrier → a * r ∈ carrier`. -/
  mul_right_mem' : ∀ {a : R} r, a ∈ carrier → a * r ∈ carrier

/-- A two-sided hyperideal of a non-unital Krasner hyperring `R`. -/
@[ext] structure Hyperideal (R : Type*) [NonUnitalKrasnerHyperring R]
    extends AddSubhypergroup R where
  /-- Left multiplicative absorption `a ∈ carrier → r * a ∈ carrier`. -/
  mul_left_mem' : ∀ r {a : R}, a ∈ carrier → r * a ∈ carrier
  /-- Right multiplicative absorption `a ∈ carrier → a * r ∈ carrier`. -/
  mul_right_mem' : ∀ {a : R} r, a ∈ carrier → a * r ∈ carrier

namespace LeftHyperideal
variable {R : Type*} [NonUnitalKrasnerHyperring R] {I J : LeftHyperideal R} {x a b : R}

/-- `SetLike` coercion from `LeftHyperideal R` to `Set R`. -/
instance instSetLike : SetLike (LeftHyperideal R) R where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr; exact SetLike.coe_injective h

/-- Partial order on `LeftHyperideal R` by subset inclusion. -/
instance instPartialOrder : PartialOrder (LeftHyperideal R) := PartialOrder.ofSetLike _

@[grind =] theorem mem_carrier : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem mem_toAddSubhypergroup : x ∈ I.toAddSubhypergroup ↔ x ∈ I := Iff.rfl

@[simp] theorem zero_mem (I : LeftHyperideal R) : (0 : R) ∈ I := I.toAddSubhypergroup.zero_mem

/-- Left hyperideals are closed under additive negation. -/
theorem neg_mem (I : LeftHyperideal R) (ha : a ∈ I) : -a ∈ I := I.toAddSubhypergroup.neg_mem ha

@[simp, grind =] theorem neg_mem_iff : -a ∈ I ↔ a ∈ I := I.toAddSubhypergroup.neg_mem_iff

@[simp] theorem hadd_subset (I : LeftHyperideal R) (ha : a ∈ I) (hb : b ∈ I) :
    HyperAdd.hadd a b ⊆ (I : Set R) := I.toAddSubhypergroup.hadd_subset ha hb

@[simp] theorem haddSet_subset (I : LeftHyperideal R) {A B : Set R} (hA : A ⊆ I) (hB : B ⊆ I) :
    haddSet A B ⊆ (I : Set R) := I.toAddSubhypergroup.haddSet_subset hA hB

@[simp] theorem haddList_subset (I : LeftHyperideal R) {l : List R} (hl : ∀ x ∈ l, x ∈ I) :
    haddList l ⊆ (I : Set R) := I.toAddSubhypergroup.haddList_subset hl

@[simp] theorem mul_left_mem (I : LeftHyperideal R) (r : R) (ha : a ∈ I) : r * a ∈ I :=
  I.mul_left_mem' r ha

/-- Subtraction and left-absorption constructor for `LeftHyperideal R`. -/
def ofSub (S : Set R) (hne : S.Nonempty)
    (hsub : ∀ ⦃a b : R⦄, a ∈ S → b ∈ S → HyperAdd.hadd a (-b) ⊆ S)
    (hmul : ∀ r ⦃a : R⦄, a ∈ S → r * a ∈ S) : LeftHyperideal R where
  toAddSubhypergroup := AddSubhypergroup.ofSub S hne hsub
  mul_left_mem' r _ ha := hmul r ha

@[simp, grind =] theorem mem_ofSub {S : Set R} {hne hsub hmul} :
    x ∈ ofSub S hne hsub hmul ↔ x ∈ S := Iff.rfl

/-- Complete lattice structure on `LeftHyperideal R`. -/
instance instCompleteLattice : CompleteLattice (LeftHyperideal R) :=
  AddSubhypergroup.mkCompleteLattice LeftHyperideal.toAddSubhypergroup (fun _ ↦ rfl) Iff.rfl
    ⟨⊤, fun _ _ _ ↦ trivial⟩ rfl
    ⟨⊥, fun _ _ ha ↦ by rw [Set.mem_singleton_iff.mp ha, mul_zero]; rfl⟩ rfl
    (fun I₁ I₂ ↦ ⟨I₁.toAddSubhypergroup ⊓ I₂.toAddSubhypergroup,
      fun r _ ha ↦ ⟨I₁.mul_left_mem r ha.1, I₂.mul_left_mem r ha.2⟩⟩) (fun _ _ ↦ rfl)
    (fun I₁ I₂ ↦ ⟨I₁.toAddSubhypergroup ⊔ I₂.toAddSubhypergroup, fun r _ ha ↦ by
      rcases mem_haddSet_iff.mp ha with ⟨x, hx, y, hy, hxy⟩
      have hmem : r * _ ∈ (r * ·) '' HyperAdd.hadd x y := ⟨_, hxy, rfl⟩
      rw [NonUnitalKrasnerHyperring.mul_hadd] at hmem
      exact mem_haddSet_iff.mpr ⟨r * x, I₁.mul_left_mem r hx, r * y, I₂.mul_left_mem r hy, hmem⟩⟩)
    (fun _ _ ↦ rfl)
    (fun 𝒮 ↦ ⟨AddSubhypergroup.iInter₂ 𝒮 LeftHyperideal.toAddSubhypergroup,
      fun r _ ha ↦ Set.mem_iInter₂.mpr fun I hI ↦ I.mul_left_mem r (Set.mem_iInter₂.mp ha I hI)⟩)
    (fun _ ↦ rfl)
    (fun 𝒮 ↦ ⟨AddSubhypergroup.iInter₂ {K : LeftHyperideal R | ∀ I ∈ 𝒮, I ≤ K}
      LeftHyperideal.toAddSubhypergroup,
      fun r _ ha ↦ Set.mem_iInter₂.mpr fun K hK ↦ K.mul_left_mem r (Set.mem_iInter₂.mp ha K hK)⟩)
    (fun _ ↦ rfl)

@[simp] theorem coe_bot : ((⊥ : LeftHyperideal R) : Set R) = {0} := rfl

@[simp, grind =] theorem mem_bot : x ∈ (⊥ : LeftHyperideal R) ↔ x = 0 := Iff.rfl

@[simp] theorem coe_top : ((⊤ : LeftHyperideal R) : Set R) = Set.univ := rfl

@[simp] theorem mem_top (x : R) : x ∈ (⊤ : LeftHyperideal R) := trivial

@[simp] theorem coe_inf (I J : LeftHyperideal R) :
    ((I ⊓ J : LeftHyperideal R) : Set R) = (I : Set R) ∩ J := rfl

@[simp, grind =] theorem mem_inf : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp] theorem coe_sInf (𝒮 : Set (LeftHyperideal R)) :
    ((sInf 𝒮 : LeftHyperideal R) : Set R) = ⋂ I ∈ 𝒮, (I : Set R) := rfl

@[simp] theorem coe_iInf {ι : Sort*} (I : ι → LeftHyperideal R) :
    ((⨅ i, I i : LeftHyperideal R) : Set R) = ⋂ i, (I i : Set R) := by ext y; simp [iInf]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {I : ι → LeftHyperideal R} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

theorem mem_sup_iff : x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, x ∈ HyperAdd.hadd a b := mem_haddSet_iff

/-- Membership in `⨆ i, I i` for left hyperideals is given by finite-list hypersums. -/
theorem mem_iSup_iff {ι : Sort*} {I : ι → LeftHyperideal R} :
    x ∈ ⨆ i, I i ↔ ∃ l : List R, (∀ y ∈ l, ∃ i, y ∈ I i) ∧ x ∈ haddList l := by
  let S : LeftHyperideal R := ⟨AddSubhypergroup.iSupSub (fun i ↦ (I i).toAddSubhypergroup),
    fun r {a} ⟨l, hl, hal⟩ ↦ ⟨l.map (r * ·), fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := hl y hy; exact ⟨i, (I i).mul_left_mem r hi⟩,
      NonUnitalKrasnerHyperring.image_mul_left_haddList r l ▸ ⟨a, hal, rfl⟩⟩⟩
  exact SetLike.ext_iff.mp (AddSubhypergroup.iSup_eq_iSupSub LeftHyperideal.toAddSubhypergroup
    (fun _ ↦ rfl) Iff.rfl I S rfl) x
end LeftHyperideal

namespace RightHyperideal
variable {R : Type*} [NonUnitalKrasnerHyperring R] {I J : RightHyperideal R} {x a b : R}

/-- `SetLike` coercion from `RightHyperideal R` to `Set R`. -/
instance instSetLike : SetLike (RightHyperideal R) R where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr; exact SetLike.coe_injective h

/-- Partial order on `RightHyperideal R` by subset inclusion. -/
instance instPartialOrder : PartialOrder (RightHyperideal R) := PartialOrder.ofSetLike _

@[grind =] theorem mem_carrier : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem mem_toAddSubhypergroup : x ∈ I.toAddSubhypergroup ↔ x ∈ I := Iff.rfl

@[simp] theorem zero_mem (I : RightHyperideal R) : (0 : R) ∈ I := I.toAddSubhypergroup.zero_mem

/-- Right hyperideals are closed under additive negation. -/
theorem neg_mem (I : RightHyperideal R) (ha : a ∈ I) : -a ∈ I := I.toAddSubhypergroup.neg_mem ha

@[simp, grind =] theorem neg_mem_iff : -a ∈ I ↔ a ∈ I := I.toAddSubhypergroup.neg_mem_iff

@[simp] theorem hadd_subset (I : RightHyperideal R) (ha : a ∈ I) (hb : b ∈ I) :
    HyperAdd.hadd a b ⊆ (I : Set R) := I.toAddSubhypergroup.hadd_subset ha hb

@[simp] theorem haddSet_subset (I : RightHyperideal R) {A B : Set R} (hA : A ⊆ I) (hB : B ⊆ I) :
    haddSet A B ⊆ (I : Set R) := I.toAddSubhypergroup.haddSet_subset hA hB

@[simp] theorem haddList_subset (I : RightHyperideal R) {l : List R} (hl : ∀ x ∈ l, x ∈ I) :
    haddList l ⊆ (I : Set R) := I.toAddSubhypergroup.haddList_subset hl

@[simp] theorem mul_right_mem (I : RightHyperideal R) (r : R) (ha : a ∈ I) : a * r ∈ I :=
  I.mul_right_mem' r ha

/-- Subtraction and right-absorption constructor for `RightHyperideal R`. -/
def ofSub (S : Set R) (hne : S.Nonempty)
    (hsub : ∀ ⦃a b : R⦄, a ∈ S → b ∈ S → HyperAdd.hadd a (-b) ⊆ S)
    (hmul : ∀ ⦃a : R⦄ r, a ∈ S → a * r ∈ S) : RightHyperideal R where
  toAddSubhypergroup := AddSubhypergroup.ofSub S hne hsub
  mul_right_mem' r ha := hmul r ha

@[simp, grind =] theorem mem_ofSub {S : Set R} {hne hsub hmul} :
    x ∈ ofSub S hne hsub hmul ↔ x ∈ S := Iff.rfl

/-- Complete lattice structure on `RightHyperideal R`. -/
instance instCompleteLattice : CompleteLattice (RightHyperideal R) :=
  AddSubhypergroup.mkCompleteLattice RightHyperideal.toAddSubhypergroup (fun _ ↦ rfl) Iff.rfl
    ⟨⊤, fun _ _ ↦ trivial⟩ rfl ⟨⊥, fun _ ha ↦ by rw [Set.mem_singleton_iff.mp ha, zero_mul]; rfl⟩
    rfl (fun I₁ I₂ ↦ ⟨I₁.toAddSubhypergroup ⊓ I₂.toAddSubhypergroup,
      fun r ha ↦ ⟨I₁.mul_right_mem r ha.1, I₂.mul_right_mem r ha.2⟩⟩) (fun _ _ ↦ rfl)
    (fun I₁ I₂ ↦ ⟨I₁.toAddSubhypergroup ⊔ I₂.toAddSubhypergroup, fun r ha ↦ by
      rcases mem_haddSet_iff.mp ha with ⟨x, hx, y, hy, hxy⟩
      have hmem : _ * r ∈ (· * r) '' HyperAdd.hadd x y := ⟨_, hxy, rfl⟩
      rw [NonUnitalKrasnerHyperring.hadd_mul] at hmem
      exact mem_haddSet_iff.mpr ⟨x * r, I₁.mul_right_mem r hx, y * r, I₂.mul_right_mem r hy, hmem⟩⟩)
    (fun _ _ ↦ rfl)
    (fun 𝒮 ↦ ⟨AddSubhypergroup.iInter₂ 𝒮 RightHyperideal.toAddSubhypergroup,
      fun r ha ↦ Set.mem_iInter₂.mpr fun I hI ↦ I.mul_right_mem r (Set.mem_iInter₂.mp ha I hI)⟩)
    (fun _ ↦ rfl)
    (fun 𝒮 ↦ ⟨AddSubhypergroup.iInter₂ {K : RightHyperideal R | ∀ I ∈ 𝒮, I ≤ K}
      RightHyperideal.toAddSubhypergroup,
      fun r ha ↦ Set.mem_iInter₂.mpr fun K hK ↦ K.mul_right_mem r (Set.mem_iInter₂.mp ha K hK)⟩)
    (fun _ ↦ rfl)

@[simp] theorem coe_bot : ((⊥ : RightHyperideal R) : Set R) = {0} := rfl

@[simp, grind =] theorem mem_bot : x ∈ (⊥ : RightHyperideal R) ↔ x = 0 := Iff.rfl

@[simp] theorem coe_top : ((⊤ : RightHyperideal R) : Set R) = Set.univ := rfl

@[simp] theorem mem_top (x : R) : x ∈ (⊤ : RightHyperideal R) := trivial

@[simp] theorem coe_inf (I J : RightHyperideal R) :
    ((I ⊓ J : RightHyperideal R) : Set R) = (I : Set R) ∩ J := rfl

@[simp, grind =] theorem mem_inf : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp] theorem coe_sInf (𝒮 : Set (RightHyperideal R)) :
    ((sInf 𝒮 : RightHyperideal R) : Set R) = ⋂ I ∈ 𝒮, (I : Set R) := rfl

@[simp] theorem coe_iInf {ι : Sort*} (I : ι → RightHyperideal R) :
    ((⨅ i, I i : RightHyperideal R) : Set R) = ⋂ i, (I i : Set R) := by ext y; simp [iInf]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {I : ι → RightHyperideal R} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

theorem mem_sup_iff : x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, x ∈ HyperAdd.hadd a b := mem_haddSet_iff

/-- Membership in `⨆ i, I i` for right hyperideals is given by finite-list hypersums. -/
theorem mem_iSup_iff {ι : Sort*} {I : ι → RightHyperideal R} :
    x ∈ ⨆ i, I i ↔ ∃ l : List R, (∀ y ∈ l, ∃ i, y ∈ I i) ∧ x ∈ haddList l := by
  let S : RightHyperideal R := ⟨AddSubhypergroup.iSupSub (fun i ↦ (I i).toAddSubhypergroup),
    fun {a} r ⟨l, hl, hal⟩ ↦ ⟨l.map (· * r), fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := hl y hy; exact ⟨i, (I i).mul_right_mem r hi⟩,
      NonUnitalKrasnerHyperring.image_mul_right_haddList l r ▸ ⟨a, hal, rfl⟩⟩⟩
  exact SetLike.ext_iff.mp (AddSubhypergroup.iSup_eq_iSupSub RightHyperideal.toAddSubhypergroup
    (fun _ ↦ rfl) Iff.rfl I S rfl) x

/-- A right hyperideal is maximal if it is a coatom in `RightHyperideal R`. -/
def IsMaximal (M : RightHyperideal R) : Prop := IsCoatom M

lemma isMaximal_def (M : RightHyperideal R) : M.IsMaximal = IsCoatom M := rfl

@[grind =] theorem isMaximal_iff {M : RightHyperideal R} :
    M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ J : RightHyperideal R, M < J → J = ⊤ := Iff.rfl

section Unital
variable {U : Type*} [KrasnerHyperring U]
/-- Over a unital Krasner hyperring, a right hyperideal equals `⊤` if and only if `1 ∈ I`. -/
theorem eq_top_iff_one_mem {I : RightHyperideal U} : I = ⊤ ↔ (1 : U) ∈ I :=
  ⟨fun h ↦ h ▸ trivial, fun h1 ↦ SetLike.ext fun x ↦
    ⟨fun _ ↦ trivial, fun _ ↦ by simpa only [one_mul] using I.mul_right_mem x h1⟩⟩

/-- Every proper right hyperideal of a unital Krasner hyperring lies in a maximal one. -/
theorem exists_le_isMaximal {I : RightHyperideal U} (hI : I ≠ ⊤) :
    ∃ M : RightHyperideal U, M.IsMaximal ∧ I ≤ M :=
  AddSubhypergroup.exists_le_isCoatom (fun J ↦ (1 : U) ∈ J) (fun _ ↦ eq_top_iff_one_mem)
    (fun c hc hchain _ hJ₀ ↦ ⟨⟨AddSubhypergroup.chainUnion c RightHyperideal.toAddSubhypergroup
        (fun _ hi _ hj ↦ hchain.total hi hj) hJ₀, fun r ha ↦
        let ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp ha
        Set.mem_iUnion₂.mpr ⟨J, hJ, J.mul_right_mem r haJ⟩⟩,
      fun h1 ↦ let ⟨J, hJ, h1J⟩ := Set.mem_iUnion₂.mp h1
        hc J hJ (eq_top_iff_one_mem.mpr h1J),
      fun J hJ _ hx ↦ Set.mem_iUnion₂.mpr ⟨J, hJ, hx⟩⟩) hI
end Unital
end RightHyperideal

/-! ### Section 4: Two-Sided `Hyperideal`s, Products, Morphisms, and Quotients `R ⧸ I` -/

namespace Hyperideal
section NonUnital
variable {R : Type*} [NonUnitalKrasnerHyperring R] {I J : Hyperideal R} {x a b : R}

/-- `SetLike` coercion from `Hyperideal R` to `Set R`. -/
instance instSetLike : SetLike (Hyperideal R) R where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr; exact SetLike.coe_injective h

/-- Partial order on `Hyperideal R` by subset inclusion. -/
instance instPartialOrder : PartialOrder (Hyperideal R) := PartialOrder.ofSetLike _

/-- Forgetful projection from a two-sided hyperideal to its underlying `LeftHyperideal`. -/
def toLeftHyperideal (I : Hyperideal R) : LeftHyperideal R :=
  ⟨I.toAddSubhypergroup, I.mul_left_mem'⟩

/-- Forgetful projection from a two-sided hyperideal to its underlying `RightHyperideal`. -/
def toRightHyperideal (I : Hyperideal R) : RightHyperideal R :=
  ⟨I.toAddSubhypergroup, I.mul_right_mem'⟩

@[grind =] theorem mem_carrier : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem mem_toAddSubhypergroup : x ∈ I.toAddSubhypergroup ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem mem_toLeftHyperideal : x ∈ I.toLeftHyperideal ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem mem_toRightHyperideal : x ∈ I.toRightHyperideal ↔ x ∈ I := Iff.rfl

@[simp] theorem zero_mem (I : Hyperideal R) : (0 : R) ∈ I := I.toAddSubhypergroup.zero_mem

/-- Two-sided hyperideals are closed under additive negation. -/
theorem neg_mem (I : Hyperideal R) (ha : a ∈ I) : -a ∈ I := I.toAddSubhypergroup.neg_mem ha

@[simp, grind =] theorem neg_mem_iff : -a ∈ I ↔ a ∈ I := I.toAddSubhypergroup.neg_mem_iff

@[simp] theorem hadd_subset (I : Hyperideal R) (ha : a ∈ I) (hb : b ∈ I) :
    HyperAdd.hadd a b ⊆ (I : Set R) := I.toAddSubhypergroup.hadd_subset ha hb

@[simp] theorem haddSet_subset (I : Hyperideal R) {A B : Set R} (hA : A ⊆ I) (hB : B ⊆ I) :
    haddSet A B ⊆ (I : Set R) := I.toAddSubhypergroup.haddSet_subset hA hB

@[simp] theorem haddList_subset (I : Hyperideal R) {l : List R} (hl : ∀ x ∈ l, x ∈ I) :
    haddList l ⊆ (I : Set R) := I.toAddSubhypergroup.haddList_subset hl

@[simp] theorem mul_left_mem (I : Hyperideal R) (r : R) (ha : a ∈ I) : r * a ∈ I :=
  I.mul_left_mem' r ha

@[simp] theorem mul_right_mem (I : Hyperideal R) (r : R) (ha : a ∈ I) : a * r ∈ I :=
  I.mul_right_mem' r ha

/-- Subtraction and bilateral-absorption constructor for `Hyperideal R`. -/
def ofSub (S : Set R) (hne : S.Nonempty)
    (hsub : ∀ ⦃a b : R⦄, a ∈ S → b ∈ S → HyperAdd.hadd a (-b) ⊆ S)
    (hmul_left : ∀ r ⦃a : R⦄, a ∈ S → r * a ∈ S)
    (hmul_right : ∀ ⦃a : R⦄ r, a ∈ S → a * r ∈ S) : Hyperideal R where
  toAddSubhypergroup := AddSubhypergroup.ofSub S hne hsub
  mul_left_mem' r _ ha := hmul_left r ha
  mul_right_mem' r ha := hmul_right r ha

@[simp, grind =] theorem mem_ofSub {S : Set R} {hne hsub hml hmr} :
    x ∈ ofSub S hne hsub hml hmr ↔ x ∈ S := Iff.rfl

/-- Complete lattice structure on `Hyperideal R`. -/
instance instCompleteLattice : CompleteLattice (Hyperideal R) :=
  AddSubhypergroup.mkCompleteLattice Hyperideal.toAddSubhypergroup (fun _ ↦ rfl) Iff.rfl
    ⟨⊤, fun _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩ rfl
    ⟨⊥, fun _ _ ha ↦ by rw [Set.mem_singleton_iff.mp ha, mul_zero]; rfl,
      fun _ ha ↦ by rw [Set.mem_singleton_iff.mp ha, zero_mul]; rfl⟩ rfl
    (fun I₁ I₂ ↦ ⟨I₁.toAddSubhypergroup ⊓ I₂.toAddSubhypergroup,
      fun r _ ha ↦ ⟨I₁.mul_left_mem r ha.1, I₂.mul_left_mem r ha.2⟩,
      fun r ha ↦ ⟨I₁.mul_right_mem r ha.1, I₂.mul_right_mem r ha.2⟩⟩) (fun _ _ ↦ rfl)
    (fun I₁ I₂ ↦ ⟨I₁.toAddSubhypergroup ⊔ I₂.toAddSubhypergroup,
      (I₁.toLeftHyperideal ⊔ I₂.toLeftHyperideal).mul_left_mem',
      (I₁.toRightHyperideal ⊔ I₂.toRightHyperideal).mul_right_mem'⟩) (fun _ _ ↦ rfl)
    (fun 𝒮 ↦ ⟨AddSubhypergroup.iInter₂ 𝒮 Hyperideal.toAddSubhypergroup,
      fun r _ ha ↦ Set.mem_iInter₂.mpr fun I hI ↦ I.mul_left_mem r (Set.mem_iInter₂.mp ha I hI),
      fun r ha ↦ Set.mem_iInter₂.mpr fun I hI ↦ I.mul_right_mem r (Set.mem_iInter₂.mp ha I hI)⟩)
    (fun _ ↦ rfl)
    (fun 𝒮 ↦ ⟨AddSubhypergroup.iInter₂ {K : Hyperideal R | ∀ I ∈ 𝒮, I ≤ K}
      Hyperideal.toAddSubhypergroup,
      fun r _ ha ↦ Set.mem_iInter₂.mpr fun K hK ↦ K.mul_left_mem r (Set.mem_iInter₂.mp ha K hK),
      fun r ha ↦ Set.mem_iInter₂.mpr fun K hK ↦ K.mul_right_mem r (Set.mem_iInter₂.mp ha K hK)⟩)
    (fun _ ↦ rfl)

@[simp] theorem coe_bot : ((⊥ : Hyperideal R) : Set R) = {0} := rfl

@[simp, grind =] theorem mem_bot : x ∈ (⊥ : Hyperideal R) ↔ x = 0 := Iff.rfl

@[simp] theorem coe_top : ((⊤ : Hyperideal R) : Set R) = Set.univ := rfl

@[simp] theorem mem_top (x : R) : x ∈ (⊤ : Hyperideal R) := trivial

@[simp] theorem coe_inf (I J : Hyperideal R) :
    ((I ⊓ J : Hyperideal R) : Set R) = (I : Set R) ∩ J := rfl

@[simp, grind =] theorem mem_inf : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp] theorem coe_sInf (𝒮 : Set (Hyperideal R)) :
    ((sInf 𝒮 : Hyperideal R) : Set R) = ⋂ I ∈ 𝒮, (I : Set R) := rfl

@[simp] theorem coe_iInf {ι : Sort*} (I : ι → Hyperideal R) :
    ((⨅ i, I i : Hyperideal R) : Set R) = ⋂ i, (I i : Set R) := by ext y; simp [iInf]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {I : ι → Hyperideal R} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := by rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

theorem mem_sup_iff : x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, x ∈ HyperAdd.hadd a b := mem_haddSet_iff

/-- Membership in `⨆ i, I i` for two-sided hyperideals is given by finite-list hypersums. -/
theorem mem_iSup_iff {ι : Sort*} {I : ι → Hyperideal R} :
    x ∈ ⨆ i, I i ↔ ∃ l : List R, (∀ y ∈ l, ∃ i, y ∈ I i) ∧ x ∈ haddList l := by
  let S : Hyperideal R := ⟨AddSubhypergroup.iSupSub (fun i ↦ (I i).toAddSubhypergroup),
    fun r _ ha ↦ LeftHyperideal.mem_iSup_iff.mp ((⨆ i, (I i).toLeftHyperideal).mul_left_mem r
      (LeftHyperideal.mem_iSup_iff.mpr ha)),
    fun r ha ↦ RightHyperideal.mem_iSup_iff.mp ((⨆ i, (I i).toRightHyperideal).mul_right_mem r
      (RightHyperideal.mem_iSup_iff.mpr ha))⟩
  exact SetLike.ext_iff.mp (AddSubhypergroup.iSup_eq_iSupSub Hyperideal.toAddSubhypergroup
    (fun _ ↦ rfl) Iff.rfl I S rfl) x

/-- Two-sided hyperideal generated by a subset `X ⊆ R`. -/
def span (X : Set R) : Hyperideal R := sInf {I : Hyperideal R | X ⊆ I}

lemma span_def (X : Set R) : span X = sInf {I : Hyperideal R | X ⊆ I} := rfl

theorem mem_span_iff {X : Set R} : x ∈ span X ↔ ∀ I : Hyperideal R, X ⊆ I → x ∈ I := by
  rw [span_def, ← SetLike.mem_coe, coe_sInf]; simp

/-- The generating subset `X` is contained in `Hyperideal.span X`. -/
theorem subset_span {X : Set R} : X ⊆ (span X : Set R) := fun _ hx ↦
  mem_span_iff.mpr fun _ hI ↦ hI hx

/-- `Hyperideal.span X` is the least hyperideal containing `X`. -/
theorem span_le {X : Set R} : span X ≤ I ↔ X ⊆ I :=
  ⟨subset_span.trans, fun h _ hx ↦ mem_span_iff.mp hx I h⟩

/-- `Hyperideal.span` forms a `GaloisInsertion` with the carrier coercion `Hyperideal R → Set R`. -/
def giSpan : GaloisInsertion (span (R := R)) (↑) :=
  ⟨fun X _ ↦ span X, fun _ _ ↦ span_le, fun _ ↦ subset_span, fun _ _ ↦ rfl⟩

/-- Hyperideal product `I * J`, generated by nonempty finite hypersums of pairwise products. -/
instance instMul : Mul (Hyperideal R) where
  mul I J :=
    let mapEq (g : R × R → R × R) (f : R → R) (hfg : ∀ p : R × R, (g p).1 * (g p).2 = f (p.1 * p.2))
        (l : List (R × R)) : (l.map g).map (fun q ↦ q.1 * q.2) = (l.map fun p ↦ p.1 * p.2).map f :=
      by rw [List.map_map, List.map_map]; congr 1; ext p; exact hfg p
    { carrier := {x : R | ∃ l : List (R × R), l ≠ [] ∧
        (∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ J) ∧ x ∈ haddList (l.map fun p ↦ p.1 * p.2)}
      zero_mem' := ⟨[(0, 0)], List.cons_ne_nil _ _,
        fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact ⟨I.zero_mem, J.zero_mem⟩,
        by simp⟩
      hadd_subset' := fun ⟨l₁, hne₁, hl₁, ha⟩ ⟨l₂, _, hl₂, hb⟩ _ hz ↦
        ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hne₁ l₂,
          fun p hp ↦ (List.mem_append.mp hp).elim (hl₁ p) (hl₂ p), by
          rw [List.map_append, Polygroup.haddList_append]
          exact mem_haddSet_iff.mpr ⟨_, ha, _, hb, hz⟩⟩
      neg_mem' := fun ⟨l, hne, hl, ha⟩ ↦
        ⟨l.map fun p ↦ (-p.1, p.2), fun h ↦ hne (List.map_eq_nil_iff.mp h),
          fun _ hq ↦ let ⟨p, hp, hqp⟩ := List.mem_map.mp hq
            hqp ▸ ⟨I.neg_mem (hl p hp).1, (hl p hp).2⟩,
          (mapEq (fun p ↦ (-p.1, p.2)) (- ·) (fun p ↦ neg_mul p.1 p.2) l) ▸
            AddCanonicalHypergroup.image_neg_haddList (H := R) _ ▸ ⟨_, ha, rfl⟩⟩
      mul_left_mem' := fun r a ⟨l, hne, hl, ha⟩ ↦
        ⟨l.map fun p ↦ (r * p.1, p.2), fun h ↦ hne (List.map_eq_nil_iff.mp h),
          fun _ hq ↦ let ⟨p, hp, hqp⟩ := List.mem_map.mp hq
            hqp ▸ ⟨I.mul_left_mem r (hl p hp).1, (hl p hp).2⟩,
          (mapEq (fun p ↦ (r * p.1, p.2)) (r * ·) (fun p ↦ mul_assoc r p.1 p.2) l) ▸
            NonUnitalKrasnerHyperring.image_mul_left_haddList r _ ▸ ⟨a, ha, rfl⟩⟩
      mul_right_mem' := fun {a} r ⟨l, hne, hl, ha⟩ ↦
        ⟨l.map fun p ↦ (p.1, p.2 * r), fun h ↦ hne (List.map_eq_nil_iff.mp h),
          fun _ hq ↦ let ⟨p, hp, hqp⟩ := List.mem_map.mp hq
            hqp ▸ ⟨(hl p hp).1, J.mul_right_mem r (hl p hp).2⟩,
          (mapEq (fun p ↦ (p.1, p.2 * r)) (· * r) (fun p ↦ (mul_assoc p.1 p.2 r).symm) l) ▸
            NonUnitalKrasnerHyperring.image_mul_right_haddList _ r ▸ ⟨a, ha, rfl⟩⟩ }

theorem mem_mul_iff : x ∈ I * J ↔ ∃ l : List (R × R), l ≠ [] ∧
    (∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ J) ∧ x ∈ haddList (l.map fun p ↦ p.1 * p.2) := Iff.rfl

theorem mem_mul_iff_exists_list : x ∈ I * J ↔ ∃ l : List (R × R),
    (∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ J) ∧ x ∈ haddList (l.map fun p ↦ p.1 * p.2) := by
  refine ⟨fun ⟨l, _, hl, hx⟩ ↦ ⟨l, hl, hx⟩, fun ⟨l, hl, hx⟩ ↦ ?_⟩
  cases l with
  | nil => exact (by simpa using hx : x = 0) ▸ (I * J).zero_mem
  | cons p ps => exact ⟨p :: ps, List.cons_ne_nil p ps, hl, hx⟩

/-- Hyperideal product is contained in the left factor: `I * J ≤ I`. -/
theorem mul_le_left : I * J ≤ I := fun _ ⟨_, _, hl, hx⟩ ↦
  I.haddList_subset (fun _ hz ↦ let ⟨p, hp, hpz⟩ := List.mem_map.mp hz
    hpz ▸ I.mul_right_mem p.2 (hl p hp).1) hx

/-- Hyperideal product is contained in the right factor: `I * J ≤ J`. -/
theorem mul_le_right : I * J ≤ J := fun _ ⟨_, _, hl, hx⟩ ↦
  J.haddList_subset (fun _ hz ↦ let ⟨p, hp, hpz⟩ := List.mem_map.mp hz
    hpz ▸ J.mul_left_mem p.1 (hl p hp).2) hx

/-- Hyperideal product is contained in the intersection: `I * J ≤ I ⊓ J`. -/
theorem mul_le_inf : I * J ≤ I ⊓ J := le_inf mul_le_left mul_le_right

/-- Hyperideal multiplication is monotone in both arguments. -/
theorem mul_mono {I₁ I₂ J₁ J₂ : Hyperideal R} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    I₁ * J₁ ≤ I₂ * J₂ := fun _ ⟨l, hne, hl, hx⟩ ↦
  ⟨l, hne, fun p hp ↦ ⟨hI (hl p hp).1, hJ (hl p hp).2⟩, hx⟩

/-- A two-sided hyperideal is maximal if it is a coatom in `Hyperideal R`. -/
def IsMaximal (M : Hyperideal R) : Prop := IsCoatom M

lemma isMaximal_def (M : Hyperideal R) : M.IsMaximal = IsCoatom M := rfl

@[grind =] theorem isMaximal_iff {M : Hyperideal R} :
    M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ J : Hyperideal R, M < J → J = ⊤ := Iff.rfl

/-- A two-sided hyperideal `P` is prime if `P ≠ ⊤` and `I * J ≤ P` implies `I ≤ P` or `J ≤ P`. -/
def IsPrime (P : Hyperideal R) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃I J : Hyperideal R⦄, I * J ≤ P → I ≤ P ∨ J ≤ P

lemma isPrime_def (P : Hyperideal R) :
    P.IsPrime = (P ≠ ⊤ ∧ ∀ ⦃I J : Hyperideal R⦄, I * J ≤ P → I ≤ P ∨ J ≤ P) := rfl

@[grind =] theorem isPrime_iff {P : Hyperideal R} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃I J : Hyperideal R⦄, I * J ≤ P → I ≤ P ∨ J ≤ P := Iff.rfl

/-- A prime hyperideal is proper (`P ≠ ⊤`). -/
theorem IsPrime.ne_top {P : Hyperideal R} (hP : P.IsPrime) : P ≠ ⊤ := hP.1

/-- Prime property on hyperideal products: `I * J ≤ P → I ≤ P ∨ J ≤ P`. -/
theorem IsPrime.or_of_mul_le {P : Hyperideal R} (hP : P.IsPrime) (h : I * J ≤ P) :
    I ≤ P ∨ J ≤ P := hP.2 h

/-- Every prime hyperideal satisfies `I ⊓ J ≤ P → I ≤ P ∨ J ≤ P`. -/
theorem IsPrime.or_of_inf_le {P : Hyperideal R} (hP : P.IsPrime) (h : I ⊓ J ≤ P) :
    I ≤ P ∨ J ≤ P := hP.2 (mul_le_inf.trans h)
end NonUnital

section Morphisms
variable {R S : Type*} [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S]

/-- Pullback (preimage) of a hyperideal along a good Krasner homomorphism `φ : KrasnerHom R S`. -/
def comap (φ : KrasnerHom R S) (J : Hyperideal S) : Hyperideal R where
  carrier := φ ⁻¹' (J : Set S)
  zero_mem' := by change φ 0 ∈ J; rw [φ.map_zero]; exact J.zero_mem
  hadd_subset' {a b} ha hb z hz := by
    change φ z ∈ J
    have hmem : φ z ∈ φ '' HyperAdd.hadd a b := ⟨z, hz, rfl⟩
    rw [φ.image_hadd] at hmem; exact J.hadd_subset ha hb hmem
  neg_mem' {a} ha := by change φ (-a) ∈ J; rw [φ.map_neg]; exact J.neg_mem ha
  mul_left_mem' r {a} ha := by change φ (r * a) ∈ J; rw [φ.map_mul]; exact J.mul_left_mem _ ha
  mul_right_mem' {a} r ha := by change φ (a * r) ∈ J; rw [φ.map_mul]; exact J.mul_right_mem _ ha

@[simp] theorem coe_comap (φ : KrasnerHom R S) (J : Hyperideal S) :
    (comap φ J : Set R) = φ ⁻¹' (J : Set S) := rfl

@[simp, grind =] theorem mem_comap {φ : KrasnerHom R S} {J : Hyperideal S} {x : R} :
    x ∈ comap φ J ↔ φ x ∈ J := Iff.rfl

/-- Kernel hyperideal `ker φ = comap φ ⊥` of `φ : KrasnerHom R S`. -/
def ker (φ : KrasnerHom R S) : Hyperideal R := comap φ ⊥

lemma ker_def (φ : KrasnerHom R S) : ker φ = comap φ ⊥ := rfl

@[simp, grind =] theorem mem_ker {φ : KrasnerHom R S} {x : R} : x ∈ ker φ ↔ φ x = 0 := Iff.rfl

/-- Pushforward hyperideal `map φ I = span (φ '' I)` along `φ : KrasnerHom R S`. -/
def map (φ : KrasnerHom R S) (I : Hyperideal R) : Hyperideal S := span (φ '' (I : Set R))

lemma map_def (φ : KrasnerHom R S) (I : Hyperideal R) : map φ I = span (φ '' (I : Set R)) := rfl

/-- `(map φ, comap φ)` is a Galois connection between `Hyperideal R` and `Hyperideal S`. -/
theorem gc_map_comap (φ : KrasnerHom R S) : GaloisConnection (map φ) (comap φ) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff

/-- When `φ : KrasnerHom R S` is surjective, `(map φ I : Set S) = φ '' I`. -/
theorem coe_map_of_surjective {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    (I : Hyperideal R) : (map φ I : Set S) = φ '' (I : Set R) := by
  let J : Hyperideal S := ⟨⟨φ '' (I : Set R), ⟨0, I.zero_mem, φ.map_zero⟩, by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ z hz
      rw [← φ.image_hadd] at hz; rcases hz with ⟨w, hw, rfl⟩
      exact ⟨w, I.hadd_subset ha hb hw, rfl⟩,
    by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, I.neg_mem ha, φ.map_neg a⟩⟩,
    by rintro s _ ⟨a, ha, rfl⟩; obtain ⟨r, rfl⟩ := hφ s
       exact ⟨r * a, I.mul_left_mem r ha, φ.map_mul r a⟩,
    by rintro _ s ⟨a, ha, rfl⟩; obtain ⟨r, rfl⟩ := hφ s
       exact ⟨a * r, I.mul_right_mem r ha, φ.map_mul a r⟩⟩
  exact Set.Subset.antisymm (span_le.mpr (Set.Subset.refl (J : Set S))) subset_span

theorem mem_map_of_surjective {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    {I : Hyperideal R} {y : S} : y ∈ map φ I ↔ ∃ x ∈ I, φ x = y := by
  rw [← SetLike.mem_coe, coe_map_of_surjective hφ]; rfl

/-- If `φ : KrasnerHom R S` is surjective and `ker φ ≤ I`, then `comap φ (map φ I) = I`. -/
theorem comap_map_of_ker_le {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    {I : Hyperideal R} (hker : ker φ ≤ I) : comap φ (map φ I) = I := by
  refine le_antisymm (fun x hx ↦ ?_) ((gc_map_comap φ).le_u_l I)
  rcases (coe_map_of_surjective hφ I ▸ hx : φ x ∈ φ '' (I : Set R)) with ⟨a, ha, hax⟩
  have h0 : (0 : S) ∈ φ '' HyperAdd.hadd x (-a) := by
    rw [φ.image_hadd, φ.map_neg, ← hax]; exact Polygroup.zero_mem_hadd_neg (φ a)
  rcases h0 with ⟨k, hk, hφk⟩
  exact I.hadd_subset (hker (mem_ker.mpr hφk)) ha
    (by simpa only [neg_neg] using (Polygroup.mem_hadd_rev hk).1)
end Morphisms

section QuotientNonUnital
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- `HasQuotient` instance enabling `R ⧸ I` for `I : Hyperideal R`. -/
instance instHasQuotient : HasQuotient R (Hyperideal R) := ⟨fun I ↦ R ⧸ I.toAddSubhypergroup⟩

/-- Quotient carrier `R ⧸ I` of a Krasner hyperring modulo `I : Hyperideal R`. -/
abbrev Quotient (I : Hyperideal R) : Type _ := R ⧸ I

/-- Additive canonical hypergroup structure on `R ⧸ I`, inherited from `I.toAddSubhypergroup`. -/
instance instAddCanonicalHypergroupQuotient (I : Hyperideal R) :
    AddCanonicalHypergroup (R ⧸ I) :=
  inferInstanceAs (AddCanonicalHypergroup (R ⧸ I.toAddSubhypergroup))

/-- Congruence compatibility of multiplication modulo `I : Hyperideal R`. -/
theorem quotientRel_mul {I : Hyperideal R} {x₁ x₂ y₁ y₂ : R}
    (hx : I.toAddSubhypergroup.quotientRel x₁ x₂)
    (hy : I.toAddSubhypergroup.quotientRel y₁ y₂) :
    I.toAddSubhypergroup.quotientRel (x₁ * y₁) (x₂ * y₂) := by
  rcases mem_haddRight_iff.mp (AddSubhypergroup.quotientRel_iff_mem_haddRight.mp hx) with
    ⟨a, haI, hxa⟩
  rcases mem_haddRight_iff.mp (AddSubhypergroup.quotientRel_iff_mem_haddRight.mp hy) with
    ⟨b, hbI, hyb⟩
  have h₁ : x₁ * y₁ ∈ HyperAdd.hadd (a * y₁) (x₂ * y₁) :=
    NonUnitalKrasnerHyperring.hadd_mul a x₂ y₁ ▸ ⟨x₁, hxa, rfl⟩
  have h₂ : x₂ * y₁ ∈ HyperAdd.hadd (x₂ * b) (x₂ * y₂) :=
    NonUnitalKrasnerHyperring.mul_hadd x₂ b y₂ ▸ ⟨y₁, hyb, rfl⟩
  exact I.toAddSubhypergroup.quotientRel.trans
    (AddSubhypergroup.quotientRel_iff_mem_haddRight.mpr
      (mem_haddRight_iff.mpr ⟨a * y₁, I.mul_right_mem y₁ haI, h₁⟩))
    (AddSubhypergroup.quotientRel_iff_mem_haddRight.mpr
      (mem_haddRight_iff.mpr ⟨x₂ * b, I.mul_left_mem x₂ hbI, h₂⟩))

/-- Quotient multiplication `[x] * [y] = [x * y]` on `R ⧸ I`. -/
instance instMulQuotient (I : Hyperideal R) : Mul (R ⧸ I) where
  mul := _root_.Quotient.map₂ (· * ·) fun _ _ hx _ _ hy ↦ quotientRel_mul hx hy

/-- Canonical surjective good Krasner homomorphism `R → R ⧸ I`. -/
def mkQ (I : Hyperideal R) : KrasnerHom R (R ⧸ I) :=
  ⟨AddSubhypergroup.mkQ I.toAddSubhypergroup, fun _ _ ↦ rfl⟩

/-- Surjectivity of `Hyperideal.mkQ I : KrasnerHom R (R ⧸ I)`. -/
theorem mkQ_surjective (I : Hyperideal R) : Function.Surjective (mkQ I) :=
  AddSubhypergroup.mkQ_surjective I.toAddSubhypergroup

theorem mkQ_eq_iff {I : Hyperideal R} {x y : R} :
    mkQ I x = mkQ I y ↔ x ∈ haddRight (I : Set R) y := AddSubhypergroup.mkQ_eq_iff

@[simp, grind =] theorem mkQ_eq_zero_iff {I : Hyperideal R} {x : R} :
    mkQ I x = 0 ↔ x ∈ I := AddSubhypergroup.mkQ_eq_zero_iff

/-- `NonUnitalKrasnerHyperring` structure on the quotient `R ⧸ I`. -/
instance instNonUnitalKrasnerHyperringQuotient (I : Hyperideal R) :
    NonUnitalKrasnerHyperring (R ⧸ I) where
  mul_assoc := _root_.Quotient.ind₂ fun a b ↦ _root_.Quotient.ind fun c ↦
    congrArg (mkQ I) (mul_assoc a b c)
  zero_mul := _root_.Quotient.ind fun a ↦ congrArg (mkQ I) (zero_mul a)
  mul_zero := _root_.Quotient.ind fun a ↦ congrArg (mkQ I) (mul_zero a)
  mul_hadd := _root_.Quotient.ind₂ fun x y ↦ _root_.Quotient.ind fun z ↦ by
    change (mkQ I x * ·) '' (⇑(mkQ I) '' HyperAdd.hadd y z) =
      ⇑(mkQ I) '' HyperAdd.hadd (x * y) (x * z)
    rw [Set.image_image, ← NonUnitalKrasnerHyperring.mul_hadd, Set.image_image]; rfl
  hadd_mul := _root_.Quotient.ind₂ fun x y ↦ _root_.Quotient.ind fun z ↦ by
    change (· * mkQ I z) '' (⇑(mkQ I) '' HyperAdd.hadd x y) =
      ⇑(mkQ I) '' HyperAdd.hadd (x * z) (y * z)
    rw [Set.image_image, ← NonUnitalKrasnerHyperring.hadd_mul, Set.image_image]; rfl

/-- The kernel of the quotient projection `Hyperideal.mkQ I` is `I`. -/
@[simp, grind =] theorem ker_mkQ (I : Hyperideal R) : ker (mkQ I) = I := by ext x; simp
end QuotientNonUnital

section Unital
variable {R : Type*} [KrasnerHyperring R]
/-- Over a unital Krasner hyperring, a two-sided hyperideal equals `⊤` if and only if `1 ∈ I`. -/
theorem eq_top_iff_one_mem {I : Hyperideal R} : I = ⊤ ↔ (1 : R) ∈ I :=
  ⟨fun h ↦ h ▸ trivial, fun h1 ↦ SetLike.ext fun x ↦
    ⟨fun _ ↦ trivial, fun _ ↦ by simpa only [one_mul] using I.mul_right_mem x h1⟩⟩

/-- Every proper two-sided hyperideal of a unital Krasner hyperring lies in a maximal one. -/
theorem exists_le_isMaximal {I : Hyperideal R} (hI : I ≠ ⊤) :
    ∃ M : Hyperideal R, M.IsMaximal ∧ I ≤ M :=
  AddSubhypergroup.exists_le_isCoatom (fun J ↦ (1 : R) ∈ J) (fun _ ↦ eq_top_iff_one_mem)
    (fun c hc hchain _ hJ₀ ↦ ⟨⟨AddSubhypergroup.chainUnion c Hyperideal.toAddSubhypergroup
        (fun _ hi _ hj ↦ hchain.total hi hj) hJ₀,
      fun r _ ha ↦ let ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp ha
        Set.mem_iUnion₂.mpr ⟨J, hJ, J.mul_left_mem r haJ⟩,
      fun r ha ↦ let ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp ha
        Set.mem_iUnion₂.mpr ⟨J, hJ, J.mul_right_mem r haJ⟩⟩,
      fun h1 ↦ let ⟨J, hJ, h1J⟩ := Set.mem_iUnion₂.mp h1
        hc J hJ (eq_top_iff_one_mem.mpr h1J),
      fun J hJ _ hx ↦ Set.mem_iUnion₂.mpr ⟨J, hJ, hx⟩⟩) hI

/-- Multiplicative identity `[1]` on `R ⧸ I` when `R` is a unital Krasner hyperring. -/
instance instOneQuotient (I : Hyperideal R) : One (R ⧸ I) := ⟨mkQ I 1⟩

/-- Unital `KrasnerHyperring` structure on `R ⧸ I` when `R` is a unital Krasner hyperring. -/
instance instKrasnerHyperringQuotient (I : Hyperideal R) : KrasnerHyperring (R ⧸ I) where
  one_mul := _root_.Quotient.ind fun a ↦ congrArg (mkQ I) (one_mul a)
  mul_one := _root_.Quotient.ind fun a ↦ congrArg (mkQ I) (mul_one a)
  npow n := _root_.Quotient.map (· ^ n) fun _ _ hab ↦ by
    induction n with
    | zero => simpa only [pow_zero] using I.toAddSubhypergroup.quotientRel.refl (1 : R)
    | succ n ih => simpa only [pow_succ] using quotientRel_mul ih hab
  npow_zero := _root_.Quotient.ind fun a ↦ congrArg (mkQ I) (pow_zero a)
  npow_succ n := _root_.Quotient.ind fun a ↦ congrArg (mkQ I) (pow_succ a n)
end Unital

section Comm
variable {R : Type*} [CommKrasnerHyperring R]
/-- `CommKrasnerHyperring` structure on `R ⧸ I` when `R` is a commutative Krasner hyperring. -/
instance instCommKrasnerHyperringQuotient (I : Hyperideal R) : CommKrasnerHyperring (R ⧸ I) where
  mul_comm := _root_.Quotient.ind₂ fun a b ↦ congrArg (mkQ I) (mul_comm a b)
end Comm
end Hyperideal

/-! ### Section 5: Discrete Ideal Order Isomorphisms and Multivalued Non-Vacuity -/

namespace DiscreteHyper
/-- Order isomorphism between left ideals of `R` and left hyperideals of `DiscreteHyper R`. -/
def leftHyperidealOrderIso {R : Type*} [Ring R] : Ideal R ≃o LeftHyperideal (DiscreteHyper R) where
  toFun I := ⟨⟨{x : DiscreteHyper R | x.val ∈ I}, I.zero_mem, fun {a b} ha hb z hz ↦ by
      rcases a with ⟨a⟩; rcases b with ⟨b⟩
      rw [hadd_mk, Set.mem_singleton_iff] at hz; subst hz; exact I.add_mem ha hb,
    fun ha ↦ I.neg_mem ha⟩, fun r _ ha ↦ I.mul_mem_left r.val ha⟩
  invFun J := ⟨⟨⟨{a : R | (⟨a⟩ : DiscreteHyper R) ∈ J},
      fun ha hb ↦ J.hadd_subset ha hb (by simp)⟩, J.zero_mem⟩,
    fun r a ha ↦ by
      change (⟨r * a⟩ : DiscreteHyper R) ∈ J; rw [mk_mul]; exact J.mul_left_mem ⟨r⟩ ha⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h a ha ↦ @h ⟨a⟩ ha, fun h _ hx ↦ h hx⟩

@[simp, grind =] theorem mem_leftHyperidealOrderIso {R : Type*} [Ring R] (I : Ideal R)
    (x : DiscreteHyper R) : x ∈ leftHyperidealOrderIso I ↔ x.val ∈ I := by rfl

/-- Order isomorphism between ideals of a commutative ring `R` and two-sided hyperideals of
`DiscreteHyper R`. -/
def hyperidealOrderIso {R : Type*} [CommRing R] : Ideal R ≃o Hyperideal (DiscreteHyper R) where
  toFun I := ⟨(leftHyperidealOrderIso I).toAddSubhypergroup,
    (leftHyperidealOrderIso I).mul_left_mem', fun r ha ↦ I.mul_mem_right r.val ha⟩
  invFun J := leftHyperidealOrderIso.symm J.toLeftHyperideal
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h a ha ↦ @h ⟨a⟩ ha, fun h _ hx ↦ h hx⟩

@[simp, grind =] theorem mem_hyperidealOrderIso {R : Type*} [CommRing R] (I : Ideal R)
    (x : DiscreteHyper R) : x ∈ hyperidealOrderIso I ↔ x.val ∈ I := by rfl
end DiscreteHyper

/-- Concrete non-vacuity witness: the genuinely multivalued commutative Krasner hyperring
`NatSignHyper` (`1 + 1 = {⟨2⟩, 0}`) admits a nontrivial proper two-sided hyperideal `2ℕ`. -/
theorem exists_multivalued_proper_nontrivial_hyperideal :
    ∃ (R : Type) (hR : CommKrasnerHyperring R)
      (I : @Hyperideal R hR.toNonUnitalKrasnerHyperring),
      (∃ x y : R, (@HyperAdd.hadd R hR.toHyperAdd x y).Nontrivial) ∧ I ≠ ⊥ ∧ I ≠ ⊤ := by
  let evenIdeal : Hyperideal NatSignHyper := ⟨⟨{x : NatSignHyper | 2 ∣ x.val}, dvd_zero 2, by
      rintro ⟨a⟩ ⟨b⟩ (ha : 2 ∣ a) (hb : 2 ∣ b) ⟨z⟩ hz
      rw [NatSignHyper.hadd_mk, Set.mem_insert_iff, Set.mem_singleton_iff,
        NatSignHyper.mk.injEq, NatSignHyper.mk.injEq] at hz
      rcases hz with rfl | rfl
      · exact Nat.dvd_add ha hb
      · change 2 ∣ Nat.dist a b; rw [Nat.dist]; omega,
    fun ha ↦ ha⟩, fun r _ ha ↦ dvd_mul_of_dvd_right ha r.val,
    fun r ha ↦ dvd_mul_of_dvd_left ha r.val⟩
  refine ⟨NatSignHyper, inferInstance, evenIdeal, ⟨1, 1, NatSignHyper.nontrivial_hadd_one_one⟩,
    fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : (⟨2⟩ : NatSignHyper) ∈ evenIdeal := dvd_refl 2
    rw [hbot, Hyperideal.mem_bot] at hmem
    exact absurd (congrArg NatSignHyper.val hmem) (by decide)
  · have h1 : (1 : NatSignHyper) ∈ evenIdeal := htop ▸ trivial
    change 2 ∣ 1 at h1; omega

end
