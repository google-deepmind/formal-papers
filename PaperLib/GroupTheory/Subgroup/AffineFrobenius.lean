/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Subgroup.FrobeniusSubgroup
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.RepresentationTheory.FrobeniusGroup.Affine

/-!
# Affine Frobenius Groups and Signed-Translation Subgroups

This module establishes under standard Lean axioms the Frobenius-group and Frobenius-kernel
structure of finite one-dimensional affine groups `TauCeti.AffineGroup F` over division rings of
order at least $3$, introduces the signed-translation subgroup
`Subgroup.signedTranslationSubgroup F` ($F \rtimes \{\pm 1\}$), and constructs on
$\mathrm{AGL}_1(\mathbb{F}_9)$ (of order $72$, with elementary abelian kernel $C_3 \times C_3$ of
non-prime order $9$ and cyclic complement $C_8$ of order $8$) an explicit proper order-$18$
subgroup realizing the third branch of Frobenius's subgroup trichotomy theorem.

## Main definitions

- `Subgroup.signedTranslationSubgroup`: the signed-translation subgroup
  $\{x \mapsto \pm x + b \mid b \in F\} \le \mathrm{AGL}_1(F)$, defined as the preimage of
  $\langle -1 \rangle \le F^\times$ under the linear-part projection.

## Main results

- `Group.isFrobeniusGroup_affineGroup`, `Subgroup.isFrobeniusKernel_affineTranslationSubgroup`:
  `TauCeti.AffineGroup F` over a finite division ring with $|F| \ge 3$ is a Frobenius group whose
  translation subgroup is a Frobenius kernel.
- `Subgroup.signedTranslationSubgroup_def`, `Subgroup.mem_signedTranslationSubgroup_iff`,
  `Subgroup.card_signedTranslationSubgroup`,
  `Group.isFrobeniusGroup_signedTranslationSubgroup`,
  `Subgroup.isFrobeniusKernel_subgroupOf_signedTranslationSubgroup`: characterization, order $2 |F|$
  when $(2 : F) \ne 0$, and Frobenius-group/kernel structure of
  `Subgroup.signedTranslationSubgroup`.
- `Group.isFrobeniusGroup_affineGroup_galoisField_three_two`,
  `Group.card_affineGroup_galoisField_three_two`,
  `Subgroup.card_affineTranslationSubgroup_galoisField_three_two`,
  `Subgroup.card_affineLinearSubgroup_galoisField_three_two`,
  `Subgroup.isFrobeniusKernel_affineTranslationSubgroup_galoisField_three_two`,
  `Subgroup.signedTranslationSubgroup_galoisField_three_two_trichotomy_witness`:
  $\mathrm{AGL}_1(\mathbb{F}_9)$ of order $72$ and its proper order-$18$ third-branch trichotomy
  subgroup $\mathbb{F}_9 \rtimes \{\pm 1\}$.

## References

- John D. Dixon and Brian Mortimer, *Permutation Groups*, Graduate Texts in Mathematics, vol. 163,
  Springer, 1996, `doi:10.1007/978-1-4612-0731-3`.
- Helmut Wielandt, *Finite Permutation Groups*, Academic Press, 1964,
  `doi:10.1016/c2013-0-11702-3`, ISBN `978-0-12-749650-4`.
- I. Martin Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics, vol. 92, American
  Mathematical Society, 2008, `doi:10.1090/gsm/092`.
- Daniel Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing, 2007.
- Alan R. Camina, "Some conditions which almost characterize Frobenius groups", *Israel Journal of
  Mathematics* **31** (1978), 153–160, `doi:10.1007/bf02760546`.
* Marius T arn auceanu, *On CLT and non-CLT groups*, arXiv:2403.05774 (2024) (source licensed
  under CC BY 4.0).
-/

public section

/-! ### 1. Finite Affine Groups and Signed-Translation Subgroups -/

namespace Group

open TauCeti

/-- Every finite one-dimensional affine group over a division ring of order at least $3$ is a
Frobenius group (`Group.IsFrobeniusGroup`). -/
theorem isFrobeniusGroup_affineGroup (F : Type*) [DivisionRing F] [Finite F]
    (hF : 3 ≤ Nat.card F) :
    IsFrobeniusGroup (AffineGroup F) :=
  (isFrobeniusGroup_iff _).mpr
    ⟨inferInstance, affineLinearSubgroup F, isFrobeniusComplement_affineLinearSubgroup F hF⟩

end Group

namespace Subgroup

open TauCeti

/-- The translation subgroup of a finite one-dimensional affine group over a division ring of
order at least $3$ is a Frobenius kernel (`Subgroup.IsFrobeniusKernel`). -/
theorem isFrobeniusKernel_affineTranslationSubgroup (F : Type*) [DivisionRing F] [Finite F]
    (hF : 3 ≤ Nat.card F) :
    (affineTranslationSubgroup F).IsFrobeniusKernel :=
  isFrobeniusKernel_iff.mpr
    ⟨affineLinearSubgroup F, isFrobeniusComplement_affineLinearSubgroup F hF,
      frobeniusKernelSubgroup_affineLinearSubgroup F⟩

/-- The signed-translation subgroup $\{x \mapsto \pm x + b \mid b \in F\}$ of
`TauCeti.AffineGroup F`, obtained as the preimage of $\langle -1 \rangle \le F^\times$ under the
linear-part projection. -/
def signedTranslationSubgroup (F : Type*) [Ring F] : Subgroup (AffineGroup F) :=
  (Subgroup.zpowers (-1 : Fˣ)).comap SemidirectProduct.rightHom

/-- Definitional expansion of `Subgroup.signedTranslationSubgroup`. -/
theorem signedTranslationSubgroup_def (F : Type*) [Ring F] :
    signedTranslationSubgroup F =
      (Subgroup.zpowers (-1 : Fˣ)).comap SemidirectProduct.rightHom := by
  rfl

/-- An element of `TauCeti.AffineGroup F` lies in `Subgroup.signedTranslationSubgroup F` if and
only if its linear coordinate is $1$ or $-1$. -/
@[simp, grind =]
theorem mem_signedTranslationSubgroup_iff {F : Type*} [Ring F] (g : AffineGroup F) :
    g ∈ signedTranslationSubgroup F ↔ g.right = 1 ∨ g.right = -1 := by
  rw [signedTranslationSubgroup_def, Subgroup.mem_comap, SemidirectProduct.rightHom_eq_right,
    Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hsq : (-1 : Fˣ) ^ (2 : ℤ) = 1 := Units.ext (by simp)
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rw [← hk, hm, ← two_mul, zpow_mul, hsq, one_zpow]
    · right
      rw [← hk, hm, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
  · rintro (h | h)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩

private lemma inl_mem_signedTranslationSubgroup (F : Type*) [Ring F] (b : Multiplicative F) :
    (SemidirectProduct.inl b : AffineGroup F) ∈ signedTranslationSubgroup F :=
  (mem_signedTranslationSubgroup_iff _).mpr (Or.inl (SemidirectProduct.right_inl _))

private lemma inr_neg_one_mem_signedTranslationSubgroup (F : Type*) [Ring F] :
    (SemidirectProduct.inr (-1 : Fˣ) : AffineGroup F) ∈ signedTranslationSubgroup F :=
  (mem_signedTranslationSubgroup_iff _).mpr (Or.inr (SemidirectProduct.right_inr _))

private lemma isComplement'_subgroupOf_signedTranslation (F : Type*) [Ring F] :
    ((affineTranslationSubgroup F).subgroupOf (signedTranslationSubgroup F)).IsComplement'
      ((affineLinearSubgroup F).subgroupOf (signedTranslationSubgroup F)) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · refine Subgroup.disjoint_def.mpr fun {x} hxN hxH ↦ Subtype.ext ?_
    exact Subgroup.disjoint_def.mp
      (isComplement'_affineTranslationSubgroup_affineLinearSubgroup F).disjoint hxN hxH
  · apply Set.eq_univ_iff_forall.mpr
    intro g
    rw [Set.mem_mul]
    have hr : SemidirectProduct.inr g.val.right ∈ signedTranslationSubgroup F :=
      (mem_signedTranslationSubgroup_iff g.val).mpr
        ((mem_signedTranslationSubgroup_iff g.val).mp g.property)
    refine ⟨⟨SemidirectProduct.inl g.val.left, inl_mem_signedTranslationSubgroup F g.val.left⟩, ?_,
      ⟨SemidirectProduct.inr g.val.right, hr⟩, ?_,
      Subtype.ext (SemidirectProduct.inl_left_mul_inr_right g.val)⟩
    · change SemidirectProduct.inl g.val.left ∈ affineTranslationSubgroup F
      rw [mem_affineTranslationSubgroup_iff]
      exact SemidirectProduct.right_inl _
    · change SemidirectProduct.inr g.val.right ∈ affineLinearSubgroup F
      rw [mem_affineLinearSubgroup_iff]
      simp

private lemma neg_one_ne_one_units {F : Type*} [Ring F] (h2 : (2 : F) ≠ 0) :
    (-1 : Fˣ) ≠ 1 := fun h1 ↦ h2 <| by
  have heq : (-1 : F) = 1 := congrArg Units.val h1
  calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
    _ = (-1 : F) + 1 := congrArg (· + 1) heq.symm
    _ = 0 := neg_add_cancel 1

/-- When $(2 : F) \ne 0$, the signed-translation subgroup of `TauCeti.AffineGroup F` has order
$2 \cdot |F|$. -/
theorem card_signedTranslationSubgroup (F : Type*) [Ring F] (h2 : (2 : F) ≠ 0) :
    Nat.card (signedTranslationSubgroup F) = 2 * Nat.card F := by
  let K := signedTranslationSubgroup F
  let NK := (affineTranslationSubgroup F).subgroupOf K
  let HK := (affineLinearSubgroup F).subgroupOf K
  have hle : affineTranslationSubgroup F ≤ K := fun g hg ↦
    (mem_signedTranslationSubgroup_iff g).mpr (Or.inl ((mem_affineTranslationSubgroup_iff g).mp hg))
  have hNK_card : Nat.card NK = Nat.card F :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans
      (card_affineTranslationSubgroup F)
  let sneg : K := ⟨SemidirectProduct.inr (-1 : Fˣ), inr_neg_one_mem_signedTranslationSubgroup F⟩
  have hsneg_ne : (1 : K) ≠ sneg := fun h1 ↦ neg_one_ne_one_units h2 <| by
    have hval := congrArg (fun x : K ↦ x.val.right) h1
    simpa [sneg] using hval.symm
  have hHK_set : (HK : Set K) = {1, sneg} := by
    ext ⟨x, hxK⟩
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      Subgroup.coe_one]
    change x ∈ affineLinearSubgroup F ↔ x = 1 ∨ x = SemidirectProduct.inr (-1 : Fˣ)
    rw [mem_affineLinearSubgroup_iff]
    constructor
    · intro hx
      rcases (mem_signedTranslationSubgroup_iff x).mp hxK with hr | hr
      · exact Or.inl (SemidirectProduct.ext (Multiplicative.ext hx) hr)
      · exact Or.inr (SemidirectProduct.ext (Multiplicative.ext hx) hr)
    · rintro (rfl | rfl) <;> simp
  have hHK_card : Nat.card HK = 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hHK_set, Set.ncard_pair hsneg_ne]
  rw [← (isComplement'_subgroupOf_signedTranslation F).card_mul_card, hNK_card, hHK_card, mul_comm]

private lemma isFrobeniusComplement_subgroupOf_signedTranslation (F : Type*) [DivisionRing F]
    (h2 : (2 : F) ≠ 0) :
    IsFrobeniusComplement
      ((affineLinearSubgroup F).subgroupOf (signedTranslationSubgroup F)) := by
  let K := signedTranslationSubgroup F
  let NK := (affineTranslationSubgroup F).subgroupOf K
  let HK := (affineLinearSubgroup F).subgroupOf K
  let _ : NK.Normal := inferInstance
  have hcomp : NK.IsComplement' HK := isComplement'_subgroupOf_signedTranslation F
  have hbot : HK ≠ ⊥ := fun h0 ↦ neg_one_ne_one_units h2 <| by
    have hmem : (⟨SemidirectProduct.inr (-1 : Fˣ),
        inr_neg_one_mem_signedTranslationSubgroup F⟩ : K) ∈ HK := by
      change SemidirectProduct.inr (-1 : Fˣ) ∈ affineLinearSubgroup F
      rw [mem_affineLinearSubgroup_iff]
      simp
    have h1 := Subgroup.mem_bot.mp (h0 ▸ hmem)
    simpa using congrArg (fun x : K ↦ x.val.right) h1
  have htop : HK ≠ ⊤ := fun ht ↦ by
    have hmem : (⟨SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)),
        inl_mem_signedTranslationSubgroup F (Multiplicative.ofAdd (1 : F))⟩ : K) ∈ HK :=
      ht ▸ Subgroup.mem_top _
    change SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)) ∈ affineLinearSubgroup F at hmem
    rw [mem_affineLinearSubgroup_iff] at hmem
    simp at hmem
  refine isFrobeniusComplement_of_sup_eq_top_of_fixedPointFree hcomp.sup_eq_top hbot htop ?_
  intro h hh1 n hn
  have hh_ne : (⟨(h : K).val, h.property⟩ : affineLinearSubgroup F) ≠ 1 := fun h1 ↦
    hh1 (Subtype.ext (Subtype.ext (congrArg
      (fun z : affineLinearSubgroup F ↦ (z : AffineGroup F)) h1)))
  have hfix :
      MulAut.conjNormal ((⟨(h : K).val, h.property⟩ : affineLinearSubgroup F) : AffineGroup F)
        (⟨(n : K).val, n.property⟩ : affineTranslationSubgroup F) =
      ⟨(n : K).val, n.property⟩ := by
    apply Subtype.ext
    have hconj := (MulAut.conjNormal_apply (h : K) n).symm.trans
      (congrArg (fun z : NK ↦ (z : K)) hn)
    exact congrArg (fun z : K ↦ (z : AffineGroup F)) hconj
  have hn1 := fixedPointFree_conjNormal_affineTranslationSubgroup
    ⟨(h : K).val, h.property⟩ hh_ne ⟨(n : K).val, n.property⟩ hfix
  exact Subtype.ext (Subtype.ext (congrArg (fun z : affineTranslationSubgroup F ↦
    (z : AffineGroup F)) hn1))

/-- When $F$ is a finite division ring with $(2 : F) \ne 0$, the translation subgroup restricted to
`Subgroup.signedTranslationSubgroup F` is a Frobenius kernel of that subgroup. -/
theorem isFrobeniusKernel_subgroupOf_signedTranslationSubgroup (F : Type*) [DivisionRing F]
    [Finite F] (h2 : (2 : F) ≠ 0) :
    ((affineTranslationSubgroup F).subgroupOf (signedTranslationSubgroup F)).IsFrobeniusKernel :=
  isFrobeniusKernel_iff.mpr ⟨_, isFrobeniusComplement_subgroupOf_signedTranslation F h2,
    frobeniusKernelSubgroup_eq_of_isComplement' _
      (isComplement'_subgroupOf_signedTranslation F)⟩

end Subgroup

namespace Group

open TauCeti

/-- When $F$ is a finite division ring with $(2 : F) \ne 0$, the signed-translation subgroup
`Subgroup.signedTranslationSubgroup F` is a Frobenius group. -/
theorem isFrobeniusGroup_signedTranslationSubgroup (F : Type*) [DivisionRing F] [Finite F]
    (h2 : (2 : F) ≠ 0) :
    IsFrobeniusGroup (Subgroup.signedTranslationSubgroup F) :=
  (isFrobeniusGroup_iff _).mpr
    ⟨inferInstance, _, Subgroup.isFrobeniusComplement_subgroupOf_signedTranslation F h2⟩

end Group

/-! ### 2. Concrete Order-72 and Order-18 Witnesses over $\mathbb{F}_9$ -/

section GaloisFieldThreeTwo

namespace Subgroup

open TauCeti

local instance instFactPrimeThreeFrob : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma two_ne_zero_galoisField_three_two : (2 : GaloisField 3 2) ≠ 0 := by
  have h2 : ((2 : ℕ) : GaloisField 3 2) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (GaloisField 3 2) 3 2]
    decide
  simpa using h2

private lemma card_galoisField_three_two : Nat.card (GaloisField 3 2) = 9 := by
  rw [GaloisField.card 3 2 (by decide)]
  norm_num

/-- The Frobenius kernel of `TauCeti.AffineGroup (GaloisField 3 2)` has order $9$. -/
theorem card_affineTranslationSubgroup_galoisField_three_two :
    Nat.card (affineTranslationSubgroup (GaloisField 3 2)) = 9 := by
  rw [card_affineTranslationSubgroup, card_galoisField_three_two]

/-- The linear Frobenius complement of `TauCeti.AffineGroup (GaloisField 3 2)` has order $8$. -/
theorem card_affineLinearSubgroup_galoisField_three_two :
    Nat.card (affineLinearSubgroup (GaloisField 3 2)) = 8 := by
  rw [card_affineLinearSubgroup, card_galoisField_three_two]

/-- The translation subgroup of `TauCeti.AffineGroup (GaloisField 3 2)` is a Frobenius kernel. -/
theorem isFrobeniusKernel_affineTranslationSubgroup_galoisField_three_two :
    (affineTranslationSubgroup (GaloisField 3 2)).IsFrobeniusKernel :=
  isFrobeniusKernel_affineTranslationSubgroup (GaloisField 3 2)
    (by rw [card_galoisField_three_two]; decide)

end Subgroup

namespace Group

open TauCeti
attribute [local instance] Subgroup.instFactPrimeThreeFrob

/-- Concrete non-abelian Frobenius group witness with non-prime-order kernel:
`TauCeti.AffineGroup (GaloisField 3 2)` (of order $72$, with elementary abelian kernel
$C_3 \times C_3$ of order $9$ and cyclic complement $C_8$ of order $8$) is a Frobenius group. -/
theorem isFrobeniusGroup_affineGroup_galoisField_three_two :
    IsFrobeniusGroup (AffineGroup (GaloisField 3 2)) :=
  isFrobeniusGroup_affineGroup (GaloisField 3 2)
    (by rw [Subgroup.card_galoisField_three_two]; decide)

/-- The affine group over `GaloisField 3 2` has order $72$. -/
theorem card_affineGroup_galoisField_three_two :
    Nat.card (AffineGroup (GaloisField 3 2)) = 72 := by
  rw [card_affineGroup, Subgroup.card_galoisField_three_two]

end Group

namespace Subgroup

open TauCeti
attribute [local instance] instFactPrimeThreeFrob

/-- Concrete third-branch trichotomy witness inside `TauCeti.AffineGroup (GaloisField 3 2)`: the
signed-translation subgroup $K = \mathbb{F}_9 \rtimes \{\pm 1\}$ is a proper subgroup of order $18$
(inside order $72$), neither contained in the order-$9$ kernel $N$ nor disjoint from $N$, and is
itself a Frobenius group with Frobenius kernel $N \cap K$. -/
theorem signedTranslationSubgroup_galoisField_three_two_trichotomy_witness :
    let K := signedTranslationSubgroup (GaloisField 3 2)
    let N := affineTranslationSubgroup (GaloisField 3 2)
    K ≠ ⊤ ∧ Nat.card K = 18 ∧ ¬ K ≤ N ∧ ¬ Disjoint K N ∧
      (N.subgroupOf K).IsFrobeniusKernel ∧ Group.IsFrobeniusGroup K := by
  intro K N
  have hcardK : Nat.card K = 18 := by
    rw [card_signedTranslationSubgroup (GaloisField 3 2) two_ne_zero_galoisField_three_two,
      card_galoisField_three_two]
  have hne_top : K ≠ ⊤ := fun htop ↦ by
    have h72 : Nat.card K = 72 := by
      rw [htop, Subgroup.card_top, Group.card_affineGroup_galoisField_three_two]
    omega
  have hnot_le : ¬ K ≤ N := fun hle ↦ neg_one_ne_one_units two_ne_zero_galoisField_three_two <| by
    have hN_mem := hle (inr_neg_one_mem_signedTranslationSubgroup (GaloisField 3 2))
    rw [mem_affineTranslationSubgroup_iff] at hN_mem
    simpa using hN_mem
  have hnot_disj : ¬ Disjoint K N := fun hdisj ↦ by
    have hinl_mem_N : SemidirectProduct.inl (Multiplicative.ofAdd (1 : GaloisField 3 2)) ∈ N :=
      (mem_affineTranslationSubgroup_iff _).mpr (SemidirectProduct.right_inl _)
    have h1 := Subgroup.disjoint_def.mp hdisj
      (inl_mem_signedTranslationSubgroup (GaloisField 3 2) (Multiplicative.ofAdd 1)) hinl_mem_N
    have h01 := congrArg (fun x : AffineGroup (GaloisField 3 2) ↦ x.left.toAdd) h1
    simp at h01
  exact ⟨hne_top, hcardK, hnot_le, hnot_disj,
    isFrobeniusKernel_subgroupOf_signedTranslationSubgroup (GaloisField 3 2)
      two_ne_zero_galoisField_three_two,
    Group.isFrobeniusGroup_signedTranslationSubgroup (GaloisField 3 2)
      two_ne_zero_galoisField_three_two⟩

end Subgroup

end GaloisFieldThreeTwo
