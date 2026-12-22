/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.DifferentialUniformity

import Mathlib.Algebra.CharP.Two

/-!
# Boomerang Uniformity, BCT–DDT Inequalities, and Power-Map Invariance

Develops the Boomerang Connectivity Table (`Function.boomerangTableCount`), boomerang uniformity
(`Function.boomerangUniformity`), locally-APN functions (`Function.IsLocallyAPN`), parity and
attainment complements for difference distribution tables (`Function.sum_diffTableCount_eq_card`,
`Function.even_diffTableCount`, `Function.even_differentialUniformity`), permutation BCT
characterizations, BCT–DDT inequalities (including CCZ-equivalence transfer to permutations),
APN–boomerang uniformity theorems, and scaling and ring-equivalence invariance for power maps.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Function.boomerangTableCount`: Boomerang Connectivity Table (BCT) entry $\mathcal{B}_f(a, b)$.
* `Function.boomerangUniformity`: boomerang uniformity $\mathcal{B}_f$ over nonzero $(a, b)$.
* `Function.IsLocallyAPN`: predicate characterizing locally almost perfect nonlinear maps over a
  field.

## Main results

* `Function.sum_diffTableCount_eq_card`, `Function.diffTableCount_zero_right_eq_zero_of_injective`,
  `Function.even_diffTableCount`, `Function.exists_diffTableCount_eq_differentialUniformity`,
  `Function.even_differentialUniformity`, `Function.differentialUniformity_le_iff`: DDT row sums,
  characteristic-$2$ parity, attainment, and upper-bound characterization.
* `Function.boomerangTableCount_eq_card_filter`, `Function.boomerangTableCount_eq_card_add`,
  `Function.boomerangTableCount_eq_card_add_charTwo`, `Function.boomerangTableCount_le_card_sq`,
  `Function.le_boomerangUniformity`, `Function.boomerangUniformity_le_iff`,
  `Function.exists_boomerangTableCount_eq_boomerangUniformity`: basic BCT formulas and bounds.
* `Function.boomerangTableCount_eq_card_symm`, `Function.boomerangTableCount_eq_card_symm_add`:
  permutation BCT inverse-map reformulations.
* `Function.diffTableCount_le_boomerangTableCount`,
  `Function.differentialUniformity_le_boomerangUniformity_of_injective`,
  `Function.differentialUniformity_le_boomerangUniformity_of_bijective`,
  `Function.IsCCZEquivOver.differentialUniformity_le_boomerangUniformity_of_bijective`:
  DDT–BCT inequalities and CCZ-equivalence transfer.
* `Function.boomerangTableCount_eq_diffTableCount_of_isAPN`,
  `Function.boomerangTableCount_eq_diffTableCount_of_equiv_of_isAPN`,
  `Function.isAPN_of_bijective_of_boomerangUniformity_eq_two`,
  `Function.boomerangUniformity_le_two_of_isAPN`,
  `Function.boomerangUniformity_eq_two_of_isAPN`: APN–boomerang uniformity characterizations.
* `Function.diffTableCount_pow_eq_one`, `Function.differentialUniformity_pow_le_iff`,
  `Function.boomerangTableCount_pow_eq_one`, `Function.boomerangUniformity_pow_le_iff`,
  `Function.diffTableCount_pow_ringEquiv`, `Function.differentialUniformity_pow_ringEquiv`,
  `Function.boomerangTableCount_pow_ringEquiv`, `Function.boomerangUniformity_pow_ringEquiv`,
  `Function.isLocallyAPN_pow_ringEquiv`: power-map scaling and ring-equivalence invariance.

## References

* C. Cid, T. Huang, T. Peyrin, Y. Sasaki, and L. Song (2018), *Boomerang Connectivity Table: A New
  Cryptanalysis Tool*, Advances in Cryptology -- EUROCRYPT 2018, Lecture Notes in Computer Science,
  Springer, 683--714, `doi:10.1007/978-3-319-78375-8_22`.
* C. Boura, A. Canteaut, J. Jean, and V. Suder (2018), *Two notions of differential equivalence on
  Sboxes*, Designs, Codes and Cryptography 87(2--3), 185--202, `doi:10.1007/s10623-018-0496-z`.
* C. Blondeau, A. Canteaut, and P. Charpin (2010), *Differential properties of power functions*,
  Int. J. Inf. Coding Theory 1(2), 149--170, `doi:10.1504/ijicot.2010.032132`.
* S. Mesnager, C. Tang, and M. Xiong (2020), *On the boomerang uniformity of quadratic
  permutations*, Designs, Codes and Cryptography, `doi:10.1007/s10623-020-00775-2`.
* M. Calderini and I. Villa (2020), *On the boomerang uniformity of some permutation polynomials*,
  Cryptography and Communications, `doi:10.1007/s12095-020-00439-x`.
* Z. Tu, N. Li, X. Zeng, and J. Zhou (2020), *A class of quadrinomial permutations with boomerang
  uniformity four*, IEEE Trans. Inf. Theory, `doi:10.1109/tit.2020.2969578`.
* K. Nyberg (1994), *Differentially uniform mappings for cryptography*, Advances in Cryptology --
  EUROCRYPT '93, Lecture Notes in Computer Science, Springer, 55--64,
  `doi:10.1007/3-540-48285-7_6`.
* C. Carlet, P. Charpin, and V. Zinoviev (1998), *Codes, bent functions and permutations suitable
  for DES-like cryptosystems*, Designs, Codes and Cryptography 15(2), 125--156,
  `doi:10.1023/a:1008344232130`.
* Sartaj Ul Hasan, Mohit Pal, Pantelimon Stanica, *Boomerang uniformity of a class of power
  maps*, arXiv:2105.04284 (2021) (source licensed under CC BY 4.0).

## Tags

boomerang uniformity, boomerang connectivity table, differential uniformity, locally-APN, APN,
power map, finite field
-/

namespace Function

private lemma even_card_of_involutive {α : Type*} (s : Finset α) (g : α → α)
    (hg_mem : ∀ x ∈ s, g x ∈ s) (hg_inv : ∀ x ∈ s, g (g x) = x)
    (hg_ne : ∀ x ∈ s, g x ≠ x) :
    Even s.card := by
  classical
  induction h : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · subst h
      simp
    · have hgx : g x ∈ s := hg_mem x hx
      have hne : g x ≠ x := hg_ne x hx
      let s' : Finset α := (s.erase x).erase (g x)
      have hgx_mem : g x ∈ s.erase x := Finset.mem_erase.2 ⟨hne, hgx⟩
      have hcard : s.card = s'.card + 2 := by
        have h1 : (s.erase x).card = s'.card + 1 := (Finset.card_erase_add_one hgx_mem).symm
        have h2 : s.card = (s.erase x).card + 1 := (Finset.card_erase_add_one hx).symm
        omega
      have hev' : Even s'.card := by
        refine ih s'.card (by omega) s' ?_ ?_ ?_ rfl
        · intro y hy
          have hy_ne_gx : y ≠ g x := (Finset.mem_erase.1 hy).1
          have hy_erase_x := (Finset.mem_erase.1 hy).2
          have hy_ne_x : y ≠ x := (Finset.mem_erase.1 hy_erase_x).1
          have hy_s : y ∈ s := (Finset.mem_erase.1 hy_erase_x).2
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hg_mem y hy_s⟩⟩
          · intro hgy
            exact hy_ne_x ((hg_inv y hy_s).symm.trans ((congr_arg g hgy).trans (hg_inv x hx)))
          · intro hgy
            exact hy_ne_gx ((hg_inv y hy_s).symm.trans (congr_arg g hgy))
        · intro y hy
          exact hg_inv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · intro y hy
          exact hg_ne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      rw [← h, hcard]
      exact hev'.add ⟨1, rfl⟩

private lemma sub_eq_add_comm_of_add_self_eq_zero {H : Type*} [AddCommGroup H]
    (hH : ∀ y : H, y + y = 0) (u v : H) :
    u - v = v + u := by
  have hneg : -v = v := neg_eq_of_add_eq_zero_right (hH v)
  rw [sub_eq_add_neg, hneg, add_comm]

public section

/-! ### 1. Difference Distribution Table Complements -/

section DDTComplements

variable {G H : Type*}

/-- For any fixed input difference `a`, the DDT entries sum over all output differences `b` to
the cardinality of the domain. -/
theorem sum_diffTableCount_eq_card [Add G] [Sub H] [Fintype G] [Fintype H]
    (f : G → H) (a : G) :
    ∑ b : H, diffTableCount f a b = Fintype.card G := by
  classical
  simp_rw [diffTableCount_def, Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun p ↦ p.2.val
      invFun := fun x ↦ ⟨addDeriv f a x, ⟨x, rfl⟩⟩
      left_inv := fun ⟨b, ⟨x, hx⟩⟩ ↦ by
        subst hx
        rfl
      right_inv := fun _ ↦ rfl }

/-- An injective function has zero DDT entry at `(a, 0)` for every nonzero input difference `a`. -/
theorem diffTableCount_zero_right_eq_zero_of_injective [AddLeftCancelMonoid G] [AddGroup H]
    {f : G → H} (hf : Function.Injective f) {a : G} (ha : a ≠ 0) :
    diffTableCount f a 0 = 0 := by
  rw [diffTableCount_def, Nat.card_eq_zero]
  left
  refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
  rw [addDeriv_apply, sub_eq_zero] at hx
  exact ha (add_left_cancel ((hf hx).trans (add_zero x).symm))

/-- Over finite elementary abelian `2`-groups, every DDT entry with nonzero input difference `a`
is even. -/
theorem even_diffTableCount [AddCommGroup G] [Finite G] (hG : ∀ x : G, x + x = 0)
    [AddCommGroup H] (hH : ∀ y : H, y + y = 0) (f : G → H) {a : G} (ha : a ≠ 0) (b : H) :
    Even (diffTableCount f a b) := by
  have : Fintype G := Fintype.ofFinite G
  classical
  rw [diffTableCount_eq_card_filter]
  refine even_card_of_involutive _ (fun x ↦ x + a) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [addDeriv_add_self hG hH]
    exact hx
  · intro x _
    rw [add_assoc, hG a, add_zero]
  · intro x _ hxa
    exact ha (add_left_cancel (hxa.trans (add_zero x).symm))

/-- Over a finite nontrivial domain and nonempty codomain, the differential uniformity is attained
at some pair `(a, b)` with `a ≠ 0`. -/
theorem exists_diffTableCount_eq_differentialUniformity [Add G] [Zero G] [Sub H]
    [Finite G] [Nontrivial G] [Nonempty H] (f : G → H) :
    ∃ a : G, a ≠ 0 ∧ ∃ b : H, diffTableCount f a b = differentialUniformity f := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : G)
  obtain ⟨b₀⟩ := ‹Nonempty H›
  have hne : {k : ℕ | ∃ a ≠ (0 : G), ∃ b : H, diffTableCount f a b = k}.Nonempty :=
    ⟨diffTableCount f a₀ b₀, a₀, ha₀, b₀, rfl⟩
  have hbdd : BddAbove {k : ℕ | ∃ a ≠ (0 : G), ∃ b : H, diffTableCount f a b = k} :=
    ⟨Nat.card G, fun _ ⟨a, _, b, hk⟩ ↦ hk ▸ diffTableCount_le_card f a b⟩
  rw [differentialUniformity_def]
  exact Nat.sSup_mem hne hbdd

/-- Over finite elementary abelian `2`-groups with nontrivial domain, the differential uniformity
is even. -/
theorem even_differentialUniformity [AddCommGroup G] [Finite G] [Nontrivial G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0) (f : G → H) :
    Even (differentialUniformity f) := by
  obtain ⟨a, ha, b, hab⟩ := exists_diffTableCount_eq_differentialUniformity f
  rw [← hab]
  exact even_diffTableCount hG hH f ha b

/-- Upper-bound characterization of `differentialUniformity` over finite domains. -/
theorem differentialUniformity_le_iff [Add G] [Zero G] [Sub H] [Finite G]
    (f : G → H) (k : ℕ) :
    differentialUniformity f ≤ k ↔ ∀ a : G, a ≠ 0 → ∀ b : H, diffTableCount f a b ≤ k :=
  ⟨fun h _ ha b ↦ (le_differentialUniformity f ha b).trans h, differentialUniformity_le⟩

end DDTComplements

/-! ### 2. Boomerang Connectivity Table and Boomerang Uniformity -/

section BCT

variable {G H : Type*}

/-- The Boomerang Connectivity Table (BCT) entry of `f : G → H` at `(a, b)`, counting pairs
`(x, y) ∈ G × G` satisfying `f y - f x = b` and `f (y + a) - f (x + a) = b`. -/
@[expose] noncomputable def boomerangTableCount [Add G] [Sub H] (f : G → H) (a : G) (b : H) : ℕ :=
  Nat.card {p : G × G // f p.2 - f p.1 = b ∧ f (p.2 + a) - f (p.1 + a) = b}

/-- Definitional equation for `Function.boomerangTableCount`. -/
theorem boomerangTableCount_def [Add G] [Sub H] (f : G → H) (a : G) (b : H) :
    boomerangTableCount f a b =
      Nat.card {p : G × G // f p.2 - f p.1 = b ∧ f (p.2 + a) - f (p.1 + a) = b} := by rfl

/-- Finite-set filter formula for `Function.boomerangTableCount`. -/
theorem boomerangTableCount_eq_card_filter [Add G] [Sub H] [Fintype G] [DecidableEq H]
    (f : G → H) (a : G) (b : H) :
    boomerangTableCount f a b =
      (Finset.univ.filter fun p : G × G ↦
        f p.2 - f p.1 = b ∧ f (p.2 + a) - f (p.1 + a) = b).card := by
  rw [boomerangTableCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- In an additive group of exponent `2`, the BCT entry counts pairs `(x, y)` with
`f x + f y = b` and `f (x + a) + f (y + a) = b`. -/
theorem boomerangTableCount_eq_card_add [Add G] [AddCommGroup H] (hH : ∀ y : H, y + y = 0)
    (f : G → H) (a : G) (b : H) :
    boomerangTableCount f a b =
      Nat.card {p : G × G // f p.1 + f p.2 = b ∧ f (p.1 + a) + f (p.2 + a) = b} := by
  rw [boomerangTableCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
  simp only [sub_eq_add_comm_of_add_self_eq_zero hH]

/-- In a ring of characteristic `2`, the BCT entry counts pairs `(x, y)` with
`f x + f y = b` and `f (x + a) + f (y + a) = b`. -/
theorem boomerangTableCount_eq_card_add_charTwo [Add G] [NonAssocRing H] [CharP H 2]
    (f : G → H) (a : G) (b : H) :
    boomerangTableCount f a b =
      Nat.card {p : G × G // f p.1 + f p.2 = b ∧ f (p.1 + a) + f (p.2 + a) = b} :=
  boomerangTableCount_eq_card_add CharTwo.add_self_eq_zero f a b

/-- Every BCT entry on a finite domain is bounded above by `Nat.card (G × G)`. -/
theorem boomerangTableCount_le_card_sq [Add G] [Sub H] [Finite G]
    (f : G → H) (a : G) (b : H) :
    boomerangTableCount f a b ≤ Nat.card (G × G) := by
  rw [boomerangTableCount_def]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- The boomerang uniformity of `f : G → H`: the supremum of `boomerangTableCount f a b` over all
nonzero input and output differences `a ≠ 0` and `b ≠ 0`. -/
@[expose] noncomputable def boomerangUniformity [Add G] [Zero G] [Sub H] [Zero H] (f : G → H) : ℕ :=
  sSup {n : ℕ | ∃ a : G, a ≠ 0 ∧ ∃ b : H, b ≠ 0 ∧ boomerangTableCount f a b = n}

/-- Definitional equation for `Function.boomerangUniformity`. -/
theorem boomerangUniformity_def [Add G] [Zero G] [Sub H] [Zero H] (f : G → H) :
    boomerangUniformity f =
      sSup {n : ℕ | ∃ a : G, a ≠ 0 ∧ ∃ b : H, b ≠ 0 ∧ boomerangTableCount f a b = n} := by rfl

/-- Over a finite domain, every BCT entry with `a ≠ 0` and `b ≠ 0` is at most the boomerang
uniformity. -/
theorem le_boomerangUniformity [Add G] [Zero G] [Sub H] [Zero H] [Finite G]
    (f : G → H) {a : G} {b : H} (ha : a ≠ 0) (hb : b ≠ 0) :
    boomerangTableCount f a b ≤ boomerangUniformity f := by
  rw [boomerangUniformity_def]
  exact le_csSup ⟨Nat.card (G × G), fun _ ⟨a', _, b', _, hn⟩ ↦
    hn ▸ boomerangTableCount_le_card_sq f a' b'⟩ ⟨a, ha, b, hb, rfl⟩

/-- Upper-bound characterization of `Function.boomerangUniformity` over finite domains. -/
theorem boomerangUniformity_le_iff [Add G] [Zero G] [Sub H] [Zero H] [Finite G]
    (f : G → H) (k : ℕ) :
    boomerangUniformity f ≤ k ↔
      ∀ a : G, a ≠ 0 → ∀ b : H, b ≠ 0 → boomerangTableCount f a b ≤ k := by
  constructor
  · intro h a ha b hb
    exact (le_boomerangUniformity f ha hb).trans h
  · intro h
    rw [boomerangUniformity_def]
    exact csSup_le' fun _ ⟨a, ha, b, hb, hn⟩ ↦ hn ▸ h a ha b hb

/-- Over finite nontrivial domain and codomain, the boomerang uniformity is attained at some pair
`(a, b)` with `a ≠ 0` and `b ≠ 0`. -/
theorem exists_boomerangTableCount_eq_boomerangUniformity [Add G] [Zero G] [Sub H] [Zero H]
    [Finite G] [Nontrivial G] [Nontrivial H] (f : G → H) :
    ∃ a : G, a ≠ 0 ∧ ∃ b : H, b ≠ 0 ∧ boomerangTableCount f a b = boomerangUniformity f := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : G)
  obtain ⟨b₀, hb₀⟩ := exists_ne (0 : H)
  have hne : {n : ℕ | ∃ a : G, a ≠ 0 ∧ ∃ b : H, b ≠ 0 ∧
      boomerangTableCount f a b = n}.Nonempty :=
    ⟨boomerangTableCount f a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  have hbdd : BddAbove {n : ℕ | ∃ a : G, a ≠ 0 ∧ ∃ b : H, b ≠ 0 ∧
      boomerangTableCount f a b = n} :=
    ⟨Nat.card (G × G), fun _ ⟨a, _, b, _, hn⟩ ↦ hn ▸ boomerangTableCount_le_card_sq f a b⟩
  rw [boomerangUniformity_def]
  exact Nat.sSup_mem hne hbdd

/-- A function `f : F → F` over a field `F` is locally-APN if `diffTableCount f 1 b ≤ 2` for all
`b ∈ F \ {0, 1}`. -/
@[expose] def IsLocallyAPN {F : Type*} [Field F] (f : F → F) : Prop :=
  ∀ b : F, b ≠ 0 → b ≠ 1 → diffTableCount f 1 b ≤ 2

/-- Definitional equation for `Function.IsLocallyAPN`. -/
theorem isLocallyAPN_def {F : Type*} [Field F] (f : F → F) :
    IsLocallyAPN f = (∀ b : F, b ≠ 0 → b ≠ 1 → diffTableCount f 1 b ≤ 2) := by rfl

/-- Characterization of `Function.IsLocallyAPN`. -/
@[simp, grind =]
theorem isLocallyAPN_iff {F : Type*} [Field F] (f : F → F) :
    IsLocallyAPN f ↔ ∀ b : F, b ≠ 0 → b ≠ 1 → diffTableCount f 1 b ≤ 2 := by
  rw [isLocallyAPN_def]

end BCT

/-! ### 3. Permutation BCT Formula, DDT–BCT Inequalities, and APN–Boomerang Theorems -/

section BCTProperties

variable {G H : Type*}

/-- For a bijection `e : G ≃ H` between additive commutative groups, the BCT entry equals the
number of `x : G` satisfying `e.symm (e (x + a) + b) - e.symm (e x + b) = a`. -/
theorem boomerangTableCount_eq_card_symm [AddCommGroup G] [AddCommGroup H]
    (e : G ≃ H) (a : G) (b : H) :
    boomerangTableCount e a b =
      Nat.card {x : G // e.symm (e (x + a) + b) - e.symm (e x + b) = a} := by
  rw [boomerangTableCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.1, by
        have hy : e.symm (e p.1 + b) = p.2 := by
          apply e.injective
          rw [e.apply_symm_apply, ← hp.1]
          abel
        have hya : e.symm (e (p.1 + a) + b) = p.2 + a := by
          apply e.injective
          rw [e.apply_symm_apply, ← hp.2]
          abel
        rw [hya, hy]
        abel⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨(x, e.symm (e x + b)), ⟨by
        rw [e.apply_symm_apply]
        abel, by
        have hya : e.symm (e x + b) + a = e.symm (e (x + a) + b) :=
          (add_comm _ a).trans (eq_add_of_sub_eq hx).symm
        rw [hya, e.apply_symm_apply]
        abel⟩⟩
      left_inv := fun ⟨p, hp⟩ ↦ by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp only
          apply e.injective
          rw [e.apply_symm_apply, ← hp.1]
          abel
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- For a bijection `e : G ≃ H` with `G` of exponent `2`, the BCT entry equals the number of
`x : G` satisfying `e.symm (e x + b) + e.symm (e (x + a) + b) = a`. -/
theorem boomerangTableCount_eq_card_symm_add [AddCommGroup G] (hG : ∀ x : G, x + x = 0)
    [AddCommGroup H] (e : G ≃ H) (a : G) (b : H) :
    boomerangTableCount e a b =
      Nat.card {x : G // e.symm (e x + b) + e.symm (e (x + a) + b) = a} := by
  rw [boomerangTableCount_eq_card_symm e a b]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [sub_eq_add_comm_of_add_self_eq_zero hG]

private lemma addDeriv_pair_mem_bct [AddCommGroup G] (hG : ∀ x : G, x + x = 0)
    [AddCommGroup H] (hH : ∀ y : H, y + y = 0) {f : G → H} {a x : G} {b : H}
    (hx : addDeriv f a x = b) :
    f x + f (x + a) = b ∧ f (x + a) + f (x + a + a) = b := by
  rw [addDeriv_eq_add hH] at hx
  exact ⟨(add_comm _ _).trans hx, by rwa [add_assoc, hG a, add_zero]⟩

private lemma bct_snd_eq_add_of_isAPN [AddCommGroup G] [Finite G] (hG : ∀ x : G, x + x = 0)
    [AddCommGroup H] (hH : ∀ y : H, y + y = 0) {f : G → H} (hf : IsAPN f)
    {a : G} {b : H} (ha : a ≠ 0) (hb : b ≠ 0) {p : G × G}
    (hp : f p.1 + f p.2 = b ∧ f (p.1 + a) + f (p.2 + a) = b) :
    p.2 = p.1 + a := by
  have : Nontrivial G := hf.1
  have hder : addDeriv f a p.1 = addDeriv f a p.2 := by
    rw [addDeriv_eq_add hH, addDeriv_eq_add hH]
    have hsum : (f (p.1 + a) + f p.1) + (f (p.2 + a) + f p.2) = 0 := by
      calc
        (f (p.1 + a) + f p.1) + (f (p.2 + a) + f p.2)
            = (f (p.1 + a) + f (p.2 + a)) + (f p.1 + f p.2) := by abel
        _ = b + b := by rw [hp.2, hp.1]
        _ = 0 := hH b
    have hneg : -(f (p.2 + a) + f p.2) = f (p.2 + a) + f p.2 :=
      neg_eq_of_add_eq_zero_right (hH _)
    exact (eq_neg_of_add_eq_zero_left hsum).trans hneg
  rcases ((isAPN_iff_addDeriv_eq_iff hG hH).mp hf a ha p.1 p.2).mp hder with hEq | hEq
  · exfalso
    exact hb (hp.1.symm.trans (hEq ▸ hH (f p.1)))
  · exact hEq

/-- Over finite elementary abelian `2`-groups, every DDT entry is bounded above by the
corresponding BCT entry. -/
theorem diffTableCount_le_boomerangTableCount [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0)
    (f : G → H) (a : G) (b : H) :
    diffTableCount f a b ≤ boomerangTableCount f a b := by
  rw [diffTableCount_def, boomerangTableCount_eq_card_add hH]
  let φ : {x : G // addDeriv f a x = b} →
      {p : G × G // f p.1 + f p.2 = b ∧ f (p.1 + a) + f (p.2 + a) = b} :=
    fun ⟨x, hx⟩ ↦ ⟨(x, x + a), addDeriv_pair_mem_bct hG hH hx⟩
  have hinj : Function.Injective φ := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (congrArg (fun q ↦ q.val.1) h)
  exact Nat.card_le_card_of_injective φ hinj

/-- Over finite elementary abelian `2`-groups, the differential uniformity of an injective map is
at most its boomerang uniformity. -/
theorem differentialUniformity_le_boomerangUniformity_of_injective [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0)
    {f : G → H} (hf : Function.Injective f) :
    differentialUniformity f ≤ boomerangUniformity f := by
  refine differentialUniformity_le fun a ha b ↦ ?_
  by_cases hb : b = 0
  · subst hb
    rw [diffTableCount_zero_right_eq_zero_of_injective hf ha]
    exact Nat.zero_le _
  · exact (diffTableCount_le_boomerangTableCount hG hH f a b).trans
      (le_boomerangUniformity f ha hb)

/-- Over finite elementary abelian `2`-groups, the differential uniformity of a bijection is at
most its boomerang uniformity. -/
theorem differentialUniformity_le_boomerangUniformity_of_bijective [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0)
    {f : G → H} (hf : Function.Bijective f) :
    differentialUniformity f ≤ boomerangUniformity f :=
  differentialUniformity_le_boomerangUniformity_of_injective hG hH hf.injective

/-- If `f` is CCZ-equivalent to a bijection `g` between finite elementary abelian `2`-groups, then
`differentialUniformity f ≤ boomerangUniformity g`. -/
theorem IsCCZEquivOver.differentialUniformity_le_boomerangUniformity_of_bijective
    {k : Type*} [Ring k] {G H G' H' : Type*}
    [AddCommGroup G] [Module k G] [Finite G]
    [AddCommGroup H] [Module k H]
    [AddCommGroup G'] [Module k G'] [Finite G']
    (hG' : ∀ x : G', x + x = 0)
    [AddCommGroup H'] [Module k H']
    (hH' : ∀ y : H', y + y = 0)
    {f : G → H} {g : G' → H'}
    (hccz : IsCCZEquivOver k f g) (hg : Function.Bijective g) :
    differentialUniformity f ≤ boomerangUniformity g := by
  rw [hccz.differentialUniformity_eq]
  exact Function.differentialUniformity_le_boomerangUniformity_of_bijective hG' hH' hg

/-- For an APN function between finite elementary abelian `2`-groups, the BCT and DDT entries
coincide at every pair `(a, b)` with `a ≠ 0` and `b ≠ 0`. -/
theorem boomerangTableCount_eq_diffTableCount_of_isAPN [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0)
    {f : G → H} (hf : IsAPN f) {a : G} {b : H} (ha : a ≠ 0) (hb : b ≠ 0) :
    boomerangTableCount f a b = diffTableCount f a b := by
  rw [boomerangTableCount_eq_card_add hH, diffTableCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.1, by
        have hEq := bct_snd_eq_add_of_isAPN hG hH hf ha hb hp
        rw [addDeriv_eq_add hH, ← hEq, add_comm]
        exact hp.1⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨(x, x + a), addDeriv_pair_mem_bct hG hH hx⟩
      left_inv := fun ⟨p, hp⟩ ↦
        Subtype.ext (Prod.ext rfl (bct_snd_eq_add_of_isAPN hG hH hf ha hb hp).symm)
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- For an APN bijection `e : G ≃ H` between finite elementary abelian `2`-groups, the inverse
characterization of the BCT yields equality with the DDT at every nonzero `(a, b)`. -/
theorem boomerangTableCount_eq_diffTableCount_of_equiv_of_isAPN [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0)
    (e : G ≃ H) (he : IsAPN e) {a : G} {b : H} (ha : a ≠ 0) (hb : b ≠ 0) :
    boomerangTableCount e a b = diffTableCount e a b := by
  have : Nontrivial G := he.1
  rw [boomerangTableCount_eq_card_symm_add hG e a b, diffTableCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  constructor
  · intro hx
    set z : G := e.symm (e x + b)
    have hez : e z = e x + b := e.apply_symm_apply _
    have hza : e.symm (e (x + a) + b) = z + a := by
      calc
        e.symm (e (x + a) + b) = (z + z) + e.symm (e (x + a) + b) := by rw [hG z, zero_add]
        _ = z + (z + e.symm (e (x + a) + b)) := by rw [add_assoc]
        _ = z + a := by rw [hx]
    have heza : e (z + a) = e (x + a) + b := by
      rw [← hza, e.apply_symm_apply]
    have hder : addDeriv e a x = addDeriv e a z := by
      rw [addDeriv_eq_add hH, addDeriv_eq_add hH, heza, hez]
      calc
        e (x + a) + e x = e (x + a) + e x + (b + b) := by rw [hH b, add_zero]
        _ = (e (x + a) + b) + (e x + b) := by abel
    rcases ((isAPN_iff_addDeriv_eq_iff hG hH).mp he a ha x z).mp hder with hzx | hzx
    · exfalso
      have hxb : e x = e x + b := hzx ▸ hez
      exact hb (add_left_cancel ((add_zero (e x)).trans hxb)).symm
    · rw [addDeriv_eq_add hH, ← hzx, hez]
      calc
        e x + b + e x = (e x + e x) + b := by abel
        _ = b := by rw [hH (e x), zero_add]
  · intro hx
    rw [addDeriv_eq_add hH] at hx
    have h1 : e x + b = e (x + a) := by
      rw [← hx]
      calc
        e x + (e (x + a) + e x) = (e x + e x) + e (x + a) := by abel
        _ = e (x + a) := by rw [hH (e x), zero_add]
    have h2 : e (x + a) + b = e x := by
      rw [← hx]
      calc
        e (x + a) + (e (x + a) + e x) = (e (x + a) + e (x + a)) + e x := by abel
        _ = e x := by rw [hH (e (x + a)), zero_add]
    rw [h1, h2, e.symm_apply_apply, e.symm_apply_apply]
    calc
      x + a + x = (x + x) + a := by abel
      _ = a := by rw [hG x, zero_add]

/-- A bijection between finite elementary abelian `2`-groups with nontrivial domain and boomerang
uniformity `2` is APN. -/
theorem isAPN_of_bijective_of_boomerangUniformity_eq_two [AddCommGroup G] [Finite G]
    [Nontrivial G] (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0)
    {f : G → H} (hf : Function.Bijective f) (hb : boomerangUniformity f = 2) :
    IsAPN f := by
  rw [isAPN_iff, isDiffUniform_iff]
  refine ⟨inferInstance, le_antisymm ?_ (two_le_differentialUniformity hG hH f)⟩
  rw [← hb]
  exact differentialUniformity_le_boomerangUniformity_of_bijective hG hH hf

/-- Every APN function between finite elementary abelian `2`-groups has boomerang uniformity at
most `2`. -/
theorem boomerangUniformity_le_two_of_isAPN [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0)
    {f : G → H} (hf : IsAPN f) :
    boomerangUniformity f ≤ 2 := by
  rw [boomerangUniformity_le_iff]
  intro a ha b hb
  rw [boomerangTableCount_eq_diffTableCount_of_isAPN hG hH hf ha hb]
  exact (le_differentialUniformity f ha b).trans hf.2.le

/-- Every APN function between finite elementary abelian `2`-groups with `|G| ≥ 4` has boomerang
uniformity equal to `2`. -/
theorem boomerangUniformity_eq_two_of_isAPN [AddCommGroup G] [Finite G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0)
    (hcard : 4 ≤ Nat.card G) {f : G → H} (hf : IsAPN f) :
    boomerangUniformity f = 2 := by
  refine le_antisymm (boomerangUniformity_le_two_of_isAPN hG hH hf) ?_
  have : Nontrivial G := hf.1
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  have h0 : diffTableCount f a 0 ≤ 2 :=
    (isAPN_iff_forall_diffTableCount_le_two hG hH).mp hf a ha 0
  have hex : ∃ x : G, addDeriv f a x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfull : diffTableCount f a 0 = Nat.card G := by
      rw [diffTableCount_def]
      exact Nat.card_congr
        ⟨Subtype.val, fun x ↦ ⟨x, hall x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    omega
  obtain ⟨x, hx⟩ := hex
  set b : H := addDeriv f a x
  have h2 : 2 ≤ diffTableCount f a b := by
    let φ : Bool → {z : G // addDeriv f a z = b} :=
      fun t ↦ if t then ⟨x, rfl⟩ else ⟨x + a, addDeriv_add_self hG hH f a x⟩
    have hinj : Function.Injective φ := fun t₁ t₂ ht ↦ by
      cases t₁ <;> cases t₂ <;> simp only [φ, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      · have hv : x + a = x := congrArg Subtype.val ht
        exact absurd (add_left_cancel (hv.trans (add_zero x).symm)) ha
      · have hv : x = x + a := congrArg Subtype.val ht
        exact absurd (add_left_cancel (hv.symm.trans (add_zero x).symm)) ha
    simpa [Nat.card_eq_fintype_card, diffTableCount_def] using
      Nat.card_le_card_of_injective φ hinj
  calc
    2 ≤ diffTableCount f a b := h2
    _ = boomerangTableCount f a b :=
      (boomerangTableCount_eq_diffTableCount_of_isAPN hG hH hf ha hx).symm
    _ ≤ boomerangUniformity f := le_boomerangUniformity f ha hx

end BCTProperties

/-! ### 4. Power-Map Scaling and Ring-Equivalence Invariance -/

section PowerMapScaling

variable {F K : Type*}

/-- Scaling identity for DDT entries of power maps over a field. -/
theorem diffTableCount_pow_eq_one [Field F] (d : ℕ) {a : F} (ha : a ≠ 0) (b : F) :
    diffTableCount (fun x : F ↦ x ^ d) a b =
      diffTableCount (fun x : F ↦ x ^ d) 1 (b / a ^ d) := by
  simp_rw [diffTableCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x / a, by
        simp only [addDeriv_apply] at hx ⊢
        rw [div_add_one ha, div_pow, div_pow, ← sub_div, hx]⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u * a, by
        simp only [addDeriv_apply] at hu ⊢
        calc
          (u * a + a) ^ d - (u * a) ^ d = ((u + 1) * a) ^ d - (u * a) ^ d := by
            rw [add_mul, one_mul]
          _ = ((u + 1) ^ d - u ^ d) * a ^ d := by rw [mul_pow, mul_pow, sub_mul]
          _ = (b / a ^ d) * a ^ d := by rw [hu]
          _ = b := div_mul_cancel₀ b (pow_ne_zero d ha)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (div_mul_cancel₀ x ha)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (mul_div_cancel_right₀ u ha) }

/-- Upper-bound characterization of the differential uniformity of a power map over a finite
field via `a = 1`. -/
theorem differentialUniformity_pow_le_iff [Field F] [Finite F] (d k : ℕ) :
    differentialUniformity (fun x : F ↦ x ^ d) ≤ k ↔
      ∀ b : F, diffTableCount (fun x : F ↦ x ^ d) 1 b ≤ k := by
  rw [differentialUniformity_le_iff]
  constructor
  · intro h b
    exact h 1 one_ne_zero b
  · intro h a ha b
    rw [diffTableCount_pow_eq_one d ha b]
    exact h (b / a ^ d)

/-- Scaling identity for BCT entries of power maps over a field. -/
theorem boomerangTableCount_pow_eq_one [Field F] (d : ℕ) {a : F} (ha : a ≠ 0) (b : F) :
    boomerangTableCount (fun x : F ↦ x ^ d) a b =
      boomerangTableCount (fun x : F ↦ x ^ d) 1 (b / a ^ d) := by
  simp_rw [boomerangTableCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦ ⟨(p.1 / a, p.2 / a), ⟨by
        rw [div_pow, div_pow, ← sub_div, hp.1], by
        rw [div_add_one ha, div_add_one ha, div_pow, div_pow, ← sub_div, hp.2]⟩⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨(q.1 * a, q.2 * a), ⟨by
        calc
          (q.2 * a) ^ d - (q.1 * a) ^ d = (q.2 ^ d - q.1 ^ d) * a ^ d := by
            rw [mul_pow, mul_pow, sub_mul]
          _ = (b / a ^ d) * a ^ d := by rw [hq.1]
          _ = b := div_mul_cancel₀ b (pow_ne_zero d ha), by
        calc
          (q.2 * a + a) ^ d - (q.1 * a + a) ^ d =
              ((q.2 + 1) * a) ^ d - ((q.1 + 1) * a) ^ d := by simp only [add_mul, one_mul]
          _ = ((q.2 + 1) ^ d - (q.1 + 1) ^ d) * a ^ d := by rw [mul_pow, mul_pow, sub_mul]
          _ = (b / a ^ d) * a ^ d := by rw [hq.2]
          _ = b := div_mul_cancel₀ b (pow_ne_zero d ha)⟩⟩
      left_inv := fun ⟨_, _⟩ ↦
        Subtype.ext (Prod.ext (div_mul_cancel₀ _ ha) (div_mul_cancel₀ _ ha))
      right_inv := fun ⟨_, _⟩ ↦
        Subtype.ext (Prod.ext (mul_div_cancel_right₀ _ ha) (mul_div_cancel_right₀ _ ha)) }

/-- Upper-bound characterization of the boomerang uniformity of a power map over a finite field
via `a = 1`. -/
theorem boomerangUniformity_pow_le_iff [Field F] [Finite F] (d k : ℕ) :
    boomerangUniformity (fun x : F ↦ x ^ d) ≤ k ↔
      ∀ b : F, b ≠ 0 → boomerangTableCount (fun x : F ↦ x ^ d) 1 b ≤ k := by
  rw [boomerangUniformity_le_iff]
  constructor
  · intro h b hb
    exact h 1 one_ne_zero b hb
  · intro h a ha b hb
    rw [boomerangTableCount_pow_eq_one d ha b]
    exact h (b / a ^ d) (div_ne_zero hb (pow_ne_zero d ha))

/-- Ring-equivalence invariance of DDT entries for power maps. -/
theorem diffTableCount_pow_ringEquiv [Ring F] [Ring K] (e : F ≃+* K) (d : ℕ) (a b : F) :
    diffTableCount (fun x : K ↦ x ^ d) (e a) (e b) =
      diffTableCount (fun x : F ↦ x ^ d) a b := by
  simp_rw [diffTableCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
        simp only [addDeriv_apply] at hy ⊢
        apply e.injective
        rw [map_sub, map_pow, map_pow, map_add, e.apply_symm_apply]
        exact hy⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨e x, by
        simp only [addDeriv_apply] at hx ⊢
        rw [← map_add, ← map_pow, ← map_pow, ← map_sub, hx]⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x) }

/-- Ring-equivalence invariance of the differential uniformity of power maps. -/
theorem differentialUniformity_pow_ringEquiv [Ring F] [Ring K] (e : F ≃+* K) (d : ℕ) :
    differentialUniformity (fun x : K ↦ x ^ d) =
      differentialUniformity (fun x : F ↦ x ^ d) := by
  simp_rw [differentialUniformity_def]
  congr 1
  ext k
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    refine ⟨e.symm a, fun h ↦ ha (by simpa using congrArg e h), e.symm b, ?_⟩
    rw [← diffTableCount_pow_ringEquiv e d (e.symm a) (e.symm b),
      e.apply_symm_apply, e.apply_symm_apply]
  · rintro ⟨a, ha, b, rfl⟩
    refine ⟨e a, fun h ↦ ha (e.injective (h.trans (map_zero e).symm)), e b, ?_⟩
    exact diffTableCount_pow_ringEquiv e d a b

/-- Ring-equivalence invariance of BCT entries for power maps. -/
theorem boomerangTableCount_pow_ringEquiv [Ring F] [Ring K] (e : F ≃+* K) (d : ℕ) (a b : F) :
    boomerangTableCount (fun x : K ↦ x ^ d) (e a) (e b) =
      boomerangTableCount (fun x : F ↦ x ^ d) a b := by
  simp_rw [boomerangTableCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨q, hq⟩ ↦ ⟨(e.symm q.1, e.symm q.2), ⟨by
        apply e.injective
        rw [map_sub, map_pow, map_pow, e.apply_symm_apply, e.apply_symm_apply]
        exact hq.1, by
        apply e.injective
        rw [map_sub, map_pow, map_pow, map_add, map_add, e.apply_symm_apply, e.apply_symm_apply]
        exact hq.2⟩⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨(e p.1, e p.2), ⟨by
        rw [← map_pow, ← map_pow, ← map_sub, hp.1], by
        rw [← map_add, ← map_add, ← map_pow, ← map_pow, ← map_sub, hp.2]⟩⟩
      left_inv := fun ⟨_, _⟩ ↦
        Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))
      right_inv := fun ⟨_, _⟩ ↦
        Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)) }

/-- Ring-equivalence invariance of the boomerang uniformity of power maps. -/
theorem boomerangUniformity_pow_ringEquiv [Ring F] [Ring K] (e : F ≃+* K) (d : ℕ) :
    boomerangUniformity (fun x : K ↦ x ^ d) =
      boomerangUniformity (fun x : F ↦ x ^ d) := by
  simp_rw [boomerangUniformity_def]
  congr 1
  ext n
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨e.symm a, fun h ↦ ha (by simpa using congrArg e h),
      e.symm b, fun h ↦ hb (by simpa using congrArg e h), ?_⟩
    rw [← boomerangTableCount_pow_ringEquiv e d (e.symm a) (e.symm b),
      e.apply_symm_apply, e.apply_symm_apply]
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨e a, fun h ↦ ha (e.injective (h.trans (map_zero e).symm)),
      e b, fun h ↦ hb (e.injective (h.trans (map_zero e).symm)), ?_⟩
    exact boomerangTableCount_pow_ringEquiv e d a b

/-- Ring-equivalence invariance of the locally-APN property for power maps. -/
theorem isLocallyAPN_pow_ringEquiv [Field F] [Field K] (e : F ≃+* K) (d : ℕ) :
    IsLocallyAPN (fun x : K ↦ x ^ d) ↔ IsLocallyAPN (fun x : F ↦ x ^ d) := by
  simp only [isLocallyAPN_iff]
  constructor
  · intro h b hb0 hb1
    have h0 : e b ≠ 0 := fun hEq ↦ hb0 (e.injective (hEq.trans (map_zero e).symm))
    have h1 : e b ≠ 1 := fun hEq ↦ hb1 (e.injective (hEq.trans (map_one e).symm))
    rw [← diffTableCount_pow_ringEquiv e d 1 b, map_one]
    exact h (e b) h0 h1
  · intro h b hb0 hb1
    have h0 : e.symm b ≠ 0 := fun hEq ↦ hb0 (by simpa using congrArg e hEq)
    have h1 : e.symm b ≠ 1 := fun hEq ↦ hb1 (by simpa using congrArg e hEq)
    have hEq := diffTableCount_pow_ringEquiv e d 1 (e.symm b)
    rw [map_one, e.apply_symm_apply] at hEq
    rw [hEq]
    exact h (e.symm b) h0 h1

end PowerMapScaling

end

end Function
