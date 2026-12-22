module

public import PaperLib.GroupTheory.BoundedConjugacy.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Commutator.CommutingProbability
import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Schreier

/-!
# Commuting-Subgroup Doubling, Dietzmann's Lemma, B. H. Neumann's Theorem, and Wiegold's 2-BFC

This module proves B. H. Neumann's characterization of BFC groups as precisely the groups with
finite derived subgroup, Wiegold's sharp structural and cardinality bounds for $2$-BFC groups,
and the supporting conjugacy-doubling and word-reduction infrastructure:

1. **Commuting-subgroup conjugacy growth and bounded centralizer chain**: conjugating a product
   $h c$ ($h \in H$, $c \in C_G(H)$) by $u v$ ($u \in H$, $v \in C_G(H)$) splits coordinatewise,
   forcing any non-commuting pair $c, v \in C_G(H)$ with $[c, v] \notin [H, H]$ to at least double
   conjugacy class size when adjoining $c, v$ to $H$. Iterating at most $\lfloor \log_2 n \rfloor$
   times in an $n$-BFC group yields a finitely generated subgroup $H \le G$ with
   $\mathrm{rank}(H) \le 2 \lfloor \log_2 n \rfloor$ and $[C_G(H), C_G(H)] \le [H, H]$.
2. **Dietzmann's lemma**: a finite subset $S \subseteq G$ closed under conjugation and inversion
   whose elements have order bounded by $M$ generates a finite subgroup $\langle S \rangle$ in
   which every element is a product of at most $(M - 1)|S|$ elements of $S$. Central transfer and
   Schur's finite-commutator-set and finite-central-quotient theorems are imported from
   `PaperLib.GroupTheory.QuotientGroup.CentralQuotient` and `Mathlib.GroupTheory.Schreier`.
3. **B. H. Neumann's theorem**: a group $G$ is BFC if and only if $[G, G]$ is finite, and whenever
   $[G, G]$ is finite, $G$ is $|[G, G]|$-BFC with $\mathrm{bfc}(G) \le |[G, G]|$.
4. **Wiegold's $2$-BFC theorem**: every $2$-BFC group satisfies $[G, G] \le Z(G)$, is nilpotent of
   class at most $2$, and satisfies $|[G, G]| \le 2$, with both bounds attained on
   `DihedralGroup 4` (reusing `DihedralGroup.card_commutator_four` from
   `PaperLib.GroupTheory.Commutator.CommutingProbability`).
5. **Infinite-dihedral sharpness witness**: the infinite dihedral group `DihedralGroup 0` has an
   infinite conjugacy class at `sr 0`, is not BFC, and has infinite derived subgroup.

## Main declarations

- **Commuting-subgroup doubling and centralizer chain**:
  `Subgroup.conj_mul_conj_eq_of_mem_centralizer`,
  `Subgroup.injOn_prod_conj_mul_of_mem_centralizer`,
  `Subgroup.two_mul_ncard_conjClass_le_sup_closure`,
  `Group.IsNBFC.two_mul_ncard_conjClass_le_sup_closure`,
  `Group.IsNBFC.exists_fg_rank_le_and_commutator_centralizer_le`.
- **Dietzmann's lemma**:
  `Subgroup.exists_list_prod_length_le_of_conj_inv_of_orderOf_le`,
  `Subgroup.finite_closure_of_conj_inv_of_orderOf_le`.
- **B. H. Neumann's theorem**:
  `Group.IsNBFC.finite_commutator`, `Group.IsBFC.finite_commutator`,
  `Group.isNBFC_card_commutator`, `Group.bfcNumber_le_card_commutator`,
  `Group.isBFC_iff_finite_commutator`.
- **Wiegold's $2$-BFC theorem**:
  `Group.IsNBFC.commutator_le_center_of_two`, `Group.IsNBFC.isNilpotent_of_two`,
  `Group.IsNBFC.nilpotencyClass_le_two_of_two`, `Group.IsNBFC.ncard_commutator_le_two_of_two`,
  `DihedralGroup.bfcNumber_four`.
- **Infinite-dihedral sharpness witness**:
  `DihedralGroup.infinite_conjClass_sr_zero`, `DihedralGroup.not_isBFC_zero`,
  `DihedralGroup.infinite_commutator_zero`.

## References

* Ilya Gorshkov, *On the order of a finite group with trivial centre and bounded conjugacy
  classes*, arXiv:2609.31387 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement Pointwise

/-! ### 1. Commuting-Subgroup Conjugacy Growth and Bounded Centralizer Chain -/

namespace Subgroup

section CommutingConjugacy

variable {G : Type*} [Group G]

/-- Conjugating a product `h * c` (with `h ∈ H` and `c ∈ centralizer (H : Set G)`) by `u * v`
(with `u ∈ H` and `v ∈ centralizer (H : Set G)`) factors as `(u * h * u⁻¹) * (v * c * v⁻¹)`. -/
theorem conj_mul_conj_eq_of_mem_centralizer {H : Subgroup G} {h u c v : G}
    (hh : h ∈ H) (hc : c ∈ centralizer (H : Set G)) (hu : u ∈ H)
    (hv : v ∈ centralizer (H : Set G)) :
    (u * v) * (h * c) * (u * v)⁻¹ = (u * h * u⁻¹) * (v * c * v⁻¹) := by
  have hvh : v * h = h * v := (mem_centralizer_iff.mp hv h hh).symm
  have hvc : v * c * v⁻¹ ∈ centralizer (H : Set G) := mul_mem (mul_mem hv hc) (inv_mem hv)
  have huvc : u⁻¹ * (v * c * v⁻¹) = (v * c * v⁻¹) * u⁻¹ :=
    mem_centralizer_iff.mp hvc u⁻¹ (inv_mem hu)
  calc
    (u * v) * (h * c) * (u * v)⁻¹
        = u * (v * h) * (c * v⁻¹) * u⁻¹ := by group
    _ = u * (h * v) * (c * v⁻¹) * u⁻¹ := by rw [hvh]
    _ = (u * h) * ((v * c * v⁻¹) * u⁻¹) := by group
    _ = (u * h) * (u⁻¹ * (v * c * v⁻¹)) := by rw [huvc]
    _ = (u * h * u⁻¹) * (v * c * v⁻¹) := by group

/-- The conjugation map `(u, v) ↦ (u * v) * (h * c) * (u * v)⁻¹` is injective on `U ×ˢ V`
whenever `u ↦ u * h * u⁻¹` is injective on `U ⊆ H` and distinct elements of
`V ⊆ centralizer (H : Set G)` produce conjugates of `c` in distinct cosets of `⁅H, H⁆`. -/
theorem injOn_prod_conj_mul_of_mem_centralizer {H : Subgroup G} {h c : G}
    (hh : h ∈ H) (hc : c ∈ centralizer (H : Set G)) {U V : Set G}
    (hUH : U ⊆ H) (hU : Set.InjOn (fun u ↦ u * h * u⁻¹) U)
    (hVC : V ⊆ centralizer (H : Set G))
    (hV : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ →
      (v₁ * c * v₁⁻¹) * (v₂ * c * v₂⁻¹)⁻¹ ∉ ⁅H, H⁆) :
    Set.InjOn (fun p : G × G ↦ (p.1 * p.2) * (h * c) * (p.1 * p.2)⁻¹) (U ×ˢ V) := by
  rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ heq
  dsimp only at heq
  rw [conj_mul_conj_eq_of_mem_centralizer hh hc (hUH hu₁) (hVC hv₁),
    conj_mul_conj_eq_of_mem_centralizer hh hc (hUH hu₂) (hVC hv₂)] at heq
  have hdiff :
      (v₁ * c * v₁⁻¹) * (v₂ * c * v₂⁻¹)⁻¹ = (u₁ * h * u₁⁻¹)⁻¹ * (u₂ * h * u₂⁻¹) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, heq, mul_inv_cancel_right]
  have hmem : (v₁ * c * v₁⁻¹) * (v₂ * c * v₂⁻¹)⁻¹ ∈ ⁅H, H⁆ := by
    rw [hdiff]
    let x : G := ⁅u₁, h⁆⁻¹ * ⁅u₂, h⁆
    have hx : x ∈ ⁅H, H⁆ :=
      mul_mem (inv_mem (commutator_mem_commutator (hUH hu₁) hh))
        (commutator_mem_commutator (hUH hu₂) hh)
    have hcomm : ⁅h⁻¹, x⁆ ∈ ⁅H, H⁆ :=
      commutator_mem_commutator (inv_mem hh) (commutator_le_self H hx)
    have hid : (u₁ * h * u₁⁻¹)⁻¹ * (u₂ * h * u₂⁻¹) = ⁅h⁻¹, x⁆ * x := by
      simp only [x, commutatorElement_def]
      group
    rw [hid]
    exact mul_mem hcomm hx
  have hv_eq : v₁ = v₂ := by_contra fun hne ↦ hV v₁ hv₁ v₂ hv₂ hne hmem
  subst hv_eq
  have hu_conj : u₁ * h * u₁⁻¹ = u₂ * h * u₂⁻¹ := mul_right_cancel heq
  exact Prod.ext (hU hu₁ hu₂ hu_conj) rfl

/-- Adjoining a non-commuting pair `c, v ∈ centralizer (H : Set G)` with `⁅c, v⁆ ∉ ⁅H, H⁆` at
least doubles the size of the conjugacy class of any `h ∈ H` whose `(H ⊔ closure {c, v})`-class is
finite. -/
theorem two_mul_ncard_conjClass_le_sup_closure {H : Subgroup G} {h c v : G}
    (hh : h ∈ H) (hc : c ∈ centralizer (H : Set G)) (hv : v ∈ centralizer (H : Set G))
    (hcv : ⁅c, v⁆ ∉ ⁅H, H⁆)
    (hfin : (ConjClasses.mk (⟨h * c, mul_mem (mem_sup_left hh)
      (mem_sup_right (subset_closure (Set.mem_insert c {v})))⟩ :
      ↥(H ⊔ closure ({c, v} : Set G)))).carrier.Finite) :
    2 * (ConjClasses.mk (⟨h, hh⟩ : H)).carrier.ncard ≤
      (ConjClasses.mk (⟨h * c, mul_mem (mem_sup_left hh)
        (mem_sup_right (subset_closure (Set.mem_insert c {v})))⟩ :
        ↥(H ⊔ closure ({c, v} : Set G)))).carrier.ncard := by
  classical
  let H' : Subgroup G := H ⊔ closure ({c, v} : Set G)
  have hcH' : h * c ∈ H' :=
    mul_mem (Subgroup.mem_sup_left hh)
      (Subgroup.mem_sup_right (subset_closure (Set.mem_insert c {v})))
  let CH : Set H := (ConjClasses.mk (⟨h, hh⟩ : H)).carrier
  let CH' : Set H' := (ConjClasses.mk (⟨h * c, hcH'⟩ : H')).carrier
  have hx_conj : ∀ x ∈ CH, ∃ u : H, u * ⟨h, hh⟩ * u⁻¹ = x := by
    intro x hx
    change x ∈ (ConjClasses.mk (⟨h, hh⟩ : H)).carrier at hx
    rwa [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      isConj_iff] at hx
  let uRep : CH → G := fun x ↦ ((Classical.choose (hx_conj x.val x.property) : H) : G)
  have huRep_mem : ∀ x : CH, uRep x ∈ H :=
      fun x ↦ (Classical.choose (hx_conj x.val x.property)).property
  have huRep_conj : ∀ x : CH, uRep x * h * (uRep x)⁻¹ = (x.val : G) := fun x ↦ by
    have hspec := Classical.choose_spec (hx_conj x.val x.property)
    simpa [uRep] using congrArg Subtype.val hspec
  have huRep_inj : Function.Injective uRep := by
    intro x₁ x₂ hEq
    have hconj : (x₁.val : G) = (x₂.val : G) := by
      rw [← huRep_conj x₁, ← huRep_conj x₂, hEq]
    exact Subtype.ext (Subtype.ext hconj)
  let U : Set G := Set.range uRep
  have hUH : U ⊆ H := by
    rintro _ ⟨x, rfl⟩
    exact huRep_mem x
  have hUinj : Set.InjOn (fun u ↦ u * h * u⁻¹) U := by
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hEq
    change uRep x₁ * h * (uRep x₁)⁻¹ = uRep x₂ * h * (uRep x₂)⁻¹ at hEq
    rw [huRep_conj x₁, huRep_conj x₂] at hEq
    have hxEq : x₁ = x₂ := Subtype.ext (Subtype.ext hEq)
    rw [hxEq]
  have hv_ne_one : v ≠ 1 := by
    rintro rfl
    apply hcv
    rw [commutatorElement_one_right]
    exact one_mem _
  let V : Set G := {1, v}
  have hVC : V ⊆ centralizer (H : Set G) := by
    rintro w (rfl | rfl)
    · exact one_mem _
    · exact hv
  have hV : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ →
      (v₁ * c * v₁⁻¹) * (v₂ * c * v₂⁻¹)⁻¹ ∉ ⁅H, H⁆ := by
    rintro v₁ (hv₁ | hv₁) v₂ (hv₂ | hv₂) hne
    · exact absurd (hv₁.trans hv₂.symm) hne
    · rw [hv₁, Set.mem_singleton_iff.mp hv₂]
      simpa [commutatorElement_def, mul_assoc] using hcv
    · rw [Set.mem_singleton_iff.mp hv₁, hv₂]
      have hinv : (v * c * v⁻¹) * (1 * c * 1⁻¹)⁻¹ = ⁅c, v⁆⁻¹ := by
        simp [commutatorElement_def, mul_assoc]
      rw [hinv, inv_mem_iff]
      exact hcv
    · exact absurd ((Set.mem_singleton_iff.mp hv₁).trans (Set.mem_singleton_iff.mp hv₂).symm) hne
  let f : G × G → G := fun p ↦ (p.1 * p.2) * (h * c) * (p.1 * p.2)⁻¹
  have hf_inj : Set.InjOn f (U ×ˢ V) :=
    injOn_prod_conj_mul_of_mem_centralizer hh hc hUH hUinj hVC hV
  have hsub : f '' (U ×ˢ V) ⊆ Subtype.val '' CH' := by
    rintro _ ⟨⟨u, w⟩, ⟨huU, hwV⟩, rfl⟩
    dsimp only at huU hwV
    have huH' : u ∈ H' := Subgroup.mem_sup_left (hUH huU)
    have hwH' : w ∈ H' := by
      rcases hwV with hw1 | hwv
      · rw [hw1]
        exact one_mem _
      · rw [Set.mem_singleton_iff.mp hwv]
        exact Subgroup.mem_sup_right (subset_closure (by simp))
    refine ⟨⟨u * w, mul_mem huH' hwH'⟩ * ⟨h * c, hcH'⟩ * ⟨u * w, mul_mem huH' hwH'⟩⁻¹,
      ?_, by simp [f]⟩
    change _ ∈ (ConjClasses.mk (⟨h * c, hcH'⟩ : H')).carrier
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      isConj_iff]
    exact ⟨⟨u * w, mul_mem huH' hwH'⟩, rfl⟩
  have hfin_CH'_coe : (Subtype.val '' CH').Finite := hfin.image _
  have hfin_img : (f '' (U ×ˢ V)).Finite := hfin_CH'_coe.subset hsub
  have hfin_prod : (U ×ˢ V).Finite := hfin_img.of_finite_image hf_inj
  have hVne : V.Nonempty := ⟨1, Set.mem_insert 1 {v}⟩
  have hfin_U : U.Finite := by
    have hfst : Prod.fst '' (U ×ˢ V) = U := Set.fst_image_prod U hVne
    rw [← hfst]
    exact hfin_prod.image Prod.fst
  have hfin_CH : Finite CH := by
    have : Finite U := hfin_U.to_subtype
    exact Finite.of_injective (fun x : CH ↦ (⟨uRep x, ⟨x, rfl⟩⟩ : U)) fun x₁ x₂ hEq ↦
      huRep_inj (congrArg (Subtype.val : U → G) hEq)
  have hU_card : U.ncard = CH.ncard := by
    rw [← Nat.card_coe_set_eq U, ← Nat.card_coe_set_eq CH]
    have hbij : Function.Bijective (fun x : CH ↦ (⟨uRep x, ⟨x, rfl⟩⟩ : U)) :=
      ⟨fun x₁ x₂ hEq ↦ huRep_inj (congrArg (Subtype.val : U → G) hEq),
        fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
  have hV_card : V.ncard = 2 := Set.ncard_pair hv_ne_one.symm
  have himg_card : (f '' (U ×ˢ V)).ncard = (U ×ˢ V).ncard := by
    rw [← Nat.card_coe_set_eq (f '' (U ×ˢ V)), ← Nat.card_coe_set_eq (U ×ˢ V)]
    exact (Nat.card_congr (Equiv.Set.imageOfInjOn f (U ×ˢ V) hf_inj)).symm
  calc
    2 * CH.ncard = U.ncard * V.ncard := by rw [hU_card, hV_card, Nat.mul_comm]
    _ = (U ×ˢ V).ncard := (Set.ncard_prod (s := U) (t := V)).symm
    _ = (f '' (U ×ˢ V)).ncard := himg_card.symm
    _ ≤ (Subtype.val '' CH').ncard := Set.ncard_le_ncard hsub hfin_CH'_coe
    _ = CH'.ncard := Set.ncard_image_of_injective _ Subtype.coe_injective

end CommutingConjugacy

end Subgroup

namespace Group.IsNBFC

/-- In an $n$-BFC group, adjoining a non-commuting pair `c, v ∈ Subgroup.centralizer (H : Set G)`
with `⁅c, v⁆ ∉ ⁅H, H⁆` at least doubles the conjugacy class size of any `h ∈ H`. -/
theorem two_mul_ncard_conjClass_le_sup_closure {G : Type*} [Group G] {n : ℕ}
    [Group.IsNBFC G n] {H : Subgroup G} {h c v : G} (hh : h ∈ H)
    (hc : c ∈ Subgroup.centralizer (H : Set G)) (hv : v ∈ Subgroup.centralizer (H : Set G))
    (hcv : ⁅c, v⁆ ∉ ⁅H, H⁆) :
    2 * (ConjClasses.mk (⟨h, hh⟩ : H)).carrier.ncard ≤
      (ConjClasses.mk (⟨h * c, mul_mem (Subgroup.mem_sup_left hh)
        (Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_insert c {v})))⟩ :
        ↥(H ⊔ Subgroup.closure ({c, v} : Set G)))).carrier.ncard :=
  Subgroup.two_mul_ncard_conjClass_le_sup_closure hh hc hv hcv (finite_conjClass (n := n) _)

private lemma rank_le_of_closure_eq {G : Type*} [Group G] {H : Subgroup G} {S : Finset G}
    (h : Subgroup.closure (S : Set G) = H) [Group.FG H] : Group.rank H ≤ S.card := by
  subst h
  exact Subgroup.rank_closure_finset_le_card S

private lemma exists_fg_rank_le_aux {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n] :
    ∀ (m k : ℕ) (S : Finset G) (H : Subgroup G) (h : G),
      k ≤ Nat.log 2 n → Nat.log 2 n - k ≤ m → S.card ≤ 2 * k →
      Subgroup.closure (S : Set G) = H →
      (hh : h ∈ H) → 2 ^ k ≤ (ConjClasses.mk (⟨h, hh⟩ : H)).carrier.ncard →
      ∃ (K : Subgroup G) (_ : Group.FG K), Group.rank K ≤ 2 * Nat.log 2 n ∧
        ⁅Subgroup.centralizer (K : Set G), Subgroup.centralizer (K : Set G)⁆ ≤ ⁅K, K⁆
  | m, k, S, H, h, hk_le, hm, hScard, hSH, hh, hpow => by
    classical
    have hn_ne : n ≠ 0 := Nat.ne_of_gt (one_le (G := G) (n := n))
    by_cases hCC :
        ⁅Subgroup.centralizer (H : Set G), Subgroup.centralizer (H : Set G)⁆ ≤ ⁅H, H⁆
    · have hFG : Group.FG H :=
        (Group.fg_iff_subgroup_fg H).2 ((Subgroup.fg_iff H).2 ⟨S, hSH, S.finite_toSet⟩)
      have hrank : Group.rank H ≤ 2 * Nat.log 2 n :=
        (rank_le_of_closure_eq hSH).trans (hScard.trans (by omega))
      exact ⟨H, hFG, hrank, hCC⟩
    · rw [Subgroup.commutator_le] at hCC
      push Not at hCC
      obtain ⟨c, hc, v, hv, hcv⟩ := hCC
      let S' : Finset G := insert c (insert v S)
      let H' : Subgroup G := H ⊔ Subgroup.closure ({c, v} : Set G)
      have hSH' : Subgroup.closure (S' : Set G) = H' := by
        have hset : (S' : Set G) = ({c, v} : Set G) ∪ (S : Set G) := by
          ext x
          simp [S', or_assoc]
        rw [hset, Subgroup.closure_union, hSH, sup_comm]
      have hS'card : S'.card ≤ 2 * (k + 1) := by
        have h1 : S'.card ≤ (insert v S).card + 1 := Finset.card_insert_le c (insert v S)
        have h2 : (insert v S).card ≤ S.card + 1 := Finset.card_insert_le v S
        omega
      have hh' : h * c ∈ H' :=
        mul_mem (Subgroup.mem_sup_left hh)
          (Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_insert c {v})))
      have hpow' : 2 ^ (k + 1) ≤ (ConjClasses.mk (⟨h * c, hh'⟩ : H')).carrier.ncard := by
        calc
          2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
          _ ≤ 2 * (ConjClasses.mk (⟨h, hh⟩ : H)).carrier.ncard := Nat.mul_le_mul_left 2 hpow
          _ ≤ (ConjClasses.mk (⟨h * c, hh'⟩ : H')).carrier.ncard :=
            two_mul_ncard_conjClass_le_sup_closure (n := n) hh hc hv hcv
      have hle_n : 2 ^ (k + 1) ≤ n := hpow'.trans (ncard_conjClass_le (n := n) _)
      have hk1_le : k + 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le Nat.one_lt_two hn_ne).mpr hle_n
      match m with
      | 0 => omega
      | m' + 1 =>
        exact exists_fg_rank_le_aux m' (k + 1) S' H' (h * c) hk1_le (by omega) hS'card hSH'
          hh' hpow'

/-- **Bounded centralizer chain**: every $n$-BFC group $G$ contains a finitely generated subgroup
`H : Subgroup G` with `Group.rank H ≤ 2 * Nat.log 2 n` and
`⁅Subgroup.centralizer (H : Set G), Subgroup.centralizer (H : Set G)⁆ ≤ ⁅H, H⁆`. -/
theorem exists_fg_rank_le_and_commutator_centralizer_le (G : Type*) [Group G] {n : ℕ}
    [Group.IsNBFC G n] :
    ∃ (H : Subgroup G) (_ : Group.FG H), Group.rank H ≤ 2 * Nat.log 2 n ∧
      ⁅Subgroup.centralizer (H : Set G), Subgroup.centralizer (H : Set G)⁆ ≤ ⁅H, H⁆ := by
  refine exists_fg_rank_le_aux (n := n) (Nat.log 2 n) 0 ∅ ⊥ 1 (Nat.zero_le _) le_rfl
    (by simp) (by simp) (Subgroup.one_mem ⊥) ?_
  rw [pow_zero]
  exact Nat.succ_le_of_lt
    ((Set.ncard_pos (finite_conjClass (n := n) (1 : ↥(⊥ : Subgroup G)))).mpr
      ⟨1, ConjClasses.mem_carrier_mk⟩)

end Group.IsNBFC

/-! ### 2. Dietzmann's Lemma -/

namespace Subgroup

private lemma count_conj_map {G : Type*} [Group G] [DecidableEq G] (c : G) :
    ∀ L : List G, (L.map (fun b ↦ c⁻¹ * b * c)).count c = L.count c
  | [] => rfl
  | b :: bs => by
    have hiff : c⁻¹ * b * c = c ↔ b = c := by
      constructor
      · intro h
        have h1 : b * c = c * c := by
          calc
            b * c = c * (c⁻¹ * b * c) := by group
            _ = c * c := by rw [h]
        exact mul_right_cancel h1
      · rintro rfl
        group
    simp only [List.map_cons, List.count_cons, count_conj_map c bs, beq_iff_eq, hiff]

private lemma exists_list_conj_front_one {G : Type*} [Group G] [DecidableEq G]
    {S : Set G} (hS_conj : ∀ g : G, ∀ x ∈ S, g * x * g⁻¹ ∈ S) (c : G) :
    ∀ {L : List G}, (∀ a ∈ L, a ∈ S) → c ∈ L →
      ∃ L' : List G, (∀ a ∈ L', a ∈ S) ∧ L'.length + 1 = L.length ∧
        c * L'.prod = L.prod ∧ L'.count c + 1 = L.count c := by
  intro L hLS hcL
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hcL
  refine ⟨L₁.map (fun b ↦ c⁻¹ * b * c) ++ L₂, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha₁ | ha₂
    · rw [List.mem_map] at ha₁
      obtain ⟨b, hb, rfl⟩ := ha₁
      simpa only [inv_inv] using hS_conj c⁻¹ b (hLS b (by simp [hb]))
    · exact hLS a (by simp [ha₂])
  · simp [List.length_append, List.length_map]
    omega
  · have hmap : (L₁.map (fun b ↦ c⁻¹ * b * c)).prod = c⁻¹ * L₁.prod * c := by
      have hcoe : (fun b ↦ c⁻¹ * b * c) = ⇑(MulAut.conj c⁻¹) :=
        funext fun b ↦ by simp
      rw [hcoe, ← map_list_prod, MulAut.conj_apply, inv_inv]
    rw [List.prod_append, List.prod_append, List.prod_cons, hmap]
    group
  · simp only [List.count_append, List.count_cons_self, count_conj_map]
    omega

private lemma exists_list_pow_front {G : Type*} [Group G] [DecidableEq G]
    {S : Set G} (hS_conj : ∀ g : G, ∀ x ∈ S, g * x * g⁻¹ ∈ S) (c : G) :
    ∀ (k : ℕ) (L : List G), (∀ a ∈ L, a ∈ S) → k ≤ L.count c →
      ∃ L' : List G, (∀ a ∈ L', a ∈ S) ∧ L'.length + k = L.length ∧
        c ^ k * L'.prod = L.prod
  | 0, L, hLS, _ => ⟨L, hLS, rfl, by simp⟩
  | k + 1, L, hLS, hk => by
    have hcL : c ∈ L := List.count_pos_iff.mp (by omega)
    obtain ⟨L₁, hL₁S, hlen₁, hprod₁, hcnt₁⟩ := exists_list_conj_front_one hS_conj c hLS hcL
    obtain ⟨L', hL'S, hlen', hprod'⟩ := exists_list_pow_front hS_conj c k L₁ hL₁S (by omega)
    refine ⟨L', hL'S, by omega, ?_⟩
    rw [pow_succ', mul_assoc, hprod', hprod₁]

/-- **Dietzmann's lemma (bounded word length)**: if `S : Set G` is finite, invariant under
conjugation and inversion, and every `a ∈ S` has finite order `0 < orderOf a ≤ M`, then every
`w ∈ Subgroup.closure S` is the product of a list over `S` of length at most `(M - 1) * S.ncard`. -/
theorem exists_list_prod_length_le_of_conj_inv_of_orderOf_le {G : Type*} [Group G]
    {S : Set G} (hS_fin : S.Finite) (hS_conj : ∀ g : G, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hS_inv : ∀ x ∈ S, x⁻¹ ∈ S) {M : ℕ}
    (hM : ∀ a ∈ S, 0 < orderOf a ∧ orderOf a ≤ M) {w : G} (hw : w ∈ closure S) :
    ∃ L : List G, (∀ a ∈ L, a ∈ S) ∧ L.length ≤ (M - 1) * S.ncard ∧ L.prod = w := by
  classical
  have hS_inv_eq : S ∪ S⁻¹ = S := by
    ext x
    simp only [Set.mem_union, or_iff_left_iff_imp]
    intro hx
    simpa only [inv_inv] using hS_inv x⁻¹ hx
  have hw_m : w ∈ Submonoid.closure S := by
    rw [← mem_toSubmonoid, closure_toSubmonoid, hS_inv_eq] at hw
    exact hw
  have hEx : ∃ ℓ : ℕ, ∃ L : List G, L.length = ℓ ∧ (∀ a ∈ L, a ∈ S) ∧ L.prod = w := by
    obtain ⟨L, hLS, hprod⟩ := Submonoid.exists_list_of_mem_closure hw_m
    exact ⟨L.length, L, rfl, hLS, hprod⟩
  let ℓ := Nat.find hEx
  obtain ⟨L, hLlen, hLS, hLprod⟩ := Nat.find_spec hEx
  refine ⟨L, hLS, ?_, hLprod⟩
  by_contra hgt
  push Not at hgt
  have hLpos : 0 < L.length := by omega
  have hM1 : 1 ≤ M := by
    obtain ⟨a, Ltail, rfl⟩ := List.exists_cons_of_length_pos hLpos
    exact (hM a (hLS a List.mem_cons_self)).1.trans_le (hM a (hLS a List.mem_cons_self)).2
  let Sfin : Finset G := hS_fin.toFinset
  have hsum_len : ∀ L₀ : List G, (∀ a ∈ L₀, a ∈ Sfin) → ∑ c ∈ Sfin, L₀.count c = L₀.length := by
    intro L₀
    induction L₀ with
    | nil =>
      intro _
      simp
    | cons a as ih =>
      intro ha
      have haS : a ∈ Sfin := ha a List.mem_cons_self
      have hasS : ∀ b ∈ as, b ∈ Sfin := fun b hb ↦ ha b (List.mem_cons_of_mem a hb)
      simp only [List.count_cons, Finset.sum_add_distrib, ih hasS, List.length_cons,
        beq_iff_eq]
      have hite : ∑ x ∈ Sfin, (if a = x then 1 else 0) = 1 := by
        simp only [Finset.sum_ite_eq, haS, ↓reduceIte]
      rw [hite]
  have hSfin_mem : ∀ a ∈ L, a ∈ Sfin := fun a ha ↦ hS_fin.mem_toFinset.mpr (hLS a ha)
  have hlen_eq : ∑ c ∈ Sfin, L.count c = L.length := hsum_len L hSfin_mem
  have hex_big : ∃ c ∈ Sfin, M - 1 < L.count c := by
    by_contra hno
    push Not at hno
    have hle_sum : ∑ c ∈ Sfin, L.count c ≤ ∑ _c ∈ Sfin, (M - 1) :=
      Finset.sum_le_sum fun c hc ↦ hno c hc
    rw [hlen_eq, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset Sfin,
      hS_fin.coe_toFinset, Nat.mul_comm S.ncard (M - 1)] at hle_sum
    omega
  obtain ⟨c, hcSfin, hc_gt⟩ := hex_big
  have hcS : c ∈ S := hS_fin.mem_toFinset.mp hcSfin
  have hord_pos : 0 < orderOf c := (hM c hcS).1
  have hord_le : orderOf c ≤ M := (hM c hcS).2
  have hord_le_cnt : orderOf c ≤ L.count c := by omega
  obtain ⟨L', hL'S, hL'len, hL'prod⟩ :=
    exists_list_pow_front hS_conj c (orderOf c) L hLS hord_le_cnt
  rw [pow_orderOf_eq_one, one_mul, hLprod] at hL'prod
  have hlt : L'.length < ℓ := by omega
  exact Nat.find_min hEx hlt ⟨L', rfl, hL'S, hL'prod⟩

/-- **Dietzmann's lemma (finiteness)**: if `S : Set G` is finite, invariant under conjugation and
inversion, and every `a ∈ S` has finite order `0 < orderOf a ≤ M`, then `Subgroup.closure S` is
finite. -/
theorem finite_closure_of_conj_inv_of_orderOf_le {G : Type*} [Group G]
    {S : Set G} (hS_fin : S.Finite) (hS_conj : ∀ g : G, ∀ x ∈ S, g * x * g⁻¹ ∈ S)
    (hS_inv : ∀ x ∈ S, x⁻¹ ∈ S) {M : ℕ}
    (hM : ∀ a ∈ S, 0 < orderOf a ∧ orderOf a ≤ M) :
    Finite ↥(closure S) := by
  let N : ℕ := (M - 1) * S.ncard
  let Word := Σ k : Fin (N + 1), Fin k → ↥S
  have : Finite ↥S := hS_fin.to_subtype
  let eval : Word → G := fun p ↦ (List.ofFn (fun i ↦ (p.2 i : G))).prod
  have hsub : (closure S : Set G) ⊆ Set.range eval := by
    intro w hw
    obtain ⟨L, hLS, hLlen, rfl⟩ :=
      exists_list_prod_length_le_of_conj_inv_of_orderOf_le hS_fin hS_conj hS_inv hM hw
    let k : Fin (N + 1) := ⟨L.length, Nat.lt_succ_of_le hLlen⟩
    let v : Fin k → ↥S := fun i ↦ ⟨L[i.val], hLS _ (List.getElem_mem i.isLt)⟩
    refine ⟨⟨k, v⟩, ?_⟩
    simp only [eval, v, k]
    have hof : List.ofFn (fun i : Fin L.length ↦ L[i.val]) = L := List.ofFn_getElem (xs := L)
    rw [hof]
  have hfin_range : (Set.range eval).Finite := Set.finite_range eval
  exact (hfin_range.subset hsub).to_subtype

end Subgroup

/-! ### 3. B. H. Neumann's Theorem -/

namespace Group

/-- **B. H. Neumann's theorem (forward direction)**: in any $n$-BFC group $G$, the derived
subgroup `_root_.commutator G` is finite. -/
theorem IsNBFC.finite_commutator {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n] :
    Finite ↥(_root_.commutator G) := by
  classical
  obtain ⟨H, hFG, -, hCC⟩ := IsNBFC.exists_fg_rank_le_and_commutator_centralizer_le G (n := n)
  have hH_fc : (Subgroup.center H).FiniteIndex := IsNBFC.finiteIndex_center (n := n)
  have hH_qfin : Finite (H ⧸ Subgroup.center H) :=
    @Finite.of_fintype _ (Subgroup.center H).fintypeQuotientOfFiniteIndex
  have hcommH_fin : Finite ↥(_root_.commutator H) :=
    Subgroup.instFiniteCommutatorOfFiniteQuotientCenter
  have hK_fin : Finite ↥⁅H, H⁆ := by
    have hmap : (_root_.commutator H).map H.subtype = ⁅H, H⁆ := Subgroup.map_subtype_commutator H
    have hset : ((⁅H, H⁆ : Subgroup G) : Set G) = Subtype.val '' (_root_.commutator H : Set H) := by
      rw [← hmap, Subgroup.coe_map, Subgroup.coe_subtype]
    exact Set.Finite.to_subtype (hset ▸ (Set.toFinite (_root_.commutator H : Set H)).image _)
  obtain ⟨T, -, hT⟩ := Group.rank_spec H
  let S : Finset G := T.image Subtype.val
  have hS : Subgroup.closure (S : Set G) = H := by
    rw [Finset.coe_image, ← H.coe_subtype, ← MonoidHom.map_closure, hT, Subgroup.map_top,
      H.range_subtype]
  let C : Subgroup G := Subgroup.centralizer (H : Set G)
  have hC_eq : C = ⨅ x ∈ S, Subgroup.centralizer ({x} : Set G) := by
    dsimp [C]
    rw [← hS, Subgroup.centralizer_closure, Subgroup.centralizer_eq_iInf]
    simp only [Finset.mem_coe]
  have hC_fi_top := Subgroup.finiteIndex_iInf_centralizer_finset (n := n) (⊤ : Subgroup G) S
  have hC_fi : C.FiniteIndex := by
    rw [hC_eq]
    have hrel_ne : (⨅ x ∈ S, Subgroup.centralizer ({x} : Set G)).relIndex ⊤ ≠ 0 :=
      hC_fi_top.index_ne_zero
    rw [Subgroup.relIndex_top_right] at hrel_ne
    exact ⟨hrel_ne⟩
  have hQ_fin : Finite (G ⧸ C) := @Finite.of_fintype _ C.fintypeQuotientOfFiniteIndex
  have : ∀ q : G ⧸ C, Finite (ConjClasses.mk (Quotient.out q)).carrier := fun q ↦
    (IsNBFC.finite_conjClass (n := n) (Quotient.out q)).to_subtype
  have : ∀ q : G ⧸ C, Finite (ConjClasses.mk (Quotient.out q)⁻¹).carrier := fun q ↦
    (IsNBFC.finite_conjClass (n := n) (Quotient.out q)⁻¹).to_subtype
  let Param :=
    Σ (q₁ : G ⧸ C) (q₂ : G ⧸ C),
      (ConjClasses.mk (Quotient.out q₂)).carrier ×
        ↥⁅H, H⁆ ×
        (ConjClasses.mk (Quotient.out q₁)⁻¹).carrier
  let φ : Param → G := fun ⟨q₁, q₂, u, k, v⟩ ↦
    (Quotient.out q₁ * u.val * (Quotient.out q₂)⁻¹ * (Quotient.out q₁)⁻¹) *
      (Quotient.out q₁ * Quotient.out q₂ * k.val * (Quotient.out q₂)⁻¹ * (Quotient.out q₁)⁻¹) *
      (Quotient.out q₁ * v.val)
  have hsub : commutatorSet G ⊆ Set.range φ := by
    rintro _ ⟨x, y, rfl⟩
    let q₁ : G ⧸ C := QuotientGroup.mk x
    let q₂ : G ⧸ C := QuotientGroup.mk y
    let t₁ : G := Quotient.out q₁
    let t₂ : G := Quotient.out q₂
    let a : G := t₁⁻¹ * x
    let b : G := t₂⁻¹ * y
    have haC : a ∈ C := by
      have hrel : QuotientGroup.leftRel C t₁ x :=
        Quotient.exact (Quotient.out_eq q₁)
      exact QuotientGroup.leftRel_apply.mp hrel
    have hbC : b ∈ C := by
      have hrel : QuotientGroup.leftRel C t₂ y :=
        Quotient.exact (Quotient.out_eq q₂)
      exact QuotientGroup.leftRel_apply.mp hrel
    have hx_eq : x = t₁ * a := (mul_inv_cancel_left t₁ x).symm
    have hy_eq : y = t₂ * b := (mul_inv_cancel_left t₂ y).symm
    have hu : a * t₂ * a⁻¹ ∈ (ConjClasses.mk t₂).carrier := by
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
        isConj_iff]
      exact ⟨a, rfl⟩
    have hk : ⁅a, b⁆ ∈ ⁅H, H⁆ := hCC (Subgroup.commutator_mem_commutator haC hbC)
    have hv : (t₂ * b) * t₁⁻¹ * (t₂ * b)⁻¹ ∈ (ConjClasses.mk t₁⁻¹).carrier := by
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
        isConj_iff]
      exact ⟨t₂ * b, rfl⟩
    refine ⟨⟨q₁, q₂, ⟨a * t₂ * a⁻¹, hu⟩, ⟨⁅a, b⁆, hk⟩, ⟨(t₂ * b) * t₁⁻¹ * (t₂ * b)⁻¹, hv⟩⟩, ?_⟩
    dsimp only [φ]
    rw [hx_eq, hy_eq]
    dsimp only [t₁, t₂]
    simp only [commutatorElement_def]
    group
  have hfin_set : (commutatorSet G).Finite := (Set.finite_range φ).subset hsub
  have : Finite (commutatorSet G) := hfin_set.to_subtype
  infer_instance

/-- Every BFC group has finite derived subgroup. -/
theorem IsBFC.finite_commutator {G : Type*} [Group G] [Group.IsBFC G] :
    Finite ↥(_root_.commutator G) := by
  obtain ⟨n, hn⟩ := Group.isBFC_iff.mp ‹Group.IsBFC G›
  exact IsNBFC.finite_commutator (n := n)

/-- **B. H. Neumann's theorem (converse direction)**: every group `G` with finite derived subgroup
is $|[G, G]|$-BFC. -/
theorem isNBFC_card_commutator (G : Type*) [Group G] [Finite ↥(_root_.commutator G)] :
    Group.IsNBFC G (Nat.card ↥(_root_.commutator G)) := by
  refine ⟨fun g ↦ ?_⟩
  have hsub : (ConjClasses.mk g).carrier ⊆ (fun w ↦ g * w) '' (_root_.commutator G : Set G) := by
    intro y hy
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      isConj_iff] at hy
    obtain ⟨x, rfl⟩ := hy
    refine ⟨⁅g⁻¹, x⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g⁻¹)
      (Subgroup.mem_top x), ?_⟩
    simp [commutatorElement_def, mul_assoc]
  have hfin_comm : (_root_.commutator G : Set G).Finite := Set.toFinite _
  have hfin_img : ((fun w ↦ g * w) '' (_root_.commutator G : Set G)).Finite := hfin_comm.image _
  refine ⟨hfin_img.subset hsub, ?_⟩
  calc
    (ConjClasses.mk g).carrier.ncard
        ≤ ((fun w ↦ g * w) '' (_root_.commutator G : Set G)).ncard :=
          Set.ncard_le_ncard hsub hfin_img
    _ = (_root_.commutator G : Set G).ncard :=
          Set.ncard_image_of_injective _ (mul_right_injective g)
    _ = Nat.card ↥(_root_.commutator G) := (Nat.card_coe_set_eq _).symm

/-- Whenever the derived subgroup of `G` is finite,
`Group.bfcNumber G ≤ Nat.card ↥(_root_.commutator G)`. -/
theorem bfcNumber_le_card_commutator (G : Type*) [Group G] [Finite ↥(_root_.commutator G)] :
    Group.bfcNumber G ≤ Nat.card ↥(_root_.commutator G) := by
  have hnb : Group.IsNBFC G (Nat.card ↥(_root_.commutator G)) := isNBFC_card_commutator G
  have : Group.IsBFC G := Group.IsBFC.of_isNBFC (n := Nat.card ↥(_root_.commutator G))
  exact Group.bfcNumber_le_iff.mpr hnb

/-- **B. H. Neumann's theorem**: a group `G` is BFC if and only if its derived subgroup
`_root_.commutator G` is finite. -/
theorem isBFC_iff_finite_commutator (G : Type*) [Group G] :
    Group.IsBFC G ↔ Finite ↥(_root_.commutator G) :=
  ⟨fun h ↦ @IsBFC.finite_commutator G _ h,
    fun _ ↦ @IsBFC.of_isNBFC G _ (Nat.card ↥(_root_.commutator G)) (isNBFC_card_commutator G)⟩

end Group

/-! ### 4. Wiegold's 2-BFC Theorem -/

namespace Group.IsNBFC

private lemma centralizer_index_eq_one_or_two {G : Type*} [Group G] [Group.IsNBFC G 2] (g : G) :
    (Subgroup.centralizer ({g} : Set G)).index = 1 ∨
      (Subgroup.centralizer ({g} : Set G)).index = 2 := by
  have hfi := finiteIndex_centralizer (n := 2) g
  have hpos : 0 < (Subgroup.centralizer ({g} : Set G)).index := hfi.index_ne_zero.pos
  have hle : (Subgroup.centralizer ({g} : Set G)).index ≤ 2 := index_centralizer_le (n := 2) g
  omega

/-- **Wiegold's $2$-BFC theorem (centrality of `[G, G]`)**: in any $2$-BFC group $G$,
`_root_.commutator G ≤ Subgroup.center G`. -/
theorem commutator_le_center_of_two {G : Type*} [Group G] [Group.IsNBFC G 2] :
    _root_.commutator G ≤ Subgroup.center G := by
  have hle_cent : ∀ g : G, _root_.commutator G ≤ Subgroup.centralizer ({g} : Set G) := by
    intro g
    let C := Subgroup.centralizer ({g} : Set G)
    rcases centralizer_index_eq_one_or_two g with h1 | h2
    · rw [show Subgroup.centralizer ({g} : Set G) = ⊤ from Subgroup.index_eq_one.mp h1]
      exact le_top
    · have : C.Normal := Subgroup.normal_of_index_eq_two h2
      have hcard : Nat.card (G ⧸ C) = 2 := by rw [← Subgroup.index_eq_card, h2]
      have : IsCyclic (G ⧸ C) := isCyclic_of_prime_card (p := 2) hcard
      have : IsMulCommutative (G ⧸ C) := IsCyclic.isMulCommutative
      exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp this
  intro w hw
  rw [Subgroup.mem_center_iff]
  intro g
  exact Subgroup.mem_centralizer_iff.mp (hle_cent g hw) g rfl

/-- Every $2$-BFC group is nilpotent. -/
theorem isNilpotent_of_two {G : Type*} [Group G] [Group.IsNBFC G 2] : Group.IsNilpotent G := by
  refine ⟨2, (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_⟩
  rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
  intro y
  exact commutator_le_center_of_two
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

/-- Every $2$-BFC group has nilpotency class at most $2$. -/
theorem nilpotencyClass_le_two_of_two {G : Type*} [Group G] [Group.IsNBFC G 2] :
    Group.nilpotencyClass G ≤ 2 := by
  have : Group.IsNilpotent G := isNilpotent_of_two
  rw [← Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le]
  refine (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_
  rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
  intro y
  exact commutator_le_center_of_two
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

private lemma commutatorElement_sq_eq_one_of_two {G : Type*} [Group G] [Group.IsNBFC G 2]
    (g x : G) : ⁅g, x⁆ ^ 2 = 1 := by
  have hx2 : x ^ 2 ∈ Subgroup.centralizer ({g} : Set G) := by
    rcases centralizer_index_eq_one_or_two g with h1 | h2
    · rw [Subgroup.index_eq_one.mp h1]
      exact Subgroup.mem_top _
    · exact Subgroup.sq_mem_of_index_two h2 x
  have hcomm : ⁅g, x ^ 2⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_centralizer_iff.mp hx2 g rfl
  rw [← Subgroup.commutatorElement_pow_right_of_commutator_le_center
    commutator_le_center_of_two g x 2]
  exact hcomm

private lemma commutator_pair_dichotomy_of_two {G : Type*} [Group G] [Group.IsNBFC G 2]
    {a b : G} (hab : ⁅a, b⁆ ≠ 1) (x : G) :
    (⁅a, x⁆ = 1 ∨ ⁅a, x⁆ = ⁅a, b⁆) ∧ (⁅b, x⁆ = 1 ∨ ⁅b, x⁆ = ⁅a, b⁆) := by
  let z : G := ⁅a, b⁆
  have hz_cent : z ∈ Subgroup.center G :=
    commutator_le_center_of_two
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
  have hz_sq : z ^ 2 = 1 := commutatorElement_sq_eq_one_of_two a b
  have hz_inv : z⁻¹ = z := by
    rw [inv_eq_iff_mul_eq_one]
    simpa [sq] using hz_sq
  have step : ∀ {u v : G}, ⁅u, v⁆ = z → ∀ y : G, ⁅u, y⁆ = 1 ∨ ⁅u, y⁆ = z := by
    intro u v huv y
    have hconj_v : v * u * v⁻¹ = u * z := by
      calc
        v * u * v⁻¹ = ⁅v, u⁆ * u := by simp [commutatorElement_def]
        _ = ⁅u, v⁆⁻¹ * u := by rw [commutatorElement_inv]
        _ = z * u := by rw [huv, hz_inv]
        _ = u * z := (Subgroup.mem_center_iff.mp hz_cent u).symm
    have hsub : ({u, u * z} : Set G) ⊆ (ConjClasses.mk u).carrier := by
      rintro w (rfl | rfl)
      · exact ConjClasses.mem_carrier_mk
      · rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
          isConj_iff]
        exact ⟨v, hconj_v⟩
    have hne : u ≠ u * z := fun h ↦ hab (by simpa [z] using congrArg (u⁻¹ * ·) h.symm)
    have heq_set : ({u, u * z} : Set G) = (ConjClasses.mk u).carrier := by
      refine Set.eq_of_subset_of_ncard_le hsub ?_ (finite_conjClass (n := 2) u)
      rw [Set.ncard_pair hne]
      exact ncard_conjClass_le (n := 2) u
    have hy_mem : y * u * y⁻¹ ∈ ({u, u * z} : Set G) := by
      rw [heq_set, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_comm, isConj_iff]
      exact ⟨y, rfl⟩
    have hconj_y : y * u * y⁻¹ = u * ⁅y, u⁆ := by
      have hcy : ⁅y, u⁆ ∈ Subgroup.center G :=
        commutator_le_center_of_two
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top u))
      calc
        y * u * y⁻¹ = ⁅y, u⁆ * u := by simp [commutatorElement_def]
        _ = u * ⁅y, u⁆ := (Subgroup.mem_center_iff.mp hcy u).symm
    rw [hconj_y] at hy_mem
    rcases hy_mem with h1 | h2
    · have hcomm1 : ⁅y, u⁆ = 1 := by simpa using congrArg (u⁻¹ * ·) h1
      left
      rw [← commutatorElement_inv, hcomm1, inv_one]
    · have hcommz : ⁅y, u⁆ = z := by simpa using congrArg (u⁻¹ * ·) h2
      right
      rw [← commutatorElement_inv, hcommz, hz_inv]
  refine ⟨step rfl x, ?_⟩
  have hba : ⁅b, a⁆ = z := by
    rw [← commutatorElement_inv, hz_inv]
  exact step hba x

private lemma commutator_eq_one_of_dichotomy {G : Type*} [Group G]
    {a u z w : G} (hz_sq : z ^ 2 = 1) (hwz : w ≠ z)
    (h1 : ⁅a, u⁆ = 1 ∨ ⁅a, u⁆ = z) (h2 : ⁅u, a⁆ = 1 ∨ ⁅u, a⁆ = w) :
    ⁅u, a⁆ = 1 := by
  have hz_inv : z⁻¹ = z := by
    rw [inv_eq_iff_mul_eq_one]
    simpa [sq] using hz_sq
  rcases h1 with h1 | h1
  · rw [← commutatorElement_inv, h1, inv_one]
  · rcases h2 with h2 | h2
    · exact h2
    · exfalso
      apply hwz
      rw [← h2, ← commutatorElement_inv, h1, hz_inv]

/-- **Wiegold's $2$-BFC theorem (derived-subgroup bound)**: every $2$-BFC group $G$ satisfies
`Nat.card ↥(_root_.commutator G) ≤ 2`. -/
theorem ncard_commutator_le_two_of_two {G : Type*} [Group G] [Group.IsNBFC G 2] :
    Nat.card ↥(_root_.commutator G) ≤ 2 := by
  by_cases hex : ∃ a b : G, ⁅a, b⁆ ≠ 1
  · obtain ⟨a, b, hab⟩ := hex
    let z : G := ⁅a, b⁆
    have hz_cent : z ∈ Subgroup.center G :=
      commutator_le_center_of_two
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
    have hz_sq : z ^ 2 = 1 := commutatorElement_sq_eq_one_of_two a b
    have hz_inv : z⁻¹ = z := by
      rw [inv_eq_iff_mul_eq_one]
      simpa [sq] using hz_sq
    have hcommSet : commutatorSet G ⊆ ({1, z} : Set G) := by
      rintro _ ⟨u, v, rfl⟩
      by_cases huv : ⁅u, v⁆ = 1
      · exact Or.inl huv
      · right
        by_contra hwz
        let w : G := ⁅u, v⁆
        have hw_cent : w ∈ Subgroup.center G :=
          commutator_le_center_of_two
            (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
        have hw_sq : w ^ 2 = 1 := commutatorElement_sq_eq_one_of_two u v
        have hw_inv : w⁻¹ = w := by
          rw [inv_eq_iff_mul_eq_one]
          simpa [sq] using hw_sq
        have hua : ⁅u, a⁆ = 1 :=
          commutator_eq_one_of_dichotomy hz_sq hwz
            (commutator_pair_dichotomy_of_two hab u).1
            (commutator_pair_dichotomy_of_two huv a).1
        have hub : ⁅u, b⁆ = 1 :=
          commutator_eq_one_of_dichotomy hz_sq hwz
            (commutator_pair_dichotomy_of_two hab u).2
            (commutator_pair_dichotomy_of_two huv b).1
        have hva : ⁅v, a⁆ = 1 :=
          commutator_eq_one_of_dichotomy hz_sq hwz
            (commutator_pair_dichotomy_of_two hab v).1
            (commutator_pair_dichotomy_of_two huv a).2
        have hba : b * a * b⁻¹ = a * z := by
          calc
            b * a * b⁻¹ = ⁅b, a⁆ * a := by simp [commutatorElement_def]
            _ = ⁅a, b⁆⁻¹ * a := by rw [commutatorElement_inv]
            _ = z * a := by rw [hz_inv]
            _ = a * z := (Subgroup.mem_center_iff.mp hz_cent a).symm
        have hbu : b * u * b⁻¹ = u := by
          rw [← commutatorElement_eq_one_iff_mul_comm.mp hub]
          group
        have hva_conj : v * a * v⁻¹ = a := by
          rw [commutatorElement_eq_one_iff_mul_comm.mp hva]
          group
        have hvu : v * u * v⁻¹ = u * w := by
          calc
            v * u * v⁻¹ = ⁅v, u⁆ * u := by simp [commutatorElement_def]
            _ = w * u := by rw [← commutatorElement_inv, hw_inv]
            _ = u * w := (Subgroup.mem_center_iff.mp hw_cent u).symm
        have hsub3 : ({a * u, (a * u) * z, (a * u) * w} : Set G) ⊆
            (ConjClasses.mk (a * u)).carrier := by
          rintro y (rfl | rfl | rfl)
          · exact ConjClasses.mem_carrier_mk
          · rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
              isConj_iff]
            refine ⟨b, ?_⟩
            calc
              b * (a * u) * b⁻¹ = (b * a * b⁻¹) * (b * u * b⁻¹) := by group
              _ = (a * z) * u := by rw [hba, hbu]
              _ = a * (z * u) := by group
              _ = a * (u * z) := by rw [(Subgroup.mem_center_iff.mp hz_cent u).symm]
              _ = (a * u) * z := by group
          · rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
              isConj_iff]
            refine ⟨v, ?_⟩
            calc
              v * (a * u) * v⁻¹ = (v * a * v⁻¹) * (v * u * v⁻¹) := by group
              _ = (a * u) * w := by rw [hva_conj, hvu, mul_assoc]
        have hne1 : a * u ≠ (a * u) * z := fun h ↦
          hab (mul_left_cancel (h.symm.trans (mul_one _).symm))
        have hne2 : a * u ≠ (a * u) * w := fun h ↦
          huv (mul_left_cancel (h.symm.trans (mul_one _).symm))
        have hne3 : (a * u) * z ≠ (a * u) * w := fun h ↦
          hwz (mul_left_cancel h).symm
        have hcard3 : ({a * u, (a * u) * z, (a * u) * w} : Set G).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_pair hne3]
          simp [hne1, hne2]
        have hle2 : 3 ≤ 2 := by
          calc
            3 = ({a * u, (a * u) * z, (a * u) * w} : Set G).ncard := hcard3.symm
            _ ≤ (ConjClasses.mk (a * u)).carrier.ncard :=
              Set.ncard_le_ncard hsub3 (finite_conjClass (n := 2) (a * u))
            _ ≤ 2 := ncard_conjClass_le (n := 2) (a * u)
        omega
    let Z₂ : Subgroup G :=
      { carrier := {1, z}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl) (rfl | rfl)
          · exact Or.inl (mul_one 1)
          · exact Or.inr (one_mul z)
          · exact Or.inr (mul_one z)
          · exact Or.inl (by simpa [sq] using hz_sq)
        inv_mem' := by
          rintro x (rfl | rfl)
          · exact Or.inl inv_one
          · exact Or.inr hz_inv }
    have hcomm_le : _root_.commutator G ≤ Z₂ := by
      rw [_root_.commutator_eq_closure, Subgroup.closure_le]
      exact hcommSet
    have : Finite ↥Z₂ := (Set.toFinite ({1, z} : Set G)).to_subtype
    have hle_Z₂ : Nat.card ↥(_root_.commutator G) ≤ Nat.card ↥Z₂ :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hcomm_le)
        (Subgroup.inclusion_injective hcomm_le)
    have hZ₂_le : Nat.card ↥Z₂ ≤ 2 := by
      change Nat.card ↥(Z₂ : Set G) ≤ 2
      rw [Nat.card_coe_set_eq]
      change ({1, z} : Set G).ncard ≤ 2
      exact (Set.ncard_insert_le 1 {z}).trans (by simp)
    exact hle_Z₂.trans hZ₂_le
  · push Not at hex
    have hbot : _root_.commutator G = ⊥ := by
      rw [_root_.commutator_eq_bot_iff]
      exact IsMulCommutative.of_comm fun a b ↦
        commutatorElement_eq_one_iff_mul_comm.mp (hex a b)
    rw [hbot, Nat.card_unique]
    omega

end Group.IsNBFC

namespace DihedralGroup

/-- The dihedral group `DihedralGroup 4` of order $8$ attains
`Group.bfcNumber (DihedralGroup 4) = 2`. -/
theorem bfcNumber_four : Group.bfcNumber (DihedralGroup 4) = 2 := by
  have hle : Group.bfcNumber (DihedralGroup 4) ≤ 2 := by
    rw [← card_commutator_four]
    exact Group.bfcNumber_le_card_commutator (DihedralGroup 4)
  have hnot_comm : ¬ IsMulCommutative (DihedralGroup 4) :=
    not_commutative (by decide) (by decide)
  have hge : 2 ≤ Group.bfcNumber (DihedralGroup 4) :=
    Group.two_le_bfcNumber_of_not_isMulCommutative hnot_comm
  omega

end DihedralGroup

/-! ### 5. Infinite-Dihedral Sharpness Witness -/

namespace DihedralGroup

/-- In the infinite dihedral group `DihedralGroup 0`, the reflection `sr 0` has an infinite
conjugacy class. -/
theorem infinite_conjClass_sr_zero :
    (ConjClasses.mk (DihedralGroup.sr (0 : ZMod 0))).carrier.Infinite := by
  let f : ℤ → DihedralGroup 0 := fun m ↦ r (m : ZMod 0) * sr 0 * (r (m : ZMod 0))⁻¹
  have hf_eq : ∀ m : ℤ, f m = sr ((-2 * m : ℤ) : ZMod 0) := fun m ↦ by
    simp only [f, r_mul_sr, inv_r, sr_mul_r, zero_sub, Int.cast_mul, Int.cast_neg,
      Int.cast_ofNat]
    congr 1
    ring
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ hEq
    rw [hf_eq, hf_eq] at hEq
    have hm : (-2 * m₁ : ℤ) = (-2 * m₂ : ℤ) := Int.cast_injective (sr.inj hEq)
    omega
  have hsub : Set.range f ⊆ (ConjClasses.mk (DihedralGroup.sr (0 : ZMod 0))).carrier := by
    rintro _ ⟨m, rfl⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      isConj_iff]
    exact ⟨r (m : ZMod 0), rfl⟩
  exact (Set.infinite_range_of_injective hf_inj).mono hsub

/-- The infinite dihedral group `DihedralGroup 0` is not a BFC group. -/
theorem not_isBFC_zero : ¬ Group.IsBFC (DihedralGroup 0) := by
  intro h
  have hfin : (ConjClasses.mk (DihedralGroup.sr (0 : ZMod 0))).carrier.Finite :=
    Group.IsNBFC.finite_conjClass (n := Group.bfcNumber (DihedralGroup 0)) _
  exact infinite_conjClass_sr_zero hfin

/-- The infinite dihedral group `DihedralGroup 0` has an infinite derived subgroup. -/
theorem infinite_commutator_zero : Infinite ↥(_root_.commutator (DihedralGroup 0)) := by
  rw [← not_finite_iff_infinite]
  intro hfin
  exact not_isBFC_zero ((Group.isBFC_iff_finite_commutator (DihedralGroup 0)).mpr hfin)

end DihedralGroup

end
