module

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import PaperLib.GroupTheory.Subgroup.CyclicExtension
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Relative Element-Order Sums Modulo a Subgroup

For a group $G$ and a subgroup $H \le G$, the relative element-order sum
$\psi_H(G) = \sum_{x \in G} \mathrm{ord}_H(x)$ sums the relative return exponents
`H.relOrder x` ($[\langle x \rangle : \langle x \rangle \cap H]$) across $G$ when $G$ is finite
(and equals $0$ when $G$ is infinite). It specializes to $\psi(G)$ at $H = \bot$ and to $|G|$ at
$H = \top$, reverses subgroup inclusions on finite groups, satisfies the unconditional normal
quotient formula $\psi_H(G) = |H|\,\psi(G / H)$ when $H \unlhd G$, and characterizes trivial cyclic
intersections $\langle x \rangle \cap H = \bot$ ($x \notin H$) via equality in
$\psi_H(G) \le |H| + \psi(G) - \psi(H)$.

## Main declarations

* `Subgroup.relElementOrderSum`, `Subgroup.relElementOrderSum_def`,
  `Subgroup.relElementOrderSum_eq_sum`, `Subgroup.relElementOrderSum_of_infinite`,
  `Subgroup.relElementOrderSum_bot`, `Subgroup.relElementOrderSum_top`,
  `Subgroup.relElementOrderSum_map_mulEquiv`, `Subgroup.relElementOrderSum_congr`,
  `Subgroup.relElementOrderSum_conj_smul`, `Subgroup.relElementOrderSum_pos`,
  `Subgroup.card_le_relElementOrderSum`, `Subgroup.relElementOrderSum_anti`: definition, boundary
  specializations, isomorphism/conjugacy invariance, positivity, cardinality lower bound, and
  subgroup antitonicity.
* `Subgroup.relOrder_mul_natCard_zpowers_inf`, `Subgroup.relOrder_eq_orderOf_iff`,
  `Subgroup.relOrder_eq_orderOf_div_natCard_zpowers_inf`,
  `Subgroup.relOrder_eq_orderOf_div_of_finite`, `Subgroup.relOrder_le_orderOf`,
  `Subgroup.relOrder_le_orderOf_of_finite`, `Subgroup.relOrder_lt_orderOf_iff`: unconditional and
  finite-order cyclic-intersection formulas comparing `H.relOrder x` with `orderOf x`.
* `Monoid.elementOrderSum_le_of_subgroup`, `Subgroup.relElementOrderSum_eq_card_add_sum_compl`,
  `Subgroup.relElementOrderSum_eq_card_add_sum_orderOf_div`,
  `Monoid.elementOrderSum_eq_subgroup_add_sum_compl`,
  `Subgroup.relElementOrderSum_le_card_add_sub`,
  `Subgroup.relElementOrderSum_eq_card_add_sub_iff`: complement decompositions and the isolation
  characterization $\langle x \rangle \cap H = \bot$ for all $x \notin H$.
* `Subgroup.relElementOrderSum_eq_card_mul_quotient`,
  `Subgroup.card_mul_quotient_sub_one_le_elementOrderSum_sub`,
  `Subgroup.elementOrderSum_sub_eq_card_mul_quotient_sub_one_iff`: unconditional normal-subgroup
  quotient identity $\psi_H(G) = |H|\,\psi(G / H)$ and normal isolation inequality.
* `Subgroup.multiplicativeZModFour_relElementOrderSum_witness`,
  `Subgroup.permFinThree_swap_relElementOrderSum_witness`,
  `Subgroup.permFinThree_alternating_relElementOrderSum_witness`: concrete `[Nontrivial]`
  evaluations on $C_4$ and $S_3$.

## References

* Marius Tărnăuceanu, *Isolated subgroups of finite abelian groups*, arXiv:2102.04598 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### Relative Element-Order Sum and Boundary Specializations -/

section BasicProperties

/-- The relative element-order sum $\psi_H(G) = \sum_{x \in G} \mathrm{ord}_H(x)$ of a finite
group $G$ modulo a subgroup $H \le G$, equal to $0$ when $G$ is infinite. -/
noncomputable def Subgroup.relElementOrderSum {G : Type*} [Group G] (H : Subgroup G) : ℕ :=
  @dite ℕ (Finite G) (Classical.propDecidable (Finite G))
    (fun _ ↦ let _ := Fintype.ofFinite G; ∑ x : G, H.relOrder x) (fun _ ↦ 0)

/-- Definitional formula for `Subgroup.relElementOrderSum`. -/
lemma Subgroup.relElementOrderSum_def {G : Type*} [Group G] (H : Subgroup G) :
    H.relElementOrderSum =
      @dite ℕ (Finite G) (Classical.propDecidable (Finite G))
        (fun _ ↦ let _ := Fintype.ofFinite G; ∑ x : G, H.relOrder x) (fun _ ↦ 0) := rfl

/-- On a `Fintype` group $G$, `H.relElementOrderSum = ∑ x : G, H.relOrder x`. -/
theorem Subgroup.relElementOrderSum_eq_sum {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    H.relElementOrderSum = ∑ x : G, H.relOrder x := by
  rw [Subgroup.relElementOrderSum_def]; split_ifs with h
  · convert rfl
  · exact (h inferInstance).elim

/-- On an infinite group $G$, `H.relElementOrderSum = 0`. -/
@[simp, grind =]
theorem Subgroup.relElementOrderSum_of_infinite {G : Type*} [Group G] [Infinite G]
    (H : Subgroup G) : H.relElementOrderSum = 0 := by
  rw [Subgroup.relElementOrderSum_def]; split_ifs with h
  · exact (not_finite G).elim
  · rfl

/-- Modulo the trivial subgroup $\bot$, $\psi_\bot(G) = \psi(G)$ unconditionally. -/
@[simp, grind =]
theorem Subgroup.relElementOrderSum_bot (G : Type*) [Group G] :
    (⊥ : Subgroup G).relElementOrderSum = Monoid.elementOrderSum G := by
  by_cases hG : Finite G
  · let _ := Fintype.ofFinite G
    rw [Subgroup.relElementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
    simp
  · have : Infinite G := not_finite_iff_infinite.mp hG
    simp

/-- Modulo the whole group $\top$, $\psi_\top(G) = |G|$ unconditionally. -/
@[simp, grind =]
theorem Subgroup.relElementOrderSum_top (G : Type*) [Group G] :
    (⊤ : Subgroup G).relElementOrderSum = Nat.card G := by
  by_cases hG : Finite G
  · let _ := Fintype.ofFinite G
    rw [Subgroup.relElementOrderSum_eq_sum, Nat.card_eq_fintype_card]
    simp
  · have : Infinite G := not_finite_iff_infinite.mp hG
    simp

/-- Transporting $H \le G$ along $e : G \simeq^* G'$ preserves `Subgroup.relElementOrderSum`. -/
@[simp, grind =]
theorem Subgroup.relElementOrderSum_map_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (H : Subgroup G) :
    (H.map (e : G →* G')).relElementOrderSum = H.relElementOrderSum := by
  by_cases hG : Finite G
  · have : Finite G' := Finite.of_equiv G e.toEquiv
    let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite G'
    rw [Subgroup.relElementOrderSum_eq_sum, Subgroup.relElementOrderSum_eq_sum]
    exact (Fintype.sum_equiv e.toEquiv _ _ fun x ↦ (Subgroup.relOrder_map_mulEquiv e H x).symm).symm
  · have : Infinite G := not_finite_iff_infinite.mp hG
    have : Infinite G' := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    simp

/-- Isomorphism invariance of `Subgroup.relElementOrderSum` along $e : G \simeq^* G'$. -/
theorem Subgroup.relElementOrderSum_congr {G G' : Type*} [Group G] [Group G']
    (H : Subgroup G) (e : G ≃* G') :
    H.relElementOrderSum = (H.map (e : G →* G')).relElementOrderSum :=
  (Subgroup.relElementOrderSum_map_mulEquiv e H).symm

/-- Conjugating a subgroup $H \le G$ by any $g \in G$ preserves `Subgroup.relElementOrderSum`. -/
@[simp, grind =]
theorem Subgroup.relElementOrderSum_conj_smul {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    (MulAut.conj g • H).relElementOrderSum = H.relElementOrderSum :=
  Subgroup.relElementOrderSum_map_mulEquiv (MulAut.conj g) H

/-- Every element $x \in G$ of finite order has positive relative return exponent modulo $H$. -/
theorem Subgroup.relOrder_pos_of_isOfFinOrder {G : Type*} [Group G] (H : Subgroup G) {x : G}
    (hx : IsOfFinOrder x) : 0 < H.relOrder x :=
  H.relOrder_pos_iff.mpr ⟨orderOf x, hx.orderOf_pos, pow_orderOf_eq_one x ▸ H.one_mem⟩

/-- In a finite group $G$, every element $x \in G$ satisfies `0 < H.relOrder x`. -/
theorem Subgroup.relOrder_pos {G : Type*} [Group G] [Finite G] (H : Subgroup G) (x : G) :
    0 < H.relOrder x :=
  H.relOrder_pos_of_isOfFinOrder (isOfFinOrder_of_finite x)

/-- For every subgroup $H$ of a finite group $G$, `0 < H.relElementOrderSum`. -/
theorem Subgroup.relElementOrderSum_pos {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    0 < H.relElementOrderSum := by
  let _ := Fintype.ofFinite G; rw [Subgroup.relElementOrderSum_eq_sum]
  exact lt_of_lt_of_le (by simp : 0 < H.relOrder (1 : G))
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (1 : G)))

/-- For every subgroup $H$ of a finite group $G$, $|G| \le \psi_H(G)$. -/
theorem Subgroup.card_le_relElementOrderSum {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card G ≤ H.relElementOrderSum := by
  let _ := Fintype.ofFinite G
  rw [Subgroup.relElementOrderSum_eq_sum, Nat.card_eq_fintype_card]
  simpa using Finset.sum_le_sum (f := fun _ : G ↦ 1) (g := fun x : G ↦ H.relOrder x)
    (s := Finset.univ) fun x _ ↦ Nat.succ_le_of_lt (H.relOrder_pos x)

/-- Antitonicity of `Subgroup.relElementOrderSum` on finite groups: if $H \le K$, then
$\psi_K(G) \le \psi_H(G)$. -/
theorem Subgroup.relElementOrderSum_anti {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) :
    K.relElementOrderSum ≤ H.relElementOrderSum := by
  let _ := Fintype.ofFinite G
  rw [Subgroup.relElementOrderSum_eq_sum, Subgroup.relElementOrderSum_eq_sum]
  exact Finset.sum_le_sum fun x _ ↦
    Nat.le_of_dvd (H.relOrder_pos x) (Subgroup.relOrder_dvd_of_le hHK x)

end BasicProperties

/-! ### Elementwise Cyclic-Intersection Identities -/

section CyclicIntersection

/-- Unconditional cyclic-intersection product identity: for every $H \le G$ and $x \in G$,
$\mathrm{ord}_H(x) \cdot |\langle x \rangle \cap H| = \mathrm{ord}(x)$. -/
theorem Subgroup.relOrder_mul_natCard_zpowers_inf {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    H.relOrder x * Nat.card ↥(Subgroup.zpowers x ⊓ H) = orderOf x := by
  have hcard :
      Nat.card ↥((H ⊓ Subgroup.zpowers x).subgroupOf (Subgroup.zpowers x)) =
        Nat.card ↥(Subgroup.zpowers x ⊓ H) := by
    rw [inf_comm]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [Subgroup.relOrder_def, mul_comm, ← hcard, Subgroup.card_mul_index, Nat.card_zpowers]

/-- Unconditional trivial-intersection criterion: $\mathrm{ord}_H(x) = \mathrm{ord}(x)$ holds if
and only if $\langle x \rangle \cap H = \bot$. -/
theorem Subgroup.relOrder_eq_orderOf_iff {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    H.relOrder x = orderOf x ↔ Subgroup.zpowers x ⊓ H = ⊥ := by
  refine ⟨fun heq ↦ ?_, fun hbot ↦ ?_⟩
  · rcases eq_or_ne (orderOf x) 0 with h0 | hne
    · rw [inf_comm]
      exact Subgroup.inf_zpowers_eq_bot_of_relOrder_eq_zero (heq.trans h0)
    · have hfin : IsOfFinOrder x := orderOf_pos_iff.mp (Nat.pos_of_ne_zero hne)
      have : Finite ↥(Subgroup.zpowers x) := Nat.finite_of_card_ne_zero (Nat.card_zpowers x ▸ hne)
      have : Finite ↥(Subgroup.zpowers x ⊓ H) :=
        Finite.of_injective (Subgroup.inclusion inf_le_left)
          (Subgroup.inclusion_injective inf_le_left)
      have hmul := H.relOrder_mul_natCard_zpowers_inf x
      rw [heq] at hmul
      have hcard1 : Nat.card ↥(Subgroup.zpowers x ⊓ H) = 1 :=
        Nat.eq_of_mul_eq_mul_left hfin.orderOf_pos (hmul.trans (mul_one _).symm)
      exact (Subgroup.eq_bot_iff_card _).mpr hcard1
  · rw [Subgroup.relOrder_def, inf_comm, hbot, Subgroup.bot_subgroupOf, Subgroup.index_bot,
      Nat.card_zpowers]

/-- For every element $x \in G$ of finite order,
$\mathrm{ord}_H(x) = \mathrm{ord}(x) / |\langle x \rangle \cap H|$. -/
theorem Subgroup.relOrder_eq_orderOf_div_natCard_zpowers_inf {G : Type*} [Group G]
    (H : Subgroup G) {x : G} (hx : IsOfFinOrder x) :
    H.relOrder x = orderOf x / Nat.card ↥(Subgroup.zpowers x ⊓ H) := by
  have : Finite ↥(Subgroup.zpowers x) :=
    Nat.finite_of_card_ne_zero (Nat.card_zpowers x ▸ hx.orderOf_pos.ne')
  have : Finite ↥(Subgroup.zpowers x ⊓ H) :=
    Finite.of_injective (Subgroup.inclusion inf_le_left)
      (Subgroup.inclusion_injective inf_le_left)
  rw [← H.relOrder_mul_natCard_zpowers_inf x, Nat.mul_div_cancel _ Nat.card_pos]

/-- In a finite group $G$, $\mathrm{ord}_H(x) = \mathrm{ord}(x) / |\langle x \rangle \cap H|$ for
every $x \in G$. -/
theorem Subgroup.relOrder_eq_orderOf_div_of_finite {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (x : G) :
    H.relOrder x = orderOf x / Nat.card ↥(Subgroup.zpowers x ⊓ H) :=
  H.relOrder_eq_orderOf_div_natCard_zpowers_inf (isOfFinOrder_of_finite x)

/-- For every element $x \in G$ of finite order, $\mathrm{ord}_H(x) \le \mathrm{ord}(x)$. -/
theorem Subgroup.relOrder_le_orderOf {G : Type*} [Group G] (H : Subgroup G) {x : G}
    (hx : IsOfFinOrder x) : H.relOrder x ≤ orderOf x :=
  Nat.le_of_dvd hx.orderOf_pos (H.relOrder_dvd_orderOf x)

/-- In a finite group $G$, $\mathrm{ord}_H(x) \le \mathrm{ord}(x)$ for every $x \in G$. -/
theorem Subgroup.relOrder_le_orderOf_of_finite {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (x : G) : H.relOrder x ≤ orderOf x :=
  H.relOrder_le_orderOf (isOfFinOrder_of_finite x)

/-- For an element $x \in G$ of finite order, $\mathrm{ord}_H(x) < \mathrm{ord}(x)$ holds if and
only if $\langle x \rangle \cap H \neq \bot$. -/
theorem Subgroup.relOrder_lt_orderOf_iff {G : Type*} [Group G] (H : Subgroup G) {x : G}
    (hx : IsOfFinOrder x) :
    H.relOrder x < orderOf x ↔ Subgroup.zpowers x ⊓ H ≠ ⊥ := by
  rw [lt_iff_le_and_ne, and_iff_right (H.relOrder_le_orderOf hx), Ne, H.relOrder_eq_orderOf_iff]

end CyclicIntersection

/-! ### Complement Partition, Isolation Criterion, and Normal Quotient Formula -/

section ComplementAndNormal

/-- Every subgroup $H$ of a finite group $G$ satisfies $\psi(H) \le \psi(G)$. -/
theorem Monoid.elementOrderSum_le_of_subgroup {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Monoid.elementOrderSum H ≤ Monoid.elementOrderSum G :=
  Monoid.elementOrderSum_le_of_injective H.subtype H.subtype_injective

/-- Complement partition for `Subgroup.relElementOrderSum` on a finite group:
$\psi_H(G) = |H| + \sum_{x \in G \setminus H} \mathrm{ord}_H(x)$. -/
theorem Subgroup.relElementOrderSum_eq_card_add_sum_compl {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] :
    H.relElementOrderSum =
      Nat.card H + ∑ x ∈ Finset.univ.filter (· ∉ H), H.relOrder x := by
  rw [Subgroup.relElementOrderSum_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H) (fun x : G ↦ H.relOrder x)]
  congr 1
  rw [Finset.sum_congr rfl fun x hx ↦ H.relOrder_of_mem (Finset.mem_filter.mp hx).2,
    Finset.sum_const, smul_eq_mul, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Complement cyclic-intersection formula on a finite group:
$\psi_H(G) = |H| + \sum_{x \in G \setminus H} \mathrm{ord}(x) / |\langle x \rangle \cap H|$. -/
theorem Subgroup.relElementOrderSum_eq_card_add_sum_orderOf_div {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] :
    H.relElementOrderSum =
      Nat.card H +
        ∑ x ∈ Finset.univ.filter (· ∉ H),
          orderOf x / Nat.card ↥(Subgroup.zpowers x ⊓ H) := by
  rw [Subgroup.relElementOrderSum_eq_card_add_sum_compl]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ H.relOrder_eq_orderOf_div_of_finite x

/-- Complement partition for `Monoid.elementOrderSum` along a subgroup $H \le G$:
$\psi(G) = \psi(H) + \sum_{x \in G \setminus H} \mathrm{ord}(x)$. -/
theorem Monoid.elementOrderSum_eq_subgroup_add_sum_compl {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] :
    Monoid.elementOrderSum G =
      Monoid.elementOrderSum H + ∑ x ∈ Finset.univ.filter (· ∉ H), orderOf x := by
  rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H) (fun x : G ↦ orderOf x)]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (fun _ ↦ Finset.mem_filter_univ _)
    (fun x : G ↦ orderOf x)]
  exact Finset.sum_congr rfl fun x _ ↦ Subgroup.orderOf_coe x

/-- For every subgroup $H$ of a finite group $G$,
$\psi_H(G) \le |H| + \psi(G) - \psi(H)$. -/
theorem Subgroup.relElementOrderSum_le_card_add_sub {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    H.relElementOrderSum ≤
      Nat.card H + Monoid.elementOrderSum G - Monoid.elementOrderSum H := by
  classical
  let _ := Fintype.ofFinite G
  rw [Subgroup.relElementOrderSum_eq_card_add_sum_compl,
    Monoid.elementOrderSum_eq_subgroup_add_sum_compl H,
    ← add_assoc, add_comm (Nat.card H) (Monoid.elementOrderSum H), add_assoc,
    Nat.add_sub_cancel_left]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun x _ ↦ H.relOrder_le_orderOf_of_finite x) _

/-- Isolation characterization on a finite group $G$: equality
$\psi_H(G) = |H| + \psi(G) - \psi(H)$ holds if and only if $\langle x \rangle \cap H = \bot$ for
every $x \in G \setminus H$. -/
theorem Subgroup.relElementOrderSum_eq_card_add_sub_iff {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    H.relElementOrderSum =
      Nat.card H + Monoid.elementOrderSum G - Monoid.elementOrderSum H ↔
      ∀ x : G, x ∉ H → Subgroup.zpowers x ⊓ H = ⊥ := by
  classical
  let _ := Fintype.ofFinite G
  rw [Subgroup.relElementOrderSum_eq_card_add_sum_compl,
    Monoid.elementOrderSum_eq_subgroup_add_sum_compl H,
    ← add_assoc, add_comm (Nat.card H) (Monoid.elementOrderSum H), add_assoc,
    Nat.add_sub_cancel_left, add_right_inj,
    Finset.sum_eq_sum_iff_of_le fun x _ ↦ H.relOrder_le_orderOf_of_finite x]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, H.relOrder_eq_orderOf_iff]

/-- Unconditional normal-subgroup quotient identity: for every group $G$ and normal subgroup
$H \unlhd G$, $\psi_H(G) = |H|\,\psi(G / H)$. -/
theorem Subgroup.relElementOrderSum_eq_card_mul_quotient {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] :
    H.relElementOrderSum = Nat.card H * Monoid.elementOrderSum (G ⧸ H) := by
  by_cases hG : Finite G
  · classical
    let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H; let _ := Fintype.ofFinite (G ⧸ H)
    rw [Subgroup.relElementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
    simp_rw [H.relOrder_eq_orderOf_quotientMk]
    rw [← Finset.sum_fiberwise Finset.univ (fun x : G ↦ (x : G ⧸ H))
      (fun x : G ↦ orderOf (x : G ⧸ H)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Finset.sum_congr rfl fun x hx ↦ congrArg orderOf (Finset.mem_filter.mp hx).2,
      Finset.sum_const, smul_eq_mul]
    congr 1
    have himg :
        Finset.univ.filter (fun x : G ↦ (x : G ⧸ H) = (y : G ⧸ H)) =
          Finset.univ.image (fun h : H ↦ y * (h : G)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hxy ↦ ?_, ?_⟩
      · have hmem : y⁻¹ * x ∈ H := QuotientGroup.eq.mp hxy.symm
        exact ⟨⟨y⁻¹ * x, hmem⟩, mul_inv_cancel_left y x⟩
      · rintro ⟨h, rfl⟩
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h.val).mpr h.property, mul_one]
    rw [himg, Finset.card_image_of_injective _
      (fun a b hab ↦ Subtype.ext (mul_left_cancel hab)), Finset.card_univ,
      Nat.card_eq_fintype_card]
  · have : Infinite G := not_finite_iff_infinite.mp hG
    rw [Subgroup.relElementOrderSum_of_infinite]
    by_cases hH : Finite H
    · by_cases hQ : Finite (G ⧸ H)
      · exfalso; apply hG
        refine Nat.finite_of_card_ne_zero ?_
        rw [← H.card_mul_index, Subgroup.index_eq_card]
        exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
      · have : Infinite (G ⧸ H) := not_finite_iff_infinite.mp hQ
        simp
    · have : Infinite H := not_finite_iff_infinite.mp hH
      simp

/-- Normal isolation inequality: for every finite group $G$ and normal subgroup $H \unlhd G$,
$|H|(\psi(G / H) - 1) \le \psi(G) - \psi(H)$. -/
theorem Subgroup.card_mul_quotient_sub_one_le_elementOrderSum_sub {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] :
    Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) ≤
      Monoid.elementOrderSum G - Monoid.elementOrderSum H := by
  have hQ : 1 ≤ Monoid.elementOrderSum (G ⧸ H) := Monoid.elementOrderSum_pos (G ⧸ H)
  have hHG : Monoid.elementOrderSum H ≤ Monoid.elementOrderSum G :=
    Monoid.elementOrderSum_le_of_subgroup H
  have hle := H.relElementOrderSum_le_card_add_sub
  rw [H.relElementOrderSum_eq_card_mul_quotient, Nat.add_sub_assoc hHG] at hle
  have hsplit :
      Nat.card H * Monoid.elementOrderSum (G ⧸ H) =
        Nat.card H + Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hQ, mul_add, mul_one]
  rw [hsplit] at hle
  exact Nat.le_of_add_le_add_left hle

/-- Normal isolation equality criterion: for a finite group $G$ and normal subgroup $H \unlhd G$,
$\psi(G) - \psi(H) = |H|(\psi(G / H) - 1)$ holds if and only if $\langle x \rangle \cap H = \bot$
for every $x \in G \setminus H$. -/
theorem Subgroup.elementOrderSum_sub_eq_card_mul_quotient_sub_one_iff {G : Type*} [Group G]
    [Finite G] {H : Subgroup G} [H.Normal] :
    Monoid.elementOrderSum G - Monoid.elementOrderSum H =
      Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) ↔
      ∀ x : G, x ∉ H → Subgroup.zpowers x ⊓ H = ⊥ := by
  have hQ : 1 ≤ Monoid.elementOrderSum (G ⧸ H) := Monoid.elementOrderSum_pos (G ⧸ H)
  have hHG : Monoid.elementOrderSum H ≤ Monoid.elementOrderSum G :=
    Monoid.elementOrderSum_le_of_subgroup H
  have hsplit :
      Nat.card H * Monoid.elementOrderSum (G ⧸ H) =
        Nat.card H + Nat.card H * (Monoid.elementOrderSum (G ⧸ H) - 1) := by
    conv_lhs => rw [← Nat.add_sub_of_le hQ, mul_add, mul_one]
  rw [← H.relElementOrderSum_eq_card_add_sub_iff, H.relElementOrderSum_eq_card_mul_quotient,
    hsplit, Nat.add_sub_assoc hHG, add_right_inj, eq_comm]

end ComplementAndNormal

/-! ### Concrete `[Nontrivial]` Benchmark Evaluations -/

section ConcreteWitnesses

/-- Concrete `[Nontrivial]` witness on $C_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$
modulo its order-$2$ subgroup $H = \langle g^2 \rangle$:
$\psi_H(C_4) = 6 < 10 = |H| + \psi(C_4) - \psi(H)$ and
$|H|(\psi(C_4 / H) - 1) = 4 < 8 = \psi(C_4) - \psi(H)$. -/
theorem Subgroup.multiplicativeZModFour_relElementOrderSum_witness :
    let H : Subgroup (Multiplicative (ZMod 4)) :=
      Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    Nontrivial (Multiplicative (ZMod 4)) ∧
      Nat.card H = 2 ∧
      Monoid.elementOrderSum H = 3 ∧
      Monoid.elementOrderSum (Multiplicative (ZMod 4)) = 11 ∧
      H.relElementOrderSum = 6 ∧
      H.relElementOrderSum <
        Nat.card H + Monoid.elementOrderSum (Multiplicative (ZMod 4)) -
          Monoid.elementOrderSum H ∧
      Nat.card H * (Monoid.elementOrderSum (Multiplicative (ZMod 4) ⧸ H) - 1) = 4 ∧
      Nat.card H * (Monoid.elementOrderSum (Multiplicative (ZMod 4) ⧸ H) - 1) <
        Monoid.elementOrderSum (Multiplicative (ZMod 4)) - Monoid.elementOrderSum H := by
  dsimp only
  set a : Multiplicative (ZMod 4) := Multiplicative.ofAdd (2 : ZMod 4)
  set H : Subgroup (Multiplicative (ZMod 4)) := Subgroup.zpowers a
  have ha2 : a ^ 2 = 1 := by rw [sq, ← ofAdd_add]; rfl
  have ha_ne1 : a ≠ 1 := fun h ↦ absurd (Multiplicative.toAdd.congr_arg h) (by decide)
  have ha_ord : orderOf a = 2 := orderOf_eq_prime ha2 ha_ne1
  have hcardH : Nat.card H = 2 := by rw [Nat.card_zpowers, ha_ord]
  have hpsiH : Monoid.elementOrderSum H = 3 := by
    rw [IsCyclic.elementOrderSum_eq H, hcardH, Nat.cyclicElementOrderSum_two]
  have hpsiG : Monoid.elementOrderSum (Multiplicative (ZMod 4)) = 11 := by
    rw [← Nat.cyclicElementOrderSum_def]
    simpa using Nat.prime_two.cyclicElementOrderSum_pow 2
  have hcardQ : Nat.card (Multiplicative (ZMod 4) ⧸ H) = 2 := by
    have hmul := H.card_mul_index
    rw [hcardH, Subgroup.index_eq_card] at hmul
    have hcardG : Nat.card (Multiplicative (ZMod 4)) = 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    omega
  have : IsCyclic (Multiplicative (ZMod 4) ⧸ H) :=
    isCyclic_of_prime_card hcardQ
  have hpsiQ : Monoid.elementOrderSum (Multiplicative (ZMod 4) ⧸ H) = 3 := by
    rw [IsCyclic.elementOrderSum_eq, hcardQ, Nat.cyclicElementOrderSum_two]
  have hrel : H.relElementOrderSum = 6 := by
    rw [H.relElementOrderSum_eq_card_mul_quotient, hcardH, hpsiQ]
  have hnt : Nontrivial (Multiplicative (ZMod 4)) := ⟨⟨a, 1, ha_ne1⟩⟩
  refine ⟨hnt, hcardH, hpsiH, hpsiG, hrel, ?_, ?_, ?_⟩
  · rw [hrel, hcardH, hpsiG, hpsiH]; omega
  · rw [hcardH, hpsiQ]
  · rw [hcardH, hpsiQ, hpsiG, hpsiH]; omega

/-- Concrete `[Nontrivial]` witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$ modulo the non-normal
transposition subgroup $T = \langle (0\;1) \rangle$: $\neg T.\mathrm{Normal}$ and equality holds in
$\psi_T(S_3) = 12 = |T| + \psi(S_3) - \psi(T)$. -/
theorem Subgroup.permFinThree_swap_relElementOrderSum_witness :
    let T : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ¬ T.Normal ∧
      Nat.card T = 2 ∧
      Monoid.elementOrderSum T = 3 ∧
      T.relElementOrderSum = 12 ∧
      T.relElementOrderSum =
        Nat.card T + Monoid.elementOrderSum (Equiv.Perm (Fin 3)) - Monoid.elementOrderSum T := by
  dsimp only
  set s : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  set T : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers s
  have hstab : T = MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) :=
    (TauCeti.stabilizer_perm_fin_three_eq_zpowers 2).symm
  have hnotNorm : ¬ T.Normal := hstab ▸ TauCeti.not_normal_stabilizer_perm_fin_three 2
  have hcardT : Nat.card T = 2 := hstab ▸ TauCeti.card_stabilizer_perm_fin_three 2
  have hpsiT : Monoid.elementOrderSum T = 3 := by
    rw [IsCyclic.elementOrderSum_eq T, hcardT, Nat.cyclicElementOrderSum_two]
  have hdisjAT : Disjoint (alternatingGroup (Fin 3)) T :=
    hstab ▸ (TauCeti.isComplement'_alternatingGroup_stabilizer_perm_fin_three 2).disjoint
  have hswap_case : ∀ a b : Fin 3, Equiv.swap a b ∉ T →
      Subgroup.zpowers (Equiv.swap a b) ⊓ T = ⊥ := fun a b hnot ↦ by
    by_contra hne
    have hcard_inf_dvd : Nat.card ↥(Subgroup.zpowers (Equiv.swap a b) ⊓ T) ∣ 2 := by
      have hd := Subgroup.card_dvd_of_le (inf_le_right : Subgroup.zpowers (Equiv.swap a b) ⊓ T ≤ T)
      rwa [hcardT] at hd
    have hcard_inf_ne1 : Nat.card ↥(Subgroup.zpowers (Equiv.swap a b) ⊓ T) ≠ 1 :=
      fun h1 ↦ hne ((Subgroup.eq_bot_iff_card _).mpr h1)
    have hcard_inf2 : Nat.card ↥(Subgroup.zpowers (Equiv.swap a b) ⊓ T) = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp hcard_inf_dvd).resolve_left hcard_inf_ne1
    have hsq : (Equiv.swap a b) ^ 2 = 1 := by rw [sq, Equiv.swap_mul_self]
    have hle2 : Nat.card ↥(Subgroup.zpowers (Equiv.swap a b)) ≤ 2 := by
      rw [Nat.card_zpowers]; exact orderOf_le_of_pow_eq_one two_pos hsq
    have heq_left : Subgroup.zpowers (Equiv.swap a b) ⊓ T = Subgroup.zpowers (Equiv.swap a b) :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (hcard_inf2 ▸ hle2)
    have heq_right : Subgroup.zpowers (Equiv.swap a b) ⊓ T = T :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hcard_inf2, hcardT])
    exact hnot (heq_right ▸ heq_left.symm ▸ Subgroup.mem_zpowers _)
  have hiso : ∀ σ : Equiv.Perm (Fin 3), σ ∉ T → Subgroup.zpowers σ ⊓ T = ⊥ := by
    intro σ hσ
    rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | hrot | hrot_inv
    · exact (hσ (Subgroup.one_mem T)).elim
    · exact (hσ (Subgroup.mem_zpowers s)).elim
    · exact hswap_case 1 2 hσ
    · exact hswap_case 0 2 hσ
    · have hrotA : finRotate 3 ∈ alternatingGroup (Fin 3) := by
        rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]; rfl
      rw [hrot]
      exact eq_bot_iff.mpr
        ((inf_le_inf_right T (Subgroup.zpowers_le.mpr hrotA)).trans hdisjAT.le_bot)
    · have hrotA : (finRotate 3)⁻¹ ∈ alternatingGroup (Fin 3) := by
        refine Subgroup.inv_mem _ ?_
        rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]; rfl
      rw [hrot_inv]
      exact eq_bot_iff.mpr
        ((inf_le_inf_right T (Subgroup.zpowers_le.mpr hrotA)).trans hdisjAT.le_bot)
  have heq := (T.relElementOrderSum_eq_card_add_sub_iff).mpr hiso
  have hpsiG := Group.elementOrderSum_perm_fin_three
  refine ⟨inferInstance, hnotNorm, hcardT, hpsiT, ?_, heq⟩
  rw [heq, hcardT, hpsiG, hpsiT]

/-- Concrete `[Nontrivial]` witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$ modulo the normal
alternating subgroup $A_3$: $\psi_{A_3}(S_3) = 9 = |A_3|\,\psi(S_3 / A_3)$ and
$\psi(S_3) - \psi(A_3) = 6 = |A_3|(\psi(S_3 / A_3) - 1)$. -/
theorem Subgroup.permFinThree_alternating_relElementOrderSum_witness :
    let A : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      A.Normal ∧
      Nat.card A = 3 ∧
      Monoid.elementOrderSum A = 7 ∧
      Monoid.elementOrderSum (Equiv.Perm (Fin 3) ⧸ A) = 3 ∧
      A.relElementOrderSum = 9 ∧
      Monoid.elementOrderSum (Equiv.Perm (Fin 3)) - Monoid.elementOrderSum A =
        Nat.card A * (Monoid.elementOrderSum (Equiv.Perm (Fin 3) ⧸ A) - 1) := by
  dsimp only
  set A : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hcardA : Nat.card A = 3 := TauCeti.card_alternatingGroup_fin_three
  have : IsCyclic A := isCyclic_of_prime_card hcardA
  have hpsiA : Monoid.elementOrderSum A = 7 := by
    rw [IsCyclic.elementOrderSum_eq A, hcardA, Nat.cyclicElementOrderSum_three]
  have hcardQ : Nat.card (Equiv.Perm (Fin 3) ⧸ A) = 2 := by
    have hmul := A.card_mul_index
    rw [hcardA, hcardG, Subgroup.index_eq_card] at hmul
    omega
  have : IsCyclic (Equiv.Perm (Fin 3) ⧸ A) := isCyclic_of_prime_card hcardQ
  have hpsiQ : Monoid.elementOrderSum (Equiv.Perm (Fin 3) ⧸ A) = 3 := by
    rw [IsCyclic.elementOrderSum_eq, hcardQ, Nat.cyclicElementOrderSum_two]
  have hrel : A.relElementOrderSum = 9 := by
    rw [A.relElementOrderSum_eq_card_mul_quotient, hcardA, hpsiQ]
  have hpsiG := Group.elementOrderSum_perm_fin_three
  refine ⟨inferInstance, inferInstance, hcardA, hpsiA, hpsiQ, hrel, ?_⟩
  rw [hpsiG, hpsiA, hcardA, hpsiQ]

end ConcreteWitnesses
