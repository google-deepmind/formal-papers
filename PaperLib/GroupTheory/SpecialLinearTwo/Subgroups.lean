module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Borel
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Normal Subgroups, Ribet's Lemma, Unipotent Structure, and Non-Split Cartan Torus of `SL(2, k)`

This module develops foundational subgroup structure of $\mathrm{SL}(2, k)$ and $\mathrm{PSL}(2, k)$
over fields $k$, together with Ribet's lemma for finite products of perfect groups:

1. **Normal subgroup trichotomy and non-simplicity**: over any field $k$ containing a nonzero
   element whose square is not $1$ (in particular any infinite field or any finite field with
   $\lvert k \rvert \ge 4$), every normal subgroup of $\mathrm{SL}(2, k)$ is $\{1\}$,
   $Z(\mathrm{SL}(2, k)) = \{\pm I\}$, or $\mathrm{SL}(2, k)$. In odd characteristic,
   $\mathrm{SL}(2, k)$ is never simple and is not isomorphic to $\mathrm{PSL}(2, k')$ when
   $\lvert k' \rvert \ge 4$.
2. **Ribet's lemma**: if $G_1, \dots, G_n$ are perfect groups and $H \le \prod_i G_i$ projects
   surjectively onto every pair $G_i \times G_j$ ($i \ne j$) and every single factor $G_i$, then
   $H = \prod_i G_i$.
3. **Cardinality, unipotent subgroups, and Sylow $p$-subgroups**: exact order
   $\lvert \mathrm{SL}(2, k) \rvert = q(q^2 - 1)$ and
   $\lvert \mathrm{PSL}(2, k) \rvert = q(q^2 - 1) / 2$ (odd characteristic), upper and lower
   unipotent subgroups, and classification of finite $p$-subgroups and Sylow $p$-subgroups of
   $\mathrm{PSL}(2, k)$ via fixed points on $\mathbb{P}^1(k)$.
4. **Non-split Cartan sharpness witness**: for every prime $p \equiv 3 \pmod{4}$, the norm-one
   torus $\mathrm{SO}_2(\mathbb{F}_p) \le \mathrm{SL}(2, \mathbb{F}_p)$ has order $p + 1$,
   $\mathbb{F}_p$ has no proper subfields, and every subgroup of $\mathrm{SO}_2(\mathbb{F}_p)$
   conjugate in $\mathrm{GL}(2, \mathbb{F}_p)$ to upper-triangular matrices has order at most $2$
   (hence index at least $(p + 1) / 2 \to \infty$), proving that Dickson's bounded-index Borel
   alternative genuinely requires passing to an extension field such as $\overline{k}$.

## Main declarations

* `Matrix.SpecialLinearGroup.eq_bot_or_eq_center_or_eq_top_of_normal`,
  `Matrix.SpecialLinearGroup.eq_bot_or_eq_center_or_eq_top_of_four_le_natCard`,
  `Matrix.SpecialLinearGroup.eq_bot_or_eq_center_or_eq_top_of_five_le_card`,
  `Matrix.SpecialLinearGroup.commutator_eq_top_of_five_le_card`,
  `Matrix.SpecialLinearGroup.not_isSimpleGroup_of_two_ne_zero`,
  `Matrix.SpecialLinearGroup.isEmpty_mulEquiv_psl2`.
* `Subgroup.eq_top_of_surjective_pair_of_commutator_eq_top`,
  `Subgroup.eq_top_of_surjective_pair_of_commutator_eq_top_of_nontrivial`.
* `Matrix.SpecialLinearGroup.natCard_fin_two`,
  `Matrix.SpecialLinearGroup.upperUnipotent`, `Matrix.SpecialLinearGroup.lowerUnipotent`,
  `Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_of_two_ne_zero`,
  `Matrix.ProjectiveSpecialLinearGroup.upperUnipotent`,
  `Matrix.ProjectiveSpecialLinearGroup.lowerUnipotent`,
  `Matrix.ProjectiveSpecialLinearGroup.isParabolic_of_pow_char_pow_eq_one`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_conj_le_upperUnipotent_of_isPGroup`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_conj_eq_upperUnipotent_of_natCard`.
* `Matrix.SpecialLinearGroup.nonSplitCartanZMod`,
  `Matrix.SpecialLinearGroup.natCard_nonSplitCartanZMod`,
  `Matrix.SpecialLinearGroup.natCard_le_two_of_conj_borel_nonSplitCartanZMod`,
  `Matrix.SpecialLinearGroup.exists_proper_subgroup_no_bounded_index_conj_borel_over_base_field`.

## References

* Marco Barbieri, Pablo Spiga, *On the proportion of derangements and on suborbits in finite
  transitive groups*, arXiv:2402.05089 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped MatrixGroups commutatorElement
open OnePoint

/-! ### 1. Normal subgroups of `SL(2, k)` and non-simplicity -/

namespace Matrix.SpecialLinearGroup

section NormalSubgroups

/-- Over any field `k` containing a nonzero element `a` with `a ^ 2 ≠ 1`, every normal subgroup
`N` of `SL(2, k)` is either trivial, the center `{±1}`, or all of `SL(2, k)`. -/
theorem eq_bot_or_eq_center_or_eq_top_of_normal {k : Type*} [Field k] {a : k}
    (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) (N : Subgroup SL(2, k)) [hN : N.Normal] :
    N = ⊥ ∨ N = Subgroup.center SL(2, k) ∨ N = ⊤ := by
  let π := QuotientGroup.mk' (Subgroup.center SL(2, k))
  have : IsSimpleGroup PSL(2, k) :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_sq_ne_one ha hasq
  have hnorm : (N.map π).Normal := hN.map π (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map π) with hbot | htop
  · have hle : N ≤ Subgroup.center SL(2, k) := by
      intro g hg
      have h1 : π g = 1 := by
        have hmem : π g ∈ N.map π := Subgroup.mem_map_of_mem π hg
        rwa [hbot, Subgroup.mem_bot] at hmem
      rwa [← QuotientGroup.ker_mk' (Subgroup.center SL(2, k))]
    by_cases hneg : (-1 : SL(2, k)) ∈ N
    · right; left
      refine le_antisymm hle fun g hg ↦ ?_
      rcases mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
      · exact N.one_mem
      · exact hneg
    · left
      refine eq_bot_iff.mpr fun g hg ↦ ?_
      rcases mem_center_iff_eq_one_or_eq_neg_one.mp (hle hg) with rfl | rfl
      · exact Subgroup.mem_bot.mpr rfl
      · exact absurd hg hneg
  · right; right
    have hcomm : _root_.commutator SL(2, k) ≤ N := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      have hx_mem : π x ∈ N.map π := by rw [htop]; trivial
      have hy_mem : π y ∈ N.map π := by rw [htop]; trivial
      obtain ⟨n₁, hn₁, hπx⟩ := Subgroup.mem_map.mp hx_mem
      obtain ⟨n₂, hn₂, hπy⟩ := Subgroup.mem_map.mp hy_mem
      have hzx : n₁⁻¹ * x ∈ Subgroup.center SL(2, k) := QuotientGroup.eq.mp hπx
      have hzy : n₂⁻¹ * y ∈ Subgroup.center SL(2, k) := QuotientGroup.eq.mp hπy
      set z₁ : SL(2, k) := n₁⁻¹ * x
      set z₂ : SL(2, k) := n₂⁻¹ * y
      have hx_eq : x = n₁ * z₁ := (mul_inv_cancel_left n₁ x).symm
      have hy_eq : y = n₂ * z₂ := (mul_inv_cancel_left n₂ y).symm
      have hz₁ : ∀ w : SL(2, k), w * z₁ = z₁ * w := fun w ↦ Subgroup.mem_center_iff.mp hzx w
      have hz₂ : ∀ w : SL(2, k), w * z₂ = z₂ * w := fun w ↦ Subgroup.mem_center_iff.mp hzy w
      have hz₁i : ∀ w : SL(2, k), w * z₁⁻¹ = z₁⁻¹ * w := fun w ↦
        Subgroup.mem_center_iff.mp ((Subgroup.center SL(2, k)).inv_mem hzx) w
      have hz₂i : ∀ w : SL(2, k), w * z₂⁻¹ = z₂⁻¹ * w := fun w ↦
        Subgroup.mem_center_iff.mp ((Subgroup.center SL(2, k)).inv_mem hzy) w
      have hcomm_eq : ⁅x, y⁆ = ⁅n₁, n₂⁆ := by
        rw [hx_eq, hy_eq, commutatorElement_def, commutatorElement_def,
          _root_.mul_inv_rev n₁ z₁, _root_.mul_inv_rev n₂ z₂]
        calc n₁ * z₁ * (n₂ * z₂) * (z₁⁻¹ * n₁⁻¹) * (z₂⁻¹ * n₂⁻¹)
            = n₁ * (z₁ * n₂) * z₂ * z₁⁻¹ * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by group
          _ = n₁ * (n₂ * z₁) * z₂ * z₁⁻¹ * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by rw [← hz₁ n₂]
          _ = n₁ * n₂ * z₁ * (z₂ * z₁⁻¹) * (n₁⁻¹ * z₂⁻¹) * n₂⁻¹ := by group
          _ = n₁ * n₂ * z₁ * (z₁⁻¹ * z₂) * (z₂⁻¹ * n₁⁻¹) * n₂⁻¹ := by rw [hz₁i z₂, hz₂i n₁⁻¹]
          _ = n₁ * n₂ * (z₁ * z₁⁻¹) * (z₂ * z₂⁻¹) * n₁⁻¹ * n₂⁻¹ := by group
          _ = n₁ * n₂ * n₁⁻¹ * n₂⁻¹ := by simp
      rw [hcomm_eq, commutatorElement_def]
      exact N.mul_mem (N.mul_mem (N.mul_mem hn₁ hn₂) (N.inv_mem hn₁)) (N.inv_mem hn₂)
    exact eq_top_iff.mpr ((commutator_eq_top ha hasq).symm.le.trans hcomm)

/-- Over any field `k` with `4 ≤ Nat.card k`, every normal subgroup of `SL(2, k)` is `⊥`,
`Subgroup.center SL(2, k)`, or `⊤`. -/
theorem eq_bot_or_eq_center_or_eq_top_of_four_le_natCard {k : Type*} [Field k]
    (hk : 4 ≤ Nat.card k) (N : Subgroup SL(2, k)) [N.Normal] :
    N = ⊥ ∨ N = Subgroup.center SL(2, k) ∨ N = ⊤ := by
  classical
  have h1 : ∃ a : k, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
    by_contra! hall
    have hfin : Finite k := by
      by_contra hinf
      have : Infinite k := not_finite_iff_infinite.mp hinf
      rw [Nat.card_eq_zero_of_infinite] at hk
      omega
    let _ : Fintype k := Fintype.ofFinite k
    have hsub : (Finset.univ : Finset k) ⊆ {0, 1, -1} := by
      intro x _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr (sq_eq_one_iff.mp (hall x hx))
    have hcard : Nat.card k ≤ 3 := by
      calc Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
        _ ≤ ({0, 1, -1} : Finset k).card := Finset.card_le_card hsub
        _ ≤ 3 := (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  obtain ⟨a, ha, hasq⟩ := h1
  exact eq_bot_or_eq_center_or_eq_top_of_normal ha hasq N

/-- Over any finite field `k` with `5 ≤ Fintype.card k`, every normal subgroup of `SL(2, k)` is
`⊥`, `Subgroup.center SL(2, k)`, or `⊤`. -/
theorem eq_bot_or_eq_center_or_eq_top_of_five_le_card {k : Type*} [Field k] [Fintype k]
    (hk : 5 ≤ Fintype.card k) (N : Subgroup SL(2, k)) [N.Normal] :
    N = ⊥ ∨ N = Subgroup.center SL(2, k) ∨ N = ⊤ :=
  eq_bot_or_eq_center_or_eq_top_of_four_le_natCard
    (by rw [Nat.card_eq_fintype_card]; omega) N

/-- Over any finite field `k` with `5 ≤ Fintype.card k`, `SL(2, k)` is perfect. -/
theorem commutator_eq_top_of_five_le_card {k : Type*} [Field k] [Fintype k]
    (hk : 5 ≤ Fintype.card k) :
    _root_.commutator SL(2, k) = ⊤ :=
  commutator_eq_top_of_four_le_natCard (by rw [Nat.card_eq_fintype_card]; omega)

/-- Over any field `k` of characteristic different from `2`, `SL(2, k)` is not simple, because its
center `{±1}` is a proper nontrivial normal subgroup. -/
theorem not_isSimpleGroup_of_two_ne_zero {k : Type*} [Field k] [NeZero (2 : k)] :
    ¬ IsSimpleGroup SL(2, k) := by
  intro hsimp
  have h2ne : (2 : k) ≠ 0 := NeZero.ne 2
  have hneg_ne : (-1 : SL(2, k)) ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : SL(2, k) ↦ (M : Matrix (Fin 2) (Fin 2) k) 0 0) h
    simp only [coe_neg, coe_one, Matrix.neg_apply, Matrix.one_apply_eq] at h00
    exact h2ne (by linear_combination -h00)
  have hcent_ne_bot : Subgroup.center SL(2, k) ≠ ⊥ := by
    intro hbot
    have hmem : (-1 : SL(2, k)) ∈ Subgroup.center SL(2, k) :=
      mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hneg_ne hmem
  have hcent_ne_top : Subgroup.center SL(2, k) ≠ ⊤ := by
    intro htop
    have hmem : transvection (zero_ne_one' (Fin 2)) (1 : k) ∈ Subgroup.center SL(2, k) := by
      rw [htop]; trivial
    rcases mem_center_iff_eq_one_or_eq_neg_one.mp hmem with h1 | hneg
    · have h01 := congrArg (fun M : SL(2, k) ↦ (M : Matrix (Fin 2) (Fin 2) k) 0 1) h1
      simp at h01
    · have h01 := congrArg (fun M : SL(2, k) ↦ (M : Matrix (Fin 2) (Fin 2) k) 0 1) hneg
      simp at h01
  rcases hsimp.eq_bot_or_eq_top_of_normal (Subgroup.center SL(2, k)) with hbot | htop
  · exact hcent_ne_bot hbot
  · exact hcent_ne_top htop

/-- For any field `k₁` of characteristic different from `2` and any field `k₂` with
`4 ≤ Nat.card k₂`, `SL(2, k₁)` is not isomorphic to `PSL(2, k₂)`. -/
theorem isEmpty_mulEquiv_psl2 {k₁ k₂ : Type*} [Field k₁] [NeZero (2 : k₁)]
    [Field k₂] (hk₂ : 4 ≤ Nat.card k₂) :
    IsEmpty (SL(2, k₁) ≃* PSL(2, k₂)) := by
  refine ⟨fun e ↦ not_isSimpleGroup_of_two_ne_zero (k := k₁) ?_⟩
  have hsimp : IsSimpleGroup PSL(2, k₂) :=
    Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard hk₂
  have : Nontrivial PSL(2, k₂) := hsimp.toNontrivial
  have : Nontrivial SL(2, k₁) := e.surjective.nontrivial
  refine ⟨fun H hH ↦ ?_⟩
  have hmap_norm : (H.map e.toMonoidHom).Normal := hH.map e.toMonoidHom e.surjective
  rcases hsimp.eq_bot_or_eq_top_of_normal (H.map e.toMonoidHom) with hbot | htop
  · left
    refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_
    have hex : e x ∈ H.map e.toMonoidHom := Subgroup.mem_map_of_mem e.toMonoidHom hx
    rw [hbot, Subgroup.mem_bot] at hex
    exact (map_eq_one_iff e e.injective).mp hex
  · right
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hex : e x ∈ H.map e.toMonoidHom := by rw [htop]; trivial
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hex
    rwa [← e.injective hyx]

end NormalSubgroups

end Matrix.SpecialLinearGroup

/-! ### 2. Ribet's lemma for finite products of perfect groups -/

namespace Subgroup

section RibetLemma

private theorem eq_top_fin_of_surjective_pair_of_commutator_eq_top :
    ∀ (n : ℕ) {G : Fin n → Type*} [∀ i, Group (G i)]
      (_ : ∀ i, _root_.commutator (G i) = ⊤)
      {H : Subgroup (∀ i, G i)}
      (_ : ∀ i, Function.Surjective fun x : H ↦ x.val i)
      (_ : ∀ i j, i ≠ j → Function.Surjective fun x : H ↦ (x.val i, x.val j)),
      H = ⊤
  | 0, _, _, _, _, _, _ => by
    ext x; simp [Subsingleton.elim x 1]
  | 1, _, _, _, H, h1, _ => by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨⟨h, hh⟩, hEq⟩ := h1 0 (x 0)
    have hx : h = x := funext fun i ↦ by rw [Fin.eq_zero i]; exact hEq
    rwa [← hx]
  | 2, _, _, _, H, _, h2 => by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨⟨h, hh⟩, hEq⟩ := h2 0 1 (by decide) (x 0, x 1)
    have h0 : h 0 = x 0 := congrArg Prod.fst hEq
    have h1' : h 1 = x 1 := congrArg Prod.snd hEq
    have hx : h = x := funext fun i ↦ by fin_cases i <;> assumption
    rwa [← hx]
  | n + 3, G, _, hperf, H, h1, h2 => by
    let last : Fin (n + 3) := Fin.last (n + 2)
    let π_init : (∀ i : Fin (n + 3), G i) →* (∀ i : Fin (n + 2), G i.castSucc) :=
      MonoidHom.pi fun i ↦ Pi.evalMonoidHom G i.castSucc
    let π_tail : (∀ i : Fin (n + 3), G i) →* (∀ i : Fin (n + 2), G i.succ) :=
      MonoidHom.pi fun i ↦ Pi.evalMonoidHom G i.succ
    have hinit : H.map π_init = ⊤ := by
      refine eq_top_fin_of_surjective_pair_of_commutator_eq_top (n + 2)
        (fun i ↦ hperf i.castSucc) ?_ ?_
      · intro i y
        obtain ⟨⟨h, hh⟩, hy⟩ := h1 i.castSucc y
        exact ⟨⟨π_init h, Subgroup.mem_map_of_mem π_init hh⟩, hy⟩
      · intro i j hij p
        obtain ⟨⟨h, hh⟩, hp⟩ := h2 i.castSucc j.castSucc
          (fun hEq ↦ hij (Fin.castSucc_injective _ hEq)) p
        exact ⟨⟨π_init h, Subgroup.mem_map_of_mem π_init hh⟩, hp⟩
    have htail : H.map π_tail = ⊤ := by
      refine eq_top_fin_of_surjective_pair_of_commutator_eq_top (n + 2)
        (fun i ↦ hperf i.succ) ?_ ?_
      · intro i y
        obtain ⟨⟨h, hh⟩, hy⟩ := h1 i.succ y
        exact ⟨⟨π_tail h, Subgroup.mem_map_of_mem π_tail hh⟩, hy⟩
      · intro i j hij p
        obtain ⟨⟨h, hh⟩, hp⟩ := h2 i.succ j.succ
          (fun hEq ↦ hij (Fin.succ_injective _ hEq)) p
        exact ⟨⟨π_tail h, Subgroup.mem_map_of_mem π_tail hh⟩, hp⟩
    have h0_ne_last : (0 : Fin (n + 3)) ≠ last := by
      intro h; have hv := congrArg Fin.val h; simp [last] at hv
    have hsingle : ∀ z : G last, Pi.mulSingle last z ∈ H := by
      let K : Subgroup (G last) := H.comap (MonoidHom.mulSingle G last)
      suffices hK : K = ⊤ by
        intro z; have hz : z ∈ K := by rw [hK]; trivial
        exact hz
      refine eq_top_iff.mpr ((hperf last).symm.le.trans ?_)
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      have htx_mem : Pi.mulSingle (M := fun j : Fin (n + 2) ↦ G j.succ)
          (Fin.last (n + 1)) x ∈ H.map π_tail := by
        rw [htail]; trivial
      obtain ⟨a, haH, ha_eq⟩ := Subgroup.mem_map.mp htx_mem
      obtain ⟨⟨b, hbH⟩, hb_eq⟩ := h2 0 last h0_ne_last (1, y)
      have hb0 : b 0 = 1 := congrArg Prod.fst hb_eq
      have hblast : b last = y := congrArg Prod.snd hb_eq
      have hab_eq : ⁅a, b⁆ = Pi.mulSingle last ⁅x, y⁆ := by
        funext i
        by_cases hi0 : i = 0
        · subst hi0
          simp [commutatorElement_def, hb0, Pi.mulSingle_eq_of_ne h0_ne_last]
        · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
          have hj_eq : a j.succ =
              Pi.mulSingle (M := fun j : Fin (n + 2) ↦ G j.succ) (Fin.last (n + 1)) x j :=
            congrFun ha_eq j
          by_cases hjl : j = Fin.last (n + 1)
          · subst hjl
            simp only [Pi.mulSingle_eq_same] at hj_eq
            have halast : a last = x := hj_eq
            change ⁅a, b⁆ last = Pi.mulSingle last ⁅x, y⁆ last
            simp [commutatorElement_def, halast, hblast]
          · have hj_ne : j.succ ≠ last := fun hEq ↦ hjl (Fin.succ_injective _ hEq)
            rw [Pi.mulSingle_eq_of_ne hjl] at hj_eq
            simp [commutatorElement_def, hj_eq, Pi.mulSingle_eq_of_ne hj_ne]
      change Pi.mulSingle last ⁅x, y⁆ ∈ H
      rw [← hab_eq, commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem haH hbH) (H.inv_mem haH)) (H.inv_mem hbH)
    refine eq_top_iff.mpr fun g _ ↦ ?_
    have hπg_mem : π_init g ∈ H.map π_init := by rw [hinit]; trivial
    obtain ⟨h, hhH, hh_eq⟩ := Subgroup.mem_map.mp hπg_mem
    have hdiff : h⁻¹ * g = Pi.mulSingle last ((h last)⁻¹ * g last) := by
      funext i
      by_cases hil : i = last
      · subst hil; simp
      · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hil
        have hj : h j.castSucc = g j.castSucc := congrFun hh_eq j
        simp [hj, Pi.mulSingle_eq_of_ne hil]
    have hmem_diff : h⁻¹ * g ∈ H := hdiff ▸ hsingle _
    have hg_eq : g = h * (h⁻¹ * g) := (mul_inv_cancel_left h g).symm
    rw [hg_eq]
    exact H.mul_mem hhH hmem_diff

/-- **Ribet's lemma for finite products of perfect groups.** Let `G : ι → Type*` be a finite
family of perfect groups (`commutator (G i) = ⊤` for all `i`). If a subgroup `H ≤ ∀ i, G i`
projects surjectively onto every factor `G i` and onto every pair `G i × G j` (`i ≠ j`), then
`H = ⊤`. -/
theorem eq_top_of_surjective_pair_of_commutator_eq_top {ι : Type*} [Finite ι]
    {G : ι → Type*} [∀ i, Group (G i)]
    (hperf : ∀ i, _root_.commutator (G i) = ⊤)
    {H : Subgroup (∀ i, G i)}
    (h1 : ∀ i, Function.Surjective fun x : H ↦ x.val i)
    (h2 : ∀ i j, i ≠ j → Function.Surjective fun x : H ↦ (x.val i, x.val j)) :
    H = ⊤ := by
  classical
  cases nonempty_fintype ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ : (∀ i, G i) ≃* (∀ j : Fin (Fintype.card ι), G (e.symm j)) :=
    { toFun := fun f j ↦ f (e.symm j)
      invFun := fun f i ↦ cast (by rw [e.symm_apply_apply]) (f (e i))
      left_inv := fun f ↦ funext fun i ↦ by
        dsimp only; generalize_proofs h; revert h; rw [e.symm_apply_apply]; intro; rfl
      right_inv := fun f ↦ funext fun j ↦ by
        dsimp only; generalize_proofs h; revert h; rw [e.apply_symm_apply]; intro; rfl
      map_mul' := fun _ _ ↦ rfl }
  have hmap_top : H.map Φ.toMonoidHom = ⊤ := by
    refine eq_top_fin_of_surjective_pair_of_commutator_eq_top (Fintype.card ι)
      (fun j ↦ hperf (e.symm j)) ?_ ?_
    · intro j y
      obtain ⟨⟨h, hh⟩, hy⟩ := h1 (e.symm j) y
      exact ⟨⟨Φ h, Subgroup.mem_map_of_mem Φ.toMonoidHom hh⟩, hy⟩
    · intro j₁ j₂ hj p
      obtain ⟨⟨h, hh⟩, hp⟩ := h2 (e.symm j₁) (e.symm j₂)
        (fun hEq ↦ hj (e.symm.injective hEq)) p
      exact ⟨⟨Φ h, Subgroup.mem_map_of_mem Φ.toMonoidHom hh⟩, hp⟩
  refine eq_top_iff.mpr fun g _ ↦ ?_
  have hmem : Φ g ∈ H.map Φ.toMonoidHom := by rw [hmap_top]; trivial
  obtain ⟨h, hhH, hEq⟩ := Subgroup.mem_map.mp hmem
  rwa [← Φ.injective hEq]

/-- **Ribet's lemma for at least two perfect factors.** When `Nontrivial ι`, pairwise surjectivity
alone implies `H = ⊤`. -/
theorem eq_top_of_surjective_pair_of_commutator_eq_top_of_nontrivial {ι : Type*} [Finite ι]
    [Nontrivial ι] {G : ι → Type*} [∀ i, Group (G i)]
    (hperf : ∀ i, _root_.commutator (G i) = ⊤)
    {H : Subgroup (∀ i, G i)}
    (h2 : ∀ i j, i ≠ j → Function.Surjective fun x : H ↦ (x.val i, x.val j)) :
    H = ⊤ := by
  refine eq_top_of_surjective_pair_of_commutator_eq_top hperf (fun i y ↦ ?_) h2
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨h, hp⟩ := h2 i j hji.symm (y, 1)
  exact ⟨h, congrArg Prod.fst hp⟩

end RibetLemma

end Subgroup

/-! ### 3. Cardinality, unipotent subgroups, and Sylow `p`-subgroups of `SL(2, k)` -/

namespace Matrix.SpecialLinearGroup

section CardinalityAndUnipotent

/-- Exact order of `SL(2, k)` over any finite field `k`: `Nat.card SL(2, k) = q * (q ^ 2 - 1)`. -/
theorem natCard_fin_two (k : Type*) [Field k] [Finite k] :
    Nat.card SL(2, k) = Nat.card k * (Nat.card k ^ 2 - 1) := by
  classical
  cases nonempty_fintype k
  have hgl : Nat.card (GL (Fin 2) k) =
      (Fintype.card k ^ 2 - 1) * (Fintype.card k ^ 2 - Fintype.card k) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]
    simp
  have hmul : Nat.card SL(2, k) * (Fintype.card k - 1) =
      (Fintype.card k ^ 2 - 1) * (Fintype.card k ^ 2 - Fintype.card k) := by
    have h := Matrix.card_SL_mul_card_units (n := Fin 2) (R := k)
    rw [Nat.card_eq_fintype_card (α := kˣ), Fintype.card_units, hgl] at h
    exact h
  have hq_ge2 : 2 ≤ Fintype.card k := Fintype.one_lt_card
  have hq1_pos : 0 < Fintype.card k - 1 := by omega
  have hfac : (Fintype.card k ^ 2 - 1) * (Fintype.card k ^ 2 - Fintype.card k) =
      (Fintype.card k * (Fintype.card k ^ 2 - 1)) * (Fintype.card k - 1) := by
    have hq2 : Fintype.card k ≤ Fintype.card k ^ 2 := by nlinarith
    have h1 : 1 ≤ Fintype.card k ^ 2 := by nlinarith
    zify [hq2, h1, (by omega : 1 ≤ Fintype.card k)]
    ring
  rw [Nat.card_eq_fintype_card (α := k)]
  exact Nat.eq_of_mul_eq_mul_right hq1_pos (hmul.trans hfac)

/-- The upper unipotent subgroup `U = { !![1, x; 0, 1] | x ∈ R }` of `SL(2, R)`. -/
def upperUnipotent (R : Type*) [CommRing R] : Subgroup SL(2, R) where
  carrier := Set.range (transvection (zero_ne_one' (Fin 2)))
  one_mem' := ⟨0, transvection_coeff_zero _⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, transvection_add _ x y⟩
  inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, (transvection_inv _ x).symm⟩

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.upperUnipotent`. -/
theorem upperUnipotent_def (R : Type*) [CommRing R] :
    (upperUnipotent R : Set SL(2, R)) = Set.range (transvection (zero_ne_one' (Fin 2))) := by
  rfl

/-- Membership criterion for `Matrix.SpecialLinearGroup.upperUnipotent`. -/
@[simp, grind =]
theorem mem_upperUnipotent_iff {R : Type*} [CommRing R] {g : SL(2, R)} :
    g ∈ upperUnipotent R ↔ ∃ x : R, transvection (zero_ne_one' (Fin 2)) x = g := by
  rfl

/-- The lower unipotent subgroup `L = { !![1, 0; y, 1] | y ∈ R }` of `SL(2, R)`. -/
def lowerUnipotent (R : Type*) [CommRing R] : Subgroup SL(2, R) where
  carrier := Set.range (transvection (one_ne_zero' (Fin 2)))
  one_mem' := ⟨0, transvection_coeff_zero _⟩
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, transvection_add _ x y⟩
  inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, (transvection_inv _ x).symm⟩

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.lowerUnipotent`. -/
theorem lowerUnipotent_def (R : Type*) [CommRing R] :
    (lowerUnipotent R : Set SL(2, R)) = Set.range (transvection (one_ne_zero' (Fin 2))) := by
  rfl

/-- Membership criterion for `Matrix.SpecialLinearGroup.lowerUnipotent`. -/
@[simp, grind =]
theorem mem_lowerUnipotent_iff {R : Type*} [CommRing R] {g : SL(2, R)} :
    g ∈ lowerUnipotent R ↔ ∃ y : R, transvection (one_ne_zero' (Fin 2)) y = g := by
  rfl

/-- `upperUnipotent R` has the same cardinality as `R`. -/
theorem natCard_upperUnipotent (R : Type*) [CommRing R] :
    Nat.card (upperUnipotent R) = Nat.card R := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x : R ↦ (⟨transvection (zero_ne_one' (Fin 2)) x, ⟨x, rfl⟩⟩ : upperUnipotent R))
    ⟨fun x y h ↦ ?_, fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩)).symm
  have h01 := congrArg (fun M : upperUnipotent R ↦ (M.val : Matrix (Fin 2) (Fin 2) R) 0 1) h
  simpa [transvection_coe] using h01

/-- `lowerUnipotent R` has the same cardinality as `R`. -/
theorem natCard_lowerUnipotent (R : Type*) [CommRing R] :
    Nat.card (lowerUnipotent R) = Nat.card R := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun y : R ↦ (⟨transvection (one_ne_zero' (Fin 2)) y, ⟨y, rfl⟩⟩ : lowerUnipotent R))
    ⟨fun x y h ↦ ?_, fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩)).symm
  have h10 := congrArg (fun M : lowerUnipotent R ↦ (M.val : Matrix (Fin 2) (Fin 2) R) 1 0) h
  simpa [transvection_coe] using h10

/-- `upperUnipotent R` and `lowerUnipotent R` intersect trivially. -/
theorem disjoint_upperUnipotent_lowerUnipotent (R : Type*) [CommRing R] :
    Disjoint (upperUnipotent R) (lowerUnipotent R) := by
  rw [Subgroup.disjoint_def]
  rintro g ⟨x, rfl⟩ ⟨y, hy⟩
  have h01 := congrArg (fun M : SL(2, R) ↦ (M : Matrix (Fin 2) (Fin 2) R) 0 1) hy
  simp only [transvection_coe, Matrix.add_apply, Matrix.one_apply_ne (zero_ne_one' (Fin 2)),
    Matrix.single_apply, zero_add] at h01
  have hx0 : x = 0 := by simpa using h01.symm
  rw [hx0, transvection_coeff_zero]

/-- In characteristic `p > 0`, every matrix `M ∈ SL(2, k)` satisfying `M ^ (p ^ n) = 1` has
trace `2`. -/
theorem trace_eq_two_of_pow_char_pow_eq_one {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] {M : SL(2, k)} {n : ℕ} (hpow : M ^ (p ^ n) = 1) :
    (M : Matrix (Fin 2) (Fin 2) k).trace = 2 := by
  set A : Matrix (Fin 2) (Fin 2) k := (M : Matrix (Fin 2) (Fin 2) k)
  have hAp : A ^ (p ^ n) = 1 := by
    simpa [A] using congrArg (fun X : SL(2, k) ↦ (X : Matrix (Fin 2) (Fin 2) k)) hpow
  have : CharP (Matrix (Fin 2) (Fin 2) k) p := ⟨fun m ↦ by
    constructor
    · intro hm
      have h00 : ((m : Matrix (Fin 2) (Fin 2) k) 0 0) = 0 := by rw [hm]; rfl
      simp only [Matrix.natCast_apply] at h00
      exact (CharP.cast_eq_zero_iff k p m).mp h00
    · intro hd
      have hm : (m : k) = 0 := (CharP.cast_eq_zero_iff k p m).mpr hd
      ext i j; simp [Matrix.natCast_apply, hm]⟩
  have hnilp : (A - 1) ^ (p ^ n) = 0 := by
    rw [sub_pow_char_pow_of_commute p n (Commute.one_right A), hAp, one_pow, sub_self]
  have hdet0 : (A - 1).det = 0 :=
    eq_zero_of_pow_eq_zero (by rw [← Matrix.det_pow, hnilp, Matrix.det_zero])
  have hdet_formula : (A - 1).det = 2 - A.trace := by
    have hdetA : A.det = 1 := M.det_coe
    rw [Matrix.det_fin_two] at hdetA ⊢
    rw [Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one' (Fin 2)),
      Matrix.one_apply_ne (one_ne_zero' (Fin 2)), sub_zero]
    linear_combination hdetA
  exact (sub_eq_zero.mp (hdet_formula.symm.trans hdet0)).symm

end CardinalityAndUnipotent

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

section UnipotentAndSylow

/-- Exact order of `PSL(2, k)` over a finite field `k` of odd characteristic:
`Nat.card PSL(2, k) = q * (q ^ 2 - 1) / 2`. -/
theorem natCard_fin_two_of_two_ne_zero (k : Type*) [Field k] [Finite k] [NeZero (2 : k)] :
    Nat.card PSL(2, k) = Nat.card k * (Nat.card k ^ 2 - 1) / 2 := by
  have h2ne : (2 : k) ≠ 0 := NeZero.ne 2
  have hcent : Nat.card (Subgroup.center SL(2, k)) = 2 := by
    have hset : (Subgroup.center SL(2, k) : Set SL(2, k)) = {1, -1} := by
      ext M; exact Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one
    have hne : (1 : SL(2, k)) ≠ -1 := by
      intro h
      have h00 := congrArg (fun M : SL(2, k) ↦ (M : Matrix (Fin 2) (Fin 2) k) 0 0) h
      simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.neg_apply, Matrix.one_apply_eq] at h00
      exact h2ne (by linear_combination h00)
    change Nat.card (Subgroup.center SL(2, k) : Set SL(2, k)) = 2
    rw [Nat.card_coe_set_eq, hset, Set.ncard_pair hne]
  have hlag := Subgroup.card_mul_index (Subgroup.center SL(2, k))
  rw [hcent, Subgroup.index_eq_card, Matrix.SpecialLinearGroup.natCard_fin_two] at hlag
  change 2 * Nat.card PSL(2, k) = Nat.card k * (Nat.card k ^ 2 - 1) at hlag
  omega

/-- The upper unipotent subgroup `Ū = { upperRightHom x | x ∈ R }` of `PSL(2, R)`. -/
def upperUnipotent (R : Type*) [CommRing R] : Subgroup PSL(2, R) :=
  (Matrix.SpecialLinearGroup.upperUnipotent R).map (QuotientGroup.mk' (Subgroup.center SL(2, R)))

/-- Definitional unfolding of `Matrix.ProjectiveSpecialLinearGroup.upperUnipotent`. -/
theorem upperUnipotent_def (R : Type*) [CommRing R] :
    upperUnipotent R =
      (Matrix.SpecialLinearGroup.upperUnipotent R).map
        (QuotientGroup.mk' (Subgroup.center SL(2, R))) := by
  rfl

/-- Membership criterion for `Matrix.ProjectiveSpecialLinearGroup.upperUnipotent`. -/
@[simp, grind =]
theorem mem_upperUnipotent_iff {R : Type*} [CommRing R] {g : PSL(2, R)} :
    g ∈ upperUnipotent R ↔ ∃ x : R, upperRightHom x = g := by
  simp only [upperUnipotent_def, Subgroup.mem_map, Matrix.SpecialLinearGroup.mem_upperUnipotent_iff,
    QuotientGroup.mk'_apply, upperRightHom_apply]
  exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨x, h⟩, fun ⟨x, h⟩ ↦ ⟨_, ⟨x, rfl⟩, h⟩⟩

/-- The lower unipotent subgroup `L̄ = { [transvection (1 ≠ 0) y] | y ∈ R }` of `PSL(2, R)`. -/
def lowerUnipotent (R : Type*) [CommRing R] : Subgroup PSL(2, R) :=
  (Matrix.SpecialLinearGroup.lowerUnipotent R).map (QuotientGroup.mk' (Subgroup.center SL(2, R)))

/-- Definitional unfolding of `Matrix.ProjectiveSpecialLinearGroup.lowerUnipotent`. -/
theorem lowerUnipotent_def (R : Type*) [CommRing R] :
    lowerUnipotent R =
      (Matrix.SpecialLinearGroup.lowerUnipotent R).map
        (QuotientGroup.mk' (Subgroup.center SL(2, R))) := by
  rfl

/-- Membership criterion for `Matrix.ProjectiveSpecialLinearGroup.lowerUnipotent`. -/
@[simp, grind =]
theorem mem_lowerUnipotent_iff {R : Type*} [CommRing R] {g : PSL(2, R)} :
    g ∈ lowerUnipotent R ↔
      ∃ y : R, (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) y : PSL(2, R)) =
        g := by
  simp only [lowerUnipotent_def, Subgroup.mem_map, Matrix.SpecialLinearGroup.mem_lowerUnipotent_iff,
    QuotientGroup.mk'_apply]
  exact ⟨fun ⟨_, ⟨y, rfl⟩, h⟩ ↦ ⟨y, h⟩, fun ⟨y, h⟩ ↦ ⟨_, ⟨y, rfl⟩, h⟩⟩

/-- `upperUnipotent R` in `PSL(2, R)` has the same cardinality as `R`. -/
theorem natCard_upperUnipotent (R : Type*) [CommRing R] :
    Nat.card (upperUnipotent R) = Nat.card R := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x : R ↦ (⟨upperRightHom x, mem_upperUnipotent_iff.mpr ⟨x, rfl⟩⟩ : upperUnipotent R))
    ⟨fun x y h ↦ upperRightHom_injective (congrArg Subtype.val h),
     fun ⟨_, h⟩ ↦ by obtain ⟨x, rfl⟩ := mem_upperUnipotent_iff.mp h; exact ⟨x, rfl⟩⟩)).symm

/-- `lowerUnipotent R` in `PSL(2, R)` has the same cardinality as `R`. -/
theorem natCard_lowerUnipotent (R : Type*) [CommRing R] :
    Nat.card (lowerUnipotent R) = Nat.card R := by
  let f : R → lowerUnipotent R := fun y ↦
    ⟨(Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) y : PSL(2, R)),
      mem_lowerUnipotent_iff.mpr ⟨y, rfl⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun x y h ↦ ?_, fun ⟨_, h⟩ ↦ by
    obtain ⟨y, rfl⟩ := mem_lowerUnipotent_iff.mp h; exact ⟨y, rfl⟩⟩)).symm
  have hq : (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) x : PSL(2, R)) =
      (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) y : PSL(2, R)) :=
    congrArg Subtype.val h
  rwa [QuotientGroup.eq, Matrix.SpecialLinearGroup.transvection_inv,
    ← Matrix.SpecialLinearGroup.transvection_add,
    Matrix.SpecialLinearGroup.transvection_mem_center_iff, neg_add_eq_zero] at hq

/-- Over a field `k` of odd prime characteristic `p`, every nontrivial element `g ∈ PSL(2, k)`
satisfying `g ^ (p ^ n) = 1` is parabolic (and hence has order `p`). -/
theorem isParabolic_of_pow_char_pow_eq_one {k : Type*} [Field k] [NeZero (2 : k)]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] {g : PSL(2, k)} (hg1 : g ≠ 1) {n : ℕ}
    (hpow : g ^ (p ^ n) = 1) :
    IsParabolic g := by
  obtain ⟨M₀, rfl⟩ := QuotientGroup.mk_surjective g
  have hM0_pow : M₀ ^ (p ^ n) = 1 ∨ M₀ ^ (p ^ n) = -1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hpow
    exact hpow
  have hp_ne2 : p ≠ 2 := fun h ↦ by
    subst h; exact NeZero.ne (2 : k) (CharP.cast_eq_zero k 2)
  have hodd : Odd (p ^ n) := (Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left hp_ne2)).pow
  obtain ⟨M, hMg, hMp⟩ : ∃ M : SL(2, k), (M : PSL(2, k)) = M₀ ∧ M ^ (p ^ n) = 1 := by
    rcases hM0_pow with h1 | hneg
    · exact ⟨M₀, rfl, h1⟩
    · refine ⟨-M₀, mk_neg M₀, ?_⟩
      rw [hodd.neg_pow, hneg, neg_neg]
  have htr := Matrix.SpecialLinearGroup.trace_eq_two_of_pow_char_pow_eq_one p hMp
  rw [← hMg] at hg1 ⊢
  exact (eq_one_or_isParabolic_of_trace_sq_eq_four (by rw [htr]; norm_num)).resolve_left hg1

/-- Every finite `p`-subgroup `P ≤ PSL(2, k)` over a field `k` of odd prime characteristic `p`
fixes a point of `OnePoint k`, and any `σ ∈ PSL(2, k)` carrying `∞` to that point conjugates
`P` into `upperUnipotent k`. -/
theorem exists_conj_le_upperUnipotent_of_isPGroup {k : Type*} [Field k]
    [NeZero (2 : k)] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {P : Subgroup PSL(2, k)} [Finite P] (hP : IsPGroup p P) :
    ∃ σ : PSL(2, k), P.map (MulAut.conj σ⁻¹).toMonoidHom ≤ upperUnipotent k := by
  classical
  by_cases hbot : P = ⊥
  · refine ⟨1, ?_⟩; rw [hbot, Subgroup.map_bot]; exact bot_le
  · have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hbot
    have hZ_nt : Nontrivial (Subgroup.center P) := hP.center_nontrivial
    obtain ⟨⟨z, hzZ⟩, hz1⟩ := exists_ne (1 : Subgroup.center P)
    have hz_ne1 : (z : PSL(2, k)) ≠ 1 := fun h ↦ hz1 (Subtype.ext (Subtype.ext h))
    obtain ⟨n₀, hn₀⟩ := hP z
    have hz_par : IsParabolic (z : PSL(2, k)) :=
      isParabolic_of_pow_char_pow_eq_one p hz_ne1 (congrArg Subtype.val hn₀)
    let x₀ := parabolicFixedPoint (z : PSL(2, k))
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, k) (∞ : OnePoint k) x₀
    refine ⟨σ, ?_⟩
    rintro _ ⟨g, hgP, rfl⟩
    by_cases hg1 : g = 1
    · subst hg1; simp
    · obtain ⟨n, hn⟩ := hP ⟨g, hgP⟩
      have hg_par : IsParabolic g :=
        isParabolic_of_pow_char_pow_eq_one p hg1 (congrArg Subtype.val hn)
      have hcomm : g * (z : PSL(2, k)) * g⁻¹ = (z : PSL(2, k)) := by
        have hcz : (⟨g, hgP⟩ : P) * z = z * ⟨g, hgP⟩ := Subgroup.mem_center_iff.mp hzZ ⟨g, hgP⟩
        have hcz' : g * (z : PSL(2, k)) = (z : PSL(2, k)) * g := congrArg Subtype.val hcz
        rw [hcz', mul_inv_cancel_right]
      have hfix : g • x₀ = x₀ := by
        have hfp := hz_par.parabolicFixedPoint_conj g
        rw [hcomm] at hfp
        exact hfp.symm
      have hconj_par : IsParabolic (σ⁻¹ * g * σ) := (isParabolic_conj_iff' σ g).mpr hg_par
      have hconj_inf : (σ⁻¹ * g * σ) • (∞ : OnePoint k) = ∞ := by
        rw [mul_smul, mul_smul, hσ, hfix, ← hσ, inv_smul_smul]
      obtain ⟨c, _, hc⟩ := (isParabolic_iff_exists_eq_upperRightHom hconj_inf).mp hconj_par
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      exact mem_upperUnipotent_iff.mpr ⟨c, hc.symm⟩

/-- Every `p`-subgroup `P ≤ PSL(2, k)` of order `Nat.card k` over a finite field `k` of odd
characteristic `p` is conjugate in `PSL(2, k)` to `upperUnipotent k`. -/
theorem exists_conj_eq_upperUnipotent_of_natCard {k : Type*} [Field k] [Finite k]
    [NeZero (2 : k)] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {P : Subgroup PSL(2, k)} (hP : IsPGroup p P) (hcard : Nat.card P = Nat.card k) :
    ∃ σ : PSL(2, k), P.map (MulAut.conj σ⁻¹).toMonoidHom = upperUnipotent k := by
  obtain ⟨σ, hle⟩ := exists_conj_le_upperUnipotent_of_isPGroup p hP
  refine ⟨σ, Subgroup.eq_of_le_of_card_ge hle ?_⟩
  rw [natCard_upperUnipotent, ← hcard]
  have heq : Nat.card (P.map (MulAut.conj σ⁻¹).toMonoidHom) = Nat.card P :=
    Nat.card_congr (Equiv.ofBijective
      (fun x : P ↦ (⟨(MulAut.conj σ⁻¹) x.val, Subgroup.mem_map_of_mem _ x.property⟩ :
        P.map (MulAut.conj σ⁻¹).toMonoidHom))
      ⟨fun _ _ h ↦ Subtype.ext ((MulAut.conj σ⁻¹).injective (congrArg Subtype.val h)),
       fun ⟨_, x, hx, h⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext h⟩⟩).symm
  exact heq.ge

end UnipotentAndSylow

end Matrix.ProjectiveSpecialLinearGroup

/-! ### 4. Non-split Cartan torus counterexample for `p ≡ 3 (mod 4)` -/

namespace Matrix.SpecialLinearGroup

section NonSplitCartanCounterexample

/-- The non-split Cartan (special orthogonal) subgroup
`SO₂(ZMod p) = { !![a, -b; b, a] ∈ SL(2, ZMod p) }` of `SL(2, ZMod p)`. -/
def nonSplitCartanZMod (p : ℕ) : Subgroup SL(2, ZMod p) where
  carrier := {M : SL(2, ZMod p) |
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 ∧
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = -(M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hA hB ⊢
    constructor
    · linear_combination hA.1 * (B : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 +
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 * hB.1 +
        hA.2 * (B : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 -
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 * hB.2
    · linear_combination hA.1 * (B : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 +
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 * hB.2 +
        hA.2 * (B : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 +
        (A : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 * hB.1
  inv_mem' := by
    intro A hA
    simp only [Set.mem_ofPred_eq, coe_inv, Matrix.adjugate_fin_two] at hA ⊢
    exact ⟨hA.1.symm, by simp [hA.2]⟩

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.nonSplitCartanZMod`. -/
theorem nonSplitCartanZMod_def (p : ℕ) :
    (nonSplitCartanZMod p : Set SL(2, ZMod p)) = {M : SL(2, ZMod p) |
      (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 ∧
      (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = -(M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0} := by
  rfl

/-- Membership criterion for `Matrix.SpecialLinearGroup.nonSplitCartanZMod`. -/
@[simp, grind =]
theorem mem_nonSplitCartanZMod_iff {p : ℕ} {M : SL(2, ZMod p)} :
    M ∈ nonSplitCartanZMod p ↔
      (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 ∧
      (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = -(M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 := by
  rfl

/-- For every prime `p`, `nonSplitCartanZMod p` is a proper subgroup of `SL(2, ZMod p)`. -/
theorem nonSplitCartanZMod_ne_top (p : ℕ) [hp : Fact p.Prime] :
    nonSplitCartanZMod p ≠ ⊤ := by
  intro htop
  have hmem : transvection (zero_ne_one' (Fin 2)) (1 : ZMod p) ∈ nonSplitCartanZMod p := by
    rw [htop]; trivial
  rw [mem_nonSplitCartanZMod_iff] at hmem
  have h1 : (1 : ZMod p) = 0 := by simpa [transvection_coe] using hmem.2
  exact one_ne_zero h1

private def stereoMat {p : ℕ} (a b : ZMod p) (h : a ^ 2 + b ^ 2 = 1) : nonSplitCartanZMod p :=
  ⟨⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => a | 0, 1 => -b | 1, 0 => b | 1, 1 => a, by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]
    linear_combination h⟩, mem_nonSplitCartanZMod_iff.mpr ⟨rfl, rfl⟩⟩

/-- For every prime `p ≡ 3 (mod 4)`, `nonSplitCartanZMod p` has cardinality `p + 1`
(by stereographic parametrization from `-I`). -/
theorem natCard_nonSplitCartanZMod (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    Nat.card (nonSplitCartanZMod p) = p + 1 := by
  have hno_sq : ∀ x : ZMod p, x ^ 2 + 1 ≠ 0 := by
    intro x hx
    have hsq : IsSquare (-1 : ZMod p) := ⟨x, by linear_combination -hx⟩
    exact ((ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq) hp4
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    have := hp.out.two_le; omega
  let toMat : Option (ZMod p) → nonSplitCartanZMod p
    | Option.none => ⟨-1, by simp⟩
    | Option.some t =>
      stereoMat ((1 - t ^ 2) * (t ^ 2 + 1)⁻¹) (2 * t * (t ^ 2 + 1)⁻¹) (by
        have hd : t ^ 2 + 1 ≠ 0 := hno_sq t
        field_simp [hd]; ring)
  let fromMat : nonSplitCartanZMod p → Option (ZMod p) := fun M ↦
    if (M.val : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = -1 then Option.none
    else Option.some ((M.val : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 *
      ((M.val : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 + 1)⁻¹)
  have hleft : Function.LeftInverse fromMat toMat := by
    intro o
    cases o with
    | none => simp [toMat, fromMat]
    | some t =>
      have hd : t ^ 2 + 1 ≠ 0 := hno_sq t
      have ha1 : (1 - t ^ 2) * (t ^ 2 + 1)⁻¹ + 1 = 2 * (t ^ 2 + 1)⁻¹ := by
        field_simp [hd]; ring
      have ha_ne : (1 - t ^ 2) * (t ^ 2 + 1)⁻¹ ≠ -1 := by
        intro h
        have h0 : (1 - t ^ 2) * (t ^ 2 + 1)⁻¹ + 1 = 0 := by linear_combination h
        rw [ha1] at h0
        exact mul_ne_zero h2ne (inv_ne_zero hd) h0
      have h00 : ((toMat (Option.some t)).val : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 =
          (1 - t ^ 2) * (t ^ 2 + 1)⁻¹ := rfl
      have h10 : ((toMat (Option.some t)).val : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 =
          2 * t * (t ^ 2 + 1)⁻¹ := rfl
      dsimp only [fromMat]
      rw [h00, h10, ite_eq_right_iff.mpr (fun h ↦ absurd h ha_ne), ha1]
      congr 1
      field_simp [hd, h2ne]
  have hright : Function.RightInverse fromMat toMat := by
    rintro ⟨M, hM0, hM1⟩
    set a := (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0
    set b := (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0
    have hdet : a ^ 2 + b ^ 2 = 1 := by
      have h := M.det_coe
      rw [Matrix.det_fin_two, ← hM0, hM1] at h
      linear_combination h
    by_cases ha : a = -1
    · have hb : b = 0 := by
        have hsq0 : b ^ 2 = 0 := by rw [ha] at hdet; linear_combination hdet
        exact eq_zero_of_pow_eq_zero hsq0
      have hfrom : fromMat ⟨M, hM0, hM1⟩ = Option.none := by
        dsimp only [fromMat]; exact ite_eq_left_iff.mpr (fun h ↦ absurd ha h)
      rw [hfrom]
      apply Subtype.ext; apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;> simp [toMat, a, b, ha, hb, ← hM0, hM1]
    · have ha1 : a + 1 ≠ 0 := fun h ↦ ha (eq_neg_of_add_eq_zero_left h)
      have hfrom : fromMat ⟨M, hM0, hM1⟩ = Option.some (b * (a + 1)⁻¹) := by
        dsimp only [fromMat]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h ha)
      rw [hfrom]
      set t := b * (a + 1)⁻¹
      have hdenom : t ^ 2 + 1 = 2 * (a + 1)⁻¹ := by
        dsimp only [t]
        field_simp [ha1]
        linear_combination hdet
      have ha_eq : (1 - t ^ 2) * (t ^ 2 + 1)⁻¹ = a := by
        rw [hdenom]
        dsimp only [t]
        field_simp [ha1, h2ne]
        linear_combination -hdet
      have hb_eq : 2 * t * (t ^ 2 + 1)⁻¹ = b := by
        rw [hdenom]
        dsimp only [t]
        field_simp [ha1, h2ne]
      apply Subtype.ext; apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [toMat, stereoMat, a, b, ha_eq, hb_eq, ← hM0, hM1]
  have heq : Nat.card (nonSplitCartanZMod p) = Nat.card (Option (ZMod p)) :=
    (Nat.card_congr ⟨toMat, fromMat, hleft, hright⟩).symm
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

/-- For every prime `p ≡ 3 (mod 4)`, any subgroup `H' ≤ nonSplitCartanZMod p` conjugate in
`GL(2, ZMod p)` to a subgroup of `SL2Borel (ZMod p)` is contained in `{±1}` and hence has
cardinality at most `2`. -/
theorem natCard_le_two_of_conj_borel_nonSplitCartanZMod {p : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 3) {H' : Subgroup SL(2, ZMod p)} (hH' : H' ≤ nonSplitCartanZMod p)
    {P : GL (Fin 2) (ZMod p)}
    (hconj : ∀ h ∈ H', ∃ b : TauCeti.SL2Borel (ZMod p), P * toGL h * P⁻¹ = toGL b.val) :
    Nat.card H' ≤ 2 := by
  have hno_sq : ∀ x : ZMod p, x ^ 2 ≠ -1 := by
    intro x hx
    exact ((ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨x, by rw [← sq]; exact hx.symm⟩) hp4
  have hle_cent : H' ≤ Subgroup.center SL(2, ZMod p) := by
    intro h hh
    obtain ⟨h0, h1⟩ := hH' hh
    obtain ⟨b, hb⟩ := hconj h hh
    set a := (h : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0
    set c := (h : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0
    have hdet : a ^ 2 + c ^ 2 = 1 := by
      have hd := h.det_coe
      rw [Matrix.det_fin_two, ← h0, h1] at hd
      linear_combination hd
    set lam := (b.val : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0
    have htr : (b.val : Matrix (Fin 2) (Fin 2) (ZMod p)).trace =
        (h : Matrix (Fin 2) (Fin 2) (ZMod p)).trace := by
      have hmat : (b.val : Matrix (Fin 2) (Fin 2) (ZMod p)) =
          (P : Matrix (Fin 2) (Fin 2) (ZMod p)) * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) *
            ((P⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        simpa [coe_GL_coe_matrix] using congrArg Units.val hb.symm
      have hPinv : ((P⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          (P : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := by
        simp
      rw [hmat, Matrix.trace_mul_cycle, hPinv, one_mul]
    have hchar : lam ^ 2 - (h : Matrix (Fin 2) (Fin 2) (ZMod p)).trace * lam + 1 = 0 := by
      rw [← htr, Matrix.trace_fin_two]
      have hbdet := b.val.det_coe
      rw [Matrix.det_fin_two, TauCeti.SL2Borel.apply_one_zero b, mul_zero, sub_zero] at hbdet
      linear_combination -hbdet
    have htr_a : (h : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 2 * a := by
      rw [Matrix.trace_fin_two, ← h0]; ring
    rw [htr_a] at hchar
    have hsq_sum : (lam - a) ^ 2 + c ^ 2 = 0 := by
      linear_combination hchar + hdet
    have hc0 : c = 0 := by
      by_contra hc
      exact hno_sq ((lam - a) * c⁻¹) (by field_simp [hc]; linear_combination hsq_sum)
    rw [hc0] at hdet h1
    have ha_sq : a ^ 2 = 1 := by linear_combination hdet
    rw [mem_center_iff_eq_one_or_eq_neg_one]
    rcases sq_eq_one_iff.mp ha_sq with ha1 | ham1
    · left; apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [a, c, ha1, hc0, ← h0, h1]
    · right; apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [a, c, ham1, hc0, ← h0, h1]
  have hcent_le : Nat.card (Subgroup.center SL(2, ZMod p)) ≤ 2 :=
    card_center_le_two (R := ZMod p)
  exact (Subgroup.card_le_of_le hle_cent).trans hcent_le

/-- **Counterexample to over-`k` upper-triangularization in Dickson's dichotomy.** For every
`C : ℕ`, there exist a prime `p ≡ 3 (mod 4)` and a proper subgroup `H < SL(2, ZMod p)` such that
`ZMod p` has no proper subfields and no subgroup `H' ≤ H` of index at most `C` is conjugate in
`GL(2, ZMod p)` (nor in `SL(2, ZMod p)`) to a subgroup of `SL2Borel (ZMod p)`. -/
theorem exists_proper_subgroup_no_bounded_index_conj_borel_over_base_field (C : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p % 4 = 3 ∧
      (∀ k₀ : Subfield (ZMod p), k₀ = ⊤) ∧
      ∃ H : Subgroup SL(2, ZMod p), H ≠ ⊤ ∧
        ∀ (H' : Subgroup SL(2, ZMod p)), H' ≤ H → (H'.subgroupOf H).index ≤ C →
          ∀ P : GL (Fin 2) (ZMod p),
            ¬ ∀ h ∈ H', ∃ b : TauCeti.SL2Borel (ZMod p), P * toGL h * P⁻¹ = toGL b.val := by
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * C) (q := 4) (a := 3) (by decide) (by decide)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp4 : p % 4 = 3 := by simpa [Nat.ModEq] using hp_mod
  refine ⟨p, inferInstance, hp4, ?_, nonSplitCartanZMod p, nonSplitCartanZMod_ne_top p, ?_⟩
  · intro k₀
    refine eq_top_iff.mpr fun x _ ↦ ?_
    rw [← ZMod.natCast_zmod_val x]
    exact natCast_mem k₀ x.val
  · intro H' hH' hidx P hconj
    have hcard_le2 := natCard_le_two_of_conj_borel_nonSplitCartanZMod hp4 hH' hconj
    have hcard_H := natCard_nonSplitCartanZMod p hp4
    have hlag := Subgroup.card_mul_index (H'.subgroupOf (nonSplitCartanZMod p))
    have hsub_card : Nat.card (H'.subgroupOf (nonSplitCartanZMod p)) = Nat.card H' :=
      Nat.card_congr
        ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun x ↦ ⟨⟨x.val, hH' x.property⟩, x.property⟩, fun _ ↦
          rfl,
          fun _ ↦ rfl⟩
    rw [hsub_card, hcard_H] at hlag
    have : p + 1 ≤ 2 * C := by
      calc p + 1 = Nat.card H' * (H'.subgroupOf (nonSplitCartanZMod p)).index := hlag.symm
        _ ≤ 2 * C := Nat.mul_le_mul hcard_le2 hidx
    omega

end NonSplitCartanCounterexample

end Matrix.SpecialLinearGroup
