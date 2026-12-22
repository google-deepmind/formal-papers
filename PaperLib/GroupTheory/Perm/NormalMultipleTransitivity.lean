module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import PaperLib.GroupTheory.Perm.LivingstoneWagner
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.GroupAction.Burnside
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Normal Subgroups, Order Bounds, and Fixed-Point Rigidity in Multiply Transitive Actions

This module establishes foundational permutation-group results on multiply transitive actions
under standard Lean axioms:

1. **Normal subgroups and the Jordan–Wielandt descent theorem**:
   - Every nontrivial normal subgroup in a faithful $2$-pretransitive action is pretransitive
     (`MulAction.isPretransitive_normal_of_isMultiplyPretransitive_two`).
   - No normal subgroup acts regularly in a $4$-pretransitive action on a carrier of size at least
     $5$ (`MulAction.not_regular_normal_of_isMultiplyPretransitive_four_of_emb`,
     `MulAction.not_regular_normal_of_isMultiplyPretransitive_four`), with sharpness at degree $4$
     via the Klein four-group (`MulAction.sharpness_regular_normal_kleinFour_fin_four`).
   - **Jordan–Wielandt normal descent**
     (`MulAction.isMultiplyPretransitive_normal_of_add_two_of_emb`,
     `MulAction.isMultiplyPretransitive_normal_of_add_two`): for $k \ge 2$ and $|\alpha| \ge k + 3$,
     every nontrivial normal subgroup of a faithful $(k + 2)$-pretransitive group is
     $k$-pretransitive.
2. **Order divisibility, involution class lower bound, and Jordan's prime-cycle criterion**:
   - Falling-factorial divisibility `(Nat.card α).descFactorial k ∣ Nat.card G`
     (`MulAction.descFactorial_dvd_natCard_of_isMultiplyPretransitive`,
     `MulAction.descFactorial_le_natCard_of_isMultiplyPretransitive`).
   - Quadratic conjugacy-class lower bound for any nontrivial involution in a faithful
     $4$-pretransitive action
     (`MulAction.le_natCard_conj_of_involution_of_isMultiplyPretransitive_four`).
   - Prime-divisor criterion forcing $\mathrm{Alt}(\alpha) \le G$ via Cauchy's theorem and Jordan's
     prime-cycle theorem
     (`Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_of_prime_dvd_descFactorial`).
3. **Burnside fixed-point rigidity for pairs of doubly transitive actions**:
   - Fixed-tuple cardinality formula `(Nat.card (fixedBy X g)).descFactorial t`
     (`MulAction.natCard_fixedBy_finEmb_eq_descFactorial`) and second-moment identity
     $\sum_{g \in G} |\mathrm{Fix}_X(g)|^2 = 2 |G|$
     (`MulAction.sum_sq_natCard_fixedBy_eq_two_mul_card_of_two_pretransitive`).
   - Pointwise equality $|\mathrm{Fix}_X(g)| = |\mathrm{Fix}_Y(g)|$ and transfer of
     $3$-pretransitivity whenever $G$ acts $2$-pretransitively on $X$ and $Y$ with at least two
     orbits on $X \times Y$ (`MulAction.natCard_fixedBy_eq_of_two_pretransitive_of_two_le_orbits`,
     `MulAction.isMultiplyPretransitive_three_of_natCard_fixedBy_eq`,
     `MulAction.isMultiplyPretransitive_three_of_two_pretransitive_of_two_le_orbits`).

## Main declarations

- `MulAction.isPretransitive_normal_of_isMultiplyPretransitive_two`,
  `MulAction.not_regular_normal_of_isMultiplyPretransitive_four_of_emb`,
  `MulAction.not_regular_normal_of_isMultiplyPretransitive_four`,
  `MulAction.sharpness_regular_normal_kleinFour_fin_four`,
  `MulAction.isMultiplyPretransitive_normal_of_add_two_of_emb`,
  `MulAction.isMultiplyPretransitive_normal_of_add_two`.
- `MulAction.descFactorial_dvd_natCard_of_isMultiplyPretransitive`,
  `MulAction.descFactorial_le_natCard_of_isMultiplyPretransitive`,
  `MulAction.le_natCard_conj_of_involution_of_isMultiplyPretransitive_four`,
  `Equiv.Perm.alternatingGroup_le_of_isMultiplyPretransitive_of_prime_dvd_descFactorial`.
- `MulAction.natCard_fixedBy_finEmb_eq_descFactorial`,
  `MulAction.sum_sq_natCard_fixedBy_eq_two_mul_card_of_two_pretransitive`,
  `MulAction.natCard_fixedBy_eq_of_two_pretransitive_of_two_le_orbits`,
  `MulAction.isMultiplyPretransitive_three_of_natCard_fixedBy_eq`,
  `MulAction.isMultiplyPretransitive_three_of_two_pretransitive_of_two_le_orbits`.
-/

public section

namespace MulAction

/-! ### Section 1: Normal subgroups and Jordan–Wielandt descent -/

private lemma finEmb_of_le_natCard {α : Type*} [Finite α] {k : ℕ} (hk : k ≤ Nat.card α) :
    Nonempty (Fin k ↪ α) := by
  cases nonempty_fintype α
  rw [Nat.card_eq_fintype_card] at hk
  exact ⟨(Fin.castLEEmb hk).trans (Fintype.equivFin α).symm.toEmbedding⟩

private lemma le_enatCard_of_finEmb {α : Type*} {k : ℕ} (h : Nonempty (Fin k ↪ α)) :
    (k : ENat) ≤ ENat.card α := by
  obtain ⟨f⟩ := h
  simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
    ENat.card_le_card_of_injective f.injective

private lemma exists_not_mem_of_finEmb {α : Type*} {m : ℕ} (f : Fin (m + 1) ↪ α)
    (s : Finset α) (hs : s.card ≤ m) : ∃ x : α, x ∉ s := by
  classical
  by_contra hall
  push Not at hall
  have hsub : Finset.univ.map f ⊆ s := fun x _ ↦ hall x
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Every nontrivial normal subgroup `N` of a group `G` acting faithfully and $2$-pretransitively
on a carrier `α` acts pretransitively on `α`. -/
theorem isPretransitive_normal_of_isMultiplyPretransitive_two
    {G α : Type*} [Group G] [MulAction G α] [FaithfulSMul G α]
    (h2 : IsMultiplyPretransitive G α 2) (N : Subgroup G) [hN_norm : N.Normal] (hN : N ≠ ⊥) :
    IsPretransitive N α := by
  have hex : ∃ (n₀ : G) (a₀ : α), n₀ ∈ N ∧ n₀ • a₀ ≠ a₀ := by
    by_contra hall
    push Not at hall
    refine hN (eq_bot_iff.mpr fun n hn ↦ Subgroup.mem_bot.mpr ?_)
    exact eq_of_smul_eq_smul fun a ↦ (hall n a hn).trans (one_smul G a).symm
  obtain ⟨n₀, a₀, hn₀, ha₀⟩ := hex
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · exact ⟨1, hxy ▸ one_smul N x⟩
  · obtain ⟨g, hgx, hgy⟩ := (is_two_pretransitive_iff.mp h2) ha₀.symm hxy
    refine ⟨⟨g * n₀ * g⁻¹, hN_norm.conj_mem n₀ hn₀ g⟩, ?_⟩
    change (g * n₀ * g⁻¹) • x = y
    rw [← hgx, mul_smul, mul_smul, inv_smul_smul, hgy]

private def embFinTwoLocal {β : Type*} {a b : β} (hab : a ≠ b) : Fin 2 ↪ β where
  toFun i := if i = 0 then a else b
  inj' i j hij := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij.symm hab
    · rfl

private def embFinThree {β : Type*} {x y z : β} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Fin 3 ↪ β where
  toFun i := match i.val with | 0 => x | 1 => y | _ => z
  inj' i j hij := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hxy
    · exact absurd hij hxz
    · exact absurd hij.symm hxy
    · rfl
    · exact absurd hij hyz
    · exact absurd hij.symm hxz
    · exact absurd hij.symm hyz
    · rfl

private def snocZeroEmb {N α : Type*} [Group N] (e : N ≃ α)
    (u : Fin 3 ↪ {x : N // x ≠ 1}) : Fin 4 ↪ α where
  toFun i := if h : i.val = 0 then e 1 else e (u ⟨i.val - 1, by omega⟩).val
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceDIte,
      Nat.succ_ne_zero, Nat.add_one_sub_one] at hij ⊢
    all_goals first
      | exact absurd (e.injective hij).symm (u _).property
      | exact absurd (e.injective hij) (u _).property
      | (have heq := u.injective (Subtype.ext (e.injective hij));
         exact absurd (congrArg Fin.val heq) (by decide))

private lemma snocZeroEmb_zero {N α : Type*} [Group N] (e : N ≃ α)
    (u : Fin 3 ↪ {x : N // x ≠ 1}) : snocZeroEmb e u 0 = e 1 := rfl

private lemma snocZeroEmb_succ {N α : Type*} [Group N] (e : N ≃ α)
    (u : Fin 3 ↪ {x : N // x ≠ 1}) (i : Fin 3) : snocZeroEmb e u i.succ = e (u i).val := by
  simp [snocZeroEmb]

/-- In a $4$-pretransitive action of `G` on a carrier `α` admitting at least $5$ distinct elements
(`Nonempty (Fin 5 ↪ α)`), no normal subgroup `N ◁ G` acts both pretransitively and semiregularly
(`∀ a : α, stabilizer N a = ⊥`) on `α`. -/
theorem not_regular_normal_of_isMultiplyPretransitive_four_of_emb
    {G α : Type*} [Group G] [MulAction G α] (hα : Nonempty (Fin 5 ↪ α))
    (h4 : IsMultiplyPretransitive G α 4) (N : Subgroup G) [N.Normal] [IsPretransitive N α]
    (hreg : ∀ a : α, stabilizer N a = ⊥) : False := by
  classical
  obtain ⟨f₅⟩ := hα
  let a₀ : α := f₅ 0
  have hinj : Function.Injective (fun n : N ↦ (n : G) • a₀) := fun n₁ n₂ hEq ↦ by
    have hfix : ((n₂⁻¹ * n₁ : N) : G) • a₀ = a₀ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff]; exact hEq
    have hmem : n₂⁻¹ * n₁ ∈ stabilizer N a₀ := mem_stabilizer_iff.mpr hfix
    rw [hreg a₀, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    exact hmem.symm
  let e : N ≃ α := Equiv.ofBijective (fun n : N ↦ (n : G) • a₀) ⟨hinj, exists_smul_eq N a₀⟩
  have he1 : e 1 = a₀ := one_smul G a₀
  let fN : Fin 5 ↪ N := f₅.trans e.symm.toEmbedding
  have h3aut : ∀ u v : Fin 3 ↪ {x : N // x ≠ 1},
      ∃ ψ : MulAut N, ∀ i : Fin 3, ψ (u i).val = (v i).val := by
    intro u v
    obtain ⟨g, hg⟩ := (isMultiplyPretransitive_iff.mp h4) (snocZeroEmb e u) (snocZeroEmb e v)
    have hg0 : g • a₀ = a₀ := by
      have h0 := DFunLike.congr_fun hg 0
      simpa only [smul_apply, snocZeroEmb_zero, he1] using h0
    refine ⟨MulAut.conjNormal g, fun i ↦ e.injective ?_⟩
    have hgi : g • e (u i).val = e (v i).val := by
      have hi := DFunLike.congr_fun hg i.succ
      rw [smul_apply, snocZeroEmb_succ, snocZeroEmb_succ] at hi
      exact hi
    calc e (MulAut.conjNormal g (u i).val)
        = ((g * ((u i).val : G) * g⁻¹) • a₀) := rfl
      _ = g • (((u i).val : G) • (g⁻¹ • a₀)) := by rw [mul_smul, mul_smul]
      _ = g • e (u i).val := by rw [inv_smul_eq_iff.mpr hg0.symm]; rfl
      _ = e (v i).val := hgi
  have hinv_self : ∀ x : N, x⁻¹ = x := fun x ↦ by
    by_cases hx1 : x = 1
    · rw [hx1, inv_one]
    · by_contra hne
      have hxi1 : x⁻¹ ≠ 1 := inv_ne_one.mpr hx1
      obtain ⟨y, hy⟩ := exists_not_mem_of_finEmb fN ({1, x, x⁻¹} : Finset N) (by
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rcases hy with ⟨hy1, hyx, hyxi⟩
      let u := embFinThree (x := (⟨x, hx1⟩ : {z : N // z ≠ 1})) (y := ⟨x⁻¹, hxi1⟩) (z := ⟨y, hy1⟩)
        (Subtype.coe_ne_coe.mp (Ne.symm hne)) (Subtype.coe_ne_coe.mp (Ne.symm hyx))
        (Subtype.coe_ne_coe.mp (Ne.symm hyxi))
      let v := embFinThree (x := (⟨x, hx1⟩ : {z : N // z ≠ 1})) (y := ⟨y, hy1⟩) (z := ⟨x⁻¹, hxi1⟩)
        (Subtype.coe_ne_coe.mp (Ne.symm hyx)) (Subtype.coe_ne_coe.mp (Ne.symm hne))
        (Subtype.coe_ne_coe.mp hyxi)
      obtain ⟨ψ, hψ⟩ := h3aut u v
      have h0 : ψ x = x := hψ 0
      have h1 : ψ x⁻¹ = y := hψ 1
      rw [map_inv, h0] at h1
      exact hyxi h1.symm
  obtain ⟨x, hx1⟩ := exists_not_mem_of_finEmb fN ({1} : Finset N) (by simp)
  rw [Finset.mem_singleton] at hx1
  obtain ⟨y, hy⟩ := exists_not_mem_of_finEmb fN ({1, x} : Finset N)
    (le_trans (Finset.card_insert_le _ _) (by simp))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  rcases hy with ⟨hy1, hyx⟩
  have hxy1 : x * y ≠ 1 := fun h ↦
    hyx ((eq_inv_of_mul_eq_one_left h).trans (hinv_self y)).symm
  have hxyx : x * y ≠ x := fun h ↦ hy1 (mul_left_cancel (h.trans (mul_one x).symm))
  have hxyy : x * y ≠ y := fun h ↦ hx1 (mul_right_cancel (h.trans (one_mul y).symm))
  obtain ⟨z, hz⟩ := exists_not_mem_of_finEmb fN ({1, x, y, x * y} : Finset N) (by
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  rcases hz with ⟨hz1, hzx, hzy, hzxy⟩
  let u := embFinThree (x := (⟨x, hx1⟩ : {w : N // w ≠ 1})) (y := ⟨y, hy1⟩) (z := ⟨x * y, hxy1⟩)
    (Subtype.coe_ne_coe.mp (Ne.symm hyx)) (Subtype.coe_ne_coe.mp (Ne.symm hxyx))
    (Subtype.coe_ne_coe.mp (Ne.symm hxyy))
  let v := embFinThree (x := (⟨x, hx1⟩ : {w : N // w ≠ 1})) (y := ⟨y, hy1⟩) (z := ⟨z, hz1⟩)
    (Subtype.coe_ne_coe.mp (Ne.symm hyx)) (Subtype.coe_ne_coe.mp (Ne.symm hzx))
    (Subtype.coe_ne_coe.mp (Ne.symm hzy))
  obtain ⟨ψ, hψ⟩ := h3aut u v
  have h0 : ψ x = x := hψ 0
  have h1 : ψ y = y := hψ 1
  have h2 : ψ (x * y) = z := hψ 2
  rw [map_mul, h0, h1] at h2
  exact hzxy h2.symm

/-- Finite-cardinality form of
`MulAction.not_regular_normal_of_isMultiplyPretransitive_four_of_emb`: when `5 ≤ Nat.card α` and
`G` acts $4$-pretransitively on finite `α`, no normal subgroup `N ◁ G` acts both pretransitively
and semiregularly on `α`. -/
theorem not_regular_normal_of_isMultiplyPretransitive_four
    {G α : Type*} [Group G] [MulAction G α] [Finite α] (hα : 5 ≤ Nat.card α)
    (h4 : IsMultiplyPretransitive G α 4) (N : Subgroup G) [N.Normal] [IsPretransitive N α]
    (hreg : ∀ a : α, stabilizer N a = ⊥) : False :=
  not_regular_normal_of_isMultiplyPretransitive_four_of_emb (finEmb_of_le_natCard hα) h4 N hreg

private def isKleinFourFinFour (σ : Equiv.Perm (Fin 4)) : Bool :=
  decide (σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
    σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ σ = Equiv.swap 0 3 * Equiv.swap 1 2)

/-- Sharpness of the degree bound $5 \le |\alpha|$ in
`MulAction.not_regular_normal_of_isMultiplyPretransitive_four`: on `Fin 4`, `Equiv.Perm (Fin 4)`
acts $4$-pretransitively and contains a normal Klein four-subgroup acting both pretransitively and
semiregularly. -/
theorem sharpness_regular_normal_kleinFour_fin_four :
    IsMultiplyPretransitive (Equiv.Perm (Fin 4)) (Fin 4) 4 ∧
      ∃ N : Subgroup (Equiv.Perm (Fin 4)),
        N.Normal ∧ IsPretransitive N (Fin 4) ∧ ∀ a : Fin 4, stabilizer N a = ⊥ := by
  refine ⟨Equiv.Perm.isMultiplyPretransitive (Fin 4) 4, ?_⟩
  let V₄ : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {σ | isKleinFourFinFour σ = true}
      one_mem' := by decide
      mul_mem' := fun {a b} ha hb ↦ by revert a b ha hb; decide
      inv_mem' := fun {a} ha ↦ by revert a ha; decide }
  refine ⟨V₄, ⟨fun n hn g ↦ ?_⟩, ⟨fun x y ↦ ?_⟩, fun a ↦ eq_bot_iff.mpr fun ⟨n, hn⟩ hfix ↦ ?_⟩
  · change isKleinFourFinFour (g * n * g⁻¹) = true
    change isKleinFourFinFour n = true at hn
    revert n g hn; decide
  · have hex : ∃ σ : Equiv.Perm (Fin 4), isKleinFourFinFour σ = true ∧ σ x = y := by
      revert x y; decide
    obtain ⟨σ, hσ, hxy⟩ := hex
    exact ⟨⟨σ, hσ⟩, hxy⟩
  · rw [mem_stabilizer_iff] at hfix
    change n a = a at hfix
    change isKleinFourFinFour n = true at hn
    have h1 : n = 1 := by revert n a hn hfix; decide
    exact Subgroup.mem_bot.mpr (Subtype.ext h1)

private lemma stabilizer_eq_bot_forall_of_pretransitive {G α : Type*} [Group G] [MulAction G α]
    (N : Subgroup G) [IsPretransitive N α] {a₀ : α}
    (hbot : stabilizer N a₀ = ⊥) : ∀ a : α, stabilizer N a = ⊥ := fun a ↦ by
  obtain ⟨n, rfl⟩ := exists_smul_eq N a₀ a
  rw [eq_bot_iff]
  intro m hm
  rw [mem_stabilizer_iff] at hm
  have hfix : (n⁻¹ * m * n) • a₀ = a₀ := by
    calc (n⁻¹ * m * n) • a₀
        = n⁻¹ • (m • (n • a₀)) := by rw [mul_smul, mul_smul]
      _ = n⁻¹ • (n • a₀) := by rw [hm]
      _ = a₀ := inv_smul_smul n a₀
  have hmem : n⁻¹ * m * n ∈ stabilizer N a₀ := mem_stabilizer_iff.mpr hfix
  rw [hbot, Subgroup.mem_bot] at hmem
  have hm1 : m = 1 := by
    calc m = n * (n⁻¹ * m * n) * n⁻¹ := by group
      _ = n * 1 * n⁻¹ := by rw [hmem]
      _ = 1 := by group
  exact Subgroup.mem_bot.mpr hm1

private lemma emb_ofStabilizer_of_succ {G α : Type*} [Group G] [MulAction G α] (a₀ : α) {m : ℕ}
    (f : Fin (m + 1) ↪ α) : Nonempty (Fin m ↪ SubMulAction.ofStabilizer G a₀) := by
  classical
  by_cases hmem : ∃ j : Fin (m + 1), f j = a₀
  · obtain ⟨j₀, hj₀⟩ := hmem
    refine ⟨{ toFun := fun i ↦ ⟨f (j₀.succAbove i), fun hEq ↦
                (Fin.succAbove_ne j₀ i) (f.injective (hEq.trans hj₀.symm))⟩
              inj' := fun i₁ i₂ h ↦
                Fin.succAbove_right_injective (f.injective (congrArg Subtype.val h)) }⟩
  · push Not at hmem
    refine ⟨{ toFun := fun i ↦ ⟨f i.castSucc, hmem i.castSucc⟩
              inj' := fun i₁ i₂ h ↦
                Fin.castSucc_injective m (f.injective (congrArg Subtype.val h)) }⟩

private lemma faithful_stabilizer_ofStabilizer {G α : Type*} [Group G] [MulAction G α]
    [FaithfulSMul G α] (a₀ : α) :
    FaithfulSMul (stabilizer G a₀) (SubMulAction.ofStabilizer G a₀) := by
  refine ⟨fun {g₁ g₂} hEq ↦ Subtype.ext (eq_of_smul_eq_smul (α := α) fun x ↦ ?_)⟩
  by_cases hx : x = a₀
  · rw [hx, mem_stabilizer_iff.mp g₁.property, mem_stabilizer_iff.mp g₂.property]
  · exact congrArg Subtype.val (hEq ⟨x, hx⟩)

private lemma isMultiplyPretransitive_stabilizer_iff_subgroupOf {G α : Type*} [Group G]
    [MulAction G α] (N : Subgroup G) (a₀ : α) (m : ℕ) :
    IsMultiplyPretransitive (N.subgroupOf (stabilizer G a₀)) (SubMulAction.ofStabilizer G a₀) m ↔
      IsMultiplyPretransitive (stabilizer N a₀) (SubMulAction.ofStabilizer N a₀) m := by
  let φ : N.subgroupOf (stabilizer G a₀) ≃* stabilizer N a₀ :=
    { toFun := fun g ↦ ⟨⟨g.val.val, g.property⟩, g.val.property⟩
      invFun := fun h ↦ ⟨⟨h.val.val, h.property⟩, h.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let f : SubMulAction.ofStabilizer G a₀ →ₑ[φ] SubMulAction.ofStabilizer N a₀ :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      map_smul' := fun _ _ ↦ rfl }
  refine IsPretransitive.of_embedding_congr (f := f) φ.surjective
    ⟨fun _ _ h ↦ Subtype.ext
        (congrArg Subtype.val h), fun x ↦ ⟨⟨x.val, x.property⟩, Subtype.ext rfl⟩⟩

/-- **Jordan–Wielandt normal descent theorem** (general embedding form): if a group `G` acts
faithfully and $(k + 2)$-pretransitively ($k \ge 2$) on a carrier `α` admitting at least $k + 3$
distinct points (`Nonempty (Fin (k + 3) ↪ α)`), then every nontrivial normal subgroup `N ◁ G` acts
$k$-pretransitively on `α`. -/
theorem isMultiplyPretransitive_normal_of_add_two_of_emb {k : ℕ} (hk : 2 ≤ k) :
    ∀ {G α : Type*} [Group G] [MulAction G α] [FaithfulSMul G α],
      Nonempty (Fin (k + 3) ↪ α) → IsMultiplyPretransitive G α (k + 2) →
      ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → IsMultiplyPretransitive N α k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    intro G α _ _ _ hα h4 N _ hN
    obtain ⟨f₅⟩ := hα
    have : Nontrivial α := ⟨⟨f₅ 0, f₅ 1, f₅.injective.ne (by decide)⟩⟩
    have h5e : (4 : ENat) ≤ ENat.card α :=
      le_trans (by decide : (4 : ENat) ≤ 5) (le_enatCard_of_finEmb ⟨f₅⟩)
    have h2G : IsMultiplyPretransitive G α 2 :=
      @isMultiplyPretransitive_of_le' G α _ _ 2 4 h4 (by decide) h5e
    have htrN : IsPretransitive N α :=
      isPretransitive_normal_of_isMultiplyPretransitive_two h2G N hN
    have htrG : IsPretransitive G α := isPretransitive_of_is_two_pretransitive (h2 := h2G)
    let a₀ : α := f₅ 0
    rw [show (2 + 0 : ℕ) = Nat.succ 1 from rfl,
      SubMulAction.ofStabilizer.isMultiplyPretransitive (a := a₀), is_one_pretransitive_iff]
    have hstab_ne : stabilizer N a₀ ≠ ⊥ := fun hbot ↦
      not_regular_normal_of_isMultiplyPretransitive_four_of_emb ⟨f₅⟩ h4 N
        (stabilizer_eq_bot_forall_of_pretransitive N hbot)
    let G₁ := stabilizer G a₀
    let α₁ := SubMulAction.ofStabilizer G a₀
    let N₁ := N.subgroupOf G₁
    have hN₁_ne : N₁ ≠ ⊥ := fun hbot ↦ hstab_ne <| eq_bot_iff.mpr fun h hh ↦ by
      have hm : (⟨h.val, hh⟩ : G₁) ∈ N₁ := h.property
      rw [hbot, Subgroup.mem_bot] at hm
      exact Subgroup.mem_bot.mpr (Subtype.ext (congrArg (Subtype.val : G₁ → G) hm))
    obtain ⟨f₄⟩ := emb_ofStabilizer_of_succ (G := G) a₀ f₅
    have : FaithfulSMul G₁ α₁ := faithful_stabilizer_ofStabilizer a₀
    have h3G₁ : IsMultiplyPretransitive G₁ α₁ 3 :=
      (SubMulAction.ofStabilizer.isMultiplyPretransitive (G := G) (a := a₀) (n := 3)).mp h4
    have h4e : (3 : ENat) ≤ ENat.card α₁ :=
      le_trans (by decide : (3 : ENat) ≤ 4) (le_enatCard_of_finEmb ⟨f₄⟩)
    have h2G₁ : IsMultiplyPretransitive G₁ α₁ 2 :=
      @isMultiplyPretransitive_of_le' G₁ α₁ _ _ 2 3 h3G₁ (by decide) h4e
    have htrN₁ : IsPretransitive N₁ α₁ :=
      isPretransitive_normal_of_isMultiplyPretransitive_two h2G₁ N₁ hN₁_ne
    exact is_one_pretransitive_iff.mp
      ((isMultiplyPretransitive_stabilizer_iff_subgroupOf N a₀ 1).mp
        (is_one_pretransitive_iff.mpr htrN₁))
  | succ d ih =>
    intro G α _ _ _ hα hsucc N _ hN
    obtain ⟨f⟩ := hα
    let f₅ : Fin 5 ↪ α := (Fin.castLEEmb (by omega : 5 ≤ 2 + (d + 1) + 3)).trans f
    have : Nontrivial α := ⟨⟨f₅ 0, f₅ 1, f₅.injective.ne (by decide)⟩⟩
    have he_all : (2 + (d + 1) + 2 : ENat) ≤ ENat.card α :=
      le_trans (by exact_mod_cast (by omega : 2 + (d + 1) + 2 ≤ 2 + (d + 1) + 3))
        (le_enatCard_of_finEmb ⟨f⟩)
    have h4G : IsMultiplyPretransitive G α 4 :=
      @isMultiplyPretransitive_of_le' G α _ _ 4 (2 + (d + 1) + 2) hsucc (by omega) he_all
    have h2G : IsMultiplyPretransitive G α 2 :=
      @isMultiplyPretransitive_of_le' G α _ _ 2 (2 + (d + 1) + 2) hsucc (by omega) he_all
    have htrN : IsPretransitive N α :=
      isPretransitive_normal_of_isMultiplyPretransitive_two h2G N hN
    have htrG : IsPretransitive G α := isPretransitive_of_is_two_pretransitive (h2 := h2G)
    let a₀ : α := f 0
    have hstab_ne : stabilizer N a₀ ≠ ⊥ := fun hbot ↦
      not_regular_normal_of_isMultiplyPretransitive_four_of_emb ⟨f₅⟩ h4G N
        (stabilizer_eq_bot_forall_of_pretransitive N hbot)
    let G₁ := stabilizer G a₀
    let α₁ := SubMulAction.ofStabilizer G a₀
    let N₁ := N.subgroupOf G₁
    have hN₁_ne : N₁ ≠ ⊥ := fun hbot ↦ hstab_ne <| eq_bot_iff.mpr fun h hh ↦ by
      have hm : (⟨h.val, hh⟩ : G₁) ∈ N₁ := h.property
      rw [hbot, Subgroup.mem_bot] at hm
      exact Subgroup.mem_bot.mpr (Subtype.ext (congrArg (Subtype.val : G₁ → G) hm))
    have : FaithfulSMul G₁ α₁ := faithful_stabilizer_ofStabilizer a₀
    have hα₁ : Nonempty (Fin (2 + d + 3) ↪ α₁) :=
      emb_ofStabilizer_of_succ (G := G) a₀ (show Fin ((2 + d + 3) + 1) ↪ α from
        (Fin.castOrderIso (by omega)).toEquiv.toEmbedding.trans f)
    have hG₁ : IsMultiplyPretransitive G₁ α₁ (2 + d + 2) := by
      have hsucc' : IsMultiplyPretransitive G α (Nat.succ (2 + d + 2)) := hsucc
      exact (SubMulAction.ofStabilizer.isMultiplyPretransitive (G := G) (a := a₀)).mp hsucc'
    have hN₁ : IsMultiplyPretransitive N₁ α₁ (2 + d) := ih (by omega) hα₁ hG₁ N₁ hN₁_ne
    have hstabN :
        IsMultiplyPretransitive (stabilizer N a₀) (SubMulAction.ofStabilizer N a₀) (2 + d) :=
      (isMultiplyPretransitive_stabilizer_iff_subgroupOf N a₀ (2 + d)).mp hN₁
    exact (SubMulAction.ofStabilizer.isMultiplyPretransitive (G := N) (a := a₀)).mpr hstabN

/-- **Jordan–Wielandt normal descent theorem** (finite-cardinality form): if `G` acts faithfully
and $(k + 2)$-pretransitively ($k \ge 2$) on a finite carrier `α` with `k + 3 ≤ Nat.card α`, then
every nontrivial normal subgroup `N ◁ G` acts $k$-pretransitively on `α`. -/
theorem isMultiplyPretransitive_normal_of_add_two
    {G α : Type*} [Group G] [MulAction G α] [FaithfulSMul G α] [Finite α]
    {k : ℕ} (hk : 2 ≤ k) (hα : k + 3 ≤ Nat.card α)
    (hmt : IsMultiplyPretransitive G α (k + 2)) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    IsMultiplyPretransitive N α k :=
  isMultiplyPretransitive_normal_of_add_two_of_emb hk (finEmb_of_le_natCard hα) hmt N hN

/-! ### Section 2: Order divisibility, involution class bound, and prime-cycle criterion -/

/-- If a group `G` acts $k$-pretransitively on a finite carrier `α` with `k ≤ Nat.card α`,
then the falling factorial `(Nat.card α).descFactorial k` divides `Nat.card G`. -/
theorem descFactorial_dvd_natCard_of_isMultiplyPretransitive
    {G α : Type*} [Group G] [MulAction G α] [Finite α] {k : ℕ}
    (hk : k ≤ Nat.card α) (hmt : IsMultiplyPretransitive G α k) :
    (Nat.card α).descFactorial k ∣ Nat.card G := by
  obtain ⟨u⟩ := finEmb_of_le_natCard hk
  rw [← index_stabilizer_finEmb G u]
  exact Subgroup.index_dvd_card (stabilizer G u)

/-- Under the hypotheses of `MulAction.descFactorial_dvd_natCard_of_isMultiplyPretransitive`,
`(Nat.card α).descFactorial k ≤ Nat.card G`. -/
theorem descFactorial_le_natCard_of_isMultiplyPretransitive
    {G α : Type*} [Group G] [Finite G] [MulAction G α] [Finite α] {k : ℕ}
    (hk : k ≤ Nat.card α) (hmt : IsMultiplyPretransitive G α k) :
    (Nat.card α).descFactorial k ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos (descFactorial_dvd_natCard_of_isMultiplyPretransitive hk hmt)

private def embFinFour {β : Type*} {a b c d : β} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ β where
  toFun i := match i.val with | 0 => a | 1 => b | 2 => c | _ => d
  inj' i j hij := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij had
    · exact absurd hij.symm hab
    · rfl
    · exact absurd hij hbc
    · exact absurd hij hbd
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
    · rfl
    · exact absurd hij hcd
    · exact absurd hij.symm had
    · exact absurd hij.symm hbd
    · exact absurd hij.symm hcd
    · rfl

/-- **Involution conjugacy-class lower bound in $4$-pretransitive actions**: let a finite group `G`
act faithfully and $4$-pretransitively on a finite set `α` with `4 ≤ Nat.card α`. For every
nontrivial involution `t ∈ G` (`t ≠ 1`, `t * t = 1`), the conjugacy class
`C = {s : G | ∃ g : G, g * t * g⁻¹ = s}` satisfies either
`Nat.card α * (Nat.card α - 1) ≤ 2 * Nat.card C` (when `t` moves only two points) or
`(Nat.card α - 2) * (Nat.card α - 3) ≤ Nat.card C` (when `t` moves at least four points). -/
theorem le_natCard_conj_of_involution_of_isMultiplyPretransitive_four
    {G α : Type*} [Group G] [Finite G] [MulAction G α] [FaithfulSMul G α] [Finite α]
    (hα : 4 ≤ Nat.card α) (h4 : IsMultiplyPretransitive G α 4)
    {t : G} (ht1 : t ≠ 1) (ht2 : t * t = 1) :
    Nat.card α * (Nat.card α - 1) ≤ 2 * Nat.card {s : G | ∃ g : G, g * t * g⁻¹ = s} ∨
      (Nat.card α - 2) * (Nat.card α - 3) ≤ Nat.card {s : G | ∃ g : G, g * t * g⁻¹ = s} := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype α
  let C : Set G := {s : G | ∃ g : G, g * t * g⁻¹ = s}
  have hex_move : ∃ a₁ : α, t • a₁ ≠ a₁ := by
    by_contra hall
    push Not at hall
    exact ht1 (eq_of_smul_eq_smul fun x ↦ (hall x).trans (one_smul G x).symm)
  obtain ⟨a₁, ha₁⟩ := hex_move
  let b₁ : α := t • a₁
  have hab₁ : a₁ ≠ b₁ := ha₁.symm
  have htb₁ : t • b₁ = a₁ := by change t • (t • a₁) = a₁; rw [← mul_smul, ht2, one_smul]
  by_cases hother : ∃ a₂ : α, a₂ ≠ a₁ ∧ a₂ ≠ b₁ ∧ t • a₂ ≠ a₂
  · right
    obtain ⟨a₂, ha₂a₁, ha₂b₁, ha₂⟩ := hother
    let b₂ : α := t • a₂
    have hab₂ : a₂ ≠ b₂ := ha₂.symm
    have ha₁b₂ : a₁ ≠ b₂ := fun h ↦ by
      have : b₁ = t • b₂ := congrArg (t • ·) h
      rw [show t • b₂ = a₂ by change t • (t • a₂) = a₂; rw [← mul_smul, ht2, one_smul]] at this
      exact ha₂b₁ this.symm
    have hb₁b₂ : b₁ ≠ b₂ := fun h ↦ ha₂a₁ ((MulAction.injective t) h).symm
    let u₀ : Fin 4 ↪ α := embFinFour hab₁ ha₂a₁.symm ha₁b₂ ha₂b₁.symm hb₁b₂ hab₂
    let F : C → Type _ := fun s ↦ {u : Fin 4 ↪ α // s.val • u 0 = u 1 ∧ s.val • u 2 = u 3}
    have hsurj : Function.Surjective (fun (p : Σ s : C, F s) ↦ p.2.val) := fun u ↦ by
      obtain ⟨g, hg⟩ := (isMultiplyPretransitive_iff.mp h4) u₀ u
      have hg0 : g • a₁ = u 0 := DFunLike.congr_fun hg 0
      have hg1 : g • b₁ = u 1 := DFunLike.congr_fun hg 1
      have hg2 : g • a₂ = u 2 := DFunLike.congr_fun hg 2
      have hg3 : g • b₂ = u 3 := DFunLike.congr_fun hg 3
      let s : C := ⟨g * t * g⁻¹, ⟨g, rfl⟩⟩
      have hs0 : s.val • u 0 = u 1 := by
        rw [← hg0, ← hg1]; change (g * t * g⁻¹) • (g • a₁) = g • b₁
        rw [mul_smul, mul_smul, inv_smul_smul]
      have hs2 : s.val • u 2 = u 3 := by
        rw [← hg2, ← hg3]; change (g * t * g⁻¹) • (g • a₂) = g • b₂
        rw [mul_smul, mul_smul, inv_smul_smul]
      exact ⟨⟨s, ⟨u, hs0, hs2⟩⟩, rfl⟩
    have hfib : ∀ s : C, Nat.card (F s) ≤ Nat.card (Fin 2 ↪ α) := fun s ↦ by
      let proj : F s → (Fin 2 ↪ α) := fun u ↦
        ({ toFun := fun i ↦ if i = 0 then (0 : Fin 4) else 2
           inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ } :
            Fin 2 ↪ Fin 4).trans u.val
      refine Nat.card_le_card_of_injective proj fun u v huv ↦ Subtype.ext <|
        Function.Embedding.ext fun k ↦ ?_
      have h0 : u.val 0 = v.val 0 := DFunLike.congr_fun huv 0
      have h2 : u.val 2 = v.val 2 := DFunLike.congr_fun huv 1
      fin_cases k
      · exact h0
      · change u.val 1 = v.val 1; rw [← u.property.1, ← v.property.1, h0]
      · exact h2
      · change u.val 3 = v.val 3; rw [← u.property.2, ← v.property.2, h2]
    have hcard_le : Nat.card (Fin 4 ↪ α) ≤ Nat.card C * Nat.card (Fin 2 ↪ α) := by
      calc Nat.card (Fin 4 ↪ α)
          ≤ Nat.card (Σ s : C, F s) := Nat.card_le_card_of_surjective _ hsurj
        _ = ∑ s : C, Nat.card (F s) := by
            simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
        _ ≤ ∑ _s : C, Nat.card (Fin 2 ↪ α) := Finset.sum_le_sum fun s _ ↦ hfib s
        _ = Nat.card C * Nat.card (Fin 2 ↪ α) := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    rw [Function.Embedding.natCard_fin_eq_descFactorial,
      Function.Embedding.natCard_fin_eq_descFactorial] at hcard_le
    set n := Nat.card α
    have hd4 : n.descFactorial 4 = n.descFactorial 2 * ((n - 2) * (n - 3)) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]; ring
    have hpos : 0 < n.descFactorial 2 := Nat.descFactorial_pos.mpr (by omega)
    rw [hd4, mul_comm (Nat.card C)] at hcard_le
    exact Nat.le_of_mul_le_mul_left hcard_le hpos
  · left
    push Not at hother
    have h2G : IsMultiplyPretransitive G α 2 :=
      isMultiplyPretransitive_of_le (n := 4) (by decide) hα
    let u₀ : Fin 2 ↪ α := embFinTwoLocal hab₁
    let F₂ : C → Type _ := fun s ↦ {u : Fin 2 ↪ α // s.val • u 0 = u 1}
    have hsurj : Function.Surjective (fun (p : Σ s : C, F₂ s) ↦ p.2.val) := fun u ↦ by
      obtain ⟨g, hg⟩ := (isMultiplyPretransitive_iff.mp h2G) u₀ u
      have hg0 : g • a₁ = u 0 := DFunLike.congr_fun hg 0
      have hg1 : g • b₁ = u 1 := DFunLike.congr_fun hg 1
      let s : C := ⟨g * t * g⁻¹, ⟨g, rfl⟩⟩
      refine ⟨⟨s, ⟨u, ?_⟩⟩, rfl⟩
      rw [← hg0, ← hg1]; change (g * t * g⁻¹) • (g • a₁) = g • b₁
      rw [mul_smul, mul_smul, inv_smul_smul]
    have hfib : ∀ s : C, Nat.card (F₂ s) ≤ 2 := fun s ↦ by
      obtain ⟨g, hgs⟩ := s.property
      have hmove : ∀ x : α, s.val • x ≠ x → x = g • a₁ ∨ x = g • b₁ := fun x hsx ↦ by
        have htx : t • (g⁻¹ • x) ≠ g⁻¹ • x := fun hEq ↦ hsx <| by
          rw [← hgs, mul_smul, mul_smul, hEq, smul_inv_smul]
        by_contra hne
        push Not at hne
        have h1 : g⁻¹ • x ≠ a₁ := fun h ↦ hne.1 (by rw [← h, smul_inv_smul])
        have h2 : g⁻¹ • x ≠ b₁ := fun h ↦ hne.2 (by rw [← h, smul_inv_smul])
        exact htx (hother (g⁻¹ • x) h1 h2)
      let f0 : F₂ s → Fin 2 := fun u ↦ if u.val 0 = g • a₁ then 0 else 1
      have hinj : Function.Injective f0 := fun u v huv ↦ by
        have hu0 : s.val • u.val 0 ≠ u.val 0 := by
            rw [u.property]; exact (u.val.injective.ne (by decide)).symm
        have hv0 : s.val • v.val 0 ≠ v.val 0 := by
            rw [v.property]; exact (v.val.injective.ne (by decide)).symm
        have heq0 : u.val 0 = v.val 0 := by
          rcases hmove _ hu0 with hu | hu <;> rcases hmove _ hv0 with hv | hv
          · exact hu.trans hv.symm
          · have hga_ne : g • a₁ ≠ g • b₁ := (MulAction.injective g).ne hab₁
            simp only [f0, hu, hv, ↓reduceIte, hga_ne.symm, Fin.zero_eq_one_iff,
              Nat.reduceEqDiff] at huv
          · have hga_ne : g • a₁ ≠ g • b₁ := (MulAction.injective g).ne hab₁
            simp only [f0, hu, hv, ↓reduceIte, hga_ne.symm, Fin.one_eq_zero_iff,
              Nat.reduceEqDiff] at huv
          · exact hu.trans hv.symm
        refine Subtype.ext (Function.Embedding.ext fun i ↦ ?_)
        fin_cases i
        · exact heq0
        · change u.val 1 = v.val 1
          rw [← u.property, ← v.property, heq0]
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f0 hinj
    have hcard_le : Nat.card (Fin 2 ↪ α) ≤ 2 * Nat.card C := by
      calc Nat.card (Fin 2 ↪ α)
          ≤ Nat.card (Σ s : C, F₂ s) := Nat.card_le_card_of_surjective _ hsurj
        _ = ∑ s : C, Nat.card (F₂ s) := by
            simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
        _ ≤ ∑ _s : C, 2 := Finset.sum_le_sum fun s _ ↦ hfib s
        _ = 2 * Nat.card C := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
              Nat.card_eq_fintype_card]
    rw [Function.Embedding.natCard_fin_eq_descFactorial, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      mul_comm (Nat.card α - 1)] at hcard_le
    exact hcard_le

end MulAction

namespace Equiv.Perm

/-- **Prime-divisor criterion for $\mathrm{Alt}(\alpha) \le G$** (via Cauchy's theorem and Jordan's
prime-cycle theorem): if $G \le \mathrm{Sym}(\alpha)$ acts $k$-pretransitively ($2 \le k \le
|\alpha|$) on a finite set $\alpha$, and $p$ is a prime dividing $(|\alpha|)_k$ such that
$|\alpha| < 2 p$ and $p + 3 \le |\alpha|$, then $\mathrm{Alt}(\alpha) \le G$. -/
theorem alternatingGroup_le_of_isMultiplyPretransitive_of_prime_dvd_descFactorial
    {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {k p : ℕ}
    (hk2 : 2 ≤ k) (hkα : k ≤ Fintype.card α) (hmt : MulAction.IsMultiplyPretransitive G α k)
    (hp : p.Prime) (hdvd : p ∣ (Fintype.card α).descFactorial k)
    (hlt : Fintype.card α < 2 * p) (hp3 : p + 3 ≤ Fintype.card α) :
    alternatingGroup α ≤ G := by
  have hk_nat : k ≤ Nat.card α := by rwa [Nat.card_eq_fintype_card]
  have hdvdG : p ∣ Nat.card G := by
    rw [← Nat.card_eq_fintype_card] at hdvd
    exact hdvd.trans (MulAction.descFactorial_dvd_natCard_of_isMultiplyPretransitive hk_nat hmt)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨g, hgG⟩, hord⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdvdG
  have hord_g : orderOf g = p := by
    rwa [Subgroup.orderOf_mk] at hord
  have hall_p : ∀ m ∈ g.cycleType, m = p := fun m hm ↦
    (hp.eq_one_or_self_of_dvd m (hord_g ▸ dvd_of_mem_cycleType hm)).resolve_left
      (ne_of_gt (one_lt_of_mem_cycleType hm))
  have hrep : g.cycleType = Multiset.replicate (Multiset.card g.cycleType) p :=
    Multiset.eq_replicate_card.mpr hall_p
  have hcard_ne_zero : Multiset.card g.cycleType ≠ 0 := fun h0 ↦ by
    have hlcm := lcm_cycleType g
    rw [Multiset.card_eq_zero.mp h0, Multiset.lcm_zero, hord_g] at hlcm
    exact hp.ne_one hlcm.symm
  have hsum_le : Multiset.card g.cycleType * p ≤ Fintype.card α := by
    have hs := sum_cycleType_le g
    rwa [hrep, Multiset.sum_replicate, smul_eq_mul] at hs
  have hcard_one : Multiset.card g.cycleType = 1 := by
    have hp_pos : 0 < p := hp.pos
    have hlt2 : Multiset.card g.cycleType < 2 := by nlinarith
    omega
  have hcyc : g.IsCycle := card_cycleType_eq_one.mp hcard_one
  have hsupp : g.supportFinset.card = p := by
    rw [← sum_cycleType, hrep, hcard_one, Multiset.replicate_one, Multiset.sum_singleton]
  have h2G : MulAction.IsMultiplyPretransitive G α 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := k) hk2 hk_nat
  have hprim : MulAction.IsPreprimitive G α := MulAction.isPreprimitive_of_is_two_pretransitive h2G
  exact TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim hp
    (by rwa [Nat.card_eq_fintype_card]) hcyc hsupp hgG

end Equiv.Perm

/-! ### Section 3: Burnside fixed-point rigidity for pairs of doubly transitive actions -/

namespace MulAction

/-- Bijection between `fixedBy (Fin t ↪ X) g` and `Fin t ↪ fixedBy X g` for any group action. -/
private def fixedByFinEmbEquiv {G X : Type*} [Group G] [MulAction G X] (g : G) (t : ℕ) :
    fixedBy (Fin t ↪ X) g ≃ (Fin t ↪ fixedBy X g) where
  toFun u :=
    { toFun := fun i ↦ ⟨u.val i, DFunLike.congr_fun u.property i⟩
      inj' := fun _ _ h ↦ u.val.injective (congrArg Subtype.val h) }
  invFun v :=
    ⟨{ toFun := fun i ↦ (v i).val
       inj' := fun _ _ h ↦ v.injective (Subtype.ext h) },
     Function.Embedding.ext fun i ↦ (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For any group action of `G` on `X`, `g : G`, and `t : ℕ`, the number of `t`-tuples of distinct
elements fixed coordinatewise by `g` equals `(Nat.card (fixedBy X g)).descFactorial t`. -/
theorem natCard_fixedBy_finEmb_eq_descFactorial {G X : Type*} [Group G] [MulAction G X]
    (g : G) (t : ℕ) :
    Nat.card (fixedBy (Fin t ↪ X) g) = (Nat.card (fixedBy X g)).descFactorial t := by
  rw [Nat.card_congr (fixedByFinEmbEquiv g t), Function.Embedding.natCard_fin_eq_descFactorial]

private lemma sum_descFactorial_fixedBy_eq_card_group {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] [Finite X] {t : ℕ} (ht : t ≤ Nat.card X)
    (hmt : IsMultiplyPretransitive G X t) :
    ∑ g : G, (Nat.card (fixedBy X g)).descFactorial t = Nat.card G := by
  classical
  cases nonempty_fintype X
  obtain ⟨u₀⟩ := finEmb_of_le_natCard ht
  have : Unique (orbitRel.Quotient G (Fin t ↪ X)) :=
    { default := ⟦u₀⟧
      uniq := fun q ↦ Quotient.inductionOn q fun u ↦
        Quotient.sound (exists_smul_eq G u₀ u) }
  have horb : Fintype.card (orbitRel.Quotient G (Fin t ↪ X)) = 1 := Fintype.card_unique
  have hburn := sum_card_fixedBy_eq_card_orbits_mul_card_group G (Fin t ↪ X)
  rw [horb, one_mul, ← Nat.card_eq_fintype_card (α := G)] at hburn
  rw [← hburn]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← natCard_fixedBy_finEmb_eq_descFactorial g t, Nat.card_eq_fintype_card]

/-- **Second fixed-point moment of a finite $2$-pretransitive action**: if finite `G` acts
$2$-pretransitively on finite `X` with `2 ≤ Nat.card X`, then
$\sum_{g \in G} |\mathrm{Fix}_X(g)|^2 = 2 |G|$ (over any `Fintype G` instance). -/
theorem sum_sq_natCard_fixedBy_eq_two_mul_card_of_two_pretransitive
    {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Finite X]
    (hX : 2 ≤ Nat.card X) (h2 : IsMultiplyPretransitive G X 2) :
    ∑ g : G, (Nat.card (fixedBy X g)) ^ 2 = 2 * Nat.card G := by
  have h1 : IsMultiplyPretransitive G X 1 := isMultiplyPretransitive_of_le (n := 2) (by decide) hX
  have hs1 := sum_descFactorial_fixedBy_eq_card_group (by omega : 1 ≤ Nat.card X) h1
  have hs2 := sum_descFactorial_fixedBy_eq_card_group hX h2
  have hsq : ∀ n : ℕ, n ^ 2 = n.descFactorial 2 + n.descFactorial 1 := fun n ↦ by
    rcases n with _ | n
    · simp
    · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
        Nat.add_sub_cancel]; ring
  simp_rw [hsq]
  rw [Finset.sum_add_distrib, hs2, hs1, two_mul]

/-- **Burnside fixed-point rigidity for pairs of $2$-pretransitive actions**: if finite `G` acts
$2$-pretransitively on finite sets `X` (`2 ≤ Nat.card X`) and `Y` (`2 ≤ Nat.card Y`) and has at
least $2$ orbits on `X × Y`, then `Nat.card (fixedBy X g) = Nat.card (fixedBy Y g)` for every
`g : G` (and in particular `Nat.card X = Nat.card Y`). -/
theorem natCard_fixedBy_eq_of_two_pretransitive_of_two_le_orbits
    {G X Y : Type*} [Group G] [Finite G] [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]
    (hX : 2 ≤ Nat.card X) (hY : 2 ≤ Nat.card Y)
    (h2X : IsMultiplyPretransitive G X 2) (h2Y : IsMultiplyPretransitive G Y 2)
    (horb : 2 ≤ Nat.card (orbitRel.Quotient G (X × Y))) :
    ∀ g : G, Nat.card (fixedBy X g) = Nat.card (fixedBy Y g) := by
  cases nonempty_fintype G
  have hsX := sum_sq_natCard_fixedBy_eq_two_mul_card_of_two_pretransitive hX h2X
  have hsY := sum_sq_natCard_fixedBy_eq_two_mul_card_of_two_pretransitive hY h2Y
  have hprod := TauCeti.sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group
    (G := G) (X := X) (Y := Y)
  have h4le : 2 * Nat.card G ≤ Nat.card (orbitRel.Quotient G (X × Y)) * Nat.card G :=
    Nat.mul_le_mul_right _ horb
  have hsum_le :
      ∑ g : G, ((Nat.card (fixedBy X g) : ℤ) - (Nat.card (fixedBy Y g) : ℤ)) ^ 2 ≤ 0 := by
    have hexpand : ∑ g : G, ((Nat.card (fixedBy X g) : ℤ) - (Nat.card (fixedBy Y g) : ℤ)) ^ 2 =
        ((∑ g : G, (Nat.card (fixedBy X g)) ^ 2 : ℕ) : ℤ) +
        ((∑ g : G, (Nat.card (fixedBy Y g)) ^ 2 : ℕ) : ℤ) -
        2 * ((∑ g : G, Nat.card (fixedBy X g) * Nat.card (fixedBy Y g) : ℕ) : ℤ) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ by ring
    rw [hexpand, hsX, hsY, hprod]
    have h4leZ : ((2 * Nat.card G : ℕ) : ℤ) ≤
        ((Nat.card (orbitRel.Quotient G (X × Y)) * Nat.card G : ℕ) : ℤ) := by exact_mod_cast h4le
    linarith
  have hnonneg : ∀ g ∈ (Finset.univ : Finset G),
      (0 : ℤ) ≤ ((Nat.card (fixedBy X g) : ℤ) - (Nat.card (fixedBy Y g) : ℤ)) ^ 2 :=
    fun _ _ ↦ sq_nonneg _
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
    (le_antisymm hsum_le (Finset.sum_nonneg hnonneg))
  intro g
  have hg0 := sq_eq_zero_iff.mp (hall g (Finset.mem_univ g))
  exact Nat.cast_injective (R := ℤ) (sub_eq_zero.mp hg0)

/-- If finite `G` acts on finite sets `X` and `Y` with equal fixed-point counts
`Nat.card (fixedBy X g) = Nat.card (fixedBy Y g)` for every `g : G`, and `G` acts
$3$-pretransitively on `X` (`3 ≤ Nat.card X`), then `G` also acts $3$-pretransitively on `Y`. -/
theorem isMultiplyPretransitive_three_of_natCard_fixedBy_eq
    {G X Y : Type*} [Group G] [Finite G] [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]
    (hX : 3 ≤ Nat.card X) (h3X : IsMultiplyPretransitive G X 3)
    (hfix : ∀ g : G, Nat.card (fixedBy X g) = Nat.card (fixedBy Y g)) :
    IsMultiplyPretransitive G Y 3 := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype Y
  have hcard_eq : Nat.card X = Nat.card Y := by
    have h1 := hfix 1
    have hfX : fixedBy X (1 : G) = Set.univ := by ext x; simp
    have hfY : fixedBy Y (1 : G) = Set.univ := by ext y; simp
    simpa only [hfX, hfY, Nat.card_univ] using h1
  have hY : 3 ≤ Nat.card Y := hcard_eq ▸ hX
  have hsumY : ∑ g : G, Fintype.card (fixedBy (Fin 3 ↪ Y) g) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := G), ← sum_descFactorial_fixedBy_eq_card_group hX h3X]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, natCard_fixedBy_finEmb_eq_descFactorial, hfix g]
  have hburn := sum_card_fixedBy_eq_card_orbits_mul_card_group G (Fin 3 ↪ Y)
  rw [hsumY] at hburn
  have horb1 : Fintype.card (orbitRel.Quotient G (Fin 3 ↪ Y)) = 1 :=
    Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := G))
      (by simpa only [one_mul] using hburn.symm)
  have hsub : Subsingleton (orbitRel.Quotient G (Fin 3 ↪ Y)) :=
    Fintype.card_le_one_iff_subsingleton.mp horb1.le
  rw [isMultiplyPretransitive_iff]
  intro x y
  exact Quotient.exact (Subsingleton.elim (⟦y⟧ : orbitRel.Quotient G (Fin 3 ↪ Y)) ⟦x⟧)

/-- Combined Burnside $3$-transitivity transfer: if finite `G` acts $3$-pretransitively on `X`
(`3 ≤ Nat.card X`), acts $2$-pretransitively on `Y` (`2 ≤ Nat.card Y`), and has at least $2$ orbits
on `X × Y`, then `G` acts $3$-pretransitively on `Y`. -/
theorem isMultiplyPretransitive_three_of_two_pretransitive_of_two_le_orbits
    {G X Y : Type*} [Group G] [Finite G] [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]
    (hX : 3 ≤ Nat.card X) (hY : 2 ≤ Nat.card Y)
    (h3X : IsMultiplyPretransitive G X 3) (h2Y : IsMultiplyPretransitive G Y 2)
    (horb : 2 ≤ Nat.card (orbitRel.Quotient G (X × Y))) :
    IsMultiplyPretransitive G Y 3 :=
  have h2X : IsMultiplyPretransitive G X 2 :=
    isMultiplyPretransitive_of_le (n := 3) (by decide) hX
  isMultiplyPretransitive_three_of_natCard_fixedBy_eq hX h3X
    (natCard_fixedBy_eq_of_two_pretransitive_of_two_le_orbits (by omega) hY h2X h2Y horb)

end MulAction
