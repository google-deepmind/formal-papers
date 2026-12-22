module

public import PaperLib.GroupTheory.Perm.LivingstoneWagner

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Linarith

/-!
# Homogeneity–Transitivity Bridges and Odd-Order / Tournament Obstructions

This module develops the structural relationship between $k$-homogeneity
(`MulAction.IsPretransitive G (Set.powersetCard α k)`) and $k$-transitivity
(`MulAction.IsMultiplyPretransitive G α k`) for group actions on finite sets, building directly on
`Mathlib.GroupTheory.GroupAction.MultipleTransitivity` and
`PaperLib.GroupTheory.Perm.LivingstoneWagner`:

1. **Basic API and characterizations**: $k$-transitivity implies $k$-homogeneity
   (`MulAction.IsMultiplyPretransitive.isPretransitive_powersetCard`); complement duality
   (`Set.powersetCard.isPretransitive_compl_iff`); explicit elementwise characterizations of
   $2$-transitivity, $3$-transitivity, $2$-homogeneity, and $1$-homogeneity; trivial $0$- and
   $|\alpha|$-homogeneity; and sharpness counterexamples for the trivial subgroup
   $\bot \le \mathrm{Perm}(\mathrm{Fin}\,n)$.
2. **Kantor's odd-order criterion and tournament obstructions**: a finite faithful $2$-homogeneous
   group that fails to be $2$-transitive has odd order
   (`Set.powersetCard.odd_natCard_of_two_homogeneous_not_two_transitive`); every $2$-homogeneous
   action on an even finite set of cardinality at least $4$ is $2$-transitive
   (`Set.powersetCard.isMultiplyPretransitive_two_of_even`), sharp at $|\alpha| = 2$; and every
   $3$-homogeneous action on a finite set of cardinality at least $5$ is $2$-transitive
   (`Set.powersetCard.isMultiplyPretransitive_two_of_three_homogeneous`).
3. **Witnesses**: positive and sharpness witnesses on `Fin 2`, `Fin 4`, and `Fin 5`.

For the Livingstone–Wagner $4$-homogeneity upgrade to $3$-pretransitivity, see
`PaperLib.GroupTheory.Perm.FourHomogeneous`.

## Main declarations

- `MulAction.IsMultiplyPretransitive.isPretransitive_powersetCard`,
  `MulAction.isMultiplyPretransitive_two_iff`, `MulAction.isMultiplyPretransitive_three_iff`,
  `MulAction.isMultiplyPretransitive_top_perm`
- `Set.powersetCard.isPretransitive_compl_iff`, `Set.powersetCard.isPretransitive_two_iff`,
  `Set.powersetCard.isPretransitive_one_iff`, `Set.powersetCard.isPretransitive_zero`,
  `Set.powersetCard.isPretransitive_card`, `Set.powersetCard.isPretransitive_bot_fin_card`,
  `Set.powersetCard.not_isPretransitive_bot_fin`
- `Set.powersetCard.odd_natCard_of_two_homogeneous_not_two_transitive`,
  `Set.powersetCard.isMultiplyPretransitive_two_of_even`,
  `Set.powersetCard.isMultiplyPretransitive_two_of_three_homogeneous`
- `Set.powersetCard.isPretransitive_perm_fin_four_three`,
  `Set.powersetCard.isPretransitive_alternating_fin_five_three`,
  `MulAction.isMultiplyPretransitive_alternating_fin_five_three`,
  `Set.powersetCard.isPretransitive_bot_fin_two_two`,
  `MulAction.not_isMultiplyPretransitive_bot_fin_two_two`

## References

* Emily J. King, *$k$-Homogeneous Equiangular Tight Frames*, arXiv:2505.00160 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

section BasicAPI

namespace MulAction

variable {G α : Type*} [Group G] [MulAction G α]

/-- Every $k$-pretransitive group action on $\alpha$ is $k$-homogeneous, i.e., acts
pretransitively on `Set.powersetCard α k`. -/
theorem IsMultiplyPretransitive.isPretransitive_powersetCard [DecidableEq α] {k : ℕ}
    (h : IsMultiplyPretransitive G α k) :
    IsPretransitive G (Set.powersetCard α k) :=
  Set.powersetCard.isPretransitive_of_isMultiplyPretransitive G h

/-- Explicit pair characterization of $2$-pretransitivity: $G$ acts $2$-pretransitively on $\alpha$
if and only if any ordered pair of distinct elements can be mapped to any other ordered pair of
distinct elements. -/
theorem isMultiplyPretransitive_two_iff :
    IsMultiplyPretransitive G α 2 ↔
      ∀ a b c d : α, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d :=
  is_two_pretransitive_iff

private def embFinThree {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ α where
  toFun := ![a, b, c]
  inj' i j hij := by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

/-- Explicit triple characterization of $3$-pretransitivity: $G$ acts $3$-pretransitively on
$\alpha$ if and only if any ordered triple of pairwise distinct elements can be mapped to any other
ordered triple of pairwise distinct elements. -/
theorem isMultiplyPretransitive_three_iff :
    IsMultiplyPretransitive G α 3 ↔
      ∀ a b c a' b' c' : α, a ≠ b → a ≠ c → b ≠ c →
        a' ≠ b' → a' ≠ c' → b' ≠ c' →
        ∃ g : G, g • a = a' ∧ g • b = b' ∧ g • c = c' := by
  rw [isMultiplyPretransitive_iff]
  refine ⟨fun h a b c a' b' c' hab hac hbc ha'b' ha'c' hb'c' ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h (embFinThree hab hac hbc) (embFinThree ha'b' ha'c' hb'c')
    exact ⟨g, DFunLike.congr_fun hg 0, DFunLike.congr_fun hg 1, DFunLike.congr_fun hg 2⟩
  · obtain ⟨g, h0, h1, h2⟩ := h (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
      (x.injective.ne (by decide)) (x.injective.ne (by decide)) (x.injective.ne (by decide))
      (y.injective.ne (by decide)) (y.injective.ne (by decide)) (y.injective.ne (by decide))
    refine ⟨g, Function.Embedding.ext fun i ↦ ?_⟩
    fin_cases i <;> simpa using ‹_›

/-- The full permutation subgroup `(⊤ : Subgroup (Equiv.Perm α))` acts `k`-pretransitively on `α`
for every `k : ℕ`. -/
theorem isMultiplyPretransitive_top_perm (α : Type*) (k : ℕ) :
    IsMultiplyPretransitive (⊤ : Subgroup (Equiv.Perm α)) α k := by
  rw [isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨σ, hσ⟩ := (isMultiplyPretransitive_iff (G := Equiv.Perm α) (α := α)
    (n := k)).mp (Equiv.Perm.isMultiplyPretransitive α k) x y
  exact ⟨⟨σ, Subgroup.mem_top σ⟩, Function.Embedding.ext fun i ↦ DFunLike.congr_fun hσ i⟩

end MulAction

namespace Set.powersetCard

section

variable {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]

/-- Complement duality for homogeneity: for a finite type $\alpha$ and $k \le |\alpha|$, a group
action is $k$-homogeneous if and only if it is $(|\alpha| - k)$-homogeneous. -/
theorem isPretransitive_compl_iff [Fintype α] {k : ℕ} (hk : k ≤ Fintype.card α) :
    MulAction.IsPretransitive G (Set.powersetCard α k) ↔
      MulAction.IsPretransitive G (Set.powersetCard α (Fintype.card α - k)) :=
  MulAction.isPretransitive_congr Function.surjective_id
    (mulActionHom_compl_bijective G α (Nat.sub_add_cancel hk))

private lemma finset_pair_eq_pair_iff {x y c d : α} (hxy : x ≠ y) :
    ({x, y} : Finset α) = {c, d} ↔ (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ rfl) (fun ⟨rfl, rfl⟩ ↦ Finset.pair_comm x y)⟩
  have hx : x ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self x {y}
  have hy : y ∈ ({c, d} : Finset α) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  exacts [(hxy rfl).elim, .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, (hxy rfl).elim]

/-- Explicit pair characterization of $2$-homogeneity: $G$ acts pretransitively on $2$-element
subsets of $\alpha$ if and only if any unordered pair $\{a, b\}$ can be mapped to any unordered
pair $\{c, d\}$ (in either order). -/
theorem isPretransitive_two_iff :
    MulAction.IsPretransitive G (Set.powersetCard α 2) ↔
      ∀ a b c d : α, a ≠ b → c ≠ d →
        ∃ g : G, (g • a = c ∧ g • b = d) ∨ (g • a = d ∧ g • b = c) := by
  refine ⟨fun h a b c d hab hcd ↦ ?_, fun h ↦ ⟨fun A B ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := h.exists_smul_eq
      (⟨{a, b}, Finset.card_pair hab⟩ : Set.powersetCard α 2)
      (⟨{c, d}, Finset.card_pair hcd⟩ : Set.powersetCard α 2)
    have hval : ({g • a, g • b} : Finset α) = {c, d} := by
      simpa [Set.powersetCard.coe_smul, Finset.smul_finset_insert, Finset.smul_finset_singleton]
        using congrArg Subtype.val hg
    exact ⟨g, (finset_pair_eq_pair_iff ((MulAction.injective g).ne hab)).mp hval⟩
  · obtain ⟨a, b, hab, hA⟩ := Finset.card_eq_two.mp A.property
    obtain ⟨c, d, hcd, hB⟩ := Finset.card_eq_two.mp B.property
    obtain ⟨g, hg⟩ := h a b c d hab hcd
    refine ⟨g, Subtype.ext ?_⟩
    rw [Set.powersetCard.coe_smul, hA, hB, Finset.smul_finset_insert, Finset.smul_finset_singleton]
    exact (finset_pair_eq_pair_iff ((MulAction.injective g).ne hab)).mpr hg

/-- A group action is $1$-homogeneous if and only if it is pretransitive on $\alpha$. -/
theorem isPretransitive_one_iff :
    MulAction.IsPretransitive G (Set.powersetCard α 1) ↔ MulAction.IsPretransitive G α :=
  (MulAction.isPretransitive_congr Function.surjective_id
    (mulActionHom_singleton_bijective G α)).symm

end

/-- Every group action is $0$-homogeneous. -/
theorem isPretransitive_zero (G α : Type*) [Group G] [MulAction G α] [DecidableEq α] :
    MulAction.IsPretransitive G (Set.powersetCard α 0) :=
  ⟨fun A B ↦ ⟨1, Subtype.ext (by
    rw [one_smul, Finset.card_eq_zero.mp A.property, Finset.card_eq_zero.mp B.property])⟩⟩

/-- Every group action on a finite type $\alpha$ is $|\alpha|$-homogeneous. -/
theorem isPretransitive_card (G α : Type*) [Group G] [MulAction G α] [Fintype α]
    [DecidableEq α] :
    MulAction.IsPretransitive G (Set.powersetCard α (Fintype.card α)) :=
  ⟨fun A B ↦ ⟨1, Subtype.ext (by
    rw [one_smul, Finset.eq_univ_of_card A.val A.property, Finset.eq_univ_of_card B.val
        B.property])⟩⟩

/-- The trivial subgroup $\bot \le \mathrm{Perm}(\mathrm{Fin}\,n)$ is $n$-homogeneous. -/
theorem isPretransitive_bot_fin_card (n : ℕ) :
    MulAction.IsPretransitive (⊥ : Subgroup (Equiv.Perm (Fin n)))
      (Set.powersetCard (Fin n) n) := by
  have h := isPretransitive_card (⊥ : Subgroup (Equiv.Perm (Fin n))) (Fin n)
  rwa [Fintype.card_fin] at h

/-- Sharpness witness: for $1 \le j < n$, the trivial subgroup
$\bot \le \mathrm{Perm}(\mathrm{Fin}\,n)$ is not $j$-homogeneous. -/
theorem not_isPretransitive_bot_fin {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    ¬ MulAction.IsPretransitive (⊥ : Subgroup (Equiv.Perm (Fin n)))
      (Set.powersetCard (Fin n) j) := by
  intro htr
  have hnt : Nontrivial (Set.powersetCard (Fin n) j) :=
    Set.powersetCard.nontrivial' (by omega) (by simpa [Nat.card_eq_fintype_card] using hjn)
  obtain ⟨A, B, hAB⟩ := hnt
  obtain ⟨⟨g, hg⟩, hsmul⟩ := htr.exists_smul_eq A B
  have h1 : (⟨g, hg⟩ : (⊥ : Subgroup (Equiv.Perm (Fin n)))) = 1 :=
    Subtype.ext (Subgroup.mem_bot.mp hg)
  rw [h1, one_smul] at hsmul
  exact hAB hsmul

end Set.powersetCard

end BasicAPI

section OddOrderAndTournaments

namespace Set.powersetCard

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have hch := Nat.descFactorial_eq_factorial_mul_choose n 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at hch
  have hfac : Nat.factorial 3 = 6 := by decide
  rw [hfac] at hch; nlinarith

/-- **Kantor's Odd-Order Criterion**: a finite group acting faithfully and $2$-homogeneously, but
not $2$-pretransitively, on $\alpha$ has odd order. -/
theorem odd_natCard_of_two_homogeneous_not_two_transitive
    {G α : Type*} [Group G] [Finite G] [MulAction G α] [FaithfulSMul G α] [DecidableEq α]
    (h2h : MulAction.IsPretransitive G (Set.powersetCard α 2))
    (hn2t : ¬ MulAction.IsMultiplyPretransitive G α 2) :
    Odd (Nat.card G) := by
  by_contra hodd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card' 2
    (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd))
  have hτ_sq : τ * τ = 1 := by have h := pow_orderOf_eq_one τ; rwa [hτ, sq] at h
  have ⟨x, hx⟩ : ∃ x : α, τ • x ≠ x := by
    by_contra hall; push Not at hall
    have h1 : τ = 1 := eq_of_smul_eq_smul (α := α) fun x ↦ by simpa using hall x
    simp [h1] at hτ
  set y : α := τ • x
  have hτy : τ • y = x := by rw [← mul_smul, hτ_sq, one_smul]
  apply hn2t; rw [MulAction.isMultiplyPretransitive_two_iff]
  intro a b c d hab hcd
  rw [isPretransitive_two_iff] at h2h
  obtain ⟨g₁, hg₁⟩ := h2h a b x y hab hx.symm
  obtain ⟨g₂, hg₂⟩ := h2h x y c d hx.symm hcd
  have ⟨u, hua, hub⟩ : ∃ u : G, u • a = x ∧ u • b = y :=
    hg₁.elim (fun h ↦ ⟨g₁, h⟩) fun ⟨h1, h2⟩ ↦
      ⟨τ * g₁, by rw [mul_smul, h1, hτy], by rw [mul_smul, h2]⟩
  have ⟨v, hvx, hvy⟩ : ∃ v : G, v • x = c ∧ v • y = d :=
    hg₂.elim (fun h ↦ ⟨g₂, h⟩) fun ⟨h1, h2⟩ ↦
      ⟨g₂ * τ, by rw [mul_smul, h2], by rw [mul_smul, hτy, h1]⟩
  exact ⟨v * u, by rw [mul_smul, hua, hvx], by rw [mul_smul, hub, hvy]⟩

private structure InvariantTournament (G α : Type*) [Group G] [MulAction G α] where
  rel : α → α → Prop
  irrefl : ∀ x, ¬ rel x x
  asym : ∀ {x y}, rel x y → ¬ rel y x
  total : ∀ {x y}, x ≠ y → rel x y ∨ rel y x
  smul_iff : ∀ (g : G) (x y : α), rel (g • x) (g • y) ↔ rel x y

private lemma exists_invariantTournament {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    (h2h : MulAction.IsPretransitive G (Set.powersetCard α 2))
    (hn2t : ¬ MulAction.IsMultiplyPretransitive G α 2) :
    Nonempty (InvariantTournament G α) := by
  rw [MulAction.isMultiplyPretransitive_two_iff] at hn2t; push Not at hn2t
  obtain ⟨a₀, b₀, c₀, d₀, hab₀, hcd₀, hno⟩ := hn2t
  rw [isPretransitive_two_iff] at h2h
  obtain ⟨g₀, hg₀⟩ := h2h a₀ b₀ c₀ d₀ hab₀ hcd₀
  have hg₀_swap := hg₀.resolve_left fun h ↦ hno g₀ h.1 h.2
  have hno_swap : ∀ g : G, ¬ (g • a₀ = b₀ ∧ g • b₀ = a₀) := fun g ⟨h1, h2⟩ ↦
    hno (g₀ * g) (by rw [mul_smul, h1, hg₀_swap.2]) (by rw [mul_smul, h2, hg₀_swap.1])
  refine ⟨⟨fun x y ↦ ∃ g : G, g • a₀ = x ∧ g • b₀ = y,
    fun x ⟨g, h1, h2⟩ ↦ hab₀ (MulAction.injective g (h1.trans h2.symm)),
    fun ⟨g₁, h1a, h1b⟩ ⟨g₂, h2a, h2b⟩ ↦ hno_swap (g₁⁻¹ * g₂)
      ⟨by rw [mul_smul, h2a, inv_smul_eq_iff, h1b],
       by rw [mul_smul, h2b, inv_smul_eq_iff, h1a]⟩,
    fun hxy ↦ (h2h a₀ b₀ _ _ hab₀ hxy).elim fun g h ↦
      h.elim (fun h ↦ .inl ⟨g, h⟩) (fun h ↦ .inr ⟨g, h⟩),
    fun g x y ↦ ⟨fun ⟨h, h1, h2⟩ ↦ ⟨g⁻¹ * h, by rw [mul_smul, h1, inv_smul_smul],
      by rw [mul_smul, h2, inv_smul_smul]⟩,
      fun ⟨h, h1, h2⟩ ↦ ⟨g * h, by rw [mul_smul, h1], by rw [mul_smul, h2]⟩⟩⟩⟩

private lemma invariantTournament_regular {G α : Type*} [Group G] [MulAction G α]
    [Fintype α] [Nonempty α] [MulAction.IsPretransitive G α]
    (T : InvariantTournament G α) [DecidableRel T.rel] :
    ∃ d : ℕ, 2 * d + 1 = Fintype.card α ∧
      ∀ x : α, (Finset.univ.filter fun y ↦ T.rel x y).card = d := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty α›
  set d := (Finset.univ.filter fun y ↦ T.rel x₀ y).card
  have hdeg : ∀ x : α, (Finset.univ.filter fun y ↦ T.rel x y).card = d := fun x ↦ by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
    refine Finset.card_bij (fun y _ ↦ g⁻¹ • y) (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ MulAction.injective g⁻¹ h) (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simpa [inv_smul_smul] using (T.smul_iff g⁻¹ (g • x₀) y).mpr hy
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨g • y, by simp [(T.smul_iff g x₀ y).mpr hy], inv_smul_smul g y⟩
  have hpair : ∀ x : α, (Finset.univ.filter fun y ↦ T.rel x y).card +
      (Finset.univ.filter fun y ↦ T.rel y x).card = Fintype.card α - 1 := fun x ↦ by
    have hdisj : Disjoint (Finset.univ.filter fun y ↦ T.rel x y)
        (Finset.univ.filter fun y ↦ T.rel y x) :=
      Finset.disjoint_left.mpr fun y h1 h2 ↦
        T.asym (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : (Finset.univ.filter fun y ↦ T.rel x y) ∪
        (Finset.univ.filter fun y ↦ T.rel y x) = Finset.univ.erase x := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ⟨fun h ↦ h.elim (fun h e ↦ T.irrefl _ (e ▸ h))
        (fun h e ↦ T.irrefl _ (e ▸ h)), fun hne ↦ T.total hne.symm⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hsum_eq : ∑ x : α, (Finset.univ.filter fun y ↦ T.rel x y).card =
      ∑ x : α, (Finset.univ.filter fun y ↦ T.rel y x).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hsum_add : ∑ x : α, ((Finset.univ.filter fun y ↦ T.rel x y).card +
      (Finset.univ.filter fun y ↦ T.rel y x).card) = Fintype.card α * (Fintype.card α - 1) := by
    simp_rw [hpair, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← hsum_eq] at hsum_add
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_add
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have h2d := Nat.eq_of_mul_eq_mul_left hpos
    (by linarith : Fintype.card α * (2 * d) = Fintype.card α * (Fintype.card α - 1))
  exact ⟨d, by omega, hdeg⟩

/-- Every $2$-homogeneous group action on an even finite set of cardinality at least $4$ is
$2$-pretransitive. (Sharp at $|\alpha| = 2$; see `isPretransitive_bot_fin_two_two` and
`MulAction.not_isMultiplyPretransitive_bot_fin_two_two`.) -/
theorem isMultiplyPretransitive_two_of_even
    {G α : Type*} [Group G] [MulAction G α] [Fintype α] [DecidableEq α]
    (hcard : 4 ≤ Fintype.card α) (heven : Even (Fintype.card α))
    (h2h : MulAction.IsPretransitive G (Set.powersetCard α 2)) :
    MulAction.IsMultiplyPretransitive G α 2 := by
  classical
  by_contra hn2t
  have h1h := isPretransitive_of_add_le G α (k := 1) (m := 2) (by decide) (by omega)
  have : MulAction.IsPretransitive G α := isPretransitive_one_iff.mp h1h
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T⟩ := exists_invariantTournament h2h hn2t
  obtain ⟨d, hd, _⟩ := invariantTournament_regular T
  rcases heven with ⟨k, hk⟩; omega

private def HasSource {G α : Type*} [Group G] [MulAction G α]
    (T : InvariantTournament G α) (A : Set.powersetCard α 3) : Prop :=
  ∃ x ∈ A.val, ∀ y ∈ A.val, y ≠ x → T.rel x y

private lemma hasSource_smul_iff {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]
    (T : InvariantTournament G α) (g : G) (A : Set.powersetCard α 3) :
    HasSource T (g • A) ↔ HasSource T A := by
  refine ⟨fun ⟨x, hx, hrel⟩ ↦ ?_, fun ⟨a, ha, hrel⟩ ↦ ?_⟩
  · rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset] at hx
    rcases hx with ⟨a, ha, rfl⟩
    refine ⟨a, ha, fun y hy hne ↦ (T.smul_iff g a y).mp (hrel (g • y) ?_
      fun h ↦ hne (MulAction.injective g h))⟩
    rw [Set.powersetCard.coe_smul]; exact Finset.smul_mem_smul_finset hy
  · refine ⟨g • a, by rw [Set.powersetCard.coe_smul]; exact Finset.smul_mem_smul_finset ha,
      fun y hy hne ↦ ?_⟩
    rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset] at hy
    rcases hy with ⟨b, hb, rfl⟩
    exact (T.smul_iff g a b).mpr (hrel b hb fun h ↦ hne (congrArg (g • ·) h))

private lemma card_filter_hasSource {G α : Type*} [Group G] [MulAction G α]
    [Fintype α] (T : InvariantTournament G α) [DecidableRel T.rel]
    [DecidablePred (HasSource T)] (d : ℕ)
    (hdeg : ∀ x : α, (Finset.univ.filter fun y ↦ T.rel x y).card = d) :
    (Finset.univ.filter fun A : Set.powersetCard α 3 ↦ HasSource T A).card =
      Fintype.card α * d.choose 2 := by
  classical
  let outN (x : α) : Finset α := Finset.univ.filter fun y ↦ T.rel x y
  let dom : Finset (Σ _ : α, Finset α) := Finset.univ.sigma fun x ↦ (outN x).powersetCard 2
  have hdom_card : dom.card = Fintype.card α * d.choose 2 := by
    rw [Finset.card_sigma]
    simp_rw [Finset.card_powersetCard, outN, hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← hdom_card]; symm
  refine Finset.card_bij (fun p hp ↦ (⟨insert p.1 p.2, by
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
      have hnm : p.1 ∉ p.2 := fun h ↦ T.irrefl p.1 (Finset.mem_filter.mp (hp.2.1 h)).2
      rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnm, hp.2.2]⟩ :
        Set.powersetCard α 3))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun A hA ↦ ?_)
  · rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p.1, Finset.mem_insert_self _ _, fun y hy hne ↦
      (Finset.mem_filter.mp (hp.2.1 ((Finset.mem_insert.mp hy).resolve_left hne))).2⟩
  · rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
    have hval : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 := congrArg Subtype.val heq
    have h12 : p₁.1 = p₂.1 := by
      by_contra hne
      have h1in2 : p₁.1 ∈ p₂.2 :=
        (Finset.mem_insert.mp (hval ▸ Finset.mem_insert_self _ _)).resolve_left hne
      have h2in1 : p₂.1 ∈ p₁.2 :=
        (Finset.mem_insert.mp (hval.symm ▸ Finset.mem_insert_self _ _)).resolve_left (Ne.symm hne)
      exact T.asym (Finset.mem_filter.mp (hp₁.2.1 h2in1)).2
        (Finset.mem_filter.mp (hp₂.2.1 h1in2)).2
    rcases p₁ with ⟨x₁, s₁⟩; rcases p₂ with ⟨x₂, s₂⟩
    dsimp only at h12 hval hp₁ hp₂; subst h12
    have hnm1 : x₁ ∉ s₁ := fun h ↦ T.irrefl x₁ (Finset.mem_filter.mp (hp₁.2.1 h)).2
    have hnm2 : x₁ ∉ s₂ := fun h ↦ T.irrefl x₁ (Finset.mem_filter.mp (hp₂.2.1 h)).2
    have hs : s₁ = s₂ := by
      simpa [Finset.erase_insert hnm1, Finset.erase_insert hnm2] using congrArg (·.erase x₁) hval
    subst hs; rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rcases hA with ⟨x, hx, hrel⟩
    refine ⟨⟨x, A.val.erase x⟩, ?_, Subtype.ext (Finset.insert_erase hx)⟩
    rw [Finset.mem_sigma, Finset.mem_powersetCard]
    refine ⟨Finset.mem_univ x, fun y hy ↦ ?_, by rw [Finset.card_erase_of_mem hx, A.property]⟩
    rw [Finset.mem_erase] at hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hrel y hy.2 hy.1⟩

/-- Every $3$-homogeneous group action on a finite set of cardinality at least $5$ is
$2$-pretransitive. -/
theorem isMultiplyPretransitive_two_of_three_homogeneous
    {G α : Type*} [Group G] [MulAction G α] [Fintype α] [DecidableEq α]
    (hcard : 5 ≤ Fintype.card α)
    (h3h : MulAction.IsPretransitive G (Set.powersetCard α 3)) :
    MulAction.IsMultiplyPretransitive G α 2 := by
  classical
  by_contra hn2t
  have h2h := isPretransitive_of_add_le G α (k := 2) (m := 3) (by decide) (by omega)
  have h1h := isPretransitive_of_add_le G α (k := 1) (m := 3) (by decide) (by omega)
  have : MulAction.IsPretransitive G α := isPretransitive_one_iff.mp h1h
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T⟩ := exists_invariantTournament h2h hn2t
  obtain ⟨d, hd, hdeg⟩ := invariantTournament_regular T
  have htr_card := card_filter_hasSource T d hdeg
  have hpos : 0 < (Finset.univ.filter fun A : Set.powersetCard α 3 ↦ HasSource T A).card := by
    rw [htr_card]; exact Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hcard3 : Fintype.card (Set.powersetCard α 3) = (Fintype.card α).choose 3 := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card]
  have hlt : (Finset.univ.filter fun A : Set.powersetCard α 3 ↦ HasSource T A).card <
      Fintype.card (Set.powersetCard α 3) := by
    rw [htr_card, hcard3]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    have h1 : 2 * (d' + 2).choose 2 = (d' + 2) * (d' + 1) := by
      have := two_mul_choose_two (d' + 2); have hs : d' + 2 - 1 = d' + 1 := by omega
      rwa [hs] at this
    have h2 := six_mul_choose_three (Fintype.card α)
    have h6 : 6 * (Fintype.card α * (d' + 2).choose 2) < 6 * (Fintype.card α).choose 3 := by
      have hs1 : Fintype.card α - 1 = 2 * d' + 4 := by omega
      have hs2 : Fintype.card α - 2 = 2 * d' + 3 := by omega
      rw [h2, hs1, hs2]; nlinarith
    omega
  obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
  have ⟨B, hB⟩ : ∃ B : Set.powersetCard α 3, ¬ HasSource T B := by
    by_contra hall; push Not at hall
    rw [Finset.filter_eq_self.mpr fun B _ ↦ hall B, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨g, hg⟩ := h3h.exists_smul_eq A B
  exact hB (hg ▸ (hasSource_smul_iff T g A).mpr (Finset.mem_filter.mp hA).2)

end Set.powersetCard

end OddOrderAndTournaments

section Witnesses

namespace Set.powersetCard

/-- Positive witness: `Equiv.Perm (Fin 4)` is $3$-homogeneous. -/
theorem isPretransitive_perm_fin_four_three :
    MulAction.IsPretransitive (Equiv.Perm (Fin 4)) (Set.powersetCard (Fin 4) 3) :=
  (Equiv.Perm.isMultiplyPretransitive (Fin 4) 3).isPretransitive_powersetCard

/-- Positive witness: `alternatingGroup (Fin 5)` is $3$-homogeneous. -/
theorem isPretransitive_alternating_fin_five_three :
    MulAction.IsPretransitive (alternatingGroup (Fin 5)) (Set.powersetCard (Fin 5) 3) :=
  (Equiv.Perm.isMultiplyPretransitive_alternatingGroup (α := Fin 5) (t := 3)
    (by simp)).isPretransitive_powersetCard

/-- Sharpness witness for `isMultiplyPretransitive_two_of_even`: on `Fin 2`, the trivial subgroup
$\bot \le \mathrm{Perm}(\mathrm{Fin}\,2)$ is $2$-homogeneous. -/
theorem isPretransitive_bot_fin_two_two :
    MulAction.IsPretransitive (⊥ : Subgroup (Equiv.Perm (Fin 2)))
      (Set.powersetCard (Fin 2) 2) :=
  isPretransitive_bot_fin_card 2

end Set.powersetCard

namespace MulAction

/-- Positive witness: `alternatingGroup (Fin 5)` is $3$-pretransitive. -/
theorem isMultiplyPretransitive_alternating_fin_five_three :
    IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) 3 :=
  Equiv.Perm.isMultiplyPretransitive_alternatingGroup (α := Fin 5) (t := 3) (by simp)

/-- Sharpness witness for `Set.powersetCard.isMultiplyPretransitive_two_of_even`: on `Fin 2`,
the trivial subgroup $\bot \le \mathrm{Perm}(\mathrm{Fin}\,2)$ is not $2$-pretransitive. -/
theorem not_isMultiplyPretransitive_bot_fin_two_two :
    ¬ IsMultiplyPretransitive (⊥ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) 2 := by
  rw [isMultiplyPretransitive_two_iff]; push Not
  refine ⟨0, 1, 1, 0, by decide, by decide, fun ⟨g, hg⟩ h ↦ ?_⟩
  have hg1 : g = 1 := Subgroup.mem_bot.mp hg
  have h0 : g • (0 : Fin 2) = 1 := h
  rw [hg1, one_smul] at h0
  exact absurd h0 (by decide)

end MulAction

end Witnesses
