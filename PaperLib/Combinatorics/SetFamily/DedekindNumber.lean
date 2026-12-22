module

public import PaperLib.Order.Chain.PosetContainer
public import PaperLib.Order.UpperLower.Antichain
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet
import PaperLib.Order.Chain.SymmetricChain
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Perm

/-!
# Dedekind Numbers and Kleitman's Asymptotic Bound

This module develops the theory of Dedekind numbers $D(n)$, their dualities and small-$n$ values,
permutation-averaged symmetric chain supersaturation on the central band of the Boolean lattice
$\mathcal{B}_n = \mathrm{Finset}\,(\mathrm{Fin}\,n)$, and Kleitman's asymptotic formula
$\log_2 D(n) / \binom{n}{\lfloor n / 2 \rfloor} \to 1$:

1. **Definition, dualities, and elementary bounds (
 )**: `Finset.dedekindNumber n` counts the antichains of
   $\mathcal{B}_n$, agreeing with `Nat.card (UpperSet (Finset (Fin n)))` and
   `Nat.card (LowerSet (Finset (Fin n)))`. We prove exact values $D(0) = 2$, $D(1) = 3$, and
   $D(2) = 6$, the middle-layer lower bound $2^{\binom{n}{\lfloor n / 2 \rfloor}} \le D(n)$,
   positivity $0 < D(n)$, and strict separation $4 < 6$ at $n = 2$.
2. **Central band and SCD supersaturation**:
   `Finset.centralBand n δ` collects subsets $A \subseteq \mathrm{Fin}\,n$ with
   $\big||A| - n / 2\big| \le \delta$. Exponential tilting bounds
   $|(\mathrm{centralBand}\,n\,\delta)^c|$ (`Finset.card_compl_centralBand_le_of_pos`),
   and averaging the de Bruijn–van Ebbenhorst Tengbergen–Kruyswijk symmetric chain decomposition
   over $\mathrm{Sym}(n)$ proves that every $S \subseteq \mathrm{centralBand}\,n\,\delta$
   ($\delta < n / 2$) spans at least $(n / 2 - \delta) \cdot \frac{|S|(|S| - N_n)}{2 N_n}$
   strict comparable pairs (`Finset.le_card_comparablePairs_of_subset_centralBand`), accompanied by
   concrete witnesses on $\mathrm{centralBand}\,3\,(1/2)$.
3. **Kleitman's theorem**: combining Hoeffding tail
   concentration with iterated poset containers on $\mathrm{centralBand}$ and Wallis's central
   binomial bounds yields `Finset.tendsto_logb_dedekindNumber_div_choose_half`,
   `Finset.isBigO_logb_dedekindNumber_two_pow_div_sqrt`,
   `Finset.isLittleO_logb_dedekindNumber_two_pow_sub_two`, and
   `Finset.isLittleO_logb_dedekindNumber_two_pow_sub_one`.

## Main declarations

- `Finset.dedekindNumber`, `Finset.dedekindNumber_def`,
  `Finset.dedekindNumber_eq_natCard_upperSet`, `Finset.dedekindNumber_eq_natCard_lowerSet`,
  `Finset.card_le_dedekindNumber_of_injective_antichain`,
  `Finset.card_le_dedekindNumber_of_injective_upperSet`,
  `Finset.card_finset_le_dedekindNumber_of_injOn_antichain`,
  `Finset.card_finset_le_dedekindNumber_of_injOn_upperSet`,
  `Finset.dedekindNumber_zero`, `Finset.dedekindNumber_one`, `Finset.dedekindNumber_two`,
  `Finset.two_pow_choose_half_le_dedekindNumber`, `Finset.dedekindNumber_pos`,
  `Finset.not_dedekindNumber_le_two_pow_choose_half_two`.
- `Finset.centralBand`, `Finset.centralBand_def`, `Finset.mem_centralBand_iff`,
  `Finset.card_compl_centralBand_le_of_pos`,
  `Finset.le_card_comparablePairs_of_subset_centralBand`,
  `Finset.centralBand_comparablePairs_witnesses`.
- `Finset.tendsto_logb_dedekindNumber_div_choose_half`,
  `Finset.isBigO_logb_dedekindNumber_two_pow_div_sqrt`,
  `Finset.isLittleO_logb_dedekindNumber_two_pow_sub_two`,
  `Finset.isLittleO_logb_dedekindNumber_two_pow_sub_one`.

## References

* El'mira Yu. Kalimulina, *A gap theorem for non-trivial maximal intersecting families and an
  exact weighted asymptotic*, arXiv:2607.16040 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Order
open scoped Asymptotics Topology

namespace Finset

/-! ### Definition, dualities, and elementary bounds -/

section Basic

/-- The $n$-th Dedekind number $D(n)$: the number of antichains in the Boolean lattice
$\mathcal{B}_n = \mathrm{Finset}\,(\mathrm{Fin}\,n)$ ordered by inclusion. -/
noncomputable def dedekindNumber (n : ℕ) : ℕ :=
  Nat.card (Order.Antichain (Finset (Fin n)))

/-- Definitional unfolding of `Finset.dedekindNumber`. -/
theorem dedekindNumber_def (n : ℕ) :
    dedekindNumber n = Nat.card (Order.Antichain (Finset (Fin n))) :=
  rfl

/-- $D(n)$ equals the number of upper sets in $\mathrm{Finset}\,(\mathrm{Fin}\,n)$. -/
theorem dedekindNumber_eq_natCard_upperSet (n : ℕ) :
    dedekindNumber n = Nat.card (UpperSet (Finset (Fin n))) :=
  (Order.Antichain.natCard_eq_natCard_upperSet (Finset (Fin n)))

/-- $D(n)$ equals the number of lower sets in $\mathrm{Finset}\,(\mathrm{Fin}\,n)$. -/
theorem dedekindNumber_eq_natCard_lowerSet (n : ℕ) :
    dedekindNumber n = Nat.card (LowerSet (Finset (Fin n))) :=
  (Order.Antichain.natCard_eq_natCard_lowerSet (Finset (Fin n)))

/-- Any type injecting into `Order.Antichain (Finset (Fin n))` has `Nat.card` at most
`dedekindNumber n`. -/
theorem card_le_dedekindNumber_of_injective_antichain {α : Type*} {n : ℕ}
    (f : α → Order.Antichain (Finset (Fin n))) (hf : Function.Injective f) :
    Nat.card α ≤ dedekindNumber n :=
  Nat.card_le_card_of_injective f hf

/-- Any type injecting into `UpperSet (Finset (Fin n))` has `Nat.card` at most
`dedekindNumber n`. -/
theorem card_le_dedekindNumber_of_injective_upperSet {α : Type*} {n : ℕ}
    (f : α → UpperSet (Finset (Fin n))) (hf : Function.Injective f) :
    Nat.card α ≤ dedekindNumber n := by
  rw [dedekindNumber_eq_natCard_upperSet]
  exact Nat.card_le_card_of_injective f hf

/-- Any `Finset` injecting into `Order.Antichain (Finset (Fin n))` has cardinality at most
`dedekindNumber n`. -/
theorem card_finset_le_dedekindNumber_of_injOn_antichain {β : Type*} {s : Finset β} {n : ℕ}
    {f : β → Order.Antichain (Finset (Fin n))} (hf : (s : Set β).InjOn f) :
    #s ≤ dedekindNumber n := by
  have hinj : Function.Injective (fun x : ↥s ↦ f x.val) :=
    fun x y hxy ↦ Subtype.ext (hf x.property y.property hxy)
  simpa using card_le_dedekindNumber_of_injective_antichain _ hinj

/-- Any `Finset` injecting into `UpperSet (Finset (Fin n))` has cardinality at most
`dedekindNumber n`. -/
theorem card_finset_le_dedekindNumber_of_injOn_upperSet {β : Type*} {s : Finset β} {n : ℕ}
    {f : β → UpperSet (Finset (Fin n))} (hf : (s : Set β).InjOn f) :
    #s ≤ dedekindNumber n := by
  have hinj : Function.Injective (fun x : ↥s ↦ f x.val) :=
    fun x y hxy ↦ Subtype.ext (hf x.property y.property hxy)
  simpa using card_le_dedekindNumber_of_injective_upperSet _ hinj

private noncomputable def antichainFinZeroEquivBool :
    Order.Antichain (Finset (Fin 0)) ≃ Bool where
  toFun A := by classical exact decide ((∅ : Finset (Fin 0)) ∈ A)
  invFun b := if b then Order.Antichain.singleton ∅ else ⊥
  left_inv A := by
    classical
    ext x
    have hx : x = ∅ := Subsingleton.elim x ∅
    subst hx
    by_cases h : (∅ : Finset (Fin 0)) ∈ A <;> simp [h]
  right_inv b := by
    classical
    cases b <;> simp

/-- Exact value $D(0) = 2$: the antichains of $\mathcal{B}_0$ are $\emptyset$ and
$\{\emptyset\}$. -/
theorem dedekindNumber_zero : dedekindNumber 0 = 2 := by
  rw [dedekindNumber_def, Nat.card_congr antichainFinZeroEquivBool]
  simp

private noncomputable def antichainFinOneEquivFinThree :
    Order.Antichain (Finset (Fin 1)) ≃ Fin 3 where
  toFun A := by
    classical
    exact if (∅ : Finset (Fin 1)) ∈ A then 1
      else if ({0} : Finset (Fin 1)) ∈ A then 2 else 0
  invFun i := match i with
    | 0 => ⊥
    | 1 => Order.Antichain.singleton ∅
    | 2 => Order.Antichain.singleton {0}
  left_inv A := by
    classical
    have hmem : ∀ x : Finset (Fin 1), x = ∅ ∨ x = {0} := fun x ↦ by
      by_cases h0 : (0 : Fin 1) ∈ x
      · right; ext y; fin_cases y; simpa using h0
      · left; ext y; fin_cases y; simpa using h0
    ext x
    by_cases h0 : (∅ : Finset (Fin 1)) ∈ A <;> by_cases h1 : ({0} : Finset (Fin 1)) ∈ A
    · exfalso
      have heq := A.eq h0 h1 (Finset.empty_subset _)
      exact absurd heq (by decide)
    · simp only [h0, ↓reduceIte]
      rcases hmem x with rfl | rfl <;> simp [h0, h1]
    · simp only [h0, ↓reduceIte, h1]
      rcases hmem x with rfl | rfl <;> simp [h0, h1]
    · simp only [h0, ↓reduceIte, h1]
      rcases hmem x with rfl | rfl <;> simp [h0, h1]
  right_inv i := by
    classical
    fin_cases i <;> simp

/-- Exact value $D(1) = 3$: the antichains of $\mathcal{B}_1$ are $\emptyset$, $\{\emptyset\}$, and
$\{\{0\}\}$. -/
theorem dedekindNumber_one : dedekindNumber 1 = 3 := by
  rw [dedekindNumber_def, Nat.card_congr antichainFinOneEquivFinThree]
  simp

private def finsetFinTwoOrderIsoBoolProd : Finset (Fin 2) ≃o Bool × Bool where
  toFun A := (decide ((0 : Fin 2) ∈ A), decide ((1 : Fin 2) ∈ A))
  invFun p := (if p.1 then {0} else ∅) ∪ (if p.2 then {1} else ∅)
  left_inv A := by
    ext i
    fin_cases i
    · by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;> simp [h0, h1]
    · by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;> simp [h0, h1]
  right_inv p := by
    rcases p with ⟨_ | _, _ | _⟩ <;> simp
  map_rel_iff' {A B} := by
    change (decide ((0 : Fin 2) ∈ A) ≤ decide ((0 : Fin 2) ∈ B) ∧
        decide ((1 : Fin 2) ∈ A) ≤ decide ((1 : Fin 2) ∈ B)) ↔ A ⊆ B
    have hdec : ∀ (p q : Prop) [Decidable p] [Decidable q],
        (decide p ≤ decide q) ↔ (p → q) := by
      intro p q _ _
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    rw [hdec, hdec]
    refine ⟨fun h i hi ↦ ?_, fun h ↦ ⟨fun h0 ↦ h h0, fun h1 ↦ h h1⟩⟩
    fin_cases i
    · exact h.1 hi
    · exact h.2 hi

/-- Exact value $D(2) = 6$, via the order isomorphism $\mathcal{B}_2 \simeq_o \mathrm{Bool} \times
\mathrm{Bool}$. -/
theorem dedekindNumber_two : dedekindNumber 2 = 6 := by
  rw [dedekindNumber_def,
    Nat.card_congr (Order.Antichain.map finsetFinTwoOrderIsoBoolProd),
    Order.Antichain.natCard_bool_prod_bool]

/-- Middle-layer lower bound $2^{\binom{n}{\lfloor n / 2 \rfloor}} \le D(n)$ for all
$n \in \mathbb{N}$. -/
theorem two_pow_choose_half_le_dedekindNumber (n : ℕ) :
    2 ^ (n.choose (n / 2)) ≤ dedekindNumber n := by
  classical
  let mid := powersetCard (n / 2) (univ : Finset (Fin n))
  let toAntichain : ↥mid.powerset → Order.Antichain (Finset (Fin n)) := fun 𝒜 ↦
    ⟨(𝒜.val : Set (Finset (Fin n))), by
      intro A hA B hB hne hsub
      have hAm := mem_powersetCard_univ.mp (mem_powerset.mp 𝒜.property hA)
      have hBm := mem_powersetCard_univ.mp (mem_powerset.mp 𝒜.property hB)
      exact hne (eq_of_subset_of_card_le hsub (by omega))⟩
  have hinj : Function.Injective toAntichain := fun 𝒜₁ 𝒜₂ h ↦
    Subtype.ext (Finset.coe_injective
      (congrArg (SetLike.coe : Order.Antichain (Finset (Fin n)) → Set _) h))
  have hle := card_le_dedekindNumber_of_injective_antichain toAntichain hinj
  have hcard : Nat.card ↥mid.powerset = 2 ^ n.choose (n / 2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset,
      card_powersetCard, card_univ, Fintype.card_fin]
  exact hcard ▸ hle

/-- Every Dedekind number $D(n)$ is strictly positive. -/
theorem dedekindNumber_pos (n : ℕ) : 0 < dedekindNumber n :=
  lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) (two_pow_choose_half_le_dedekindNumber n)

/-- Strict gap witness at $n = 2$: $D(2) = 6 > 4 = 2^{\binom{2}{1}}$. -/
theorem not_dedekindNumber_le_two_pow_choose_half_two :
    ¬ dedekindNumber 2 ≤ 2 ^ ((2 : ℕ).choose (2 / 2)) := by
  rw [dedekindNumber_two]
  decide

end Basic

/-! ### Central band and permutation-averaged SCD supersaturation -/

section CentralBandSupersat

/-- The central band
$B_{n,\delta} = \{A \subseteq \mathrm{Fin}\,n : \big||A| - n / 2\big| \le \delta\}$
in the Boolean lattice $\mathcal{B}_n$. -/
noncomputable def centralBand (n : ℕ) (δ : ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact (univ : Finset (Finset (Fin n))).filter fun A ↦ |(A.card : ℝ) - (n : ℝ) / 2| ≤ δ

/-- Definitional unfolding of `Finset.centralBand`. -/
theorem centralBand_def (n : ℕ) (δ : ℝ) :
    centralBand n δ = by
      classical
      exact (univ : Finset (Finset (Fin n))).filter
        fun A ↦ |(A.card : ℝ) - (n : ℝ) / 2| ≤ δ :=
  rfl

/-- Membership characterization for `Finset.centralBand`. -/
@[simp, grind =]
theorem mem_centralBand_iff {n : ℕ} {δ : ℝ} {A : Finset (Fin n)} :
    A ∈ centralBand n δ ↔ |(A.card : ℝ) - (n : ℝ) / 2| ≤ δ := by
  classical
  rw [centralBand_def, Finset.filter_congr_decidable]
  simp

/-- Boolean Hoeffding tail bound for the complement of `Finset.centralBand`: for $n > 0$ and
$\delta \ge 0$, $|(\mathrm{centralBand}\,n\,\delta)^c| \le 2 \cdot 2^n \exp(-2\delta^2 / n)$. -/
theorem card_compl_centralBand_le_of_pos {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (#((centralBand n δ)ᶜ) : ℝ) ≤ 2 * (2 : ℝ) ^ n * Real.exp (-2 * δ ^ 2 / (n : ℝ)) := by
  classical
  have hsub : (centralBand n δ)ᶜ ⊆
      (univ : Finset (Finset (Fin n))).filter fun X ↦ δ ≤ |(X.card : ℝ) - (n : ℝ) / 2| := by
    intro X hX
    rw [Finset.mem_compl, mem_centralBand_iff, not_le] at hX
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX.le⟩
  have hcard : (#((centralBand n δ)ᶜ) : ℝ) ≤
      (((univ : Finset (Finset (Fin n))).filter
          fun X ↦ δ ≤ |(X.card : ℝ) - (n : ℝ) / 2|).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (card_filter_le_abs_sub_le_two_mul_pow_mul_exp (Nat.succ_le_of_lt hn) hδ)

private def finFunFinTwoOrderIsoFinset (n : ℕ) : (Fin n → Fin 2) ≃o Finset (Fin n) where
  toFun f := (univ : Finset (Fin n)).filter fun i ↦ f i = 1
  invFun A i := if i ∈ A then 1 else 0
  left_inv f := funext fun i ↦ by
    have h01 : f i = 0 ∨ f i = 1 := by omega
    rcases h01 with h | h <;> simp [h]
  right_inv A := by
    ext i
    by_cases hi : i ∈ A <;> simp [hi]
  map_rel_iff' {f g} := by
    change ((univ : Finset (Fin n)).filter fun i ↦ f i = 1) ⊆
        ((univ : Finset (Fin n)).filter fun i ↦ g i = 1) ↔ f ≤ g
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · have h01 : f i = 0 ∨ f i = 1 := by omega
      rcases h01 with hf0 | hf1
      · change (f i : ℕ) ≤ (g i : ℕ); omega
      · have hg1 : g i = 1 :=
          (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf1⟩))).2
        change (f i : ℕ) ≤ (g i : ℕ); omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hle : (f i : ℕ) ≤ (g i : ℕ) := h i
      omega

private lemma chainProdRank_eq_card_finFunFinTwoOrderIsoFinset (n : ℕ) (f : Fin n → Fin 2) :
    (finFunFinTwoOrderIsoFinset n f).card = chainProdRank (fun _ : Fin n ↦ 1) f := by
  rw [chainProdRank_def]
  change ((univ : Finset (Fin n)).filter fun i ↦ f i = 1).card = ∑ i : Fin n, (f i : ℕ)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h01 : f i = 0 ∨ f i = 1 := by omega
  rcases h01 with h | h <;> simp [h]

private def permFinsetOrderIso {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (Fin n) ≃o Finset (Fin n) where
  toEquiv :=
    { toFun := fun A ↦ A.map π.toEmbedding
      invFun := fun A ↦ A.map π.symm.toEmbedding
      left_inv := fun A ↦ by ext i; simp
      right_inv := fun A ↦ by ext i; simp }
  map_rel_iff' := Finset.map_subset_map

private lemma card_comparablePairs_of_isChain {P : Type*} [PartialOrder P]
    {T : Finset P} (hT : IsChain (· ≤ ·) (T : Set P)) :
    2 * (#(comparablePairs T) : ℝ) = (#T : ℝ) ^ 2 - (#T : ℝ) := by
  classical
  let above : Finset (P × P) := (T ×ˢ T).filter fun p ↦ p.1 < p.2
  let below : Finset (P × P) := (T ×ˢ T).filter fun p ↦ p.2 < p.1
  let diag : Finset (P × P) := T.map ⟨fun x ↦ (x, x), fun x y h ↦ (Prod.mk.inj h).1⟩
  have habove_eq : above = comparablePairs T := by
    rw [comparablePairs_eq_filter]
  have hbelow_eq : #below = #above := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [below, above, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p q _ _ hpq
      exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
    · intro p hp
      simp only [above, below, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hpart : T ×ˢ T = above ∪ below ∪ diag := by
    ext ⟨x, y⟩
    simp only [Finset.mem_product, Finset.mem_union, Finset.mem_filter, Finset.mem_map,
      above, below, diag]
    refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_ne x y with rfl | hne
      · exact Or.inr ⟨x, hx, rfl⟩
      · rcases hT hx hy hne with hle | hle
        · exact Or.inl (Or.inl ⟨⟨hx, hy⟩, lt_of_le_of_ne hle hne⟩)
        · exact Or.inl (Or.inr ⟨⟨hx, hy⟩, lt_of_le_of_ne hle hne.symm⟩)
    · rcases h with (⟨⟨hx, hy⟩, _⟩ | ⟨⟨hx, hy⟩, _⟩) | ⟨z, hz, hzeq⟩
      · exact ⟨hx, hy⟩
      · exact ⟨hx, hy⟩
      · cases hzeq; exact ⟨hz, hz⟩
  have hdisj1 : Disjoint above below := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [above, below, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hdisj2 : Disjoint (above ∪ below) diag := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_union, above, below, Finset.mem_filter, Finset.mem_map, diag] at h1 h2
    rcases h2 with ⟨z, _, rfl⟩
    rcases h1 with h1 | h1 <;> exact lt_irrefl z h1.2
  have hcard_nat : #T * #T = 2 * #(comparablePairs T) + #T := by
    have hprod := congrArg Finset.card hpart
    rw [Finset.card_product, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, hbelow_eq, habove_eq, Finset.card_map] at hprod
    omega
  have hcard_real : (#T : ℝ) * (#T : ℝ) = 2 * (#(comparablePairs T) : ℝ) + (#T : ℝ) := by
    exact_mod_cast hcard_nat
  linarith

private lemma choose_ge_self_of_pos_of_lt {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    m ≤ m.choose r := by
  have hhalf : ∀ k, 1 ≤ k → k ≤ m / 2 → m ≤ m.choose k := by
    intro k hk1 hk2
    have hstep : ∀ a b, a ≤ b → b ≤ m / 2 → m.choose a ≤ m.choose b := by
      intro a b hab hb
      induction hab with
      | refl => exact le_rfl
      | @step d _ ih =>
        exact (ih (le_trans (Nat.le_succ _) hb)).trans
          (Nat.choose_le_succ_of_lt_half_left (Nat.lt_of_succ_le hb))
    simpa using hstep 1 k hk1 hk2
  rcases le_or_gt r (m / 2) with hr_le | hr_gt
  · exact hhalf r hr1 hr_le
  · rw [← Nat.choose_symm hrm.le]
    exact hhalf (m - r) (by omega) (by omega)

private lemma card_perm_map_pair_le {n : ℕ} (A' B' A B : Finset (Fin n))
    (hkA : #A' = #A) (hjB : #B' = #B) (hAB' : A' ⊆ B') (hAB : A ⊆ B) :
    #((univ : Finset (Equiv.Perm (Fin n))).filter
        fun π ↦ A'.map π.toEmbedding = A ∧ B'.map π.toEmbedding = B) ≤
      Nat.factorial #A * Nat.factorial (#B - #A) * Nat.factorial (n - #B) := by
  classical
  let F := (univ : Finset (Equiv.Perm (Fin n))).filter
    fun π ↦ A'.map π.toEmbedding = A ∧ B'.map π.toEmbedding = B
  let Target := (↥A' ≃ ↥A) × (↥(B' \ A') ≃ ↥(B \ A)) × (↥(B'ᶜ) ≃ ↥(Bᶜ))
  let toTarget : F → Target := fun ⟨π, hπ⟩ ↦
    let hπ_spec := (Finset.mem_filter.mp hπ).2
    have hA_eq : A'.map π.toEmbedding = A := hπ_spec.1
    have hB_eq : B'.map π.toEmbedding = B := hπ_spec.2
    let eA : ↥A' ≃ ↥A :=
      { toFun := fun x ↦ ⟨π x.val, hA_eq ▸ Finset.mem_map_of_mem _ x.property⟩
        invFun := fun y ↦ ⟨π.symm y.val, by
          have hy : y.val ∈ A'.map π.toEmbedding := hA_eq.symm ▸ y.property
          obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hy
          have hzeq : z = π.symm y.val := π.eq_symm_apply.mpr hzx
          exact hzeq ▸ hz⟩
        left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.val) }
    let eBA : ↥(B' \ A') ≃ ↥(B \ A) :=
      { toFun := fun x ↦ ⟨π x.val, Finset.mem_sdiff.mpr
          ⟨hB_eq ▸ Finset.mem_map_of_mem _ (Finset.mem_sdiff.mp x.property).1, fun hxA ↦ by
            have hxA' : π x.val ∈ A'.map π.toEmbedding := hA_eq.symm ▸ hxA
            obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hxA'
            exact (Finset.mem_sdiff.mp x.property).2 (π.injective hzx ▸ hz)⟩⟩
        invFun := fun y ↦ ⟨π.symm y.val, Finset.mem_sdiff.mpr
          ⟨by
            have hyB : y.val ∈ B'.map π.toEmbedding :=
              hB_eq.symm ▸ (Finset.mem_sdiff.mp y.property).1
            obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hyB
            have hzeq : z = π.symm y.val := π.eq_symm_apply.mpr hzy
            exact hzeq ▸ hz,
          fun hxA' ↦ (Finset.mem_sdiff.mp y.property).2
            ((congrArg (y.val ∈ ·) hA_eq).mp
              (Finset.mem_map.mpr ⟨π.symm y.val, hxA', π.apply_symm_apply y.val⟩))⟩⟩
        left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.val) }
    let eC : ↥(B'ᶜ) ≃ ↥(Bᶜ) :=
      { toFun := fun x ↦ ⟨π x.val, Finset.mem_compl.mpr fun hxB ↦ by
          have hxB' : π x.val ∈ B'.map π.toEmbedding := hB_eq.symm ▸ hxB
          obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hxB'
          exact (Finset.mem_compl.mp x.property) (π.injective hzx ▸ hz)⟩
        invFun := fun y ↦ ⟨π.symm y.val, Finset.mem_compl.mpr fun hxB' ↦
          (Finset.mem_compl.mp y.property)
            ((congrArg (y.val ∈ ·) hB_eq).mp
              (Finset.mem_map.mpr ⟨π.symm y.val, hxB', π.apply_symm_apply y.val⟩))⟩
        left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.val) }
    (eA, eBA, eC)
  have hinj : Function.Injective toTarget := by
    intro ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ heq
    refine Subtype.ext (Equiv.ext fun i ↦ ?_)
    by_cases hiA : i ∈ A'
    · have := congrArg (fun t : Target ↦ (t.1 ⟨i, hiA⟩).val) heq
      exact this
    · by_cases hiB : i ∈ B'
      · have := congrArg (fun t : Target ↦ (t.2.1 ⟨i, Finset.mem_sdiff.mpr ⟨hiB, hiA⟩⟩).val) heq
        exact this
      · have := congrArg (fun t : Target ↦ (t.2.2 ⟨i, Finset.mem_compl.mpr hiB⟩).val) heq
        exact this
  have hcard_le : Fintype.card ↥F ≤ Fintype.card Target :=
    Fintype.card_le_of_injective toTarget hinj
  have h1 : Fintype.card (↥A' ≃ ↥A) = Nat.factorial #A := by
    have hcard_eq : Fintype.card ↥A' = Fintype.card ↥A := by
      rw [Fintype.card_coe, Fintype.card_coe, hkA]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard_eq), Fintype.card_coe, hkA]
  have h2 : Fintype.card (↥(B' \ A') ≃ ↥(B \ A)) = Nat.factorial (#B - #A) := by
    have hcard_eq : Fintype.card ↥(B' \ A') = Fintype.card ↥(B \ A) := by
      rw [Fintype.card_coe, Fintype.card_coe,
        Finset.card_sdiff_of_subset hAB', Finset.card_sdiff_of_subset hAB, hkA, hjB]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard_eq), Fintype.card_coe,
      Finset.card_sdiff_of_subset hAB', hkA, hjB]
  have h3 : Fintype.card (↥(B'ᶜ) ≃ ↥(Bᶜ)) = Nat.factorial (n - #B) := by
    have hcard_eq : Fintype.card ↥(B'ᶜ) = Fintype.card ↥(Bᶜ) := by
      rw [Fintype.card_coe, Fintype.card_coe,
        Finset.card_compl, Finset.card_compl, Fintype.card_fin, hjB]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard_eq), Fintype.card_coe, Finset.card_compl,
      Fintype.card_fin, hjB]
  rw [Fintype.card_coe] at hcard_le
  rw [Fintype.card_prod, Fintype.card_prod, h1, h2, h3, ← mul_assoc] at hcard_le
  exact hcard_le

/-- **Permutation-Averaged Symmetric Chain Supersaturation on the Central Band**: for
$\delta < n / 2$, every family $S \subseteq \mathrm{centralBand}\,n\,\delta$ spans at least
$(n / 2 - \delta) \cdot \frac{|S|(|S| - N_n)}{2 N_n}$ strict comparable pairs, where
$N_n = \binom{n}{\lfloor n / 2 \rfloor}$. -/
theorem le_card_comparablePairs_of_subset_centralBand {n : ℕ} {δ : ℝ}
    (hδ : δ < (n : ℝ) / 2) {S : Finset (Finset (Fin n))} (hS : S ⊆ centralBand n δ) :
    ((n : ℝ) / 2 - δ) *
        ((#S : ℝ) * ((#S : ℝ) - (n.choose (n / 2) : ℝ)) / (2 * (n.choose (n / 2) : ℝ))) ≤
      (#(comparablePairs S) : ℝ) := by
  classical
  obtain ⟨𝒞_prod, h𝒞_prod⟩ := exists_isSymmetricChainDecomp_chainProd (fun _ : Fin n ↦ 1)
  have hsum_top : (∑ _i : Fin n, 1) = n := by simp
  rw [hsum_top] at h𝒞_prod
  let 𝒞₀ :=
    𝒞_prod.map (Finset.mapEmbedding (finFunFinTwoOrderIsoFinset n).toEquiv.toEmbedding).toEmbedding
  have h𝒞₀ : IsSymmetricChainDecomp Finset.card n 𝒞₀ := by
    refine OrderIso.isSymmetricChainDecomp_map (finFunFinTwoOrderIsoFinset n) ?_ h𝒞_prod
    intro f
    exact chainProdRank_eq_card_finFunFinTwoOrderIsoFinset n f
  have hlayer : ∀ k, rankLayer Finset.card k =
      powersetCard k (univ : Finset (Fin n)) := fun k ↦ by
    ext A
    simp [mem_rankLayer_iff]
  let N : ℕ := n.choose (n / 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hcard_𝒞₀ : #𝒞₀ = N := by
    rw [h𝒞₀.card_eq_card_rankLayer_half, hlayer, card_powersetCard, card_univ, Fintype.card_fin]
  let covers : Equiv.Perm (Fin n) → Finset (Fin n) × Finset (Fin n) → Prop :=
    fun π p ↦ ∃ C ∈ 𝒞₀, p.1.map π.symm.toEmbedding ∈ C ∧ p.2.map π.symm.toEmbedding ∈ C
  have hperm_lb : ∀ π : Equiv.Perm (Fin n),
      (#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ)) ≤
        (#((comparablePairs S).filter (covers π)) : ℝ) := by
    intro π
    let 𝒟 :=
      𝒞₀.map (Finset.mapEmbedding (permFinsetOrderIso π).toEquiv.toEmbedding).toEmbedding
    have h𝒟 : IsSymmetricChainDecomp Finset.card n 𝒟 := by
      refine OrderIso.isSymmetricChainDecomp_map (permFinsetOrderIso π) ?_ h𝒞₀
      intro A
      exact Finset.card_map _
    have h𝒟_card : #𝒟 = N := by
      dsimp only [𝒟]
      rw [Finset.card_map, hcard_𝒞₀]
    have hpartS : S = 𝒟.biUnion fun D ↦ S ∩ D := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      refine ⟨fun hA ↦ ?_, fun ⟨_, _, hA, _⟩ ↦ hA⟩
      obtain ⟨D, ⟨hD, hAD⟩, _⟩ := h𝒟.existsUnique_mem A
      exact ⟨D, hD, hA, hAD⟩
    have hdisj_inter : (𝒟 : Set (Finset (Finset (Fin n)))).PairwiseDisjoint fun D ↦ S ∩ D :=
      fun D₁ hD₁ D₂ hD₂ hne ↦
        (h𝒟.pairwiseDisjoint hD₁ hD₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum_inter : ∑ D ∈ 𝒟, (#(S ∩ D) : ℝ) = (#S : ℝ) := by
      have hnat : ∑ D ∈ 𝒟, #(S ∩ D) = #S := by
        conv_rhs => rw [hpartS]
        exact (Finset.card_biUnion hdisj_inter).symm
      exact_mod_cast hnat
    have hcs : (#S : ℝ) ^ 2 ≤ (N : ℝ) * ∑ D ∈ 𝒟, (#(S ∩ D) : ℝ) ^ 2 := by
      rw [← hsum_inter, ← h𝒟_card]
      exact sq_sum_le_card_mul_sum_sq
    have hcp_disj :
        (𝒟 : Set (Finset (Finset (Fin n)))).PairwiseDisjoint fun D ↦ comparablePairs (S ∩ D) := by
      intro D₁ hD₁ D₂ hD₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_comparablePairs_iff] at hp1 hp2
      exact Finset.disjoint_left.mp (h𝒟.pairwiseDisjoint hD₁ hD₂ hne)
        (Finset.mem_inter.mp hp1.1).2 (Finset.mem_inter.mp hp2.1).2
    have hcp_union :
        (𝒟.biUnion fun D ↦ comparablePairs (S ∩ D)) =
          (comparablePairs S).filter (covers π) := by
      ext ⟨A, B⟩
      simp only [Finset.mem_biUnion, mem_comparablePairs_iff, Finset.mem_inter, Finset.mem_filter,
        covers, 𝒟, Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
      constructor
      · rintro ⟨D, ⟨C, hC, rfl⟩, ⟨hAS, hAD⟩, ⟨hBS, hBD⟩, hAB⟩
        refine ⟨⟨hAS, hBS, hAB⟩, C, hC, ?_, ?_⟩
        · obtain ⟨A', hA'C, hA'eq⟩ := Finset.mem_map.mp hAD
          have : A.map π.symm.toEmbedding = A' := by
            ext i; simp [← hA'eq, permFinsetOrderIso]
          exact this ▸ hA'C
        · obtain ⟨B', hB'C, hB'eq⟩ := Finset.mem_map.mp hBD
          have : B.map π.symm.toEmbedding = B' := by
            ext i; simp [← hB'eq, permFinsetOrderIso]
          exact this ▸ hB'C
      · rintro ⟨⟨hAS, hBS, hAB⟩, C, hC, hAC, hBC⟩
        refine ⟨C.map (permFinsetOrderIso π).toEquiv.toEmbedding, ⟨C, hC, rfl⟩,
          ⟨hAS, Finset.mem_map.mpr ⟨A.map π.symm.toEmbedding, hAC, ?_⟩⟩,
          ⟨hBS, Finset.mem_map.mpr ⟨B.map π.symm.toEmbedding, hBC, ?_⟩⟩, hAB⟩
        · ext i; simp [permFinsetOrderIso]
        · ext i; simp [permFinsetOrderIso]
    have hsum_cp :
        (#((comparablePairs S).filter (covers π)) : ℝ) =
          ∑ D ∈ 𝒟, (#(comparablePairs (S ∩ D)) : ℝ) := by
      have hnat : #((comparablePairs S).filter (covers π)) =
          ∑ D ∈ 𝒟, #(comparablePairs (S ∩ D)) := by
        rw [← hcp_union, Finset.card_biUnion hcp_disj]
      exact_mod_cast hnat
    have hsum_chain :
        2 * ∑ D ∈ 𝒟, (#(comparablePairs (S ∩ D)) : ℝ) =
          ∑ D ∈ 𝒟, (#(S ∩ D) : ℝ) ^ 2 - (#S : ℝ) := by
      rw [Finset.mul_sum]
      have hterm : ∀ D ∈ 𝒟, 2 * (#(comparablePairs (S ∩ D)) : ℝ) =
          (#(S ∩ D) : ℝ) ^ 2 - (#(S ∩ D) : ℝ) := fun D hD ↦ by
        have hch : IsChain (· ≤ ·) ((S ∩ D : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :=
          (h𝒟.isSymmetricChain hD).isChain.mono Finset.inter_subset_right
        exact card_comparablePairs_of_isChain hch
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsum_inter]
    have hdiv2 : (#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ)) =
        ((#S : ℝ) ^ 2 / (N : ℝ) - (#S : ℝ)) / 2 := by
      have hnum : (#S : ℝ) ^ 2 / (N : ℝ) - (#S : ℝ) =
          (#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (N : ℝ) := by
        rw [mul_sub, sub_div, mul_div_cancel_right₀ _ hN_pos.ne', sq]
      rw [hnum, div_div, mul_comm (N : ℝ) 2]
    rw [hdiv2, hsum_cp]
    have hcs' : (#S : ℝ) ^ 2 / (N : ℝ) ≤ ∑ D ∈ 𝒟, (#(S ∩ D) : ℝ) ^ 2 :=
      (div_le_iff₀ hN_pos).mpr (by linarith)
    linarith
  have hperm_ub : ∀ p ∈ comparablePairs S,
      (#((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π p) : ℝ) *
        ((n : ℝ) / 2 - δ) ≤ (Nat.factorial n : ℝ) := by
    intro ⟨A, B⟩ hp
    rw [mem_comparablePairs_iff] at hp
    rcases hp with ⟨hAS, hBS, hAB⟩
    set k : ℕ := #A
    set j : ℕ := #B
    have hkj : k < j := Finset.card_lt_card hAB
    have hA_band := mem_centralBand_iff.mp (hS hAS)
    have hB_band := mem_centralBand_iff.mp (hS hBS)
    have hj_real : (j : ℝ) ≤ (n : ℝ) / 2 + δ := (abs_le.mp hB_band).2 |> fun h ↦ by linarith
    have hk_real : (k : ℝ) ≤ (n : ℝ) / 2 + δ := (abs_le.mp hA_band).2 |> fun h ↦ by linarith
    have hjn : j < n := by
      have hj_lt_real : (j : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast hj_lt_real
    let Pkj : Finset (Finset (Fin n) × Finset (Fin n)) :=
      (powersetCard k (univ : Finset (Fin n)) ×ˢ powersetCard j (univ : Finset (Fin n))).filter
        fun q ↦ q.1 ⊂ q.2 ∧ ∃ C ∈ 𝒞₀, q.1 ∈ C ∧ q.2 ∈ C
    have hPkj_card : #Pkj ≤ n.choose k := by
      have hinj : (Pkj : Set (Finset (Fin n) × Finset (Fin n))).InjOn Prod.fst := by
        rintro ⟨A₁', B₁'⟩ h₁ ⟨A₂', B₂'⟩ h₂ hfst
        dsimp only at hfst
        subst hfst
        simp only [Pkj, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          mem_powersetCard_univ] at h₁ h₂
        obtain ⟨C₁, hC₁, hA₁C, hB₁C⟩ := h₁.2.2
        obtain ⟨C₂, hC₂, hA₂C, hB₂C⟩ := h₂.2.2
        have hC_eq : C₁ = C₂ :=
          ((h𝒞₀.existsUnique_mem A₁').unique ⟨hC₁, hA₁C⟩ ⟨hC₂, hA₂C⟩)
        subst hC_eq
        have hBeq := (h𝒞₀.isSymmetricChain hC₁).injOn hB₁C hB₂C (h₁.1.2.trans h₂.1.2.symm)
        exact Prod.ext rfl hBeq
      have himg_sub : Pkj.image Prod.fst ⊆ powersetCard k (univ : Finset (Fin n)) := by
        intro A' hA'
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hA'
        simp only [Pkj, Finset.mem_filter, Finset.mem_product] at hq
        exact hq.1.1
      calc #Pkj = #(Pkj.image Prod.fst) := (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(powersetCard k (univ : Finset (Fin n))) := Finset.card_le_card himg_sub
        _ = n.choose k := by simp
    let fiber : Finset (Fin n) × Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun q ↦
      (univ : Finset (Equiv.Perm (Fin n))).filter
        fun π ↦ q.1.map π.toEmbedding = A ∧ q.2.map π.toEmbedding = B
    have hcov_sub :
        ((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π (A, B)) ⊆
          Pkj.biUnion fiber := by
      intro π hπ
      obtain ⟨-, C, hC, hAC, hBC⟩ := Finset.mem_filter.mp hπ
      let A' := A.map π.symm.toEmbedding
      let B' := B.map π.symm.toEmbedding
      have hA'_card : #A' = k := Finset.card_map _
      have hB'_card : #B' = j := Finset.card_map _
      have hAB'_ssub : A' ⊂ B' := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.map_subset_map.mpr hAB.le, fun heq ↦ hAB.ne ?_⟩
        ext i
        have hi := congrArg (π.symm i ∈ ·) heq
        simpa [A', B'] using hi
      have hqP : (A', B') ∈ Pkj := by
        simp only [Pkj, Finset.mem_filter, Finset.mem_product, mem_powersetCard_univ]
        exact ⟨⟨hA'_card, hB'_card⟩, hAB'_ssub, C, hC, hAC, hBC⟩
      refine Finset.mem_biUnion.mpr ⟨(A', B'), hqP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      constructor
      · ext i
        simp only [A', Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨x, ⟨y, hy, hyx⟩, hxi⟩ ↦ by subst hyx; subst hxi; simpa using hy,
          fun hi ↦ ⟨π.symm i, ⟨i, hi, rfl⟩, π.apply_symm_apply i⟩⟩
      · ext i
        simp only [B', Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨x, ⟨y, hy, hyx⟩, hxi⟩ ↦ by subst hyx; subst hxi; simpa using hy,
          fun hi ↦ ⟨π.symm i, ⟨i, hi, rfl⟩, π.apply_symm_apply i⟩⟩
    have hfiber_le : ∀ q ∈ Pkj,
        #(fiber q) ≤ Nat.factorial k * Nat.factorial (j - k) * Nat.factorial (n - j) := by
      intro q hq
      simp only [Pkj, Finset.mem_filter, Finset.mem_product, mem_powersetCard_univ] at hq
      exact card_perm_map_pair_le q.1 q.2 A B hq.1.1 hq.1.2 hq.2.1.le hAB.le
    have hcov_nat :
        #((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π (A, B)) ≤
          n.choose k * (Nat.factorial k * Nat.factorial (j - k) * Nat.factorial (n - j)) := by
      calc #((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π (A, B))
          ≤ #(Pkj.biUnion fiber) := Finset.card_le_card hcov_sub
        _ ≤ ∑ q ∈ Pkj, #(fiber q) := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ Pkj, Nat.factorial k * Nat.factorial (j - k) * Nat.factorial (n - j) :=
            Finset.sum_le_sum hfiber_le
        _ = #Pkj * (Nat.factorial k * Nat.factorial (j - k) * Nat.factorial (n - j)) := by simp
        _ ≤ n.choose k * (Nat.factorial k * Nat.factorial (j - k) * Nat.factorial (n - j)) :=
            Nat.mul_le_mul_right _ hPkj_card
    have hbinom_id :
        n.choose k * (Nat.factorial k * Nat.factorial (j - k) * Nat.factorial (n - j)) *
          (n - k).choose (j - k) = Nat.factorial n := by
      have h1 : (n - k).choose (j - k) * Nat.factorial (j - k) * Nat.factorial (n - j) =
          Nat.factorial (n - k) := by
        have hsub : n - k - (j - k) = n - j := by omega
        have hmul := Nat.choose_mul_factorial_mul_factorial (show j - k ≤ n - k by omega)
        rwa [hsub] at hmul
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
      calc n.choose k * (Nat.factorial k * Nat.factorial (j - k) * Nat.factorial (n - j)) *
            (n - k).choose (j - k)
          = n.choose k * Nat.factorial k *
              ((n - k).choose (j - k) * Nat.factorial (j - k) * Nat.factorial (n - j)) := by ring
        _ = n.choose k * Nat.factorial k * Nat.factorial (n - k) := by rw [h1]
        _ = Nat.factorial n := h2
    have hchoose_lb : n - k ≤ (n - k).choose (j - k) :=
      choose_ge_self_of_pos_of_lt (by omega) (by omega)
    have hgap_le : (n : ℝ) / 2 - δ ≤ ((n - k).choose (j - k) : ℝ) := by
      have hnk_real : (n : ℝ) / 2 - δ ≤ (n : ℝ) - (k : ℝ) := by linarith
      have hnk_cast : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have hchoose_real : ((n - k : ℕ) : ℝ) ≤ ((n - k).choose (j - k) : ℝ) := by
        exact_mod_cast hchoose_lb
      exact hnk_real.trans (hnk_cast ▸ hchoose_real)
    have hcov_real :
        (#((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π (A, B)) : ℝ) ≤
          ((n.choose k * (Nat.factorial k * Nat.factorial (j - k) * Nat.factorial (n - j)) : ℕ) :
            ℝ) := by
      exact_mod_cast hcov_nat
    have hbinom_real :
        ((n.choose k * (Nat.factorial k * Nat.factorial (j - k) * Nat.factorial (n - j)) : ℕ) :
            ℝ) * ((n - k).choose (j - k) : ℝ) = (Nat.factorial n : ℝ) := by
      exact_mod_cast hbinom_id
    calc (#((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π (A, B)) : ℝ) *
          ((n : ℝ) / 2 - δ)
        ≤ ((n.choose k * (Nat.factorial k * Nat.factorial (j - k) * Nat.factorial (n - j)) : ℕ) :
              ℝ) * ((n - k).choose (j - k) : ℝ) :=
          mul_le_mul hcov_real hgap_le (by linarith) (Nat.cast_nonneg _)
      _ = (Nat.factorial n : ℝ) := hbinom_real
  have hsum_lb :
      (Nat.factorial n : ℝ) * ((#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ))) ≤
        ∑ p ∈ comparablePairs S,
          (#((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π p) : ℝ) := by
    have hcard_perm_real : (#(univ : Finset (Equiv.Perm (Fin n))) : ℝ) = (Nat.factorial n : ℝ) := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have h1 : (Nat.factorial n : ℝ) * ((#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ))) ≤
        ∑ π : Equiv.Perm (Fin n), (#((comparablePairs S).filter (covers π)) : ℝ) := by
      calc (Nat.factorial n : ℝ) * ((#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ)))
          = ∑ _π : Equiv.Perm (Fin n),
              (#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_perm_real]
        _ ≤ ∑ π : Equiv.Perm (Fin n),
              (#((comparablePairs S).filter (covers π)) : ℝ) :=
            Finset.sum_le_sum fun π _ ↦ hperm_lb π
    have hdouble :
        (∑ π : Equiv.Perm (Fin n), #((comparablePairs S).filter (covers π))) =
          ∑ p ∈ comparablePairs S,
            #((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π p) := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hdouble_real :
        (∑ π : Equiv.Perm (Fin n), (#((comparablePairs S).filter (covers π)) : ℝ)) =
          ∑ p ∈ comparablePairs S,
            (#((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π p) : ℝ) := by
      exact_mod_cast hdouble
    rwa [← hdouble_real]
  have hgap_pos : 0 < (n : ℝ) / 2 - δ := by linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcomb :
      (Nat.factorial n : ℝ) * (((n : ℝ) / 2 - δ) *
          ((#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ)))) ≤
        (Nat.factorial n : ℝ) * (#(comparablePairs S) : ℝ) := by
    calc (Nat.factorial n : ℝ) * (((n : ℝ) / 2 - δ) *
            ((#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ))))
        = ((Nat.factorial n : ℝ) * ((#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ)))) *
            ((n : ℝ) / 2 - δ) := by ring
      _ ≤ (∑ p ∈ comparablePairs S,
            (#((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π p) : ℝ)) *
            ((n : ℝ) / 2 - δ) :=
          mul_le_mul_of_nonneg_right hsum_lb hgap_pos.le
      _ = ∑ p ∈ comparablePairs S,
            (#((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ covers π p) : ℝ) *
              ((n : ℝ) / 2 - δ) := Finset.sum_mul _ _ _
      _ ≤ ∑ _p ∈ comparablePairs S, (Nat.factorial n : ℝ) := Finset.sum_le_sum hperm_ub
      _ = (Nat.factorial n : ℝ) * (#(comparablePairs S) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact le_of_mul_le_mul_left hcomb hfac_pos

/-- Concrete non-vacuity and sharpness witnesses on `centralBand`: for $n = 3$ and $\delta = 1/2$,
the central band `centralBand 3 (1 / 2)` is nonempty and spans positive strict comparable pairs
(attaining the SCD supersaturation bound $3 \le 6$), whereas the uniform layer
`powersetCard 1 univ ⊆ centralBand 3 (1 / 2)` spans zero comparable pairs. -/
theorem centralBand_comparablePairs_witnesses :
    (centralBand 3 (1 / 2)).Nonempty ∧
      0 < #(comparablePairs (centralBand 3 (1 / 2))) ∧
      ((3 : ℝ) / 2 - 1 / 2) *
          ((#(centralBand 3 (1 / 2)) : ℝ) *
            ((#(centralBand 3 (1 / 2)) : ℝ) - ((3 : ℕ).choose (3 / 2) : ℝ)) /
            (2 * ((3 : ℕ).choose (3 / 2) : ℝ))) ≤
        (#(comparablePairs (centralBand 3 (1 / 2))) : ℝ) ∧
      (powersetCard 1 (univ : Finset (Fin 3)) ⊆ centralBand 3 (1 / 2) ∧
        comparablePairs (powersetCard 1 (univ : Finset (Fin 3))) = ∅) := by
  have hmem0 : ({0} : Finset (Fin 3)) ∈ centralBand 3 (1 / 2) := by
    rw [mem_centralBand_iff]
    norm_num
  have hmem01 : ({0, 1} : Finset (Fin 3)) ∈ centralBand 3 (1 / 2) := by
    rw [mem_centralBand_iff]
    norm_num
  have hcp_pos : 0 < #(comparablePairs (centralBand 3 (1 / 2))) := by
    refine Finset.card_pos.mpr ⟨({0}, {0, 1}), mem_comparablePairs_iff.mpr ⟨hmem0, hmem01, ?_⟩⟩
    decide
  have hsup := le_card_comparablePairs_of_subset_centralBand (n := 3)
    (by norm_num : (1 / 2 : ℝ) < (3 : ℝ) / 2) Subset.rfl
  have hsub1 : powersetCard 1 (univ : Finset (Fin 3)) ⊆ centralBand 3 (1 / 2) := fun A hA ↦ by
    rw [mem_centralBand_iff, (mem_powersetCard_univ.mp hA)]
    norm_num
  have hzero : comparablePairs (powersetCard 1 (univ : Finset (Fin 3))) = ∅ := by
    rw [comparablePairs_eq_empty_iff]
    intro A hA B hB hne hsub
    have hAc := mem_powersetCard_univ.mp hA
    have hBc := mem_powersetCard_univ.mp hB
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  exact ⟨⟨{0}, hmem0⟩, hcp_pos, hsup, hsub1, hzero⟩

end CentralBandSupersat

/-! ### Kleitman's theorem -/

section Kleitman

private lemma choose_half_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / (2 * Real.sqrt (Real.pi * n)) < (n.choose (n / 2) : ℝ) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hwallis := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose m
    have hpow4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hrad : Real.pi * ((m : ℝ) + 1 / 2) ≤ Real.pi * ((2 * m : ℕ) : ℝ) := by
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      gcongr
      push_cast; linarith
    have hsqrt_le : Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) ≤
        2 * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hrad
      linarith [Real.sqrt_nonneg (Real.pi * ((2 * m : ℕ) : ℝ))]
    have hdiv_le : (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ))) ≤
        (4 : ℝ) ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
      rw [hpow4]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    rw [show 2 * m / 2 = m by omega]
    exact hdiv_le.trans_lt hwallis
  · have hwallis := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose m
    have hpow4 : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
      rw [pow_succ, mul_comm _ (2 : ℝ), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
        mul_comm 2 m]
    have hrad : Real.pi * ((m : ℝ) + 1 / 2) ≤ Real.pi * ((2 * m + 1 : ℕ) : ℝ) := by
      gcongr; push_cast; linarith
    have hdiv_le : (2 : ℝ) ^ (2 * m + 1) / (2 * Real.sqrt (Real.pi * ((2 * m + 1 : ℕ) : ℝ))) ≤
        (4 : ℝ) ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
      rw [hpow4, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt hrad)
    have hchoose_le : ((2 * m).choose m : ℝ) ≤ ((2 * m + 1).choose m : ℝ) := by
      exact_mod_cast Nat.choose_le_choose m (Nat.le_succ (2 * m))
    rw [show (2 * m + 1) / 2 = m by omega]
    exact (hdiv_le.trans_lt hwallis).trans_le hchoose_le

private lemma choose_half_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) ≤ 2 * ((2 : ℝ) ^ n / Real.sqrt n) := by
  have hW1 : Real.Wallis.W 1 = 4 / 3 := by
    rw [Nat.wallis_W_eq_four_pow_div_centralBinom_sq]; norm_num [Nat.centralBinom]
  have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Nat.wallis_W_lt_pi_div_two 1, hW1]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hwallis := Nat.two_mul_choose_le_four_pow_div_sqrt_pi_mul hm
    have hpow4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hrad : ((2 * m : ℕ) : ℝ) ≤ 2 ^ 2 * (Real.pi * (m : ℝ)) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; push_cast; nlinarith
    have hsqrt_le : Real.sqrt ((2 * m : ℕ) : ℝ) ≤ 2 * Real.sqrt (Real.pi * (m : ℝ)) := by
      calc Real.sqrt ((2 * m : ℕ) : ℝ)
          ≤ Real.sqrt (2 ^ 2 * (Real.pi * (m : ℝ))) := Real.sqrt_le_sqrt hrad
        _ = 2 * Real.sqrt (Real.pi * (m : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hdiv_le : (4 : ℝ) ^ m / Real.sqrt (Real.pi * (m : ℝ)) ≤
        2 * ((2 : ℝ) ^ (2 * m) / Real.sqrt ((2 * m : ℕ) : ℝ)) := by
      rw [hpow4, mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 * m)]
    rw [show 2 * m / 2 = m by omega]
    exact hwallis.trans hdiv_le
  · rcases eq_or_ne m 0 with rfl | hm0
    · norm_num
    · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hwallis := Nat.two_mul_choose_le_four_pow_div_sqrt_pi_mul hm
      have hchoose_nat : (2 * m + 1).choose m ≤ 2 * (2 * m).choose m := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [show 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 by ring, Nat.choose_succ_succ]
        have hmid := Nat.choose_le_middle k (2 * (k + 1))
        rw [show 2 * (k + 1) / 2 = k + 1 by omega] at hmid
        change (2 * (k + 1)).choose k ≤ (2 * (k + 1)).choose (k + 1) at hmid
        change (2 * (k + 1)).choose k + (2 * (k + 1)).choose (k + 1) ≤
          2 * (2 * (k + 1)).choose (k + 1)
        omega
      have hchoose_real : ((2 * m + 1).choose m : ℝ) ≤
          2 * ((4 : ℝ) ^ m / Real.sqrt (Real.pi * (m : ℝ))) := by
        calc ((2 * m + 1).choose m : ℝ)
            ≤ ((2 * (2 * m).choose m : ℕ) : ℝ) := Nat.cast_le.mpr hchoose_nat
          _ = 2 * ((2 * m).choose m : ℝ) := by push_cast; rfl
          _ ≤ 2 * ((4 : ℝ) ^ m / Real.sqrt (Real.pi * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hwallis (by norm_num)
      have hpow4 : 2 * (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m + 1) := by
        rw [pow_succ, mul_comm _ (2 : ℝ), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
          mul_comm 2 m]
      have hrad : ((2 * m + 1 : ℕ) : ℝ) ≤ 2 ^ 2 * (Real.pi * (m : ℝ)) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast; nlinarith
      have hsqrt_le : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (Real.pi * (m : ℝ)) := by
        calc Real.sqrt ((2 * m + 1 : ℕ) : ℝ)
            ≤ Real.sqrt (2 ^ 2 * (Real.pi * (m : ℝ))) := Real.sqrt_le_sqrt hrad
          _ = 2 * Real.sqrt (Real.pi * (m : ℝ)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hdiv_le : (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (Real.pi * (m : ℝ)) ≤
          2 * ((2 : ℝ) ^ (2 * m + 1) / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 * m + 1)]
      rw [show (2 * m + 1) / 2 = m by omega]
      rw [mul_div_assoc', hpow4] at hchoose_real
      exact hchoose_real.trans hdiv_le

private lemma sum_range_choose_le_exp_mul (M : ℕ) {m d : ℝ} (hd : 0 < d) (hM : (M : ℝ) ≤ m) :
    (∑ j ∈ Finset.range (⌊(M : ℝ) / (2 * d + 1)⌋₊ + 1), (M.choose j : ℝ)) ≤
      Real.exp (m / (2 * d + 1) * (Real.log (2 * d + 1) + 1)) := by
  let b : ℝ := 2 * d + 1
  let x : ℝ := 1 / b
  let s : ℕ := ⌊(M : ℝ) / b⌋₊
  have hb1 : 1 < b := by dsimp [b]; linarith
  have hb_pos : 0 < b := by positivity
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_lt_one : x < 1 := (div_lt_one hb_pos).mpr hb1
  have hs_le_real : (s : ℝ) ≤ (M : ℝ) / b := Nat.floor_le (by positivity)
  have hs_le_M : s ≤ M := by
    exact_mod_cast (hs_le_real.trans (div_le_self (Nat.cast_nonneg M) hb1.le))
  have hterm : ∀ j ∈ Finset.range (s + 1),
      (M.choose j : ℝ) ≤ b ^ s * ((M.choose j : ℝ) * x ^ j) := fun j hj ↦ by
    have hj_le : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hx_pow : x ^ s ≤ x ^ j := pow_le_pow_of_le_one hx_pos.le hx_lt_one.le hj_le
    have hbx : b ^ s * x ^ s = 1 := by
      rw [← mul_pow, show b * x = 1 from mul_one_div_cancel hb_pos.ne', one_pow]
    calc (M.choose j : ℝ) = (M.choose j : ℝ) * (b ^ s * x ^ s) := by rw [hbx, mul_one]
      _ ≤ (M.choose j : ℝ) * (b ^ s * x ^ j) := by gcongr
      _ = b ^ s * ((M.choose j : ℝ) * x ^ j) := by ring
  have hsum_le :
      (∑ j ∈ Finset.range (s + 1), (M.choose j : ℝ)) ≤ b ^ s * (1 + x) ^ M := by
    calc (∑ j ∈ Finset.range (s + 1), (M.choose j : ℝ))
        ≤ ∑ j ∈ Finset.range (s + 1), b ^ s * ((M.choose j : ℝ) * x ^ j) :=
            Finset.sum_le_sum hterm
      _ = b ^ s * ∑ j ∈ Finset.range (s + 1), (M.choose j : ℝ) * x ^ j := by rw [Finset.mul_sum]
      _ ≤ b ^ s * ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * x ^ j :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_succ hs_le_M)) fun _ _ _ ↦ by positivity)
              (by positivity)
      _ = b ^ s * (1 + x) ^ M := by
            congr 1; rw [add_comm (1 : ℝ) x, add_pow]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm (x ^ j) _]
  have hexp1 : (1 + x) ^ M ≤ Real.exp (m / b) := by
    have h1 : (1 + x) ^ M ≤ (Real.exp x) ^ M :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) M
    have h2 : (Real.exp x) ^ M = Real.exp ((M : ℝ) * x) := by rw [← Real.exp_natCast_mul, mul_comm]
    have h3 : (M : ℝ) * x ≤ m / b := by
      dsimp [x]; rw [mul_one_div]; exact div_le_div_of_nonneg_right hM hb_pos.le
    exact h1.trans (h2.symm ▸ Real.exp_le_exp.mpr h3)
  have hpow_le : b ^ s ≤ Real.exp (m / b * Real.log b) := by
    have hsr : (s : ℝ) ≤ m / b := hs_le_real.trans (div_le_div_of_nonneg_right hM hb_pos.le)
    calc b ^ s = b ^ (s : ℝ) := (Real.rpow_natCast b s).symm
      _ ≤ b ^ (m / b) := Real.rpow_le_rpow_of_exponent_le hb1.le hsr
      _ = Real.exp (m / b * Real.log b) := by rw [Real.rpow_def_of_pos hb_pos, mul_comm]
  calc (∑ j ∈ Finset.range (s + 1), (M.choose j : ℝ))
      ≤ b ^ s * (1 + x) ^ M := hsum_le
    _ ≤ Real.exp (m / b * Real.log b) * Real.exp (m / b) :=
        mul_le_mul hpow_le hexp1 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (m / b * (Real.log b + 1)) := by rw [← Real.exp_add]; congr 1; ring

private lemma dedekindNumber_le_of_centralBand (n : ℕ) (δ M_cap : ℝ)
    (ℱ : Finset (Finset ↥(centralBand n δ))) (hcard : ∀ A ∈ ℱ, (#A : ℝ) ≤ M_cap)
    (hcov : ∀ I : Finset ↥(centralBand n δ),
      IsAntichain (· ≤ ·) (I : Set ↥(centralBand n δ)) → ∃ A ∈ ℱ, I ⊆ A) :
    (dedekindNumber n : ℝ) ≤
      (#ℱ : ℝ) * (2 : ℝ) ^ M_cap * (2 : ℝ) ^ (#((centralBand n δ)ᶜ) : ℝ) := by
  classical
  let B := centralBand n δ
  let toPair : Order.Antichain (Finset (Fin n)) →
      Order.Antichain ↥B × ↥(Bᶜ).powerset := fun I ↦
    let IB : Order.Antichain ↥B :=
      ⟨{x : ↥B | x.val ∈ I}, fun x hx y hy hne hle ↦
        I.isAntichain hx hy (fun h ↦ hne (Subtype.ext h)) hle⟩
    let IBc : ↥(Bᶜ).powerset :=
      ⟨(Bᶜ).filter (· ∈ I), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    (IB, IBc)
  have hinj : Function.Injective toPair := fun I₁ I₂ heq ↦ by
    ext A
    by_cases hA : A ∈ B
    · exact eq_iff_iff.mp (congrArg (fun p : Order.Antichain ↥B × ↥(Bᶜ).powerset ↦
        (⟨A, hA⟩ : ↥B) ∈ p.1) heq)
    · have hAc : A ∈ Bᶜ := Finset.mem_compl.mpr hA
      have hiff : A ∈ (Bᶜ).filter (· ∈ I₁) ↔ A ∈ (Bᶜ).filter (· ∈ I₂) :=
        eq_iff_iff.mp (congrArg (fun p : Order.Antichain ↥B × ↥(Bᶜ).powerset ↦ A ∈ p.2.val) heq)
      simpa [hAc] using hiff
  have hnat_le : dedekindNumber n ≤
      Nat.card (Order.Antichain ↥B) * Nat.card ↥(Bᶜ).powerset := by
    rw [dedekindNumber_def, ← Nat.card_prod]
    exact Nat.card_le_card_of_injective toPair hinj
  have hcard_pow : Nat.card ↥(Bᶜ).powerset = 2 ^ #(Bᶜ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]
  have hcont := Order.card_antichain_le_rpow_of_containers (P := ↥B) hcard hcov
  have hcast_le : (dedekindNumber n : ℝ) ≤
      (Nat.card (Order.Antichain ↥B) : ℝ) * (2 : ℝ) ^ (#(Bᶜ) : ℝ) := by
    have hnat_le' : dedekindNumber n ≤ Nat.card (Order.Antichain ↥B) * 2 ^ #(Bᶜ) :=
      hcard_pow ▸ hnat_le
    have hreal : (dedekindNumber n : ℝ) ≤
        (Nat.card (Order.Antichain ↥B) : ℝ) * ((2 ^ #(Bᶜ) : ℕ) : ℝ) := by exact_mod_cast hnat_le'
    simpa [Real.rpow_natCast] using hreal
  calc (dedekindNumber n : ℝ)
      ≤ (Nat.card (Order.Antichain ↥B) : ℝ) * (2 : ℝ) ^ (#(Bᶜ) : ℝ) := hcast_le
    _ ≤ ((#ℱ : ℝ) * (2 : ℝ) ^ M_cap) * (2 : ℝ) ^ (#(Bᶜ) : ℝ) := by gcongr

private lemma kleitman_upper_bound_eventually {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n in atTop,
      Real.logb 2 (dedekindNumber n : ℝ) / (n.choose (n / 2) : ℝ) ≤ 1 + 2 * ε := by
  let δ : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (2 : ℝ) / x ^ (1 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (r := 2) (s := 1) zero_lt_one).tendsto_div_nhds_zero
    exact (hlim.comp tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun n ↦ by simp)
  have hinv_sqrt_lim : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop |>.congr'
        (Eventually.of_forall fun n ↦ by simp [Real.sqrt_eq_rpow]))
  have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop (r := 1) (s := 1) zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun n ↦ by simp)
  have hsmall_log : ∀ᶠ n : ℕ in atTop, 16 * Real.log (n : ℝ) ≤ (n : ℝ) := by
    filter_upwards [hlog_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
      eventually_ge_atTop 1] with n hn_div hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    linarith [(div_le_iff₀ hn_pos).mp hn_div]
  have hinv_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  let err1 : ℕ → ℝ := fun n ↦
    ((Real.logb 2 ((n : ℝ) / ε ^ 2) + 1) * (4 * (2 / ε + 2)) *
      (2 * Real.log (n : ℝ) + Real.log (2 / ε) + 1)) / (n : ℝ) / Real.log 2
  have herr1_lim : Tendsto err1 atTop (𝓝 0) := by
    have hsplit : ∀ᶠ n : ℕ in atTop,
        err1 n = (4 * (2 / ε + 2) / Real.log 2) *
          ((2 / Real.log 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) +
            ((Real.log (2 / ε) + 1) / Real.log 2 +
              2 * (Real.logb 2 (1 / ε ^ 2) + 1)) * (Real.log (n : ℝ) / (n : ℝ)) +
            ((Real.logb 2 (1 / ε ^ 2) + 1) * (Real.log (2 / ε) + 1)) * (1 / (n : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hlogb_eq : Real.logb 2 ((n : ℝ) / ε ^ 2) =
          Real.log (n : ℝ) / Real.log 2 + Real.logb 2 (1 / ε ^ 2) := by
        rw [div_eq_mul_inv, ← one_div, mul_comm (n : ℝ), Real.logb_mul (by positivity) hn_pos.ne',
          Real.logb, Real.logb, one_div, add_comm]
      dsimp [err1]; rw [hlogb_eq]; ring
    have hconst_lim :
        Tendsto (fun n : ℕ ↦ (4 * (2 / ε + 2) / Real.log 2) *
          ((2 / Real.log 2) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) +
            ((Real.log (2 / ε) + 1) / Real.log 2 +
              2 * (Real.logb 2 (1 / ε ^ 2) + 1)) * (Real.log (n : ℝ) / (n : ℝ)) +
            ((Real.logb 2 (1 / ε ^ 2) + 1) * (Real.log (2 / ε) + 1)) * (1 / (n : ℝ))))
          atTop (𝓝 0) := by
      have h0 : (4 * (2 / ε + 2) / Real.log 2) *
          ((2 / Real.log 2) * 0 + ((Real.log (2 / ε) + 1) / Real.log 2 +
              2 * (Real.logb 2 (1 / ε ^ 2) + 1)) * 0 +
            ((Real.logb 2 (1 / ε ^ 2) + 1) * (Real.log (2 / ε) + 1)) * 0) = 0 := by ring
      rw [← h0]
      exact tendsto_const_nhds.mul (((tendsto_const_nhds.mul hlog2_lim).add
        (tendsto_const_nhds.mul hlog_lim)).add (tendsto_const_nhds.mul hinv_lim))
    exact hconst_lim.congr' (hsplit.mono fun _ h ↦ h.symm)
  let err2 : ℕ → ℝ := fun n ↦ 4 * Real.sqrt Real.pi * (1 / Real.sqrt (n : ℝ))
  have herr2_lim : Tendsto err2 atTop (𝓝 0) := by
    simpa [err2, mul_zero] using tendsto_const_nhds.mul hinv_sqrt_lim
  have herr_sum : Tendsto (fun n ↦ err1 n + err2 n) atTop (𝓝 0) := by
    simpa using herr1_lim.add herr2_lim
  filter_upwards [eventually_ge_atTop 2, hsmall_log,
    herr_sum.eventually (ge_mem_nhds hε0)] with n hn2 hlog_n herr_n
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hδ0 : 0 ≤ δ n := Real.sqrt_nonneg _
  have hδ_lt : δ n ≤ (n : ℝ) / 4 := by
    have hsq : (n : ℝ) * Real.log (n : ℝ) / 2 ≤ ((n : ℝ) / 4) ^ 2 := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hgap : (n : ℝ) / 4 ≤ (n : ℝ) / 2 - δ n := by linarith
  have hgap_lt : δ n < (n : ℝ) / 2 := by linarith
  let N : ℕ := n.choose (n / 2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  let t : ℕ := ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊ + 1
  let α : ℕ → ℝ := fun r ↦ ((n : ℝ) / ε) / (2 : ℝ) ^ r
  let m : Fin (t + 1) → ℝ := fun r ↦ (1 + α r.val) * (N : ℝ)
  let d : Fin t → ℝ := fun r ↦ ((n : ℝ) / 2 - δ n) * (α r.succ.val) / 2
  let B := centralBand n (δ n)
  have hcardB : (Fintype.card ↥B : ℝ) ≤ m 0 := by
    have h1 : (Fintype.card ↥B : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (by rw [Fintype.card_coe]; simpa using Finset.card_le_univ B :
        Fintype.card ↥B ≤ 2 ^ n)
    have h2 : (2 : ℝ) ^ n ≤ ((n + 1 : ℕ) : ℝ) * (N : ℝ) := by
      exact_mod_cast two_pow_le_succ_mul_choose_half n
    have h3 : ((n + 1 : ℕ) : ℝ) ≤ 1 + (n : ℝ) / ε := by
      have : (n : ℝ) ≤ (n : ℝ) / ε := le_div_self hn_pos.le hε0 hε1
      push_cast; linarith
    have hpow_le : ((n + 1 : ℕ) : ℝ) * (N : ℝ) ≤ (1 + α 0) * (N : ℝ) := by
      dsimp [α]; simp only [pow_zero, div_one]; exact mul_le_mul_of_nonneg_right h3 hN_pos.le
    exact h1.trans (h2.trans hpow_le)
  have hd_pos : ∀ r : Fin t, 0 < d r := fun r ↦ by
    dsimp [d, α]
    have hsub : 0 < (n : ℝ) / 2 - δ n := by linarith
    positivity
  have hsuper : ∀ (r : Fin t) (S : Finset ↥B),
      m r.succ < (#S : ℝ) → d r * (#S : ℝ) ≤ (#(comparablePairs S) : ℝ) := by
    intro r S hS
    let S' : Finset (Finset (Fin n)) := S.map (Function.Embedding.subtype _)
    have hS'_sub : S' ⊆ B := fun A hA ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hA; exact x.property
    have hS'_card : #S' = #S := Finset.card_map _
    have hcp_eq : #(comparablePairs S') = #(comparablePairs S) := by
      refine Finset.card_bij (fun p hp ↦ (⟨p.1, hS'_sub (mem_comparablePairs_iff.mp hp).1⟩,
        ⟨p.2, hS'_sub (mem_comparablePairs_iff.mp hp).2.1⟩)) ?_ ?_ ?_
      · intro p hp
        rw [mem_comparablePairs_iff] at hp ⊢
        obtain ⟨x, hx, hxp⟩ := Finset.mem_map.mp hp.1
        obtain ⟨y, hy, hyp⟩ := Finset.mem_map.mp hp.2.1
        exact ⟨by simpa [← hxp] using hx, by simpa [← hyp] using hy, hp.2.2⟩
      · intro p q _ _ hpq
        exact Prod.ext (congrArg (fun z : ↥B × ↥B ↦ z.1.val) hpq)
          (congrArg (fun z : ↥B × ↥B ↦ z.2.val) hpq)
      · intro q hq
        rw [mem_comparablePairs_iff] at hq
        refine ⟨(q.1.val, q.2.val), mem_comparablePairs_iff.mpr
          ⟨Finset.mem_map_of_mem _ hq.1, Finset.mem_map_of_mem _ hq.2.1, hq.2.2⟩, rfl⟩
    have hsup := le_card_comparablePairs_of_subset_centralBand hgap_lt hS'_sub
    rw [hS'_card, hcp_eq] at hsup
    have hm_spec : (1 + α r.succ.val) * (N : ℝ) < (#S : ℝ) := hS
    have hdiff_le : α r.succ.val * (N : ℝ) ≤ (#S : ℝ) - (N : ℝ) := by linarith
    have hstep : d r * (#S : ℝ) ≤ ((n : ℝ) / 2 - δ n) *
        ((#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ))) := by
      have hnonneg : 0 ≤ ((n : ℝ) / 2 - δ n) * (#S : ℝ) / (2 * (N : ℝ)) := by
        have : 0 ≤ (n : ℝ) / 2 - δ n := by linarith
        positivity
      have hmul := mul_le_mul_of_nonneg_left hdiff_le hnonneg
      have hL : ((n : ℝ) / 2 - δ n) * (#S : ℝ) / (2 * (N : ℝ)) * (α r.succ.val * (N : ℝ)) =
          d r * (#S : ℝ) := by
        dsimp [d]
        field_simp [hN_pos.ne']
      have hR : ((n : ℝ) / 2 - δ n) * (#S : ℝ) / (2 * (N : ℝ)) * ((#S : ℝ) - (N : ℝ)) =
          ((n : ℝ) / 2 - δ n) * ((#S : ℝ) * ((#S : ℝ) - (N : ℝ)) / (2 * (N : ℝ))) := by
        ring
      linarith
    exact hstep.trans hsup
  have hm_nonneg : ∀ r : Fin (t + 1), 0 ≤ m r := fun r ↦ by
    dsimp [m, α]
    positivity
  obtain ⟨ℱ, hℱ_card, -, hℱ_size, hℱ_cov⟩ :=
    exists_posetContainers_real (P := ↥B) hcardB (fun r ↦ hm_nonneg r.succ) hd_pos hsuper
  have hα_t : α t < ε := by
    have hlt : Real.logb 2 ((n : ℝ) / ε ^ 2) < (t : ℝ) := by
      dsimp [t]; push_cast; exact Nat.lt_floor_add_one _
    have hpow : (n : ℝ) / ε ^ 2 < (2 : ℝ) ^ t := by
      have := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hlt
      simpa [Real.rpow_natCast] using this
    dsimp [α]
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hpow hε0
    have hsimp : ε * ((n : ℝ) / ε ^ 2) = (n : ℝ) / ε := by field_simp [hε0.ne']
    linarith
  have hcard_cap : ∀ A ∈ ℱ, (#A : ℝ) ≤ (1 + ε) * (N : ℝ) := fun A hA ↦ by
    have h1 := (hℱ_size A hA).1
    have h2 : m (Fin.last t) ≤ (1 + ε) * (N : ℝ) := by
      dsimp [m]
      exact mul_le_mul_of_nonneg_right (by linarith) hN_pos.le
    exact h1.trans h2
  have hD_le := dedekindNumber_le_of_centralBand n (δ n) ((1 + ε) * (N : ℝ)) ℱ hcard_cap hℱ_cov
  have hα_lb : ∀ r : Fin t, ε / 2 ≤ α r.succ.val := fun r ↦ by
    have hr_le : (r.val : ℝ) ≤ Real.logb 2 ((n : ℝ) / ε ^ 2) := by
      have hr_nat : r.val ≤ ⌊Real.logb 2 ((n : ℝ) / ε ^ 2)⌋₊ := Nat.lt_succ_iff.mp r.isLt
      have hge1 : 1 ≤ (n : ℝ) / ε ^ 2 := by
        rw [one_le_div (by positivity)]
        have : ε ^ 2 ≤ 1 := by nlinarith
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hlog_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) / ε ^ 2) :=
        Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hge1
      exact (Nat.cast_le (α := ℝ).mpr hr_nat).trans (Nat.floor_le hlog_nonneg)
    have hpow_le : (2 : ℝ) ^ r.val ≤ (n : ℝ) / ε ^ 2 := by
      have := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hr_le
      simpa [Real.rpow_natCast] using this
    have hpow_succ : (2 : ℝ) ^ (r.val + 1) ≤ 2 * ((n : ℝ) / ε ^ 2) := by
      rw [pow_succ, mul_comm _ (2 : ℝ)]
      linarith
    dsimp [α]
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hpow_succ (by positivity : 0 ≤ ε / 2)
    have hsimp : ε / 2 * (2 * ((n : ℝ) / ε ^ 2)) = (n : ℝ) / ε := by
      field_simp [hε0.ne']
    change ε / 2 * (2 : ℝ) ^ (r.val + 1) ≤ (n : ℝ) / ε
    linarith
  have hℱ_exp : (#ℱ : ℝ) ≤ Real.exp (err1 n * Real.log 2 * (N : ℝ)) := by
    let E_term : Fin t → ℝ := fun r ↦
      m r.castSucc / (2 * d r + 1) * (Real.log (2 * d r + 1) + 1)
    have hℱ_prod_exp : (#ℱ : ℝ) ≤ Real.exp (∑ r : Fin t, E_term r) := by
      have hcast : (#ℱ : ℝ) ≤ ∏ r : Fin t,
          ∑ j ∈ Finset.range (⌊(⌊m r.castSucc⌋₊ : ℝ) / (2 * d r + 1)⌋₊ + 1),
            (⌊m r.castSucc⌋₊.choose j : ℝ) := by
        exact_mod_cast hℱ_card
      have hprod_le : (∏ r : Fin t,
          ∑ j ∈ Finset.range (⌊(⌊m r.castSucc⌋₊ : ℝ) / (2 * d r + 1)⌋₊ + 1),
            (⌊m r.castSucc⌋₊.choose j : ℝ)) ≤
          ∏ r : Fin t, Real.exp (E_term r) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r _ ↦ ?_
        exact sum_range_choose_le_exp_mul ⌊m r.castSucc⌋₊ (hd_pos r)
          (Nat.floor_le (hm_nonneg r.castSucc))
      rw [← Real.exp_sum] at hprod_le
      exact hcast.trans hprod_le
    have hterm_le : ∀ r : Fin t, E_term r ≤
        (4 * (2 / ε + 2)) * (2 * Real.log (n : ℝ) + Real.log (2 / ε) + 1) *
          (N : ℝ) / (n : ℝ) := fun r ↦ by
      have hαr_lb : ε / 2 ≤ α r.succ.val := hα_lb r
      have hαr_ub : α r.succ.val ≤ (n : ℝ) / ε := by
        dsimp [α]
        exact div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have h2d_lb : (n : ℝ) / 4 * α r.succ.val ≤ 2 * d r + 1 := by
        have h1 : (n : ℝ) / 4 * α r.succ.val ≤ ((n : ℝ) / 2 - δ n) * α r.succ.val :=
          mul_le_mul_of_nonneg_right hgap (by dsimp [α]; positivity)
        have h2 : 2 * d r = ((n : ℝ) / 2 - δ n) * α r.succ.val := by dsimp [d]; ring
        linarith
      have h2d_ub : 2 * d r + 1 ≤ 2 * (n : ℝ) ^ 2 / ε := by
        have h1 : ((n : ℝ) / 2 - δ n) * α r.succ.val ≤ 1 / 2 * ((n : ℝ) ^ 2 / ε) :=
          (mul_le_mul (by linarith : (n : ℝ) / 2 - δ n ≤ (n : ℝ) / 2) hαr_ub
            (by dsimp [α]; positivity) (by positivity)).trans_eq (by ring)
        have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have h2 : (1 : ℝ) ≤ 3 / 2 * ((n : ℝ) ^ 2 / ε) := by
          have hn_sq : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
          have h1e : 1 ≤ 1 / ε := one_le_one_div hε0 hε1
          have hmul : 1 ≤ (n : ℝ) ^ 2 * (1 / ε) := by nlinarith
          rw [mul_one_div] at hmul
          linarith
        have h3 : 2 * d r + 1 = ((n : ℝ) / 2 - δ n) * α r.succ.val + 1 := by
          dsimp [d]; ring
        have h12 : 1 / 2 * ((n : ℝ) ^ 2 / ε) + 3 / 2 * ((n : ℝ) ^ 2 / ε) =
            2 * (n : ℝ) ^ 2 / ε := by ring
        rw [h3]
        linarith
      have hfrac_le : m r.castSucc / (2 * d r + 1) ≤
          4 * (2 / ε + 2) * ((N : ℝ) / (n : ℝ)) := by
        have hm_eq : m r.castSucc = (1 + 2 * α r.succ.val) * (N : ℝ) := by
          dsimp [m, α]
          rw [pow_succ, mul_comm _ (2 : ℝ)]
          field_simp
        have hdiv_α : (1 + 2 * α r.succ.val) / α r.succ.val ≤ 2 / ε + 2 := by
          rw [add_div, mul_div_cancel_right₀ _ (by linarith : α r.succ.val ≠ 0)]
          have hinv : 1 / α r.succ.val ≤ 2 / ε := by
            rw [one_div]
            exact ((inv_le_inv₀ (by linarith) (by positivity)).mpr hαr_lb).trans_eq (by
              rw [inv_div, div_eq_mul_inv])
          linarith
        have hden_pos : 0 < (n : ℝ) / 4 * α r.succ.val := by
          have : 0 < α r.succ.val := by linarith
          positivity
        calc m r.castSucc / (2 * d r + 1)
            ≤ ((1 + 2 * α r.succ.val) * (N : ℝ)) / ((n : ℝ) / 4 * α r.succ.val) := by
                rw [hm_eq]
                exact div_le_div_of_nonneg_left (by dsimp [α]; positivity) hden_pos h2d_lb
          _ = 4 * ((1 + 2 * α r.succ.val) / α r.succ.val) * ((N : ℝ) / (n : ℝ)) := by ring
          _ ≤ 4 * (2 / ε + 2) * ((N : ℝ) / (n : ℝ)) := by gcongr
      have hlog_le : Real.log (2 * d r + 1) + 1 ≤
          2 * Real.log (n : ℝ) + Real.log (2 / ε) + 1 := by
        have h2d_pos : 0 < 2 * d r + 1 := by linarith [hd_pos r]
        have hlog1 : Real.log (2 * d r + 1) ≤ Real.log (2 * (n : ℝ) ^ 2 / ε) :=
          Real.log_le_log h2d_pos h2d_ub
        have hlog2_eq : Real.log (2 * (n : ℝ) ^ 2 / ε) =
            2 * Real.log (n : ℝ) + Real.log (2 / ε) := by
          rw [show 2 * (n : ℝ) ^ 2 / ε = (2 / ε) * (n : ℝ) ^ 2 by ring,
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
        linarith
      have hlog_nonneg : 0 ≤ Real.log (2 * d r + 1) + 1 := by
        linarith [Real.log_nonneg (by linarith [hd_pos r] : (1 : ℝ) ≤ 2 * d r + 1)]
      calc E_term r
          ≤ (4 * (2 / ε + 2) * ((N : ℝ) / (n : ℝ))) *
              (2 * Real.log (n : ℝ) + Real.log (2 / ε) + 1) :=
              mul_le_mul hfrac_le hlog_le hlog_nonneg (by positivity)
        _ = (4 * (2 / ε + 2)) * (2 * Real.log (n : ℝ) + Real.log (2 / ε) + 1) *
              (N : ℝ) / (n : ℝ) := by ring
    have ht_le : (t : ℝ) ≤ Real.logb 2 ((n : ℝ) / ε ^ 2) + 1 := by
      have hge1 : 1 ≤ (n : ℝ) / ε ^ 2 := by
        rw [one_le_div (by positivity)]
        have : ε ^ 2 ≤ 1 := by nlinarith
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hfl := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hge1)
      dsimp [t]; push_cast; linarith
    have hsum_exp : ∑ r : Fin t, E_term r ≤ err1 n * Real.log 2 * (N : ℝ) := by
      have h1 : ∑ r : Fin t, E_term r ≤
          (t : ℝ) * ((4 * (2 / ε + 2)) * (2 * Real.log (n : ℝ) + Real.log (2 / ε) + 1) *
            (N : ℝ) / (n : ℝ)) := by
        calc ∑ r : Fin t, E_term r
            ≤ ∑ _r : Fin t, (4 * (2 / ε + 2)) *
                (2 * Real.log (n : ℝ) + Real.log (2 / ε) + 1) * (N : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ hterm_le r
          _ = (t : ℝ) * ((4 * (2 / ε + 2)) *
                (2 * Real.log (n : ℝ) + Real.log (2 / ε) + 1) * (N : ℝ) / (n : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hfac_nonneg : 0 ≤ (4 * (2 / ε + 2)) *
          (2 * Real.log (n : ℝ) + Real.log (2 / ε) + 1) * (N : ℝ) / (n : ℝ) := by
        have h1e : 1 ≤ 1 / ε := one_le_one_div hε0 hε1
        have h2e : (2 : ℝ) ≤ 2 / ε := by
          rw [show (2 : ℝ) / ε = 2 * (1 / ε) by ring]; linarith
        have : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by linarith)
        positivity
      have h2 := mul_le_mul_of_nonneg_right ht_le hfac_nonneg
      have h3 : (Real.logb 2 ((n : ℝ) / ε ^ 2) + 1) *
          ((4 * (2 / ε + 2)) * (2 * Real.log (n : ℝ) + Real.log (2 / ε) + 1) *
            (N : ℝ) / (n : ℝ)) = err1 n * Real.log 2 * (N : ℝ) := by
        dsimp [err1]; field_simp [hlog2_pos.ne']
      exact h1.trans (h2.trans_eq h3)
    exact hℱ_prod_exp.trans (Real.exp_le_exp.mpr hsum_exp)
  have hℱ_pos : (0 : ℝ) < (#ℱ : ℝ) := by
    obtain ⟨A, hA, _⟩ := hℱ_cov ∅ (by simp)
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨A, hA⟩)
  have hlogb_ℱ : Real.logb 2 (#ℱ : ℝ) ≤ err1 n * (N : ℝ) := by
    have hlog_le : Real.log (#ℱ : ℝ) ≤ err1 n * Real.log 2 * (N : ℝ) := by
      have := Real.log_le_log hℱ_pos hℱ_exp
      rwa [Real.log_exp] at this
    rw [← Real.log_div_log]
    exact (div_le_iff₀ hlog2_pos).mpr (by linarith)
  have hBc_le : (#(Bᶜ) : ℝ) ≤ err2 n * (N : ℝ) := by
    have htail := card_compl_centralBand_le_of_pos hn1 hδ0
    have hexp_eq : -2 * (δ n) ^ 2 / (n : ℝ) = -Real.log (n : ℝ) := by
      dsimp [δ]; rw [Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']
    have htail2 : (#(Bᶜ) : ℝ) ≤ 2 * (2 : ℝ) ^ n / (n : ℝ) := by
      have h1 : Real.exp (-2 * (δ n) ^ 2 / (n : ℝ)) = 1 / (n : ℝ) := by
        rw [hexp_eq, Real.exp_neg, Real.exp_log hn_pos, one_div]
      rw [h1, mul_one_div] at htail
      exact htail
    have hN_lb := choose_half_lower_bound hn1
    have hden_pos : 0 < 2 * Real.sqrt (Real.pi * (n : ℝ)) := by
      have := Real.pi_pos; positivity
    have hpow_le : (2 : ℝ) ^ n ≤ 2 * Real.sqrt (Real.pi * (n : ℝ)) * (N : ℝ) :=
      ((div_lt_iff₀ hden_pos).mp hN_lb).le.trans_eq (by ring)
    have hsqrt_eq : Real.sqrt (Real.pi * (n : ℝ)) = Real.sqrt Real.pi * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul Real.pi_pos.le _
    calc (#(Bᶜ) : ℝ) ≤ 2 * (2 : ℝ) ^ n / (n : ℝ) := htail2
      _ ≤ 2 * (2 * Real.sqrt (Real.pi * (n : ℝ)) * (N : ℝ)) / (n : ℝ) := by gcongr
      _ = 4 * Real.sqrt Real.pi * (Real.sqrt (n : ℝ) / (n : ℝ)) * (N : ℝ) := by
          rw [hsqrt_eq]; ring
      _ = err2 n * (N : ℝ) := by
          dsimp [err2]
          have hsr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          field_simp [hsr_pos.ne', hn_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
  have hD_pos : (0 : ℝ) < (dedekindNumber n : ℝ) := Nat.cast_pos.mpr (dedekindNumber_pos n)
  have hlogb_D : Real.logb 2 (dedekindNumber n : ℝ) ≤
      Real.logb 2 (#ℱ : ℝ) + (1 + ε) * (N : ℝ) + (#(Bᶜ) : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hD_pos hD_le
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul hℱ_pos.ne' (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)] at h1
    exact h1
  have hdiv_le : Real.logb 2 (dedekindNumber n : ℝ) / (N : ℝ) ≤
      1 + ε + (err1 n + err2 n) := by
    have hsum_D : Real.logb 2 (dedekindNumber n : ℝ) ≤
        (1 + ε + (err1 n + err2 n)) * (N : ℝ) := by linarith
    exact (div_le_iff₀ hN_pos).mpr hsum_D
  linarith

/-- **Kleitman's Theorem**: as $n \to \infty$, the base-2 logarithm of the $n$-th Dedekind number is
asymptotic to the central binomial coefficient:
$$\frac{\log_2 D(n)}{\binom{n}{\lfloor n / 2 \rfloor}} \longrightarrow 1.$$ -/
theorem tendsto_logb_dedekindNumber_div_choose_half :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (dedekindNumber n : ℝ) / (n.choose (n / 2) : ℝ))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min (ε / 3) 1
  have hε'0 : 0 < ε' := lt_min (by linarith) one_pos
  have hev : ∀ᶠ n in atTop,
      dist (Real.logb 2 (dedekindNumber n : ℝ) / (n.choose (n / 2) : ℝ)) 1 < ε := by
    filter_upwards [kleitman_upper_bound_eventually hε'0 (min_le_right _ _)] with n hn_ub
    have hN_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have hlb_nat : (2 : ℝ) ^ (n.choose (n / 2)) ≤ (dedekindNumber n : ℝ) := by
      exact_mod_cast two_pow_choose_half_le_dedekindNumber n
    have hlb_log : (n.choose (n / 2) : ℝ) ≤ Real.logb 2 (dedekindNumber n : ℝ) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlb_nat
      rwa [Real.logb_pow, ← Real.log_div_log, div_self (Real.log_pos (by norm_num)).ne',
        mul_one] at h
    have hratio_lb : 1 ≤ Real.logb 2 (dedekindNumber n : ℝ) / (n.choose (n / 2) : ℝ) :=
      (one_le_div hN_pos).mpr hlb_log
    have hε'3 : 2 * ε' < ε := by linarith [min_le_left (ε / 3) 1]
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  exact Filter.eventually_atTop.mp hev

/-- Big-$O$ bound on Dedekind numbers: $\log_2 D(n) = O(2^n / \sqrt{n})$ as $n \to \infty$. -/
theorem isBigO_logb_dedekindNumber_two_pow_div_sqrt :
    (fun n : ℕ ↦ Real.logb 2 (dedekindNumber n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ n / Real.sqrt (n : ℝ) := by
  have h1 : (fun n : ℕ ↦ Real.logb 2 (dedekindNumber n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n.choose (n / 2) : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [tendsto_logb_dedekindNumber_div_choose_half.eventually
        (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      Eventually.of_forall fun n ↦ Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (Nat.one_le_cast.mpr (dedekindNumber_pos n) :
          (1 : ℝ) ≤ (dedekindNumber n : ℝ))] with n hdiv hlog_nn
    have hN_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hN_pos.le]
    exact (div_le_iff₀ hN_pos).mp hdiv.le
  have h2 : (fun n : ℕ ↦ (n.choose (n / 2) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ n / Real.sqrt (n : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact choose_half_upper_bound hn1
  exact h1.trans h2

/-- Little-$o$ bound on Dedekind numbers: $\log_2 D(n) = o(2^{n - 2})$ as $n \to \infty$. -/
theorem isLittleO_logb_dedekindNumber_two_pow_sub_two :
    (fun n : ℕ ↦ Real.logb 2 (dedekindNumber n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ (n - 2) := by
  have h1 : (fun n : ℕ ↦ (2 : ℝ) ^ n / Real.sqrt (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ (n - 2) := by
    refine Asymptotics.isLittleO_of_tendsto
      (fun n h ↦ absurd h (pow_ne_zero _ (by norm_num))) ?_
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ 4 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
          |>.congr' (Eventually.of_forall fun n ↦ by simp [Real.sqrt_eq_rpow]))
    refine hinv_sqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hpow : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      ring
    rw [hpow, div_div, mul_comm (Real.sqrt (n : ℝ)) _, ← div_div,
      mul_div_cancel_right₀ _ (by positivity)]
  exact isBigO_logb_dedekindNumber_two_pow_div_sqrt.trans_isLittleO h1

/-- Little-$o$ bound on Dedekind numbers: $\log_2 D(n) = o(2^{n - 1})$ as $n \to \infty$. -/
theorem isLittleO_logb_dedekindNumber_two_pow_sub_one :
    (fun n : ℕ ↦ Real.logb 2 (dedekindNumber n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ (n - 1) := by
  have hle : (fun n : ℕ ↦ (2 : ℝ) ^ (n - 2)) =O[atTop] fun n : ℕ ↦ (2 : ℝ) ^ (n - 1) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards with n
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (show n - 2 ≤ n - 1 by omega)
  exact isLittleO_logb_dedekindNumber_two_pow_sub_two.trans_isBigO hle

end Kleitman

end Finset
