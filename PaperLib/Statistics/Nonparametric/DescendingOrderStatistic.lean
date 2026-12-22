module

public import PaperLib.Data.Fin.DescendingSort
public import PaperLib.Data.Fintype.OrderStatistic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

import PaperLib.Statistics.MultipleTesting.EValue
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Descending Order Statistics on Finite Index Types

Descending order statistics $\Gamma_\tau(a)$ for real-valued families $a : \kappa \to \mathbb{R}$
indexed by an arbitrary finite type $\kappa$, factored onto `Statistics.descOrderStat` (and
`PaperLib.Fintype.orderStatistic`) with definitional expansion to the nonincreasing multiset sort
of $(a_i)_{i \in \kappa}$, together with counting characterizations, permutation invariance,
monotonicity, extremal identifications, duality bridges to `PaperLib.Fintype.orderStatistic` and
`Tuple.descendingSort`, Borel measurability, the conformal sample-augmentation equivalence, and
concrete distinct and tied witnesses on `Fin 3`, all proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.descOrderStat`, `ProbabilityTheory.descOrderStat_def`: the $\tau$-th largest
  value $\Gamma_\tau(a)$ of a finite real family $a : \kappa \to \mathbb{R}$.
- `ProbabilityTheory.descOrderStat_comp_equiv`, `ProbabilityTheory.descOrderStat_mem_range`:
  invariance under index bijections and membership in the range of $a$.
- `ProbabilityTheory.le_descOrderStat_iff`, `ProbabilityTheory.descOrderStat_le_iff`,
  `ProbabilityTheory.lt_descOrderStat_iff`, `ProbabilityTheory.descOrderStat_lt_iff`,
  `ProbabilityTheory.le_descOrderStat_iff_exists_finset`: counting and subset characterizations of
  $\Gamma_\tau(a)$.
- `ProbabilityTheory.card_ge_descOrderStat_ge`,
  `ProbabilityTheory.card_ge_descOrderStat_eq_of_injective`: cardinality of the upper level set
  $\{i \in \kappa \mid \Gamma_\tau(a) \le a_i\}$, with exact equality when $a$ is injective.
- `ProbabilityTheory.descOrderStat_antitone_tau`, `ProbabilityTheory.descOrderStat_mono_fun`,
  `ProbabilityTheory.descOrderStat_one_eq_sup'`, `ProbabilityTheory.descOrderStat_card_eq_inf'`:
  monotonicity in rank and in the family, and identification of extreme ranks with the maximum and
  minimum.
- `ProbabilityTheory.descOrderStat_eq_orderStatistic`,
  `ProbabilityTheory.descOrderStat_fin_eq_descendingSort`: canonical bridges to
  `PaperLib.Fintype.orderStatistic` and `Tuple.descendingSort`.
- `ProbabilityTheory.measurable_descOrderStat`: Borel measurability of $a \mapsto \Gamma_\tau(a)$
  on $\mathbb{R}^\kappa$.
- `ProbabilityTheory.descOrderStat_castSucc_le_iff`: sample-augmentation equivalence
  $\Gamma_\tau(a_1, \dots, a_n) \le a_{n+1} \iff \Gamma_\tau(a_1, \dots, a_n, a_{n+1}) \le a_{n+1}$.
- `ProbabilityTheory.descOrderStat_three_distinct`, `ProbabilityTheory.descOrderStat_three_tied`:
  concrete evaluation witnesses on `Fin 3` with distinct and tied entries.

## References

* Bo Lin, Erick Delage, Timothy C. Y. Chan, *Conformal Inverse Optimization*, arXiv:2402.01489
  (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set

namespace ProbabilityTheory

section Definition

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- The $\tau$-th largest value $\Gamma_\tau(a)$ of a finite real-valued family
$a : \kappa \to \mathbb{R}$, factored onto `Statistics.descOrderStat` (agreeing with
`((Finset.univ.val.map a).sort (· ≥ ·)).getD (τ - 1) 0` at every $\tau : \mathbb{N}$). -/
def descOrderStat (a : κ → ℝ) (τ : ℕ) : ℝ :=
  Statistics.descOrderStat a (max 1 τ)

/-- Definitional expansion of `descOrderStat`. -/
lemma descOrderStat_def (a : κ → ℝ) (τ : ℕ) :
    descOrderStat a τ = ((Finset.univ.val.map a).sort (· ≥ ·)).getD (τ - 1) 0 := by
  let L : List ℝ := (Finset.univ.val.map a).sort (· ≥ ·)
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let f : Fin (Fintype.card κ) → ℝ := Tuple.descendingSort (a ∘ e)
  have hperm : L.Perm (List.ofFn f) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    have hof : (↑(List.ofFn f) : Multiset ℝ) = Finset.univ.val.map (a ∘ e) := by
      rw [List.ofFn_eq_map, ← Multiset.map_coe]
      change Finset.univ.val.map f = Finset.univ.val.map (a ∘ e)
      exact Tuple.multiset_map_descendingSort (a ∘ e)
    rw [hof, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  have hsort : L = List.ofFn f :=
    hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
      (Tuple.antitone_descendingSort (a ∘ e)).sortedGE_ofFn.pairwise
  change descOrderStat a τ = L.getD (τ - 1) 0
  by_cases hcard : τ ≤ Fintype.card κ
  · by_cases h0 : Fintype.card κ = 0
    · have hlen : L.length ≤ τ - 1 := by simp [L, h0]
      rw [List.getD_eq_default _ _ hlen]
      unfold descOrderStat
      exact Statistics.descOrderStat_of_gt_card a (by omega)
    · have h1 : 1 ≤ max 1 τ := le_max_left 1 τ
      have h2 : max 1 τ ≤ Fintype.card κ := max_le (Nat.pos_of_ne_zero h0) hcard
      have hlt : τ - 1 < L.length := by rw [hsort, List.length_ofFn]; omega
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [hsort, List.getElem_ofFn]
      unfold descOrderStat
      rw [Statistics.descOrderStat_def]
      split_ifs with h
      · have heq : max 1 τ - 1 = τ - 1 := by omega
        change (a ∘ e ∘ Tuple.sortDesc (a ∘ e)) ⟨max 1 τ - 1, _⟩ = f ⟨τ - 1, _⟩
        dsimp only [f, Tuple.descendingSort, Function.comp_apply]
        exact congrArg (fun j ↦ a (e (Tuple.sortDesc (a ∘ e) j))) (Fin.ext heq)
      · exact absurd ⟨h1, h2⟩ h
  · have hlen : L.length ≤ τ - 1 := by
      simp only [L, Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]
      omega
    rw [List.getD_eq_default _ _ hlen]
    unfold descOrderStat
    exact Statistics.descOrderStat_of_gt_card a (by omega)

/-- `descOrderStat` is invariant under bijective reindexing of the finite index type. -/
@[simp, grind =]
theorem descOrderStat_comp_equiv (e : κ' ≃ κ) (a : κ → ℝ) (τ : ℕ) :
    descOrderStat (a ∘ e) τ = descOrderStat a τ := by
  have hmap : Finset.univ.val.map (a ∘ e) = Finset.univ.val.map a := by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  rw [descOrderStat_def, descOrderStat_def, hmap]

end Definition

section CountingAndOrder

variable {κ : Type*} [Fintype κ]

private lemma descOrderStat_eq_statistics {a : κ → ℝ} {τ : ℕ} (hτ1 : 1 ≤ τ) :
    descOrderStat a τ = Statistics.descOrderStat a τ := by
  unfold descOrderStat
  rw [max_eq_right hτ1]

private lemma ncard_setOf_eq_card_filter (P : κ → Prop) [DecidablePred P] :
    Set.ncard {i : κ | P i} = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- Reversal bridge identifying the `τ`-th largest descending order statistic on `κ` with the
`(Fintype.card κ - τ)`-th ascending order statistic `PaperLib.Fintype.orderStatistic`. -/
theorem descOrderStat_eq_orderStatistic (a : κ → ℝ) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    descOrderStat a τ = PaperLib.Fintype.orderStatistic ⟨Fintype.card κ - τ, by omega⟩ a := by
  classical
  rw [descOrderStat_eq_statistics hτ1]
  refine eq_of_forall_le_iff fun x ↦ ?_
  rw [Statistics.le_descOrderStat_iff_card_ge a hτ1 hτn x]
  conv_rhs => rw [← not_lt, PaperLib.Fintype.orderStatistic_lt_iff]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ))
    (p := fun i ↦ x ≤ a i)
  simp only [Finset.card_univ, not_le] at hsum
  dsimp only
  omega

/-- For `1 ≤ τ ≤ Fintype.card κ`, the descending order statistic `descOrderStat a τ` attains the
value `a i` for some index `i : κ`. -/
theorem descOrderStat_mem_range (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    ∃ i : κ, descOrderStat a τ = a i := by
  rw [descOrderStat_eq_orderStatistic a hτ1 hτn]
  obtain ⟨i, hi⟩ := PaperLib.Fintype.exists_eq_orderStatistic ⟨Fintype.card κ - τ, by omega⟩ a
  exact ⟨i, hi.symm⟩

/-- Counting characterization of lower bounds on `descOrderStat`: for `1 ≤ τ ≤ Fintype.card κ`
and `x : ℝ`, `x ≤ descOrderStat a τ` if and only if at least `τ` indices `i : κ` satisfy
`x ≤ a i`. -/
theorem le_descOrderStat_iff (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ)
    (x : ℝ) :
    x ≤ descOrderStat a τ ↔ τ ≤ Set.ncard {i : κ | x ≤ a i} := by
  classical
  rw [descOrderStat_eq_statistics hτ1, Statistics.le_descOrderStat_iff_card_ge a hτ1 hτn x,
    ncard_setOf_eq_card_filter]

/-- Counting characterization of upper bounds on `descOrderStat`: for `1 ≤ τ ≤ Fintype.card κ`
and `x : ℝ`, `descOrderStat a τ ≤ x` if and only if strictly fewer than `τ` indices `i : κ`
satisfy `x < a i`. -/
theorem descOrderStat_le_iff (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ)
    (x : ℝ) :
    descOrderStat a τ ≤ x ↔ Set.ncard {i : κ | x < a i} < τ := by
  classical
  rw [descOrderStat_eq_orderStatistic a hτ1 hτn, PaperLib.Fintype.orderStatistic_le_iff]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ))
    (p := fun i ↦ a i ≤ x)
  have hnot : (Finset.univ.filter fun i : κ ↦ ¬ a i ≤ x).card = Set.ncard {i : κ | x < a i} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [not_le]
  rw [Finset.card_univ, hnot] at hsum
  dsimp only
  omega

/-- Strict lower-bound counting characterization of `descOrderStat`: for `1 ≤ τ ≤ Fintype.card κ`
and `x : ℝ`, `x < descOrderStat a τ` if and only if at least `τ` indices `i : κ` satisfy
`x < a i`. -/
theorem lt_descOrderStat_iff (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ)
    (x : ℝ) :
    x < descOrderStat a τ ↔ τ ≤ Set.ncard {i : κ | x < a i} := by
  rw [← not_le, descOrderStat_le_iff a hτ1 hτn x, not_lt]

/-- Strict upper-bound counting characterization of `descOrderStat`: for `1 ≤ τ ≤ Fintype.card κ`
and `x : ℝ`, `descOrderStat a τ < x` if and only if strictly fewer than `τ` indices `i : κ`
satisfy `x ≤ a i`. -/
theorem descOrderStat_lt_iff (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ)
    (x : ℝ) :
    descOrderStat a τ < x ↔ Set.ncard {i : κ | x ≤ a i} < τ := by
  rw [← not_le, le_descOrderStat_iff a hτ1 hτn x, not_le]

/-- Subset characterization of lower bounds on `descOrderStat`: for `1 ≤ τ ≤ Fintype.card κ` and
`c : ℝ`, `c ≤ descOrderStat a τ` if and only if there exists a finite subset `S : Finset κ` of
cardinality at least `τ` on which `a` is bounded below by `c`. -/
theorem le_descOrderStat_iff_exists_finset (a : κ → ℝ) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) (c : ℝ) :
    c ≤ descOrderStat a τ ↔ ∃ S : Finset κ, τ ≤ S.card ∧ ∀ i ∈ S, c ≤ a i := by
  classical
  rw [le_descOrderStat_iff a hτ1 hτn c, ncard_setOf_eq_card_filter]
  constructor
  · intro h
    refine ⟨Finset.univ.filter fun i : κ ↦ c ≤ a i, h, fun i hi ↦ ?_⟩
    exact (Finset.mem_filter.mp hi).2
  · rintro ⟨S, hScard, hSle⟩
    refine hScard.trans (Finset.card_le_card fun i hi ↦ ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSle i hi⟩

/-- At least `τ` indices `i : κ` satisfy `descOrderStat a τ ≤ a i`. -/
theorem card_ge_descOrderStat_ge (a : κ → ℝ) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    τ ≤ Set.ncard {i : κ | descOrderStat a τ ≤ a i} :=
  (le_descOrderStat_iff a hτ1 hτn (descOrderStat a τ)).mp le_rfl

/-- When `a : κ → ℝ` is injective, exactly `τ` indices `i : κ` satisfy `descOrderStat a τ ≤ a i`. -/
theorem card_ge_descOrderStat_eq_of_injective {a : κ → ℝ} (ha : Function.Injective a) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    Set.ncard {i : κ | descOrderStat a τ ≤ a i} = τ := by
  have hge := card_ge_descOrderStat_ge a hτ1 hτn
  have hlt : Set.ncard {i : κ | descOrderStat a τ < a i} < τ :=
    (descOrderStat_le_iff a hτ1 hτn (descOrderStat a τ)).mp le_rfl
  obtain ⟨i₀, hi₀⟩ := descOrderStat_mem_range a hτ1 hτn
  have hset : {i : κ | descOrderStat a τ ≤ a i} = insert i₀ {i : κ | descOrderStat a τ < a i} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exact Or.inl (ha (heq.symm.trans hi₀))
      · exact Or.inr hlt'
    · rintro (rfl | hlt')
      · exact hi₀.le
      · exact hlt'.le
  have hle : Set.ncard {i : κ | descOrderStat a τ ≤ a i} ≤ τ := by
    rw [hset]
    have hins := Set.ncard_insert_le i₀ {i : κ | descOrderStat a τ < a i}
    omega
  exact le_antisymm hle hge

/-- `descOrderStat a τ` is nonincreasing in the rank `τ` on `1 ≤ τ ≤ Fintype.card κ`. -/
theorem descOrderStat_antitone_tau (a : κ → ℝ) {τ₁ τ₂ : ℕ}
    (hτ1 : 1 ≤ τ₁) (hτ12 : τ₁ ≤ τ₂) (hτ2n : τ₂ ≤ Fintype.card κ) :
    descOrderStat a τ₂ ≤ descOrderStat a τ₁ := by
  rw [descOrderStat_eq_statistics hτ1, descOrderStat_eq_statistics (hτ1.trans hτ12)]
  exact Statistics.descOrderStat_antitone_on a hτ1 hτ12 hτ2n

/-- `descOrderStat a τ` is monotone in the family `a : κ → ℝ` for `1 ≤ τ ≤ Fintype.card κ`. -/
theorem descOrderStat_mono_fun {a b : κ → ℝ} {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) (hab : ∀ i : κ, a i ≤ b i) :
    descOrderStat a τ ≤ descOrderStat b τ := by
  rw [descOrderStat_eq_statistics hτ1, descOrderStat_eq_statistics hτ1]
  exact Statistics.descOrderStat_mono hab hτ1 hτn

/-- On a nonempty finite index type, the first descending order statistic equals the maximum. -/
theorem descOrderStat_one_eq_sup' [Nonempty κ] (a : κ → ℝ) :
    descOrderStat a 1 = Finset.univ.sup' Finset.univ_nonempty a := by
  rw [descOrderStat_eq_orderStatistic a le_rfl Fintype.card_pos]
  exact PaperLib.Fintype.orderStatistic_last a

/-- On a nonempty finite index type, the last descending order statistic equals the minimum. -/
theorem descOrderStat_card_eq_inf' [Nonempty κ] (a : κ → ℝ) :
    descOrderStat a (Fintype.card κ) = Finset.univ.inf' Finset.univ_nonempty a := by
  rw [descOrderStat_eq_orderStatistic a Fintype.card_pos le_rfl]
  simp [PaperLib.Fintype.orderStatistic_zero a]

/-- Identification of `ProbabilityTheory.descOrderStat` on `Fin n` with entry `τ - 1` of
`Tuple.descendingSort`. -/
theorem descOrderStat_fin_eq_descendingSort {n : ℕ} (a : Fin n → ℝ) {τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n) :
    descOrderStat a τ = Tuple.descendingSort a ⟨τ - 1, by omega⟩ := by
  rw [descOrderStat_eq_orderStatistic a hτ1 (by simpa using hτn),
    Tuple.descendingSort_apply_eq_orderStatistic_rev, ← PaperLib.Fintype.orderStatistic_fin]
  congr 1
  ext
  simp only [Fin.val_cast, Fin.val_rev, Fintype.card_fin]
  omega

end CountingAndOrder

section Measurability

variable {κ : Type*} [Fintype κ]

/-- For `1 ≤ τ ≤ Fintype.card κ`, the descending order statistic `a ↦ descOrderStat a τ` is Borel
measurable on `κ → ℝ`. -/
@[fun_prop]
theorem measurable_descOrderStat {τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ Fintype.card κ) :
    Measurable (fun a : κ → ℝ ↦ descOrderStat a τ) := by
  refine measurable_of_Ici fun c ↦ ?_
  have hpre :
      (fun a : κ → ℝ ↦ descOrderStat a τ) ⁻¹' Set.Ici c =
        ⋃ (S : Finset κ) (_ : τ ≤ S.card), ⋂ i ∈ S, {a : κ → ℝ | c ≤ a i} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq,
      exists_prop]
    exact le_descOrderStat_iff_exists_finset a hτ1 hτn c
  rw [hpre]
  refine MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ ?_
  refine MeasurableSet.biInter S.countable_toSet fun i _ ↦ ?_
  exact measurableSet_le measurable_const (measurable_pi_apply i)

end Measurability

section ConformalAugmentation

/-- Conformal sample-augmentation equivalence: for `1 ≤ τ ≤ n` and any `(n + 1)`-tuple
`a : Fin (n + 1) → ℝ`, the last entry `a (Fin.last n)` meets or exceeds the `τ`-th largest among
the first `n` entries if and only if it meets or exceeds the `τ`-th largest among all `n + 1`
entries. -/
theorem descOrderStat_castSucc_le_iff {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    (a : Fin (n + 1) → ℝ) :
    descOrderStat (fun i : Fin n ↦ a i.castSucc) τ ≤ a (Fin.last n) ↔
      descOrderStat a τ ≤ a (Fin.last n) := by
  rw [descOrderStat_le_iff (fun i : Fin n ↦ a i.castSucc) hτ1 (by simpa using hτn),
    descOrderStat_le_iff a hτ1 (by simpa using Nat.le_succ_of_le hτn)]
  have hcard :
      Set.ncard {i : Fin n | a (Fin.last n) < a i.castSucc} =
        Set.ncard {j : Fin (n + 1) | a (Fin.last n) < a j} := by
    have himg :
        Fin.castSucc '' {i : Fin n | a (Fin.last n) < a i.castSucc} =
          {j : Fin (n + 1) | a (Fin.last n) < a j} := by
      ext j
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hj
        refine Fin.lastCases ?_ (fun i hi ↦ ⟨i, hi, rfl⟩) j hj
        intro hfalse
        exact (lt_irrefl (a (Fin.last n)) (Set.mem_ofPred_eq.mp hfalse)).elim
    rw [← himg, Set.ncard_image_of_injective _ (Fin.castSucc_injective n)]
  rw [hcard]

end ConformalAugmentation

section Witnesses

/-- Concrete evaluation witness: the second largest entry of `![3, 1, 2]` is `2`. -/
theorem descOrderStat_three_distinct :
    descOrderStat (![3, 1, 2] : Fin 3 → ℝ) 2 = 2 := by
  have hle : descOrderStat (![3, 1, 2] : Fin 3 → ℝ) 2 ≤ 2 := by
    rw [descOrderStat_le_iff (![3, 1, 2] : Fin 3 → ℝ) (by decide) (by decide) 2]
    have hset : {i : Fin 3 | (2 : ℝ) < (![3, 1, 2] : Fin 3 → ℝ) i} = ({0} : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp; norm_num
    rw [hset, Set.ncard_singleton]
    decide
  have hge : (2 : ℝ) ≤ descOrderStat (![3, 1, 2] : Fin 3 → ℝ) 2 := by
    rw [le_descOrderStat_iff_exists_finset (![3, 1, 2] : Fin 3 → ℝ) (by decide) (by decide) 2]
    refine ⟨{0, 2}, by decide, fun i hi ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp; norm_num
  exact le_antisymm hle hge

/-- Concrete tie-handling witness: the second largest entry of `![2, 2, 1]` is `2`. -/
theorem descOrderStat_three_tied :
    descOrderStat (![2, 2, 1] : Fin 3 → ℝ) 2 = 2 := by
  have hle : descOrderStat (![2, 2, 1] : Fin 3 → ℝ) 2 ≤ 2 := by
    rw [descOrderStat_le_iff (![2, 2, 1] : Fin 3 → ℝ) (by decide) (by decide) 2]
    have hset : {i : Fin 3 | (2 : ℝ) < (![2, 2, 1] : Fin 3 → ℝ) i} = (∅ : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp
    rw [hset, Set.ncard_empty]
    decide
  have hge : (2 : ℝ) ≤ descOrderStat (![2, 2, 1] : Fin 3 → ℝ) 2 := by
    rw [le_descOrderStat_iff_exists_finset (![2, 2, 1] : Fin 3 → ℝ) (by decide) (by decide) 2]
    refine ⟨{0, 1}, by decide, fun i hi ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  exact le_antisymm hle hge

end Witnesses

end ProbabilityTheory
