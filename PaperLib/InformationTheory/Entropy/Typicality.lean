module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import TauCeti.Data.Fintype.Fiber

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Types, Strongly Typical Sets, and Weak-Law Concentration

Discrete empirical frequencies (`InformationTheory.empiricalFreq`) built over occurrence counts
`Function.occCount`, Csiszár--Körner $\delta$-strongly typical sets
(`InformationTheory.stronglyTypicalSet`) and $\delta$-additively typical sets
(`InformationTheory.additiveTypicalSet`), probability-measure concentration under the empirical weak
law of large numbers (`InformationTheory.SatisfiesEmpiricalWLLN`), injective coordinate
marginalization of finite product probability mass functions (`PMF.map_pi_comp_injective`), and
second-moment verification for independent and identically distributed processes.

## Main declarations

- `PMF.map_pi_comp_injective`: marginalizing `PMF.pi P` along an injective index map yields
  `PMF.pi (fun i ↦ P (e i))`.
- `PMF.toOuterMeasure_apply_univ`, `PMF.toOuterMeasure_apply_le_one`,
  `PMF.toOuterMeasure_apply_ne_top`, `PMF.toOuterMeasure_apply_add_compl`,
  `PMF.toReal_toOuterMeasure_le_one`, `PMF.toReal_toOuterMeasure_compl`,
  `PMF.toReal_toOuterMeasure_apply_fintype`.
- `InformationTheory.empiricalFreq`, `InformationTheory.stronglyTypicalSet`,
  `InformationTheory.additiveTypicalSet`, `InformationTheory.occCount_le_of_mem_stronglyTypicalSet`,
  `InformationTheory.le_occCount_of_mem_stronglyTypicalSet`.
- `InformationTheory.SatisfiesEmpiricalWLLN`,
  `InformationTheory.tendsto_toOuterMeasure_additiveTypicalSet_one`,
  `InformationTheory.tendsto_toOuterMeasure_stronglyTypicalSet_one`,
  `InformationTheory.eventually_toOuterMeasure_stronglyTypicalSet_gt_half`.
- `InformationTheory.satisfiesEmpiricalWLLN_pi_const`,
  `InformationTheory.tendsto_toOuterMeasure_stronglyTypicalSet_pi_const`,
  `InformationTheory.exists_bool_stronglyTypicalSet_witness`,
  `InformationTheory.exists_satisfiesEmpiricalWLLN_not_stronglyTypicalSet`.

## References

* Amos Lapidoth, Baohua Ni, Ligong Wang, *The Equivalence of Causal and Noncausal State
  Information on Bipartite Networks With State-Cognizant Receivers*, arXiv:2604.25504 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators ENNReal

namespace PMF

/-! ### Injective product marginalization and outer-measure probability calculus -/

universe u v w in
/-- Marginalizing an independent product distribution `PMF.pi P` along an injective coordinate map
`e : I → J` yields the product distribution `PMF.pi (fun i ↦ P (e i))`. -/
theorem map_pi_comp_injective {I : Type u} {J : Type v} {α : J → Type w}
    [Fintype I] [Fintype J] (P : ∀ j, PMF (α j)) {e : I → J} (he : Function.Injective e) :
    (PMF.pi P).map (fun (y : ∀ j, α j) (i : I) ↦ y (e i)) =
      PMF.pi (fun i : I ↦ P (e i)) := by
  classical
  ext z₀
  rw [PMF.map_apply, PMF.pi_apply]
  let S : Finset J := Finset.univ.image e
  let C : Type v := {j : J // j ∈ Sᶜ}
  have hcast : ∀ (y : ∀ j, α j) {j₁ j₂ : J} (h : j₁ = j₂),
      cast (congrArg α h) (y j₁) = y j₂ := by
    intro y j₁ j₂ h; subst h; rfl
  let toFun : (∀ i : I, α (e i)) × (∀ j : C, α j.val) → (∀ j : J, α j) := fun zw j ↦
    if hj : j ∈ S then
      cast (congrArg α (Classical.choose_spec (Finset.mem_image.mp hj)).2)
        (zw.1 (Classical.choose (Finset.mem_image.mp hj)))
    else zw.2 ⟨j, Finset.mem_compl.mpr hj⟩
  let invFun : (∀ j : J, α j) → (∀ i : I, α (e i)) × (∀ j : C, α j.val) :=
    fun y ↦ (fun i ↦ y (e i), fun j ↦ y j.val)
  let splitEquiv : (∀ i : I, α (e i)) × (∀ j : C, α j.val) ≃ (∀ j : J, α j) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨z, w⟩ ↦ by
        ext1
        · funext i; dsimp [toFun, invFun]
          have hi : e i ∈ S := Finset.mem_image_of_mem e (Finset.mem_univ i)
          rw [dite_eq_left_of_eq_true (eq_true hi)]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hi)).2
          have hii : Classical.choose (Finset.mem_image.mp hi) = i := he hspec
          have hcast_eq : ∀ {i₁ i₂ : I} (heq : i₁ = i₂) (h : e i₁ = e i₂),
              cast (congrArg α h) (z i₁) = z i₂ := by
            intro i₁ i₂ heq _; subst heq; rfl
          exact hcast_eq hii hspec
        · funext ⟨j, hj⟩; dsimp [toFun, invFun]
          have hnot : j ∉ S := Finset.mem_compl.mp hj
          exact dite_eq_right_of_eq_false (eq_false hnot)
      right_inv := fun y ↦ by
        funext j; dsimp [toFun, invFun]
        split_ifs with hj
        · exact hcast y (Classical.choose_spec (Finset.mem_image.mp hj)).2
        · rfl }
  have hprod : ∀ (z : ∀ i : I, α (e i)) (w : ∀ j : C, α j.val),
      PMF.pi P (splitEquiv (z, w)) =
        (∏ i : I, P (e i) (z i)) * PMF.pi (fun j : C ↦ P j.val) w := by
    intro z w; simp only [PMF.pi_apply]
    have hpart : (∏ j : J, P j (splitEquiv (z, w) j)) =
        (∏ j ∈ S, P j (splitEquiv (z, w) j)) *
          (∏ j ∈ Sᶜ, P j (splitEquiv (z, w) j)) := by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    rw [hpart]; congr 1
    · rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ he h)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hev : (fun i' ↦ splitEquiv (z, w) (e i')) = z :=
        congrArg Prod.fst (splitEquiv.left_inv (z, w))
      rw [congrFun hev i]
    · rw [← Finset.prod_attach Sᶜ (fun j ↦ P j (splitEquiv (z, w) j))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hev : (fun j' : C ↦ splitEquiv (z, w) j'.val) = w :=
        congrArg Prod.snd (splitEquiv.left_inv (z, w))
      exact congrArg (P j.val) (congrFun hev j)
  rw [← splitEquiv.tsum_eq, _root_.tsum_prod']
  have hfst : ∀ (z : ∀ i : I, α (e i)) (w : ∀ j : C, α j.val),
      (fun i : I ↦ splitEquiv (z, w) (e i)) = z := fun z w ↦
    congrArg Prod.fst (splitEquiv.left_inv (z, w))
  simp_rw [hfst, hprod]
  rw [tsum_eq_single z₀ (fun z hz ↦ by simp [hz.symm])]
  simp only [↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

section OuterMeasureProb

variable {α : Type*}

/-- The outer measure assigned to `Set.univ` by any `PMF` equals `1`. -/
theorem toOuterMeasure_apply_univ (p : PMF α) : p.toOuterMeasure Set.univ = 1 :=
  (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)

/-- The outer measure assigned to any set `s` by `p : PMF α` is at most `1`. -/
theorem toOuterMeasure_apply_le_one (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ s)).trans_eq (toOuterMeasure_apply_univ p)

/-- The outer measure assigned to any set `s` by `p : PMF α` is finite. -/
theorem toOuterMeasure_apply_ne_top (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ⊤ :=
  ne_of_lt ((toOuterMeasure_apply_le_one p s).trans_lt ENNReal.one_lt_top)

/-- Complement additivity of `PMF.toOuterMeasure` on arbitrary sets. -/
theorem toOuterMeasure_apply_add_compl (p : PMF α) (s : Set α) :
    p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  have hsum : (fun x : α ↦ s.indicator p x + sᶜ.indicator p x) = p := funext fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hsum, p.tsum_coe]

/-- Real-valued probability `(p.toOuterMeasure s).toReal` is at most `1`. -/
theorem toReal_toOuterMeasure_le_one (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_apply_le_one p s)).trans_eq
    ENNReal.toReal_one

/-- Complement identity `(p.toOuterMeasure sᶜ).toReal = 1 - (p.toOuterMeasure s).toReal`. -/
theorem toReal_toOuterMeasure_compl (p : PMF α) (s : Set α) :
    (p.toOuterMeasure sᶜ).toReal = 1 - (p.toOuterMeasure s).toReal := by
  have hadd : (p.toOuterMeasure s).toReal + (p.toOuterMeasure sᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (toOuterMeasure_apply_ne_top p s)
      (toOuterMeasure_apply_ne_top p sᶜ), toOuterMeasure_apply_add_compl p s, ENNReal.toReal_one]
  linarith

/-- Finite-sum formula for `(p.toOuterMeasure s).toReal` on a finite type `α`. -/
theorem toReal_toOuterMeasure_apply_fintype [Fintype α] (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal = ∑ x : α, s.indicator (fun a ↦ (p a).toReal) x := by
  rw [PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum fun x _ ↦
      ne_of_lt ((Set.indicator_apply_le fun _ ↦ le_rfl).trans_lt (p.apply_lt_top x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

end OuterMeasureProb

end PMF

namespace InformationTheory

/-! ### Empirical frequencies and $\delta$-strongly typical sets -/

section TypicalSets

variable {α : Type*}

/-- Empirical frequency $\tilde{P}_{x^n}(a) = N(a \mid x^n) / n$ of symbol `a` in `x : Fin n → α`.
Uses canonical occurrence counts `Function.occCount` and equals `0` when `n = 0`. -/
def empiricalFreq {n : ℕ} (x : Fin n → α) (a : α) : ℝ :=
  (Function.occCount x a : ℝ) / (n : ℝ)

/-- Definitional unfolding of `empiricalFreq`. -/
lemma empiricalFreq_def {n : ℕ} (x : Fin n → α) (a : α) :
    empiricalFreq x a = (Function.occCount x a : ℝ) / (n : ℝ) := rfl

/-- `empiricalFreq x a` is always nonnegative. -/
lemma empiricalFreq_nonneg {n : ℕ} (x : Fin n → α) (a : α) : 0 ≤ empiricalFreq x a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `empiricalFreq x a` is at most `1`. -/
lemma empiricalFreq_le_one {n : ℕ} (x : Fin n → α) (a : α) : empiricalFreq x a ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalFreq]
  · rw [empiricalFreq, div_le_one (Nat.cast_pos.mpr hn), Function.occCount_eq_card_filter]
    exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

/-- For any positive blocklength `[NeZero n]` and finite alphabet `[Fintype α]`, the empirical
frequencies across all symbols sum to `1`. -/
theorem sum_empiricalFreq_eq_one [Fintype α] {n : ℕ} [NeZero n] (x : Fin n → α) :
    ∑ a : α, empiricalFreq x a = 1 := by
  simp only [empiricalFreq_def, ← Finset.sum_div]
  have hsum : ∑ a : α, Function.occCount x a = n := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Function.sum_occCount_eq_card x (T := (Finset.univ : Finset α)) fun _ ↦ Finset.mem_univ _
  have hcast : (∑ a : α, (Function.occCount x a : ℝ)) = (n : ℝ) := by
    exact_mod_cast hsum
  rw [hcast, div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- The $\delta$-strongly typical set $\mathcal{T}^{(n)}_\delta(p)$ of length-`n` words
`x : Fin n → α` satisfying $|\tilde{P}_{x^n}(a) - p(a)| \le \delta \, p(a)$ for every `a : α`. -/
def stronglyTypicalSet (p : PMF α) (n : ℕ) (δ : ℝ) : Set (Fin n → α) :=
  {x : Fin n → α | ∀ a : α, |empiricalFreq x a - (p a).toReal| ≤ δ * (p a).toReal}

/-- Definitional unfolding of `stronglyTypicalSet`. -/
lemma stronglyTypicalSet_def (p : PMF α) (n : ℕ) (δ : ℝ) :
    stronglyTypicalSet p n δ =
      {x : Fin n → α | ∀ a : α, |empiricalFreq x a - (p a).toReal| ≤ δ * (p a).toReal} := rfl

/-- Membership characterization for `stronglyTypicalSet`. -/
@[simp, grind =]
lemma mem_stronglyTypicalSet {p : PMF α} {n : ℕ} {δ : ℝ} {x : Fin n → α} :
    x ∈ stronglyTypicalSet p n δ ↔
      ∀ a : α, |empiricalFreq x a - (p a).toReal| ≤ δ * (p a).toReal := Iff.rfl

/-- The $\delta$-additively typical set of length-`n` words `x : Fin n → α` satisfying
$|\tilde{P}_{x^n}(a) - p(a)| \le \delta$ for every `a : α`. -/
def additiveTypicalSet (p : PMF α) (n : ℕ) (δ : ℝ) : Set (Fin n → α) :=
  {x : Fin n → α | ∀ a : α, |empiricalFreq x a - (p a).toReal| ≤ δ}

/-- Definitional unfolding of `additiveTypicalSet`. -/
lemma additiveTypicalSet_def (p : PMF α) (n : ℕ) (δ : ℝ) :
    additiveTypicalSet p n δ =
      {x : Fin n → α | ∀ a : α, |empiricalFreq x a - (p a).toReal| ≤ δ} := rfl

/-- Membership characterization for `additiveTypicalSet`. -/
@[simp, grind =]
lemma mem_additiveTypicalSet {p : PMF α} {n : ℕ} {δ : ℝ} {x : Fin n → α} :
    x ∈ additiveTypicalSet p n δ ↔
      ∀ a : α, |empiricalFreq x a - (p a).toReal| ≤ δ := Iff.rfl

/-- Every $\delta$-strongly typical word is $\delta$-additively typical when `0 ≤ δ`. -/
theorem stronglyTypicalSet_subset_additiveTypicalSet (p : PMF α) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    stronglyTypicalSet p n δ ⊆ additiveTypicalSet p n δ := fun _ hx a ↦
  have hp_le_one : (p a).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)).trans_eq ENNReal.toReal_one
  ((mem_stronglyTypicalSet.mp hx) a).trans
    ((mul_le_mul_of_nonneg_left hp_le_one hδ).trans_eq (mul_one δ))

/-- Upper occurrence-count bound in a $\delta$-strongly typical word:
$N(a \mid x^n) \le (1 + \delta) n\, p(a)$. -/
theorem occCount_le_of_mem_stronglyTypicalSet {p : PMF α} {n : ℕ} {δ : ℝ} {x : Fin n → α}
    (hx : x ∈ stronglyTypicalSet p n δ) (a : α) :
    (Function.occCount x a : ℝ) ≤ (1 + δ) * (n : ℝ) * (p a).toReal := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 := (le_abs_self _).trans ((mem_stronglyTypicalSet.mp hx) a)
    rw [empiricalFreq_def, sub_le_iff_le_add, div_le_iff₀ hn_pos] at h1
    linarith

/-- Lower occurrence-count bound in a $\delta$-strongly typical word:
$(1 - \delta) n\, p(a) \le N(a \mid x^n)$. -/
theorem le_occCount_of_mem_stronglyTypicalSet {p : PMF α} {n : ℕ} {δ : ℝ} {x : Fin n → α}
    (hx : x ∈ stronglyTypicalSet p n δ) (a : α) :
    (1 - δ) * (n : ℝ) * (p a).toReal ≤ (Function.occCount x a : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 := neg_le_of_abs_le ((mem_stronglyTypicalSet.mp hx) a)
    have h2 : (1 - δ) * (p a).toReal ≤ (Function.occCount x a : ℝ) / (n : ℝ) := by
      rw [← empiricalFreq_def]; linarith
    rw [le_div_iff₀ hn_pos] at h2
    linarith

end TypicalSets

/-! ### Empirical weak law of large numbers and typical-set concentration -/

section WLLNConcentration

variable {α : Type*}

/-- Empirical Weak Law of Large Numbers for a sequence of length-`n` distributions
`laws : ∀ n : ℕ, PMF (Fin n → α)` relative to a marginal PMF `p : PMF α`: for every `a : α` and
every `ε > 0`, $\Pr\{|\tilde{P}_{X^n}(a) - p(a)| > \varepsilon\} \to 0$ as $n \to \infty$. -/
def SatisfiesEmpiricalWLLN (laws : ∀ n : ℕ, PMF (Fin n → α)) (p : PMF α) : Prop :=
  ∀ (a : α) (ε : ℝ), 0 < ε →
    Filter.Tendsto
      (fun n : ℕ ↦ ((laws n).toOuterMeasure {x | ε < |empiricalFreq x a - (p a).toReal|}).toReal)
      Filter.atTop (nhds 0)

/-- Definitional unfolding of `SatisfiesEmpiricalWLLN`. -/
lemma satisfiesEmpiricalWLLN_def (laws : ∀ n : ℕ, PMF (Fin n → α)) (p : PMF α) :
    SatisfiesEmpiricalWLLN laws p =
      (∀ (a : α) (ε : ℝ), 0 < ε →
        Filter.Tendsto
          (fun n : ℕ ↦
            ((laws n).toOuterMeasure {x | ε < |empiricalFreq x a - (p a).toReal|}).toReal)
          Filter.atTop (nhds 0)) := rfl

/-- Equivalence characterization of `SatisfiesEmpiricalWLLN`. -/
@[simp, grind =]
lemma satisfiesEmpiricalWLLN_iff {laws : ∀ n : ℕ, PMF (Fin n → α)} {p : PMF α} :
    SatisfiesEmpiricalWLLN laws p ↔
      ∀ (a : α) (ε : ℝ), 0 < ε →
        Filter.Tendsto
          (fun n : ℕ ↦
            ((laws n).toOuterMeasure {x | ε < |empiricalFreq x a - (p a).toReal|}).toReal)
          Filter.atTop (nhds 0) := Iff.rfl

private lemma toReal_toOuterMeasure_biUnion_le {ι β : Type*} (P : PMF β)
    (I : Finset ι) (A : ι → Set β) :
    (P.toOuterMeasure (⋃ i ∈ I, A i)).toReal ≤ ∑ i ∈ I, (P.toOuterMeasure (A i)).toReal := by
  rw [← ENNReal.toReal_sum fun i _ ↦ P.toOuterMeasure_apply_ne_top (A i)]
  exact ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun i _ ↦ P.toOuterMeasure_apply_ne_top (A i))
    (MeasureTheory.measure_biUnion_finset_le I A)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under `SatisfiesEmpiricalWLLN laws p` on a finite alphabet `[Finite α]`, the complement of the
$\delta$-additively typical set has probability tending to `0` as $n \to \infty$ (without needing a
full-support assumption on `p`). -/
theorem tendsto_toOuterMeasure_compl_additiveTypicalSet_zero [Finite α]
    {laws : ∀ n : ℕ, PMF (Fin n → α)} {p : PMF α}
    (hWLLN : SatisfiesEmpiricalWLLN laws p) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((laws n).toOuterMeasure (additiveTypicalSet p n δ)ᶜ).toReal)
      Filter.atTop (nhds 0) := by
  let _ := Fintype.ofFinite α
  have hbound : ∀ n : ℕ,
      ((laws n).toOuterMeasure (additiveTypicalSet p n δ)ᶜ).toReal ≤
        ∑ a : α, ((laws n).toOuterMeasure {x | δ < |empiricalFreq x a - (p a).toReal|}).toReal :=
    fun n ↦ by
      have hsub : (additiveTypicalSet p n δ)ᶜ ⊆
          ⋃ a ∈ (Finset.univ : Finset α), {x | δ < |empiricalFreq x a - (p a).toReal|} := by
        intro x hx
        rw [Set.mem_compl_iff, mem_additiveTypicalSet, not_forall] at hx
        rcases hx with ⟨a, ha⟩
        exact Set.mem_biUnion (Finset.mem_univ a) (lt_of_not_ge ha)
      have hmono := ENNReal.toReal_mono ((laws n).toOuterMeasure_apply_ne_top _)
        ((laws n).toOuterMeasure.mono hsub)
      exact hmono.trans (toReal_toOuterMeasure_biUnion_le (laws n) Finset.univ _)
  have hsum : Filter.Tendsto
      (fun n ↦ ∑ a : α,
        ((laws n).toOuterMeasure {x | δ < |empiricalFreq x a - (p a).toReal|}).toReal)
      Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ _ fun a _ ↦ hWLLN a δ hδ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ ENNReal.toReal_nonneg) hbound

/-- Under `SatisfiesEmpiricalWLLN laws p` on a finite alphabet `[Finite α]`, the probability of the
$\delta$-additively typical set tends to `1` as $n \to \infty$. -/
theorem tendsto_toOuterMeasure_additiveTypicalSet_one [Finite α]
    {laws : ∀ n : ℕ, PMF (Fin n → α)} {p : PMF α}
    (hWLLN : SatisfiesEmpiricalWLLN laws p) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((laws n).toOuterMeasure (additiveTypicalSet p n δ)).toReal)
      Filter.atTop (nhds 1) := by
  have heq : (fun n : ℕ ↦ ((laws n).toOuterMeasure (additiveTypicalSet p n δ)).toReal) =
      fun n ↦ 1 - ((laws n).toOuterMeasure (additiveTypicalSet p n δ)ᶜ).toReal := funext fun n ↦ by
    rw [PMF.toReal_toOuterMeasure_compl]; ring
  rw [heq]
  simpa using tendsto_const_nhds.sub (tendsto_toOuterMeasure_compl_additiveTypicalSet_zero hWLLN hδ)

/-- Under `SatisfiesEmpiricalWLLN laws p` relative to a full-support marginal `p`
(`∀ a, p a ≠ 0`), the probability of the complement of the $\delta$-strongly typical set tends to
`0` as $n \to \infty$ for every $\delta > 0$. -/
theorem tendsto_toOuterMeasure_compl_stronglyTypicalSet_zero [Finite α]
    {laws : ∀ n : ℕ, PMF (Fin n → α)} {p : PMF α}
    (hsupp : ∀ a : α, p a ≠ 0) (hWLLN : SatisfiesEmpiricalWLLN laws p) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((laws n).toOuterMeasure (stronglyTypicalSet p n δ)ᶜ).toReal)
      Filter.atTop (nhds 0) := by
  let _ := Fintype.ofFinite α
  have hbound : ∀ n : ℕ,
      ((laws n).toOuterMeasure (stronglyTypicalSet p n δ)ᶜ).toReal ≤
        ∑ a : α,
          ((laws n).toOuterMeasure
            {x | δ * (p a).toReal < |empiricalFreq x a - (p a).toReal|}).toReal := fun n ↦ by
    have hsub : (stronglyTypicalSet p n δ)ᶜ ⊆
        ⋃ a ∈ (Finset.univ : Finset α),
          {x | δ * (p a).toReal < |empiricalFreq x a - (p a).toReal|} := by
      intro x hx
      rw [Set.mem_compl_iff, mem_stronglyTypicalSet, not_forall] at hx
      rcases hx with ⟨a, ha⟩
      exact Set.mem_biUnion (Finset.mem_univ a) (lt_of_not_ge ha)
    have hmono := ENNReal.toReal_mono ((laws n).toOuterMeasure_apply_ne_top _)
      ((laws n).toOuterMeasure.mono hsub)
    exact hmono.trans (toReal_toOuterMeasure_biUnion_le (laws n) Finset.univ _)
  have hsum : Filter.Tendsto
      (fun n ↦ ∑ a : α,
        ((laws n).toOuterMeasure
          {x | δ * (p a).toReal < |empiricalFreq x a - (p a).toReal|}).toReal)
      Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ _ fun a _ ↦
      hWLLN a (δ * (p a).toReal) (mul_pos hδ (ENNReal.toReal_pos (hsupp a) (p.apply_ne_top a)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ ENNReal.toReal_nonneg) hbound

/-- Under `SatisfiesEmpiricalWLLN laws p` relative to a full-support marginal `p` (`∀ a, p a ≠ 0`),
the probability of the $\delta$-strongly typical set tends to `1` as $n \to \infty$ for every
$\delta > 0$. -/
theorem tendsto_toOuterMeasure_stronglyTypicalSet_one [Finite α]
    {laws : ∀ n : ℕ, PMF (Fin n → α)} {p : PMF α}
    (hsupp : ∀ a : α, p a ≠ 0) (hWLLN : SatisfiesEmpiricalWLLN laws p) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((laws n).toOuterMeasure (stronglyTypicalSet p n δ)).toReal)
      Filter.atTop (nhds 1) := by
  have heq : (fun n : ℕ ↦ ((laws n).toOuterMeasure (stronglyTypicalSet p n δ)).toReal) =
      fun n ↦ 1 - ((laws n).toOuterMeasure (stronglyTypicalSet p n δ)ᶜ).toReal := funext fun n ↦ by
    rw [PMF.toReal_toOuterMeasure_compl]; ring
  rw [heq]
  simpa using tendsto_const_nhds.sub
    (tendsto_toOuterMeasure_compl_stronglyTypicalSet_zero hsupp hWLLN hδ)

/-- Under `SatisfiesEmpiricalWLLN laws p` relative to a full-support marginal `p`, for every
$\delta > 0$ and all sufficiently large $n$, $\Pr\{X^n \in \mathcal{T}^{(n)}_\delta(p)\} > 1/2$. -/
theorem eventually_toOuterMeasure_stronglyTypicalSet_gt_half [Finite α]
    {laws : ∀ n : ℕ, PMF (Fin n → α)} {p : PMF α}
    (hsupp : ∀ a : α, p a ≠ 0) (hWLLN : SatisfiesEmpiricalWLLN laws p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop,
      (1 / 2 : ℝ) < ((laws n).toOuterMeasure (stronglyTypicalSet p n δ)).toReal :=
  (tendsto_toOuterMeasure_stronglyTypicalSet_one hsupp hWLLN hδ).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))

/-! ### Independent and identically distributed empirical WLLN and strong typicality -/

private lemma sum_prod_mul_pi_const_toReal [Fintype α] (p : PMF α) (n : ℕ) (f : Fin n → α → ℝ) :
    ∑ x : Fin n → α, (∏ t : Fin n, f t (x t)) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
      ∏ t : Fin n, ∑ a : α, f t a * (p a).toReal := by
  have htoReal : ∀ x : Fin n → α,
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal = ∏ t : Fin n, (p (x t)).toReal := fun x ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [htoReal, ← Finset.prod_mul_distrib]
  exact (Fintype.piFinset_univ (α := Fin n) (β := fun _ ↦ α)).symm ▸
    (Finset.prod_univ_sum (fun _ : Fin n ↦ (Finset.univ : Finset α))
      (fun t a ↦ f t a * (p a).toReal)).symm

private lemma sum_sq_empiricalFreq_sub_mul_pi_const_le [Fintype α]
    (p : PMF α) {n : ℕ} (hn : 0 < n) (a : α) :
    ∑ x : Fin n → α,
      (empiricalFreq x a - (p a).toReal) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        1 / (n : ℝ) := by
  classical
  let q : ℝ := (p a).toReal
  let g : α → ℝ := fun y ↦ (if y = a then 1 else 0) - q
  have hg_mean : ∑ y : α, g y * (p y).toReal = 0 := by
    simp only [g, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, p.sum_toReal_eq_one, mul_one, q, sub_self]
  have hq_nonneg : 0 ≤ q := ENNReal.toReal_nonneg
  have hq_le_one : q ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)).trans_eq ENNReal.toReal_one
  have hg_sq_le : ∀ y : α, (g y) ^ 2 ≤ 1 := fun y ↦ by dsimp [g]; split_ifs <;> nlinarith
  have hg_var_le : ∑ y : α, (g y) ^ 2 * (p y).toReal ≤ 1 := by
    calc ∑ y : α, (g y) ^ 2 * (p y).toReal
      _ ≤ ∑ y : α, 1 * (p y).toReal :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hg_sq_le y) ENNReal.toReal_nonneg
      _ = 1 := by simp [p.sum_toReal_eq_one]
  have hcross : ∀ i j : Fin n,
      ∑ x : Fin n → α, g (x i) * g (x j) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
        if i = j then ∑ y : α, (g y) ^ 2 * (p y).toReal else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hprod : ∀ x : Fin n → α,
          g (x i) * g (x i) =
            ∏ t : Fin n, (fun t y ↦ if t = i then (g y) ^ 2 else 1) t (x t) := fun x ↦ by
        rw [Finset.prod_ite_eq' Finset.univ i (fun t ↦ (g (x t)) ^ 2)]; simp [sq]
      simp_rw [hprod]
      rw [sum_prod_mul_pi_const_toReal p n (fun t y ↦ if t = i then (g y) ^ 2 else 1)]
      have hfactor : ∀ t : Fin n,
          (∑ y : α, (if t = i then (g y) ^ 2 else 1) * (p y).toReal) =
            if t = i then ∑ y : α, (g y) ^ 2 * (p y).toReal else 1 := fun t ↦ by
        split_ifs with hti <;> [rfl; simp [p.sum_toReal_eq_one]]
      simp_rw [hfactor]
      rw [Finset.prod_ite_eq' Finset.univ i (fun _ ↦ ∑ y : α, (g y) ^ 2 * (p y).toReal)]; simp
    · simp only [hij, ↓reduceIte]
      have hprod : ∀ x : Fin n → α,
          g (x i) * g (x j) =
            ∏ t : Fin n,
              (fun t y ↦ if t = i then g y else if t = j then g y else 1) t (x t) := by
        intro x
        have h1 : (∏ t : Fin n,
            (if t = i then g (x t) else if t = j then g (x t) else 1)) =
            g (x i) * ∏ t ∈ Finset.univ.erase i,
              (if t = i then g (x t) else if t = j then g (x t) else 1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; simp
        rw [h1, Finset.prod_eq_single j]
        · simp [Ne.symm hij]
        · intro t ht htj; simp [Finset.ne_of_mem_erase ht, htj]
        · intro hj; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) hj
      simp_rw [hprod]
      rw [sum_prod_mul_pi_const_toReal p n
        (fun t y ↦ if t = i then g y else if t = j then g y else 1)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hg_mean)
  have hcount : ∀ x : Fin n → α,
      empiricalFreq x a - q = (1 / (n : ℝ)) * ∑ i : Fin n, g (x i) := fun x ↦ by
    have hsc : (Function.occCount x a : ℝ) = ∑ i : Fin n, if x i = a then (1 : ℝ) else 0 := by
      rw [Function.occCount_eq_sum]; push_cast; rfl
    have hhn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp [empiricalFreq, g]
    rw [hsc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hsum_sq :
      ∑ x : Fin n → α, (∑ i : Fin n, g (x i)) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        (n : ℝ) := by
    have hexp : ∀ x : Fin n → α,
        (∑ i : Fin n, g (x i)) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
          ∑ i : Fin n, ∑ j : Fin n,
            g (x i) * g (x j) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal := fun x ↦ by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        (∑ x : Fin n → α, ∑ j : Fin n,
          g (x i) * g (x j) * (PMF.pi (fun _ : Fin n ↦ p) x).toReal) =
          ∑ y : α, (g y) ^ 2 * (p y).toReal := fun i ↦ by
      rw [Finset.sum_comm]; simp_rw [hcross]
      rw [Finset.sum_ite_eq Finset.univ i (fun _ ↦ ∑ y : α, (g y) ^ 2 * (p y).toReal)]; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_of_le_one_right (Nat.cast_nonneg n) hg_var_le
  have hmain :
      ∑ x : Fin n → α,
        (empiricalFreq x a - q) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
      (1 / (n : ℝ)) ^ 2 *
        ∑ x : Fin n → α, (∑ i : Fin n, g (x i)) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
    simp_rw [hcount, mul_pow, mul_assoc, ← Finset.mul_sum]
  rw [hmain]
  have hhn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc (1 / (n : ℝ)) ^ 2 *
        ∑ x : Fin n → α, (∑ i : Fin n, g (x i)) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal
    _ ≤ (1 / (n : ℝ)) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
    _ = 1 / (n : ℝ) := by rw [sq, mul_assoc, one_div_mul_cancel hhn.ne', mul_one]

/-- Every finite-alphabet IID process `fun n ↦ PMF.pi (fun _ : Fin n ↦ p)` satisfies the empirical
weak law of large numbers `SatisfiesEmpiricalWLLN _ p`. -/
theorem satisfiesEmpiricalWLLN_pi_const [Finite α] (p : PMF α) :
    SatisfiesEmpiricalWLLN (fun n : ℕ ↦ PMF.pi (fun _ : Fin n ↦ p)) p := by
  let _ := Fintype.ofFinite α
  refine fun a ε hε ↦ ?_
  have hcheb : ∀ᶠ n : ℕ in Filter.atTop,
      ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
        {x | ε < |empiricalFreq x a - (p a).toReal|}).toReal ≤ (1 / ε ^ 2) * (1 / (n : ℝ)) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [PMF.toReal_toOuterMeasure_apply_fintype]
    have hpt : ∀ x : Fin n → α,
        ({x | ε < |empiricalFreq x a - (p a).toReal|}.indicator
          (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x) ≤
        (1 / ε ^ 2) *
          ((empiricalFreq x a - (p a).toReal) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal) := by
      intro x
      by_cases hgt : ε < |empiricalFreq x a - (p a).toReal|
      · rw [Set.indicator_of_mem hgt]
        have hsq : ε ^ 2 ≤ (empiricalFreq x a - (p a).toReal) ^ 2 := by
          rw [← sq_abs (empiricalFreq x a - (p a).toReal)]
          exact sq_le_sq.mpr (by rw [abs_of_pos hε, abs_abs]; exact le_of_lt hgt)
        have h1 : 1 ≤ (1 / ε ^ 2) * (empiricalFreq x a - (p a).toReal) ^ 2 := by
          rw [one_div_mul_eq_div, one_le_div (sq_pos_of_pos hε)]; exact hsq
        have hmul := mul_le_mul_of_nonneg_right h1
          (ENNReal.toReal_nonneg : 0 ≤ (PMF.pi (fun _ : Fin n ↦ p) x).toReal)
        simpa only [one_mul, mul_assoc] using hmul
      · rw [Set.indicator_of_notMem hgt]; positivity
    calc ∑ x : Fin n → α, {x | ε < |empiricalFreq x a - (p a).toReal|}.indicator
          (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x
      _ ≤ ∑ x : Fin n → α, (1 / ε ^ 2) *
            ((empiricalFreq x a - (p a).toReal) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (1 / ε ^ 2) * ∑ x : Fin n → α,
            (empiricalFreq x a - (p a).toReal) ^ 2 * (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / ε ^ 2) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sum_sq_empiricalFreq_sub_mul_pi_const_le p hn a) (by positivity)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / ε ^ 2) * (1 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr
        (fun n ↦ (one_div (n : ℝ)).symm)
    simpa only [mul_zero] using (tendsto_const_nhds (x := 1 / ε ^ 2)).mul hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hcheb

/-- For any finite-alphabet PMF `p` (not necessarily of full support), the IID probability
$\Pr\{X^n \in \mathcal{T}^{(n)}_\delta(p)\}$ under `PMF.pi (fun _ ↦ p)` tends to `1` for every
$\delta > 0$. -/
theorem tendsto_toOuterMeasure_stronglyTypicalSet_pi_const [Finite α] (p : PMF α)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
        (stronglyTypicalSet p n δ)).toReal)
      Filter.atTop (nhds 1) := by
  let _ := Fintype.ofFinite α
  have heq : (fun n : ℕ ↦ ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
        (stronglyTypicalSet p n δ)).toReal) =
      fun n ↦ 1 - ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
        (stronglyTypicalSet p n δ)ᶜ).toReal := funext fun n ↦ by
    rw [PMF.toReal_toOuterMeasure_compl]; ring
  rw [heq]
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ ((PMF.pi (fun _ : Fin n ↦ p)).toOuterMeasure
        (stronglyTypicalSet p n δ)ᶜ).toReal)
      Filter.atTop (nhds 0) := by
    let laws := fun n : ℕ ↦ PMF.pi (fun _ : Fin n ↦ p)
    have hWLLN := satisfiesEmpiricalWLLN_pi_const p
    have hbound : ∀ n : ℕ,
        ((laws n).toOuterMeasure (stronglyTypicalSet p n δ)ᶜ).toReal ≤
          ∑ a : α, ((laws n).toOuterMeasure
            {x | δ * (p a).toReal < |empiricalFreq x a - (p a).toReal|}).toReal := fun n ↦ by
      have hsub : (stronglyTypicalSet p n δ)ᶜ ⊆ ⋃ a ∈ (Finset.univ : Finset α),
          {x | δ * (p a).toReal < |empiricalFreq x a - (p a).toReal|} := by
        intro x hx; rw [Set.mem_compl_iff, mem_stronglyTypicalSet, not_forall] at hx
        rcases hx with ⟨a, ha⟩; exact Set.mem_biUnion (Finset.mem_univ a) (lt_of_not_ge ha)
      exact (ENNReal.toReal_mono ((laws n).toOuterMeasure_apply_ne_top _)
        ((laws n).toOuterMeasure.mono hsub)).trans
        (toReal_toOuterMeasure_biUnion_le (laws n) Finset.univ _)
    have hcoord : ∀ a : α, Filter.Tendsto
        (fun n ↦ ((laws n).toOuterMeasure
          {x | δ * (p a).toReal < |empiricalFreq x a - (p a).toReal|}).toReal)
        Filter.atTop (nhds 0) := fun a ↦ by
      by_cases ha : p a = 0
      · have h0 : ∀ n : ℕ, ((laws n).toOuterMeasure
            {x | δ * (p a).toReal < |empiricalFreq x a - (p a).toReal|}).toReal = 0 := fun n ↦ by
          rw [PMF.toReal_toOuterMeasure_apply_fintype]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hgt : δ * (p a).toReal < |empiricalFreq x a - (p a).toReal|
          · rw [Set.indicator_of_mem hgt]
            rw [ha, ENNReal.toReal_zero, mul_zero, sub_zero,
              abs_of_nonneg (empiricalFreq_nonneg x a)] at hgt
            have hpos_occ : 0 < Function.occCount x a := by
              by_contra hle; simp [empiricalFreq, Nat.eq_zero_of_le_zero (not_lt.mp hle)] at hgt
            obtain ⟨i, hi⟩ := (Function.occCount_pos x a).mp hpos_occ
            have hpi0 : laws n x = 0 :=
              (PMF.pi_apply (fun _ : Fin n ↦ p) x).trans
                (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, ha]))
            simp [hpi0]
          · rw [Set.indicator_of_notMem hgt]
        simp_rw [h0]
        exact tendsto_const_nhds
      · exact hWLLN a (δ * (p a).toReal)
          (mul_pos hδ (ENNReal.toReal_pos ha (p.apply_ne_top a)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_finset_sum_zero Finset.univ _ fun a _ ↦ hcoord a)
      (fun _ ↦ ENNReal.toReal_nonneg) hbound
  simpa using tendsto_const_nhds.sub hzero

end WLLNConcentration

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `Bool`: the alternating word `![true, false]` is $\frac{1}{4}$-strongly
typical under the uniform binary distribution, and IID strongly typical probabilities tend to `1`.
-/
theorem exists_bool_stronglyTypicalSet_witness :
    ∃ x : Fin 2 → Bool,
      x ∈ stronglyTypicalSet (PMF.uniformFintype Bool) 2 (1 / 4) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((PMF.pi (fun _ : Fin n ↦ PMF.uniformFintype Bool)).toOuterMeasure
          (stronglyTypicalSet (PMF.uniformFintype Bool) n (1 / 4))).toReal)
        Filter.atTop (nhds 1) := by
  classical
  refine ⟨fun i ↦ decide (i = 0), ?_,
    tendsto_toOuterMeasure_stronglyTypicalSet_pi_const _ (by norm_num)⟩
  rw [mem_stronglyTypicalSet]; intro b
  have hcnt : Function.occCount (fun i : Fin 2 ↦ decide (i = 0)) b = 1 := by
    rw [Function.occCount_eq_sum]; cases b <;> simp [Fin.sum_univ_two]
  have hfreq : empiricalFreq (fun i : Fin 2 ↦ decide (i = 0)) b = 1 / 2 := by
    rw [empiricalFreq_def, hcnt]; norm_num
  have hunif : (PMF.uniformFintype Bool b).toReal = 1 / 2 := by
    simp [PMF.uniformFintype_apply, ENNReal.toReal_inv]
  rw [hfreq, hunif, sub_self, abs_zero]; norm_num

/-- Sharpness witness for the full-support hypothesis in
`tendsto_toOuterMeasure_stronglyTypicalSet_one`: on `Bool` with degenerate target
`p = PMF.pure false` (violating `p true ≠ 0`), the deterministic process
`laws n = PMF.pure (fun i ↦ i.1 = 0)` satisfies `SatisfiesEmpiricalWLLN laws p` yet places zero
probability on `stronglyTypicalSet p n δ` for every $n \ge 1$ and $\delta > 0$. -/
theorem exists_satisfiesEmpiricalWLLN_not_stronglyTypicalSet :
    ∃ (laws : ∀ n : ℕ, PMF (Fin n → Bool)) (p : PMF Bool),
      SatisfiesEmpiricalWLLN laws p ∧
      ∀ {n : ℕ} {δ : ℝ}, 1 ≤ n → 0 < δ →
        ((laws n).toOuterMeasure (stronglyTypicalSet p n δ)).toReal = 0 := by
  classical
  let seq : ∀ n : ℕ, Fin n → Bool := fun n i ↦ i.val = 0
  let laws : ∀ n : ℕ, PMF (Fin n → Bool) := fun n ↦ PMF.pure (seq n)
  let p : PMF Bool := PMF.pure false
  have hcnt_true : ∀ {n : ℕ}, 1 ≤ n → Function.occCount (seq n) true = 1 := fun {n} hn ↦ by
    rw [Function.occCount_eq_card_filter]
    have hset : (Finset.univ.filter fun i : Fin n ↦ seq n i = true) = {⟨0, hn⟩} := by
      ext i; simp [seq, Fin.ext_iff]
    rw [hset, Finset.card_singleton]
  have hcnt_false : ∀ {n : ℕ}, 1 ≤ n → Function.occCount (seq n) false = n - 1 := fun {n} hn ↦ by
    have hsum : Function.occCount (seq n) true + Function.occCount (seq n) false = n := by
      have h := Function.sum_occCount_eq_card (seq n) (T := Finset.univ) (fun _ ↦ Finset.mem_univ _)
      simpa [Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin] using h
    rw [hcnt_true hn] at hsum; omega
  have hWLLN : SatisfiesEmpiricalWLLN laws p := by
    intro b ε hε
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ((laws n).toOuterMeasure {x | ε < |empiricalFreq x b - (p b).toReal|}).toReal = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
      have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 N) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hle : (1 : ℝ) / (n : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
      have hlt : (1 : ℝ) / ((N : ℝ) + 1) < ε := by
        simpa [Nat.cast_add, Nat.cast_one] using hN
      have h1n : 1 / (n : ℝ) < ε := hle.trans_lt hlt
      have hdiff : |empiricalFreq (seq n) b - (p b).toReal| ≤ ε := by
        cases b
        · have hf : empiricalFreq (seq n) false = ((n : ℝ) - 1) / (n : ℝ) := by
            rw [empiricalFreq_def, hcnt_false hn1, Nat.cast_sub hn1, Nat.cast_one]
          rw [hf, show (p false).toReal = 1 by simp [p],
            show ((n : ℝ) - 1) / (n : ℝ) - 1 = -(1 / (n : ℝ)) by field_simp [hn_pos.ne']; ring,
            abs_neg, abs_of_nonneg (by positivity)]
          exact h1n.le
        · have hf : empiricalFreq (seq n) true = 1 / (n : ℝ) := by
            rw [empiricalFreq_def, hcnt_true hn1, Nat.cast_one]
          rw [hf, show (p true).toReal = 0 by simp [p], sub_zero, abs_of_nonneg (by positivity)]
          exact h1n.le
      have hzero : (laws n).toOuterMeasure {x | ε < |empiricalFreq x b - (p b).toReal|} = 0 :=
        (PMF.toOuterMeasure_apply_eq_zero_iff (laws n) _).mpr
          (by rw [PMF.support_pure, Set.disjoint_singleton_left]; exact not_lt_of_ge hdiff)
      rw [hzero, ENNReal.toReal_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ hn.symm)
  refine ⟨laws, p, hWLLN, fun {n} {δ} hn1 hδ ↦ ?_⟩
  have hzero : (laws n).toOuterMeasure (stronglyTypicalSet p n δ) = 0 :=
    (PMF.toOuterMeasure_apply_eq_zero_iff (laws n) _).mpr (by
      rw [PMF.support_pure, Set.disjoint_singleton_left]; intro hx
      have hbad := (mem_stronglyTypicalSet.mp hx) true
      have hf : empiricalFreq (seq n) true = 1 / (n : ℝ) := by
        rw [empiricalFreq_def, hcnt_true hn1, Nat.cast_one]
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      simp only [p, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero,
        sub_zero, hf, abs_of_nonneg hpos.le] at hbad
      linarith)
  rw [hzero, ENNReal.toReal_zero]

end Witnesses

end InformationTheory
