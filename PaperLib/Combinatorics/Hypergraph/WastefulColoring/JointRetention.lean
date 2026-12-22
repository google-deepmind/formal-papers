module

public import PaperLib.Combinatorics.Hypergraph.WastefulColoring.NibbleMeasure
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Independence.InfinitePi

/-!
# Punctured Surviving Lists, Phantom Factorization, and Multi-Edge Joint Retention

Establishes exact cylinder-probability factorizations and punctured-star witness-tuple bounds for a
single wasteful coloring step on `TauCeti.UniformHypergraph`:

1. **Punctured surviving lists and deterministic comparison**:
   `puncturedVertexRetains`, `puncturedVertexForbid`, `puncturedSurvivingList`, proving exact
   agreement with `survivingList` on uncolored hyperedges and the universal pointwise bound
   `#(puncturedSurvivingList H L ω e) ≤ #(survivingList H L ω e) + 1`.
2. **Phantom coin factorization and punctured marginals**:
   `measureReal_inter_forall_phantom_false`, `measureReal_puncturedVertexRetains`, and
   `one_sub_punctured_mul_phantom_bounds`.
3. **Multi-edge joint retention formulas and intersecting witness-tuple counts**:
   `measureReal_forall_edgeRetains_same_color`,
   `abs_measureReal_forall_edgeRetains_same_color_sub_le`,
   `measureReal_edgeRetains_and_forall_same_color`, and
   `card_not_pairwiseDisjoint_piFinset_le`.

## Main declarations

- `TauCeti.UniformHypergraph.puncturedVertexRetains`,
  `TauCeti.UniformHypergraph.puncturedVertexForbid`,
  `TauCeti.UniformHypergraph.puncturedSurvivingList`,
  `TauCeti.UniformHypergraph.survivingList_eq_puncturedSurvivingList_of_not_colored`,
  `TauCeti.UniformHypergraph.card_puncturedSurvivingList_le_succ`,
  `TauCeti.UniformHypergraph.abs_card_survivingList_sub_punctured_le_one`,
  `TauCeti.UniformHypergraph.nibbleExpError`,
  `TauCeti.UniformHypergraph.nibbleExpError_three_eq`.
- `TauCeti.UniformHypergraph.measureReal_inter_forall_phantom_false`,
  `TauCeti.UniformHypergraph.measureReal_puncturedVertexRetains`,
  `TauCeti.UniformHypergraph.measureReal_forall_edgeRetains_same_color`,
  `TauCeti.UniformHypergraph.abs_measureReal_forall_edgeRetains_same_color_sub_le`,
  `TauCeti.UniformHypergraph.measureReal_edgeRetains_and_forall_same_color`,
  `TauCeti.UniformHypergraph.card_not_pairwiseDisjoint_piFinset_le`.

## References

* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.UniformHypergraph

/-! ### 1. Punctured Surviving Lists and Algebraic Helpers -/

section PuncturedListsAndAlgebra

variable {k : ℕ} {V : Type*}

/-- Vertex `u` witnesses retained color `γ` outside hyperedge `e` if some
`g ∈ (H.colorIncEdges L u γ).erase e` retains `γ`. -/
def puncturedVertexRetains [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (e : Finset V) (u : V) (γ : ℕ) : Prop :=
  ∃ g ∈ (H.colorIncEdges L u γ).erase e, edgeRetains H L ω g γ

/-- Definitional unfolding of `TauCeti.UniformHypergraph.puncturedVertexRetains`. -/
lemma puncturedVertexRetains_def [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (e : Finset V) (u : V) (γ : ℕ) :
    puncturedVertexRetains H L ω e u γ ↔
      ∃ g ∈ (H.colorIncEdges L u γ).erase e, edgeRetains H L ω g γ :=
  Iff.rfl

/-- Punctured vertex-color forbidden predicate outside `e`: either `puncturedVertexRetains` holds
or `phantomCoin ω u γ = true`. -/
def puncturedVertexForbid [DecidableEq V] (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (ω : NibbleConfig H L) (e : Finset V) (u : V) (γ : ℕ) : Prop :=
  puncturedVertexRetains H L ω e u γ ∨ phantomCoin ω u γ = true

/-- Definitional unfolding of `TauCeti.UniformHypergraph.puncturedVertexForbid`. -/
lemma puncturedVertexForbid_def [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (e : Finset V) (u : V) (γ : ℕ) :
    puncturedVertexForbid H L ω e u γ ↔
      puncturedVertexRetains H L ω e u γ ∨ phantomCoin ω u γ = true :=
  Iff.rfl

/-- Punctured surviving color list `{γ ∈ L e | ∀ u ∈ e, ¬ puncturedVertexForbid H L ω e u γ}`. -/
noncomputable def puncturedSurvivingList [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (e : Finset V) : Finset ℕ :=
  @Finset.filter ℕ (fun γ ↦ ∀ u ∈ e, ¬ puncturedVertexForbid H L ω e u γ)
    (Classical.decPred _) (L e)

/-- Membership characterization of `puncturedSurvivingList H L ω e`. -/
@[simp, grind =]
theorem mem_puncturedSurvivingList_iff [DecidableEq V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ω : NibbleConfig H L} {e : Finset V} {γ : ℕ} :
    γ ∈ puncturedSurvivingList H L ω e ↔
      γ ∈ L e ∧ ∀ u ∈ e, ¬ puncturedVertexForbid H L ω e u γ := by
  change γ ∈ @Finset.filter ℕ _ (Classical.decPred _) (L e) ↔ _
  rw [@Finset.mem_filter ℕ _ (Classical.decPred _)]

/-- When `¬ edgeRetains H L ω e γ`, `vertexForbid` and `puncturedVertexForbid` coincide at every
vertex `u`. -/
theorem vertexForbid_iff_punctured_of_not_edgeRetains [DecidableEq V]
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {ω : NibbleConfig H L}
    {e : Finset V} {u : V} {γ : ℕ} (hn : ¬ edgeRetains H L ω e γ) :
    vertexForbid H L ω u γ ↔ puncturedVertexForbid H L ω e u γ := by
  simp only [vertexForbid_def, puncturedVertexForbid_def, vertexRetains_def,
    puncturedVertexRetains_def]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨g, hg, hret⟩
    have hge : g ≠ e := fun hEq ↦ hn (hEq ▸ hret)
    exact ⟨g, mem_erase.mpr ⟨hge, hg⟩, hret⟩
  · rintro ⟨g, hg, hret⟩
    exact ⟨g, (mem_erase.mp hg).2, hret⟩

/-- `survivingList H L ω e` is always a subset of `puncturedSurvivingList H L ω e`. -/
theorem survivingList_subset_puncturedSurvivingList [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (e : Finset V) :
    survivingList H L ω e ⊆ puncturedSurvivingList H L ω e := by
  intro γ hγ
  rcases mem_survivingList_iff.mp hγ with ⟨hγL, hall⟩
  refine mem_puncturedSurvivingList_iff.mpr ⟨hγL, fun u hu hp ↦ hall u hu ?_⟩
  rcases hp with ⟨g, hg, hret⟩ | hph
  · exact Or.inl ⟨g, (mem_erase.mp hg).2, hret⟩
  · exact Or.inr hph

/-- Whenever `e` is not officially colored in `ω`, `survivingList H L ω e =
puncturedSurvivingList H L ω e`. -/
theorem survivingList_eq_puncturedSurvivingList_of_not_colored [DecidableEq V]
    {H : UniformHypergraph k V} {L : Finset V → Finset ℕ} {ω : NibbleConfig H L} {e : Finset V}
    (hn : ¬ edgeOfficiallyColored H L ω e) :
    survivingList H L ω e = puncturedSurvivingList H L ω e := by
  ext γ
  simp only [mem_survivingList_iff, mem_puncturedSurvivingList_iff]
  refine and_congr_right fun hγL ↦ forall₂_congr fun u _ ↦ not_congr ?_
  exact vertexForbid_iff_punctured_of_not_edgeRetains fun hret ↦ hn ⟨γ, hγL, hret⟩

/-- Pointwise at-most-one-color discrepancy: for every configuration `ω` and hyperedge `e`,
`#(puncturedSurvivingList H L ω e) ≤ #(survivingList H L ω e) + 1`. -/
theorem card_puncturedSurvivingList_le_succ [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (e : Finset V) :
    #(puncturedSurvivingList H L ω e) ≤ #(survivingList H L ω e) + 1 := by
  have hsub := survivingList_subset_puncturedSurvivingList H L ω e
  have hsdiff_le : #(puncturedSurvivingList H L ω e \ survivingList H L ω e) ≤ 1 := by
    refine Finset.card_le_one.mpr fun γ₁ h₁ γ₂ h₂ ↦ ?_
    have hret_of : ∀ {γ : ℕ},
        γ ∈ puncturedSurvivingList H L ω e \ survivingList H L ω e → edgeRetains H L ω e γ := by
      intro γ hmem
      rcases mem_sdiff.mp hmem with ⟨hp, hs⟩
      rcases mem_puncturedSurvivingList_iff.mp hp with ⟨hγL, hall_p⟩
      by_contra hn_ret
      apply hs
      refine mem_survivingList_iff.mpr ⟨hγL, fun u hu hforb ↦ hall_p u hu ?_⟩
      exact (vertexForbid_iff_punctured_of_not_edgeRetains hn_ret).mp hforb
    exact edgeRetains_unique_color (hret_of h₁) (hret_of h₂)
  have hadd := card_sdiff_add_card_eq_card hsub
  omega

/-- Real-valued `≤ 1` discrepancy between `#(survivingList H L ω e)` and
`#(puncturedSurvivingList H L ω e)`. -/
theorem abs_card_survivingList_sub_punctured_le_one [DecidableEq V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (ω : NibbleConfig H L) (e : Finset V) :
    |(#(survivingList H L ω e) : ℝ) - (#(puncturedSurvivingList H L ω e) : ℝ)| ≤ 1 := by
  have h1 : #(survivingList H L ω e) ≤ #(puncturedSurvivingList H L ω e) :=
    card_le_card (survivingList_subset_puncturedSurvivingList H L ω e)
  have h2 := card_puncturedSurvivingList_le_succ H L ω e
  have h1R : (#(survivingList H L ω e) : ℝ) ≤ (#(puncturedSurvivingList H L ω e) : ℝ) := by
    exact_mod_cast h1
  have h2R : (#(puncturedSurvivingList H L ω e) : ℝ) ≤ (#(survivingList H L ω e) : ℝ) + 1 := by
    exact_mod_cast h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Explicit `k`-dependent additive error bound `20 * 2 ^ k * (k + 1) ^ 4` for single-step
wasteful coloring expectations. -/
def nibbleExpError (k : ℕ) : ℝ :=
  20 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.nibbleExpError`. -/
lemma nibbleExpError_def (k : ℕ) :
    nibbleExpError k = 20 * (2 ^ k : ℝ) * ((k + 1 : ℝ) ^ 4) :=
  rfl

/-- Concrete evaluation `nibbleExpError 3 = 40960`. -/
theorem nibbleExpError_three_eq : nibbleExpError 3 = 40960 := by
  rw [nibbleExpError_def]
  norm_num

/-- `nibbleExpError k` is strictly positive for all `k`. -/
theorem nibbleExpError_pos (k : ℕ) : 0 < nibbleExpError k := by
  rw [nibbleExpError_def]
  positivity

lemma prod_one_sub_eq_sum_powerset {α : Type*} (U : Finset α)
    (x : α → ℝ) :
    ∏ u ∈ U, (1 - x u) = ∑ S ∈ U.powerset, (-1 : ℝ) ^ #S * ∏ u ∈ S, x u := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a T haT ih =>
    rw [prod_insert haT, ih, powerset_insert]
    have hdisj : Disjoint T.powerset (T.powerset.image (insert a)) := by
      rw [disjoint_left]
      intro S hS₁ hS₂
      rcases mem_image.mp hS₂ with ⟨R, _, rfl⟩
      exact haT (mem_powerset.mp hS₁ (mem_insert_self a R))
    have hinj : Set.InjOn (insert a) (T.powerset : Set (Finset α)) := by
      intro R₁ hR₁ R₂ hR₂ hEq
      have ha₁ : a ∉ R₁ := fun ha ↦ haT (mem_powerset.mp (mem_coe.mp hR₁) ha)
      have ha₂ : a ∉ R₂ := fun ha ↦ haT (mem_powerset.mp (mem_coe.mp hR₂) ha)
      have her := congrArg (fun S : Finset α ↦ S.erase a) hEq
      simpa only [erase_insert ha₁, erase_insert ha₂] using her
    rw [sum_union hdisj, sum_image hinj]
    have himg : ∑ R ∈ T.powerset, (-1 : ℝ) ^ #(insert a R) * ∏ u ∈ insert a R, x u =
        -(x a) * ∑ R ∈ T.powerset, (-1 : ℝ) ^ #R * ∏ u ∈ R, x u := by
      rw [mul_sum]
      refine sum_congr rfl fun R hR ↦ ?_
      have haR : a ∉ R := fun ha ↦ haT (mem_powerset.mp hR ha)
      rw [card_insert_of_notMem haR, prod_insert haR, pow_succ]
      ring
    rw [himg]
    ring

private lemma one_sub_mul_pow_le {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := by linarith
    calc 1 - ((m : ℝ) + 1) * x
        ≤ 1 - ((m : ℝ) + 1) * x + (m : ℝ) * x ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x))
      _ = (1 - (m : ℝ) * x) * (1 - x) := by ring
      _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih h1x

lemma pow_inv_sub_one_le {q : ℝ} {m : ℕ} (hq0 : 0 ≤ q) (hmq : (m : ℝ) * q ≤ 1 / 2) :
    ((1 - q) ^ m)⁻¹ - 1 ≤ 2 * (m : ℝ) * q := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hq_le : q ≤ 1 := by nlinarith
  have hpow_ge : 1 - (m : ℝ) * q ≤ (1 - q) ^ m := one_sub_mul_pow_le hq_le m
  have hhalf : (1 / 2 : ℝ) ≤ (1 - q) ^ m := by linarith
  have hpos : 0 < (1 - q) ^ m := by linarith
  have hident : ((1 - q) ^ m)⁻¹ - 1 = (1 - (1 - q) ^ m) / (1 - q) ^ m := by
    field_simp [hpos.ne']
  rw [hident, div_le_iff₀ hpos]
  have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * (m : ℝ) * q by positivity)
  linarith

lemma one_sub_pow_ratio_two_ge {q : ℝ} (b : ℕ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    1 - 4 * (b : ℝ) * q ^ 2 ≤ ((1 - 2 * q) / (1 - q) ^ 2) ^ b := by
  have h1q : 1 / 2 ≤ 1 - q := by linarith
  have hsq_ge : 1 / 4 ≤ (1 - q) ^ 2 := by nlinarith
  have hsq_pos : 0 < (1 - q) ^ 2 := by positivity
  set x : ℝ := q ^ 2 / (1 - q) ^ 2
  have hx0 : 0 ≤ x := div_nonneg (sq_nonneg q) hsq_pos.le
  have hx_le : x ≤ 4 * q ^ 2 := by
    dsimp only [x]
    rw [div_le_iff₀ hsq_pos]
    nlinarith [sq_nonneg q]
  have hx1 : x ≤ 1 := by nlinarith
  have hident : (1 - 2 * q) / (1 - q) ^ 2 = 1 - x := by
    dsimp only [x]
    field_simp [hsq_pos.ne']
    ring
  rw [hident]
  calc 1 - 4 * (b : ℝ) * q ^ 2
      ≤ 1 - (b : ℝ) * x := by
        have hmul := mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg b)
        linarith
    _ ≤ (1 - x) ^ b := one_sub_mul_pow_le hx1 b

lemma pow_add_sub_pow_le {a ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    (a + ε) ^ n - a ^ n ≤ (n : ℝ) * (2 ^ n : ℝ) * ε := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Nat.cast_add, Nat.cast_one]
    have ha_pow : a ^ m ≤ 1 := pow_le_one₀ ha0 ha1
    have hae_le : a + ε ≤ 2 := by linarith
    have hdiff_nn : 0 ≤ (a + ε) ^ m - a ^ m :=
      sub_nonneg.mpr (pow_le_pow_left₀ ha0 (by linarith) m)
    have h2_ge : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
    calc (a + ε) ^ m * (a + ε) - a ^ m * a
        = (a + ε) * ((a + ε) ^ m - a ^ m) + a ^ m * ε := by ring
      _ ≤ 2 * ((m : ℝ) * (2 ^ m : ℝ) * ε) + 1 * ε :=
          add_le_add (mul_le_mul hae_le ih hdiff_nn (by norm_num))
            (mul_le_mul_of_nonneg_right ha_pow hε0)
      _ = ((m : ℝ) * (2 ^ (m + 1) : ℝ) + 1) * ε := by
          rw [pow_succ]
          ring
      _ ≤ (((m : ℝ) + 1) * (2 ^ (m + 1) : ℝ)) * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε0
          linarith

lemma integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  have h : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      obtain ⟨hint, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have ha := hf a (Finset.mem_insert_self a t)
      simp_rw [Finset.sum_insert hat]
      exact ⟨ha.add hint, (integral_add ha hint).trans (by rw [heq])⟩
  exact h.2

lemma integral_card_filter_eq_sum_measureReal {Ω α : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Finset α) (p : Ω → α → Prop) :
    ∫ ω, (#(@Finset.filter α (p ω) (Classical.decPred _) A) : ℝ) ∂P =
      ∑ x ∈ A, P.real {ω | p ω x} := by
  have hpt : ∀ ω : Ω, (#(@Finset.filter α (p ω) (Classical.decPred _) A) : ℝ) =
      ∑ x ∈ A, ({ω' : Ω | p ω' x} : Set Ω).indicator (1 : Ω → ℝ) ω := by
    intro ω
    rw [@Finset.card_filter α _ (Classical.decPred _) A, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : p ω x
    · have hmem : ω ∈ ({ω' : Ω | p ω' x} : Set Ω) := hx
      rw [@ite_eq_left_iff _ (p ω x) (Classical.dec (p ω x)) _ _ |>.mpr fun h ↦ (h hx).elim,
        Set.indicator_of_mem hmem]
      simp
    · have hnmem : ω ∉ ({ω' : Ω | p ω' x} : Set Ω) := hx
      rw [@ite_eq_right_iff _ (p ω x) (Classical.dec (p ω x)) _ _ |>.mpr fun h ↦ (hx h).elim,
        Set.indicator_of_notMem hnmem]
      simp
  simp_rw [hpt]
  refine (integral_finset_sum A fun x _ ↦ ?_).trans ?_
  · exact (integrable_const (1 : ℝ)).indicator (Set.to_countable _).measurableSet
  · exact Finset.sum_congr rfl fun x _ ↦
      integral_indicator_one (Set.to_countable _).measurableSet

end PuncturedListsAndAlgebra

/-! ### 2. Phantom Coin Factorization and Punctured Marginals -/

section PhantomFactorization

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Any event `A_ret` depending only on non-phantom coordinates is independent of all phantom coins
`(u, γ)` over `u ∈ U`. -/
theorem measureReal_inter_forall_phantom_false [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ}
    {A_ret : Set (NibbleConfig H L)}
    (hA_ret : ∀ ⦃ω₁ ω₂ : NibbleConfig H L⦄,
      (∀ c : NibbleCoord H L, isNonPhantomCoord c = true → ω₁ c = ω₂ c) →
        (ω₁ ∈ A_ret ↔ ω₂ ∈ A_ret))
    (U : Finset V) {γ : ℕ} (hγ : γ ∈ nibblePalette H L) :
    (nibbleMeasure H L ℓ D θ).real
        (A_ret ∩ {ω | ∀ u ∈ U, phantomCoin ω u γ = false}) =
      (nibbleMeasure H L ℓ D θ).real A_ret *
        ∏ u ∈ U, (nibbleCoordMeasure H L ℓ D θ (Sum.inr (Sum.inr (u, ⟨γ, hγ⟩)))).real
          {z : NibbleVal H L | z ≠ nibbleValTrue} := by
  let P := nibbleMeasure H L ℓ D θ
  let S_ret : Finset (NibbleCoord H L) := univ.filter fun c ↦ isNonPhantomCoord c = true
  let phEmb : V ↪ NibbleCoord H L :=
    ⟨fun u ↦ Sum.inr (Sum.inr (u, ⟨γ, hγ⟩)),
      fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1⟩
  let S_ph : Finset (NibbleCoord H L) := U.map phEmb
  have hdisj_fin : Disjoint S_ret S_ph := by
    rw [Finset.disjoint_left]
    intro c hc_ret hc_ph
    rcases mem_map.mp hc_ph with ⟨u, _, rfl⟩
    have htrue : isNonPhantomCoord (phEmb u) = true := (mem_filter.mp hc_ret).2
    exact Bool.false_ne_true htrue
  have hdisj : Disjoint (S_ret : Set (NibbleCoord H L)) (S_ph : Set (NibbleCoord H L)) :=
    Finset.disjoint_coe.mpr hdisj_fin
  let A_ph : Set (NibbleConfig H L) := {ω | ∀ u ∈ U, phantomCoin ω u γ = false}
  have hi : iIndepFun (fun c (ω : NibbleConfig H L) ↦ ω c) P := by
    dsimp only [P]
    rw [nibbleMeasure_def, ← Measure.infinitePi_eq_pi]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hsupp_ret : MeasurableSet[TauCeti.Probability.blockSigma
      (fun c (ω : NibbleConfig H L) ↦ ω c) (S_ret : Set (NibbleCoord H L))] A_ret :=
    measurableSet_blockSigma_of_eq_on_finset fun ω₁ ω₂ hEq ↦
      hA_ret fun c hc ↦ hEq c (mem_filter.mpr ⟨mem_univ c, hc⟩)
  have hsupp_ph : MeasurableSet[TauCeti.Probability.blockSigma
      (fun c (ω : NibbleConfig H L) ↦ ω c) (S_ph : Set (NibbleCoord H L))] A_ph := by
    refine measurableSet_blockSigma_of_eq_on_finset fun ω₁ ω₂ hEq ↦ ?_
    simp only [A_ph, Set.mem_ofPred_eq]
    refine forall₂_congr fun u hu ↦ ?_
    have hc := hEq (phEmb u) (mem_map.mpr ⟨u, hu, rfl⟩)
    change ω₁ (Sum.inr (Sum.inr (u, ⟨γ, hγ⟩))) = ω₂ (Sum.inr (Sum.inr (u, ⟨γ, hγ⟩))) at hc
    simp only [phantomCoin_of_mem _ u hγ, hc]
  have hind := (TauCeti.Probability.indep_blockSigma_of_disjoint hi
    (fun c ↦ measurable_pi_apply c) hdisj).indepSet_of_measurableSet hsupp_ret hsupp_ph
  change P.real (A_ret ∩ A_ph) = P.real A_ret * _
  rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]
  congr 1
  have hA_ph_cyl : A_ph =
      {ω : NibbleConfig H L | ∀ c ∈ S_ph, ω c ∈ {z : NibbleVal H L | z ≠ nibbleValTrue}} := by
    ext ω
    simp only [A_ph, S_ph, Set.mem_ofPred_eq, mem_map]
    constructor
    · rintro hall c ⟨u, hu, rfl⟩
      have hpu : ¬ ω (Sum.inr (Sum.inr (u, ⟨γ, hγ⟩))) = nibbleValTrue := by
        simpa [phantomCoin_of_mem ω u hγ] using hall u hu
      exact hpu
    · intro hall u hu
      have hpu : ¬ ω (Sum.inr (Sum.inr (u, ⟨γ, hγ⟩))) = nibbleValTrue :=
        hall (phEmb u) ⟨u, hu, rfl⟩
      simpa [phantomCoin_of_mem ω u hγ] using hpu
  dsimp only [P]
  rw [nibbleMeasure_def, hA_ph_cyl,
    measureReal_pi_biInter_eval (nibbleCoordMeasure H L ℓ D θ) S_ph _
      (fun _ _ ↦ (Set.to_countable _).measurableSet),
    Finset.prod_map]
  rfl

lemma eq_tentative_and_retCoin_of_nonPhantom {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ω₁ ω₂ : NibbleConfig H L}
    (hEq : ∀ c : NibbleCoord H L, isNonPhantomCoord c = true → ω₁ c = ω₂ c) :
    (∀ f : Finset V, tentativeChoice ω₁ f = tentativeChoice ω₂ f) ∧
      (∀ (f : Finset V) (δ : ℕ), retCoin ω₁ f δ = retCoin ω₂ f δ) := by
  refine ⟨fun f ↦ ?_, fun f δ ↦ ?_⟩
  · by_cases hf : f ∈ H.edges
    · simp [tentativeChoice_of_mem _ hf, hEq (Sum.inl ⟨f, hf⟩) rfl]
    · simp [tentativeChoice_of_notMem _ hf]
  · by_cases hf : f ∈ H.edges ∧ δ ∈ nibblePalette H L
    · simp [retCoin_of_mem _ hf.1 hf.2,
        hEq (Sum.inr (Sum.inl (⟨f, hf.1⟩, ⟨δ, hf.2⟩))) rfl]
    · rw [retCoin_def, retCoin_def, dite_eq_right_iff.mpr fun h ↦ (hf h).elim,
        dite_eq_right_iff.mpr fun h ↦ (hf h).elim]

/-- Exact marginal probability of `puncturedVertexRetains H L ω e u γ` when `e ∈ H.edges`,
`u ∈ e`, and `γ ∈ L e`. -/
theorem measureReal_puncturedVertexRetains [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ) (hL : ∀ f ∈ H.edges, #(L f) = ℓ)
    (hD : ∀ v : V, ∀ δ : ℕ, H.colorDegree L v δ ≤ D) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {e : Finset V} {u : V} {γ : ℕ} (he : e ∈ H.edges) (hu : u ∈ e) (hγ : γ ∈ L e) :
    (nibbleMeasure H L ℓ D θ).real {ω | puncturedVertexRetains H L ω e u γ} =
      ((H.colorDegree L u γ - 1 : ℕ) : ℝ) * nibbleRetentionProb k ℓ D θ := by
  let F' := (H.colorIncEdges L u γ).erase e
  have hunion : {ω : NibbleConfig H L | puncturedVertexRetains H L ω e u γ} =
      ⋃ g ∈ F', {ω | edgeRetains H L ω g γ} := by
    ext ω
    simp [puncturedVertexRetains_def, F']
  have hpd : (F' : Set (Finset V)).PairwiseDisjoint
      (fun g ↦ ({ω : NibbleConfig H L | edgeRetains H L ω g γ} : Set (NibbleConfig H L))) := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint {ω : NibbleConfig H L | edgeRetains H L ω g₁ γ}
      {ω : NibbleConfig H L | edgeRetains H L ω g₂ γ}
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    have hu₁ : u ∈ g₁ := (mem_colorIncEdges_iff.mp (mem_erase.mp (mem_coe.mp hg₁)).2).2.1
    have hu₂ : u ∈ g₂ := (mem_colorIncEdges_iff.mp (mem_erase.mp (mem_coe.mp hg₂)).2).2.1
    exact not_edgeRetains_of_not_disjoint hne (not_disjoint_iff.mpr ⟨u, hu₁, hu₂⟩) h₁ h₂
  rw [hunion, measureReal_biUnion_finset hpd (fun _ _ ↦ (Set.to_countable _).measurableSet)]
  have heach : ∀ g ∈ F',
      (nibbleMeasure H L ℓ D θ).real {ω | edgeRetains H L ω g γ} =
        nibbleRetentionProb k ℓ D θ := by
    intro g hg
    rcases mem_colorIncEdges_iff.mp (mem_erase.mp hg).2 with ⟨hgH, _, hγg⟩
    exact measureReal_edgeRetains hℓ hL hD hθ0 hθ1 hgH hγg
  have he_mem : e ∈ H.colorIncEdges L u γ := mem_colorIncEdges_iff.mpr ⟨he, hu, hγ⟩
  rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
  dsimp only [F']
  rw [card_erase_of_mem he_mem, ← colorDegree_def]

lemma one_sub_punctured_mul_phantom_bounds {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hℓ : 1 ≤ ℓ)
    (hD : ∀ v : V, ∀ δ : ℕ, H.colorDegree L v δ ≤ D) (hDℓ : D ≤ ℓ)
    (hθ0 : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2)
    {e : Finset V} {u : V} {γ : ℕ} (he : e ∈ H.edges) (hu : u ∈ e) (hγ : γ ∈ L e) :
    let hγP : γ ∈ nibblePalette H L := subset_nibblePalette_of_mem he hγ
    let r' : ℝ := ((H.colorDegree L u γ - 1 : ℕ) : ℝ) * nibbleRetentionProb k ℓ D θ
    let p_ph : ℝ := (nibbleCoordMeasure H L ℓ D θ (Sum.inr (Sum.inr (u, ⟨γ, hγP⟩)))).real
      {z : NibbleVal H L | z ≠ nibbleValTrue}
    0 ≤ p_ph ∧ p_ph ≤ 1 ∧
      1 - nibbleForbidProb k ℓ D θ ≤ (1 - r') * p_ph ∧
      (1 - r') * p_ph ≤ (1 - nibbleForbidProb k ℓ D θ) + 2 * (θ / (ℓ : ℝ)) := by
  intro hγP r' p_ph
  have hθ1 : θ < 1 := by linarith
  have hprob_bds := nibbleProb_bounds (k := k) hℓ hDℓ hθ0 hθ1.le
  have hp_ph0 : 0 ≤ p_ph := measureReal_nonneg
  have hp_ph1 : p_ph ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have he_mem : e ∈ H.colorIncEdges L u γ := mem_colorIncEdges_iff.mpr ⟨he, hu, hγ⟩
  have hd_pos : 1 ≤ H.colorDegree L u γ := card_pos.mpr ⟨e, he_mem⟩
  set r : ℝ := (H.colorDegree L u γ : ℝ) * nibbleRetentionProb k ℓ D θ
  have hr_eq : r = r' + nibbleRetentionProb k ℓ D θ := by
    dsimp only [r, r']
    rw [Nat.cast_sub hd_pos, Nat.cast_one]
    ring
  have hr_le_forb : r ≤ nibbleForbidProb k ℓ D θ := by
    rw [nibbleForbidProb_def]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD u γ) hprob_bds.1
  have hr_half : r ≤ 1 / 2 :=
    hr_le_forb.trans (hprob_bds.2.2.2.1.trans (hprob_bds.2.2.2.2.trans hθ_half))
  have h1r_ge : 1 / 2 ≤ 1 - r := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hp_ph_eq : p_ph = (1 - nibbleForbidProb k ℓ D θ) / (1 - r) := by
    dsimp only [p_ph]
    rw [nibbleCoordMeasure_real_phantom_false hℓ hD hDℓ hθ0 hθ1 u ⟨γ, hγP⟩]
    change 1 - (nibbleForbidProb k ℓ D θ - r) / (1 - r) =
      (1 - nibbleForbidProb k ℓ D θ) / (1 - r)
    field_simp [h1r_pos.ne']
    ring
  have hprod_eq : (1 - r') * p_ph =
      (1 - nibbleForbidProb k ℓ D θ) +
        nibbleRetentionProb k ℓ D θ * (1 - nibbleForbidProb k ℓ D θ) / (1 - r) := by
    rw [hp_ph_eq, show 1 - r' = (1 - r) + nibbleRetentionProb k ℓ D θ by linarith [hr_eq]]
    field_simp [h1r_pos.ne']
  have h1f_nn : 0 ≤ 1 - nibbleForbidProb k ℓ D θ := by
    linarith [hprob_bds.2.2.2.1, hprob_bds.2.2.2.2, hθ_half]
  have h1f_le1 : 1 - nibbleForbidProb k ℓ D θ ≤ 1 := by linarith [hprob_bds.2.2.1]
  have hextra_nn :
      0 ≤ nibbleRetentionProb k ℓ D θ * (1 - nibbleForbidProb k ℓ D θ) / (1 - r) :=
    div_nonneg (mul_nonneg hprob_bds.1 h1f_nn) h1r_pos.le
  have hextra_le :
      nibbleRetentionProb k ℓ D θ * (1 - nibbleForbidProb k ℓ D θ) / (1 - r) ≤
        2 * (θ / (ℓ : ℝ)) := by
    rw [div_le_iff₀ h1r_pos]
    have hmul1 : nibbleRetentionProb k ℓ D θ * (1 - nibbleForbidProb k ℓ D θ) ≤ θ / (ℓ : ℝ) :=
      (mul_le_of_le_one_right hprob_bds.1 h1f_le1).trans hprob_bds.2.1
    have hdiv_nn : 0 ≤ θ / (ℓ : ℝ) := div_nonneg hθ0 (Nat.cast_nonneg ℓ)
    nlinarith
  exact ⟨hp_ph0, hp_ph1, by linarith [hprod_eq, hextra_nn], by linarith [hprod_eq, hextra_le]⟩

end PhantomFactorization

/-! ### 3. Multi-Edge Joint Retention Formulas and Tuple Correlation Bounds -/

section JointRetentionAndTuples

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Exact joint retention probability for a family `(g u, γ)` (`u ∈ S`) of pairwise-disjoint
hyperedges retaining the same color `γ`. -/
theorem measureReal_forall_edgeRetains_same_color [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hL : ∀ f ∈ H.edges, #(L f) = ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (S : Finset V) (g : V → Finset V) (γ : ℕ)
    (hg_mem : ∀ u ∈ S, g u ∈ H.edges ∧ γ ∈ L (g u))
    (hg_disj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ → Disjoint (g u₁) (g u₂)) :
    (nibbleMeasure H L ℓ D θ).real {ω | ∀ u ∈ S, edgeRetains H L ω (g u) γ} =
      (θ / (ℓ : ℝ)) ^ #S *
        (∏ u ∈ S, (1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L (g u) γ))) *
        (1 - θ / (ℓ : ℝ)) ^ #(S.biUnion fun u ↦ H.colorConflictNeighbors L (g u) γ) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀S⟩
  · simp
  have hγP : γ ∈ nibblePalette H L :=
    subset_nibblePalette_of_mem (hg_mem u₀ hu₀S).1 (hg_mem u₀ hu₀S).2
  have hg_inj : Set.InjOn g (S : Set V) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    by_contra hne
    have hdisj := hg_disj u₁ (mem_coe.mp hu₁) u₂ (mem_coe.mp hu₂) hne
    obtain ⟨x, hx⟩ := card_pos.mp
      ((H.edge_card (g u₁) (hg_mem u₁ (mem_coe.mp hu₁)).1).symm ▸ hk)
    exact disjoint_left.mp hdisj hx (hEq ▸ hx)
  let E_self : Finset (Finset V) := S.image g
  let U_ext : Finset (Finset V) := S.biUnion fun u ↦ H.colorConflictNeighbors L (g u) γ
  have hdisj_self_ext : Disjoint E_self U_ext := by
    rw [Finset.disjoint_left]
    intro h hh_self hh_ext
    rcases mem_image.mp hh_self with ⟨u₁, hu₁, rfl⟩
    rcases mem_biUnion.mp hh_ext with ⟨u₂, hu₂, hnbr⟩
    rcases mem_colorConflictNeighbors_iff.mp hnbr with ⟨_, hne_g, hnd, _⟩
    have hne_u : u₁ ≠ u₂ := fun hEq ↦ hne_g (congrArg g hEq)
    exact hnd (hg_disj u₂ hu₂ u₁ hu₁ hne_u.symm)
  let C_ret : Finset (NibbleCoord H L) :=
    S.attach.image fun u ↦ Sum.inr (Sum.inl (⟨g u.val, (hg_mem u.val u.property).1⟩, ⟨γ, hγP⟩))
  let C_self : Finset (NibbleCoord H L) :=
    S.attach.image fun u ↦ Sum.inl ⟨g u.val, (hg_mem u.val u.property).1⟩
  let C_ext : Finset (NibbleCoord H L) :=
    (H.edges.attach.filter fun h ↦ h.val ∈ U_ext).map ⟨Sum.inl, Sum.inl_injective⟩
  have hdisj_cs_ce : Disjoint C_self C_ext := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases mem_image.mp hc₁ with ⟨u, _, rfl⟩
    rcases mem_map.mp hc₂ with ⟨h, hh_f, hEq⟩
    have hh_eq : h.val = g u.val := congrArg Subtype.val (Sum.inl.inj hEq)
    exact Finset.disjoint_left.mp hdisj_self_ext (mem_image_of_mem g u.property)
      (hh_eq ▸ (mem_filter.mp hh_f).2)
  have hdisj_cr_rest : Disjoint C_ret (C_self ∪ C_ext) := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases mem_image.mp hc₁ with ⟨u, _, rfl⟩
    rcases mem_union.mp hc₂ with hc_s | hc_e
    · rcases mem_image.mp hc_s with ⟨u', _, hEq⟩
      exact nomatch hEq
    · rcases mem_map.mp hc_e with ⟨h, _, hEq⟩
      exact nomatch hEq
  let T : Finset (NibbleCoord H L) := C_ret ∪ (C_self ∪ C_ext)
  let s : NibbleCoord H L → Set (NibbleVal H L) := fun c ↦
    if c ∈ C_ret then {nibbleValTrue}
    else if c ∈ C_self then {z | nibbleDecodeColor z = some γ}
    else {z | nibbleDecodeColor z ≠ some γ}
  have hevent : {ω : NibbleConfig H L | ∀ u ∈ S, edgeRetains H L ω (g u) γ} =
      {ω | ∀ c ∈ T, ω c ∈ s c} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hall c hcT
      rcases mem_union.mp hcT with hc_r | hc_se
      · rw [show s c = {nibbleValTrue} by
          dsimp only [s]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hc_r).elim]]
        rcases mem_image.mp hc_r with ⟨u, _, rfl⟩
        have hret := (hall u.val u.property).2.2.2.1
        simpa [retCoin_of_mem ω (hg_mem u.val u.property).1 hγP] using hret
      · have hnc_r : c ∉ C_ret := Finset.disjoint_right.mp hdisj_cr_rest hc_se
        rcases mem_union.mp hc_se with hc_s | hc_e
        · rw [show s c = {z | nibbleDecodeColor z = some γ} by
            dsimp only [s]
            rw [ite_eq_right_iff.mpr fun h ↦ (hnc_r h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hc_s).elim]]
          rcases mem_image.mp hc_s with ⟨u, _, rfl⟩
          have htent := (hall u.val u.property).2.2.1
          simpa [tentativeChoice_of_mem ω (hg_mem u.val u.property).1] using htent
        · have hnc_s : c ∉ C_self := Finset.disjoint_right.mp hdisj_cs_ce hc_e
          rw [show s c = {z | nibbleDecodeColor z ≠ some γ} by
            dsimp only [s]
            rw [ite_eq_right_iff.mpr fun h ↦ (hnc_r h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hnc_s h).elim]]
          rcases mem_map.mp hc_e with ⟨h, hh_f, rfl⟩
          rcases mem_biUnion.mp (mem_filter.mp hh_f).2 with ⟨u, huS, hnbr⟩
          have hne_tent := (hall u huS).2.2.2.2 h.val hnbr
          simpa [tentativeChoice_of_mem ω h.property] using hne_tent
    · intro hall u huS
      refine ⟨(hg_mem u huS).1, (hg_mem u huS).2, ?_, ?_, ?_⟩
      · let c₀ : NibbleCoord H L := Sum.inl ⟨g u, (hg_mem u huS).1⟩
        have hc₀_s : c₀ ∈ C_self := mem_image.mpr ⟨⟨u, huS⟩, mem_attach _ _, rfl⟩
        have hnc_r : c₀ ∉ C_ret := Finset.disjoint_right.mp hdisj_cr_rest (mem_union_left _ hc₀_s)
        have hs₀ := hall c₀ (mem_union_right _ (mem_union_left _ hc₀_s))
        rw [show s c₀ = {z | nibbleDecodeColor z = some γ} by
          dsimp only [s]
          rw [ite_eq_right_iff.mpr fun h ↦ (hnc_r h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hc₀_s).elim]] at hs₀
        simpa [c₀, tentativeChoice_of_mem ω (hg_mem u huS).1] using hs₀
      · let c₀ : NibbleCoord H L :=
          Sum.inr (Sum.inl (⟨g u, (hg_mem u huS).1⟩, ⟨γ, hγP⟩))
        have hc₀_r : c₀ ∈ C_ret := mem_image.mpr ⟨⟨u, huS⟩, mem_attach _ _, rfl⟩
        have hs₀ := hall c₀ (mem_union_left _ hc₀_r)
        rw [show s c₀ = {nibbleValTrue} by
          dsimp only [s]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hc₀_r).elim]] at hs₀
        simpa [c₀, retCoin_of_mem ω (hg_mem u huS).1 hγP] using hs₀
      · intro h hnbr
        have hhH : h ∈ H.edges := (mem_colorConflictNeighbors_iff.mp hnbr).1
        have hhU : h ∈ U_ext := mem_biUnion.mpr ⟨u, huS, hnbr⟩
        let c₀ : NibbleCoord H L := Sum.inl ⟨h, hhH⟩
        have hc₀_e : c₀ ∈ C_ext :=
          mem_map.mpr ⟨⟨h, hhH⟩, mem_filter.mpr ⟨mem_attach _ _, hhU⟩, rfl⟩
        have hnc_r : c₀ ∉ C_ret := Finset.disjoint_right.mp hdisj_cr_rest (mem_union_right _ hc₀_e)
        have hnc_s : c₀ ∉ C_self := Finset.disjoint_right.mp hdisj_cs_ce hc₀_e
        have hs₀ := hall c₀ (mem_union_right _ (mem_union_right _ hc₀_e))
        rw [show s c₀ = {z | nibbleDecodeColor z ≠ some γ} by
          dsimp only [s]
          rw [ite_eq_right_iff.mpr fun h ↦ (hnc_r h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hnc_s h).elim]] at hs₀
        simpa [c₀, tentativeChoice_of_mem ω hhH] using hs₀
  rw [nibbleMeasure_def, hevent,
    measureReal_pi_biInter_eval (nibbleCoordMeasure H L ℓ D θ) T s
      (fun _ _ ↦ (Set.to_countable _).measurableSet),
    Finset.prod_union hdisj_cr_rest, Finset.prod_union hdisj_cs_ce]
  have hp_ret : ∏ c ∈ C_ret, (nibbleCoordMeasure H L ℓ D θ c).real (s c) =
      ∏ u ∈ S, (1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L (g u) γ)) := by
    have hinj_r : Set.InjOn
        (fun u : ↥S ↦
          (Sum.inr (Sum.inl (⟨g u.val, (hg_mem u.val u.property).1⟩, ⟨γ, hγP⟩)) : NibbleCoord H L))
        (S.attach : Set ↥S) := by
      intro u₁ _ u₂ _ hEq
      have hge : g u₁.val = g u₂.val :=
        congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).1
      exact Subtype.ext (hg_inj (mem_coe.mpr u₁.property) (mem_coe.mpr u₂.property) hge)
    dsimp only [C_ret]
    rw [Finset.prod_image hinj_r, ← Finset.prod_attach S]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hc_mem : (Sum.inr (Sum.inl (⟨g u.val, (hg_mem u.val u.property).1⟩, ⟨γ, hγP⟩)) :
        NibbleCoord H L) ∈ C_ret := mem_image_of_mem _ (mem_attach _ u)
    rw [show s (Sum.inr (Sum.inl (⟨g u.val, (hg_mem u.val u.property).1⟩, ⟨γ, hγP⟩))) =
        {nibbleValTrue} by
      dsimp only [s]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hc_mem).elim]]
    exact nibbleCoordMeasure_real_ret_true hℓ hθ0 hθ1 (⟨g u.val,
        (hg_mem u.val u.property).1⟩, ⟨γ, hγP⟩)
  have hp_self : ∏ c ∈ C_self, (nibbleCoordMeasure H L ℓ D θ c).real (s c) =
      (θ / (ℓ : ℝ)) ^ #S := by
    have hinj_s : Set.InjOn
        (fun u : ↥S ↦ (Sum.inl ⟨g u.val, (hg_mem u.val u.property).1⟩ : NibbleCoord H L))
        (S.attach : Set ↥S) := by
      intro u₁ _ u₂ _ hEq
      have hge : g u₁.val = g u₂.val := congrArg Subtype.val (Sum.inl.inj hEq)
      exact Subtype.ext (hg_inj (mem_coe.mpr u₁.property) (mem_coe.mpr u₂.property) hge)
    dsimp only [C_self]
    rw [Finset.prod_image hinj_s]
    have heach : ∀ u ∈ S.attach,
        (nibbleCoordMeasure H L ℓ D θ (Sum.inl ⟨g u.val, (hg_mem u.val u.property).1⟩)).real
          (s (Sum.inl ⟨g u.val, (hg_mem u.val u.property).1⟩)) = θ / (ℓ : ℝ) := by
      intro u _
      have hc_s : (Sum.inl ⟨g u.val, (hg_mem u.val u.property).1⟩ : NibbleCoord H L) ∈ C_self :=
        mem_image_of_mem _ (mem_attach _ u)
      have hnc_r : (Sum.inl ⟨g u.val, (hg_mem u.val u.property).1⟩ : NibbleCoord H L) ∉ C_ret :=
        Finset.disjoint_right.mp hdisj_cr_rest (mem_union_left _ hc_s)
      rw [show s (Sum.inl ⟨g u.val, (hg_mem u.val u.property).1⟩) = {z | nibbleDecodeColor z =
          some γ} by
        dsimp only [s]
        rw [ite_eq_right_iff.mpr fun h ↦ (hnc_r h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hc_s).elim]]
      exact nibbleCoordMeasure_real_choice_some hℓ hθ0 hθ1
        (hL (g u.val) (hg_mem u.val u.property).1) (hg_mem u.val u.property).2
    rw [Finset.prod_congr rfl heach, Finset.prod_const, card_attach]
  have hp_ext : ∏ c ∈ C_ext, (nibbleCoordMeasure H L ℓ D θ c).real (s c) =
      (1 - θ / (ℓ : ℝ)) ^ #U_ext := by
    have heach : ∀ c ∈ C_ext,
        (nibbleCoordMeasure H L ℓ D θ c).real (s c) = 1 - θ / (ℓ : ℝ) := by
      intro c hc_e
      have hnc_r : c ∉ C_ret := Finset.disjoint_right.mp hdisj_cr_rest (mem_union_right _ hc_e)
      have hnc_s : c ∉ C_self := Finset.disjoint_right.mp hdisj_cs_ce hc_e
      rcases mem_map.mp hc_e with ⟨h, hh_f, rfl⟩
      rcases mem_biUnion.mp (mem_filter.mp hh_f).2 with ⟨u, _, hnbr⟩
      dsimp only [Function.Embedding.coeFn_mk] at hnc_r hnc_s ⊢
      rw [show s (Sum.inl h) = {z | nibbleDecodeColor z ≠ some γ} by
        dsimp only [s]
        rw [ite_eq_right_iff.mpr fun h' ↦ (hnc_r h').elim,
          ite_eq_right_iff.mpr fun h' ↦ (hnc_s h').elim]]
      exact nibbleCoordMeasure_real_choice_ne hℓ hθ0 hθ1 (hL h.val h.property)
        (mem_colorConflictNeighbors_iff.mp hnbr).2.2.2
    rw [Finset.prod_congr rfl heach, Finset.prod_const]
    dsimp only [C_ext]
    rw [card_map]
    have hcard_U : #(H.edges.attach.filter fun h ↦ h.val ∈ U_ext) = #U_ext := by
      refine card_bij (fun h _ ↦ h.val) (fun h hh ↦ (mem_filter.mp hh).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun h hh ↦ ?_
      rcases mem_biUnion.mp hh with ⟨u, _, hnbr⟩
      exact ⟨⟨h, (mem_colorConflictNeighbors_iff.mp hnbr).1⟩,
        mem_filter.mpr ⟨mem_attach _ _, hh⟩, rfl⟩
    rw [hcard_U]
  rw [hp_ret, hp_self, hp_ext]
  ring

/-- Closeness of `measureReal_forall_edgeRetains_same_color` to `(nibbleRetentionProb k ℓ D θ) ^ #S`
for pairwise-disjoint hyperedges in a linear hypergraph. -/
theorem abs_measureReal_forall_edgeRetains_same_color_sub_le [Fintype V]
    {H : UniformHypergraph k V} (hlin : H.IsLinear) {L : Finset V → Finset ℕ}
    {ℓ D : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hℓ_big : 4 * (k + 1) ^ 4 ≤ ℓ)
    (hL : ∀ f ∈ H.edges, #(L f) = ℓ) (hD : ∀ v : V, ∀ δ : ℕ, H.colorDegree L v δ ≤ D)
    (hθ0 : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2)
    {S : Finset V} (hSk : #S ≤ k) (g : V → Finset V) (γ : ℕ)
    (hg_mem : ∀ u ∈ S, g u ∈ H.edges ∧ γ ∈ L (g u))
    (hg_disj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ → Disjoint (g u₁) (g u₂)) :
    |(nibbleMeasure H L ℓ D θ).real {ω | ∀ u ∈ S, edgeRetains H L ω (g u) γ} -
        (nibbleRetentionProb k ℓ D θ) ^ #S| ≤
      2 * ((#S * (#S - 1) * k ^ 2 : ℕ) : ℝ) * (θ / (ℓ : ℝ)) *
        (nibbleRetentionProb k ℓ D θ) ^ #S := by
  have hℓ : 1 ≤ ℓ :=
    Nat.one_le_of_lt (lt_of_lt_of_le (by positivity : 0 < 4 * (k + 1) ^ 4) hℓ_big)
  have hθ1 : θ ≤ 1 := by linarith
  set q : ℝ := θ / (ℓ : ℝ)
  have hq0 : 0 ≤ q := div_nonneg hθ0 (Nat.cast_nonneg ℓ)
  have hq_half : q ≤ 1 / 2 := by
    dsimp only [q]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have h1q_pos : 0 < 1 - q := by linarith
  have h1q_le1 : 1 - q ≤ 1 := by linarith
  let N_fn : V → Finset (Finset V) := fun u ↦ H.colorConflictNeighbors L (g u) γ
  let U_ext : Finset (Finset V) := S.biUnion N_fn
  have hU_le_sum : #U_ext ≤ ∑ u ∈ S, #(N_fn u) := card_biUnion_le
  have hsum_le_U : ∑ u ∈ S, #(N_fn u) ≤ #U_ext + #S * (#S - 1) * k ^ 2 :=
    sum_card_le_card_biUnion_add_mul S N_fn fun u₁ hu₁ u₂ hu₂ hne ↦
      hlin.card_inter_colorConflictNeighbors_le (hg_mem u₁ hu₁).1 (hg_mem u₂ hu₂).1
        (hg_disj u₁ hu₁ u₂ hu₂ hne) L γ
  have hprod_kD : (∏ u ∈ S, (1 - q) ^ (k * D - #(N_fn u))) * (1 - q) ^ (∑ u ∈ S, #(N_fn u)) =
      (1 - q) ^ (#S * (k * D)) := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    have heach : ∀ u ∈ S,
        (1 - q) ^ (k * D - #(N_fn u)) * (1 - q) ^ #(N_fn u) = (1 - q) ^ (k * D) := by
      intro u hu
      rw [← pow_add, Nat.sub_add_cancel
        (card_colorConflictNeighbors_le (hg_mem u hu).1 fun v _ ↦ hD v γ)]
    rw [prod_congr rfl heach, prod_const, ← pow_mul, mul_comm]
  have hp_ret_pow : (nibbleRetentionProb k ℓ D θ) ^ #S =
      q ^ #S * ((∏ u ∈ S, (1 - q) ^ (k * D - #(N_fn u))) * (1 - q) ^ (∑ u ∈ S, #(N_fn u))) := by
    rw [hprod_kD, nibbleRetentionProb_def, mul_pow, ← pow_mul, mul_comm (k * D) #S]
  rw [measureReal_forall_edgeRetains_same_color hk hℓ hL hθ0 hθ1 S g γ hg_mem hg_disj]
  set P_joint : ℝ := q ^ #S * (∏ u ∈ S, (1 - q) ^ (k * D - #(N_fn u))) * (1 - q) ^ #U_ext
  have hge : (nibbleRetentionProb k ℓ D θ) ^ #S ≤ P_joint := by
    rw [hp_ret_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (pow_nonneg hq0 _) (prod_nonneg fun _ _ ↦ pow_nonneg h1q_pos.le _))
    exact pow_le_pow_of_le_one h1q_pos.le h1q_le1 hU_le_sum
  let m : ℕ := #S * (#S - 1) * k ^ 2
  have hm_le : m ≤ (k + 1) ^ 4 := by
    have h1 : #S ≤ k + 1 := by omega
    have h2 : #S - 1 ≤ k + 1 := by omega
    have h3 : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc m = #S * (#S - 1) * k ^ 2 := rfl
      _ ≤ (k + 1) * (k + 1) * (k + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = (k + 1) ^ 4 := by ring
  have hmq : (m : ℝ) * q ≤ 1 / 2 := by
    dsimp only [q]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    rw [← mul_div_assoc, div_le_iff₀ hℓ_pos]
    have hmR : (m : ℝ) ≤ ((k + 1 : ℕ) ^ 4 : ℝ) := by exact_mod_cast hm_le
    have hℓR : (4 : ℝ) * ((k + 1 : ℕ) ^ 4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_big
    nlinarith
  have hpow_ratio : (1 - q) ^ #U_ext ≤
      (1 - q) ^ (∑ u ∈ S, #(N_fn u)) * ((1 - q) ^ m)⁻¹ := by
    rw [le_mul_inv_iff₀ (pow_pos h1q_pos m), ← pow_add]
    exact pow_le_pow_of_le_one h1q_pos.le h1q_le1 hsum_le_U
  have hle_diff : P_joint - (nibbleRetentionProb k ℓ D θ) ^ #S ≤
      2 * (m : ℝ) * q * (nibbleRetentionProb k ℓ D θ) ^ #S := by
    have hPj_le : P_joint ≤ (nibbleRetentionProb k ℓ D θ) ^ #S * ((1 - q) ^ m)⁻¹ := by
      dsimp only [P_joint]
      calc q ^ #S * (∏ u ∈ S, (1 - q) ^ (k * D - #(N_fn u))) * (1 - q) ^ #U_ext
          ≤ q ^ #S * (∏ u ∈ S, (1 - q) ^ (k * D - #(N_fn u))) *
              ((1 - q) ^ (∑ u ∈ S, #(N_fn u)) * ((1 - q) ^ m)⁻¹) :=
            mul_le_mul_of_nonneg_left hpow_ratio
              (mul_nonneg (pow_nonneg hq0 _) (prod_nonneg fun _ _ ↦ pow_nonneg h1q_pos.le _))
        _ = (nibbleRetentionProb k ℓ D θ) ^ #S * ((1 - q) ^ m)⁻¹ := by
            rw [hp_ret_pow]
            ring
    have hinv_le := pow_inv_sub_one_le hq0 hmq
    have hpret_nn : 0 ≤ (nibbleRetentionProb k ℓ D θ) ^ #S :=
      pow_nonneg (mul_nonneg hq0 (pow_nonneg h1q_pos.le _)) _
    nlinarith [mul_le_mul_of_nonneg_left hinv_le hpret_nn]
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  exact hle_diff

/-- Exact joint retention probability for `(f, δ)` together with pairwise-disjoint `(g w, γ)`
(`w ∈ S`) when `δ ≠ γ` and `∀ w ∈ S, g w ≠ f`. -/
theorem measureReal_edgeRetains_and_forall_same_color [Fintype V] {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {ℓ D : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hL : ∀ h ∈ H.edges, #(L h) = ℓ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {f : Finset V} (hf : f ∈ H.edges) {δ γ : ℕ} (hδ : δ ∈ L f) (hγ_f : γ ∈ L f) (hne_col : δ ≠ γ)
    (S : Finset V) (g : V → Finset V)
    (hg_mem : ∀ w ∈ S, g w ∈ H.edges ∧ g w ≠ f ∧ γ ∈ L (g w))
    (hg_disj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → Disjoint (g w₁) (g w₂)) :
    let E_g := S.image g
    let N_f := H.colorConflictNeighbors L f δ \ E_g
    let U_γ := (S.biUnion fun w ↦ H.colorConflictNeighbors L (g w) γ).erase f
    (nibbleMeasure H L ℓ D θ).real
        {ω | edgeRetains H L ω f δ ∧ ∀ w ∈ S, edgeRetains H L ω (g w) γ} =
      (θ / (ℓ : ℝ)) ^ (#S + 1) *
        ((1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L f δ)) *
          ∏ w ∈ S, (1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L (g w) γ))) *
        (1 - θ / (ℓ : ℝ)) ^ (#(N_f \ U_γ) + #(U_γ \ N_f)) *
        (1 - 2 * (θ / (ℓ : ℝ))) ^ #(N_f ∩ U_γ) := by
  intro E_g N_f U_γ
  have hδP : δ ∈ nibblePalette H L := subset_nibblePalette_of_mem hf hδ
  have hγP : γ ∈ nibblePalette H L := subset_nibblePalette_of_mem hf hγ_f
  have hg_inj : Set.InjOn g (S : Set V) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    by_contra hne
    have hdisj := hg_disj w₁ (mem_coe.mp hw₁) w₂ (mem_coe.mp hw₂) hne
    obtain ⟨x, hx⟩ := card_pos.mp
      ((H.edge_card (g w₁) (hg_mem w₁ (mem_coe.mp hw₁)).1).symm ▸ hk)
    exact disjoint_left.mp hdisj hx (hEq ▸ hx)
  have hf_not_Eg : f ∉ E_g := by
    intro hmem
    rcases mem_image.mp hmem with ⟨w, hw, hEq⟩
    exact (hg_mem w hw).2.1 hEq
  have hf_not_Nf : f ∉ N_f := fun hmem ↦
    notMem_colorConflictNeighbors_self H L f δ (mem_sdiff.mp hmem).1
  have hdisj_Eg_Uγ : Disjoint E_g U_γ := by
    rw [Finset.disjoint_left]
    intro h hh_g hh_u
    rcases mem_image.mp hh_g with ⟨w₁, hw₁, rfl⟩
    rcases mem_biUnion.mp (mem_erase.mp hh_u).2 with ⟨w₂, hw₂, hnbr⟩
    rcases mem_colorConflictNeighbors_iff.mp hnbr with ⟨_, hne_g, hnd, _⟩
    have hne_w : w₁ ≠ w₂ := fun hEq ↦ hne_g (congrArg g hEq)
    exact hnd (hg_disj w₂ hw₂ w₁ hw₁ hne_w.symm)
  let cr_f : NibbleCoord H L := Sum.inr (Sum.inl (⟨f, hf⟩, ⟨δ, hδP⟩))
  let C_ret_g : Finset (NibbleCoord H L) :=
    S.attach.image fun w ↦ Sum.inr (Sum.inl (⟨g w.val, (hg_mem w.val w.property).1⟩, ⟨γ, hγP⟩))
  have hcrf_not_g : cr_f ∉ C_ret_g := by
    intro hmem
    rcases mem_image.mp hmem with ⟨w, _, hEq⟩
    exact (hg_mem w.val w.property).2.1
      (congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).1)
  let C_ret : Finset (NibbleCoord H L) := insert cr_f C_ret_g
  let cs_f : NibbleCoord H L := Sum.inl ⟨f, hf⟩
  let C_self_g : Finset (NibbleCoord H L) :=
    S.attach.image fun w ↦ Sum.inl ⟨g w.val, (hg_mem w.val w.property).1⟩
  have hcsf_not_g : cs_f ∉ C_self_g := by
    intro hmem
    rcases mem_image.mp hmem with ⟨w, _, hEq⟩
    exact (hg_mem w.val w.property).2.1 (congrArg Subtype.val (Sum.inl.inj hEq))
  let C_self : Finset (NibbleCoord H L) := insert cs_f C_self_g
  let toInl : Finset (Finset V) → Finset (NibbleCoord H L) := fun A ↦
    (H.edges.attach.filter fun h ↦ h.val ∈ A).map ⟨Sum.inl, Sum.inl_injective⟩
  let C_only_δ : Finset (NibbleCoord H L) := toInl (N_f \ U_γ)
  let C_only_γ : Finset (NibbleCoord H L) := toInl (U_γ \ N_f)
  let C_both : Finset (NibbleCoord H L) := toInl (N_f ∩ U_γ)
  have htoInl_disj : ∀ {A B : Finset (Finset V)}, Disjoint A B → Disjoint (toInl A) (toInl B) := by
    intro A B hAB
    rw [Finset.disjoint_left]
    intro c hcA hcB
    rcases mem_map.mp hcA with ⟨h₁, hh₁, rfl⟩
    rcases mem_map.mp hcB with ⟨h₂, hh₂, hEq⟩
    dsimp only [Function.Embedding.coeFn_mk] at hEq
    have hh : h₁ = h₂ := (Sum.inl.inj hEq).symm
    exact Finset.disjoint_left.mp hAB (mem_filter.mp hh₁).2 (hh ▸ (mem_filter.mp hh₂).2)
  have hd_δ_γ : Disjoint C_only_δ C_only_γ := htoInl_disj disjoint_sdiff_sdiff
  have hd_δ_b : Disjoint C_only_δ C_both :=
    htoInl_disj (Disjoint.mono_right inter_subset_right disjoint_sdiff_self_left)
  have hd_γ_b : Disjoint C_only_γ C_both :=
    htoInl_disj (Disjoint.mono_right inter_subset_left disjoint_sdiff_self_left)
  let C_ext : Finset (NibbleCoord H L) := C_only_δ ∪ (C_only_γ ∪ C_both)
  have hdisj_self_ext : Disjoint C_self C_ext := by
    rw [Finset.disjoint_left]
    intro c hc_s hc_e
    have hex_edge : ∃ h : ↥H.edges, c = Sum.inl h ∧ h.val ∈ N_f ∪ U_γ := by
      rcases mem_union.mp hc_e with hc₁ | hc₂₃
      · rcases mem_map.mp hc₁ with ⟨h, hh, rfl⟩
        exact ⟨h, rfl, mem_union_left _ (mem_sdiff.mp (mem_filter.mp hh).2).1⟩
      · rcases mem_union.mp hc₂₃ with hc₂ | hc₃
        · rcases mem_map.mp hc₂ with ⟨h, hh, rfl⟩
          exact ⟨h, rfl, mem_union_right _ (mem_sdiff.mp (mem_filter.mp hh).2).1⟩
        · rcases mem_map.mp hc₃ with ⟨h, hh, rfl⟩
          exact ⟨h, rfl, mem_union_left _ (mem_inter.mp (mem_filter.mp hh).2).1⟩
    rcases hex_edge with ⟨h, rfl, hh_nu⟩
    rcases mem_insert.mp hc_s with hEq_f | hc_sg
    · have hhf : h.val = f := congrArg Subtype.val (Sum.inl.inj hEq_f)
      rcases mem_union.mp hh_nu with hhN | hhU
      · exact hf_not_Nf (hhf ▸ hhN)
      · exact (mem_erase.mp (hhf ▸ hhU)).1 rfl
    · rcases mem_image.mp hc_sg with ⟨w, _, hEq_g⟩
      have hhg : h.val = g w.val := (congrArg Subtype.val (Sum.inl.inj hEq_g)).symm
      have hhEg : h.val ∈ E_g := hhg ▸ mem_image_of_mem g w.property
      rcases mem_union.mp hh_nu with hhN | hhU
      · exact (mem_sdiff.mp hhN).2 hhEg
      · exact Finset.disjoint_left.mp hdisj_Eg_Uγ hhEg hhU
  have hdisj_ret_rest : Disjoint C_ret (C_self ∪ C_ext) := by
    rw [Finset.disjoint_left]
    intro c hc_r hc_se
    have his_inr : ∃ p, c = Sum.inr (Sum.inl p) := by
      rcases mem_insert.mp hc_r with rfl | hc_rg
      · exact ⟨_, rfl⟩
      · rcases mem_image.mp hc_rg with ⟨w, _, rfl⟩
        exact ⟨_, rfl⟩
    rcases his_inr with ⟨p, rfl⟩
    rcases mem_union.mp hc_se with hc_s | hc_e
    · rcases mem_insert.mp hc_s with hEq | hc_sg
      · exact nomatch hEq
      · rcases mem_image.mp hc_sg with ⟨_, _, hEq⟩
        exact nomatch hEq
    · rcases mem_union.mp hc_e with hc₁ | hc₂₃
      · rcases mem_map.mp hc₁ with ⟨_, _, hEq⟩
        exact nomatch hEq
      · rcases mem_union.mp hc₂₃ with hc₂ | hc₃
        · rcases mem_map.mp hc₂ with ⟨_, _, hEq⟩
          exact nomatch hEq
        · rcases mem_map.mp hc₃ with ⟨_, _, hEq⟩
          exact nomatch hEq
  let T : Finset (NibbleCoord H L) := C_ret ∪ (C_self ∪ C_ext)
  let s : NibbleCoord H L → Set (NibbleVal H L) := fun c ↦
    if c ∈ C_ret then {nibbleValTrue}
    else if c = cs_f then {z | nibbleDecodeColor z = some δ}
    else if c ∈ C_self_g then {z | nibbleDecodeColor z = some γ}
    else if c ∈ C_only_δ then {z | nibbleDecodeColor z ≠ some δ}
    else if c ∈ C_only_γ then {z | nibbleDecodeColor z ≠ some γ}
    else {z | nibbleDecodeColor z ≠ some δ ∧ nibbleDecodeColor z ≠ some γ}
  have hs_eval :
      (∀ c ∈ C_ret, s c = {nibbleValTrue}) ∧
      (s cs_f = {z | nibbleDecodeColor z = some δ}) ∧
      (∀ c ∈ C_self_g, s c = {z | nibbleDecodeColor z = some γ}) ∧
      (∀ c ∈ C_only_δ, s c = {z | nibbleDecodeColor z ≠ some δ}) ∧
      (∀ c ∈ C_only_γ, s c = {z | nibbleDecodeColor z ≠ some γ}) ∧
      (∀ c ∈ C_both, s c = {z | nibbleDecodeColor z ≠ some δ ∧ nibbleDecodeColor z ≠ some γ}) := by
    refine ⟨fun c hc ↦ ?_, ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · dsimp only [s]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
    · have hnr : cs_f ∉ C_ret := Finset.disjoint_right.mp hdisj_ret_rest
        (mem_union_left _ (mem_insert_self _ _))
      dsimp only [s]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnr h).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · have hnr : c ∉ C_ret := Finset.disjoint_right.mp hdisj_ret_rest
        (mem_union_left _ (mem_insert_of_mem hc))
      have hne_f : c ≠ cs_f := fun hEq ↦ hcsf_not_g (hEq ▸ hc)
      dsimp only [s]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnr h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne_f h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
    · have hc_e : c ∈ C_ext := mem_union_left _ hc
      have hnr : c ∉ C_ret := Finset.disjoint_right.mp hdisj_ret_rest (mem_union_right _ hc_e)
      have hns : c ∉ C_self := Finset.disjoint_right.mp hdisj_self_ext hc_e
      have hne_f : c ≠ cs_f := fun hEq ↦ hns (hEq ▸ mem_insert_self _ _)
      have hnsg : c ∉ C_self_g := fun hm ↦ hns (mem_insert_of_mem hm)
      dsimp only [s]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnr h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne_f h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnsg h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
    · have hc_e : c ∈ C_ext := mem_union_right _ (mem_union_left _ hc)
      have hnr : c ∉ C_ret := Finset.disjoint_right.mp hdisj_ret_rest (mem_union_right _ hc_e)
      have hns : c ∉ C_self := Finset.disjoint_right.mp hdisj_self_ext hc_e
      have hne_f : c ≠ cs_f := fun hEq ↦ hns (hEq ▸ mem_insert_self _ _)
      have hnsg : c ∉ C_self_g := fun hm ↦ hns (mem_insert_of_mem hm)
      have hnδ : c ∉ C_only_δ := Finset.disjoint_right.mp hd_δ_γ hc
      dsimp only [s]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnr h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne_f h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnsg h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnδ h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
    · have hc_e : c ∈ C_ext := mem_union_right _ (mem_union_right _ hc)
      have hnr : c ∉ C_ret := Finset.disjoint_right.mp hdisj_ret_rest (mem_union_right _ hc_e)
      have hns : c ∉ C_self := Finset.disjoint_right.mp hdisj_self_ext hc_e
      have hne_f : c ≠ cs_f := fun hEq ↦ hns (hEq ▸ mem_insert_self _ _)
      have hnsg : c ∉ C_self_g := fun hm ↦ hns (mem_insert_of_mem hm)
      have hnδ : c ∉ C_only_δ := Finset.disjoint_right.mp hd_δ_b hc
      have hnγ : c ∉ C_only_γ := Finset.disjoint_right.mp hd_γ_b hc
      dsimp only [s]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnr h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne_f h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnsg h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnδ h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnγ h).elim]
  have hevent : {ω : NibbleConfig H L |
      edgeRetains H L ω f δ ∧ ∀ w ∈ S, edgeRetains H L ω (g w) γ} =
      {ω | ∀ c ∈ T, ω c ∈ s c} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hf_ret, hall_g⟩ c hcT
      rcases mem_union.mp hcT with hc_r | hc_se
      · rw [hs_eval.1 c hc_r]
        rcases mem_insert.mp hc_r with rfl | hc_rg
        · simpa [cr_f, retCoin_of_mem ω hf hδP] using hf_ret.2.2.2.1
        · rcases mem_image.mp hc_rg with ⟨w, _, rfl⟩
          simpa [retCoin_of_mem ω (hg_mem w.val w.property).1 hγP] using
              (hall_g w.val w.property).2.2.2.1
      · rcases mem_union.mp hc_se with hc_s | hc_e
        · rcases mem_insert.mp hc_s with rfl | hc_sg
          · rw [hs_eval.2.1]
            simpa [cs_f, tentativeChoice_of_mem ω hf] using hf_ret.2.2.1
          · rw [hs_eval.2.2.1 c hc_sg]
            rcases mem_image.mp hc_sg with ⟨w, _, rfl⟩
            simpa [tentativeChoice_of_mem ω (hg_mem w.val w.property).1] using
                (hall_g w.val w.property).2.2.1
        · rcases mem_union.mp hc_e with hc₁ | hc₂₃
          · rw [hs_eval.2.2.2.1 c hc₁]
            rcases mem_map.mp hc₁ with ⟨h, hh, rfl⟩
            have hhN : h.val ∈ H.colorConflictNeighbors L f δ :=
              (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hh).2).1).1
            simpa [tentativeChoice_of_mem ω h.property] using hf_ret.2.2.2.2 h.val hhN
          · rcases mem_union.mp hc₂₃ with hc₂ | hc₃
            · rw [hs_eval.2.2.2.2.1 c hc₂]
              rcases mem_map.mp hc₂ with ⟨h, hh, rfl⟩
              rcases mem_biUnion.mp
                (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hh).2).1).2 with ⟨w, hw, hnbr⟩
              simpa [tentativeChoice_of_mem ω h.property] using (hall_g w hw).2.2.2.2 h.val hnbr
            · rw [hs_eval.2.2.2.2.2 c hc₃]
              rcases mem_map.mp hc₃ with ⟨h, hh, rfl⟩
              rcases mem_inter.mp (mem_filter.mp hh).2 with ⟨hhN_sdiff, hhU⟩
              have hhN : h.val ∈ H.colorConflictNeighbors L f δ := (mem_sdiff.mp hhN_sdiff).1
              rcases mem_biUnion.mp (mem_erase.mp hhU).2 with ⟨w, hw, hnbr⟩
              exact ⟨by simpa [tentativeChoice_of_mem ω h.property] using hf_ret.2.2.2.2 h.val hhN,
                by simpa [tentativeChoice_of_mem ω h.property] using
                    (hall_g w hw).2.2.2.2 h.val hnbr⟩
    · intro hall
      have hf_tent : tentativeChoice ω f = some δ := by
        have hs₀ := hall cs_f (mem_union_right _ (mem_union_left _ (mem_insert_self _ _)))
        rw [hs_eval.2.1] at hs₀
        simpa [cs_f, tentativeChoice_of_mem ω hf] using hs₀
      have hg_tent : ∀ w ∈ S, tentativeChoice ω (g w) = some γ := by
        intro w hw
        let cw : NibbleCoord H L := Sum.inl ⟨g w, (hg_mem w hw).1⟩
        have hcw : cw ∈ C_self_g := mem_image.mpr ⟨⟨w, hw⟩, mem_attach _ _, rfl⟩
        have hs₀ := hall cw (mem_union_right _ (mem_union_left _ (mem_insert_of_mem hcw)))
        rw [hs_eval.2.2.1 cw hcw] at hs₀
        simpa [cw, tentativeChoice_of_mem ω (hg_mem w hw).1] using hs₀
      refine ⟨⟨hf, hδ, hf_tent, ?_, ?_⟩, fun w hw ↦
        ⟨(hg_mem w hw).1, (hg_mem w hw).2.2, hg_tent w hw, ?_, ?_⟩⟩
      · have hs₀ := hall cr_f (mem_union_left _ (mem_insert_self _ _))
        rw [hs_eval.1 cr_f (mem_insert_self _ _)] at hs₀
        simpa [cr_f, retCoin_of_mem ω hf hδP] using hs₀
      · intro h hnbr
        by_cases hhEg : h ∈ E_g
        · rcases mem_image.mp hhEg with ⟨w, hw, rfl⟩
          rw [hg_tent w hw]
          exact fun hEq ↦ hne_col (Option.some.inj hEq).symm
        · have hhH : h ∈ H.edges := (mem_colorConflictNeighbors_iff.mp hnbr).1
          have hhNf : h ∈ N_f := mem_sdiff.mpr ⟨hnbr, hhEg⟩
          let ch : NibbleCoord H L := Sum.inl ⟨h, hhH⟩
          by_cases hhU : h ∈ U_γ
          · have hcb : ch ∈ C_both :=
              mem_map.mpr ⟨⟨h, hhH⟩, mem_filter.mpr ⟨mem_attach _ _, mem_inter.mpr ⟨hhNf, hhU⟩⟩,
                rfl⟩
            have hs₀ := hall ch (mem_union_right _ (mem_union_right _
              (mem_union_right _ (mem_union_right _ hcb))))
            rw [hs_eval.2.2.2.2.2 ch hcb] at hs₀
            simpa [ch, tentativeChoice_of_mem ω hhH] using hs₀.1
          · have hc₁ : ch ∈ C_only_δ :=
              mem_map.mpr ⟨⟨h, hhH⟩, mem_filter.mpr ⟨mem_attach _ _, mem_sdiff.mpr ⟨hhNf, hhU⟩⟩,
                rfl⟩
            have hs₀ := hall ch (mem_union_right _ (mem_union_right _ (mem_union_left _ hc₁)))
            rw [hs_eval.2.2.2.1 ch hc₁] at hs₀
            simpa [ch, tentativeChoice_of_mem ω hhH] using hs₀
      · let cw : NibbleCoord H L := Sum.inr (Sum.inl (⟨g w, (hg_mem w hw).1⟩, ⟨γ, hγP⟩))
        have hcw : cw ∈ C_ret_g := mem_image.mpr ⟨⟨w, hw⟩, mem_attach _ _, rfl⟩
        have hs₀ := hall cw (mem_union_left _ (mem_insert_of_mem hcw))
        rw [hs_eval.1 cw (mem_insert_of_mem hcw)] at hs₀
        simpa [cw, retCoin_of_mem ω (hg_mem w hw).1 hγP] using hs₀
      · intro h hnbr
        by_cases hhf : h = f
        · rw [hhf, hf_tent]
          exact fun hEq ↦ hne_col (Option.some.inj hEq)
        · have hhH : h ∈ H.edges := (mem_colorConflictNeighbors_iff.mp hnbr).1
          have hhU : h ∈ U_γ := mem_erase.mpr ⟨hhf, mem_biUnion.mpr ⟨w, hw, hnbr⟩⟩
          let ch : NibbleCoord H L := Sum.inl ⟨h, hhH⟩
          by_cases hhNf : h ∈ N_f
          · have hcb : ch ∈ C_both :=
              mem_map.mpr ⟨⟨h, hhH⟩, mem_filter.mpr ⟨mem_attach _ _, mem_inter.mpr ⟨hhNf, hhU⟩⟩,
                rfl⟩
            have hs₀ := hall ch (mem_union_right _ (mem_union_right _
              (mem_union_right _ (mem_union_right _ hcb))))
            rw [hs_eval.2.2.2.2.2 ch hcb] at hs₀
            simpa [ch, tentativeChoice_of_mem ω hhH] using hs₀.2
          · have hc₂ : ch ∈ C_only_γ :=
              mem_map.mpr ⟨⟨h, hhH⟩, mem_filter.mpr ⟨mem_attach _ _, mem_sdiff.mpr ⟨hhU, hhNf⟩⟩,
                rfl⟩
            have hs₀ := hall ch (mem_union_right _ (mem_union_right _
              (mem_union_right _ (mem_union_left _ hc₂))))
            rw [hs_eval.2.2.2.2.1 ch hc₂] at hs₀
            simpa [ch, tentativeChoice_of_mem ω hhH] using hs₀
  have hd_δ_γb : Disjoint C_only_δ (C_only_γ ∪ C_both) :=
    Finset.disjoint_union_right.mpr ⟨hd_δ_γ, hd_δ_b⟩
  rw [nibbleMeasure_def, hevent,
    measureReal_pi_biInter_eval (nibbleCoordMeasure H L ℓ D θ) T s
      (fun _ _ ↦ (Set.to_countable _).measurableSet),
    Finset.prod_union hdisj_ret_rest, Finset.prod_union hdisj_self_ext,
    Finset.prod_union hd_δ_γb, Finset.prod_union hd_γ_b]
  have hp_ret : ∏ c ∈ C_ret, (nibbleCoordMeasure H L ℓ D θ c).real (s c) =
      (1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L f δ)) *
        ∏ w ∈ S, (1 - θ / (ℓ : ℝ)) ^ (k * D - #(H.colorConflictNeighbors L (g w) γ)) := by
    dsimp only [C_ret]
    rw [Finset.prod_insert hcrf_not_g, hs_eval.1 cr_f (mem_insert_self _ _),
      nibbleCoordMeasure_real_ret_true hℓ hθ0 hθ1 (⟨f, hf⟩, ⟨δ, hδP⟩)]
    congr 1
    have hinj_r : Set.InjOn
        (fun w : ↥S ↦
          (Sum.inr (Sum.inl (⟨g w.val, (hg_mem w.val w.property).1⟩, ⟨γ, hγP⟩)) : NibbleCoord H L))
        (S.attach : Set ↥S) := by
      intro w₁ _ w₂ _ hEq
      have hge : g w₁.val = g w₂.val :=
        congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).1
      exact Subtype.ext (hg_inj (mem_coe.mpr w₁.property) (mem_coe.mpr w₂.property) hge)
    dsimp only [C_ret_g]
    rw [Finset.prod_image hinj_r, ← Finset.prod_attach S]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hcw : (Sum.inr (Sum.inl (⟨g w.val, (hg_mem w.val w.property).1⟩, ⟨γ, hγP⟩)) :
        NibbleCoord H L) ∈ C_ret :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_attach _ w))
    rw [hs_eval.1 _ hcw]
    exact nibbleCoordMeasure_real_ret_true hℓ hθ0 hθ1 (⟨g w.val,
        (hg_mem w.val w.property).1⟩, ⟨γ, hγP⟩)
  have hp_self : ∏ c ∈ C_self, (nibbleCoordMeasure H L ℓ D θ c).real (s c) =
      (θ / (ℓ : ℝ)) ^ (#S + 1) := by
    dsimp only [C_self]
    rw [Finset.prod_insert hcsf_not_g, hs_eval.2.1,
      nibbleCoordMeasure_real_choice_some hℓ hθ0 hθ1 (hL f hf) hδ]
    have hinj_s : Set.InjOn
        (fun w : ↥S ↦ (Sum.inl ⟨g w.val, (hg_mem w.val w.property).1⟩ : NibbleCoord H L))
        (S.attach : Set ↥S) := by
      intro w₁ _ w₂ _ hEq
      have hge : g w₁.val = g w₂.val := congrArg Subtype.val (Sum.inl.inj hEq)
      exact Subtype.ext (hg_inj (mem_coe.mpr w₁.property) (mem_coe.mpr w₂.property) hge)
    dsimp only [C_self_g]
    rw [Finset.prod_image hinj_s]
    have heach : ∀ w ∈ S.attach,
        (nibbleCoordMeasure H L ℓ D θ (Sum.inl ⟨g w.val, (hg_mem w.val w.property).1⟩)).real
          (s (Sum.inl ⟨g w.val, (hg_mem w.val w.property).1⟩)) = θ / (ℓ : ℝ) := by
      intro w _
      rw [hs_eval.2.2.1 _ (mem_image_of_mem _ (mem_attach _ w))]
      exact nibbleCoordMeasure_real_choice_some hℓ hθ0 hθ1
        (hL (g w.val) (hg_mem w.val w.property).1) (hg_mem w.val w.property).2.2
    rw [Finset.prod_congr rfl heach, Finset.prod_const, card_attach, pow_succ]
    ring
  have hcard_toInl : ∀ {A : Finset (Finset V)}, A ⊆ H.edges → #(toInl A) = #A := by
    intro A hA
    dsimp only [toInl]
    rw [card_map]
    exact card_bij (fun h _ ↦ h.val) (fun h hh ↦ (mem_filter.mp hh).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun h hh ↦ ⟨⟨h, hA hh⟩, mem_filter.mpr ⟨mem_attach _ _, hh⟩, rfl⟩)
  have hNf_sub : N_f ⊆ H.edges := fun h hh ↦
    (mem_colorConflictNeighbors_iff.mp (mem_sdiff.mp hh).1).1
  have hUγ_sub : U_γ ⊆ H.edges := by
    intro h hh
    rcases mem_biUnion.mp (mem_erase.mp hh).2 with ⟨w, _, hnbr⟩
    exact (mem_colorConflictNeighbors_iff.mp hnbr).1
  have hp_δ : ∏ c ∈ C_only_δ, (nibbleCoordMeasure H L ℓ D θ c).real (s c) =
      (1 - θ / (ℓ : ℝ)) ^ #(N_f \ U_γ) := by
    have heach : ∀ c ∈ C_only_δ,
        (nibbleCoordMeasure H L ℓ D θ c).real (s c) = 1 - θ / (ℓ : ℝ) := by
      intro c hc
      rw [hs_eval.2.2.2.1 c hc]
      rcases mem_map.mp hc with ⟨h, hh, rfl⟩
      have hhN : h.val ∈ H.colorConflictNeighbors L f δ :=
        (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hh).2).1).1
      exact nibbleCoordMeasure_real_choice_ne hℓ hθ0 hθ1 (hL h.val h.property)
        (mem_colorConflictNeighbors_iff.mp hhN).2.2.2
    rw [Finset.prod_congr rfl heach, Finset.prod_const,
      hcard_toInl (sdiff_subset.trans hNf_sub)]
  have hp_γ : ∏ c ∈ C_only_γ, (nibbleCoordMeasure H L ℓ D θ c).real (s c) =
      (1 - θ / (ℓ : ℝ)) ^ #(U_γ \ N_f) := by
    have heach : ∀ c ∈ C_only_γ,
        (nibbleCoordMeasure H L ℓ D θ c).real (s c) = 1 - θ / (ℓ : ℝ) := by
      intro c hc
      rw [hs_eval.2.2.2.2.1 c hc]
      rcases mem_map.mp hc with ⟨h, hh, rfl⟩
      rcases mem_biUnion.mp
        (mem_erase.mp (mem_sdiff.mp (mem_filter.mp hh).2).1).2 with ⟨w, _, hnbr⟩
      exact nibbleCoordMeasure_real_choice_ne hℓ hθ0 hθ1 (hL h.val h.property)
        (mem_colorConflictNeighbors_iff.mp hnbr).2.2.2
    rw [Finset.prod_congr rfl heach, Finset.prod_const,
      hcard_toInl (sdiff_subset.trans hUγ_sub)]
  have hp_both : ∏ c ∈ C_both, (nibbleCoordMeasure H L ℓ D θ c).real (s c) =
      (1 - 2 * (θ / (ℓ : ℝ))) ^ #(N_f ∩ U_γ) := by
    have heach : ∀ c ∈ C_both,
        (nibbleCoordMeasure H L ℓ D θ c).real (s c) = 1 - 2 * (θ / (ℓ : ℝ)) := by
      intro c hc
      rw [hs_eval.2.2.2.2.2 c hc]
      rcases mem_map.mp hc with ⟨h, hh, rfl⟩
      rcases mem_inter.mp (mem_filter.mp hh).2 with ⟨hhNf, hhU⟩
      have hhN : h.val ∈ H.colorConflictNeighbors L f δ := (mem_sdiff.mp hhNf).1
      rcases mem_biUnion.mp (mem_erase.mp hhU).2 with ⟨w, _, hnbr⟩
      exact nibbleCoordMeasure_real_choice_ne_two hℓ hθ0 hθ1 (hL h.val h.property)
        (mem_colorConflictNeighbors_iff.mp hhN).2.2.2
        (mem_colorConflictNeighbors_iff.mp hnbr).2.2.2 hne_col
    rw [Finset.prod_congr rfl heach, Finset.prod_const,
      hcard_toInl (inter_subset_left.trans hNf_sub)]
  rw [hp_ret, hp_self, hp_δ, hp_γ, hp_both, pow_add]
  ring


/-- Counting intersecting witness tuples in `Fintype.piFinset` over punctured stars of a hyperedge
`e ∈ H.edges` in a linear hypergraph. -/
theorem card_not_pairwiseDisjoint_piFinset_le {H : UniformHypergraph k V}
    (hlin : H.IsLinear) {L : Finset V → Finset ℕ} {D : ℕ}
    (hD : ∀ v : V, ∀ η : ℕ, H.colorDegree L v η ≤ D)
    {e : Finset V} (he : e ∈ H.edges) {S : Finset V} (hSe : S ⊆ e) (hS2 : 2 ≤ #S) (γ : ℕ) :
    #((Fintype.piFinset fun u : ↥S ↦ (H.colorIncEdges L u.val γ).erase e).filter fun g ↦
        ¬ ∀ u₁ u₂ : ↥S, u₁ ≠ u₂ → Disjoint (g u₁) (g u₂)) ≤
      #S ^ 2 * k * D ^ (#S - 1) := by
  let F' : ↥S → Finset (Finset V) := fun u ↦ (H.colorIncEdges L u.val γ).erase e
  have hF'_le : ∀ u : ↥S, #(F' u) ≤ D := fun u ↦
    (card_erase_le).trans (hD u.val γ)
  let Pairs : Finset (↥S × ↥S) := (univ ×ˢ univ).filter fun p ↦ p.1 ≠ p.2
  have hPairs_le : #Pairs ≤ #S ^ 2 := by
    calc #Pairs ≤ #(univ ×ˢ univ : Finset (↥S × ↥S)) := card_filter_le _ _
      _ = #S ^ 2 := by rw [card_product, card_univ, Fintype.card_coe, sq]
  let BadPair : ↥S × ↥S → Finset (∀ u : ↥S, Finset V) := fun p ↦
    (Fintype.piFinset F').filter fun g ↦ ¬ Disjoint (g p.1) (g p.2)
  have hsub_union : ((Fintype.piFinset F').filter fun g ↦
      ¬ ∀ u₁ u₂ : ↥S, u₁ ≠ u₂ → Disjoint (g u₁) (g u₂)) ⊆ Pairs.biUnion BadPair := by
    intro g hg
    rcases mem_filter.mp hg with ⟨hg_pi, hnot⟩
    push Not at hnot
    rcases hnot with ⟨u₁, u₂, hne, hnd⟩
    exact mem_biUnion.mpr ⟨(u₁, u₂), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      hne⟩, mem_filter.mpr ⟨hg_pi, hnd⟩⟩
  have hpair_card : ∀ p ∈ Pairs, #(BadPair p) ≤ k * D ^ (#S - 1) := by
    intro ⟨u₁, u₂⟩ hp
    have hne : u₁ ≠ u₂ := (mem_filter.mp hp).2
    have hne_val : u₁.val ≠ u₂.val := fun hEq ↦ hne (Subtype.ext hEq)
    let Rest := {x : ↥S // x ≠ u₁ ∧ x ≠ u₂}
    let proj : (∀ u : ↥S, Finset V) → (Finset V × Finset V) × (Rest → Finset V) :=
      fun g ↦ ((g u₁, g u₂), fun x ↦ g x.val)
    have hinj : Set.InjOn proj (BadPair (u₁, u₂) : Set (∀ u : ↥S, Finset V)) := by
      intro g₁ _ g₂ _ hEq
      have h12 := (Prod.mk.inj hEq).1
      have hrest := (Prod.mk.inj hEq).2
      funext x
      by_cases hx₁ : x = u₁
      · rw [hx₁]
        exact (Prod.mk.inj h12).1
      · by_cases hx₂ : x = u₂
        · rw [hx₂]
          exact (Prod.mk.inj h12).2
        · exact congrFun hrest ⟨x, hx₁, hx₂⟩
    let PairTarget : Finset (Finset V × Finset V) :=
      (F' u₁).biUnion fun g₁ ↦
        ((F' u₂).filter fun g₂ ↦ ¬ Disjoint g₁ g₂).map
          ⟨fun g₂ ↦ (g₁, g₂), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    let RestTarget : Finset (Rest → Finset V) := Fintype.piFinset fun x : Rest ↦ F' x.val
    have himg_sub : (BadPair (u₁, u₂)).image proj ⊆ PairTarget ×ˢ RestTarget := by
      intro y hy
      rcases mem_image.mp hy with ⟨g, hg_bad, rfl⟩
      rcases mem_filter.mp hg_bad with ⟨hg_pi, hnd⟩
      have hg_all := Fintype.mem_piFinset.mp hg_pi
      refine mem_product.mpr ⟨?_, Fintype.mem_piFinset.mpr fun x ↦ hg_all x.val⟩
      exact mem_biUnion.mpr ⟨g u₁, hg_all u₁,
        mem_map.mpr ⟨g u₂, mem_filter.mpr ⟨hg_all u₂, hnd⟩, rfl⟩⟩
    have hPT_le : #PairTarget ≤ D * k := by
      calc #PairTarget
          ≤ ∑ g₁ ∈ F' u₁, #(((F' u₂).filter fun g₂ ↦ ¬ Disjoint g₁ g₂).map
              ⟨fun g₂ ↦ (g₁, g₂), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := card_biUnion_le
        _ ≤ ∑ _g₁ ∈ F' u₁, k := by
            refine sum_le_sum fun g₁ hg₁ ↦ ?_
            rw [card_map]
            rcases mem_erase.mp hg₁ with ⟨hg₁_ne, hg₁_inc⟩
            rcases mem_colorIncEdges_iff.mp hg₁_inc with ⟨hg₁H, hu₁g₁, _⟩
            have hu₂_not : u₂.val ∉ g₁ := by
              intro hu₂g₁
              have hboth : #(H.edges.filter fun h ↦ u₁.val ∈ h ∧ u₂.val ∈ h) ≤ 1 :=
                hlin.card_filter_both_mem_le_one hne_val
              have he_in : e ∈ H.edges.filter (fun h ↦ u₁.val ∈ h ∧ u₂.val ∈ h) :=
                mem_filter.mpr ⟨he, hSe u₁.property, hSe u₂.property⟩
              have hg₁_in : g₁ ∈ H.edges.filter (fun h ↦ u₁.val ∈ h ∧ u₂.val ∈ h) :=
                mem_filter.mpr ⟨hg₁H, hu₁g₁, hu₂g₁⟩
              exact hg₁_ne (Finset.card_le_one.mp hboth g₁ hg₁_in e he_in)
            have hsub_inc : ((F' u₂).filter fun g₂ ↦ ¬ Disjoint g₁ g₂) ⊆
                (H.incEdges u₂.val).filter fun g₂ ↦ ¬ Disjoint g₂ g₁ := by
              intro g₂ hg₂
              rcases mem_filter.mp hg₂ with ⟨hg₂F, hnd'⟩
              have hg₂_inc : g₂ ∈ H.incEdges u₂.val :=
                colorIncEdges_subset_incEdges H L u₂.val γ (mem_erase.mp hg₂F).2
              exact mem_filter.mpr ⟨hg₂_inc, fun hd ↦ hnd' hd.symm⟩
            calc #((F' u₂).filter fun g₂ ↦ ¬ Disjoint g₁ g₂)
                ≤ #((H.incEdges u₂.val).filter fun g₂ ↦ ¬ Disjoint g₂ g₁) := card_le_card hsub_inc
              _ ≤ #g₁ := hlin.card_filter_incEdges_not_disjoint_of_notMem_le hu₂_not
              _ = k := H.edge_card g₁ hg₁H
        _ = #(F' u₁) * k := by rw [sum_const, smul_eq_mul]
        _ ≤ D * k := Nat.mul_le_mul_right k (hF'_le u₁)
    have hRest_card : Fintype.card Rest = #S - 2 := by
      have h1 : Fintype.card Rest = #((univ.erase u₁).erase u₂) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ⟨fun x ↦ ⟨x.val, mem_erase.mpr ⟨x.property.2,
          mem_erase.mpr ⟨x.property.1, mem_univ _⟩⟩⟩,
          fun y ↦ ⟨y.val, (mem_erase.mp (mem_erase.mp y.property).2).1,
              (mem_erase.mp y.property).1⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [h1, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ u₂⟩),
        card_erase_of_mem (mem_univ u₁), card_univ, Fintype.card_coe]
      omega
    have hRT_le : #RestTarget ≤ D ^ (#S - 2) := by
      dsimp only [RestTarget]
      rw [Fintype.card_piFinset]
      calc ∏ x : Rest, #(F' x.val)
          ≤ ∏ _x : Rest, D := prod_le_prod fun x _ ↦ hF'_le x.val
        _ = D ^ Fintype.card Rest := by rw [prod_const, card_univ]
        _ = D ^ (#S - 2) := by rw [hRest_card]
    calc #(BadPair (u₁, u₂))
        = #((BadPair (u₁, u₂)).image proj) := (card_image_of_injOn hinj).symm
      _ ≤ #(PairTarget ×ˢ RestTarget) := card_le_card himg_sub
      _ = #PairTarget * #RestTarget := card_product _ _
      _ ≤ (D * k) * D ^ (#S - 2) := Nat.mul_le_mul hPT_le hRT_le
      _ = k * D ^ (#S - 1) := by
          have hexp : #S - 2 + 1 = #S - 1 := by omega
          rw [show (D * k) * D ^ (#S - 2) = k * (D ^ (#S - 2) * D) by ring, ← pow_succ, hexp]
  calc #((Fintype.piFinset F').filter fun g ↦
        ¬ ∀ u₁ u₂ : ↥S, u₁ ≠ u₂ → Disjoint (g u₁) (g u₂))
      ≤ #(Pairs.biUnion BadPair) := card_le_card hsub_union
    _ ≤ ∑ p ∈ Pairs, #(BadPair p) := card_biUnion_le
    _ ≤ ∑ _p ∈ Pairs, (k * D ^ (#S - 1)) := sum_le_sum hpair_card
    _ = #Pairs * (k * D ^ (#S - 1)) := by rw [sum_const, smul_eq_mul]
    _ ≤ #S ^ 2 * (k * D ^ (#S - 1)) := Nat.mul_le_mul_right _ hPairs_le
    _ = #S ^ 2 * k * D ^ (#S - 1) := by ring


end JointRetentionAndTuples

end TauCeti.UniformHypergraph
