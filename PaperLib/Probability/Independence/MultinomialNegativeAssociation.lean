module

public import PaperLib.Probability.Independence.NegativeAssociation
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Multinomial.Transforms

/-!
# Zero–One Disjoint Support, Multinomial Negative Association, and MGF Sub-Multiplicativity

This module extends the Joag-Dev–Proschan (1983) and Dubhashi–Panconesi (2009) theory of
negatively associated random families (`ProbabilityTheory.IsNegAssociated`) with pairwise-disjoint
deviation criteria above a deterministic baseline, negative association of multinomial count
vectors under `TauCeti.Probability.multinomialMeasure`, sub-multiplicativity of expectations of
nonnegative bounded monotone or antitone products and of moment generating functions, and a
two-trial binary multinomial witness of strict exponential-moment sub-multiplicativity.

## Main declarations

* `ProbabilityTheory.isNegAssociated_of_pairwise_eq_of_le`,
  `ProbabilityTheory.isNegAssociated_of_pairwise_eq_zero_nat`,
  `ProbabilityTheory.isNegAssociated_of_sum_le_one_nat`,
  `ProbabilityTheory.isNegAssociated_piSingle_nat`,
  `ProbabilityTheory.isNegAssociated_of_pairwise_eq_zero_real`.
* `ProbabilityTheory.isNegAssociated_multinomialMeasure`,
  `ProbabilityTheory.isNegAssociated_cast_multinomialMeasure`,
  `ProbabilityTheory.HasLaw.isNegAssociated_multinomialMeasure`,
  `ProbabilityTheory.HasLaw.isNegAssociated_cast_multinomialMeasure`.
* `ProbabilityTheory.IsNegAssociated.integral_prod_monotone_le_prod`,
  `ProbabilityTheory.IsNegAssociated.integral_prod_antitone_le_prod`,
  `ProbabilityTheory.IsNegAssociated.integral_exp_mul_sum_le_prod`,
  `ProbabilityTheory.IsNegAssociated.mgf_sum_le_prod_mgf`,
  `ProbabilityTheory.IsNegAssociated.mgf_finsetSum_le_prod_mgf`,
  `ProbabilityTheory.mgf_sum_cast_multinomialMeasure_le_prod`.
* `ProbabilityTheory.exists_multinomial_mgf_strict_submultiplicative`.

## References

* Maksym Petkus, *MultiTable: A Faster Hash Table at any Physical Load Factor up to and
  Including One*, arXiv:2609.39233 (2026) (source licensed under CC BY 4.0).
-/

public section

open Convexity Filter Function MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Zero–one and pairwise-disjoint-support negative association -/

section ZeroOneDisjointSupport

/-- **Pairwise-disjoint-deviation negative association (Joag-Dev and Proschan 1983; Dubhashi and
Panconesi 2009, Lemma 3.1)**: if `X` is bounded below `P`-almost surely by a deterministic baseline
`z : ∀ i, α i` and at most one coordinate of `X` differs from `z` at `P`-almost every `ω`, then `X`
is negatively associated under `P`. -/
theorem isNegAssociated_of_pairwise_eq_of_le {Ω ι : Type*} {α : ι → Type*}
    [MeasurableSpace Ω] [∀ i, Preorder (α i)] [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (z : ∀ i, α i)
    (h_ge : ∀ᵐ ω ∂P, ∀ i, z i ≤ X i ω)
    (h_disj : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → X i ω = z i ∨ X j ω = z j) :
    IsNegAssociated X P := by
  rw [isNegAssociated_iff]
  intro A B hAB f g hf hg _ _ hf2 hg2
  let f₀ : ℝ := f (fun i : A ↦ z i.val)
  let g₀ : ℝ := g (fun j : B ↦ z j.val)
  let F : Ω → ℝ := fun ω ↦ f (fun i : A ↦ X i.val ω) - f₀
  let G : Ω → ℝ := fun ω ↦ g (fun j : B ↦ X j.val ω) - g₀
  have hF2 : MemLp F 2 P := hf2.sub (memLp_const f₀)
  have hG2 : MemLp G 2 P := hg2.sub (memLp_const g₀)
  have hF_nn : 0 ≤ᵐ[P] F := h_ge.mono fun ω hω ↦ sub_nonneg.mpr (hf fun i ↦ hω i.val)
  have hG_nn : 0 ≤ᵐ[P] G := h_ge.mono fun ω hω ↦ sub_nonneg.mpr (hg fun j ↦ hω j.val)
  have hFG_zero : F * G =ᵐ[P] 0 := by
    refine h_disj.mono fun ω hω ↦ ?_
    by_cases hA : ∀ i : A, X i.val ω = z i.val
    · exact mul_eq_zero_of_left (sub_eq_zero.mpr (congrArg f (funext hA))) (G ω)
    · push Not at hA
      rcases hA with ⟨i, hi⟩
      have hB : ∀ j : B, X j.val ω = z j.val := fun j ↦
        (hω i.val j.val (fun hij ↦ Finset.disjoint_left.mp hAB i.property
            (hij ▸ j.property))).resolve_left hi
      exact mul_eq_zero_of_right (F ω) (sub_eq_zero.mpr (congrArg g (funext hB)))
  rw [← covariance_sub_const_left (hf2.integrable one_le_two) f₀,
    ← covariance_sub_const_right (hg2.integrable one_le_two) g₀, covariance_eq_sub hF2 hG2]
  have hint_zero : ∫ ω, (F * G) ω ∂P = 0 := integral_eq_zero_of_ae hFG_zero
  have hint_prod : 0 ≤ (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P) :=
    mul_nonneg (integral_nonneg_of_ae hF_nn) (integral_nonneg_of_ae hG_nn)
  linarith

/-- **Pairwise-disjoint-support negative association on `ℕ`**: if for `P`-almost every `ω` at most
one coordinate of `X : ι → Ω → ℕ` is nonzero, then `X` is negatively associated under `P`. -/
theorem isNegAssociated_of_pairwise_eq_zero_nat {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℕ}
    (h_disj : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → X i ω = 0 ∨ X j ω = 0) :
    IsNegAssociated X P :=
  isNegAssociated_of_pairwise_eq_of_le (fun _ ↦ 0)
    (Eventually.of_forall fun _ _ ↦ Nat.zero_le _) h_disj

/-- **Zero–one sum criterion on `ℕ`**: on a finite index type `ι`, any `ℕ`-valued family satisfying
`∑ i, X i ω ≤ 1` `P`-almost surely is negatively associated under `P`. -/
theorem isNegAssociated_of_sum_le_one_nat {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℕ}
    (h_sum : ∀ᵐ ω ∂P, ∑ i, X i ω ≤ 1) :
    IsNegAssociated X P := by
  classical
  refine isNegAssociated_of_pairwise_eq_zero_nat (h_sum.mono fun ω hω i j hij ↦ ?_)
  by_contra! hne
  have hpair : X i ω + X j ω ≤ ∑ k, X k ω := by
    simpa [Finset.sum_pair hij] using
      Finset.sum_le_sum_of_subset (f := fun k ↦ X k ω) (Finset.subset_univ ({i, j} : Finset ι))
  omega

/-- **One-hot categorical indicator negative association**: for any map `Z : Ω → ι` on a probability
space `(Ω, P)`, the one-hot family `i ↦ (ω ↦ (Pi.single (Z ω) 1 : ι → ℕ) i)` is negatively
associated under `P`. -/
theorem isNegAssociated_piSingle_nat {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → ι) :
    IsNegAssociated (fun i ω ↦ (Pi.single (Z ω) 1 : ι → ℕ) i) P := by
  refine isNegAssociated_of_pairwise_eq_zero_nat (Eventually.of_forall fun ω i j hij ↦ ?_)
  by_cases hi : i = Z ω
  · exact Or.inr (Pi.single_eq_of_ne (fun hj ↦ hij (hi.trans hj.symm)) 1)
  · exact Or.inl (Pi.single_eq_of_ne hi 1)

/-- **Pairwise-disjoint-support negative association on `ℝ` (Dubhashi and Panconesi 2009,
Lemma 3.1)**: any `P`-almost surely nonnegative real family `X : ι → Ω → ℝ` of which at most one
coordinate is nonzero at `P`-almost every `ω` is negatively associated under `P`. -/
theorem isNegAssociated_of_pairwise_eq_zero_real {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (h_nonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω)
    (h_disj : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → X i ω = 0 ∨ X j ω = 0) :
    IsNegAssociated X P :=
  isNegAssociated_of_pairwise_eq_of_le (fun _ ↦ 0) h_nonneg h_disj

end ZeroOneDisjointSupport

/-! ### Negative association of multinomial distributions -/

section MultinomialNegativeAssociation

open TauCeti.Probability

private lemma isNegAssociated_piSingle_finset_of_iIndepFun {Ω J ι : Type*}
    [MeasurableSpace Ω] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : J → Ω → ι}
    (hind : iIndepFun Z P) (hZ_meas : ∀ j, AEMeasurable (Z j) P) (s : Finset J) :
    IsNegAssociated (fun (q : ↥s × ι) ω ↦ (Pi.single (Z q.1.val ω) 1 : ι → ℕ) q.2) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty (↥(∅ : Finset J) × ι) := ⟨fun q ↦ Finset.notMem_empty q.1.val q.1.property⟩
    exact isNegAssociated_of_subsingleton _
  | @insert a t hat ih =>
    let Xa : ι → Ω → ℕ := fun i ω ↦ (Pi.single (Z a ω) 1 : ι → ℕ) i
    let Yt : (↥t × ι) → Ω → ℕ := fun q ω ↦ (Pi.single (Z q.1.val ω) 1 : ι → ℕ) q.2
    have hXa_NA : IsNegAssociated Xa P := isNegAssociated_piSingle_nat (Z a)
    have hXa_meas : ∀ i, AEMeasurable (Xa i) P := fun i ↦
      (Measurable.of_discrete (f := fun z : ι ↦ (Pi.single z 1 : ι → ℕ) i)).comp_aemeasurable
        (hZ_meas a)
    have hYt_meas : ∀ q : ↥t × ι, AEMeasurable (Yt q) P := fun q ↦
      (Measurable.of_discrete (f := fun z : ι ↦ (Pi.single z 1 : ι → ℕ) q.2)).comp_aemeasurable
        (hZ_meas q.1.val)
    let pta : ({a} : Finset J) := ⟨a, Finset.mem_singleton_self a⟩
    have h_ind_raw : IndepFun (fun ω (u : ({a} : Finset J)) ↦ Z u.val ω)
        (fun ω (v : t) ↦ Z v.val ω) P :=
      hind.indepFun_finset₀ {a} t (Finset.disjoint_singleton_left.mpr hat) hZ_meas
    have h_ind : IndepFun (fun ω i ↦ Xa i ω) (fun ω q ↦ Yt q ω) P :=
      h_ind_raw.comp
        (measurable_pi_iff.mpr fun i ↦
          (Measurable.of_discrete (f := fun z : ι ↦ (Pi.single z 1 : ι → ℕ) i)).comp
            (measurable_pi_apply pta))
        (measurable_pi_iff.mpr fun q : ↥t × ι ↦
          (Measurable.of_discrete (f := fun z : ι ↦ (Pi.single z 1 : ι → ℕ) q.2)).comp
            (measurable_pi_apply q.1))
    have h_sum_raw := h_ind.isNegAssociated_sumElim hXa_NA ih hXa_meas hYt_meas
    let φ : ∀ s : ι ⊕ (↥t × ι), Sum.elim (fun _ : ι ↦ ℕ) (fun _ : ↥t × ι ↦ ℕ) s → ℕ :=
      Sum.rec (fun _ ↦ id) (fun _ ↦ id)
    have h_sum := h_sum_raw.comp_monotone_coord (γ := fun _ ↦ ℕ) φ
      (by rintro (_ | _) _ _ h <;> exact h) (by rintro (_ | _) <;> exact measurable_id)
    let emb : (↥(insert a t) × ι) → ι ⊕ (↥t × ι) := fun q ↦
      if hja : q.1.val = a then Sum.inl q.2
      else Sum.inr (⟨q.1.val, Finset.mem_of_mem_insert_of_ne q.1.property hja⟩, q.2)
    have hemb : Injective emb := by
      rintro ⟨⟨j₁, hj₁⟩, i₁⟩ ⟨⟨j₂, hj₂⟩, i₂⟩ h; dsimp [emb] at h
      split_ifs at h with h₁ h₂
      · cases h; subst h₁ h₂; rfl
      · cases h; rfl
    refine (h_sum.reindex hemb).congr fun ⟨⟨j, hj⟩, i⟩ ↦ Eventually.of_forall fun ω ↦ ?_
    change (fun s ↦ φ s (Sum.rec Xa Yt s ω)) (emb (⟨j, hj⟩, i)) = _
    by_cases hja : j = a
    · rw [show emb (⟨j, hj⟩, i) = Sum.inl i by simp [emb, hja]]; subst hja; rfl
    · rw [show emb (⟨j, hj⟩, i) = Sum.inr (⟨j, Finset.mem_of_mem_insert_of_ne hj hja⟩, i) by
        simp [emb, hja]]; rfl

/-- **Negative association of the multinomial distribution (Joag-Dev and Proschan 1983,
§3.1(b))**: for any finite category index type `ι`, trial count `n : ℕ`, and probability vector
`p : Convexity.StdSimplex ℝ≥0 ι`, the category counts `k ↦ k i` are negatively associated under
`TauCeti.Probability.multinomialMeasure n p`. -/
theorem isNegAssociated_multinomialMeasure {ι : Type*} [Fintype ι] (n : ℕ)
    (p : StdSimplex ℝ≥0 ι) :
    IsNegAssociated (fun i (k : ι → ℕ) ↦ k i) (multinomialMeasure n p) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let Pn : Measure (Fin n → ι) := Measure.pi fun _ : Fin n ↦ categoricalMeasure p
  have hind : iIndepFun (fun (j : Fin n) (ω : Fin n → ι) ↦ ω j) Pn :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmeas_eval : ∀ j : Fin n, AEMeasurable (fun ω : Fin n → ι ↦ ω j) Pn :=
    fun j ↦ (measurable_pi_apply j).aemeasurable
  have h_ind_table : IsNegAssociated
      (fun (q : ↥(Finset.univ : Finset (Fin n)) × ι) (ω : Fin n → ι) ↦
        (Pi.single (ω q.1.val) 1 : ι → ℕ) q.2) Pn :=
    isNegAssociated_piSingle_finset_of_iIndepFun hind hmeas_eval Finset.univ
  let S : ι → Finset (↥(Finset.univ : Finset (Fin n)) × ι) := fun i ↦
    Finset.univ.map
      ⟨fun j : Fin n ↦ (⟨j, Finset.mem_univ j⟩, i), fun _ _ h ↦ Subtype.mk.inj (Prod.mk.inj h).1⟩
  have hS : Pairwise (Disjoint on S) := fun i₁ i₂ hne ↦ Finset.disjoint_left.mpr fun q h₁ h₂ ↦ by
    rcases Finset.mem_map.mp h₁ with ⟨_, -, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨_, -, hq⟩
    exact hne (Prod.mk.inj hq).2.symm
  let Count : (Fin n → ι) → (ι → ℕ) := fun ω i ↦ (Finset.univ.filter fun j : Fin n ↦ ω j = i).card
  have h_agg : IsNegAssociated (fun i ω ↦ Count ω i) Pn := by
    refine (h_ind_table.comp_disjoint_monotone hS
      (fun i (x : (q : S i) → ℕ) ↦ ∑ q : S i, x q)
      (fun _ _ _ hxy ↦ Finset.sum_le_sum fun q _ ↦ hxy q)
      (fun _ ↦ Finset.measurable_sum Finset.univ fun q _ ↦ measurable_pi_apply q)).congr
      fun i ↦ Eventually.of_forall fun ω ↦ ?_
    dsimp only
    rw [Finset.sum_coe_sort (S i) (fun q ↦ (Pi.single (ω q.1.val) 1 : ι → ℕ) q.2), Finset.sum_map]
    refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans <|
      (Finset.sum_apply i Finset.univ (fun j : Fin n ↦ (Pi.single (ω j) 1 : ι → ℕ))).symm.trans
        (congr_fun (Finset.univ.sum_pi_single_one_eq_card_filter (fun j : Fin n ↦ ω j)) i)
  have hCount_coord_meas (i : ι) : Measurable (fun ω : Fin n → ι ↦ Count ω i) := by
    have heq : (fun ω : Fin n → ι ↦ Count ω i) =
        fun ω ↦ ∑ j : Fin n, (Pi.single (ω j) 1 : ι → ℕ) i := by
      ext ω
      simpa [Count] using
        (congr_fun (Finset.univ.sum_pi_single_one_eq_card_filter (fun j : Fin n ↦ ω j)) i).symm
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (Measurable.of_discrete (f := fun z : ι ↦ (Pi.single z 1 : ι → ℕ) i)).comp
        (measurable_pi_apply j)
  have hlaw : Pn.map Count = multinomialMeasure n p := by
    simpa [Pn, Count] using map_card_filter_pi_categoricalMeasure (J := Fin n) p
  refine h_agg.of_map_eq (fun i ↦ (hCount_coord_meas i).aemeasurable)
    (fun i ↦ (measurable_pi_apply i).aemeasurable) fun T ↦ ?_
  rw [← hlaw, Measure.map_map (measurable_pi_iff.mpr fun t : T ↦ measurable_pi_apply t.val)
    (measurable_pi_iff.mpr hCount_coord_meas)]
  rfl

/-- Real-cast category counts `k ↦ (k i : ℝ)` are negatively associated under
`TauCeti.Probability.multinomialMeasure n p`. -/
theorem isNegAssociated_cast_multinomialMeasure {ι : Type*} [Fintype ι] (n : ℕ)
    (p : StdSimplex ℝ≥0 ι) :
    IsNegAssociated (fun i (k : ι → ℕ) ↦ (k i : ℝ)) (multinomialMeasure n p) :=
  (isNegAssociated_multinomialMeasure n p).comp_monotone_coord
    (fun _ m ↦ (m : ℝ)) (fun _ _ _ h ↦ Nat.cast_le.mpr h) (fun _ ↦ Measurable.of_discrete)

/-- If `X : Ω → (ι → ℕ)` has law `TauCeti.Probability.multinomialMeasure n p` under `P`, then its
coordinate counts `ω ↦ X ω i` form a negatively associated family under `P`. -/
theorem HasLaw.isNegAssociated_multinomialMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : Ω → (ι → ℕ)} {n : ℕ} {p : StdSimplex ℝ≥0 ι}
    (hX : HasLaw X (multinomialMeasure n p) P) :
    IsNegAssociated (fun i ω ↦ X ω i) P := by
  refine (ProbabilityTheory.isNegAssociated_multinomialMeasure n p).of_map_eq
    (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (fun i ↦ (measurable_pi_apply i).comp_aemeasurable hX.aemeasurable) fun S ↦ ?_
  have hproj : Measurable (fun (k : ι → ℕ) (u : S) ↦ k u.val) :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.val
  rw [← hX.map_eq, hproj.aemeasurable.map_map_of_aemeasurable hX.aemeasurable]
  rfl

/-- If `X : Ω → (ι → ℕ)` has law `TauCeti.Probability.multinomialMeasure n p` under `P`, then its
real-cast coordinate counts `ω ↦ (X ω i : ℝ)` form a negatively associated family under `P`. -/
theorem HasLaw.isNegAssociated_cast_multinomialMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {X : Ω → (ι → ℕ)} {n : ℕ} {p : StdSimplex ℝ≥0 ι}
    (hX : HasLaw X (multinomialMeasure n p) P) :
    IsNegAssociated (fun i ω ↦ (X ω i : ℝ)) P :=
  hX.isNegAssociated_multinomialMeasure.comp_monotone_coord
    (fun _ m ↦ (m : ℝ)) (fun _ _ _ h ↦ Nat.cast_le.mpr h) (fun _ ↦ Measurable.of_discrete)

end MultinomialNegativeAssociation

/-! ### Sub-multiplicativity of product expectations and moment generating functions -/

section ProductAndMGFSubmultiplicativity

/-- **Sub-multiplicativity of nonnegative monotone product expectations (Dubhashi and Panconesi
2009, Proposition 3.2)**: for a negatively associated family `X` on a probability space `(Ω, P)`
and bounded nonnegative coordinatewise nondecreasing measurable maps `f i : α i → ℝ` (`i ∈ s`),
`∫ ω, (∏ i ∈ s, f i (X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P`. -/
theorem IsNegAssociated.integral_prod_monotone_le_prod {Ω ι : Type*} {α : ι → Type*}
    [MeasurableSpace Ω] [∀ i, Preorder (α i)] [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX : IsNegAssociated X P)
    {s : Finset ι} (hX_meas : ∀ i ∈ s, AEMeasurable (X i) P) {f : ∀ i, α i → ℝ}
    (hf_mono : ∀ i ∈ s, Monotone (f i)) (hf_meas : ∀ i ∈ s, Measurable (f i))
    {M : ι → ℝ} (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x) (hf_bdd : ∀ i ∈ s, ∀ x, f i x ≤ M i) :
    ∫ ω, (∏ i ∈ s, f i (X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : a ∈ insert a t := Finset.mem_insert_self a t
    have ht : ∀ i ∈ t, i ∈ insert a t := fun _ hi ↦ Finset.mem_insert_of_mem hi
    let pt : ({a} : Finset ι) := ⟨a, Finset.mem_singleton_self a⟩
    let fa : ((u : ({a} : Finset ι)) → α u.val) → ℝ := fun x ↦ f a (x pt)
    let gt : ((v : t) → α v.val) → ℝ := fun y ↦ ∏ v : t, f v.val (y v)
    have hfa_meas : Measurable fa := (hf_meas a ha).comp (measurable_pi_apply pt)
    have hgt_meas : Measurable gt := Finset.measurable_prod Finset.univ fun v _ ↦
      (hf_meas v.val (ht v.val v.property)).comp (measurable_pi_apply v)
    have hfa2 : MemLp (fun ω ↦ fa (fun u ↦ X u.val ω)) 2 P :=
      MemLp.of_bound ((hf_meas a ha).comp_aemeasurable (hX_meas a ha)).aestronglyMeasurable
        (M a) <| Eventually.of_forall fun ω ↦ by
          dsimp [fa, pt]
          rw [abs_of_nonneg (hf_nonneg a ha (X a ω))]
          exact hf_bdd a ha (X a ω)
    have hgt2 : MemLp (fun ω ↦ gt (fun v ↦ X v.val ω)) 2 P :=
      MemLp.of_bound (hgt_meas.comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun v ↦ hX_meas v.val (ht v.val v.property))).aestronglyMeasurable
        (∏ v : t, M v.val) <| Eventually.of_forall fun ω ↦ by
          have hnn : 0 ≤ gt (fun v ↦ X v.val ω) :=
            Finset.prod_nonneg fun v _ ↦ hf_nonneg v.val (ht v.val v.property) (X v.val ω)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact Finset.prod_le_prod₀ (fun v _ ↦ hf_nonneg v.val (ht v.val v.property) (X v.val ω))
            (fun v _ ↦ hf_bdd v.val (ht v.val v.property) (X v.val ω))
    have hcov := hX.covariance_comp_disjoint_nonpos (Finset.disjoint_singleton_left.mpr hat)
      (fun _ _ hxy ↦ hf_mono a ha (hxy pt))
      (fun x _ hxy ↦ Finset.prod_le_prod₀
        (fun v _ ↦ hf_nonneg v.val (ht v.val v.property) (x v))
        (fun v _ ↦ hf_mono v.val (ht v.val v.property) (hxy v)))
      hfa_meas hgt_meas hfa2 hgt2
    rw [covariance_eq_sub hfa2 hgt2] at hcov
    have hgt_eq (ω : Ω) : gt (fun v ↦ X v.val ω) = ∏ i ∈ t, f i (X i ω) :=
      Finset.prod_attach t (fun i ↦ f i (X i ω))
    simp only [fa, pt, Pi.mul_apply, hgt_eq] at hcov
    simp_rw [Finset.prod_insert hat]
    refine (sub_nonpos.mp hcov).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · exact ih (fun i hi ↦ hX_meas i (ht i hi)) (fun i hi ↦ hf_mono i (ht i hi))
        (fun i hi ↦ hf_meas i (ht i hi)) (fun i hi ↦ hf_nonneg i (ht i hi))
        (fun i hi ↦ hf_bdd i (ht i hi))
    · exact integral_nonneg fun ω ↦ hf_nonneg a ha (X a ω)

/-- **Sub-multiplicativity of nonnegative antitone product expectations**: for a negatively
associated family `X` on a probability space `(Ω, P)` and bounded nonnegative coordinatewise
nonincreasing measurable maps `f i : α i → ℝ` (`i ∈ s`),
`∫ ω, (∏ i ∈ s, f i (X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P`. -/
theorem IsNegAssociated.integral_prod_antitone_le_prod {Ω ι : Type*} {α : ι → Type*}
    [MeasurableSpace Ω] [∀ i, Preorder (α i)] [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX : IsNegAssociated X P)
    {s : Finset ι} (hX_meas : ∀ i ∈ s, AEMeasurable (X i) P) {f : ∀ i, α i → ℝ}
    (hf_anti : ∀ i ∈ s, Antitone (f i)) (hf_meas : ∀ i ∈ s, Measurable (f i))
    {M : ι → ℝ} (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x) (hf_bdd : ∀ i ∈ s, ∀ x, f i x ≤ M i) :
    ∫ ω, (∏ i ∈ s, f i (X i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (X i ω) ∂P :=
  (hX.comp_antitone_coord (γ := fun i ↦ (α i)ᵒᵈ) (fun _ ↦ OrderDual.toDual)
    (fun _ _ _ h ↦ h) (fun _ ↦ measurable_id)).integral_prod_monotone_le_prod hX_meas
    (f := fun i x ↦ f i (OrderDual.ofDual x)) (fun i hi _ _ hxy ↦ hf_anti i hi hxy)
    hf_meas hf_nonneg hf_bdd

/-- **Exponential-moment sub-multiplicativity for negatively associated families (Dubhashi and
Panconesi 2009, Theorem 3.1)**: if `Y : ι → Ω → ℝ` is negatively associated under a probability
measure `P` and each coordinate `Y i` (`i ∈ s`) is `P`-almost everywhere measurable and valued in a
bounded interval `[a i, b i]` `P`-almost surely, then for every `θ : ℝ`,
`∫ ω, Real.exp (θ * ∑ i ∈ s, Y i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (θ * Y i ω) ∂P`. -/
theorem IsNegAssociated.integral_exp_mul_sum_le_prod {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hY : IsNegAssociated Y P)
    {s : Finset ι} (hY_meas : ∀ i ∈ s, AEMeasurable (Y i) P) {a b : ι → ℝ}
    (hY_bdd : ∀ i ∈ s, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (a i) (b i)) (θ : ℝ) :
    ∫ ω, Real.exp (θ * ∑ i ∈ s, Y i ω) ∂P ≤ ∏ i ∈ s, ∫ ω, Real.exp (θ * Y i ω) ∂P := by
  let clamp (i : ι) (x : ℝ) : ℝ := max (a i) (min (b i) x)
  let f (i : ι) (x : ℝ) : ℝ := Real.exp (θ * clamp i x)
  have hclamp_mono (i : ι) : Monotone (clamp i) :=
    monotone_const.max (monotone_const.min monotone_id)
  have hf_meas (i : ι) (_ : i ∈ s) : Measurable (f i) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.max (continuous_const.min continuous_id)))).measurable
  have hf_nn (i : ι) (_ : i ∈ s) (x : ℝ) : 0 ≤ f i x := (Real.exp_pos _).le
  have hclamp_eq {i : ι} {x : ℝ} (hx : x ∈ Set.Icc (a i) (b i)) : clamp i x = x := by
    dsimp [clamp]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have h_prod_le : ∫ ω, (∏ i ∈ s, f i (Y i ω)) ∂P ≤ ∏ i ∈ s, ∫ ω, f i (Y i ω) ∂P := by
    rcases le_total 0 θ with hθ | hθ
    · exact hY.integral_prod_monotone_le_prod hY_meas
        (fun i _ x₁ x₂ hx ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hclamp_mono i hx) hθ))
        hf_meas (M := fun i ↦ Real.exp (θ * max (a i) (b i))) hf_nn fun i _ x ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (max_le (le_max_left _ _) ((min_le_left _ _).trans (le_max_right _ _))) hθ)
    · exact hY.integral_prod_antitone_le_prod hY_meas
        (fun i _ x₁ x₂ hx ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hclamp_mono i hx) hθ))
        hf_meas (M := fun i ↦ Real.exp (θ * a i)) hf_nn fun i _ x ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_max_left _ _) hθ)
  have hL : ∫ ω, (∏ i ∈ s, f i (Y i ω)) ∂P = ∫ ω, Real.exp (θ * ∑ i ∈ s, Y i ω) ∂P := by
    refine integral_congr_ae ((eventually_all_finset s).mpr hY_bdd |>.mono fun ω hω ↦ ?_)
    calc ∏ i ∈ s, f i (Y i ω)
        = ∏ i ∈ s, Real.exp (θ * Y i ω) :=
          Finset.prod_congr rfl fun i hi ↦ by dsimp [f]; rw [hclamp_eq (hω i hi)]
      _ = Real.exp (∑ i ∈ s, θ * Y i ω) := (Real.exp_sum s fun i ↦ θ * Y i ω).symm
      _ = Real.exp (θ * ∑ i ∈ s, Y i ω) := by rw [Finset.mul_sum]
  have hR : (∏ i ∈ s, ∫ ω, f i (Y i ω) ∂P) = ∏ i ∈ s, ∫ ω, Real.exp (θ * Y i ω) ∂P :=
    Finset.prod_congr rfl fun i hi ↦ integral_congr_ae <| (hY_bdd i hi).mono fun ω hω ↦ by
      dsimp [f]; rw [hclamp_eq hω]
  rwa [hL, hR] at h_prod_le

/-- **Moment generating function sub-multiplicativity for negatively associated sums**: under the
hypotheses of `IsNegAssociated.integral_exp_mul_sum_le_prod`,
`mgf (fun ω ↦ ∑ i ∈ s, Y i ω) P θ ≤ ∏ i ∈ s, mgf (Y i) P θ`. -/
theorem IsNegAssociated.mgf_sum_le_prod_mgf {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hY : IsNegAssociated Y P)
    {s : Finset ι} (hY_meas : ∀ i ∈ s, AEMeasurable (Y i) P) {a b : ι → ℝ}
    (hY_bdd : ∀ i ∈ s, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (a i) (b i)) (θ : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, Y i ω) P θ ≤ ∏ i ∈ s, mgf (Y i) P θ :=
  hY.integral_exp_mul_sum_le_prod hY_meas hY_bdd θ

/-- Pointwise-`Finset.sum` variant of `IsNegAssociated.mgf_sum_le_prod_mgf`:
`mgf (∑ i ∈ s, Y i) P θ ≤ ∏ i ∈ s, mgf (Y i) P θ`. -/
theorem IsNegAssociated.mgf_finsetSum_le_prod_mgf {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hY : IsNegAssociated Y P)
    {s : Finset ι} (hY_meas : ∀ i ∈ s, AEMeasurable (Y i) P) {a b : ι → ℝ}
    (hY_bdd : ∀ i ∈ s, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (a i) (b i)) (θ : ℝ) :
    mgf (∑ i ∈ s, Y i) P θ ≤ ∏ i ∈ s, mgf (Y i) P θ := by
  rw [mgf_congr (Eventually.of_forall fun ω ↦ Finset.sum_apply ω s Y)]
  exact hY.mgf_sum_le_prod_mgf hY_meas hY_bdd θ

/-- **Multinomial sub-sum MGF sub-multiplicativity**: for any finite category type `ι`, trial count
`n : ℕ`, probability vector `p : Convexity.StdSimplex ℝ≥0 ι`, subset `s : Finset ι`, and `θ : ℝ`,
`mgf (fun k ↦ ∑ i ∈ s, (k i : ℝ)) (multinomialMeasure n p) θ` is at most the product of the
coordinate moment generating functions. -/
theorem mgf_sum_cast_multinomialMeasure_le_prod {ι : Type*} [Fintype ι] (n : ℕ)
    (p : StdSimplex ℝ≥0 ι) (s : Finset ι) (θ : ℝ) :
    mgf (fun k : ι → ℕ ↦ ∑ i ∈ s, (k i : ℝ)) (TauCeti.Probability.multinomialMeasure n p) θ ≤
      ∏ i ∈ s, mgf (fun k : ι → ℕ ↦ (k i : ℝ)) (TauCeti.Probability.multinomialMeasure n p) θ := by
  let μ := TauCeti.Probability.multinomialMeasure n p
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n p
  have hsum_ae : ∀ᵐ k : ι → ℕ ∂μ, ∑ j, k j = n := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (s := {k : ι → ℕ | ∑ j, k j = n})
      MeasurableSet.of_discrete).mpr (TauCeti.Probability.multinomialMeasure_sum_eq n p)
  exact (isNegAssociated_cast_multinomialMeasure n p).mgf_sum_le_prod_mgf
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable) (a := fun _ ↦ 0) (b := fun _ ↦ (n : ℝ))
    (fun i _ ↦ hsum_ae.mono fun k hk ↦ ⟨Nat.cast_nonneg _,
      by exact_mod_cast (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j))
        (Finset.mem_univ i)).trans hk.le⟩) θ

end ProductAndMGFSubmultiplicativity

/-! ### Domain-authentic binary multinomial witness -/

section MultinomialWitness

open TauCeti.Probability

private lemma integral_exp_sum_mul_multinomialMeasure {ι : Type*} [Fintype ι] (n : ℕ)
    (p : StdSimplex ℝ≥0 ι) (θ : ι → ℝ) :
    ∫ k : ι → ℕ, Real.exp (∑ i, θ i * (k i : ℝ)) ∂multinomialMeasure n p =
      (∑ i, (p.weights i : ℝ) * Real.exp (θ i)) ^ n := by
  let v : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm θ
  have hmgf := mgf_inner_multinomial n p v 1
  rw [mgf, integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)] at hmgf
  simpa [v, inner_multinomialToEuclidean] using hmgf

/-- **Binary two-trial multinomial strict MGF sub-multiplicativity witness**: on `Fin 2` with `2`
trials and uniform weights `(1 / 2, 1 / 2)`, the cast count vector is negatively associated under
`TauCeti.Probability.multinomialMeasure 2 p` with strictly negative off-diagonal covariance
`-1 / 2 < 0` and strict exponential-moment sub-multiplicativity at `θ = 1`:
`∫ k, Real.exp ((k 0 : ℝ) + (k 1 : ℝ)) = Real.exp 2 < ((1 + Real.exp 1) / 2) ^ 4 =
(∫ k, Real.exp (k 0 : ℝ)) * (∫ k, Real.exp (k 1 : ℝ))`. -/
theorem exists_multinomial_mgf_strict_submultiplicative :
    ∃ p : StdSimplex ℝ≥0 (Fin 2),
      p.weights 0 = 1 / 2 ∧ p.weights 1 = 1 / 2 ∧
      IsNegAssociated (fun i (k : Fin 2 → ℕ) ↦ (k i : ℝ)) (multinomialMeasure 2 p) ∧
      cov[fun k : Fin 2 → ℕ ↦ (k 0 : ℝ), fun k ↦ (k 1 : ℝ); multinomialMeasure 2 p] = -1 / 2 ∧
      cov[fun k : Fin 2 → ℕ ↦ (k 0 : ℝ), fun k ↦ (k 1 : ℝ); multinomialMeasure 2 p] < 0 ∧
      ∫ k : Fin 2 → ℕ, Real.exp ((k 0 : ℝ) + (k 1 : ℝ)) ∂multinomialMeasure 2 p = Real.exp 2 ∧
      (∫ k : Fin 2 → ℕ, Real.exp (k 0 : ℝ) ∂multinomialMeasure 2 p) *
        (∫ k : Fin 2 → ℕ, Real.exp (k 1 : ℝ) ∂multinomialMeasure 2 p) =
        ((1 + Real.exp 1) / 2) ^ 4 ∧
      ∫ k : Fin 2 → ℕ, Real.exp ((k 0 : ℝ) + (k 1 : ℝ)) ∂multinomialMeasure 2 p <
        (∫ k : Fin 2 → ℕ, Real.exp (k 0 : ℝ) ∂multinomialMeasure 2 p) *
          (∫ k : Fin 2 → ℕ, Real.exp (k 1 : ℝ) ∂multinomialMeasure 2 p) := by
  let p : StdSimplex ℝ≥0 (Fin 2) :=
    StdSimplex.duple (0 : Fin 2) 1 (s := 1 / 2) (t := 1 / 2) bot_le bot_le
      (by ext; push_cast; norm_num)
  have hp0 : p.weights 0 = 1 / 2 := by simp [p]
  have hp1 : p.weights 1 = 1 / 2 := by simp [p]
  have hp0_real : (p.weights 0 : ℝ) = 1 / 2 := by rw [hp0]; push_cast; norm_num
  have hp1_real : (p.weights 1 : ℝ) = 1 / 2 := by rw [hp1]; push_cast; norm_num
  have hcov : cov[fun k : Fin 2 → ℕ ↦ (k 0 : ℝ), fun k ↦ (k 1 : ℝ); multinomialMeasure 2 p] =
      -1 / 2 := by
    rw [covariance_cast_apply_multinomialMeasure 2 p 0 1, hp0_real, hp1_real]; norm_num
  have hj : ∫ k : Fin 2 → ℕ, Real.exp ((k 0 : ℝ) + (k 1 : ℝ)) ∂multinomialMeasure 2 p =
      Real.exp 2 := by
    have h := integral_exp_sum_mul_multinomialMeasure 2 p (fun _ : Fin 2 ↦ 1)
    simp only [Fin.sum_univ_two, one_mul, hp0_real, hp1_real] at h
    rw [h, show (1 / 2 : ℝ) * Real.exp 1 + 1 / 2 * Real.exp 1 = Real.exp 1 by ring,
      sq, ← Real.exp_add]; norm_num
  have hm0 : ∫ k : Fin 2 → ℕ, Real.exp (k 0 : ℝ) ∂multinomialMeasure 2 p =
      ((1 + Real.exp 1) / 2) ^ 2 := by
    have h := integral_exp_sum_mul_multinomialMeasure 2 p ![1, 0]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      add_zero, Real.exp_zero, mul_one, hp0_real, hp1_real] at h
    rw [h]; ring
  have hm1 : ∫ k : Fin 2 → ℕ, Real.exp (k 1 : ℝ) ∂multinomialMeasure 2 p =
      ((1 + Real.exp 1) / 2) ^ 2 := by
    have h := integral_exp_sum_mul_multinomialMeasure 2 p ![0, 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
      zero_add, Real.exp_zero, mul_one, hp0_real, hp1_real] at h
    rw [h]; ring
  have hprod : (∫ k : Fin 2 → ℕ, Real.exp (k 0 : ℝ) ∂multinomialMeasure 2 p) *
      (∫ k : Fin 2 → ℕ, Real.exp (k 1 : ℝ) ∂multinomialMeasure 2 p) =
      ((1 + Real.exp 1) / 2) ^ 4 := by rw [hm0, hm1]; ring
  have hstrict : Real.exp 2 < ((1 + Real.exp 1) / 2) ^ 4 := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hdiff : 0 < ((Real.exp 1 - 1) / 2) ^ 2 := sq_pos_of_pos (by linarith)
    have hlt_sq : Real.exp 1 < ((1 + Real.exp 1) / 2) ^ 2 := by nlinarith
    rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [sq, ← Real.exp_add]; norm_num,
      show ((1 + Real.exp 1) / 2) ^ 4 = (((1 + Real.exp 1) / 2) ^ 2) ^ 2 by ring]
    exact pow_lt_pow_left₀ hlt_sq (Real.exp_pos 1).le two_ne_zero
  exact ⟨p, hp0, hp1, isNegAssociated_cast_multinomialMeasure 2 p, hcov, by linarith, hj, hprod,
    hj.symm ▸ hprod.symm ▸ hstrict⟩

end MultinomialWitness

end ProbabilityTheory
