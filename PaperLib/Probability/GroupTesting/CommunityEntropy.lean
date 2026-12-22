module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.GroupTesting.Hypergraph
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shannon Entropy and Infection-Count Concentration for Community Group Testing Priors

This module develops exact base-2 Shannon entropy formulas and second-moment concentration bounds
for hyperedge infection priors `𝒟 : PMF (Finset V)` in probabilistic group testing, proved
under standard Lean axioms:

1. Exact base-2 Shannon entropy of a single community
   (`ProbabilityTheory.pmfEntropyBase_singleCommunity`), general multi-community priors
   `ProbabilityTheory.communityInfectionPMF`
   (`ProbabilityTheory.pmfEntropyBase_communityInfectionPMF`), and symmetric equal-size
   community priors (`ProbabilityTheory.pmfEntropyBase_communityInfectionPMF_symmetric`), via the
   empty-community probability `ProbabilityTheory.communityEmptyProb`.
2. General Markov and Chebyshev upper-tail concentration inequalities for the infection count
   `|e*|` (`ProbabilityTheory.prob_card_ge_le_markov`, `ProbabilityTheory.prob_card_gt_le_markov`,
   `ProbabilityTheory.prob_abs_card_sub_ge_le_chebyshev`,
   `ProbabilityTheory.prob_card_gt_two_mul_le_chebyshev`,
   `ProbabilityTheory.prob_card_ge_two_mul_le_chebyshev`).
3. Exact infection-count variance and Chebyshev upper-tail concentration for independent priors
   (`ProbabilityTheory.variance_card_indepInfectionPMF`,
   `ProbabilityTheory.prob_card_gt_two_mul_indepInfectionPMF`) and community priors
   (`ProbabilityTheory.variance_card_communityInfectionPMF`,
   `ProbabilityTheory.variance_card_communityInfectionPMF_symmetric`,
   `ProbabilityTheory.prob_card_gt_two_mul_communityInfectionPMF_symmetric`).
4. Explicit non-degenerate `Fin 2 × Fin 2` symmetric community witness
   (`ProbabilityTheory.exists_symmetric_communityInfectionPMF_witness`).

## Main declarations

- `ProbabilityTheory.communityEmptyProb`, `ProbabilityTheory.communityEmptyProb_def`
- `ProbabilityTheory.pmfEntropyBase_singleCommunity`
- `ProbabilityTheory.pmfEntropyBase_communityInfectionPMF`
- `ProbabilityTheory.pmfEntropyBase_communityInfectionPMF_symmetric`
- `ProbabilityTheory.prob_card_ge_le_markov`, `ProbabilityTheory.prob_card_gt_le_markov`
- `ProbabilityTheory.prob_abs_card_sub_ge_le_chebyshev`
- `ProbabilityTheory.prob_card_gt_two_mul_le_chebyshev`
- `ProbabilityTheory.variance_card_indepInfectionPMF`,
  `ProbabilityTheory.prob_card_gt_two_mul_indepInfectionPMF`
- `ProbabilityTheory.variance_card_communityInfectionPMF`,
  `ProbabilityTheory.prob_card_gt_two_mul_communityInfectionPMF_symmetric`
- `ProbabilityTheory.exists_symmetric_communityInfectionPMF_witness`

## References

* Hesam Nikpey, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group Testing with General Correlation
  Using Hypergraphs*, arXiv:2412.17751 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Empty-community probability and single-community entropy algebra -/

section CommunityEntropy

/-- Probability that a community of size `M` with family infection probability `q` and
per-member conditional infection probability `p` produces no infected members:
$w = 1 - q + q (1 - p)^M$. -/
def communityEmptyProb (M : ℕ) (q p : ℝ) : ℝ :=
  1 - q + q * (1 - p) ^ M

/-- Definitional unfolding of `communityEmptyProb`. -/
@[simp, grind =] lemma communityEmptyProb_def (M : ℕ) (q p : ℝ) :
    communityEmptyProb M q p = 1 - q + q * (1 - p) ^ M := by rfl

/-- Nonnegativity of `communityEmptyProb` for `q, p ∈ [0, 1]`. -/
lemma communityEmptyProb_nonneg (M : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp1 : p ≤ 1) : 0 ≤ communityEmptyProb M q p := by
  rw [communityEmptyProb_def]
  exact add_nonneg (sub_nonneg.mpr hq1) (mul_nonneg hq0 (pow_nonneg (sub_nonneg.mpr hp1) M))

/-- Upper bound `communityEmptyProb M q p ≤ 1` for `q, p ∈ [0, 1]`. -/
lemma communityEmptyProb_le_one (M : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : communityEmptyProb M q p ≤ 1 := by
  rw [communityEmptyProb_def]
  have hpow : (1 - p) ^ M ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)
  nlinarith

private lemma negMulLog_add_negMulLog (a b : ℝ) :
    Real.negMulLog a + Real.negMulLog b =
      Real.negMulLog (a + b) + (a + b) * Real.binEntropy (a / (a + b)) := by
  by_cases hw : a + b = 0
  · have hb : b = -a := by linarith
    subst hb
    simp only [add_neg_cancel, Real.negMulLog_zero, div_zero, zero_mul, add_zero]
    simp [Real.negMulLog_def, Real.log_neg_eq_log]
  · have h1 : 1 - a / (a + b) = b / (a + b) := by
      field_simp [hw]
      ring
    have ha : Real.negMulLog a =
        (a / (a + b)) * Real.negMulLog (a + b) + (a + b) * Real.negMulLog (a / (a + b)) := by
      have hm := Real.negMulLog_mul (a + b) (a / (a + b))
      rwa [mul_div_cancel₀ a hw] at hm
    have hb : Real.negMulLog b =
        (b / (a + b)) * Real.negMulLog (a + b) + (a + b) * Real.negMulLog (b / (a + b)) := by
      have hm := Real.negMulLog_mul (a + b) (b / (a + b))
      rwa [mul_div_cancel₀ b hw] at hm
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1, ha, hb]
    have hcoeff : a / (a + b) + b / (a + b) = 1 := by
      rw [← add_div, div_self hw]
    calc
      (a / (a + b) * Real.negMulLog (a + b) + (a + b) * Real.negMulLog (a / (a + b))) +
          (b / (a + b) * Real.negMulLog (a + b) + (a + b) * Real.negMulLog (b / (a + b)))
        = (a / (a + b) + b / (a + b)) * Real.negMulLog (a + b) +
            (a + b) * (Real.negMulLog (a / (a + b)) + Real.negMulLog (b / (a + b))) := by ring
      _ = Real.negMulLog (a + b) +
            (a + b) * (Real.negMulLog (a / (a + b)) + Real.negMulLog (b / (a + b))) := by
          rw [hcoeff, one_mul]

private lemma sum_powerset_ite_prod_local {V : Type*} [DecidableEq V] (s : Finset V)
    (f g : V → ℝ) :
    ∑ e ∈ s.powerset, (∏ v ∈ s, if v ∈ e then f v else g v) = ∏ v ∈ s, (f v + g v) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hes : e ⊆ s := Finset.mem_powerset.mp he
  have h1 : ∏ v ∈ s, (if v ∈ e then f v else g v) =
      (∏ v ∈ s.filter (· ∈ e), f v) * ∏ v ∈ s.filter (· ∉ e), g v := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (· ∈ e) (fun v ↦ if v ∈ e then f v else g v)]
    congr 1
    · refine Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    · refine Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
  rw [h1]
  have hf : s.filter (· ∈ e) = e := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hes h, h⟩⟩
  have hg : s.filter (· ∉ e) = s \ e := by
    ext v
    simp [Finset.mem_sdiff]
  rw [hf, hg]

private lemma prod_ite_eq_pow_mul_pow {V : Type*} [DecidableEq V] {F e : Finset V} (he : e ⊆ F)
    (p : ℝ) :
    (∏ v ∈ F, if v ∈ e then p else 1 - p) = p ^ e.card * (1 - p) ^ (F.card - e.card) := by
  rw [← Finset.prod_filter_mul_prod_filter_not F (· ∈ e) (fun v ↦ if v ∈ e then p else 1 - p)]
  have hf : F.filter (· ∈ e) = e := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨he h, h⟩⟩
  have hg : F.filter (· ∉ e) = F \ e := by
    ext v
    simp [Finset.mem_sdiff]
  have h1 : ∏ v ∈ F.filter (· ∈ e), (if v ∈ e then p else 1 - p) = p ^ e.card := by
    calc
      ∏ v ∈ F.filter (· ∈ e), (if v ∈ e then p else 1 - p)
          = ∏ _v ∈ F.filter (· ∈ e), p :=
        Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      _ = p ^ e.card := by rw [hf, Finset.prod_const]
  have h2 : ∏ v ∈ F.filter (· ∉ e), (if v ∈ e then p else 1 - p) =
      (1 - p) ^ (F.card - e.card) := by
    calc
      ∏ v ∈ F.filter (· ∉ e), (if v ∈ e then p else 1 - p)
          = ∏ _v ∈ F.filter (· ∉ e), (1 - p) :=
        Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      _ = (1 - p) ^ (F.card - e.card) := by
        rw [hg, Finset.prod_const, Finset.card_sdiff_of_subset he]
  rw [h1, h2]

private lemma sum_powerset_negMulLog_prod {V : Type*} [DecidableEq V] (F : Finset V) (p : ℝ) :
    ∑ e ∈ F.powerset, Real.negMulLog (∏ v ∈ F, if v ∈ e then p else 1 - p) =
      (F.card : ℝ) * Real.binEntropy p := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : ∑ e ∈ s.powerset.image (insert a),
          Real.negMulLog (∏ v ∈ insert a s, if v ∈ e then p else 1 - p) =
          ∑ e ∈ s.powerset,
            Real.negMulLog (p * ∏ v ∈ s, if v ∈ e then p else 1 - p) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.prod_insert has]
          simp only [Finset.mem_insert_self, ↓reduceIte]
          congr 2
          refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hva : v ≠ a := fun h ↦ has (h ▸ hv)
          simp [hva]
        · intro e₁ he₁ e₂ he₂ heq
          have ha₁ : a ∉ e₁ := fun h ↦ has (Finset.mem_powerset.mp he₁ h)
          have ha₂ : a ∉ e₂ := fun h ↦ has (Finset.mem_powerset.mp he₂ h)
          have heq' := congrArg (Finset.erase · a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using heq'
      have hnon : ∑ e ∈ s.powerset,
          Real.negMulLog (∏ v ∈ insert a s, if v ∈ e then p else 1 - p) =
          ∑ e ∈ s.powerset,
            Real.negMulLog ((1 - p) * ∏ v ∈ s, if v ∈ e then p else 1 - p) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hae : a ∉ e := fun h ↦ has (Finset.mem_powerset.mp he h)
        rw [Finset.prod_insert has]
        simp only [hae, ↓reduceIte]
      rw [hnon, himg, ← Finset.sum_add_distrib]
      have hterm : ∀ e ∈ s.powerset,
          Real.negMulLog ((1 - p) * ∏ v ∈ s, if v ∈ e then p else 1 - p) +
              Real.negMulLog (p * ∏ v ∈ s, if v ∈ e then p else 1 - p) =
            (∏ v ∈ s, if v ∈ e then p else 1 - p) * Real.binEntropy p +
              Real.negMulLog (∏ v ∈ s, if v ∈ e then p else 1 - p) := fun e _ ↦ by
        rw [Real.negMulLog_mul, Real.negMulLog_mul,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_powerset_ite_prod_local]
      have hprod1 : ∏ _v ∈ s, (p + (1 - p)) = (1 : ℝ) := by simp
      rw [hprod1, one_mul, ih, Finset.card_insert_of_notMem has, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₂ with ⟨e', _, rfl⟩
      exact has (Finset.mem_powerset.mp he₁ (Finset.mem_insert_self a e'))

/-- Natural-logarithm Shannon entropy formula for a single community on `F : Finset V`. -/
theorem sum_negMulLog_singleCommunity {V : Type*} [DecidableEq V] (F : Finset V)
    (q p : ℝ) (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    ∑ e ∈ F.powerset,
        Real.negMulLog (if e = ∅ then communityEmptyProb F.card q p
          else q * p ^ e.card * (1 - p) ^ (F.card - e.card)) =
      Real.binEntropy q + q * (F.card : ℝ) * Real.binEntropy p -
        communityEmptyProb F.card q p *
          Real.binEntropy ((1 - q) / communityEmptyProb F.card q p) := by
  let w := communityEmptyProb F.card q p
  have hw_split : Real.negMulLog w =
      Real.negMulLog (1 - q) + Real.negMulLog (q * (1 - p) ^ F.card) -
        w * Real.binEntropy ((1 - q) / w) := by
    have h := negMulLog_add_negMulLog (1 - q) (q * (1 - p) ^ F.card)
    have hsum : 1 - q + q * (1 - p) ^ F.card = w := by simp [w, communityEmptyProb_def]
    rw [hsum] at h
    linarith
  have hsum_split :
      ∑ e ∈ F.powerset,
          Real.negMulLog (if e = ∅ then w
            else q * p ^ e.card * (1 - p) ^ (F.card - e.card)) =
        (Real.negMulLog w - Real.negMulLog (q * (1 - p) ^ F.card)) +
          ∑ e ∈ F.powerset, Real.negMulLog (q * p ^ e.card * (1 - p) ^ (F.card - e.card)) := by
    have hempty : ∅ ∈ F.powerset := Finset.mem_powerset.mpr (Finset.empty_subset F)
    rw [← Finset.add_sum_erase F.powerset _ hempty]
    have hrest :
        ∑ e ∈ F.powerset.erase ∅,
            Real.negMulLog (if e = ∅ then w
              else q * p ^ e.card * (1 - p) ^ (F.card - e.card)) =
          ∑ e ∈ F.powerset.erase ∅,
            Real.negMulLog (q * p ^ e.card * (1 - p) ^ (F.card - e.card)) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : e ≠ ∅ := (Finset.mem_erase.mp he).1
      simp [hne]
    rw [hrest]
    conv_rhs => rw [← Finset.add_sum_erase F.powerset _ hempty]
    simp only [↓reduceIte, Finset.card_empty, pow_zero, mul_one, Nat.sub_zero]
    ring
  have hprod_sum :
      ∑ e ∈ F.powerset, Real.negMulLog (q * p ^ e.card * (1 - p) ^ (F.card - e.card)) =
        Real.negMulLog q + q * (F.card : ℝ) * Real.binEntropy p := by
    have hcongr : ∀ e ∈ F.powerset,
        Real.negMulLog (q * p ^ e.card * (1 - p) ^ (F.card - e.card)) =
          (∏ v ∈ F, if v ∈ e then p else 1 - p) * Real.negMulLog q +
            q * Real.negMulLog (∏ v ∈ F, if v ∈ e then p else 1 - p) := fun e he ↦ by
      rw [prod_ite_eq_pow_mul_pow (Finset.mem_powerset.mp he) p, mul_assoc, Real.negMulLog_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, sum_powerset_ite_prod_local, sum_powerset_negMulLog_prod]
    have hprod1 : ∏ _v ∈ F, (p + (1 - p)) = (1 : ℝ) := by simp
    rw [hprod1, one_mul, mul_assoc]
  have hbinq : Real.binEntropy q = Real.negMulLog q + Real.negMulLog (1 - q) :=
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub q
  rw [hsum_split, hw_split, hprod_sum, hbinq]
  dsimp only [w]
  ring

/-- Base-2 Shannon entropy formula for a single community on `F : Finset V`. -/
theorem pmfEntropyBase_singleCommunity {V : Type*} [DecidableEq V] (F : Finset V)
    (q p : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ e ∈ F.powerset,
        Real.negMulLog (if e = ∅ then communityEmptyProb F.card q p
          else q * p ^ e.card * (1 - p) ^ (F.card - e.card))) / Real.log 2 =
      Real.binEntropy q / Real.log 2 +
        q * (F.card : ℝ) * (Real.binEntropy p / Real.log 2) -
        communityEmptyProb F.card q p *
          (Real.binEntropy ((1 - q) / communityEmptyProb F.card q p) / Real.log 2) := by
  rw [sum_negMulLog_singleCommunity F q p hq0 hq1 hp0 hp1]
  ring

private lemma negMulLog_prod_finset_local {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℝ) :
    Real.negMulLog (∏ i ∈ s, u i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, u j) * Real.negMulLog (u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Real.negMulLog_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have herase : (insert a s).erase i = insert a (s.erase i) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      grind
    rw [herase, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

private lemma sum_finset_partition_prod_local {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (f : ι → Finset V → ℝ) :
    ∑ e : Finset V, (∏ j : ι, f j (e ∩ Finset.univ.filter (comm · = j))) =
      ∏ j : ι, ∑ T ∈ (Finset.univ.filter (comm · = j)).powerset, f j T := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij
    (fun (e : Finset V) _ ↦ fun j _ ↦ e ∩ Finset.univ.filter (comm · = j))
    ?_ ?_ ?_ ?_
  · intro e _
    exact Finset.mem_pi.mpr fun j _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_right
  · intro e₁ _ e₂ _ heq
    ext v
    have hv := congrFun (congrFun heq (comm v)) (Finset.mem_univ (comm v))
    have hmem : ∀ e : Finset V, v ∈ e ∩ Finset.univ.filter (comm · = comm v) ↔ v ∈ e := fun e ↦ by
      simp
    rw [← hmem e₁, ← hmem e₂, hv]
  · intro g hg
    have hg' := Finset.mem_pi.mp hg
    refine ⟨Finset.univ.biUnion fun j ↦ g j (Finset.mem_univ j), Finset.mem_univ _, ?_⟩
    funext j _
    ext v
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, hvk⟩, hcv⟩
      have hck : comm v = k :=
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (hg' k (Finset.mem_univ k)) hvk)).2
      exact (hck.symm.trans hcv) ▸ hvk
    · intro hvj
      exact ⟨⟨j, hvj⟩,
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (hg' j (Finset.mem_univ j)) hvj)).2⟩
  · intro e _
    exact (Finset.prod_attach (Finset.univ : Finset ι)
      (fun j ↦ f j (e ∩ Finset.univ.filter (comm · = j)))).symm

private def commBlockWeight {V : Type*} [DecidableEq V] (F : Finset V) (q p : ℝ)
    (T : Finset V) : ℝ :=
  if T = ∅ then communityEmptyProb F.card q p
  else q * p ^ T.card * (1 - p) ^ (F.card - T.card)

private lemma sum_commBlockWeight_powerset {V : Type*} [DecidableEq V] (F : Finset V) (q p : ℝ) :
    ∑ T ∈ F.powerset, commBlockWeight F q p T = 1 := by
  have hite : ∀ T ∈ F.powerset, commBlockWeight F q p T =
      (if T = ∅ then 1 - q else 0) +
        q * (∏ v ∈ F, if v ∈ T then p else 1 - p) := fun T hT ↦ by
    have hTF : T ⊆ F := Finset.mem_powerset.mp hT
    rw [commBlockWeight, prod_ite_eq_pow_mul_pow hTF p]
    by_cases hT0 : T = ∅
    · subst hT0
      simp [communityEmptyProb_def]
    · simp [hT0, mul_assoc]
  rw [Finset.sum_congr rfl hite, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_powerset_ite_prod_local]
  have hempty : ∑ T ∈ F.powerset, (if T = ∅ then (1 - q : ℝ) else 0) = 1 - q := by
    rw [Finset.sum_ite_eq']
    simp
  rw [hempty]
  simp [add_sub_cancel]

private lemma communityInfectionPMF_toReal_eq_prod_commBlockWeight {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q p : ι → ℝ) (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (e : Finset V) :
    (communityInfectionPMF comm q p hq hp e).toReal =
      ∏ j : ι, commBlockWeight (Finset.univ.filter (comm · = j)) (q j) (p j)
        (e ∩ Finset.univ.filter (comm · = j)) := by
  rw [communityInfectionPMF_toReal]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [commBlockWeight, communityEmptyProb]
  by_cases hne : (e ∩ Finset.univ.filter (comm · = j)).Nonempty
  · simp [hne, hne.ne_empty]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Exact base-2 Shannon entropy of a multi-community infection prior
`communityInfectionPMF comm q p hq hp`, decomposing additively over communities `j : ι`. -/
theorem pmfEntropyBase_communityInfectionPMF
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (communityInfectionPMF comm q p hq hp) =
      ∑ j : ι,
        (Real.binEntropy (q j) / Real.log 2 +
          q j * ((Finset.univ.filter (fun v ↦ comm v = j)).card : ℝ) *
            (Real.binEntropy (p j) / Real.log 2) -
          communityEmptyProb ((Finset.univ.filter (fun v ↦ comm v = j)).card) (q j) (p j) *
            (Real.binEntropy ((1 - q j) /
              communityEmptyProb ((Finset.univ.filter (fun v ↦ comm v = j)).card) (q j) (p j)) /
              Real.log 2)) := by
  rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat]
  let F : ι → Finset V := fun j ↦ Finset.univ.filter (fun v ↦ comm v = j)
  let W : ι → Finset V → ℝ := fun j T ↦ commBlockWeight (F j) (q j) (p j) T
  have hterm : ∀ e : Finset V,
      Real.negMulLog (communityInfectionPMF comm q p hq hp e).toReal =
        ∑ j : ι, (∏ k ∈ Finset.univ.erase j, W k (e ∩ F k)) *
          Real.negMulLog (W j (e ∩ F j)) := fun e ↦ by
    rw [communityInfectionPMF_toReal_eq_prod_commBlockWeight]
    exact negMulLog_prod_finset_local Finset.univ fun j ↦ W j (e ∩ F j)
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let f : ι → Finset V → ℝ := fun k T ↦
    if k = j then Real.negMulLog (W k T) else W k T
  have hfac : ∀ e : Finset V,
      (∏ k ∈ Finset.univ.erase j, W k (e ∩ F k)) * Real.negMulLog (W j (e ∩ F j)) =
        ∏ k : ι, f k (e ∩ F k) := fun e ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    congr 1
    · simp [f]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [f, hkj]
  simp_rw [hfac]
  rw [sum_finset_partition_prod_local comm f,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have htail : ∏ k ∈ Finset.univ.erase j, ∑ T ∈ (F k).powerset, f k T = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hcongr : ∑ T ∈ (F k).powerset, f k T = ∑ T ∈ (F k).powerset, W k T :=
      Finset.sum_congr rfl fun T _ ↦ by simp [f, hkj]
    rw [hcongr]
    exact sum_commBlockWeight_powerset (F k) (q k) (p k)
  rw [htail, mul_one]
  have hhead : ∑ T ∈ (F j).powerset, f j T =
      ∑ T ∈ (F j).powerset, Real.negMulLog (W j T) :=
    Finset.sum_congr rfl fun T _ ↦ by simp [f]
  rw [hhead]
  exact pmfEntropyBase_singleCommunity (F j) (q j) (p j) (hq j).1 (hq j).2 (hp j).1 (hp j).2

private lemma card_eq_mul_of_card_filter_eq {V ι : Type*}
    [Fintype V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) {M : ℕ}
    (hM : ∀ j : ι, (Finset.univ.filter (fun v ↦ comm v = j)).card = M) :
    Fintype.card V = Fintype.card ι * M := by
  classical
  have hsum : ∑ j : ι, (Finset.univ.filter (fun v ↦ comm v = j)).card = Fintype.card V := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := comm) (s := Finset.univ)
      (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
  rw [← hsum]
  simp [hM]

/-- Exact base-2 Shannon entropy of a symmetric community infection prior with uniform community
probability `q₀`, node probability `p₀`, and common community size `M`. -/
theorem pmfEntropyBase_communityInfectionPMF_symmetric
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q₀ p₀ : ℝ) {M : ℕ}
    (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (hM : ∀ j : ι, (Finset.univ.filter (fun v ↦ comm v = j)).card = M) :
    InformationTheory.pmfEntropyBase 2
        (communityInfectionPMF comm (fun _ ↦ q₀) (fun _ ↦ p₀)
          (fun _ ↦ ⟨hq0, hq1⟩) (fun _ ↦ ⟨hp0, hp1⟩)) =
      (Fintype.card ι : ℝ) * (Real.binEntropy q₀ / Real.log 2) +
        q₀ * (Fintype.card V : ℝ) * (Real.binEntropy p₀ / Real.log 2) -
        (Fintype.card ι : ℝ) * communityEmptyProb M q₀ p₀ *
          (Real.binEntropy ((1 - q₀) / communityEmptyProb M q₀ p₀) / Real.log 2) := by
  rw [pmfEntropyBase_communityInfectionPMF]
  have hterm : ∀ j : ι,
      Real.binEntropy q₀ / Real.log 2 +
          q₀ * ((Finset.univ.filter (fun v ↦ comm v = j)).card : ℝ) *
            (Real.binEntropy p₀ / Real.log 2) -
          communityEmptyProb ((Finset.univ.filter (fun v ↦ comm v = j)).card) q₀ p₀ *
            (Real.binEntropy ((1 - q₀) /
              communityEmptyProb ((Finset.univ.filter (fun v ↦ comm v = j)).card) q₀ p₀) /
              Real.log 2) =
        Real.binEntropy q₀ / Real.log 2 +
          q₀ * (M : ℝ) * (Real.binEntropy p₀ / Real.log 2) -
          communityEmptyProb M q₀ p₀ *
            (Real.binEntropy ((1 - q₀) / communityEmptyProb M q₀ p₀) / Real.log 2) :=
    fun j ↦ by rw [hM j]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardV : (Fintype.card V : ℝ) = (Fintype.card ι : ℝ) * (M : ℝ) := by
    exact_mod_cast card_eq_mul_of_card_filter_eq comm hM
  rw [hcardV]
  ring

end CommunityEntropy

/-! ### General Markov and Chebyshev concentration bounds for infection count -/

section ConcentrationGeneral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Markov upper-tail inequality for the infection count `|e*|` with threshold `t ≤ |e*|`. -/
theorem prob_card_ge_le_markov (𝒟 : PMF (Finset V)) {t : ℝ} (ht : 0 < t) :
    ∑ e : Finset V, (if t ≤ (e.card : ℝ) then (𝒟 e).toReal else 0) ≤
      expectedInfections 𝒟 / t := by
  rw [le_div_iff₀ ht, mul_comm, Finset.mul_sum, expectedInfections_eq_sum_card]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : t ≤ (e.card : ℝ)
  · simp only [he, ↓reduceIte]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left he ENNReal.toReal_nonneg
  · simp only [he, ↓reduceIte, mul_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- Markov upper-tail inequality for the infection count `|e*|` with strict threshold `t < |e*|`.
-/
theorem prob_card_gt_le_markov (𝒟 : PMF (Finset V)) {t : ℝ} (ht : 0 < t) :
    ∑ e : Finset V, (if t < (e.card : ℝ) then (𝒟 e).toReal else 0) ≤
      expectedInfections 𝒟 / t := by
  refine (Finset.sum_le_sum fun e _ ↦ ?_).trans (prob_card_ge_le_markov 𝒟 ht)
  by_cases hgt : t < (e.card : ℝ)
  · simp [hgt, hgt.le]
  · by_cases hge : t ≤ (e.card : ℝ) <;> simp [hgt, hge, ENNReal.toReal_nonneg]

/-- Chebyshev concentration inequality for `| |e*| - μ | ≥ t` under an arbitrary prior `𝒟`. -/
theorem prob_abs_card_sub_ge_le_chebyshev (𝒟 : PMF (Finset V)) {t : ℝ} (ht : 0 < t) :
    ∑ e : Finset V, (if t ≤ |(e.card : ℝ) - expectedInfections 𝒟| then (𝒟 e).toReal else 0) ≤
      (∑ e : Finset V, (𝒟 e).toReal * ((e.card : ℝ) - expectedInfections 𝒟) ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht), mul_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases he : t ≤ |(e.card : ℝ) - expectedInfections 𝒟|
  · simp only [he, ↓reduceIte]
    have hsq : t ^ 2 ≤ ((e.card : ℝ) - expectedInfections 𝒟) ^ 2 := by
      rw [← sq_abs ((e.card : ℝ) - expectedInfections 𝒟)]
      exact pow_le_pow_left₀ ht.le he 2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
  · simp only [he, ↓reduceIte, mul_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Chebyshev upper-tail bound `Pr(|e*| ≥ 2μ) ≤ Var(|e*|) / μ^2` for `μ > 0`. -/
theorem prob_card_ge_two_mul_le_chebyshev (𝒟 : PMF (Finset V))
    (hμ : 0 < expectedInfections 𝒟) :
    ∑ e : Finset V, (if 2 * expectedInfections 𝒟 ≤ (e.card : ℝ) then (𝒟 e).toReal else 0) ≤
      (∑ e : Finset V, (𝒟 e).toReal * ((e.card : ℝ) - expectedInfections 𝒟) ^ 2) /
        expectedInfections 𝒟 ^ 2 := by
  refine (Finset.sum_le_sum fun e _ ↦ ?_).trans (prob_abs_card_sub_ge_le_chebyshev 𝒟 hμ)
  by_cases he : 2 * expectedInfections 𝒟 ≤ (e.card : ℝ)
  · have habs : expectedInfections 𝒟 ≤ |(e.card : ℝ) - expectedInfections 𝒟| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    simp [he, habs]
  · simp only [he, ↓reduceIte]
    split_ifs <;> simp [ENNReal.toReal_nonneg]

/-- Chebyshev upper-tail bound `Pr(|e*| > 2μ) ≤ Var(|e*|) / μ^2` for `μ > 0`. -/
theorem prob_card_gt_two_mul_le_chebyshev (𝒟 : PMF (Finset V))
    (hμ : 0 < expectedInfections 𝒟) :
    ∑ e : Finset V, (if 2 * expectedInfections 𝒟 < (e.card : ℝ) then (𝒟 e).toReal else 0) ≤
      (∑ e : Finset V, (𝒟 e).toReal * ((e.card : ℝ) - expectedInfections 𝒟) ^ 2) /
        expectedInfections 𝒟 ^ 2 := by
  refine (Finset.sum_le_sum fun e _ ↦ ?_).trans (prob_card_ge_two_mul_le_chebyshev 𝒟 hμ)
  by_cases hgt : 2 * expectedInfections 𝒟 < (e.card : ℝ)
  · simp [hgt, hgt.le]
  · by_cases hge : 2 * expectedInfections 𝒟 ≤ (e.card : ℝ) <;>
      simp [hgt, hge, ENNReal.toReal_nonneg]

end ConcentrationGeneral

/-! ### Covariance decomposition, independent variance, and community variance -/

section VarianceComputation

private def pairInfectionProb {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : PMF (Finset V)) (v u : V) : ℝ :=
  ∑ e : Finset V, if v ∈ e ∧ u ∈ e then (𝒟 e).toReal else 0

private lemma pairInfectionProb_self {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : PMF (Finset V)) (v : V) :
    pairInfectionProb 𝒟 v v = nodeInfectionProb 𝒟 v := by
  simp [pairInfectionProb, nodeInfectionProb_def]

private lemma variance_card_eq_sum_cov {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : PMF (Finset V)) :
    ∑ e : Finset V, (𝒟 e).toReal * ((e.card : ℝ) - expectedInfections 𝒟) ^ 2 =
      ∑ v : V, ∑ u : V,
        (pairInfectionProb 𝒟 v u - nodeInfectionProb 𝒟 v * nodeInfectionProb 𝒟 u) := by
  let μ := expectedInfections 𝒟
  have hexpand :
      ∑ e : Finset V, (𝒟 e).toReal * ((e.card : ℝ) - μ) ^ 2 =
        (∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ) ^ 2) - μ ^ 2 := by
    have hterm : ∀ e ∈ (Finset.univ : Finset (Finset V)),
        (𝒟 e).toReal * ((e.card : ℝ) - μ) ^ 2 =
          (𝒟 e).toReal * (e.card : ℝ) ^ 2 -
            2 * μ * ((𝒟 e).toReal * (e.card : ℝ)) + μ ^ 2 * (𝒟 e).toReal := fun e _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← expectedInfections_eq_sum_card,
      𝒟.sum_toReal_eq_one]
    dsimp [μ]
    ring
  have hsecond :
      ∑ e : Finset V, (𝒟 e).toReal * (e.card : ℝ) ^ 2 =
        ∑ v : V, ∑ u : V, pairInfectionProb 𝒟 v u := by
    have hcard2 : ∀ e : Finset V,
        (𝒟 e).toReal * (e.card : ℝ) ^ 2 =
          ∑ v : V, ∑ u : V, (if v ∈ e ∧ u ∈ e then (𝒟 e).toReal else 0) := fun e ↦ by
      have hc : (e.card : ℝ) = ∑ v : V, if v ∈ e then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
          Finset.univ_inter, nsmul_eq_mul, mul_one]
      rw [sq, hc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hv : v ∈ e <;> by_cases hu : u ∈ e <;> simp [hv, hu]
    simp_rw [hcard2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
  have hmu2 : μ ^ 2 = ∑ v : V, ∑ u : V, nodeInfectionProb 𝒟 v * nodeInfectionProb 𝒟 u := by
    dsimp [μ]
    rw [sq, expectedInfections_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum _ _ _
  rw [hexpand, hsecond, hmu2]
  simp_rw [Finset.sum_sub_distrib]

private lemma sum_powerset_subset_ite_prod {V : Type*} [DecidableEq V]
    {S A : Finset V} (hAS : A ⊆ S) (f g : V → ℝ) :
    ∑ T ∈ S.powerset, (if A ⊆ T then ∏ x ∈ S, (if x ∈ T then f x else g x) else 0) =
      (∏ x ∈ A, f x) * ∏ x ∈ S \ A, (f x + g x) := by
  rw [← Finset.sum_filter]
  have hbij :
      ∑ T ∈ S.powerset.filter (A ⊆ ·), (∏ x ∈ S, if x ∈ T then f x else g x) =
        ∑ U ∈ (S \ A).powerset, (∏ x ∈ A, f x) * ∏ x ∈ S \ A, if x ∈ U then f x else g x := by
    refine Finset.sum_bij (fun T _ ↦ T \ A) ?_ ?_ ?_ ?_
    · intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hTS le_rfl)
    · intro T₁ hT₁ T₂ hT₂ heq
      have hA₁ : A ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
      have hA₂ : A ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.union_sdiff_of_subset hA₁, ← Finset.union_sdiff_of_subset hA₂, heq]
    · intro U hU
      have hUS : U ⊆ S \ A := Finset.mem_powerset.mp hU
      refine ⟨A ∪ U, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset hAS (hUS.trans Finset.sdiff_subset)),
          Finset.subset_union_left⟩, ?_⟩
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxA | hxU, hnxA⟩
        · exact False.elim (hnxA hxA)
        · exact hxU
      · intro hxU
        exact ⟨Or.inr hxU, (Finset.mem_sdiff.mp (hUS hxU)).2⟩
    · intro T hT
      have hAT : A ⊆ T := (Finset.mem_filter.mp hT).2
      rw [← Finset.prod_sdiff hAS, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        simp [hAT hx]
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
        simp [Finset.mem_sdiff, hxA]
  rw [hbij, ← Finset.mul_sum, sum_powerset_ite_prod_local]

private lemma pairInfectionProb_indepInfectionPMF_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) {v u : V} (hvu : v ≠ u) :
    pairInfectionProb (indepInfectionPMF p hp) v u = p v * p u := by
  rw [pairInfectionProb]
  have hcongr :
      ∑ e : Finset V, (if v ∈ e ∧ u ∈ e then (indepInfectionPMF p hp e).toReal else 0) =
        ∑ e ∈ (Finset.univ : Finset V).powerset,
          (if ({v, u} : Finset V) ⊆ e then ∏ x ∈ Finset.univ, if x ∈ e then p x else 1 - p x
            else 0) := by
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [indepInfectionPMF_toReal]
    have hsub : ({v, u} : Finset V) ⊆ e ↔ v ∈ e ∧ u ∈ e := by
      simp [Finset.insert_subset_iff]
    simp [hsub]
  rw [hcongr, sum_powerset_subset_ite_prod (Finset.subset_univ {v, u}) p (fun x ↦ 1 - p x)]
  have hprod1 : ∏ x ∈ ({v, u} : Finset V), p x = p v * p u := by
    rw [Finset.prod_pair hvu]
  have hprod2 : ∏ _x ∈ (Finset.univ : Finset V) \ {v, u}, (p _x + (1 - p _x)) = (1 : ℝ) := by
    simp
  rw [hprod1, hprod2, mul_one]

/-- Exact variance of the infection count `|e*|` under `indepInfectionPMF`:
$\mathrm{Var}(|e^*|) = \sum_{v \in V} p_v (1 - p_v)$. -/
theorem variance_card_indepInfectionPMF {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    ∑ e : Finset V,
        (indepInfectionPMF p hp e).toReal *
          ((e.card : ℝ) - expectedInfections (indepInfectionPMF p hp)) ^ 2 =
      ∑ v : V, p v * (1 - p v) := by
  rw [variance_card_eq_sum_cov]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  have hdiag :
      pairInfectionProb (indepInfectionPMF p hp) v v -
          nodeInfectionProb (indepInfectionPMF p hp) v *
            nodeInfectionProb (indepInfectionPMF p hp) v =
        p v * (1 - p v) := by
    rw [pairInfectionProb_self, nodeInfectionProb_indepInfectionPMF]
    ring
  have hoff :
      ∑ u ∈ Finset.univ.erase v,
          (pairInfectionProb (indepInfectionPMF p hp) v u -
            nodeInfectionProb (indepInfectionPMF p hp) v *
              nodeInfectionProb (indepInfectionPMF p hp) u) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have huv : v ≠ u := (Finset.mem_erase.mp hu).1.symm
    rw [pairInfectionProb_indepInfectionPMF_of_ne p hp huv,
      nodeInfectionProb_indepInfectionPMF, nodeInfectionProb_indepInfectionPMF, sub_self]
  rw [hdiag, hoff, add_zero]

/-- Upper bound $\mathrm{Var}(|e^*|) \le \mu$ for independent Bernoulli priors. -/
theorem variance_card_indepInfectionPMF_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    ∑ e : Finset V,
        (indepInfectionPMF p hp e).toReal *
          ((e.card : ℝ) - expectedInfections (indepInfectionPMF p hp)) ^ 2 ≤
      expectedInfections (indepInfectionPMF p hp) := by
  rw [variance_card_indepInfectionPMF, expectedInfections_indepInfectionPMF]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  exact mul_le_of_le_one_right (hp v).1 (by linarith [(hp v).1])

/-- Chebyshev concentration bound for `indepInfectionPMF`:
$\Pr(|e^*| > 2 \mu) \le 1 / \mu$ when $\mu = \sum_{v \in V} p_v > 0$. -/
theorem prob_card_gt_two_mul_indepInfectionPMF {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (hμ : 0 < ∑ v : V, p v) :
    ∑ e : Finset V,
        (if 2 * (∑ v : V, p v) < (e.card : ℝ) then (indepInfectionPMF p hp e).toReal else 0) ≤
      1 / (∑ v : V, p v) := by
  have hμ' : 0 < expectedInfections (indepInfectionPMF p hp) := by
    simpa [expectedInfections_indepInfectionPMF] using hμ
  have hcheb := prob_card_gt_two_mul_le_chebyshev (indepInfectionPMF p hp) hμ'
  have hvar := variance_card_indepInfectionPMF_le p hp
  have hdiv :
      (∑ e : Finset V,
          (indepInfectionPMF p hp e).toReal *
            ((e.card : ℝ) - expectedInfections (indepInfectionPMF p hp)) ^ 2) /
          expectedInfections (indepInfectionPMF p hp) ^ 2 ≤
        1 / expectedInfections (indepInfectionPMF p hp) := by
    calc
      (∑ e : Finset V,
          (indepInfectionPMF p hp e).toReal *
            ((e.card : ℝ) - expectedInfections (indepInfectionPMF p hp)) ^ 2) /
          expectedInfections (indepInfectionPMF p hp) ^ 2
        ≤ expectedInfections (indepInfectionPMF p hp) /
            expectedInfections (indepInfectionPMF p hp) ^ 2 :=
          div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = 1 / expectedInfections (indepInfectionPMF p hp) := by
          rw [sq, div_mul_eq_div_div, div_self hμ'.ne']
  have hfin := hcheb.trans hdiv
  simpa [expectedInfections_indepInfectionPMF] using hfin

private lemma sum_commBlockWeight_mem_powerset {V : Type*} [DecidableEq V]
    (F : Finset V) (q p : ℝ) {v : V} (hv : v ∈ F) :
    ∑ T ∈ F.powerset, (if v ∈ T then commBlockWeight F q p T else 0) = q * p := by
  have hcongr :
      ∑ T ∈ F.powerset, (if v ∈ T then commBlockWeight F q p T else 0) =
        q * ∑ T ∈ F.powerset,
          (if ({v} : Finset V) ⊆ T then ∏ x ∈ F, (if x ∈ T then p else 1 - p) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTF : T ⊆ F := Finset.mem_powerset.mp hT
    by_cases hvT : v ∈ T
    · have hne : T ≠ ∅ := Finset.ne_empty_of_mem hvT
      simp [hvT, commBlockWeight, hne, prod_ite_eq_pow_mul_pow hTF p, mul_assoc]
    · simp [hvT]
  rw [hcongr, sum_powerset_subset_ite_prod (Finset.singleton_subset_iff.mpr hv)
    (fun _ ↦ p) (fun _ ↦ 1 - p)]
  simp [add_sub_cancel]

private lemma sum_commBlockWeight_mem_pair_powerset {V : Type*} [DecidableEq V]
    (F : Finset V) (q p : ℝ) {v u : V} (hv : v ∈ F) (hu : u ∈ F) (hvu : v ≠ u) :
    ∑ T ∈ F.powerset, (if v ∈ T ∧ u ∈ T then commBlockWeight F q p T else 0) =
      q * p ^ 2 := by
  have hcongr :
      ∑ T ∈ F.powerset, (if v ∈ T ∧ u ∈ T then commBlockWeight F q p T else 0) =
        q * ∑ T ∈ F.powerset,
          (if ({v, u} : Finset V) ⊆ T then ∏ x ∈ F, (if x ∈ T then p else 1 - p) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTF : T ⊆ F := Finset.mem_powerset.mp hT
    by_cases hvuT : v ∈ T ∧ u ∈ T
    · have hne : T ≠ ∅ := Finset.ne_empty_of_mem hvuT.1
      have hsub : ({v, u} : Finset V) ⊆ T := by simp [Finset.insert_subset_iff, hvuT]
      simp [hvuT, hsub, commBlockWeight, hne, prod_ite_eq_pow_mul_pow hTF p, mul_assoc]
    · have hsub : ¬ ({v, u} : Finset V) ⊆ T := by simp [Finset.insert_subset_iff, hvuT]
      simp [hvuT, hsub]
  have hsubA : ({v, u} : Finset V) ⊆ F := by simp [Finset.insert_subset_iff, hv, hu]
  rw [hcongr, sum_powerset_subset_ite_prod hsubA (fun _ ↦ p) (fun _ ↦ 1 - p),
    Finset.prod_pair hvu]
  simp [sq, add_sub_cancel]

private lemma pairInfectionProb_community_same {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q p : ι → ℝ) (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    {v u : V} (hvu : v ≠ u) (hcomm : comm v = comm u) :
    pairInfectionProb (communityInfectionPMF comm q p hq hp) v u =
      q (comm v) * p (comm v) ^ 2 := by
  rw [pairInfectionProb]
  let j₀ := comm v
  let F : ι → Finset V := fun j ↦ Finset.univ.filter (comm · = j)
  let f : ι → Finset V → ℝ := fun j T ↦
    if j = j₀ then (if v ∈ T ∧ u ∈ T then commBlockWeight (F j) (q j) (p j) T else 0)
    else commBlockWeight (F j) (q j) (p j) T
  have heq : ∀ e : Finset V,
      (if v ∈ e ∧ u ∈ e then (communityInfectionPMF comm q p hq hp e).toReal else 0) =
        ∏ j : ι, f j (e ∩ F j) := fun e ↦ by
    rw [communityInfectionPMF_toReal_eq_prod_commBlockWeight]
    by_cases hvu_e : v ∈ e ∧ u ∈ e
    · simp only [hvu_e, and_self, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = j₀
      · subst hj
        have hvF : v ∈ e ∩ F j₀ :=
          Finset.mem_inter.mpr ⟨hvu_e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have huF : u ∈ e ∩ F j₀ :=
          Finset.mem_inter.mpr ⟨hvu_e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomm.symm⟩⟩
        simp only [f, ↓reduceIte, hvF, huF, and_self]
        rfl
      · simp only [f, hj, ↓reduceIte]
        rfl
    · simp only [hvu_e, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have hnot : ¬ (v ∈ e ∩ F j₀ ∧ u ∈ e ∩ F j₀) := fun h ↦
        hvu_e ⟨(Finset.mem_inter.mp h.1).1, (Finset.mem_inter.mp h.2).1⟩
      simp only [f, ↓reduceIte, hnot]
  simp_rw [heq]
  rw [sum_finset_partition_prod_local comm f,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hhead : ∑ T ∈ (F j₀).powerset, f j₀ T = q j₀ * p j₀ ^ 2 := by
    have hvF : v ∈ F j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have huF : u ∈ F j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomm.symm⟩
    simp only [f, ↓reduceIte]
    exact sum_commBlockWeight_mem_pair_powerset (F j₀) (q j₀) (p j₀) hvF huF hvu
  have htail : ∏ j ∈ Finset.univ.erase j₀, ∑ T ∈ (F j).powerset, f j T = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp only [f, hne, ↓reduceIte]
    exact sum_commBlockWeight_powerset (F j) (q j) (p j)
  rw [hhead, htail, mul_one]

private lemma pairInfectionProb_community_diff {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q p : ι → ℝ) (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    {v u : V} (hcomm : comm v ≠ comm u) :
    pairInfectionProb (communityInfectionPMF comm q p hq hp) v u =
      (q (comm v) * p (comm v)) * (q (comm u) * p (comm u)) := by
  rw [pairInfectionProb]
  let F : ι → Finset V := fun j ↦ Finset.univ.filter (comm · = j)
  let f : ι → Finset V → ℝ := fun j T ↦
    if j = comm v then (if v ∈ T then commBlockWeight (F j) (q j) (p j) T else 0)
    else if j = comm u then (if u ∈ T then commBlockWeight (F j) (q j) (p j) T else 0)
    else commBlockWeight (F j) (q j) (p j) T
  have heq : ∀ e : Finset V,
      (if v ∈ e ∧ u ∈ e then (communityInfectionPMF comm q p hq hp e).toReal else 0) =
        ∏ j : ι, f j (e ∩ F j) := fun e ↦ by
    rw [communityInfectionPMF_toReal_eq_prod_commBlockWeight]
    by_cases hvu_e : v ∈ e ∧ u ∈ e
    · simp only [hvu_e, and_self, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hjv : j = comm v
      · subst hjv
        have hvF : v ∈ e ∩ F (comm v) :=
          Finset.mem_inter.mpr ⟨hvu_e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        simp [f, F, hvF]
      · by_cases hju : j = comm u
        · subst hju
          have huF : u ∈ e ∩ F (comm u) :=
            Finset.mem_inter.mpr ⟨hvu_e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          simp [f, F, hjv, huF]
        · simp [f, F, hjv, hju]
    · simp only [hvu_e, ↓reduceIte]
      symm
      rcases not_and_or.mp hvu_e with hnv | hnu
      · refine Finset.prod_eq_zero (Finset.mem_univ (comm v)) ?_
        have hnot : v ∉ e ∩ F (comm v) := fun h ↦ hnv (Finset.mem_inter.mp h).1
        simp [f, hnot]
      · refine Finset.prod_eq_zero (Finset.mem_univ (comm u)) ?_
        have hnot : u ∉ e ∩ F (comm u) := fun h ↦ hnu (Finset.mem_inter.mp h).1
        simp [f, hcomm.symm, hnot]
  simp_rw [heq]
  rw [sum_finset_partition_prod_local comm f,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (comm v))]
  have hmem_u : comm u ∈ Finset.univ.erase (comm v) :=
    Finset.mem_erase.mpr ⟨hcomm.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hmem_u]
  have h1 : ∑ T ∈ (F (comm v)).powerset, f (comm v) T = q (comm v) * p (comm v) := by
    have hvF : v ∈ F (comm v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    simp only [f, ↓reduceIte]
    exact sum_commBlockWeight_mem_powerset (F (comm v)) (q (comm v)) (p (comm v)) hvF
  have h2 : ∑ T ∈ (F (comm u)).powerset, f (comm u) T = q (comm u) * p (comm u) := by
    have huF : u ∈ F (comm u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    simp only [f, hcomm.symm, ↓reduceIte]
    exact sum_commBlockWeight_mem_powerset (F (comm u)) (q (comm u)) (p (comm u)) huF
  have h3 : ∏ j ∈ (Finset.univ.erase (comm v)).erase (comm u), ∑ T ∈ (F j).powerset, f j T =
      1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hne_u : j ≠ comm u := (Finset.mem_erase.mp hj).1
    have hne_v : j ≠ comm v := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp only [f, hne_v, hne_u, ↓reduceIte]
    exact sum_commBlockWeight_powerset (F j) (q j) (p j)
  rw [h1, h2, h3, mul_one]

/-- Exact variance of the infection count `|e*|` under `communityInfectionPMF`:
$\mathrm{Var}(|e^*|) =
  \sum_{j \in \iota} q_j \bigl(|F_j| p_j (1 - p_j) + (1 - q_j) (|F_j| p_j)^2\bigr)$. -/
theorem variance_card_communityInfectionPMF
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q p : ι → ℝ)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ∑ e : Finset V,
        (communityInfectionPMF comm q p hq hp e).toReal *
          ((e.card : ℝ) - expectedInfections (communityInfectionPMF comm q p hq hp)) ^ 2 =
      ∑ j : ι,
        q j * (((Finset.univ.filter (fun v ↦ comm v = j)).card : ℝ) * p j * (1 - p j) +
          (1 - q j) * (((Finset.univ.filter (fun v ↦ comm v = j)).card : ℝ) * p j) ^ 2) := by
  let 𝒟 := communityInfectionPMF comm q p hq hp
  let F : ι → Finset V := fun j ↦ Finset.univ.filter (fun v ↦ comm v = j)
  let cov : V → V → ℝ := fun v u ↦
    pairInfectionProb 𝒟 v u - nodeInfectionProb 𝒟 v * nodeInfectionProb 𝒟 u
  change ∑ e : Finset V, (𝒟 e).toReal * ((e.card : ℝ) - expectedInfections 𝒟) ^ 2 = _
  rw [variance_card_eq_sum_cov]
  have hfib : ∑ v : V, ∑ u : V, cov v u =
      ∑ j : ι, ∑ v ∈ F j, ∑ u ∈ F j, cov v u := by
    have h1 : ∀ v : V, ∑ u : V, cov v u =
        ∑ u ∈ F (comm v), cov v u := fun v ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ (F (comm v)))]
      intro u _ hu
      have hne : comm v ≠ comm u := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
      simp only [cov, 𝒟, pairInfectionProb_community_diff comm q p hq hp hne,
        nodeInfectionProb_communityInfectionPMF, sub_self]
    simp_rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := comm) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(Finset.mem_filter.mp hv).2]
  change ∑ v : V, ∑ u : V, cov v u = _
  rw [hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcov_j : ∀ v ∈ F j, ∀ u ∈ F j,
      cov v u = (if v = u then q j * p j * (1 - p j) else 0) +
        q j * (1 - q j) * p j ^ 2 := fun v hv u hu ↦ by
    have hcv : comm v = j := (Finset.mem_filter.mp hv).2
    have hcu : comm u = j := (Finset.mem_filter.mp hu).2
    by_cases hvu : v = u
    · subst hvu
      simp only [cov, 𝒟, ↓reduceIte, pairInfectionProb_self,
        nodeInfectionProb_communityInfectionPMF, hcv]
      ring
    · simp only [cov, 𝒟, hvu, ↓reduceIte,
        pairInfectionProb_community_same comm q p hq hp hvu (hcv.trans hcu.symm),
        nodeInfectionProb_communityInfectionPMF, hcv, hcu]
      ring
  calc
    ∑ v ∈ F j, ∑ u ∈ F j, cov v u
      = ∑ v ∈ F j, ∑ u ∈ F j,
          ((if v = u then q j * p j * (1 - p j) else 0) + q j * (1 - q j) * p j ^ 2) :=
        Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun u hu ↦ hcov_j v hv u hu
    _ = (∑ v ∈ F j, ∑ u ∈ F j, if v = u then q j * p j * (1 - p j) else 0) +
          ∑ v ∈ F j, ∑ _u ∈ F j, q j * (1 - q j) * p j ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
    _ = ((F j).card : ℝ) * (q j * p j * (1 - p j)) +
          ((F j).card : ℝ) * (((F j).card : ℝ) * (q j * (1 - q j) * p j ^ 2)) := by
        congr 1
        · have hdiag : ∀ v ∈ F j,
              (∑ u ∈ F j, if v = u then q j * p j * (1 - p j) else 0) =
                q j * p j * (1 - p j) := fun v hv ↦ by
            rw [Finset.sum_ite_eq]
            simp [hv]
          rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
        · simp [Finset.sum_const, nsmul_eq_mul]
    _ = q j * (((F j).card : ℝ) * p j * (1 - p j) +
          (1 - q j) * (((F j).card : ℝ) * p j) ^ 2) := by ring

/-- Expected number of infections under a symmetric community prior with common size `M`. -/
theorem expectedInfections_communityInfectionPMF_symmetric
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q₀ p₀ : ℝ) {M : ℕ}
    (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (hM : ∀ j : ι, (Finset.univ.filter (fun v ↦ comm v = j)).card = M) :
    expectedInfections
        (communityInfectionPMF comm (fun _ ↦ q₀) (fun _ ↦ p₀)
          (fun _ ↦ ⟨hq0, hq1⟩) (fun _ ↦ ⟨hp0, hp1⟩)) =
      (Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀ := by
  rw [expectedInfections_communityInfectionPMF]
  have hterm : ∀ j : ι,
      q₀ * ((Finset.univ.filter (fun v ↦ comm v = j)).card : ℝ) * p₀ = q₀ * (M : ℝ) * p₀ :=
    fun j ↦ by rw [hM j]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Exact infection-count variance under a symmetric community prior with common size `M`. -/
theorem variance_card_communityInfectionPMF_symmetric
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q₀ p₀ : ℝ) {M : ℕ}
    (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (hM : ∀ j : ι, (Finset.univ.filter (fun v ↦ comm v = j)).card = M) :
    ∑ e : Finset V,
        (communityInfectionPMF comm (fun _ ↦ q₀) (fun _ ↦ p₀)
          (fun _ ↦ ⟨hq0, hq1⟩) (fun _ ↦ ⟨hp0, hp1⟩) e).toReal *
          ((e.card : ℝ) - expectedInfections
            (communityInfectionPMF comm (fun _ ↦ q₀) (fun _ ↦ p₀)
              (fun _ ↦ ⟨hq0, hq1⟩) (fun _ ↦ ⟨hp0, hp1⟩))) ^ 2 =
      (Fintype.card ι : ℝ) *
        (q₀ * ((M : ℝ) * p₀ * (1 - p₀) + (1 - q₀) * ((M : ℝ) * p₀) ^ 2)) := by
  rw [variance_card_communityInfectionPMF]
  have hterm : ∀ j : ι,
      q₀ * (((Finset.univ.filter (fun v ↦ comm v = j)).card : ℝ) * p₀ * (1 - p₀) +
          (1 - q₀) * (((Finset.univ.filter (fun v ↦ comm v = j)).card : ℝ) * p₀) ^ 2) =
        q₀ * ((M : ℝ) * p₀ * (1 - p₀) + (1 - q₀) * ((M : ℝ) * p₀) ^ 2) :=
    fun j ↦ by rw [hM j]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Variance upper bound $\mathrm{Var}(|e^*|) \le \mu (1 + M p_0)$ for symmetric community priors.
-/
theorem variance_card_communityInfectionPMF_symmetric_le
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q₀ p₀ : ℝ) {M : ℕ}
    (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (hM : ∀ j : ι, (Finset.univ.filter (fun v ↦ comm v = j)).card = M) :
    ∑ e : Finset V,
        (communityInfectionPMF comm (fun _ ↦ q₀) (fun _ ↦ p₀)
          (fun _ ↦ ⟨hq0, hq1⟩) (fun _ ↦ ⟨hp0, hp1⟩) e).toReal *
          ((e.card : ℝ) - expectedInfections
            (communityInfectionPMF comm (fun _ ↦ q₀) (fun _ ↦ p₀)
              (fun _ ↦ ⟨hq0, hq1⟩) (fun _ ↦ ⟨hp0, hp1⟩))) ^ 2 ≤
      (Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀ * (1 + (M : ℝ) * p₀) := by
  rw [variance_card_communityInfectionPMF_symmetric comm q₀ p₀ hq0 hq1 hp0 hp1 hM]
  have hinner :
      q₀ * ((M : ℝ) * p₀ * (1 - p₀) + (1 - q₀) * ((M : ℝ) * p₀) ^ 2) ≤
        q₀ * ((M : ℝ) * p₀ * 1 + 1 * ((M : ℝ) * p₀) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hq0
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg M) hp0)
    · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hmul :
      (Fintype.card ι : ℝ) * (q₀ * ((M : ℝ) * p₀ * (1 - p₀) + (1 - q₀) * ((M : ℝ) * p₀) ^ 2)) ≤
        (Fintype.card ι : ℝ) * (q₀ * ((M : ℝ) * p₀ * 1 + 1 * ((M : ℝ) * p₀) ^ 2)) :=
    mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
  calc
    (Fintype.card ι : ℝ) * (q₀ * ((M : ℝ) * p₀ * (1 - p₀) + (1 - q₀) * ((M : ℝ) * p₀) ^ 2))
      ≤ (Fintype.card ι : ℝ) * (q₀ * ((M : ℝ) * p₀ * 1 + 1 * ((M : ℝ) * p₀) ^ 2)) := hmul
    _ = (Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀ * (1 + (M : ℝ) * p₀) := by ring

/-- Chebyshev concentration bound for symmetric community priors:
$\Pr(|e^*| > 2\mu) \le (1 + M p_0) / (|\iota| q_0 M p_0)$. -/
theorem prob_card_gt_two_mul_communityInfectionPMF_symmetric
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q₀ p₀ : ℝ) {M : ℕ}
    (hι : 0 < Fintype.card ι) (hM_pos : 0 < M)
    (hq0_pos : 0 < q₀) (hq1 : q₀ ≤ 1) (hp0_pos : 0 < p₀) (hp1 : p₀ ≤ 1)
    (hM : ∀ j : ι, (Finset.univ.filter (fun v ↦ comm v = j)).card = M) :
    ∑ e : Finset V,
        (if 2 * ((Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀) < (e.card : ℝ) then
          (communityInfectionPMF comm (fun _ ↦ q₀) (fun _ ↦ p₀)
            (fun _ ↦ ⟨hq0_pos.le, hq1⟩) (fun _ ↦ ⟨hp0_pos.le, hp1⟩) e).toReal
        else 0) ≤
      (1 + (M : ℝ) * p₀) / ((Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀) := by
  let 𝒟 := communityInfectionPMF comm (fun _ ↦ q₀) (fun _ ↦ p₀)
    (fun _ ↦ ⟨hq0_pos.le, hq1⟩) (fun _ ↦ ⟨hp0_pos.le, hp1⟩)
  have hμ_eq : expectedInfections 𝒟 = (Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀ :=
    expectedInfections_communityInfectionPMF_symmetric comm q₀ p₀ hq0_pos.le hq1 hp0_pos.le hp1 hM
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hμ_pos : 0 < expectedInfections 𝒟 := by
    rw [hμ_eq]
    positivity
  have hcheb := prob_card_gt_two_mul_le_chebyshev 𝒟 hμ_pos
  have hvar := variance_card_communityInfectionPMF_symmetric_le
    comm q₀ p₀ hq0_pos.le hq1 hp0_pos.le hp1 hM
  have hdiv :
      (∑ e : Finset V, (𝒟 e).toReal * ((e.card : ℝ) - expectedInfections 𝒟) ^ 2) /
          expectedInfections 𝒟 ^ 2 ≤
        (1 + (M : ℝ) * p₀) / ((Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀) := by
    calc
      (∑ e : Finset V, (𝒟 e).toReal * ((e.card : ℝ) - expectedInfections 𝒟) ^ 2) /
          expectedInfections 𝒟 ^ 2
        ≤ ((Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀ * (1 + (M : ℝ) * p₀)) /
            expectedInfections 𝒟 ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = (1 + (M : ℝ) * p₀) / ((Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀) := by
          rw [hμ_eq]
          have hne : (Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀ ≠ 0 := by positivity
          field_simp [hne]
  have hfin := hcheb.trans hdiv
  simpa [𝒟, hμ_eq] using hfin

/-- Split-denominator form of the symmetric community Chebyshev bound:
$\Pr(|e^*| > 2\mu) \le 1 / (|\iota| q_0 M p_0) + 1 / (|\iota| q_0)$. -/
theorem prob_card_gt_two_mul_communityInfectionPMF_symmetric_add
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (comm : V → ι) (q₀ p₀ : ℝ) {M : ℕ}
    (hι : 0 < Fintype.card ι) (hM_pos : 0 < M)
    (hq0_pos : 0 < q₀) (hq1 : q₀ ≤ 1) (hp0_pos : 0 < p₀) (hp1 : p₀ ≤ 1)
    (hM : ∀ j : ι, (Finset.univ.filter (fun v ↦ comm v = j)).card = M) :
    ∑ e : Finset V,
        (if 2 * ((Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀) < (e.card : ℝ) then
          (communityInfectionPMF comm (fun _ ↦ q₀) (fun _ ↦ p₀)
            (fun _ ↦ ⟨hq0_pos.le, hq1⟩) (fun _ ↦ ⟨hp0_pos.le, hp1⟩) e).toReal
        else 0) ≤
      1 / ((Fintype.card ι : ℝ) * q₀ * (M : ℝ) * p₀) + 1 / ((Fintype.card ι : ℝ) * q₀) := by
  refine (prob_card_gt_two_mul_communityInfectionPMF_symmetric comm q₀ p₀
    hι hM_pos hq0_pos hq1 hp0_pos hp1 hM).trans_eq ?_
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hne1 : (Fintype.card ι : ℝ) * q₀ ≠ 0 := by positivity
  have hne2 : (M : ℝ) * p₀ ≠ 0 := by positivity
  field_simp [hne1, hne2]

end VarianceComputation

/-! ### Non-degenerate symmetric community witness -/

section Witness

/-- Non-degenerate `Fin 2 × Fin 2` symmetric community prior (`q₀ = 1/2`, `p₀ = 1/2`, `M = 2`,
`F = 2`) witnessing the exact base-2 Shannon entropy and infection-count mean/variance formulas. -/
theorem exists_symmetric_communityInfectionPMF_witness :
    ∃ (𝒟 : PMF (Finset (Fin 2 × Fin 2))),
      expectedInfections 𝒟 = 1 ∧
      (∑ e : Finset (Fin 2 × Fin 2),
        (𝒟 e).toReal * ((e.card : ℝ) - expectedInfections 𝒟) ^ 2) = 1 ∧
      InformationTheory.pmfEntropyBase 2 𝒟 = 6 - (5 / 4) * (Real.log 5 / Real.log 2) := by
  have hq0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let 𝒟 := communityInfectionPMF (Prod.fst : Fin 2 × Fin 2 → Fin 2)
    (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))
    (fun _ ↦ ⟨hq0, hq1⟩) (fun _ ↦ ⟨hp0, hp1⟩)
  have hM : ∀ j : Fin 2,
      (Finset.univ.filter (fun v : Fin 2 × Fin 2 ↦ v.1 = j)).card = 2 := by
    intro j
    fin_cases j <;> decide
  refine ⟨𝒟, ?_, ?_, ?_⟩
  · rw [expectedInfections_communityInfectionPMF_symmetric Prod.fst (1 / 2) (1 / 2)
      hq0 hq1 hp0 hp1 hM]
    norm_num
  · rw [variance_card_communityInfectionPMF_symmetric Prod.fst (1 / 2) (1 / 2)
      hq0 hq1 hp0 hp1 hM]
    norm_num
  · rw [pmfEntropyBase_communityInfectionPMF_symmetric Prod.fst (1 / 2) (1 / 2)
      hq0 hq1 hp0 hp1 hM]
    have hw : communityEmptyProb 2 (1 / 2) (1 / 2) = 5 / 8 := by
      rw [communityEmptyProb_def]
      norm_num
    have hdiv : (1 - (1 / 2 : ℝ)) / (5 / 8) = 4 / 5 := by norm_num
    have hbin_half : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
      simp [one_div]
    have hbin_45 : Real.binEntropy (4 / 5 : ℝ) =
        -(8 / 5) * Real.log 2 + Real.log 5 := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num, Real.negMulLog_def]
      dsimp only
      have hlog45 : Real.log (4 / 5 : ℝ) = 2 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.log_pow]
        norm_num
      have hlog15 : Real.log (1 / 5 : ℝ) = -Real.log 5 := by
        rw [one_div, Real.log_inv]
      rw [hlog45, hlog15]
      ring
    have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [hw, hdiv, hbin_half, hbin_45]
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num
    field_simp [hlog2_ne]
    ring

end Witness

end ProbabilityTheory

end
