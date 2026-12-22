module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import PaperLib.Probability.CentralLimitTheorem.LeonovShiryaev

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import PaperLib.Probability.Moments.MultivariateCumulant.Basic
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Gaussian Hermite Cumulant Diagrams

This module proves the Gaussian Hermite no-self-loop cumulant diagram formula via partial-matching
expansion of probabilists' Hermite polynomials and the Leonov–Shiryaev product-cumulant identity
under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.PartialMatching`: partial matchings on a finite set `S` (pairwise
  disjoint two-element subsets of `S`).
* `PaperLib.ProbabilityTheory.aeval_hermite_eq_sum_partialMatching`: partial-matching expansion
  `H_n(x) = ∑_M (-1)^|M| x^(n - 2|M|)` for probabilists' Hermite polynomials.
* `PaperLib.ProbabilityTheory.jointCumulant_prod_hermite_eq_sum_noSelfLoop`: no-self-loop
  Gaussian Hermite cumulant diagram formula for centered unit-variance coordinate Gaussian vectors.

## References

* P. Breuer and P. Major, "Central limit theorems for non-linear functionals of Gaussian fields",
  *Journal of Multivariate Analysis* 13(3) (1983), 425–441.
  DOI: `10.1016/0047-259x(83)90019-2`.
* M. A. Arcones, "Limit theorems for nonlinear functionals of a stationary Gaussian sequence of
  vectors", *The Annals of Probability* 22(4) (1994), 2242–2274.
  DOI: `10.1214/aop/1176988503`.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics 192, Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139084659`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Partial-Matching Expansion of Probabilists' Hermite Polynomials -/

/-- A **partial matching** on a finite set `S`: a finite set `edges` of pairwise disjoint
two-element subsets of `S`. -/
@[ext] structure PartialMatching {α : Type*} [DecidableEq α] (S : Finset α) where
  /-- The finite set of matched two-element blocks. -/
  edges : Finset (Finset α)
  /-- Every matched block is a subset of `S`. -/
  subset_mem : ∀ e ∈ edges, e ⊆ S
  /-- Every matched block has cardinality `2`. -/
  card_eq_two : ∀ e ∈ edges, e.card = 2
  /-- Distinct matched blocks are pairwise disjoint. -/
  pairwiseDisjoint : (edges : Set (Finset α)).PairwiseDisjoint id

namespace PartialMatching

variable {α : Type*} [DecidableEq α] {S : Finset α}

instance instDecidableEq (S : Finset α) : DecidableEq (PartialMatching S) := fun M₁ M₂ ↦
  decidable_of_iff (M₁.edges = M₂.edges)
    ⟨fun h ↦ PartialMatching.ext h, fun h ↦ congrArg PartialMatching.edges h⟩

instance instFintype (S : Finset α) : Fintype (PartialMatching S) := by
  let P : Finset (Finset (Finset α)) :=
    S.powerset.powerset.filter fun E ↦
      (∀ e ∈ E, e.card = 2) ∧ ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → Disjoint e₁ e₂
  refine Fintype.ofEquiv P
    { toFun := fun ⟨E, hE⟩ ↦
        have hmem := Finset.mem_filter.mp hE
        { edges := E
          subset_mem := fun e he ↦ Finset.mem_powerset.mp (Finset.mem_powerset.mp hmem.1 he)
          card_eq_two := hmem.2.1
          pairwiseDisjoint := fun e₁ h₁ e₂ h₂ hne ↦ hmem.2.2 e₁ h₁ e₂ h₂ hne }
      invFun := fun M ↦
        ⟨M.edges, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr fun e he ↦ Finset.mem_powerset.mpr (M.subset_mem e he),
            M.card_eq_two, fun e₁ h₁ e₂ h₂ hne ↦ M.pairwiseDisjoint h₁ h₂ hne⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The vertices covered by a partial matching. -/
def covered (M : PartialMatching S) : Finset α := M.edges.biUnion id

/-- The vertices left unmatched by a partial matching. -/
def unmatched (M : PartialMatching S) : Finset α := S \ M.covered

private lemma covered_subset (M : PartialMatching S) : M.covered ⊆ S :=
  Finset.biUnion_subset.mpr fun e he ↦ M.subset_mem e he

private lemma card_covered (M : PartialMatching S) : M.covered.card = 2 * M.edges.card := by
  rw [covered, Finset.card_biUnion fun e₁ h₁ e₂ h₂ hne ↦ M.pairwiseDisjoint h₁ h₂ hne]
  change ∑ e ∈ M.edges, e.card = 2 * M.edges.card
  rw [Finset.sum_congr rfl fun e he ↦ M.card_eq_two e he]
  simp [mul_comm]

private lemma card_unmatched (M : PartialMatching S) :
    M.unmatched.card = S.card - 2 * M.edges.card := by
  rw [unmatched, Finset.card_sdiff_of_subset M.covered_subset, M.card_covered]

private lemma two_mul_card_le (M : PartialMatching S) : 2 * M.edges.card ≤ S.card := by
  rw [← M.card_covered]
  exact Finset.card_le_card M.covered_subset

private lemma eq_empty_of_card_le_one (hS : S.card ≤ 1) (M : PartialMatching S) :
    M.edges = ∅ := by
  have h := M.two_mul_card_le
  have h0 : M.edges.card = 0 := by omega
  exact Finset.card_eq_zero.mp h0

end PartialMatching

private lemma aeval_hermite_eq_sum_partialMatching_finset {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (S : Finset α), S.card = n → ∀ (x : ℝ),
      Polynomial.aeval x (Polynomial.hermite n) =
        ∑ M : PartialMatching S, (-1 : ℝ) ^ M.edges.card * x ^ (S.card - 2 * M.edges.card) := by
  intro n
  refine Nat.strongRecOn n fun m ih S hcard x ↦ ?_
  match m with
  | 0 =>
    have huniq : ∀ M : PartialMatching S, M = ⟨∅, by simp, by simp, by simp⟩ := fun M ↦
      PartialMatching.ext (M.eq_empty_of_card_le_one (by omega))
    rw [Finset.sum_eq_single ⟨∅, by simp, by simp, by simp⟩]
    · simp [hcard]
    · intro M _ hne; exact absurd (huniq M) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | 1 =>
    have huniq : ∀ M : PartialMatching S, M = ⟨∅, by simp, by simp, by simp⟩ := fun M ↦
      PartialMatching.ext (M.eq_empty_of_card_le_one (by omega))
    rw [Finset.sum_eq_single ⟨∅, by simp, by simp, by simp⟩]
    · simp [hcard]
    · intro M _ hne; exact absurd (huniq M) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | k + 2 =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haS⟩ := hSne
    let T : Finset α := S.erase a
    have hTcard : T.card = k + 1 := by
      rw [Finset.card_erase_of_mem haS, hcard]; omega
    rw [Polynomial.aeval_hermite_add_two x k]
    -- Split partial matchings of `S` according to whether `a` is matched or unmatched.
    have hsplit : (∑ M : PartialMatching S,
        (-1 : ℝ) ^ M.edges.card * x ^ (S.card - 2 * M.edges.card)) =
        (∑ M ∈ Finset.univ.filter fun M : PartialMatching S ↦ a ∉ M.covered,
          (-1 : ℝ) ^ M.edges.card * x ^ (S.card - 2 * M.edges.card)) +
        (∑ M ∈ Finset.univ.filter fun M : PartialMatching S ↦ a ∈ M.covered,
          (-1 : ℝ) ^ M.edges.card * x ^ (S.card - 2 * M.edges.card)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun M : PartialMatching S ↦ a ∈ M.covered), add_comm]
    rw [hsplit]
    -- Part 1: `a` is unmatched → bijection with `PartialMatching T`.
    have hpart1 : (∑ M ∈ Finset.univ.filter fun M : PartialMatching S ↦ a ∉ M.covered,
        (-1 : ℝ) ^ M.edges.card * x ^ (S.card - 2 * M.edges.card)) =
        x * Polynomial.aeval x (Polynomial.hermite (k + 1)) := by
      rw [ih (k + 1) (by omega) T hTcard x, Finset.mul_sum]
      refine Finset.sum_bij'
        (fun M hM ↦
          have ha_not : a ∉ M.covered := (Finset.mem_filter.mp hM).2
          { edges := M.edges
            subset_mem := fun e he z hz ↦ Finset.mem_erase.mpr
              ⟨fun hza ↦ ha_not (Finset.mem_biUnion.mpr ⟨e, he, hza ▸ hz⟩), M.subset_mem e he hz⟩
            card_eq_two := M.card_eq_two
            pairwiseDisjoint := M.pairwiseDisjoint })
        (fun M' _ ↦
          { edges := M'.edges
            subset_mem := fun e he ↦ (M'.subset_mem e he).trans (Finset.erase_subset a S)
            card_eq_two := M'.card_eq_two
            pairwiseDisjoint := M'.pairwiseDisjoint })
        (fun _ _ ↦ Finset.mem_univ _)
        (fun M' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by
          obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.mp h
          exact (Finset.mem_erase.mp (M'.subset_mem e he hae)).1 rfl⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun M hM ↦ ?_)
      have hle : 2 * M.edges.card ≤ T.card := by
        have ha_not : a ∉ M.covered := (Finset.mem_filter.mp hM).2
        have hsub : M.covered ⊆ T := fun z hz ↦ Finset.mem_erase.mpr
          ⟨fun hza ↦ ha_not (hza ▸ hz), M.covered_subset hz⟩
        rw [← M.card_covered]; exact Finset.card_le_card hsub
      have hexp : S.card - 2 * M.edges.card = (T.card - 2 * M.edges.card) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    -- Part 2: `a` is matched to a unique `b ∈ T` → bijection with `(b : T) × PartialMatch.
    have hpart2 : (∑ M ∈ Finset.univ.filter fun M : PartialMatching S ↦ a ∈ M.covered,
        (-1 : ℝ) ^ M.edges.card * x ^ (S.card - 2 * M.edges.card)) =
        -((k : ℝ) + 1) * Polynomial.aeval x (Polynomial.hermite k) := by
      have hpartner : ∀ M : PartialMatching S, a ∈ M.covered →
          ∃! b : α, b ∈ T ∧ {a, b} ∈ M.edges := by
        intro M hcov
        obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.mp hcov
        have hcard_e := M.card_eq_two e he
        obtain ⟨b, hba, heq⟩ : ∃ b, b ≠ a ∧ e = {a, b} := by
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard_e
          rcases Finset.mem_insert.mp hae with rfl | hv
          · exact ⟨v, huv.symm, rfl⟩
          · obtain rfl := Finset.mem_singleton.mp hv
            exact ⟨u, huv, Finset.pair_comm u a⟩
        have hbT : b ∈ T := Finset.mem_erase.mpr
          ⟨hba, M.subset_mem e he (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
        refine ⟨b, ⟨hbT, heq ▸ he⟩, fun b' ⟨_, hb'⟩ ↦ ?_⟩
        have heq_edges : ({a, b'} : Finset α) = {a, b} := by
          by_contra hne
          have hdisj := M.pairwiseDisjoint hb' (heq ▸ he) hne
          exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a _)
            (Finset.mem_insert_self a _)
        have hb'mem : b' ∈ ({a, b} : Finset α) :=
          heq_edges ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b')
        rcases Finset.mem_insert.mp hb'mem with hb'a | hb'b
        · have h2 := M.card_eq_two {a, b'} hb'
          rw [hb'a] at h2; simp at h2
        · exact Finset.mem_singleton.mp hb'b
      let bwd : ((b : T) × PartialMatching (T.erase b.val)) → PartialMatching S := fun p ↦
        have hab : a ≠ p.1.val := (Finset.mem_erase.mp p.1.property).1.symm
        { edges := insert {a, p.1.val} p.2.edges
          subset_mem := fun e he z hz ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · rcases Finset.mem_insert.mp hz with rfl | hzb
              · exact haS
              · exact Finset.mem_of_mem_erase ((Finset.mem_singleton.mp hzb) ▸ p.1.property)
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (p.2.subset_mem e he' hz))
          card_eq_two := fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact Finset.card_pair hab
            · exact p.2.card_eq_two e he'
          pairwiseDisjoint := by
            intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
              rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact absurd rfl hne
            · refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
              have hz_sub := p.2.subset_mem e₂ h₂' hz2
              rcases Finset.mem_insert.mp hz1 with rfl | hzb
              · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_sub)).1 rfl
              · exact (Finset.mem_erase.mp hz_sub).1 (Finset.mem_singleton.mp hzb)
            · refine Finset.disjoint_right.mpr fun z hz2 hz1 ↦ ?_
              have hz_sub := p.2.subset_mem e₁ h₁' hz1
              rcases Finset.mem_insert.mp hz2 with rfl | hzb
              · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_sub)).1 rfl
              · exact (Finset.mem_erase.mp hz_sub).1 (Finset.mem_singleton.mp hzb)
            · exact p.2.pairwiseDisjoint h₁' h₂' hne }
      have hsum_sigma :
          (∑ M ∈ Finset.univ.filter fun M : PartialMatching S ↦ a ∈ M.covered,
            (-1 : ℝ) ^ M.edges.card * x ^ (S.card - 2 * M.edges.card)) =
          ∑ p : (b : T) × PartialMatching (T.erase b.val),
            -((-1 : ℝ) ^ p.2.edges.card *
              x ^ ((T.erase p.1.val).card - 2 * p.2.edges.card)) := by
        refine Finset.sum_bij'
          (fun M hM ↦
            have hcov : a ∈ M.covered := (Finset.mem_filter.mp hM).2
            let b : α := (hpartner M hcov).choose
            have hb_spec : b ∈ T ∧ {a, b} ∈ M.edges := (hpartner M hcov).choose_spec.1
            ⟨⟨b, hb_spec.1⟩,
              { edges := M.edges.erase {a, b}
                subset_mem := fun e he z hz ↦ by
                  have heM : e ∈ M.edges := Finset.mem_of_mem_erase he
                  have hne : e ≠ {a, b} := (Finset.mem_erase.mp he).1
                  have hdisj := M.pairwiseDisjoint heM hb_spec.2 hne
                  have hza : z ≠ a := fun h ↦
                    Finset.disjoint_left.mp hdisj (h ▸ hz) (Finset.mem_insert_self a {b})
                  have hzb : z ≠ b := fun h ↦
                    Finset.disjoint_left.mp hdisj (h ▸ hz)
                      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
                  exact Finset.mem_erase.mpr
                    ⟨hzb, Finset.mem_erase.mpr ⟨hza, M.subset_mem e heM hz⟩⟩
                card_eq_two := fun e he ↦ M.card_eq_two e (Finset.mem_of_mem_erase he)
                pairwiseDisjoint := fun e₁ h₁ e₂ h₂ hne ↦
                  M.pairwiseDisjoint (Finset.mem_of_mem_erase h₁)
                    (Finset.mem_of_mem_erase h₂) hne }⟩)
          (fun p _ ↦ bwd p)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨{a, p.1.val}, Finset.mem_insert_self _ _,
              Finset.mem_insert_self a _⟩⟩)
          (fun M hM ↦ by
            have hcov : a ∈ M.covered := (Finset.mem_filter.mp hM).2
            have hb_spec := (hpartner M hcov).choose_spec.1
            exact PartialMatching.ext (Finset.insert_erase hb_spec.2))
          (fun p _ ↦ by
            have hcov' : a ∈ (bwd p).covered :=
              Finset.mem_biUnion.mpr ⟨{a, p.1.val}, Finset.mem_insert_self _ _,
                Finset.mem_insert_self a _⟩
            have huniq_b : (hpartner (bwd p) hcov').choose = p.1.val :=
              ((hpartner (bwd p) hcov').choose_spec.2 p.1.val
                ⟨p.1.property, Finset.mem_insert_self _ _⟩).symm
            have hnot_mem : {a, p.1.val} ∉ p.2.edges := fun h ↦ by
              have ha_in := p.2.subset_mem {a, p.1.val} h (Finset.mem_insert_self a _)
              exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_in)).1 rfl
            refine Sigma.ext (Subtype.ext huniq_b) ?_
            have hheq : ∀ {b₁ b₂ : T} (hb : b₁ = b₂) (M₁ : PartialMatching (T.erase b₁.val))
                (M₂ : PartialMatching (T.erase b₂.val)),
                M₁.edges = M₂.edges → HEq M₁ M₂ := by
              rintro b₁ _ rfl M₁ M₂ h; exact heq_of_eq (PartialMatching.ext h)
            refine hheq (Subtype.ext huniq_b) _ _ ?_
            change (insert {a, p.1.val} p.2.edges).erase {a, (hpartner (bwd p) hcov').choose} =
              p.2.edges
            rw [huniq_b, Finset.erase_insert hnot_mem])
          (fun M hM ↦ by
            have hcov : a ∈ M.covered := (Finset.mem_filter.mp hM).2
            set b := (hpartner M hcov).choose
            have hb_spec : b ∈ T ∧ {a, b} ∈ M.edges := (hpartner M hcov).choose_spec.1
            have hcard_er : (M.edges.erase {a, b}).card + 1 = M.edges.card :=
              Finset.card_erase_add_one hb_spec.2
            have hcard_Tb : (T.erase b).card = k := by
              rw [Finset.card_erase_of_mem hb_spec.1, hTcard]; omega
            change (-1 : ℝ) ^ M.edges.card * x ^ (S.card - 2 * M.edges.card) =
              -((-1 : ℝ) ^ (M.edges.erase {a, b}).card *
                x ^ ((T.erase b).card - 2 * (M.edges.erase {a, b}).card))
            have hexp : S.card - 2 * M.edges.card =
                (T.erase b).card - 2 * (M.edges.erase {a, b}).card := by omega
            rw [hexp, ← hcard_er, pow_succ]
            ring)
      rw [hsum_sigma, Fintype.sum_sigma]
      have hinner : ∀ b : T,
          (∑ M' : PartialMatching (T.erase b.val),
            -((-1 : ℝ) ^ M'.edges.card * x ^ ((T.erase b.val).card - 2 * M'.edges.card))) =
          -Polynomial.aeval x (Polynomial.hermite k) := fun b ↦ by
        rw [Finset.sum_neg_distrib,
          ← ih k (by omega) (T.erase b.val)
              (by rw [Finset.card_erase_of_mem b.property, hTcard]; omega) x]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hTcard, nsmul_eq_mul]
      push_cast; ring
    rw [hpart1, hpart2]; ring

/-- **Partial-matching expansion of probabilists' Hermite polynomials**: for every `n : ℕ` and
`x : ℝ`, `H_n(x) = ∑ M : PartialMatching (Finset.univ : Finset (Fin n)), (-1)^|M| x^(n - 2|M|)`.
-/
theorem aeval_hermite_eq_sum_partialMatching (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite n) =
      ∑ M : PartialMatching (Finset.univ : Finset (Fin n)),
        (-1 : ℝ) ^ M.edges.card * x ^ (n - 2 * M.edges.card) := by
  have h := aeval_hermite_eq_sum_partialMatching_finset n (Finset.univ : Finset (Fin n))
    (by simp) x
  simpa using h

/-! ### 2. No-Self-Loop Gaussian Hermite Cumulant Diagram Formula -/

private lemma memLp_finset_prod_of_forall_memLp {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset ι} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ S, ∀ k : ℕ, MemLp (f i) k P) :
    ∀ k : ℕ, MemLp (fun ω ↦ ∏ i ∈ S, f i ω) k P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simpa using memLp_const (1 : ℝ) (p := (k : ℝ≥0∞)) (μ := P)
  | @insert a s ha ih =>
    intro k
    have hmul_eq : (fun ω ↦ ∏ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω * ∏ i ∈ s, f i ω := funext fun ω ↦ Finset.prod_insert ha
    rw [hmul_eq]
    have hfa : MemLp (f a) ((2 * k : ℕ) : ℝ≥0∞) P := hf a (Finset.mem_insert_self a s) (2 * k)
    have hfs : MemLp (fun ω ↦ ∏ i ∈ s, f i ω) ((2 * k : ℕ) : ℝ≥0∞) P :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (2 * k)
    have hht : ENNReal.HolderTriple ((2 * k : ℕ) : ℝ≥0∞) ((2 * k : ℕ) : ℝ≥0∞) (k : ℝ≥0∞) := by
      rcases eq_or_ne k 0 with rfl | hk
      · constructor; simp
      · constructor
        have hpos : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk
        have htop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
        rw [Nat.cast_mul, Nat.cast_ofNat,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    exact hfa.fun_mul hfs

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ K ∈ S.powerset, (-1 : ℝ) ^ K.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union,
      ite_eq_right (Finset.insert_nonempty a s).ne_empty]
    · have h2 : ∑ K ∈ s.powerset.image (insert a), (-1 : ℝ) ^ K.card =
          -(∑ K ∈ s.powerset, (-1 : ℝ) ^ K.card) := by
        rw [Finset.sum_image, ← Finset.sum_neg_distrib]
        · refine Finset.sum_congr rfl fun K hK ↦ ?_
          have haK : a ∉ K := fun h ↦ ha (Finset.mem_powerset.mp hK h)
          rw [Finset.card_insert_of_notMem haK, pow_succ]; ring
        · intro K₁ hK₁ K₂ hK₂ heq
          have h1 : a ∉ K₁ := fun h ↦ ha (Finset.mem_powerset.mp hK₁ h)
          have h2 : a ∉ K₂ := fun h ↦ ha (Finset.mem_powerset.mp hK₂ h)
          have := congrArg (fun t ↦ t.erase a) heq
          rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
      rw [h2, add_neg_cancel]
    · refine Finset.disjoint_left.mpr fun K hK1 hK2 ↦ ?_
      obtain ⟨K', _, rfl⟩ := Finset.mem_image.mp hK2
      exact ha (Finset.mem_powerset.mp hK1 (Finset.mem_insert_self a K'))

private lemma jointCumulant_pair_eq_cov {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : α → Ω → ℝ} {x y : α} (hxy : x ≠ y)
    (hx : MemLp (W x) 2 P) (hy : MemLp (W y) 2 P) :
    jointCumulant ({x, y} : Finset α) W P = cov[W x, W y; P] := by
  rw [jointCumulant_pair hxy, covariance_eq_sub hx hy]; rfl


private lemma prod_hermite_eq_sum_sameCoord {p r : ℕ} (α : Fin p → Fin r → ℕ)
    (z : Fin p → Fin r → ℝ) (u : Fin p) :
    let Node := (u : Fin p) × (i : Fin r) × Fin (α u i)
    let rows : Fin p → Finset Node := fun v ↦ Finset.univ.filter fun x ↦ x.1 = v
    let I : Fin p → Finset (PartialMatching (Finset.univ : Finset Node)) := fun v ↦
      (Finset.univ.filter fun M ↦ ∀ e ∈ M.edges, e ⊆ rows v).filter fun M ↦
        ∀ e ∈ M.edges, ∀ x ∈ e, ∀ y ∈ e, x.2.1 = y.2.1
    ∏ i : Fin r, Polynomial.aeval (z u i) (Polynomial.hermite (α u i)) =
      ∑ M ∈ I u, (-1 : ℝ) ^ M.edges.card * ∏ x ∈ rows u \ M.covered, z x.1 x.2.1 := by
  intro Node rows I
  simp_rw [aeval_hermite_eq_sum_partialMatching]
  rw [Fintype.prod_sum]
  let emb : (i : Fin r) → Fin (α u i) ↪ Node := fun i ↦
    ⟨fun k ↦ ⟨u, i, k⟩, fun k₁ k₂ h ↦ by
      have h1 : (⟨i, k₁⟩ : (j : Fin r) × Fin (α u j)) = ⟨i, k₂⟩ := eq_of_heq (Sigma.ext_iff.mp h).2
      exact eq_of_heq (Sigma.ext_iff.mp h1).2⟩
  let toI : ((i : Fin r) → PartialMatching (Finset.univ : Finset (Fin (α u i)))) →
      PartialMatching (Finset.univ : Finset Node) := fun f ↦
    { edges := Finset.univ.biUnion fun i : Fin r ↦ (f i).edges.image (Finset.map (emb i))
      subset_mem := fun _ _ ↦ Finset.subset_univ _
      card_eq_two := fun e he ↦ by
        obtain ⟨i, _, he'⟩ := Finset.mem_biUnion.mp he
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he'
        rw [Finset.card_map, (f i).card_eq_two e₀ he₀]
      pairwiseDisjoint := by
        intro e₁ h₁ e₂ h₂ hne_e
        obtain ⟨i₁, _, h₁'⟩ := Finset.mem_biUnion.mp h₁
        obtain ⟨e₁₀, he₁₀, rfl⟩ := Finset.mem_image.mp h₁'
        obtain ⟨i₂, _, h₂'⟩ := Finset.mem_biUnion.mp h₂
        obtain ⟨e₂₀, he₂₀, rfl⟩ := Finset.mem_image.mp h₂'
        by_cases hi : i₁ = i₂
        · subst hi
          have hne₀ : e₁₀ ≠ e₂₀ := fun h ↦ hne_e (by rw [h])
          have hd := (f i₁).pairwiseDisjoint he₁₀ he₂₀ hne₀
          refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
          obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_map.mp hx1
          obtain ⟨k₂, hk₂, heqk⟩ := Finset.mem_map.mp hx2
          have : k₁ = k₂ := (emb i₁).injective heqk.symm
          exact Finset.disjoint_left.mp hd hk₁ (this ▸ hk₂)
        · refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
          obtain ⟨k₁, _, rfl⟩ := Finset.mem_map.mp hx1
          obtain ⟨k₂, _, heqk⟩ := Finset.mem_map.mp hx2
          exact hi (congrArg (fun y : Node ↦ y.2.1) heqk).symm }
  let ofI : PartialMatching (Finset.univ : Finset Node) →
      ((i : Fin r) → PartialMatching (Finset.univ : Finset (Fin (α u i)))) := fun M i ↦
    { edges := (M.edges.filter fun e ↦ e ⊆ rows u ∧ ∀ x ∈ e, x.2.1 = i).image
        fun e ↦ Finset.univ.filter fun k : Fin (α u i) ↦ (⟨u, i, k⟩ : Node) ∈ e
      subset_mem := fun _ _ ↦ Finset.subset_univ _
      card_eq_two := fun e' he' ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
        have heM : e ∈ M.edges := (Finset.mem_filter.mp he).1
        have hsub : e ⊆ rows u := (Finset.mem_filter.mp he).2.1
        have hei : ∀ x ∈ e, x.2.1 = i := (Finset.mem_filter.mp he).2.2
        have hmap_eq : (Finset.univ.filter fun k : Fin (α u i) ↦
            (⟨u, i, k⟩ : Node) ∈ e).map (emb i) = e := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact hk
          · intro hx
            have hxu : x.1 = u := (Finset.mem_filter.mp (hsub hx)).2
            have hxi : x.2.1 = i := hei x hx
            rcases x with ⟨u', i', k'⟩
            dsimp at hxu hxi; subst hxu; subst hxi
            exact ⟨k', hx, rfl⟩
        rw [← Finset.card_map (emb i), hmap_eq, M.card_eq_two e heM]
      pairwiseDisjoint := by
        intro e₁' h₁ e₂' h₂ hne'
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h₂
        have hne_e : e₁ ≠ e₂ := fun h ↦ hne' (by rw [h])
        have hd := M.pairwiseDisjoint (Finset.mem_filter.mp he₁).1
          (Finset.mem_filter.mp he₂).1 hne_e
        refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
        exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk2).2 }
  refine Finset.sum_bij' (fun f _ ↦ toI f) (fun M _ ↦ ofI M)
    (fun f _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun e he x hx ↦ by
        obtain ⟨i, _, he'⟩ := Finset.mem_biUnion.mp he
        obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
      fun e he x hx y hy ↦ by
        obtain ⟨i, _, he'⟩ := Finset.mem_biUnion.mp he
        obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨k₂, _, rfl⟩ := Finset.mem_map.mp hy
        rfl⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun f _ ↦ by
      funext i
      apply PartialMatching.ext
      ext e₀
      simp only [ofI, toI, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨⟨i', e₁, he₁, rfl⟩, _, hall⟩, rfl⟩
        have hne_e₁ : e₁.Nonempty := Finset.card_pos.mp (by rw [(f i').card_eq_two e₁ he₁]; omega)
        obtain ⟨k₀, hk₀⟩ := hne_e₁
        have hi' : i' = i := hall ⟨u, i', k₀⟩ (Finset.mem_map.mpr ⟨k₀, hk₀, rfl⟩)
        subst hi'
        have hfilt : (Finset.univ.filter fun k : Fin (α u i') ↦
            (⟨u, i', k⟩ : Node) ∈ e₁.map (emb i')) = e₁ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun ⟨k', hk', h⟩ ↦ (emb i').injective h ▸ hk', fun hk ↦ ⟨k, hk, rfl⟩⟩
        rwa [hfilt]
      · intro he₀
        refine ⟨e₀.map (emb i), ⟨⟨i, e₀, he₀, rfl⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx; rfl
        · ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun ⟨k', hk', h⟩ ↦ (emb i).injective h ▸ hk', fun hk ↦ ⟨k, hk, rfl⟩⟩)
    (fun M hM ↦ by
      have hMsub : ∀ e ∈ M.edges, e ⊆ rows u :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2
      have hMcoord : ∀ e ∈ M.edges, ∀ x ∈ e, ∀ y ∈ e, x.2.1 = y.2.1 :=
        (Finset.mem_filter.mp hM).2
      apply PartialMatching.ext
      ext e
      simp only [toI, ofI, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨i, _, ⟨e₁, ⟨he₁M, hsub₁, hall⟩, rfl⟩, rfl⟩
        have hmap_eq : (Finset.univ.filter fun k : Fin (α u i) ↦
            (⟨u, i, k⟩ : Node) ∈ e₁).map (emb i) = e₁ := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact hk
          · intro hx
            have hxu : x.1 = u := (Finset.mem_filter.mp (hsub₁ hx)).2
            have hxi : x.2.1 = i := hall x hx
            rcases x with ⟨u', i', k'⟩
            dsimp at hxu hxi; subst hxu; subst hxi
            exact ⟨k', hx, rfl⟩
        rwa [hmap_eq]
      · intro heM
        have hne_e : e.Nonempty := Finset.card_pos.mp (by rw [M.card_eq_two e heM]; omega)
        obtain ⟨x₀, hx₀⟩ := hne_e
        refine ⟨x₀.2.1, Finset.univ.filter fun k : Fin (α u x₀.2.1) ↦
            (⟨u, x₀.2.1, k⟩ : Node) ∈ e,
          ⟨e, ⟨heM, hMsub e heM, fun x hx ↦ hMcoord e heM x hx x₀ hx₀⟩, rfl⟩, ?_⟩
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx
          have hxu : x.1 = u := (Finset.mem_filter.mp (hMsub e heM hx)).2
          have hxi : x.2.1 = x₀.2.1 := hMcoord e heM x hx x₀ hx₀
          rcases x with ⟨u', i', k'⟩
          dsimp at hxu hxi; subst hxu; subst hxi
          exact ⟨k', hx, rfl⟩)
    (fun f _ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hcard_eq : (toI f).edges.card = ∑ i : Fin r, (f i).edges.card := by
        dsimp only [toI]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _
            fun e₁ e₂ h ↦ Finset.map_injective (emb i) h
        · intro i₁ _ i₂ _ hi
          refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
          obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h₂
          have hne_e₁ : e₁.Nonempty :=
            Finset.card_pos.mp (by rw [(f i₁).card_eq_two e₁ he₁]; omega)
          obtain ⟨k₁, hk₁⟩ := hne_e₁
          have hmem : (⟨u, i₁, k₁⟩ : Node) ∈ e₂.map (emb i₂) :=
            heq ▸ Finset.mem_map.mpr ⟨k₁, hk₁, rfl⟩
          obtain ⟨k₂, _, heqk⟩ := Finset.mem_map.mp hmem
          exact hi (congrArg (fun y : Node ↦ y.2.1) heqk).symm
      rw [hcard_eq]
      congr 1
      have hpart_sdiff : rows u \ (toI f).covered =
          Finset.univ.biUnion fun i : Fin r ↦
            ((Finset.univ : Finset (Fin (α u i))) \ (f i).covered).map (emb i) := by
        ext x
        simp only [Finset.mem_sdiff, rows, Finset.mem_filter, Finset.mem_univ, true_and,
          PartialMatching.covered, Finset.mem_biUnion, id_eq, Finset.mem_map, emb]
        constructor
        · rintro ⟨hxu, hnot⟩
          rcases x with ⟨u', i', k'⟩
          dsimp at hxu; subst hxu
          refine ⟨i', k', ?_, rfl⟩
          intro ⟨e₀, he₀, hk₀⟩
          exact hnot ⟨e₀.map (emb i'), Finset.mem_biUnion.mpr
            ⟨i', Finset.mem_univ _, Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩⟩,
            Finset.mem_map.mpr ⟨k', hk₀, rfl⟩⟩
        · rintro ⟨i', k', hk', rfl⟩
          refine ⟨rfl, fun ⟨e, he, hxe⟩ ↦ ?_⟩
          obtain ⟨i'', _, he''⟩ := Finset.mem_biUnion.mp he
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he''
          obtain ⟨k'', hk'', heqk⟩ := Finset.mem_map.mp hxe
          have hi_eq : i'' = i' := congrArg (fun y : Node ↦ y.2.1) heqk
          subst hi_eq
          have hk_eq : k'' = k' := (emb i'').injective heqk
          exact hk' ⟨e₀, he₀, hk_eq ▸ hk''⟩
      rw [hpart_sdiff, Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_map]
        have hconst : ∀ k ∈ (Finset.univ : Finset (Fin (α u i))) \ (f i).covered,
            z (emb i k).1 (emb i k).2.1 = z u i := fun _ _ ↦ rfl
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        have hcard_unm : ((Finset.univ : Finset (Fin (α u i))) \ (f i).covered).card =
            α u i - 2 * (f i).edges.card := by
          simpa [PartialMatching.unmatched] using (f i).card_unmatched
        rw [hcard_unm]
      · intro i₁ _ i₂ _ hi
        refine Finset.disjoint_left.mpr fun x h₁ h₂ ↦ ?_
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_map.mp h₁
        obtain ⟨k₂, _, heqk⟩ := Finset.mem_map.mp h₂
        exact hi (congrArg (fun y : Node ↦ y.2.1) heqk).symm)

private lemma sum_validM_eq_sum_goodPairs {p r : ℕ} (hp : 2 ≤ p) (α : Fin p → Fin r → ℕ)
    (rows : Fin p → Finset ((u : Fin p) × (i : Fin r) × Fin (α u i)))
    (hrows_def : ∀ u x, x ∈ rows u ↔ x.1 = u)
    (hdisj : Pairwise fun a b : Fin p ↦ Disjoint (rows a) (rows b))
    (hne : ∀ u : Fin p, (rows u).Nonempty)
    (w : Finset ((u : Fin p) × (i : Fin r) × Fin (α u i)) → ℝ)
    (hw_same : ∀ B, B.card = 2 → (∃ u : Fin p, B ⊆ rows u) →
      (∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x.2.1 = y.2.1) → w B = 1) :
    let Node := (u : Fin p) × (i : Fin r) × Fin (α u i)
    let ρ : Finpartition (Finset.univ.biUnion rows) := rowFinpartition rows hdisj hne
    let I : Fin p → Finset (PartialMatching (Finset.univ : Finset Node)) := fun u ↦
      (Finset.univ.filter fun M ↦ ∀ e ∈ M.edges, e ⊆ rows u).filter fun M ↦
        ∀ e ∈ M.edges, ∀ x ∈ e, ∀ y ∈ e, x.2.1 = y.2.1
    let ValidM : Finset (Fin p → PartialMatching (Finset.univ : Finset Node)) :=
      (Fintype.piFinset I).filter fun M ↦ ∀ u : Fin p, (rows u \ (M u).covered).Nonempty
    let GoodPairs : Finset (Finpartition (Finset.univ.biUnion rows)) :=
      ((Finset.univ.filter (IsIndecomposablePartition ρ)).filter fun π ↦
        ∀ B ∈ π.parts, B.card = 2).filter fun π ↦
        ∀ B ∈ π.parts, ∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x.2.1 = y.2.1
    let WithinRow (π : Finpartition (Finset.univ.biUnion rows)) : Finset (Finset Node) :=
      π.parts.filter fun B ↦ ∃ u : Fin p, B ⊆ rows u
    (∑ M : ValidM,
      ∑ ν ∈ ((Finset.univ.filter (IsIndecomposablePartition
          (rowFinpartition (fun u ↦ rows u \ (M.val u).covered)
            (fun _ _ hab ↦ (hdisj hab).mono Finset.sdiff_subset Finset.sdiff_subset)
            (Finset.mem_filter.mp M.property).2))).filter (fun ν ↦
          ∀ B ∈ ν.parts, B.card = 2)).filter (fun ν ↦
          ∀ B ∈ ν.parts, ∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x.2.1 = y.2.1),
        (-1 : ℝ) ^ (∑ u : Fin p, (M.val u).edges.card) * ∏ B ∈ ν.parts, w B) =
      ∑ π ∈ GoodPairs, (∏ B ∈ π.parts, w B) *
        ∑ K ∈ (WithinRow π).powerset, (-1 : ℝ) ^ K.card := by
  intro Node ρ I ValidM GoodPairs WithinRow
  let LeftSet (M : ValidM) :
      Finset (Finpartition (Finset.univ.biUnion fun u ↦ rows u \ (M.val u).covered)) :=
    ((Finset.univ.filter (IsIndecomposablePartition
        (rowFinpartition (fun u ↦ rows u \ (M.val u).covered)
          (fun a b hab ↦ (hdisj hab).mono Finset.sdiff_subset Finset.sdiff_subset)
          (Finset.mem_filter.mp M.property).2))).filter (fun ν ↦
        ∀ B ∈ ν.parts, B.card = 2)).filter (fun ν ↦
        ∀ B ∈ ν.parts, ∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x.2.1 = y.2.1)
  let LeftIdx := (M : ValidM) × LeftSet M
  let RightIdx := (π : GoodPairs) × { K : Finset (Finset Node) // K ∈ (WithinRow π.val).powerset }
  have hL : (∑ M : ValidM,
      ∑ ν ∈ LeftSet M,
        (-1 : ℝ) ^ (∑ u : Fin p, (M.val u).edges.card) * ∏ B ∈ ν.parts, w B) =
      ∑ x : LeftIdx, (-1 : ℝ) ^ (∑ u : Fin p,
          (x.1.val u).edges.card) * ∏ B ∈ x.2.val.parts, w B := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun M _ ↦ (Finset.sum_coe_sort (LeftSet M) _).symm
  have hR : (∑ π ∈ GoodPairs, (∏ B ∈ π.parts, w B) *
        ∑ K ∈ (WithinRow π).powerset, (-1 : ℝ) ^ K.card) =
      ∑ y : RightIdx, (-1 : ℝ) ^ y.2.val.card * ∏ B ∈ y.1.val.parts, w B := by
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort GoodPairs]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun K _ ↦ mul_comm _ _
  rw [hL, hR]
  let fwd : LeftIdx → RightIdx := fun ⟨⟨M, hM⟩, ⟨ν, hν⟩⟩ ↦
    have hν_ind : IsIndecomposablePartition (rowFinpartition (fun u ↦ rows u \ (M u).covered)
        (fun a b hab ↦ (hdisj hab).mono Finset.sdiff_subset Finset.sdiff_subset)
        (Finset.mem_filter.mp hM).2) ν :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hν).1).1).2
    have hν_card : ∀ B ∈ ν.parts, B.card = 2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hν).1).2
    have hν_coord : ∀ B ∈ ν.parts, ∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x.2.1 = y.2.1 :=
      (Finset.mem_filter.mp hν).2
    have hMI : ∀ u, M u ∈ I u := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM).1
    have hM_sub : ∀ u, ∀ e ∈ (M u).edges, e ⊆ rows u :=
      fun u ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hMI u)).1).2
    have hM_coord : ∀ u, ∀ e ∈ (M u).edges, ∀ x ∈ e, ∀ y ∈ e, x.2.1 = y.2.1 :=
      fun u ↦ (Finset.mem_filter.mp (hMI u)).2
    let K : Finset (Finset Node) := Finset.univ.biUnion fun u : Fin p ↦ (M u).edges
    let π : Finpartition (Finset.univ.biUnion rows) :=
      { parts := ν.parts ∪ K
        supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ h₁ B₂ h₂ hne_B ↦ by
          rcases Finset.mem_union.mp h₁ with h₁ν | h₁K <;>
            rcases Finset.mem_union.mp h₂ with h₂ν | h₂K
          · exact ν.disjoint h₁ν h₂ν hne_B
          · obtain ⟨u, _, hB₂u⟩ := Finset.mem_biUnion.mp h₂K
            refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
            obtain ⟨u', _, hxu'⟩ := Finset.mem_biUnion.mp (ν.le h₁ν hx1)
            have hxu : x ∈ rows u := hM_sub u B₂ hB₂u hx2
            have hu_eq : u' = u := by
              by_contra hne_u
              exact Finset.disjoint_left.mp (hdisj hne_u) (Finset.mem_sdiff.mp hxu').1 hxu
            subst hu_eq
            exact (Finset.mem_sdiff.mp hxu').2 (Finset.mem_biUnion.mpr ⟨B₂, hB₂u, hx2⟩)
          · obtain ⟨u, _, hB₁u⟩ := Finset.mem_biUnion.mp h₁K
            refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
            obtain ⟨u', _, hxu'⟩ := Finset.mem_biUnion.mp (ν.le h₂ν hx2)
            have hxu : x ∈ rows u := hM_sub u B₁ hB₁u hx1
            have hu_eq : u' = u := by
              by_contra hne_u
              exact Finset.disjoint_left.mp (hdisj hne_u) (Finset.mem_sdiff.mp hxu').1 hxu
            subst hu_eq
            exact (Finset.mem_sdiff.mp hxu').2 (Finset.mem_biUnion.mpr ⟨B₁, hB₁u, hx1⟩)
          · obtain ⟨u₁, _, hB₁u⟩ := Finset.mem_biUnion.mp h₁K
            obtain ⟨u₂, _, hB₂u⟩ := Finset.mem_biUnion.mp h₂K
            by_cases hu : u₁ = u₂
            · subst hu; exact (M u₁).pairwiseDisjoint hB₁u hB₂u hne_B
            · exact (hdisj hu).mono (hM_sub u₁ B₁ hB₁u) (hM_sub u₂ B₂ hB₂u)
        sup_parts := by
          rw [Finset.sup_union, ν.sup_parts]
          ext x
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_sdiff, Finset.mem_sup, id_eq, PartialMatching.covered, K]
          constructor
          · rintro (⟨u, hxu, _⟩ | ⟨B, ⟨u, hBu⟩, hxB⟩)
            · exact ⟨u, hxu⟩
            · exact ⟨u, hM_sub u B hBu hxB⟩
          · rintro ⟨u, hxu⟩
            by_cases hcov : ∃ B ∈ (M u).edges, x ∈ B
            · obtain ⟨B, hBu, hxB⟩ := hcov
              exact Or.inr ⟨B, ⟨u, hBu⟩, hxB⟩
            · exact Or.inl ⟨u, hxu, hcov⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_union, not_or]
          refine ⟨ν.bot_notMem, fun hK ↦ ?_⟩
          obtain ⟨u, _, h0⟩ := Finset.mem_biUnion.mp hK
          have := (M u).card_eq_two ∅ h0; simp at this }
    have hπ_good : π ∈ GoodPairs := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [isIndecomposablePartition_iff]
        intro E hEss hEne
        let rows' : Fin p → Finset Node := fun u ↦ rows u \ (M u).covered
        let E' : Finset (Finset Node) :=
          (Finset.univ.filter fun u : Fin p ↦ rows u ∈ E).image rows'
        have hdisj' : Pairwise fun a b : Fin p ↦ Disjoint (rows' a) (rows' b) :=
          fun a b hab ↦ (hdisj hab).mono Finset.sdiff_subset Finset.sdiff_subset
        have hne' : ∀ u : Fin p, (rows' u).Nonempty := (Finset.mem_filter.mp hM).2
        have hE'ne : E'.Nonempty := by
          obtain ⟨R₀, hR₀E⟩ := hEne
          have hR₀ρ : R₀ ∈ Finset.univ.image rows := by
            simpa [ρ, rowFinpartition_parts] using hEss.subset hR₀E
          obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hR₀ρ
          exact ⟨rows' u₀, Finset.mem_image.mpr
            ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR₀E⟩, rfl⟩⟩
        have hE'ss : E' ⊂ (rowFinpartition rows' hdisj' hne').parts := by
          rw [rowFinpartition_parts]
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro R hR
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hR
            exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
          · intro heq
            apply hEss.ne
            ext R
            constructor
            · exact fun h ↦ hEss.subset h
            · intro hR
              have hRim : R ∈ Finset.univ.image rows := by
                simpa [ρ, rowFinpartition_parts] using hR
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hRim
              have hru : rows' u ∈ E' := heq ▸ Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
              obtain ⟨u', hu', hrows_eq⟩ := Finset.mem_image.mp hru
              have hu_eq : u' = u := by
                by_contra hne_u
                obtain ⟨x, hx⟩ := hne' u'
                exact Finset.disjoint_left.mp (hdisj' hne_u) hx (hrows_eq ▸ hx)
              exact hu_eq ▸ (Finset.mem_filter.mp hu').2
        obtain ⟨B, hBν, ⟨x, hx⟩, ⟨y, hy⟩⟩ :=
          (isIndecomposablePartition_iff _ _).mp hν_ind E' hE'ss hE'ne
        refine ⟨B, Finset.mem_union_left K hBν, ?_, ?_⟩
        · obtain ⟨R', hR'E', hxR'⟩ := Finset.mem_sup.mp (Finset.mem_inter.mp hx).2
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hR'E'
          exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
            Finset.mem_sup.mpr ⟨rows u, (Finset.mem_filter.mp hu).2,
              (Finset.mem_sdiff.mp hxR').1⟩⟩⟩
        · refine ⟨y, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, fun hyE ↦ ?_⟩⟩
          obtain ⟨R, hRE, hyR⟩ := Finset.mem_sup.mp hyE
          have hRim : R ∈ Finset.univ.image rows := by
            simpa [ρ, rowFinpartition_parts] using hEss.subset hRE
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hRim
          obtain ⟨u', _, hyu'⟩ := Finset.mem_biUnion.mp (ν.le hBν (Finset.mem_sdiff.mp hy).1)
          have hu_eq : u' = u := by
            by_contra hne_u
            exact Finset.disjoint_left.mp (hdisj hne_u) (Finset.mem_sdiff.mp hyu').1 hyR
          subst hu_eq
          exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sup.mpr
            ⟨rows' u', Finset.mem_image.mpr
              ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRE⟩, rfl⟩, hyu'⟩)
      · intro B hB
        rcases Finset.mem_union.mp hB with hBν | hBK
        · exact hν_card B hBν
        · obtain ⟨u, _, hBu⟩ := Finset.mem_biUnion.mp hBK
          exact (M u).card_eq_two B hBu
      · intro B hB x hx y hy hrow
        rcases Finset.mem_union.mp hB with hBν | hBK
        · exact hν_coord B hBν x hx y hy hrow
        · obtain ⟨u, _, hBu⟩ := Finset.mem_biUnion.mp hBK
          exact hM_coord u B hBu x hx y hy
    have hK_mem : K ∈ (WithinRow π).powerset := Finset.mem_powerset.mpr fun B hBK ↦ by
      obtain ⟨u, _, hBu⟩ := Finset.mem_biUnion.mp hBK
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hBK, ⟨u, hM_sub u B hBu⟩⟩
    ⟨⟨π, hπ_good⟩, ⟨K, hK_mem⟩⟩
  let bwd : RightIdx → LeftIdx := fun ⟨⟨π, hπ⟩, ⟨K, hK⟩⟩ ↦
    have hπ_ind : IsIndecomposablePartition ρ π :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).1).2
    have hπ_card : ∀ B ∈ π.parts, B.card = 2 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
    have hπ_coord : ∀ B ∈ π.parts, ∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x.2.1 = y.2.1 :=
      (Finset.mem_filter.mp hπ).2
    have hK_sub : K ⊆ WithinRow π := Finset.mem_powerset.mp hK
    have hK_parts : K ⊆ π.parts := fun B hB ↦ (Finset.mem_filter.mp (hK_sub hB)).1
    let M : Fin p → PartialMatching (Finset.univ : Finset Node) := fun u ↦
      { edges := K.filter fun B ↦ B ⊆ rows u
        subset_mem := fun _ _ ↦ Finset.subset_univ _
        card_eq_two := fun B hB ↦ hπ_card B (hK_parts (Finset.mem_filter.mp hB).1)
        pairwiseDisjoint := fun B₁ h₁ B₂ h₂ hne_B ↦
          π.disjoint (hK_parts (Finset.mem_filter.mp h₁).1)
            (hK_parts (Finset.mem_filter.mp h₂).1) hne_B }
    have hM_ne : ∀ u : Fin p, (rows u \ (M u).covered).Nonempty := fun u ↦ by
      have hne_u' : ∃ u' : Fin p, u' ≠ u := by
        by_cases hu0 : u.val = 0
        · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
          have hv : (1 : ℕ) = u.val := congrArg Fin.val h; omega
        · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
          have hv : (0 : ℕ) = u.val := congrArg Fin.val h; omega
      obtain ⟨u', hu'⟩ := hne_u'
      have hss : ({rows u} : Finset (Finset Node)) ⊂ ρ.parts := by
        rw [show ρ.parts = Finset.univ.image rows from rowFinpartition_parts rows hdisj hne]
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩),
           fun heq ↦ ?_⟩
        have hmem : rows u' ∈ ({rows u} : Finset (Finset Node)) :=
          heq ▸ Finset.mem_image.mpr ⟨u', Finset.mem_univ _, rfl⟩
        have hreq : rows u' = rows u := Finset.mem_singleton.mp hmem
        obtain ⟨x, hx⟩ := hne u'
        exact Finset.disjoint_left.mp (hdisj hu') hx (hreq ▸ hx)
      obtain ⟨B, hBπ, ⟨x, hx⟩, ⟨y, hy⟩⟩ :=
        (isIndecomposablePartition_iff _ _).mp hπ_ind {rows u} hss (Finset.singleton_nonempty _)
      have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
      have hxu : x ∈ rows u := by simpa using (Finset.mem_inter.mp hx).2
      have hBnotK : B ∉ K := fun hBK ↦ by
        obtain ⟨v, hBv⟩ := (Finset.mem_filter.mp (hK_sub hBK)).2
        have hv_eq : v = u := by
          by_contra hne_v
          exact Finset.disjoint_left.mp (hdisj hne_v) (hBv hxB) hxu
        subst hv_eq
        have hyu : y ∈ rows v := hBv (Finset.mem_sdiff.mp hy).1
        exact (Finset.mem_sdiff.mp hy).2 (by simpa using hyu)
      refine ⟨x, Finset.mem_sdiff.mpr ⟨hxu, fun hcov ↦ ?_⟩⟩
      obtain ⟨B', hB'M, hxB'⟩ := Finset.mem_biUnion.mp hcov
      have hB'K : B' ∈ K := (Finset.mem_filter.mp hB'M).1
      have hBeq : B = B' := π.eq_of_mem_parts hBπ (hK_parts hB'K) hxB hxB'
      exact hBnotK (hBeq ▸ hB'K)
    have hM_valid : M ∈ ValidM := Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun u ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun B hB ↦ (Finset.mem_filter.mp hB).2⟩,
         fun B hB x hx y hy ↦ hπ_coord B (hK_parts (Finset.mem_filter.mp hB).1) x hx y hy
           (((hrows_def u x).mp ((Finset.mem_filter.mp hB).2 hx)).trans
            ((hrows_def u y).mp ((Finset.mem_filter.mp hB).2 hy)).symm)⟩,
       hM_ne⟩
    let ν : Finpartition (Finset.univ.biUnion fun u ↦ rows u \ (M u).covered) :=
      { parts := π.parts \ K
        supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ h₁ B₂ h₂ hne_B ↦
          π.disjoint (Finset.mem_sdiff.mp h₁).1 (Finset.mem_sdiff.mp h₂).1 hne_B
        sup_parts := by
          ext x
          simp only [Finset.mem_sup, id_eq, Finset.mem_sdiff, Finset.mem_biUnion,
            Finset.mem_univ, true_and, PartialMatching.covered]
          constructor
          · rintro ⟨B, ⟨hBπ, hBnotK⟩, hxB⟩
            obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp (π.le hBπ hxB)
            refine ⟨u, hxu, fun ⟨B', hB'M, hxB'⟩ ↦ ?_⟩
            have hB'K : B' ∈ K := (Finset.mem_filter.mp hB'M).1
            have hBeq : B = B' := π.eq_of_mem_parts hBπ (hK_parts hB'K) hxB hxB'
            exact hBnotK (hBeq ▸ hB'K)
          · rintro ⟨u, hxu, hnotcov⟩
            have hxU : x ∈ Finset.univ.biUnion rows :=
              Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hxu⟩
            refine ⟨π.part x, ⟨π.part_mem.mpr hxU, fun hKpart ↦ ?_⟩, π.mem_part_self.mpr hxU⟩
            obtain ⟨v, hBv⟩ := (Finset.mem_filter.mp (hK_sub hKpart)).2
            have hv_eq : v = u := by
              by_contra hne_v
              exact Finset.disjoint_left.mp (hdisj hne_v) (hBv (π.mem_part_self.mpr hxU)) hxu
            subst hv_eq
            exact hnotcov ⟨π.part x, Finset.mem_filter.mpr ⟨hKpart, hBv⟩, π.mem_part_self.mpr hxU⟩
        bot_notMem := fun h ↦ π.bot_notMem (Finset.mem_sdiff.mp h).1 }
    have hν_ind : IsIndecomposablePartition (rowFinpartition (fun u ↦ rows u \ (M u).covered)
        (fun a b hab ↦ (hdisj hab).mono Finset.sdiff_subset Finset.sdiff_subset)
        (Finset.mem_filter.mp hM_valid).2) ν := by
      rw [isIndecomposablePartition_iff]
      intro E' hE'ss hE'ne
      have hparts' : (rowFinpartition (fun u ↦ rows u \ (M u).covered)
          (fun a b hab ↦ (hdisj hab).mono Finset.sdiff_subset Finset.sdiff_subset)
          (Finset.mem_filter.mp hM_valid).2).parts =
          Finset.univ.image (fun u ↦ rows u \ (M u).covered) :=
        rowFinpartition_parts _ _ _
      rw [hparts'] at hE'ss
      let rows' : Fin p → Finset Node := fun u ↦ rows u \ (M u).covered
      let E : Finset (Finset Node) :=
        (Finset.univ.filter fun u : Fin p ↦ rows' u ∈ E').image rows
      have hEne : E.Nonempty := by
        obtain ⟨R', hR'⟩ := hE'ne
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hE'ss.subset hR')
        exact ⟨rows u, Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR'⟩, rfl⟩⟩
      have hEss : E ⊂ ρ.parts := by
        rw [show ρ.parts = Finset.univ.image rows from rowFinpartition_parts rows hdisj hne]
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro R hR
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hR
          exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
        · intro heq
          apply hE'ss.ne
          ext R'
          constructor
          · exact fun h ↦ hE'ss.subset h
          · intro hR'
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hR'
            have hru : rows u ∈ E := heq ▸ Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
            obtain ⟨u', hu', hrows_eq⟩ := Finset.mem_image.mp hru
            have hu_eq : u' = u := by
              by_contra hne_u
              obtain ⟨x, hx⟩ := hne u'
              exact Finset.disjoint_left.mp (hdisj hne_u) hx (hrows_eq ▸ hx)
            exact hu_eq ▸ (Finset.mem_filter.mp hu').2
      obtain ⟨B, hBπ, ⟨x, hx⟩, ⟨y, hy⟩⟩ :=
        (isIndecomposablePartition_iff _ _).mp hπ_ind E hEss hEne
      have hBnotK : B ∉ K := fun hBK ↦ by
        obtain ⟨u, hBu⟩ := (Finset.mem_filter.mp (hK_sub hBK)).2
        obtain ⟨R, hRE, hxR⟩ := Finset.mem_sup.mp (Finset.mem_inter.mp hx).2
        have hRim : R ∈ Finset.univ.image rows := by
          simpa [ρ, rowFinpartition_parts] using hEss.subset hRE
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hRim
        have hv_eq : u = v := by
          by_contra hne_uv
          exact Finset.disjoint_left.mp (hdisj hne_uv) (hBu (Finset.mem_inter.mp hx).1) hxR
        subst hv_eq
        exact (Finset.mem_sdiff.mp hy).2
          (Finset.mem_sup.mpr ⟨rows u, hRE, hBu (Finset.mem_sdiff.mp hy).1⟩)
      have hBν : B ∈ ν.parts := Finset.mem_sdiff.mpr ⟨hBπ, hBnotK⟩
      refine ⟨B, hBν, ?_, ?_⟩
      · obtain ⟨R, hRE, hxR⟩ := Finset.mem_sup.mp (Finset.mem_inter.mp hx).2
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hRE
        obtain ⟨u', _, hxu'⟩ := Finset.mem_biUnion.mp (ν.le hBν (Finset.mem_inter.mp hx).1)
        have hu_eq : u' = u := by
          by_contra hne_u
          exact Finset.disjoint_left.mp (hdisj hne_u) (Finset.mem_sdiff.mp hxu').1 hxR
        subst hu_eq
        exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
          Finset.mem_sup.mpr ⟨rows' u', (Finset.mem_filter.mp hu).2, hxu'⟩⟩⟩
      · refine ⟨y, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, fun hyE' ↦ ?_⟩⟩
        obtain ⟨R', hR'E', hyR'⟩ := Finset.mem_sup.mp hyE'
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hE'ss.subset hR'E')
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sup.mpr
          ⟨rows u, Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR'E'⟩, rfl⟩,
            (Finset.mem_sdiff.mp hyR').1⟩)
    have hν_mem : ν ∈ LeftSet ⟨M, hM_valid⟩ :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hν_ind⟩, fun B hB ↦ hπ_card B (Finset.mem_sdiff.mp hB).1⟩,
        fun B hB ↦ hπ_coord B (Finset.mem_sdiff.mp hB).1⟩
    ⟨⟨M, hM_valid⟩, ⟨ν, hν_mem⟩⟩
  refine Finset.sum_bij' (fun x _ ↦ fwd x) (fun y _ ↦ bwd y)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨⟨M, hM⟩, ⟨ν, hν⟩⟩ _ ↦ by
      have hMI : ∀ u, M u ∈ I u := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM).1
      have hM_sub : ∀ u, ∀ e ∈ (M u).edges, e ⊆ rows u :=
        fun u ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hMI u)).1).2
      have hMeq : ∀ u : Fin p,
          ((Finset.univ.biUnion fun v : Fin p ↦ (M v).edges).filter fun B ↦ B ⊆ rows u) =
            (M u).edges := fun u ↦ by
        ext B
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨v, hBv⟩, hBu⟩
          have hne_B : B.Nonempty := Finset.card_pos.mp (by rw [(M v).card_eq_two B hBv]; omega)
          obtain ⟨x, hxB⟩ := hne_B
          have hv_eq : v = u := by
            by_contra hne_v
            exact Finset.disjoint_left.mp (hdisj hne_v) (hM_sub v B hBv hxB) (hBu hxB)
          exact hv_eq ▸ hBv
        · intro hBu; exact ⟨⟨u, hBu⟩, hM_sub u B hBu⟩
      have hM_fun : (bwd (fwd ⟨⟨M, hM⟩, ⟨ν, hν⟩⟩)).1 = ⟨M, hM⟩ := by
        apply Subtype.ext; funext u; exact PartialMatching.ext (hMeq u)
      refine Sigma.ext hM_fun ?_
      have hheq : ∀ {M₁ M₂ : ValidM} (h : M₁ = M₂) (ν₁ : LeftSet M₁) (ν₂ : LeftSet M₂),
          ν₁.val.parts = ν₂.val.parts → HEq ν₁ ν₂ := by
        rintro M₁ _ rfl ν₁ ν₂ hp; exact heq_of_eq (Subtype.ext (Finpartition.ext hp))
      refine hheq hM_fun _ _ ?_
      change (ν.parts ∪ Finset.univ.biUnion fun u ↦ (M u).edges) \
          (Finset.univ.biUnion fun u ↦ (M u).edges) = ν.parts
      refine Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun B hBν hBK ↦ ?_)
      obtain ⟨u, _, hBu⟩ := Finset.mem_biUnion.mp hBK
      obtain ⟨x, hxB⟩ := ν.nonempty_of_mem_parts hBν
      obtain ⟨u', _, hxu'⟩ := Finset.mem_biUnion.mp (ν.le hBν hxB)
      have hu_eq : u' = u := by
        by_contra hne_u
        exact Finset.disjoint_left.mp (hdisj hne_u) (Finset.mem_sdiff.mp hxu').1
          (hM_sub u B hBu hxB)
      subst hu_eq
      exact (Finset.mem_sdiff.mp hxu').2 (Finset.mem_biUnion.mpr ⟨B, hBu, hxB⟩))
    (fun ⟨⟨π, hπ⟩, ⟨K, hK⟩⟩ _ ↦ by
      have hK_sub : K ⊆ WithinRow π := Finset.mem_powerset.mp hK
      have hK_parts : K ⊆ π.parts := fun B hB ↦ (Finset.mem_filter.mp (hK_sub hB)).1
      have hKeq : (Finset.univ.biUnion fun u : Fin p ↦ K.filter fun B ↦ B ⊆ rows u) = K := by
        ext B
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, hBK, _⟩; exact hBK
        · intro hBK
          obtain ⟨u, hBu⟩ := (Finset.mem_filter.mp (hK_sub hBK)).2
          exact ⟨u, hBK, hBu⟩
      have hπeq : (fwd (bwd ⟨⟨π, hπ⟩, ⟨K, hK⟩⟩)).1 = ⟨π, hπ⟩ := by
        apply Subtype.ext; apply Finpartition.ext
        change (π.parts \ K) ∪ (Finset.univ.biUnion fun u ↦ K.filter fun B ↦ B ⊆ rows u) =
          π.parts
        rw [hKeq, Finset.sdiff_union_of_subset hK_parts]
      refine Sigma.ext hπeq ?_
      have hheq : ∀ {π₁ π₂ : GoodPairs} (h : π₁ = π₂)
          (K₁ : { K // K ∈ (WithinRow π₁.val).powerset })
          (K₂ : { K // K ∈ (WithinRow π₂.val).powerset }),
          K₁.val = K₂.val → HEq K₁ K₂ := by
        rintro π₁ _ rfl K₁ K₂ h; exact heq_of_eq (Subtype.ext h)
      exact hheq hπeq _ _ hKeq)
    (fun ⟨⟨M, hM⟩, ⟨ν, hν⟩⟩ _ ↦ by
      have hMI : ∀ u, M u ∈ I u := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hM).1
      have hM_sub : ∀ u, ∀ e ∈ (M u).edges, e ⊆ rows u :=
        fun u ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hMI u)).1).2
      have hM_coord : ∀ u, ∀ e ∈ (M u).edges, ∀ x ∈ e, ∀ y ∈ e, x.2.1 = y.2.1 :=
        fun u ↦ (Finset.mem_filter.mp (hMI u)).2
      let K : Finset (Finset Node) := Finset.univ.biUnion fun u : Fin p ↦ (M u).edges
      have hcardK : K.card = ∑ u : Fin p, (M u).edges.card := by
        refine Finset.card_biUnion fun u₁ _ u₂ _ hu ↦ Finset.disjoint_left.mpr fun B h₁ h₂ ↦ ?_
        obtain ⟨x, hxB⟩ := Finset.card_pos.mp (by rw [(M u₁).card_eq_two B h₁]; omega)
        exact Finset.disjoint_left.mp (hdisj hu) (hM_sub u₁ B h₁ hxB) (hM_sub u₂ B h₂ hxB)
      have hK_disj_ν : Disjoint ν.parts K := by
        refine Finset.disjoint_left.mpr fun B hBν hBK ↦ ?_
        obtain ⟨u, _, hBu⟩ := Finset.mem_biUnion.mp hBK
        obtain ⟨x, hxB⟩ := ν.nonempty_of_mem_parts hBν
        obtain ⟨u', _, hxu'⟩ := Finset.mem_biUnion.mp (ν.le hBν hxB)
        have hu_eq : u' = u := by
          by_contra hne_u
          exact Finset.disjoint_left.mp (hdisj hne_u) (Finset.mem_sdiff.mp hxu').1
            (hM_sub u B hBu hxB)
        subst hu_eq
        exact (Finset.mem_sdiff.mp hxu').2 (Finset.mem_biUnion.mpr ⟨B, hBu, hxB⟩)
      have hprodK : ∏ B ∈ K, w B = 1 :=
        Finset.prod_eq_one fun B hBK ↦ by
          obtain ⟨u, _, hBu⟩ := Finset.mem_biUnion.mp hBK
          exact hw_same B ((M u).card_eq_two B hBu) ⟨u, hM_sub u B hBu⟩
            (fun x hx y hy _ ↦ hM_coord u B hBu x hx y hy)
      change (-1 : ℝ) ^ (∑ u : Fin p, (M u).edges.card) * ∏ B ∈ ν.parts, w B =
        (-1 : ℝ) ^ K.card * ∏ B ∈ ν.parts ∪ K, w B
      rw [hcardK, Finset.prod_union hK_disj_ν, hprodK, mul_one])

/-- **No-self-loop Gaussian Hermite cumulant diagram formula**: let `p ≥ 2` and let
`Z : Fin p → Ω → Fin r → ℝ` be jointly centered Gaussian vectors with unit-variance uncorrelated
coordinates at each row `u` (`cov[Z u · i, Z u · j] = δ_{i,j}`). For multi-indices `α` with
`1 ≤ ∑ i, α u i` for every `u`, the joint cumulant of `∏ i, H_{α u i}(Z u · i)` equals the sum
over all indecomposable pair partitions `ν` of `⨆ u, i, Fin (α u i)` having no block with both
elements in the same row `u`. -/
theorem jointCumulant_prod_hermite_eq_sum_noSelfLoop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p r : ℕ} (hp : 2 ≤ p)
    {Z : Fin p → Ω → Fin r → ℝ}
    (hZ_gp : IsGaussianProcess (fun (q : Fin p × Fin r) ω ↦ Z q.1 ω q.2) P)
    (hZ_mean : ∀ (u : Fin p) (i : Fin r), ∫ ω, Z u ω i ∂P = 0)
    (hZ_cov : ∀ (u : Fin p) (i j : Fin r),
      cov[fun ω ↦ Z u ω i, fun ω ↦ Z u ω j; P] = if i = j then 1 else 0)
    (α : Fin p → Fin r → ℕ) (hα : ∀ u : Fin p, 1 ≤ ∑ i : Fin r, α u i) :
    let rows : Fin p → Finset ((u : Fin p) × (i : Fin r) × Fin (α u i)) :=
      fun u ↦ Finset.univ.filter fun x ↦ x.1 = u
    have hdisj : Pairwise fun a b : Fin p ↦ Disjoint (rows a) (rows b) := by
      intro a b hab
      refine Finset.disjoint_left.mpr fun x hxa hxb ↦ hab ?_
      exact (Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2
    have hne : ∀ u : Fin p, (rows u).Nonempty := fun u ↦ by
      have hex : ∃ i : Fin r, 0 < α u i := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : Fin r, α u i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
        have := hα u; omega
      obtain ⟨i, hi⟩ := hex
      exact ⟨⟨u, i, ⟨0, hi⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    jointCumulant Finset.univ
        (fun u ω ↦ ∏ i : Fin r, Polynomial.aeval (Z u ω i) (Polynomial.hermite (α u i))) P =
      ∑ ν ∈ ((Finset.univ.filter
          (IsIndecomposablePartition (rowFinpartition rows hdisj hne))).filter
          (fun ν ↦ ∀ B ∈ ν.parts, B.card = 2)).filter
          (fun ν ↦ ∀ B ∈ ν.parts, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x.1 ≠ y.1),
        ∏ B ∈ ν.parts, jointCumulant B (fun x ω ↦ Z x.1 ω x.2.1) P := by
  intro rows hdisj hne
  let Node := (u : Fin p) × (i : Fin r) × Fin (α u i)
  let W : Node → Ω → ℝ := fun x ω ↦ Z x.1 ω x.2.1
  let ρ : Finpartition (Finset.univ.biUnion rows) := rowFinpartition rows hdisj hne
  have hgpW : IsGaussianProcess W P := hZ_gp.comp_right (fun x : Node ↦ (x.1, x.2.1))
  have hW_mem : ∀ (x : Node) (k : ℕ), MemLp (W x) k P := fun x k ↦
    (hgpW.hasGaussianLaw_eval x).memLp (ENNReal.natCast_ne_top k)
  let I : Fin p → Finset (PartialMatching (Finset.univ : Finset Node)) := fun u ↦
    (Finset.univ.filter fun M ↦ ∀ e ∈ M.edges, e ⊆ rows u).filter fun M ↦
      ∀ e ∈ M.edges, ∀ x ∈ e, ∀ y ∈ e, x.2.1 = y.2.1
  have hfun_eq : (fun u ω ↦ ∏ i : Fin r, Polynomial.aeval (Z u ω i) (Polynomial.hermite (α u i))) =
      fun u ω ↦ ∑ M ∈ I u, (-1 : ℝ) ^ M.edges.card * ∏ x ∈ rows u \ M.covered, W x ω := by
    ext u ω
    exact prod_hermite_eq_sum_sameCoord α (fun v i ↦ Z v ω i) u
  rw [hfun_eq, jointCumulant_univ_sum I
    (fun u M ω ↦ (-1 : ℝ) ^ M.edges.card * ∏ x ∈ rows u \ M.covered, W x ω)
    (fun u M _ ↦ (memLp_finset_prod_of_forall_memLp (fun x _ k ↦ hW_mem x k) _).const_mul _)]
  have hterm_sign : ∀ M ∈ Fintype.piFinset I,
      jointCumulant Finset.univ
        (fun u ω ↦ (-1 : ℝ) ^ (M u).edges.card * ∏ x ∈ rows u \ (M u).covered, W x ω) P =
      (-1 : ℝ) ^ (∑ u : Fin p, (M u).edges.card) *
        jointCumulant Finset.univ (fun u ω ↦ ∏ x ∈ rows u \ (M u).covered, W x ω) P := by
    intro M _
    rw [jointCumulant_const_mul_left, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl hterm_sign]
  have hcum_same : ∀ B : Finset Node, B.card = 2 →
      (∃ u : Fin p, B ⊆ rows u) → (∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x.2.1 = y.2.1) →
      jointCumulant B W P = 1 := by
    intro B hcard ⟨u, hu⟩ hcoord
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hxu : x.1 = u := (Finset.mem_filter.mp (hu (Finset.mem_insert_self x {y}))).2
    have hyu : y.1 = u :=
      (Finset.mem_filter.mp (hu (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))).2
    have hxi : x.2.1 = y.2.1 := hcoord x (Finset.mem_insert_self x _) y
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) (hxu.trans hyu.symm)
    rw [jointCumulant_pair_eq_cov hxy (hW_mem x 2) (hW_mem y 2)]
    rcases x with ⟨u₁, i₁, k₁⟩; rcases y with ⟨u₂, i₂, k₂⟩
    dsimp at hxu hyu hxi
    change cov[fun ω ↦ Z u₁ ω i₁, fun ω ↦ Z u₂ ω i₂; P] = 1
    rw [hxu, hyu, hxi, hZ_cov u i₂ i₂, ite_eq_left rfl]
  have hprod_zero : ∀ {S : Finset Node} (ν : Finpartition S),
      (¬ ((∀ B ∈ ν.parts, B.card = 2) ∧
        (∀ B ∈ ν.parts, ∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x.2.1 = y.2.1))) →
      ∏ B ∈ ν.parts, jointCumulant B W P = 0 := by
    intro S ν hnot
    by_cases hcard2 : ∀ B ∈ ν.parts, B.card = 2
    · have hbad : ∃ B ∈ ν.parts, ∃ x ∈ B, ∃ y ∈ B, x.1 = y.1 ∧ x.2.1 ≠ y.2.1 := by
        by_contra hall; push Not at hall; exact hnot ⟨hcard2, hall⟩
      obtain ⟨B, hB, x, hx, y, hy, hrow, hcoord⟩ := hbad
      refine Finset.prod_eq_zero hB ?_
      have hxy : x ≠ y := fun h ↦ hcoord (by rw [h])
      have hBeq : B = {x, y} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
        (by rw [Finset.card_pair hxy, hcard2 B hB])).symm
      rw [hBeq, jointCumulant_pair_eq_cov hxy (hW_mem x 2) (hW_mem y 2)]
      rcases x with ⟨u₁, i₁, k₁⟩; rcases y with ⟨u₂, i₂, k₂⟩
      dsimp at hrow hcoord; subst hrow
      change cov[fun ω ↦ Z u₁ ω i₁, fun ω ↦ Z u₁ ω i₂; P] = 0
      rw [hZ_cov u₁ i₁ i₂, ite_eq_right hcoord]
    · push Not at hcard2
      obtain ⟨B, hB, hBne⟩ := hcard2
      refine Finset.prod_eq_zero hB ?_
      have hBpos : 0 < B.card := Finset.card_pos.mpr (ν.nonempty_of_mem_parts hB)
      rcases lt_or_gt_of_ne hBne with hlt | hgt
      · have hB1 : B.card = 1 := by omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hB1
        rw [jointCumulant_singleton]
        exact hZ_mean x.1 x.2.1
      · exact IsGaussianProcess.jointCumulant_finset_eq_zero hgpW (by omega)
  let ValidM : Finset (Fin p → PartialMatching (Finset.univ : Finset Node)) :=
    (Fintype.piFinset I).filter fun M ↦ ∀ u : Fin p, (rows u \ (M u).covered).Nonempty
  have hdrop_empty :
      (∑ M ∈ Fintype.piFinset I, (-1 : ℝ) ^ (∑ u : Fin p, (M u).edges.card) *
        jointCumulant Finset.univ (fun u ω ↦ ∏ x ∈ rows u \ (M u).covered, W x ω) P) =
      ∑ M ∈ ValidM, (-1 : ℝ) ^ (∑ u : Fin p, (M u).edges.card) *
        jointCumulant Finset.univ (fun u ω ↦ ∏ x ∈ rows u \ (M u).covered, W x ω) P := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun M hM hnot ↦ ?_).symm
    have hemp : ∃ u : Fin p, rows u \ (M u).covered = ∅ := by
      by_contra hall
      push Not at hall
      exact hnot (Finset.mem_filter.mpr ⟨hM, hall⟩)
    obtain ⟨u₀, hu₀⟩ := hemp
    have hzero : jointCumulant (Finset.univ : Finset (Fin p))
        (fun u ω ↦ ∏ x ∈ rows u \ (M u).covered, W x ω) P = 0 :=
      jointCumulant_eq_zero_of_const (c := 1) (by simpa using hp)
        ⟨u₀, Finset.mem_univ u₀, fun ω ↦ by simp [hu₀]⟩
    rw [hzero, mul_zero]
  rw [hdrop_empty, ← Finset.sum_coe_sort ValidM]
  have hls : ∀ M : ValidM,
      (-1 : ℝ) ^ (∑ u : Fin p, (M.val u).edges.card) *
        jointCumulant Finset.univ (fun u ω ↦ ∏ x ∈ rows u \ (M.val u).covered, W x ω) P =
      ∑ ν ∈ ((Finset.univ.filter (IsIndecomposablePartition
          (rowFinpartition (fun u ↦ rows u \ (M.val u).covered)
            (fun a b hab ↦ (hdisj hab).mono Finset.sdiff_subset Finset.sdiff_subset)
            (Finset.mem_filter.mp M.property).2))).filter (fun ν ↦
          ∀ B ∈ ν.parts, B.card = 2)).filter (fun ν ↦
          ∀ B ∈ ν.parts, ∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x.2.1 = y.2.1),
        (-1 : ℝ) ^ (∑ u : Fin p, (M.val u).edges.card) * ∏ B ∈ ν.parts, jointCumulant B W P := by
    intro M
    have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
    have hdisj' : Pairwise fun a b : Fin p ↦
        Disjoint (rows a \ (M.val a).covered) (rows b \ (M.val b).covered) :=
      fun a b hab ↦ (hdisj hab).mono Finset.sdiff_subset Finset.sdiff_subset
    have hne' : ∀ u : Fin p, (rows u \ (M.val u).covered).Nonempty :=
        (Finset.mem_filter.mp M.property).2
    rw [jointCumulant_prod_eq_sum_indecomposable (fun u ↦ rows u \
        (M.val u).covered) hdisj' hne' W P,
      Finset.mul_sum]
    refine (Finset.sum_subset
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun ν hν hnot ↦ ?_).symm
    have hnot_v : ¬ ((∀ B ∈ ν.parts, B.card = 2) ∧
        (∀ B ∈ ν.parts, ∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x.2.1 = y.2.1)) :=
      fun hv ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hν, hv.1⟩, hv.2⟩)
    rw [hprod_zero ν hnot_v, mul_zero]
  rw [Finset.sum_congr rfl fun M _ ↦ hls M]
  rw [sum_validM_eq_sum_goodPairs hp α rows (fun u x ↦ by simp [rows]) hdisj hne
    (fun B ↦ jointCumulant B W P) hcum_same]
  simp_rw [sum_powerset_neg_one_pow, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨hind, hcard⟩, _⟩, hemp⟩
    refine ⟨⟨hind, hcard⟩, fun B hB x hx y hy hxy hrow ↦ ?_⟩
    have hBeq : B = {x, y} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by rw [Finset.card_pair hxy, hcard B hB])).symm
    have hBsub : B ⊆ rows x.1 := by
      intro z hz
      rw [hBeq] at hz
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_singleton.mp hzy) ▸ hrow.symm⟩
    have hmem : B ∈ π.parts.filter fun B ↦ ∃ u : Fin p, B ⊆ rows u :=
      Finset.mem_filter.mpr ⟨hB, ⟨x.1, hBsub⟩⟩
    rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty B)
  · rintro ⟨⟨hind, hcard⟩, hnoLoop⟩
    refine ⟨⟨⟨hind, hcard⟩, fun B hB x hx y hy hrow ↦ ?_⟩, ?_⟩
    · by_cases hxy : x = y
      · rw [hxy]
      · exact absurd hrow (hnoLoop B hB x hx y hy hxy)
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro B hB
      obtain ⟨hBπ, u, hBu⟩ := Finset.mem_filter.mp hB
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hcard B hBπ)
      have hxu : x.1 = u := (Finset.mem_filter.mp (hBu (Finset.mem_insert_self x _))).2
      have hyu : y.1 = u :=
        (Finset.mem_filter.mp (hBu (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))).2
      exact hnoLoop {x, y} hBπ x (Finset.mem_insert_self x _) y
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hxy (hxu.trans hyu.symm)

end PaperLib.ProbabilityTheory
