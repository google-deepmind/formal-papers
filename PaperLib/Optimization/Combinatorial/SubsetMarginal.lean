module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marginal Realization on Fixed-Cardinality Subset Simplices

This module develops the combinatorial realization theory for marginal inclusion probabilities over
fixed-cardinality subsets (Dziubiński–Roy, *Hide and seek with multiple objects*, Games Econ.
Behav. 107, 2018):

1. **Subset marginals on `Convexity.StdSimplex`**: for any ground type `α : Type*` and subset
   predicate `p : Finset α → Prop`, `Optimization.finsetMarginal σ x` computes the inclusion
   probability $\mathbb{P}_{X \sim \sigma}(x \in X)$ of $x \in \alpha$ under a finitely supported
   simplex weight `σ : Convexity.StdSimplex ℝ {X : Finset α // p X}`. API lemmas establish
   nonnegativity, upper bound $1$, evaluation at pure vertices and convex combinations, pushforward
   invariance under subtype embeddings, and total expected cardinality identities.
2. **Fractional support**: `Optimization.fractionalSupport ρ` records the elements of a finite
   ground set whose target marginals lie strictly in $(0, 1)$, together with cardinality and subset
   bounds relative to the full support.
3. **Dziubiński–Roy marginal decomposition**: `Optimization.exists_stdSimplex_finsetMarginal_eq`
   and `Optimization.exists_stdSimplex_finsetMarginal_eq_iff` prove that any vector
   $\rho : \alpha \to [0, 1]$ on a finite type $\alpha$ with $\sum_x \rho_x = r \in \mathbb{N}$
   arises as the marginal inclusion vector of a mixed distribution $\sigma$ over $r$-element
   subsets whose support size is at most $|\{x \mid 0 < \rho_x < 1\}| + 1$ (hence at most
   $|\mathrm{supp}(\rho)| + 1$). An analogous statement for $\{X : \mathrm{Finset}\,\alpha
   \mid |X| \le r\}$ follows immediately by embedding (`exists_stdSimplex_finsetMarginal_card_le`).
4. **Sharpness and non-vacuity witnesses**: explicit finite witnesses on `Fin 3` verify
   non-vacuous realization at fractional marginals $(2/3, 2/3, 2/3)$ and show that integrality of
   the marginal sum $\sum_x \rho_x = r$ is necessary (`not_exists_stdSimplex_half_fin_three`).

## Main declarations

- `Optimization.finsetMarginal`, `Optimization.finsetMarginal_def`,
  `Optimization.finsetMarginal_apply`, `Optimization.finsetMarginal_eq_sum_univ`,
  `Optimization.finsetMarginal_nonneg`, `Optimization.finsetMarginal_le_one`,
  `Optimization.finsetMarginal_single`, `Optimization.finsetMarginal_convexCombPair`,
  `Optimization.finsetMarginal_map_subtype`, `Optimization.sum_finsetMarginal_eq`,
  `Optimization.sum_finsetMarginal_eq_card`, `Optimization.sum_finsetMarginal_le_card`,
  `Optimization.finsetMarginal_eq_zero_of_not_mem_support`: marginal inclusion probability and API.
- `Optimization.subsetCardEquivPowersetCard`: equivalence between `{X : Finset α // X.card = r}`
  and `Finset.powersetCard r Finset.univ`.
- `Optimization.fractionalSupport`, `Optimization.mem_fractionalSupport_iff`,
  `Optimization.fractionalSupport_subset_support`: strictly fractional coordinates of a marginal
  vector.
- `Optimization.exists_stdSimplex_finsetMarginal_eq`,
  `Optimization.exists_stdSimplex_finsetMarginal_card_le`,
  `Optimization.exists_stdSimplex_finsetMarginal_eq_iff`: Dziubiński–Roy marginal realization and
  support-size bound on fixed-cardinality and bounded-cardinality subset simplices.
- `Optimization.exists_stdSimplex_two_thirds_fin_three`,
  `Optimization.not_exists_stdSimplex_half_fin_three`,
  `Optimization.exists_stdSimplex_empty_zero`: non-vacuity and integrality-necessity witnesses.

## References

* Jezdimir Milosevic, Mathieu Dahan, Saurabh Amin, Henrik Sandberg, *Strategic Monitoring of
  Networked Systems with Heterogeneous Security Levels*, arXiv:2304.04131 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Optimization

section MarginalAPI

variable {α : Type*} [DecidableEq α] {p : Finset α → Prop}

/-- Marginal inclusion probability $\mathbb{P}_{X \sim \sigma}(x \in X)$ of element $x \in \alpha$
under a finitely supported distribution `σ : Convexity.StdSimplex ℝ {X : Finset α // p X}`. -/
def finsetMarginal (σ : Convexity.StdSimplex ℝ {X : Finset α // p X}) (x : α) : ℝ :=
  σ.weights.sum fun X w ↦ if x ∈ X.val then w else 0

/-- Definitional equality for `Optimization.finsetMarginal`. -/
lemma finsetMarginal_def :
    @finsetMarginal α _ p = fun σ x ↦ σ.weights.sum fun X w ↦ if x ∈ X.val then w else 0 := by
  rfl

/-- Evaluation formula for `Optimization.finsetMarginal`. -/
lemma finsetMarginal_apply (σ : Convexity.StdSimplex ℝ {X : Finset α // p X}) (x : α) :
    finsetMarginal σ x = σ.weights.sum fun X w ↦ if x ∈ X.val then w else 0 := by
  rfl

/-- On a finite family `{X : Finset α // p X}`, `finsetMarginal σ x` equals the finite sum over
all subtypes containing `x`. -/
lemma finsetMarginal_eq_sum_univ [Fintype {X : Finset α // p X}]
    (σ : Convexity.StdSimplex ℝ {X : Finset α // p X}) (x : α) :
    finsetMarginal σ x = ∑ X : {X : Finset α // p X}, if x ∈ X.val then σ.weights X else 0 := by
  classical
  rw [finsetMarginal_apply, Finsupp.sum_fintype]
  intro X
  simp

/-- Marginal inclusion probabilities are nonnegative. -/
theorem finsetMarginal_nonneg (σ : Convexity.StdSimplex ℝ {X : Finset α // p X}) (x : α) :
    0 ≤ finsetMarginal σ x := by
  rw [finsetMarginal_apply]
  refine Finsupp.sum_nonneg fun X _ ↦ ?_
  split_ifs
  · exact σ.weights_nonneg X
  · exact le_rfl

/-- Marginal inclusion probabilities are at most $1$. -/
theorem finsetMarginal_le_one (σ : Convexity.StdSimplex ℝ {X : Finset α // p X}) (x : α) :
    finsetMarginal σ x ≤ 1 := by
  rw [finsetMarginal_apply, ← σ.total]
  refine Finsupp.sum_le_sum fun X _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact σ.weights_nonneg X

/-- The marginal of a Dirac point mass at `X` is the indicator of `x ∈ X.1`. -/
@[simp]
theorem finsetMarginal_single (X : {X : Finset α // p X}) (x : α) :
    finsetMarginal (Convexity.StdSimplex.single (R := ℝ) X) x = if x ∈ X.val then 1 else 0 := by
  rw [finsetMarginal_apply, Convexity.StdSimplex.single]
  simp [Finsupp.sum_single_index]

/-- Marginal inclusion is affine under `Convexity.convexCombPair`. -/
@[simp]
theorem finsetMarginal_convexCombPair {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (σ₁ σ₂ : Convexity.StdSimplex ℝ {X : Finset α // p X}) (x : α) :
    finsetMarginal (Convexity.convexCombPair s t hs ht hst σ₁ σ₂) x =
      s * finsetMarginal σ₁ x + t * finsetMarginal σ₂ x := by
  rw [finsetMarginal_apply, Convexity.StdSimplex.weights_convexCombPair]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  simp only [smul_eq_mul, finsetMarginal_apply]
  congr 1
  · rw [Finsupp.mul_sum]; refine Finsupp.sum_congr fun X _ ↦ ?_; split_ifs <;> ring
  · rw [Finsupp.mul_sum]; refine Finsupp.sum_congr fun X _ ↦ ?_; split_ifs <;> ring

/-- Pushing forward a distribution along a subtype inclusion preserves all marginals. -/
@[simp]
theorem finsetMarginal_map_subtype {q : Finset α → Prop} (hpq : ∀ X, p X → q X)
    (σ : Convexity.StdSimplex ℝ {X : Finset α // p X}) (x : α) :
    finsetMarginal (σ.map (Subtype.map id hpq)) x = finsetMarginal σ x := by
  rw [finsetMarginal_apply, Convexity.StdSimplex.weights_map]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
  rfl

/-- Total expected subset cardinality: summing `finsetMarginal σ x` over all $x \in \alpha$ equals
$\sum_X \sigma_X |X|$. -/
theorem sum_finsetMarginal_eq [Fintype α]
    (σ : Convexity.StdSimplex ℝ {X : Finset α // p X}) :
    ∑ x : α, finsetMarginal σ x = σ.weights.sum fun X w ↦ w * (X.val.card : ℝ) := by
  simp only [finsetMarginal_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
    nsmul_eq_mul, mul_comm]

/-- For a distribution supported on subsets of exact cardinality $r$, the marginals sum to $r$. -/
theorem sum_finsetMarginal_eq_card [Fintype α] {r : ℕ} (hcard : ∀ X, p X → X.card = r)
    (σ : Convexity.StdSimplex ℝ {X : Finset α // p X}) :
    ∑ x : α, finsetMarginal σ x = (r : ℝ) := by
  rw [sum_finsetMarginal_eq]
  have h : (σ.weights.sum fun X w ↦ w * (X.val.card : ℝ)) =
      σ.weights.sum fun _ w ↦ w * (r : ℝ) := by
    refine Finsupp.sum_congr fun X _ ↦ ?_
    rw [hcard X.val X.property]
  rw [h, ← Finsupp.sum_mul, σ.total, one_mul]

/-- For a distribution supported on subsets of cardinality at most $r$, the marginals sum to at
most $r$. -/
theorem sum_finsetMarginal_le_card [Fintype α] {r : ℕ} (hcard : ∀ X, p X → X.card ≤ r)
    (σ : Convexity.StdSimplex ℝ {X : Finset α // p X}) :
    ∑ x : α, finsetMarginal σ x ≤ (r : ℝ) := by
  rw [sum_finsetMarginal_eq]
  calc
    (σ.weights.sum fun X w ↦ w * (X.val.card : ℝ)) ≤
        σ.weights.sum fun _ w ↦ w * (r : ℝ) := by
      refine Finsupp.sum_le_sum fun X _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcard X.val X.property))
        (σ.weights_nonneg X)
    _ = (σ.weights.sum fun _ w ↦ w) * (r : ℝ) := by rw [← Finsupp.sum_mul]
    _ = (r : ℝ) := by rw [σ.total, one_mul]

/-- An element lying in no subset in the support of `σ` has zero marginal probability. -/
theorem finsetMarginal_eq_zero_of_not_mem_support
    {σ : Convexity.StdSimplex ℝ {X : Finset α // p X}} {x : α}
    (hx : ∀ X ∈ σ.weights.support, x ∉ X.val) :
    finsetMarginal σ x = 0 := by
  rw [finsetMarginal_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun X hX ↦ ?_
  simp [hx X hX]

end MarginalAPI

section CanonicalEquiv

/-- Canonical equivalence between `{X : Finset α // X.card = r}` and
`Finset.powersetCard r (Finset.univ : Finset α)`. -/
def subsetCardEquivPowersetCard (α : Type*) [Fintype α] (r : ℕ) :
    {X : Finset α // X.card = r} ≃ ↥(Finset.powersetCard r (Finset.univ : Finset α)) where
  toFun X := ⟨X.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, X.property⟩⟩
  invFun X := ⟨X.val, (Finset.mem_powersetCard.mp X.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma subsetCardEquivPowersetCard_apply {α : Type*} [Fintype α] {r : ℕ}
    (X : {X : Finset α // X.card = r}) :
    ((subsetCardEquivPowersetCard α r X : Finset α)) = X.val := by
  rfl

@[simp]
lemma subsetCardEquivPowersetCard_symm_apply {α : Type*} [Fintype α] {r : ℕ}
    (X : ↥(Finset.powersetCard r (Finset.univ : Finset α))) :
    ((subsetCardEquivPowersetCard α r).symm X).val = X.val := by
  rfl

end CanonicalEquiv

section DziubinskiRoy

variable {α : Type*} [Fintype α]

/-- The set of coordinates whose target marginal lies strictly inside $(0, 1)$. -/
noncomputable def fractionalSupport (ρ : α → ℝ) : Finset α :=
  by classical exact Finset.univ.filter fun x ↦ 0 < ρ x ∧ ρ x < 1

@[simp, grind =]
lemma mem_fractionalSupport_iff {ρ : α → ℝ} {x : α} :
    x ∈ fractionalSupport ρ ↔ 0 < ρ x ∧ ρ x < 1 := by
  classical
  simp [fractionalSupport]

/-- Strictly fractional coordinates are a subset of all nonzero coordinates. -/
theorem fractionalSupport_subset_support (ρ : α → ℝ) [DecidablePred fun x ↦ ρ x ≠ 0] :
    fractionalSupport ρ ⊆ Finset.univ.filter fun x ↦ ρ x ≠ 0 := by
  intro x hx
  simp only [mem_fractionalSupport_iff] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hx.1.ne'

private lemma sum_eq_card_ones_add_sum_frac {ρ : α → ℝ} [DecidablePred fun x ↦ ρ x = 1]
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∀ x, ρ x ≤ 1) :
    ∑ x : α, ρ x =
      ((Finset.univ.filter fun x ↦ ρ x = 1).card : ℝ) + ∑ x ∈ fractionalSupport ρ, ρ x := by
  classical
  let O := Finset.univ.filter fun x ↦ ρ x = 1
  let F := fractionalSupport ρ
  have hdisj : Disjoint O F := by
    rw [Finset.disjoint_left]
    intro x hxO hxF
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hxO
    simp only [F, mem_fractionalSupport_iff] at hxF
    linarith
  have hsplit : ∑ x : α, ρ x = ∑ x ∈ O ∪ F, ρ x := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro x _ hxnot
    have hx01 : ρ x = 0 := by
      by_contra hne
      have hpos : 0 < ρ x := lt_of_le_of_ne (h0 x) (Ne.symm hne)
      rcases (h1 x).lt_or_eq with hlt | heq
      · exact hxnot (Finset.mem_union_right _ (mem_fractionalSupport_iff.mpr ⟨hpos, hlt⟩))
      · exact hxnot (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩))
    exact hx01
  rw [hsplit, Finset.sum_union hdisj]
  have hOsum : ∑ x ∈ O, ρ x = (O.card : ℝ) := by
    calc
      ∑ x ∈ O, ρ x = ∑ _ ∈ O, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
      _ = (O.card : ℝ) := by simp
  rw [hOsum]

variable [DecidableEq α]

omit [Fintype α] in
private lemma exists_subset_max_sep (F : Finset α) (ρ : α → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkF : k < F.card) :
    ∃ (K : Finset α) (xMin yMax : α),
      K ⊆ F ∧ K.card = k ∧ xMin ∈ K ∧ yMax ∈ F \ K ∧
        (∀ x ∈ K, ρ xMin ≤ ρ x) ∧ (∀ y ∈ F \ K, ρ y ≤ ρ yMax) ∧ ρ yMax ≤ ρ xMin := by
  classical
  have hPne : (F.powersetCard k).Nonempty := by
    obtain ⟨K, hKF, hKcard⟩ := Finset.exists_subset_card_eq hkF.le
    exact ⟨K, Finset.mem_powersetCard.mpr ⟨hKF, hKcard⟩⟩
  obtain ⟨K, hKP, hKmax⟩ := Finset.exists_max_image (F.powersetCard k) (fun S ↦ ∑ x ∈ S, ρ x) hPne
  obtain ⟨hKF, hKcard⟩ := Finset.mem_powersetCard.mp hKP
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨xMin, hxMin, hMin⟩ := Finset.exists_min_image K ρ hKne
  have hFKne : (F \ K).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hKF]
    omega
  obtain ⟨yMax, hyMax, hMax⟩ := Finset.exists_max_image (F \ K) ρ hFKne
  have hyMaxF : yMax ∈ F := (Finset.mem_sdiff.mp hyMax).1
  have hyMaxNotK : yMax ∉ K := (Finset.mem_sdiff.mp hyMax).2
  have hK'mem : insert yMax (K.erase xMin) ∈ F.powersetCard k := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hyMaxF
      · exact hKF (Finset.mem_of_mem_erase hz')
    · have hyNotErase : yMax ∉ K.erase xMin := fun h ↦ hyMaxNotK (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hyNotErase, Finset.card_erase_of_mem hxMin]
      omega
  have hle := hKmax _ hK'mem
  have hsum_eq : ∑ z ∈ insert yMax (K.erase xMin), ρ z =
      (∑ z ∈ K, ρ z) - ρ xMin + ρ yMax := by
    have hyNotErase : yMax ∉ K.erase xMin := fun h ↦ hyMaxNotK (Finset.mem_of_mem_erase h)
    rw [Finset.sum_insert hyNotErase, Finset.sum_erase_eq_sub hxMin]
    ring
  rw [hsum_eq] at hle
  refine ⟨K, xMin, yMax, hKF, hKcard, hxMin, hyMax, hMin, hMax, by linarith⟩

private lemma exists_stdSimplex_aux :
    ∀ (m : ℕ) (r : ℕ) (ρ : α → ℝ),
      (fractionalSupport ρ).card ≤ m →
      (∀ x, 0 ≤ ρ x) →
      (∀ x, ρ x ≤ 1) →
      ∑ x : α, ρ x = (r : ℝ) →
      ∃ σ : Convexity.StdSimplex ℝ {X : Finset α // X.card = r},
        (∀ x, finsetMarginal σ x = ρ x) ∧
        σ.weights.support.card ≤ (fractionalSupport ρ).card + 1
  | 0, r, ρ, hm, h0, h1, hsum => by
    classical
    have hFempty : fractionalSupport ρ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
    let O := Finset.univ.filter fun x ↦ ρ x = 1
    have hOcard_real : (O.card : ℝ) = (r : ℝ) := by
      have hs := sum_eq_card_ones_add_sum_frac h0 h1
      rw [hFempty, Finset.sum_empty, add_zero] at hs
      linarith
    have hOcard : O.card = r := Nat.cast_injective (R := ℝ) hOcard_real
    refine ⟨Convexity.StdSimplex.single ⟨O, hOcard⟩, fun x ↦ ?_, ?_⟩
    · rw [finsetMarginal_single]
      split_ifs with hx
      · exact (Finset.mem_filter.mp hx).2.symm
      · by_contra hne
        have hpos : 0 < ρ x := lt_of_le_of_ne (h0 x) hne
        rcases (h1 x).lt_or_eq with hlt | heq
        · have : x ∈ fractionalSupport ρ := mem_fractionalSupport_iff.mpr ⟨hpos, hlt⟩
          rw [hFempty] at this
          exact Finset.notMem_empty x this
        · exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩)
    · rw [Convexity.StdSimplex.single, hFempty, Finset.card_empty, zero_add]
      exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
  | m + 1, r, ρ, hm, h0, h1, hsum => by
    classical
    by_cases hFempty : fractionalSupport ρ = ∅
    · exact exists_stdSimplex_aux 0 r ρ (by simp [hFempty]) h0 h1 hsum
    · have hFne : (fractionalSupport ρ).Nonempty := Finset.ne_empty_iff_nonempty.mp hFempty
      let O := Finset.univ.filter fun x ↦ ρ x = 1
      let F := fractionalSupport ρ
      have hsum_split : (r : ℝ) = (O.card : ℝ) + ∑ x ∈ F, ρ x := by
        rw [← hsum]; exact sum_eq_card_ones_add_sum_frac h0 h1
      have hFsum_pos : 0 < ∑ x ∈ F, ρ x :=
        Finset.sum_pos (fun x hx ↦ (mem_fractionalSupport_iff.mp hx).1) hFne
      have hFsum_lt : ∑ x ∈ F, ρ x < (F.card : ℝ) := by
        calc
          ∑ x ∈ F, ρ x < ∑ _ ∈ F, (1 : ℝ) :=
            Finset.sum_lt_sum (fun x hx ↦ (mem_fractionalSupport_iff.mp hx).2.le)
              ⟨hFne.choose, hFne.choose_spec, (mem_fractionalSupport_iff.mp hFne.choose_spec).2⟩
          _ = (F.card : ℝ) := by simp
      have hOr_lt : O.card < r := by
        exact_mod_cast (by linarith : (O.card : ℝ) < (r : ℝ))
      let k := r - O.card
      have hk1 : 1 ≤ k := by omega
      have hk_real : (k : ℝ) = ∑ x ∈ F, ρ x := by
        have hk_add : O.card + k = r := by omega
        have : (O.card : ℝ) + (k : ℝ) = (r : ℝ) := by exact_mod_cast hk_add
        linarith
      have hkF : k < F.card := by
        exact_mod_cast (by linarith : (k : ℝ) < (F.card : ℝ))
      obtain ⟨K, xMin, yMax, hKF, hKcard, hxMin, hyMax, hMin, hMax, hyx⟩ :=
        exists_subset_max_sep F ρ hk1 hkF
      let lam : ℝ := min (ρ xMin) (1 - ρ yMax)
      have hxMinF : xMin ∈ F := hKF hxMin
      have hyMaxF : yMax ∈ F := (Finset.mem_sdiff.mp hyMax).1
      have hlam_pos : 0 < lam :=
        lt_min (mem_fractionalSupport_iff.mp hxMinF).1
          (sub_pos.mpr (mem_fractionalSupport_iff.mp hyMaxF).2)
      have hlam_lt_one : lam < 1 :=
        lt_of_le_of_lt (min_le_left _ _) (mem_fractionalSupport_iff.mp hxMinF).2
      have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt_one
      let S : Finset α := O ∪ K
      have hOKdisj : Disjoint O K := by
        rw [Finset.disjoint_left]
        intro x hxO hxK
        have hx1 := (Finset.mem_filter.mp hxO).2
        have hxlt := (mem_fractionalSupport_iff.mp (hKF hxK)).2
        linarith
      have hScard : S.card = r := by
        rw [Finset.card_union_of_disjoint hOKdisj, hKcard]
        omega
      let ρ' : α → ℝ := fun x ↦ (ρ x - if x ∈ S then lam else 0) / (1 - lam)
      have hρ'0 : ∀ x, 0 ≤ ρ' x := by
        intro x
        refine div_nonneg ?_ h1lam_pos.le
        split_ifs with hxS
        · rcases Finset.mem_union.mp hxS with hxO | hxK
          · have hx1 := (Finset.mem_filter.mp hxO).2
            linarith
          · have : lam ≤ ρ x := le_trans (min_le_left _ _) (hMin x hxK)
            linarith
        · simpa using h0 x
      have hρ'1 : ∀ x, ρ' x ≤ 1 := by
        intro x
        rw [div_le_one h1lam_pos]
        split_ifs with hxS
        · linarith [h1 x]
        · by_cases hxF : x ∈ F
          · have hxFK : x ∈ F \ K := Finset.mem_sdiff.mpr ⟨hxF, fun hxK ↦
              hxS (Finset.mem_union_right _ hxK)⟩
            have : ρ x ≤ 1 - lam := by
              have h1 : lam ≤ 1 - ρ yMax := min_le_right _ _
              have h2 : ρ x ≤ ρ yMax := hMax x hxFK
              linarith
            linarith
          · have hx0 : ρ x = 0 := by
              by_contra hne
              have hpos : 0 < ρ x := lt_of_le_of_ne (h0 x) (Ne.symm hne)
              rcases (h1 x).lt_or_eq with hlt | heq
              · exact hxF (mem_fractionalSupport_iff.mpr ⟨hpos, hlt⟩)
              · exact hxS (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩))
            linarith
      have hρ'sum : ∑ x : α, ρ' x = (r : ℝ) := by
        simp only [ρ', div_eq_mul_inv, ← Finset.sum_mul]
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          hScard, nsmul_eq_mul]
        field_simp [h1lam_pos.ne']
      have hF'sub : fractionalSupport ρ' ⊂ F := by
        refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
        · intro x hx
          rw [mem_fractionalSupport_iff] at hx ⊢
          by_contra hxnot
          have hcase : ρ x = 0 ∨ ρ x = 1 := by
            by_contra hnot
            push Not at hnot
            exact hxnot ⟨lt_of_le_of_ne (h0 x) (Ne.symm hnot.1),
              lt_of_le_of_ne (h1 x) hnot.2⟩
          rcases hcase with hx0 | hx1
          · have hxnotS : x ∉ S := by
              intro hxS
              rcases Finset.mem_union.mp hxS with hxO | hxK
              · linarith [(Finset.mem_filter.mp hxO).2]
              · linarith [(mem_fractionalSupport_iff.mp (hKF hxK)).1]
            have : ρ' x = 0 := by simp [ρ', hxnotS, hx0]
            linarith [hx.1]
          · have hxS : x ∈ S := Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩)
            have : ρ' x = 1 := by
              simp only [ρ', hxS, ↓reduceIte, hx1]
              field_simp [h1lam_pos.ne']
            linarith [hx.2]
        · rcases min_cases (ρ xMin) (1 - ρ yMax) with ⟨hlam_eq, _⟩ | ⟨hlam_eq, _⟩
          · refine ⟨xMin, hxMinF, ?_⟩
            rw [mem_fractionalSupport_iff]
            have hxS : xMin ∈ S := Finset.mem_union_right _ hxMin
            have hlam_val : lam = ρ xMin := hlam_eq
            have hval : ρ' xMin = 0 := by simp [ρ', hxS, hlam_val]
            rintro ⟨hpos, _⟩
            linarith
          · refine ⟨yMax, hyMaxF, ?_⟩
            rw [mem_fractionalSupport_iff]
            have hynotS : yMax ∉ S := by
              intro hyS
              rcases Finset.mem_union.mp hyS with hyO | hyK
              · linarith [(Finset.mem_filter.mp hyO).2, (mem_fractionalSupport_iff.mp hyMaxF).2]
              · exact (Finset.mem_sdiff.mp hyMax).2 hyK
            have hlam_val : lam = 1 - ρ yMax := hlam_eq
            have hypos : 0 < ρ yMax := (mem_fractionalSupport_iff.mp hyMaxF).1
            have hval : ρ' yMax = 1 := by
              simp only [ρ', hynotS, ↓reduceIte, sub_zero, hlam_val]
              have hden : 1 - (1 - ρ yMax) ≠ 0 := by linarith
              field_simp [hden]; ring
            rintro ⟨_, hlt⟩
            linarith
      have hF'card : (fractionalSupport ρ').card ≤ m := by
        have hF_card : F.card ≤ m + 1 := hm
        have hlt : (fractionalSupport ρ').card < F.card := Finset.card_lt_card hF'sub
        omega
      obtain ⟨σ', hσ'marg, hσ'supp⟩ := exists_stdSimplex_aux m r ρ' hF'card hρ'0 hρ'1 hρ'sum
      let Ssub : {X : Finset α // X.card = r} := ⟨S, hScard⟩
      refine ⟨Convexity.convexCombPair lam (1 - lam) hlam_pos.le h1lam_pos.le
        (add_sub_cancel lam 1) (Convexity.StdSimplex.single Ssub) σ', fun x ↦ ?_, ?_⟩
      · rw [finsetMarginal_convexCombPair, finsetMarginal_single, hσ'marg x]
        simp only [Ssub, ρ']
        split_ifs
        · field_simp [h1lam_pos.ne']; ring
        · field_simp [h1lam_pos.ne']; ring
      · have hsupp_sub : (Convexity.convexCombPair lam (1 - lam) hlam_pos.le h1lam_pos.le
            (add_sub_cancel lam 1) (Convexity.StdSimplex.single Ssub) σ').weights.support ⊆
            insert Ssub σ'.weights.support := by
          intro X hX
          rw [Finsupp.mem_support_iff, Convexity.StdSimplex.weights_convexCombPair] at hX
          simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            at hX
          by_cases hXS : X = Ssub
          · subst hXS; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr ?_)
            intro hzero
            apply hX
            simp [Convexity.StdSimplex.single, hXS, hzero]
        have hlt : (fractionalSupport ρ').card + 1 ≤ F.card := by
          have := Finset.card_lt_card hF'sub
          omega
        calc
          (Convexity.convexCombPair lam (1 - lam) hlam_pos.le h1lam_pos.le
              (add_sub_cancel lam 1) (Convexity.StdSimplex.single Ssub) σ').weights.support.card ≤
              (insert Ssub σ'.weights.support).card := Finset.card_le_card hsupp_sub
          _ ≤ σ'.weights.support.card + 1 := Finset.card_insert_le _ _
          _ ≤ (fractionalSupport ρ').card + 1 + 1 := Nat.add_le_add_right hσ'supp 1
          _ ≤ F.card + 1 := Nat.add_le_add_right hlt 1

/-- **Dziubiński–Roy Marginal Realization Theorem**: any vector $\rho : \alpha \to [0, 1]$ on a
finite ground set $\alpha$ with integer total mass $\sum_x \rho_x = r$ is the marginal inclusion
vector of a mixed strategy $\sigma$ supported on $r$-element subsets of $\alpha$, with support size
at most $|\{x \in \alpha \mid 0 < \rho_x < 1\}| + 1$. -/
theorem exists_stdSimplex_finsetMarginal_eq (r : ℕ) (ρ : α → ℝ)
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∀ x, ρ x ≤ 1) (hsum : ∑ x : α, ρ x = (r : ℝ)) :
    ∃ σ : Convexity.StdSimplex ℝ {X : Finset α // X.card = r},
      (∀ x, finsetMarginal σ x = ρ x) ∧
      σ.weights.support.card ≤ (fractionalSupport ρ).card + 1 :=
  exists_stdSimplex_aux (fractionalSupport ρ).card r ρ le_rfl h0 h1 hsum

/-- Bounded-cardinality realization corollary: any $\rho : \alpha \to [0, 1]$ summing to $r$ is
realized by a mixed strategy over `{X : Finset α // X.card ≤ r}` of support size at most
$|\{x \in \alpha \mid \rho_x \neq 0\}| + 1$. -/
theorem exists_stdSimplex_finsetMarginal_card_le (r : ℕ) (ρ : α → ℝ)
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∀ x, ρ x ≤ 1) (hsum : ∑ x : α, ρ x = (r : ℝ)) :
    ∃ σ : Convexity.StdSimplex ℝ {X : Finset α // X.card ≤ r},
      (∀ x, finsetMarginal σ x = ρ x) ∧
      σ.weights.support.card ≤ (Finset.univ.filter fun x ↦ ρ x ≠ 0).card + 1 := by
  classical
  obtain ⟨σ, hmarg, hsupp⟩ := exists_stdSimplex_finsetMarginal_eq r ρ h0 h1 hsum
  let emb : {X : Finset α // X.card = r} → {X : Finset α // X.card ≤ r} :=
    Subtype.map id fun _ h ↦ h.le
  refine ⟨σ.map emb, fun x ↦ ?_, ?_⟩
  · rw [finsetMarginal_map_subtype, hmarg x]
  · have hsub : (Finsupp.mapDomain emb σ.weights).support ⊆ σ.weights.support.image emb := by
      intro Y hY
      rw [Finsupp.mem_support_iff] at hY
      by_contra hnot
      apply hY
      rw [Finsupp.mapDomain, Finsupp.sum, sum_apply]
      refine Finset.sum_eq_zero fun X hX ↦ ?_
      have hne : emb X ≠ Y := fun heq ↦ hnot (Finset.mem_image.mpr ⟨X, hX, heq⟩)
      exact Finsupp.single_eq_of_ne hne.symm
    have hmap_card : (σ.map emb).weights.support.card ≤ σ.weights.support.card := by
      rw [Convexity.StdSimplex.weights_map]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    exact hmap_card.trans (hsupp.trans (Nat.add_le_add_right
      (Finset.card_le_card (fractionalSupport_subset_support ρ)) 1))

/-- Complete characterization of marginal vectors realizable on $r$-element subsets of a finite
set $\alpha$. -/
theorem exists_stdSimplex_finsetMarginal_eq_iff (r : ℕ) (ρ : α → ℝ) :
    (∃ σ : Convexity.StdSimplex ℝ {X : Finset α // X.card = r},
        ∀ x, finsetMarginal σ x = ρ x) ↔
      (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧ ∑ x : α, ρ x = (r : ℝ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hmarg⟩
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [← hmarg x]
      exact ⟨finsetMarginal_nonneg σ x, finsetMarginal_le_one σ x⟩
    · calc
        ∑ x : α, ρ x = ∑ x : α, finsetMarginal σ x :=
          Finset.sum_congr rfl fun x _ ↦ (hmarg x).symm
        _ = (r : ℝ) := sum_finsetMarginal_eq_card (fun _ h ↦ h) σ
  · rintro ⟨hbounds, hsum⟩
    obtain ⟨σ, hmarg, _⟩ := exists_stdSimplex_finsetMarginal_eq r ρ
      (fun x ↦ (hbounds x).1) (fun x ↦ (hbounds x).2) hsum
    exact ⟨σ, hmarg⟩

end DziubinskiRoy

section Witnesses

/-- Non-vacuous realization witness on `Fin 3` with $r = 2$: the uniform fractional vector
$\rho = (2/3, 2/3, 2/3)$ is realized by a mixed distribution over $2$-element subsets with support
size at most $4$. -/
theorem exists_stdSimplex_two_thirds_fin_three :
    ∃ σ : Convexity.StdSimplex ℝ {X : Finset (Fin 3) // X.card = 2},
      (∀ x : Fin 3, finsetMarginal σ x = (2 : ℝ) / 3) ∧
      σ.weights.support.card ≤ 4 := by
  obtain ⟨σ, hmarg, hsupp⟩ := exists_stdSimplex_finsetMarginal_eq (α := Fin 3) 2
    (fun _ ↦ (2 : ℝ) / 3) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num)
  exact ⟨σ, hmarg, hsupp.trans (Nat.add_le_add_right (Finset.card_le_univ _) 1)⟩

/-- Integrality-necessity witness: $(1/2, 1/2, 1/2)$ lies in $[0, 1]^3$ yet sums to $3/2 \neq 2$, so
no mixed strategy over $2$-element subsets of `Fin 3` can realize it. -/
theorem not_exists_stdSimplex_half_fin_three :
    ¬ ∃ σ : Convexity.StdSimplex ℝ {X : Finset (Fin 3) // X.card = 2},
        ∀ x : Fin 3, finsetMarginal σ x = (1 : ℝ) / 2 := by
  rw [exists_stdSimplex_finsetMarginal_eq_iff]
  rintro ⟨_, hsum⟩
  norm_num at hsum

/-- Boundary case $r = 0$: the zero vector is realized on `{X : Finset (Fin 3) // X.card = 0}` by
the unique distribution supported on $\emptyset$. -/
theorem exists_stdSimplex_empty_zero :
    ∃ σ : Convexity.StdSimplex ℝ {X : Finset (Fin 3) // X.card = 0},
      ∀ x : Fin 3, finsetMarginal σ x = 0 := by
  obtain ⟨σ, hmarg, _⟩ := exists_stdSimplex_finsetMarginal_eq (α := Fin 3) 0 (fun _ ↦ 0)
    (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) (by simp)
  exact ⟨σ, hmarg⟩

end Witnesses

end Optimization
