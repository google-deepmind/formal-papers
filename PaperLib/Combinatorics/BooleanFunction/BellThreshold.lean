module

public import PaperLib.Combinatorics.BooleanFunction.ExpectationThreshold
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.BooleanFunction.ParkPham
import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold

/-!
# Bell's Optimal Constants and $\varepsilon$-Dependent Park–Pham Bounds

Finite-combinatorial proofs under standard Lean axioms of Tolson Bell's explicit-constant
refinements of the Park–Pham theorem (Bell, *The Electronic Journal of Combinatorics* 30(2), 2023,
P2.25):

1. **Minimum $q$-cover cost** (`BooleanFunction.minCoverCost`) and its capped form on finite set
   families $\mathcal{H} \subseteq \mathcal{P}(X)$.
2. **Optimal-constant Park–Pham threshold bound** (`BooleanFunction.bell_park_pham_criticalProb`
   and `BooleanFunction.criticalProb_le_bell`): for every finite ground type $X$ and every
   nontrivial upper set $\mathcal{F} \subseteq \mathcal{P}(X)$,
   $$q(\mathcal{F}) \le p_c(\mathcal{F})
     \le 8\,q(\mathcal{F})\,\log_2\bigl(2\ell_0(\mathcal{F})\bigr).$$
3. **$\varepsilon$-dependent high-probability Park–Pham bound**
   (`BooleanFunction.bell_park_pham_eps_bound`): for every finite ground type $X$, every nontrivial
   upper set $\mathcal{F} \subseteq \mathcal{P}(X)$, every $\varepsilon \in (0, 1)$, and every
   $p \in [0, 1]$ with $p > 48\,q(\mathcal{F})\,\log_2(\ell_0(\mathcal{F}) / \varepsilon)$,
   $$\mu_p(\mathcal{F}) > 1 - \varepsilon.$$

## Main declarations

- `BooleanFunction.minCoverCost`, `BooleanFunction.minCoverCost_def`,
  `BooleanFunction.minCoverCost_le_of_cover`, `BooleanFunction.exists_cover_eq_minCoverCost`,
  `BooleanFunction.lt_minCoverCost_of_not_isPSmall`
- `BooleanFunction.maxMinimalCard_pos`
- `BooleanFunction.criticalProb_le_bell`, `BooleanFunction.bell_park_pham_criticalProb`,
  `BooleanFunction.one_half_lt_pBiasedMeasure_of_bell`
- `BooleanFunction.bell_park_pham_eps_bound`

## References

* Bryce Alan Christopherson, Darian Colgrove, *Conditional Park--Pham Bounds under Positive
  Correlation*, arXiv:2402.17872 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### Minimum $q$-Cover Cost and Minimal-Width Positivity -/

section MinCoverCost

/-- The minimum $q$-cover cost $\min\{\sum_{T \in \mathcal{G}} q^{|T|} \mid \mathcal{G}
\text{ covers } \mathcal{H}\}$ of a finite family $\mathcal{H} \subseteq \mathcal{P}(X)$. -/
def minCoverCost {X : Type*} (q : ℝ) (ℋ : Finset (Finset X)) : ℝ :=
  sInf {c : ℝ | ∃ 𝒢 : Finset (Finset X),
    (∀ S ∈ ℋ, ∃ T ∈ 𝒢, T ⊆ S) ∧ c = ∑ T ∈ 𝒢, q ^ T.card}

/-- Definitional unfolding of `BooleanFunction.minCoverCost`. -/
lemma minCoverCost_def {X : Type*} (q : ℝ) (ℋ : Finset (Finset X)) :
    minCoverCost q ℋ =
      sInf {c : ℝ | ∃ 𝒢 : Finset (Finset X),
        (∀ S ∈ ℋ, ∃ T ∈ 𝒢, T ⊆ S) ∧ c = ∑ T ∈ 𝒢, q ^ T.card} := rfl

/-- Any cover $\mathcal{G}$ of $\mathcal{H}$ upper-bounds `BooleanFunction.minCoverCost` for
$q \ge 0$. -/
lemma minCoverCost_le_of_cover {X : Type*} {q : ℝ} (hq : 0 ≤ q) {ℋ 𝒢 : Finset (Finset X)}
    (hCov : ∀ S ∈ ℋ, ∃ T ∈ 𝒢, T ⊆ S) :
    minCoverCost q ℋ ≤ ∑ T ∈ 𝒢, q ^ T.card := by
  refine csInf_le ⟨0, ?_⟩ ⟨𝒢, hCov, rfl⟩
  rintro c ⟨𝒢', _, rfl⟩
  exact Finset.sum_nonneg fun T _ ↦ pow_nonneg hq T.card

/-- On a finite ground type, the infimum `BooleanFunction.minCoverCost` is attained by some cover
$\mathcal{G}$ of $\mathcal{H}$. -/
lemma exists_cover_eq_minCoverCost {X : Type*} [Finite X] (q : ℝ) (ℋ : Finset (Finset X)) :
    ∃ 𝒢 : Finset (Finset X), (∀ S ∈ ℋ, ∃ T ∈ 𝒢, T ⊆ S) ∧
      ∑ T ∈ 𝒢, q ^ T.card = minCoverCost q ℋ := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  let E : Set ℝ := {c : ℝ | ∃ 𝒢 : Finset (Finset X),
    (∀ S ∈ ℋ, ∃ T ∈ 𝒢, T ⊆ S) ∧ c = ∑ T ∈ 𝒢, q ^ T.card}
  have hFin : E.Finite := by
    refine (Set.finite_univ (α := Finset (Finset X))).image
      (fun 𝒢 : Finset (Finset X) ↦ ∑ T ∈ 𝒢, q ^ T.card) |>.subset ?_
    rintro c ⟨𝒢, _, rfl⟩
    exact ⟨𝒢, Set.mem_univ 𝒢, rfl⟩
  have hNe : E.Nonempty := ⟨∑ T ∈ ℋ, q ^ T.card, ℋ, fun S hS ↦ ⟨S, hS, subset_rfl⟩, rfl⟩
  obtain ⟨𝒢, hCov, hEq⟩ := hFin.isClosed.csInf_mem hNe hFin.bddBelow
  exact ⟨𝒢, hCov, hEq.symm⟩

/-- If every cover of $\mathcal{H}$ has $q$-cost strictly greater than $1/2$, then
`1 / 2 < minCoverCost q ℋ`. -/
lemma lt_minCoverCost_of_not_isPSmall {X : Type*} [Finite X] {q : ℝ} {ℋ : Finset (Finset X)}
    (hNot : ∀ 𝒢 : Finset (Finset X),
      (∀ S ∈ ℋ, ∃ T ∈ 𝒢, T ⊆ S) → (1 / 2 : ℝ) < ∑ T ∈ 𝒢, q ^ T.card) :
    (1 / 2 : ℝ) < minCoverCost q ℋ := by
  obtain ⟨𝒢, hCov, hEq⟩ := exists_cover_eq_minCoverCost q ℋ
  exact hEq ▸ hNot 𝒢 hCov

/-- Every nontrivial upper set has positive maximum minimal-element cardinality
$\ell_0(\mathcal{F}) \ge 1$. -/
lemma maxMinimalCard_pos {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsNontrivialUpperSet ℱ) : 1 ≤ maxMinimalCard ℱ := by
  have hUniv : Finset.univ ∈ upperClosureFamily (minimalElements ℱ) := by
    rw [upperClosureFamily_minimalElements hℱ.isUpperSet]
    exact hℱ.univ_mem
  obtain ⟨S, hS, _⟩ := hUniv
  have hSNe : S ≠ ∅ := fun hEq ↦ hℱ.empty_notMem (hEq ▸ (mem_minimalElements_iff.mp hS).1)
  have hCardPos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hSNe)
  exact hCardPos.trans (Finset.le_sup (f := Finset.card) hS)

end MinCoverCost

/-! ### Private Fragment-Halving Infrastructure -/

section FragmentHelpers

private def bellCanon {X : Type*} (ℋ : Finset (Finset X)) (Z : Finset X) : Finset X :=
  by classical exact if h : ∃ S ∈ ℋ, S ⊆ Z then h.choose else ∅

private lemma bellCanon_mem {X : Type*} {ℋ : Finset (Finset X)} {Z : Finset X}
    (h : ∃ S ∈ ℋ, S ⊆ Z) : bellCanon ℋ Z ∈ ℋ := by
  classical simp only [bellCanon, h, ↓reduceDIte]; exact h.choose_spec.1

private lemma bellCanon_subset {X : Type*} {ℋ : Finset (Finset X)} {Z : Finset X}
    (h : ∃ S ∈ ℋ, S ⊆ Z) : bellCanon ℋ Z ⊆ Z := by
  classical simp only [bellCanon, h, ↓reduceDIte]; exact h.choose_spec.2

private def bellSmall {X : Type*} [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) (W : Finset X) : Finset (Finset X) :=
  (ℋ.image (· \ W)).filter fun T ↦ T.card ≤ 2 ^ k - 1

private def bellBad {X : Type*} [Fintype X] [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) (W : Finset X) : Finset (Finset X) :=
  by classical
  exact Finset.univ.filter fun T ↦
    Disjoint W T ∧ 2 ^ k ≤ T.card ∧ (∃ S ∈ ℋ, S ⊆ W ∪ T) ∧
      T = bellCanon ℋ (W ∪ T) \ W

private lemma bell_cover_of_small_union_bad {X : Type*} [Fintype X] [DecidableEq X]
    (ℋ : Finset (Finset X)) (k : ℕ) (W : Finset X) {𝒢₁ : Finset (Finset X)}
    (h𝒢₁ : ∀ T ∈ bellSmall ℋ k W, ∃ U ∈ 𝒢₁, U ⊆ T) :
    ∀ S ∈ ℋ, ∃ U ∈ 𝒢₁ ∪ bellBad ℋ k W, U ⊆ S := by
  intro S hS
  let ℱS : Finset (Finset X) := (ℋ.filter fun S' ↦ S' ⊆ W ∪ S).image (· \ W)
  have hNe : ℱS.Nonempty :=
    ⟨S \ W, Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.subset_union_right⟩, rfl⟩⟩
  obtain ⟨T, hTMem, hTMin⟩ := Finset.exists_min_image ℱS Finset.card hNe
  obtain ⟨S', hS'Filt, rfl⟩ := Finset.mem_image.mp hTMem
  obtain ⟨hS'ℋ, hS'Sub⟩ := Finset.mem_filter.mp hS'Filt
  have hTSubS : S' \ W ⊆ S := fun x hx ↦ by
    obtain ⟨hxS', hxW⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hS'Sub hxS')).resolve_left hxW
  by_cases hSmall : (S' \ W).card ≤ 2 ^ k - 1
  · have hInSmall : S' \ W ∈ bellSmall ℋ k W :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hS'ℋ, hSmall⟩
    obtain ⟨U, hU, hUT⟩ := h𝒢₁ (S' \ W) hInSmall
    exact ⟨U, Finset.mem_union_left _ hU, hUT.trans hTSubS⟩
  · have hCardGe : 2 ^ k ≤ (S' \ W).card := by
      have hOne : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    have hZ : ∃ R ∈ ℋ, R ⊆ W ∪ (S' \ W) := ⟨S', hS'ℋ, fun x hx ↦ by
      by_cases hxW : x ∈ W
      · exact Finset.mem_union_left _ hxW
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)⟩
    have hCanonEq : S' \ W = bellCanon ℋ (W ∪ (S' \ W)) \ W := by
      set Sstar := bellCanon ℋ (W ∪ (S' \ W))
      have hSstarℋ : Sstar ∈ ℋ := bellCanon_mem hZ
      have hSstarSub : Sstar ⊆ W ∪ (S' \ W) := bellCanon_subset hZ
      have hSubT : Sstar \ W ⊆ S' \ W := fun x hx ↦ by
        obtain ⟨hxSt, hxW⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp (hSstarSub hxSt)).resolve_left hxW
      have hSstarInℱ : Sstar \ W ∈ ℱS :=
        Finset.mem_image.mpr ⟨Sstar, Finset.mem_filter.mpr ⟨hSstarℋ,
          hSstarSub.trans (Finset.union_subset_union_right hTSubS)⟩, rfl⟩
      exact (Finset.eq_of_subset_of_card_le hSubT (hTMin _ hSstarInℱ)).symm
    have hInBad : S' \ W ∈ bellBad ℋ k W := by
      classical unfold bellBad
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.disjoint_sdiff, hCardGe, hZ, hCanonEq⟩
    exact ⟨S' \ W, Finset.mem_union_right _ hInBad, hTSubS⟩

private lemma minCoverCost_le_small_add_bad {X : Type*} [Fintype X] [DecidableEq X]
    {q : ℝ} (hq : 0 ≤ q) (ℋ : Finset (Finset X)) (k : ℕ) (W : Finset X) :
    minCoverCost q ℋ ≤
      minCoverCost q (bellSmall ℋ k W) + ∑ T ∈ bellBad ℋ k W, q ^ T.card := by
  obtain ⟨𝒢₁, h𝒢₁Cov, h𝒢₁Eq⟩ := exists_cover_eq_minCoverCost q (bellSmall ℋ k W)
  have hCov := bell_cover_of_small_union_bad ℋ k W h𝒢₁Cov
  have hLe := minCoverCost_le_of_cover hq hCov
  have hInter : 0 ≤ ∑ U ∈ 𝒢₁ ∩ bellBad ℋ k W, q ^ U.card :=
    Finset.sum_nonneg fun U _ ↦ pow_nonneg hq U.card
  have hUI := Finset.sum_union_inter (s₁ := 𝒢₁) (s₂ := bellBad ℋ k W)
    (f := fun U : Finset X ↦ q ^ U.card)
  linarith

private lemma bell_weight_mul_pow_le_union {X : Type*} [Fintype X] [DecidableEq X]
    {q p₀ : ℝ} (hq : 0 < q) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) {W T : Finset X} (hDisj : Disjoint W T) :
    pBiasedWeight p₀ W * q ^ T.card ≤ pBiasedWeight p₀ (W ∪ T) * (q / p₀) ^ T.card := by
  have hCardU : (W ∪ T).card = W.card + T.card := Finset.card_union_of_disjoint hDisj
  have hLeUniv : (W ∪ T).card ≤ Fintype.card X := Finset.card_le_univ _
  have hSub : Fintype.card X - W.card = (Fintype.card X - (W ∪ T).card) + T.card := by omega
  have hqEq : q ^ T.card = p₀ ^ T.card * (q / p₀) ^ T.card := by
    rw [← mul_pow, mul_div_cancel₀ q hp₀.1.ne']
  have hEq : pBiasedWeight p₀ W * q ^ T.card =
      pBiasedWeight p₀ (W ∪ T) * (1 - p₀) ^ T.card * (q / p₀) ^ T.card := by
    rw [pBiasedWeight_def, pBiasedWeight_def, hSub, hCardU, hqEq, pow_add, pow_add]; ring
  rw [hEq]
  have hPowLe : (1 - p₀) ^ T.card ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hp₀.2) (by linarith [hp₀.1])
  have hWNonneg : 0 ≤ pBiasedWeight p₀ (W ∪ T) := pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ (W ∪ T)
  have hRatioNonneg : 0 ≤ (q / p₀) ^ T.card := pow_nonneg (div_nonneg hq.le hp₀.1.le) _
  calc pBiasedWeight p₀ (W ∪ T) * (1 - p₀) ^ T.card * (q / p₀) ^ T.card
        ≤ pBiasedWeight p₀ (W ∪ T) * 1 * (q / p₀) ^ T.card := by gcongr
    _ = pBiasedWeight p₀ (W ∪ T) * (q / p₀) ^ T.card := by ring

private lemma sum_pBiasedWeight_bellBad_le_of_bound {X : Type*} [Fintype X] [DecidableEq X]
    {q p₀ c B : ℝ} (hq : 0 < q) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (hc : 0 < c) (hcq : c * q ≤ p₀)
    (hB : 0 ≤ B) (k : ℕ) (ℋ : Finset (Finset X))
    (hBound : ∀ S ∈ ℋ,
      (∑ T ∈ S.powerset, if 2 ^ k ≤ T.card then (1 / c : ℝ) ^ T.card else 0) ≤ B) :
    ∑ W : Finset X, pBiasedWeight p₀ W * (∑ T ∈ bellBad ℋ k W, q ^ T.card) ≤ B := by
  classical
  let P : Finset (Finset X × Finset X) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.2 ∈ bellBad ℋ k p.1
  let Q : Finset (Finset X × Finset X) :=
    (Finset.univ ×ˢ Finset.univ).filter fun y ↦
      (∃ S ∈ ℋ, S ⊆ y.1) ∧ y.2 ⊆ bellCanon ℋ y.1 ∧ 2 ^ k ≤ y.2.card
  let Φ : Finset X × Finset X → Finset X × Finset X := fun p ↦ (p.1 ∪ p.2, p.2)
  have hInj : Set.InjOn Φ (P : Set (Finset X × Finset X)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    unfold bellBad at h1 h2
    have hD1 : Disjoint p₁.1 p₁.2 := (Finset.mem_filter.mp h1).2.1
    have hD2 : Disjoint p₂.1 p₂.2 := (Finset.mem_filter.mp h2).2.1
    obtain ⟨hU, hT⟩ := Prod.mk.inj hEq
    refine Prod.ext ?_ hT
    calc p₁.1 = (p₁.1 ∪ p₁.2) \ p₁.2 := (Finset.union_sdiff_cancel_right hD1).symm
      _ = (p₂.1 ∪ p₂.2) \ p₂.2 := by rw [hU, hT]
      _ = p₂.1 := Finset.union_sdiff_cancel_right hD2
  have hImgSub : P.image Φ ⊆ Q := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have hBad := (Finset.mem_filter.mp hp).2
    unfold bellBad at hBad
    obtain ⟨_, _, hGe, hZ, hEqT⟩ := Finset.mem_filter.mp hBad
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        hZ, hEqT ▸ Finset.sdiff_subset, hGe⟩
  have hRatio : q / p₀ ≤ 1 / c := by
    rw [div_le_div_iff₀ hp₀.1 hc]; linarith
  have hSum1 : ∑ W : Finset X, pBiasedWeight p₀ W * (∑ T ∈ bellBad ℋ k W, q ^ T.card) =
      ∑ p ∈ P, pBiasedWeight p₀ p.1 * q ^ p.2.card := by
    simp_rw [Finset.mul_sum]; simp only [P, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hSum2 : ∑ p ∈ P, pBiasedWeight p₀ p.1 * q ^ p.2.card ≤
      ∑ p ∈ P, pBiasedWeight p₀ (Φ p).1 * (q / p₀) ^ (Φ p).2.card := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hBad := (Finset.mem_filter.mp hp).2; unfold bellBad at hBad
    exact bell_weight_mul_pow_le_union hq hp₀ (Finset.mem_filter.mp hBad).2.1
  have hSum3 : ∑ p ∈ P, pBiasedWeight p₀ (Φ p).1 * (q / p₀) ^ (Φ p).2.card ≤
      ∑ y ∈ Q, pBiasedWeight p₀ y.1 * (q / p₀) ^ y.2.card := by
    rw [← Finset.sum_image (f := fun y : Finset X × Finset X ↦
      pBiasedWeight p₀ y.1 * (q / p₀) ^ y.2.card) hInj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hImgSub fun y _ _ ↦
      mul_nonneg (pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ y.1)
        (pow_nonneg (div_nonneg hq.le hp₀.1.le) _)
  have hSum4 : ∑ y ∈ Q, pBiasedWeight p₀ y.1 * (q / p₀) ^ y.2.card ≤
      ∑ Z : Finset X, pBiasedWeight p₀ Z * B := by
    simp only [Q, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun Z _ ↦ ?_
    have hWNonneg : 0 ≤ pBiasedWeight p₀ Z := pBiasedWeight_nonneg ⟨hp₀.1.le, hp₀.2⟩ Z
    by_cases hZ : ∃ S ∈ ℋ, S ⊆ Z
    · have hSBound := hBound (bellCanon ℋ Z) (bellCanon_mem hZ)
      have hTerm : ∀ T : Finset X,
          (if (∃ S ∈ ℋ, S ⊆ Z) ∧ T ⊆ bellCanon ℋ Z ∧ 2 ^ k ≤ T.card then
              pBiasedWeight p₀ Z * (q / p₀) ^ T.card else 0) ≤
            if T ∈ (bellCanon ℋ Z).powerset then
              pBiasedWeight p₀ Z * (if 2 ^ k ≤ T.card then (1 / c : ℝ) ^ T.card else 0)
            else 0 := fun T ↦ by
        by_cases hT : T ⊆ bellCanon ℋ Z
        · have hMemP : T ∈ (bellCanon ℋ Z).powerset := Finset.mem_powerset.mpr hT
          simp only [hZ, hT, hMemP, true_and, ↓reduceIte]
          by_cases hGe : 2 ^ k ≤ T.card
          · simp only [hGe, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg hq.le hp₀.1.le) hRatio T.card) hWNonneg
          · simp only [hGe, ↓reduceIte, mul_zero, le_refl]
        · have hNotMemP : T ∉ (bellCanon ℋ Z).powerset := by simpa [Finset.mem_powerset] using hT
          simp [hT, hNotMemP]
      calc ∑ T : Finset X, (if (∃ S ∈ ℋ, S ⊆ Z) ∧ T ⊆ bellCanon ℋ Z ∧ 2 ^ k ≤ T.card then
              pBiasedWeight p₀ Z * (q / p₀) ^ T.card else 0)
            ≤ ∑ T : Finset X, (if T ∈ (bellCanon ℋ Z).powerset then
                pBiasedWeight p₀ Z * (if 2 ^ k ≤ T.card then (1 / c : ℝ) ^ T.card else 0)
                else 0) := Finset.sum_le_sum fun T _ ↦ hTerm T
        _ = ∑ T ∈ (bellCanon ℋ Z).powerset,
              pBiasedWeight p₀ Z * (if 2 ^ k ≤ T.card then (1 / c : ℝ) ^ T.card else 0) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = pBiasedWeight p₀ Z *
              ∑ T ∈ (bellCanon ℋ Z).powerset,
                (if 2 ^ k ≤ T.card then (1 / c : ℝ) ^ T.card else 0) := (Finset.mul_sum ..).symm
        _ ≤ pBiasedWeight p₀ Z * B := mul_le_mul_of_nonneg_left hSBound hWNonneg
    · simp only [hZ, false_and, ↓reduceIte, Finset.sum_const_zero]
      exact mul_nonneg hWNonneg hB
  calc ∑ W : Finset X, pBiasedWeight p₀ W * (∑ T ∈ bellBad ℋ k W, q ^ T.card)
        ≤ ∑ Z : Finset X, pBiasedWeight p₀ Z * B := hSum1 ▸ (hSum2.trans (hSum3.trans hSum4))
    _ = (∑ Z : Finset X, pBiasedWeight p₀ Z) * B := (Finset.sum_mul ..).symm
    _ = B := by rw [sum_pBiasedWeight_eq_one, one_mul]

private lemma one_sub_pow_mem_Icc_of_Ioc' {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    1 - (1 - p₀) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp₀.2) (by linarith [hp₀.1])),
    sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp₀.2) k)⟩

private lemma one_sub_pow_le_nat_mul' {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    1 - (1 - p) ^ k ≤ (k : ℝ) * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hPowLe : (1 - p) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
    push_cast; rw [pow_succ]; nlinarith [hp.1]

end FragmentHelpers

/-! ### Bell's Park–Pham Theorem with Optimal Constant ($8\,q\,\log_2(2\ell_0)$) -/

section BellOptimalConstant

private def bellStepErr : ℕ → ℝ
  | 0 => 1 / 8
  | 1 => 1 / 16
  | k => (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k

private def bellCumErr : ℕ → ℝ
  | 0 => 0
  | k + 1 => bellCumErr k + bellStepErr k

private lemma bellStepErr_nonneg (k : ℕ) : 0 ≤ bellStepErr k := by
  match k with
  | 0 => norm_num [bellStepErr]
  | 1 => norm_num [bellStepErr]
  | k + 2 =>
    dsimp only [bellStepErr]
    exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)

private lemma bellCumErr_eq_add_two : ∀ k : ℕ,
    bellCumErr (k + 2) = 11 / 48 - (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)
  | 0 => by norm_num [bellCumErr, bellStepErr]
  | k + 1 => by
    have ih := bellCumErr_eq_add_two k
    rw [bellCumErr, ih, show bellStepErr (k + 2) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) from rfl,
      pow_succ (1 / 4 : ℝ) (k + 1)]
    ring

private lemma bellCumErr_le (k : ℕ) : bellCumErr k ≤ 11 / 48 := by
  match k with
  | 0 => norm_num [bellCumErr]
  | 1 => norm_num [bellCumErr, bellStepErr]
  | k + 2 =>
    rw [bellCumErr_eq_add_two k]
    have hPos : (0 : ℝ) ≤ (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by positivity
    linarith

private lemma two_mul_le_two_pow_of_two_le : ∀ k : ℕ, 2 ≤ k → 2 * k ≤ 2 ^ k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by norm_num
  | k + 3, _ => by
    have ih := two_mul_le_two_pow_of_two_le (k + 2) (by omega)
    rw [pow_succ]; omega

private lemma card_powerset_filter_two_le {X : Type*} {S : Finset X} (hS : S.card ≤ 3) :
    (S.powerset.filter fun T ↦ 2 ≤ T.card).card ≤ 4 := by
  classical
  let small : Finset (Finset X) := insert ∅ (S.image fun x ↦ ({x} : Finset X))
  have hSub : small ⊆ S.powerset.filter fun T ↦ T.card ≤ 1 := by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hImg
    · simp
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hImg
      simp [Finset.singleton_subset_iff.mpr hx]
  have hDisj : Disjoint (S.powerset.filter fun T ↦ 2 ≤ T.card)
      (S.powerset.filter fun T ↦ T.card ≤ 1) := by
    rw [Finset.disjoint_left]; intro T h1 h2
    have hA := (Finset.mem_filter.mp h1).2
    have hB := (Finset.mem_filter.mp h2).2
    omega
  have hUnion : (S.powerset.filter fun T ↦ 2 ≤ T.card) ∪
      (S.powerset.filter fun T ↦ T.card ≤ 1) = S.powerset := by
    ext T; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
      by_cases h2 : 2 ≤ T.card
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, by omega⟩⟩
  have hAdd : (S.powerset.filter fun T ↦ 2 ≤ T.card).card +
      (S.powerset.filter fun T ↦ T.card ≤ 1).card = 2 ^ S.card := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_powerset]
  have hSmallCard : small.card = 1 + S.card := by
    have hNot : (∅ : Finset X) ∉ S.image (fun x ↦ ({x} : Finset X)) := by simp
    rw [Finset.card_insert_of_notMem hNot,
      Finset.card_image_of_injective S Finset.singleton_injective]; omega
  have hSmallLe : 1 + S.card ≤ (S.powerset.filter fun T ↦ T.card ≤ 1).card :=
    hSmallCard ▸ Finset.card_le_card hSub
  have hCases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hCases with h | h | h | h <;> rw [h] at hAdd hSmallLe <;> norm_num at hAdd <;> omega

private lemma powerset_bell_bound {X : Type*} (k : ℕ) {S : Finset X}
    (hS : S.card ≤ 2 ^ (k + 1) - 1) :
    (∑ T ∈ S.powerset, if 2 ^ k ≤ T.card then (1 / 8 : ℝ) ^ T.card else 0) ≤ bellStepErr k := by
  classical
  match k with
  | 0 =>
    dsimp only [bellStepErr]
    have hCard : S.card ≤ 1 := by simpa using hS
    by_cases hEmpty : S = ∅
    · subst hEmpty; simp
    · have hCardEq : S.card = 1 := by
        have hPos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hEmpty); omega
      rw [Finset.sum_eq_single S]
      · simp [hCardEq]
      · intro T hT hNe
        have hSub := Finset.mem_powerset.mp hT
        have hLt : T.card < 1 := by
          have := Finset.card_lt_card (hSub.ssubset_of_ne hNe); omega
        simp [show ¬ (1 ≤ T.card) by omega]
      · intro hAbs; exact absurd (Finset.mem_powerset_self S) hAbs
  | 1 =>
    dsimp only [bellStepErr]
    have hCard : S.card ≤ 3 := by simpa using hS
    calc ∑ T ∈ S.powerset, (if 2 ^ 1 ≤ T.card then (1 / 8 : ℝ) ^ T.card else 0)
          ≤ ∑ T ∈ S.powerset, (if 2 ≤ T.card then (1 / 8 : ℝ) ^ 2 else 0) := by
            refine Finset.sum_le_sum fun T _ ↦ ?_
            by_cases hGe : 2 ≤ T.card
            · simp only [pow_one, hGe, ↓reduceIte]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hGe
            · simp [hGe]
      _ = ((S.powerset.filter fun T ↦ 2 ≤ T.card).card : ℝ) * (1 / 8 : ℝ) ^ 2 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (1 / 8 : ℝ) ^ 2 := by
            gcongr; exact_mod_cast card_powerset_filter_two_le hCard
      _ = 1 / 16 := by norm_num
  | k + 2 =>
    dsimp only [bellStepErr]
    have hPowPos : 1 ≤ 2 ^ (k + 3) := Nat.one_le_two_pow
    have hLe2 : 2 * (k + 2) ≤ 2 ^ (k + 2) := two_mul_le_two_pow_of_two_le (k + 2) (by omega)
    calc ∑ T ∈ S.powerset, (if 2 ^ (k + 2) ≤ T.card then (1 / 8 : ℝ) ^ T.card else 0)
          ≤ ∑ _T ∈ S.powerset, (1 / 8 : ℝ) ^ (2 ^ (k + 2)) := by
            refine Finset.sum_le_sum fun T _ ↦ ?_
            by_cases hGe : 2 ^ (k + 2) ≤ T.card
            · simp only [hGe, ↓reduceIte]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hGe
            · simp only [hGe, ↓reduceIte]; positivity
      _ = (2 : ℝ) ^ S.card * (1 / 8 : ℝ) ^ (2 ^ (k + 2)) := by
            rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ (2 ^ (k + 3) - 1) * (1 / 8 : ℝ) ^ (2 ^ (k + 2)) := by
            gcongr; exact one_le_two
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 ^ (k + 2)) := by
            have hMul : (2 : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 3) - 1) * (1 / 8 : ℝ) ^ (2 ^ (k + 2))) =
                (1 / 2 : ℝ) ^ (2 ^ (k + 2)) := by
              calc (2 : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 3) - 1) * (1 / 8 : ℝ) ^ (2 ^ (k + 2)))
                    = (2 : ℝ) ^ (2 ^ (k + 3) - 1 + 1) * (1 / 8 : ℝ) ^ (2 ^ (k + 2)) := by
                      rw [pow_succ']; ring
                _ = (2 : ℝ) ^ (2 * 2 ^ (k + 2)) * (1 / 8 : ℝ) ^ (2 ^ (k + 2)) := by
                      rw [Nat.sub_add_cancel hPowPos, pow_succ']
                _ = ((2 : ℝ) ^ 2 * (1 / 8 : ℝ)) ^ (2 ^ (k + 2)) := by rw [pow_mul, ← mul_pow]
                _ = (1 / 2 : ℝ) ^ (2 ^ (k + 2)) := by norm_num
            linarith
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * (k + 2)) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hLe2) (by norm_num)
      _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 2) := by rw [pow_mul]; norm_num

private lemma min_le_min_add {a b c d : ℝ} (hab : a ≤ b + c) (hc : 0 ≤ c) :
    min a d ≤ min b d + c := by
  rcases le_total b d with hbd | hdb
  · rw [min_eq_left hbd]; exact (min_le_left a d).trans hab
  · rw [min_eq_right hdb]; linarith [min_le_right a d]

private lemma capped_minCoverCost_le {X : Type*} [Fintype X]
    {q p₀ : ℝ} (hq : 0 < q) (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (h8 : 8 * q ≤ p₀) :
    ∀ (k : ℕ) (ℋ : Finset (Finset X)), (∀ S ∈ ℋ, S.card ≤ 2 ^ k - 1) →
      min (minCoverCost q ℋ) (1 / 2 : ℝ) ≤
        (1 / 2 : ℝ) * pBiasedMeasure (1 - (1 - p₀) ^ k) {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} +
          bellCumErr k
  | 0, ℋ, hCard => by
    classical
    by_cases hE : (∅ : Finset X) ∈ ℋ
    · have hMem : (∅ : Finset X) ∈ {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} := ⟨∅, hE, subset_rfl⟩
      simp only [pow_zero, sub_self, pBiasedMeasure_zero, hMem, ↓reduceIte, mul_one, bellCumErr,
        add_zero]
      exact min_le_right _ _
    · have hEqEmpty : ℋ = ∅ := by
        ext S; simp only [Finset.notMem_empty, iff_false]
        intro hS
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hCard S hS)
        exact hE (hS0 ▸ hS)
      subst hEqEmpty
      have hCost0 : minCoverCost q (∅ : Finset (Finset X)) ≤ 0 := by
        simpa using minCoverCost_le_of_cover hq.le (ℋ := (∅ : Finset (Finset X)))
          (𝒢 := (∅ : Finset (Finset X))) (by simp)
      simp only [pow_zero, sub_self, bellCumErr, add_zero]
      have hMeas : pBiasedMeasure 0 {A : Finset X | ∃ S ∈ (∅ : Finset (Finset X)), S ⊆ A} = 0 := by
        simp
      rw [hMeas, mul_zero]
      exact (min_le_left _ _).trans hCost0
  | k + 1, ℋ, hCard => by
    classical
    set p_k : ℝ := 1 - (1 - p₀) ^ k
    have hp_kIcc : p_k ∈ Set.Icc (0 : ℝ) 1 := one_sub_pow_mem_Icc_of_Ioc' hp₀ k
    have hp₀Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.1.le, hp₀.2⟩
    have hSmallCard : ∀ W : Finset X, ∀ T ∈ bellSmall ℋ k W, T.card ≤ 2 ^ k - 1 :=
      fun W T hT ↦ (Finset.mem_filter.mp hT).2
    have hStep : ∀ W : Finset X,
        min (minCoverCost q ℋ) (1 / 2 : ℝ) ≤
          ((1 / 2 : ℝ) *
              pBiasedMeasure p_k {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}} +
            bellCumErr k) +
          ∑ T ∈ bellBad ℋ k W, q ^ T.card := fun W ↦ by
      have hBadNonneg : 0 ≤ ∑ T ∈ bellBad ℋ k W, q ^ T.card :=
        Finset.sum_nonneg fun T _ ↦ pow_nonneg hq.le T.card
      have hCap := min_le_min_add (d := (1 / 2 : ℝ))
        (minCoverCost_le_small_add_bad hq.le ℋ k W) hBadNonneg
      have hIH := capped_minCoverCost_le hq hp₀ h8 k (bellSmall ℋ k W) (hSmallCard W)
      have hSub : {A : Finset X | ∃ T ∈ bellSmall ℋ k W, T ⊆ A} ⊆
          {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}} := fun A ⟨T, hT, hTA⟩ ↦ by
        obtain ⟨S, hSℋ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hT).1
        refine ⟨S, hSℋ, fun x hx ↦ ?_⟩
        by_cases hxW : x ∈ W
        · exact Finset.mem_union_left _ hxW
        · exact Finset.mem_union_right _ (hTA (Finset.mem_sdiff.mpr ⟨hx, hxW⟩))
      have hMeasLe := pBiasedMeasure_mono hp_kIcc hSub
      linarith
    have hAvg : min (minCoverCost q ℋ) (1 / 2 : ℝ) ≤
        (∑ W : Finset X, pBiasedWeight p₀ W *
            ((1 / 2 : ℝ) *
              pBiasedMeasure p_k {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}})) +
          (∑ W : Finset X, pBiasedWeight p₀ W * bellCumErr k) +
          ∑ W : Finset X, pBiasedWeight p₀ W * (∑ T ∈ bellBad ℋ k W, q ^ T.card) := by
      calc min (minCoverCost q ℋ) (1 / 2 : ℝ)
            = (∑ W : Finset X, pBiasedWeight p₀ W) * min (minCoverCost q ℋ) (1 / 2 : ℝ) := by
              rw [sum_pBiasedWeight_eq_one, one_mul]
        _ = ∑ W : Finset X, pBiasedWeight p₀ W * min (minCoverCost q ℋ) (1 / 2 : ℝ) :=
              Finset.sum_mul ..
        _ ≤ ∑ W : Finset X, pBiasedWeight p₀ W *
              (((1 / 2 : ℝ) *
                pBiasedMeasure p_k {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}} +
                bellCumErr k) + ∑ T ∈ bellBad ℋ k W, q ^ T.card) :=
              Finset.sum_le_sum fun W _ ↦
                mul_le_mul_of_nonneg_left (hStep W) (pBiasedWeight_nonneg hp₀Icc W)
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib]
    have hCoupl : ∑ W : Finset X, pBiasedWeight p₀ W *
          ((1 / 2 : ℝ) *
            pBiasedMeasure p_k {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}}) =
        (1 / 2 : ℝ) *
          pBiasedMeasure (1 - (1 - p₀) ^ (k + 1)) {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} := by
      have hPull : ∀ W : Finset X, pBiasedWeight p₀ W *
          ((1 / 2 : ℝ) *
            pBiasedMeasure p_k {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}}) =
          (1 / 2 : ℝ) * (pBiasedWeight p₀ W *
            pBiasedMeasure p_k {A : Finset X | W ∪ A ∈ {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}}) :=
        fun _ ↦ by ring
      simp_rw [hPull, ← Finset.mul_sum,
        ← pBiasedMeasure_union_coupling p₀ p_k {B : Finset X | ∃ S ∈ ℋ, S ⊆ B}]
      congr 2; dsimp only [p_k]; rw [pow_succ]; ring
    have hConst : ∑ W : Finset X, pBiasedWeight p₀ W * bellCumErr k = bellCumErr k := by
      rw [← Finset.sum_mul, sum_pBiasedWeight_eq_one, one_mul]
    have hBad : ∑ W : Finset X, pBiasedWeight p₀ W * (∑ T ∈ bellBad ℋ k W, q ^ T.card) ≤
        bellStepErr k :=
      sum_pBiasedWeight_bellBad_le_of_bound hq hp₀ (by norm_num : (0 : ℝ) < 8) h8
        (bellStepErr_nonneg k) k ℋ (fun S hS ↦ powerset_bell_bound k (hCard S hS))
    rw [bellCumErr]
    linarith

/-- **Bell's optimal-constant upper bound on the critical probability** (Bell, *EJC* 30(2), 2023,
P2.25): for every finite ground type $X$ and every nontrivial upper set
$\mathcal{F} \subseteq \mathcal{P}(X)$,
$p_c(\mathcal{F}) \le 8\,q(\mathcal{F})\,\log_2(2\ell_0(\mathcal{F}))$. -/
theorem criticalProb_le_bell {X : Type*} [Fintype X] (ℱ : Set (Finset X))
    (hℱ : IsNontrivialUpperSet ℱ) :
    criticalProb ℱ ≤ 8 * expectationThreshold ℱ * Real.logb 2 (2 * (maxMinimalCard ℱ : ℝ)) := by
  classical
  set q : ℝ := expectationThreshold ℱ
  set ℓ₀ : ℕ := maxMinimalCard ℱ
  have hℓ₀Pos : 1 ≤ ℓ₀ := maxMinimalCard_pos hℱ
  have hqPos : 0 < q := expectationThreshold_pos hℱ
  have hLogPos : 0 < Real.logb 2 (2 * (ℓ₀ : ℝ)) := by
    have hGe2 : (2 : ℝ) ≤ 2 * (ℓ₀ : ℝ) := by
      have : (1 : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast hℓ₀Pos
      linarith
    exact Real.logb_pos one_lt_two (by linarith)
  by_contra hLt
  push Not at hLt
  have hPcLt1 : criticalProb ℱ < 1 := criticalProb_lt_one hℱ
  have hDivGt : q < criticalProb ℱ / (8 * Real.logb 2 (2 * (ℓ₀ : ℝ))) := by
    rw [lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hLogPos)]; linarith
  set q' : ℝ := (q + criticalProb ℱ / (8 * Real.logb 2 (2 * (ℓ₀ : ℝ)))) / 2
  have hqLt : q < q' := by dsimp only [q']; linarith
  have hq'Pos : 0 < q' := hqPos.trans hqLt
  have hpLtPc : 8 * q' * Real.logb 2 (2 * (ℓ₀ : ℝ)) < criticalProb ℱ := by
    have hq'Lt : q' < criticalProb ℱ / (8 * Real.logb 2 (2 * (ℓ₀ : ℝ))) := by
      dsimp only [q']; linarith
    have hMul := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hLogPos)).mp hq'Lt
    linarith
  have hpLe1 : 8 * q' * Real.logb 2 (2 * (ℓ₀ : ℝ)) ≤ 1 := (hpLtPc.trans hPcLt1).le
  set k : ℕ := Nat.log 2 ℓ₀ + 1
  have hkLe : (k : ℝ) ≤ Real.logb 2 (2 * (ℓ₀ : ℝ)) := by
    have hPowLe : (2 : ℝ) ^ k ≤ 2 * (ℓ₀ : ℝ) := by
      have hN : 2 ^ Nat.log 2 ℓ₀ ≤ ℓ₀ := Nat.pow_log_le_self 2 (by omega : ℓ₀ ≠ 0)
      have hMul2 : 2 ^ k ≤ 2 * ℓ₀ := by dsimp only [k]; rw [pow_succ']; omega
      exact_mod_cast hMul2
    have hLog := Real.logb_le_logb_of_le one_lt_two (pow_pos zero_lt_two k) hPowLe
    simpa [Real.logb_pow, Real.logb_self_eq_one one_lt_two] using hLog
  have hkGe1 : (1 : ℝ) ≤ (k : ℝ) := by dsimp only [k]; exact_mod_cast Nat.succ_pos _
  set p₀ : ℝ := 8 * q'
  have hp₀Ioc : p₀ ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨by dsimp only [p₀]; positivity, ?_⟩
    have h1 : p₀ ≤ 8 * q' * Real.logb 2 (2 * (ℓ₀ : ℝ)) := by
      dsimp only [p₀]; nlinarith
    linarith
  have hq'Le1 : q' ≤ 1 := by linarith [hp₀Ioc.2]
  have hCard : ∀ S ∈ minimalElements ℱ, S.card ≤ 2 ^ k - 1 := fun S hS ↦ by
    have hSLe : S.card ≤ ℓ₀ := Finset.le_sup (f := Finset.card) hS
    have hLtPow : ℓ₀ < 2 ^ k := Nat.lt_pow_succ_log_self one_lt_two ℓ₀
    omega
  have hMinCov : {A : Finset X | ∃ S ∈ minimalElements ℱ, S ⊆ A} = ℱ :=
    upperClosureFamily_minimalElements hℱ.isUpperSet
  have hNotSmall : ∀ 𝒢 : Finset (Finset X),
      (∀ S ∈ minimalElements ℱ, ∃ T ∈ 𝒢, T ⊆ S) → (1 / 2 : ℝ) < ∑ T ∈ 𝒢, q' ^ T.card := by
    intro 𝒢 hCov
    by_contra hLe; push Not at hLe
    have hSmall : IsPSmall q' ℱ := by
      refine ⟨𝒢, fun A hA ↦ ?_, hLe⟩
      obtain ⟨S, hS, hSA⟩ := hMinCov ▸ hA
      obtain ⟨T, hT, hTS⟩ := hCov S hS
      exact ⟨T, hT, hTS.trans hSA⟩
    have hq'LeQ : q' ≤ q := le_expectationThreshold_of_isPSmall ⟨hq'Pos.le, hq'Le1⟩ hSmall
    linarith
  have hCostGt : (1 / 2 : ℝ) < minCoverCost q' (minimalElements ℱ) :=
    lt_minCoverCost_of_not_isPSmall hNotSmall
  have hCap := capped_minCoverCost_le hq'Pos hp₀Ioc le_rfl k (minimalElements ℱ) hCard
  rw [min_eq_right hCostGt.le, hMinCov] at hCap
  have hErrLe : bellCumErr k ≤ 11 / 48 := bellCumErr_le k
  have hMeasGe : (1 / 2 : ℝ) ≤ pBiasedMeasure (1 - (1 - p₀) ^ k) ℱ := by linarith
  have hp_kIcc : 1 - (1 - p₀) ^ k ∈ Set.Icc (0 : ℝ) 1 := one_sub_pow_mem_Icc_of_Ioc' hp₀Ioc k
  have hp_kLe : 1 - (1 - p₀) ^ k ≤ 8 * q' * Real.logb 2 (2 * (ℓ₀ : ℝ)) := by
    calc 1 - (1 - p₀) ^ k ≤ (k : ℝ) * p₀ := one_sub_pow_le_nat_mul' ⟨hp₀Ioc.1.le, hp₀Ioc.2⟩ k
      _ = 8 * q' * (k : ℝ) := by dsimp only [p₀]; ring
      _ ≤ 8 * q' * Real.logb 2 (2 * (ℓ₀ : ℝ)) := mul_le_mul_of_nonneg_left hkLe (by positivity)
  have hPcLe : criticalProb ℱ ≤ 1 - (1 - p₀) ^ k := (criticalProb_le_iff hℱ hp_kIcc).mpr hMeasGe
  linarith

/-- **Bell's Park–Pham theorem with optimal constant** (Bell, *EJC* 30(2), 2023, P2.25):
$q(\mathcal{F}) \le p_c(\mathcal{F}) \le 8\,q(\mathcal{F})\,\log_2(2\ell_0(\mathcal{F}))$. -/
theorem bell_park_pham_criticalProb {X : Type*} [Fintype X] (ℱ : Set (Finset X))
    (hℱ : IsNontrivialUpperSet ℱ) :
    expectationThreshold ℱ ≤ criticalProb ℱ ∧
      criticalProb ℱ ≤ 8 * expectationThreshold ℱ * Real.logb 2 (2 * (maxMinimalCard ℱ : ℝ)) :=
  ⟨expectationThreshold_le_criticalProb hℱ, criticalProb_le_bell ℱ hℱ⟩

/-- Strict measure lower bound from Bell's optimal-constant Park–Pham theorem: for $p \in [0, 1]$
with $p > 8\,q(\mathcal{F})\,\log_2(2\ell_0(\mathcal{F}))$, one has $\mu_p(\mathcal{F}) > 1/2$. -/
theorem one_half_lt_pBiasedMeasure_of_bell {X : Type*} [Fintype X] (ℱ : Set (Finset X))
    (hℱ : IsNontrivialUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hpGt : 8 * expectationThreshold ℱ * Real.logb 2 (2 * (maxMinimalCard ℱ : ℝ)) < p) :
    (1 / 2 : ℝ) < pBiasedMeasure p ℱ := by
  have hPcLt : criticalProb ℱ < p := (criticalProb_le_bell ℱ hℱ).trans_lt hpGt
  have hPcMem := criticalProb_mem_Ioo hℱ
  have hStrict := strictMonoOn_pBiasedMeasure hℱ ⟨hPcMem.1.le, hPcMem.2.le⟩ hp hPcLt
  dsimp only at hStrict
  rwa [pBiasedMeasure_criticalProb hℱ] at hStrict

end BellOptimalConstant

/-! ### Bell's $\varepsilon$-Dependent Park–Pham Theorem ($48\,q\,\log_2(\ell_0 / \varepsilon)$) -/

section BellEpsDependent

private lemma singleton_level_failure_le {X : Type*} [Fintype X]
    {q α p : ℝ} (hq : 0 < q) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ℋ : Finset (Finset X)} (hCard : ∀ S ∈ ℋ, S.card ≤ 1)
    (hCost : α < minCoverCost q ℋ) :
    1 - pBiasedMeasure p {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} ≤ Real.exp (-p * α / q) := by
  classical
  by_cases hE : (∅ : Finset X) ∈ ℋ
  · have hUniv : {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} = Set.univ :=
      Set.eq_univ_of_forall fun A ↦ ⟨∅, hE, Finset.empty_subset A⟩
    rw [hUniv, pBiasedMeasure_univ, sub_self]
    exact (Real.exp_pos _).le
  · let T : Finset X := Finset.univ.filter fun x ↦ ({x} : Finset X) ∈ ℋ
    have hImg : ℋ = T.image fun x ↦ ({x} : Finset X) := by
      ext S
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hS ↦ ?_, fun ⟨x, hx, hEq⟩ ↦ hEq ▸ hx⟩
      have hNe : S ≠ ∅ := fun hEq ↦ hE (hEq ▸ hS)
      have hC1 : S.card = 1 := by
        have hPos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hNe)
        have hLe := hCard S hS; omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hC1
      exact ⟨x, hS, rfl⟩
    have hFamEq : {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} = hittingFamily T := by
      ext A; simp only [Set.mem_ofPred_eq, mem_hittingFamily_iff, hImg, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨x, hxT, rfl⟩, hSub⟩ ↦ ⟨x, hxT, Finset.singleton_subset_iff.mp hSub⟩,
        fun ⟨x, hxT, hxA⟩ ↦ ⟨{x}, ⟨x, hxT, rfl⟩, Finset.singleton_subset_iff.mpr hxA⟩⟩
    have hSelfCost : ∑ S ∈ ℋ, q ^ S.card = (T.card : ℝ) * q := by
      rw [hImg, Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hCostLe : minCoverCost q ℋ ≤ (T.card : ℝ) * q :=
      hSelfCost ▸ minCoverCost_le_of_cover hq.le (fun S hS ↦ ⟨S, hS, subset_rfl⟩)
    have hαLe : α / q ≤ (T.card : ℝ) := (div_le_iff₀ hq).mpr (hCost.le.trans hCostLe)
    rw [hFamEq, pBiasedMeasure_hittingFamily, sub_sub_cancel]
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ T.card ≤ (Real.exp (-p)) ^ T.card :=
          pow_le_pow_left₀ (sub_nonneg.mpr hp.2) h1 T.card
      _ = Real.exp (-(p * (T.card : ℝ))) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (-p * α / q) := Real.exp_le_exp.mpr <| by
          have hMul : p * (α / q) ≤ p * (T.card : ℝ) := mul_le_mul_of_nonneg_left hαLe hp.1
          have hEq : -p * α / q = -(p * (α / q)) := by ring
          linarith

private lemma powerset_sixteen_bound {X : Type*} (k : ℕ) {S : Finset X}
    (hS : S.card ≤ 2 ^ (k + 1) - 1) :
    (∑ T ∈ S.powerset, if 2 ^ k ≤ T.card then (1 / 16 : ℝ) ^ T.card else 0) ≤
      (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ k) := by
  classical
  have hPowPos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  calc ∑ T ∈ S.powerset, (if 2 ^ k ≤ T.card then (1 / 16 : ℝ) ^ T.card else 0)
        ≤ ∑ _T ∈ S.powerset, (1 / 16 : ℝ) ^ (2 ^ k) := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          by_cases hGe : 2 ^ k ≤ T.card
          · simp only [hGe, ↓reduceIte]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hGe
          · simp only [hGe, ↓reduceIte]; positivity
    _ = (2 : ℝ) ^ S.card * (1 / 16 : ℝ) ^ (2 ^ k) := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 16 : ℝ) ^ (2 ^ k) := by gcongr; exact one_le_two
    _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ k) := by
          have hMul : (2 : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 16 : ℝ) ^ (2 ^ k)) =
              (1 / 4 : ℝ) ^ (2 ^ k) := by
            calc (2 : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / 16 : ℝ) ^ (2 ^ k))
                  = (2 : ℝ) ^ (2 ^ (k + 1) - 1 + 1) * (1 / 16 : ℝ) ^ (2 ^ k) := by
                    rw [pow_succ']; ring
              _ = (2 : ℝ) ^ (2 * 2 ^ k) * (1 / 16 : ℝ) ^ (2 ^ k) := by
                    rw [Nat.sub_add_cancel hPowPos, pow_succ']
              _ = ((2 : ℝ) ^ 2 * (1 / 16 : ℝ)) ^ (2 ^ k) := by rw [pow_mul, ← mul_pow]
              _ = (1 / 4 : ℝ) ^ (2 ^ k) := by norm_num
          linarith

private def levelBeta (m : ℕ) : ℝ := 1 / 2 - (1 / 2 : ℝ) ^ (m + 2)

private def levelProb (p_last p₀ : ℝ) (r : ℕ → ℕ) : ℕ → ℝ
  | 0 => p_last
  | m + 1 => 1 - (1 - levelProb p_last p₀ r m) * (1 - p₀) ^ (r m)

private lemma levelProb_mem_Icc {p_last p₀ : ℝ} (hpl : p_last ∈ Set.Icc (0 : ℝ) 1)
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (r : ℕ → ℕ) :
    ∀ m : ℕ, levelProb p_last p₀ r m ∈ Set.Icc (0 : ℝ) 1
  | 0 => hpl
  | m + 1 => by
    have ih := levelProb_mem_Icc hpl hp₀ r m
    have h1 : 0 ≤ 1 - levelProb p_last p₀ r m := sub_nonneg.mpr ih.2
    have h2 : 1 - levelProb p_last p₀ r m ≤ 1 := by linarith [ih.1]
    have h3 : 0 ≤ (1 - p₀) ^ (r m) := pow_nonneg (sub_nonneg.mpr hp₀.2) _
    have h4 : (1 - p₀) ^ (r m) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp₀.2) (by linarith [hp₀.1])
    refine ⟨sub_nonneg.mpr (by nlinarith), sub_le_self 1 (mul_nonneg h1 h3)⟩

private lemma levelProb_le {p_last p₀ : ℝ} (hpl : p_last ∈ Set.Icc (0 : ℝ) 1)
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (r : ℕ → ℕ) :
    ∀ m : ℕ, levelProb p_last p₀ r m ≤ p_last + p₀ * ∑ i ∈ Finset.range m, (r i : ℝ)
  | 0 => by simp [levelProb]
  | m + 1 => by
    have ih := levelProb_le hpl hp₀ r m
    have hPm := levelProb_mem_Icc hpl hp₀ r m
    have hPow : 1 - (1 - p₀) ^ (r m) ≤ (r m : ℝ) * p₀ := one_sub_pow_le_nat_mul' hp₀ (r m)
    rw [levelProb, Finset.sum_range_succ, mul_add]
    have hEq : 1 - (1 - levelProb p_last p₀ r m) * (1 - p₀) ^ (r m) =
        levelProb p_last p₀ r m + (1 - levelProb p_last p₀ r m) * (1 - (1 - p₀) ^ (r m)) := by
      ring
    rw [hEq]
    have hNonneg : 0 ≤ 1 - (1 - p₀) ^ (r m) :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp₀.2) (by linarith [hp₀.1]))
    have hStep : (1 - levelProb p_last p₀ r m) * (1 - (1 - p₀) ^ (r m)) ≤
        1 * (1 - (1 - p₀) ^ (r m)) :=
      mul_le_mul_of_nonneg_right (by linarith [hPm.1]) hNonneg
    linarith

private lemma add_two_le_two_pow_succ : ∀ m : ℕ, m + 2 ≤ 2 ^ (m + 1)
  | 0 => by norm_num
  | m + 1 => by have ih := add_two_le_two_pow_succ m; rw [pow_succ]; omega

private lemma multi_sample_level_induction {X : Type*} [Fintype X]
    {q p_last p₀ : ℝ} (hq : 0 < q) (hpl : p_last ∈ Set.Icc (0 : ℝ) 1)
    (hp₀ : p₀ ∈ Set.Ioc (0 : ℝ) 1) (h16 : 16 * q ≤ p₀) (r : ℕ → ℕ) :
    ∀ (m : ℕ) (ℋ : Finset (Finset X)),
      (∀ S ∈ ℋ, S.card ≤ 2 ^ (m + 1) - 1) → levelBeta m < minCoverCost q ℋ →
      1 - pBiasedMeasure (levelProb p_last p₀ r m) {A : Finset X | ∃ S ∈ ℋ, S ⊆ A} ≤
        Real.exp (-p_last / (4 * q)) +
          ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ (2 ^ (i + 1))) ^ (r i)
  | 0, ℋ, hCard, hCost => by
    have hBeta0 : levelBeta 0 = 1 / 4 := by norm_num [levelBeta]
    rw [hBeta0] at hCost
    simp only [levelProb, Finset.range_zero, Finset.sum_empty, add_zero]
    have hExpEq : -p_last * (1 / 4 : ℝ) / q = -p_last / (4 * q) := by ring
    exact hExpEq ▸ singleton_level_failure_le hq hpl (by simpa using hCard) hCost
  | m + 1, ℋ, hCard, hCost => by
    classical
    set Pm : ℝ := levelProb p_last p₀ r m
    set err_m : ℝ := Real.exp (-p_last / (4 * q)) +
      ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ (2 ^ (i + 1))) ^ (r i)
    set ℱ : Set (Finset X) := {A : Finset X | ∃ S ∈ ℋ, S ⊆ A}
    set E : Set (Finset X) :=
      {W : Finset X | 1 - pBiasedMeasure Pm {A : Finset X | W ∪ A ∈ ℱ} ≤ err_m}
    have hPmIcc : Pm ∈ Set.Icc (0 : ℝ) 1 := levelProb_mem_Icc hpl ⟨hp₀.1.le, hp₀.2⟩ r m
    have hp₀Icc : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.1.le, hp₀.2⟩
    have hℱUp : IsUpperSet ℱ := fun _ _ hSub ⟨S, hS, hSA⟩ ↦ ⟨S, hS, hSA.trans hSub⟩
    have hEUp : IsUpperSet E := fun W₁ W₂ hSub hW₁ ↦ by
      have hMono : pBiasedMeasure Pm {A : Finset X | W₁ ∪ A ∈ ℱ} ≤
          pBiasedMeasure Pm {A : Finset X | W₂ ∪ A ∈ ℱ} :=
        pBiasedMeasure_mono hPmIcc fun A hA ↦ hℱUp (Finset.union_subset_union_left hSub) hA
      have hW₁' : 1 - pBiasedMeasure Pm {A : Finset X | W₁ ∪ A ∈ ℱ} ≤ err_m := hW₁
      change 1 - pBiasedMeasure Pm {A : Finset X | W₂ ∪ A ∈ ℱ} ≤ err_m
      linarith
    have hStepBad : ∀ W : Finset X, W ∉ E →
        (1 / 2 : ℝ) ^ (m + 3) < ∑ T ∈ bellBad ℋ (m + 1) W, q ^ T.card := by
      intro W hWNot
      have hSmallLe : minCoverCost q (bellSmall ℋ (m + 1) W) ≤ levelBeta m := by
        by_contra hGt; push Not at hGt
        have hSmallCard : ∀ T ∈ bellSmall ℋ (m + 1) W, T.card ≤ 2 ^ (m + 1) - 1 :=
          fun T hT ↦ (Finset.mem_filter.mp hT).2
        have hIH := multi_sample_level_induction hq hpl hp₀ h16 r m
          (bellSmall ℋ (m + 1) W) hSmallCard hGt
        have hSub : {A : Finset X | ∃ T ∈ bellSmall ℋ (m + 1) W, T ⊆ A} ⊆
            {A : Finset X | W ∪ A ∈ ℱ} := fun A ⟨T, hT, hTA⟩ ↦ by
          obtain ⟨S, hSℋ, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hT).1
          refine ⟨S, hSℋ, fun x hx ↦ ?_⟩
          by_cases hxW : x ∈ W
          · exact Finset.mem_union_left _ hxW
          · exact Finset.mem_union_right _ (hTA (Finset.mem_sdiff.mpr ⟨hx, hxW⟩))
        have hMeasLe := pBiasedMeasure_mono hPmIcc hSub
        exact hWNot (show 1 - pBiasedMeasure Pm {A : Finset X | W ∪ A ∈ ℱ} ≤ err_m by linarith)
      have hSplit := minCoverCost_le_small_add_bad hq.le ℋ (m + 1) W
      have hBetaDiff : levelBeta (m + 1) = levelBeta m + (1 / 2 : ℝ) ^ (m + 3) := by
        dsimp only [levelBeta]; rw [pow_succ]; ring
      linarith
    have hMarkov : (1 / 2 : ℝ) ^ (m + 3) * (1 - pBiasedMeasure p₀ E) ≤
        (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ (m + 1)) := by
      rw [← pBiasedMeasure_compl, pBiasedMeasure_def, Finset.mul_sum]
      calc ∑ W : Finset X, (1 / 2 : ℝ) ^ (m + 3) * (if W ∈ Eᶜ then pBiasedWeight p₀ W else 0)
            ≤ ∑ W : Finset X,
                pBiasedWeight p₀ W * (∑ T ∈ bellBad ℋ (m + 1) W, q ^ T.card) := by
              refine Finset.sum_le_sum fun W _ ↦ ?_
              have hW := pBiasedWeight_nonneg hp₀Icc W
              by_cases hWNot : W ∈ Eᶜ
              · simp only [hWNot, ↓reduceIte]
                have hGt := hStepBad W hWNot
                nlinarith
              · simp only [hWNot, ↓reduceIte, mul_zero]
                exact mul_nonneg hW (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq.le _)
        _ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ (m + 1)) :=
              sum_pBiasedWeight_bellBad_le_of_bound hq hp₀ (by norm_num : (0 : ℝ) < 16) h16
                (by positivity) (m + 1) ℋ (fun S hS ↦ powerset_sixteen_bound (m + 1) (hCard S hS))
    have hOneSubE : 1 - pBiasedMeasure p₀ E ≤ (1 / 2 : ℝ) ^ (2 ^ (m + 1)) := by
      have hPowPos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 3) := by positivity
      have hPowEq : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
      have hGe : (m + 2) + 2 ^ (m + 1) ≤ 2 ^ (m + 2) := by
        have h1 := add_two_le_two_pow_succ m; omega
      have hBound : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ (m + 1)) ≤
          (1 / 2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) ^ (2 ^ (m + 1)) := by
        have hLHS : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ (m + 1)) =
            (1 / 2 : ℝ) ^ (1 + 2 ^ (m + 2)) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_succ', hPowEq]
          congr 1; omega
        have hRHS : (1 / 2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) ^ (2 ^ (m + 1)) =
            (1 / 2 : ℝ) ^ (1 + ((m + 2) + 2 ^ (m + 1))) := by
          rw [← pow_add]; congr 1; omega
        rw [hLHS, hRHS]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      nlinarith
    set p' : ℝ := 1 - (1 - p₀) ^ (r m)
    have hp'Icc : p' ∈ Set.Icc (0 : ℝ) 1 := one_sub_pow_mem_Icc_of_Ioc' hp₀ (r m)
    have hBT : 1 - pBiasedMeasure p' E ≤ ((1 / 2 : ℝ) ^ (2 ^ (m + 1))) ^ (r m) :=
      (one_sub_pBiasedMeasure_one_sub_pow_le hEUp hp₀Icc (r m)).trans
        (pow_le_pow_left₀ (sub_nonneg.mpr (pBiasedMeasure_le_one hp₀Icc E)) hOneSubE (r m))
    have hPNext : levelProb p_last p₀ r (m + 1) = p' + Pm - p' * Pm := by
      dsimp only [levelProb, p', Pm]; ring
    rw [hPNext, pBiasedMeasure_union_coupling p' Pm ℱ, Finset.sum_range_succ]
    have hOneSub : 1 - ∑ W : Finset X, pBiasedWeight p' W *
          pBiasedMeasure Pm {A : Finset X | W ∪ A ∈ ℱ} =
        ∑ W : Finset X, pBiasedWeight p' W *
          (1 - pBiasedMeasure Pm {A : Finset X | W ∪ A ∈ ℱ}) := by
      calc 1 - ∑ W : Finset X, pBiasedWeight p' W *
              pBiasedMeasure Pm {A : Finset X | W ∪ A ∈ ℱ}
            = (∑ W : Finset X, pBiasedWeight p' W) -
                ∑ W : Finset X, pBiasedWeight p' W *
                  pBiasedMeasure Pm {A : Finset X | W ∪ A ∈ ℱ} := by
              rw [sum_pBiasedWeight_eq_one]
        _ = ∑ W : Finset X, (pBiasedWeight p' W -
              pBiasedWeight p' W * pBiasedMeasure Pm {A : Finset X | W ∪ A ∈ ℱ}) :=
              (Finset.sum_sub_distrib ..).symm
        _ = _ := Finset.sum_congr rfl fun W _ ↦ by ring
    rw [hOneSub]
    have hSplitSum : ∑ W : Finset X, pBiasedWeight p' W *
          (1 - pBiasedMeasure Pm {A : Finset X | W ∪ A ∈ ℱ}) ≤
        pBiasedMeasure p' E * err_m + (1 - pBiasedMeasure p' E) := by
      rw [← pBiasedMeasure_compl, pBiasedMeasure_def, pBiasedMeasure_def, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun W _ ↦ ?_
      have hW := pBiasedWeight_nonneg hp'Icc W
      by_cases hWE : W ∈ E
      · have hNotC : W ∉ Eᶜ := fun h ↦ h hWE
        simp only [hWE, hNotC, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_left hWE hW
      · have hC : W ∈ Eᶜ := hWE
        simp only [hWE, hC, ↓reduceIte, zero_mul, zero_add]
        have hLe1 : 1 - pBiasedMeasure Pm {A : Finset X | W ∪ A ∈ ℱ} ≤ 1 := by
          linarith [pBiasedMeasure_nonneg hPmIcc {A : Finset X | W ∪ A ∈ ℱ}]
        nlinarith
    have hErrNonneg : 0 ≤ err_m := by
      dsimp only [err_m]
      exact add_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hELe1 : pBiasedMeasure p' E ≤ 1 := pBiasedMeasure_le_one hp'Icc E
    nlinarith

private lemma geom_half_sum_lt_one (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hEq : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, ihn, pow_succ]; ring
    rw [hEq (m + 1)]
    have hPos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith

/-- **Bell's $\varepsilon$-dependent Park–Pham theorem** (Bell, *EJC* 30(2), 2023, P2.25): for every
finite ground type $X$, every nontrivial upper set $\mathcal{F} \subseteq \mathcal{P}(X)$, every
$\varepsilon \in (0, 1)$, and every $p \in [0, 1]$ with
$p > 48\,q(\mathcal{F})\,\log_2(\ell_0(\mathcal{F}) / \varepsilon)$, one has
$\mu_p(\mathcal{F}) > 1 - \varepsilon$. -/
theorem bell_park_pham_eps_bound {X : Type*} [Fintype X] (ℱ : Set (Finset X))
    (hℱ : IsNontrivialUpperSet ℱ) {ε p : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hpGt : 48 * expectationThreshold ℱ * Real.logb 2 ((maxMinimalCard ℱ : ℝ) / ε) < p) :
    1 - ε < pBiasedMeasure p ℱ := by
  classical
  set q : ℝ := expectationThreshold ℱ
  set ℓ₀ : ℕ := maxMinimalCard ℱ
  have hεPos : 0 < ε := hε.1
  have hℓ₀Pos : 1 ≤ ℓ₀ := maxMinimalCard_pos hℱ
  have hqPos : 0 < q := expectationThreshold_pos hℱ
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLog2Lt1 : Real.log 2 < 1 := by
    have h2LtExp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    have h : Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log zero_lt_two h2LtExp
    rwa [Real.log_exp] at h
  have hDivGt1 : (1 : ℝ) < (ℓ₀ : ℝ) / ε := by
    rw [one_lt_div hεPos]
    have h1 : (1 : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast hℓ₀Pos
    linarith [hε.2]
  have hLogPos : 0 < Real.logb 2 ((ℓ₀ : ℝ) / ε) := Real.logb_pos one_lt_two hDivGt1
  have hDivGt : q < p / (48 * Real.logb 2 ((ℓ₀ : ℝ) / ε)) := by
    rw [lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 48) hLogPos)]; linarith
  set q' : ℝ := (q + p / (48 * Real.logb 2 ((ℓ₀ : ℝ) / ε))) / 2
  have hqLt : q < q' := by dsimp only [q']; linarith
  have hq'Pos : 0 < q' := hqPos.trans hqLt
  have hpGt' : 48 * q' * Real.logb 2 ((ℓ₀ : ℝ) / ε) < p := by
    have hq'Lt : q' < p / (48 * Real.logb 2 ((ℓ₀ : ℝ) / ε)) := by dsimp only [q']; linarith
    have hMul := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 48) hLogPos)).mp hq'Lt
    linarith
  have hMinCov : {A : Finset X | ∃ S ∈ minimalElements ℱ, S ⊆ A} = ℱ :=
    upperClosureFamily_minimalElements hℱ.isUpperSet
  have hNotSmall : ∀ 𝒢 : Finset (Finset X),
      (∀ S ∈ minimalElements ℱ, ∃ T ∈ 𝒢, T ⊆ S) → (1 / 2 : ℝ) < ∑ T ∈ 𝒢, q' ^ T.card := by
    intro 𝒢 hCov
    by_contra hLe; push Not at hLe
    have hSmall : IsPSmall q' ℱ := by
      refine ⟨𝒢, fun A hA ↦ ?_, hLe⟩
      obtain ⟨S, hS, hSA⟩ := hMinCov ▸ hA
      obtain ⟨T, hT, hTS⟩ := hCov S hS
      exact ⟨T, hT, hTS.trans hSA⟩
    by_cases hq'Le1 : q' ≤ 1
    · have hq'LeQ : q' ≤ q := le_expectationThreshold_of_isPSmall ⟨hq'Pos.le, hq'Le1⟩ hSmall
      linarith
    · push Not at hq'Le1
      have hSmall1 : IsPSmall 1 ℱ := hSmall.anti_left zero_le_one hq'Le1.le
      have h1LeQ : 1 ≤ q := le_expectationThreshold_of_isPSmall ⟨zero_le_one, le_rfl⟩ hSmall1
      linarith [expectationThreshold_lt_one hℱ]
  have hCostGt : (1 / 2 : ℝ) < minCoverCost q' (minimalElements ℱ) :=
    lt_minCoverCost_of_not_isPSmall hNotSmall
  set L : ℝ := Real.logb 2 (1 / ε)
  have hLPos : 0 < L := Real.logb_pos one_lt_two ((one_lt_div hεPos).mpr hε.2)
  by_cases hℓ1 : ℓ₀ = 1
  · have hCard1 : ∀ S ∈ minimalElements ℱ, S.card ≤ 1 := fun S hS ↦
      hℓ1 ▸ Finset.le_sup (f := Finset.card) hS
    have hFail := singleton_level_failure_le hq'Pos hp hCard1 hCostGt
    rw [hMinCov] at hFail
    have hLogEq : Real.logb 2 ((ℓ₀ : ℝ) / ε) = Real.log (1 / ε) / Real.log 2 := by
      rw [hℓ1, Nat.cast_one, Real.logb]
    have hExpLt : Real.exp (-p * (1 / 2 : ℝ) / q') < ε := by
      rw [← Real.exp_log hεPos]
      apply Real.exp_lt_exp.mpr
      have hLogInv : Real.log (1 / ε) = -Real.log ε := by simp [one_div]
      rw [hLogEq, hLogInv] at hpGt'
      have h1 : 2 * q' * (-Real.log ε) < p := by
        have hNegPos : 0 < -Real.log ε := by linarith [Real.log_neg hεPos hε.2]
        have hMul : 48 * q' * (-Real.log ε) ≤ 48 * q' * (-Real.log ε / Real.log 2) := by
          have : -Real.log ε ≤ -Real.log ε / Real.log 2 :=
            (le_div_iff₀ hLog2Pos).mpr (by nlinarith)
          nlinarith
        nlinarith
      rw [div_lt_iff₀ hq'Pos]; linarith
    linarith
  · have hℓGe2 : 2 ≤ ℓ₀ := by omega
    set m : ℕ := Nat.log 2 ℓ₀
    have hmPos : 1 ≤ m := by
      have h := Nat.le_log_of_pow_le one_lt_two (show 2 ^ 1 ≤ ℓ₀ by omega)
      simpa [m] using h
    have hmLe : (m : ℝ) ≤ Real.logb 2 (ℓ₀ : ℝ) := by
      have hPow : (2 : ℝ) ^ m ≤ (ℓ₀ : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : ℓ₀ ≠ 0)
      simpa [Real.logb_pow, Real.logb_self_eq_one one_lt_two] using
        Real.logb_le_logb_of_le one_lt_two (pow_pos zero_lt_two m) hPow
    have hLogSplit : Real.logb 2 ((ℓ₀ : ℝ) / ε) = Real.logb 2 (ℓ₀ : ℝ) + L := by
      dsimp only [L]
      rw [Real.logb_div (by positivity) hεPos.ne', Real.logb_div one_ne_zero hεPos.ne',
        Real.logb_one, zero_sub, sub_eq_add_neg]
    have hmGe1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmPos
    have hLogGe1 : 1 ≤ Real.logb 2 ((ℓ₀ : ℝ) / ε) := by linarith
    set p₀ : ℝ := 16 * q'
    set p_last : ℝ := 4 * q' * Real.log (2 / ε)
    have hLog2Eps : Real.log (2 / ε) ≤ 1 + L := by
      have hEq : Real.log (2 / ε) = Real.log 2 * (1 + L) := by
        dsimp only [L]
        rw [Real.log_div two_ne_zero hεPos.ne', Real.logb, Real.log_div one_ne_zero hεPos.ne',
          Real.log_one, zero_sub]
        field_simp; ring
      rw [hEq]; nlinarith
    have hplPos : 0 < p_last := by
      have hGt1 : (1 : ℝ) < 2 / ε := (one_lt_div hεPos).mpr (by linarith [hε.2])
      exact mul_pos (by positivity) (Real.log_pos hGt1)
    have hplLe1 : p_last ≤ 1 := by
      have h1 : p_last ≤ 4 * q' * (1 + L) := mul_le_mul_of_nonneg_left hLog2Eps (by positivity)
      have h2 : 4 * q' * (1 + L) ≤ 48 * q' * Real.logb 2 ((ℓ₀ : ℝ) / ε) := by
        rw [hLogSplit]; nlinarith
      linarith [hp.2]
    have hp₀Ioc : p₀ ∈ Set.Ioc (0 : ℝ) 1 := by
      refine ⟨by dsimp only [p₀]; positivity, ?_⟩
      dsimp only [p₀]; nlinarith [hp.2]
    let r : ℕ → ℕ := fun i ↦ Nat.ceil (((i + 2 : ℝ) + L) / (2 : ℝ) ^ (i + 1))
    have hCard : ∀ S ∈ minimalElements ℱ, S.card ≤ 2 ^ (m + 1) - 1 := fun S hS ↦ by
      have hSLe : S.card ≤ ℓ₀ := Finset.le_sup (f := Finset.card) hS
      have hLtPow : ℓ₀ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two ℓ₀
      omega
    have hBetaLt : levelBeta m < minCoverCost q' (minimalElements ℱ) := by
      have hB : levelBeta m < 1 / 2 := by
        dsimp only [levelBeta]
        have hP : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
        linarith
      exact hB.trans hCostGt
    have hInd := multi_sample_level_induction hq'Pos ⟨hplPos.le, hplLe1⟩ hp₀Ioc le_rfl r m
      (minimalElements ℱ) hCard hBetaLt
    rw [hMinCov] at hInd
    have hExpEq : Real.exp (-p_last / (4 * q')) = ε / 2 := by
      have hArg : -p_last / (4 * q') = Real.log (ε / 2) := by
        dsimp only [p_last]
        rw [Real.log_div hεPos.ne' two_ne_zero, Real.log_div two_ne_zero hεPos.ne']
        field_simp; ring
      rw [hArg, Real.exp_log (div_pos hεPos two_pos)]
    have hTermLe : ∀ i : ℕ, ((1 / 2 : ℝ) ^ (2 ^ (i + 1))) ^ (r i) ≤ ε * (1 / 2 : ℝ) ^ (i + 2) := by
      intro i
      have hCeil : ((i + 2 : ℝ) + L) / (2 : ℝ) ^ (i + 1) ≤ (r i : ℝ) := Nat.le_ceil _
      have hPowPos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
      have hMulGe : (i + 2 : ℝ) + L ≤ (2 ^ (i + 1) * r i : ℕ) := by
        push_cast; exact (div_le_iff₀ hPowPos).mp hCeil |>.trans_eq (mul_comm _ _)
      rw [← pow_mul]
      have hRHS : ε * (1 / 2 : ℝ) ^ (i + 2) = (2 : ℝ) ^ (-((i + 2 : ℝ) + L)) := by
        have hEps : ε = (2 : ℝ) ^ (-L) := by
          dsimp only [L]
          rw [Real.rpow_neg zero_le_two,
            Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos one_pos hεPos), one_div, inv_inv]
        have hHalfPow : (1 / 2 : ℝ) ^ (i + 2) = (2 : ℝ) ^ (-(i + 2 : ℝ)) := by
          rw [Real.rpow_neg zero_le_two, show (i + 2 : ℝ) = ((i + 2 : ℕ) : ℝ) by push_cast; rfl,
            Real.rpow_natCast, one_div, inv_pow]
        rw [hEps, hHalfPow, ← Real.rpow_add zero_lt_two]
        congr 1; ring
      have hLHS : ((1 / 2 : ℝ) ^ (2 ^ (i + 1) * r i)) =
          (2 : ℝ) ^ (-((2 ^ (i + 1) * r i : ℕ) : ℝ)) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
      rw [hLHS, hRHS]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hSumErrLt : ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ (2 ^ (i + 1))) ^ (r i) < ε / 2 := by
      calc ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ (2 ^ (i + 1))) ^ (r i)
            ≤ ∑ i ∈ Finset.range m, ε * (1 / 2 : ℝ) ^ (i + 2) :=
              Finset.sum_le_sum fun i _ ↦ hTermLe i
        _ = (ε / 2) * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ]; ring
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left (geom_half_sum_lt_one m) (div_pos hεPos two_pos)
        _ = ε / 2 := mul_one _
    have hMeasGt : 1 - ε < pBiasedMeasure (levelProb p_last p₀ r m) ℱ := by linarith
    have hSumR : ∑ i ∈ Finset.range m, (r i : ℝ) ≤ 2 * (m : ℝ) + L := by
      calc ∑ i ∈ Finset.range m, (r i : ℝ)
            ≤ ∑ i ∈ Finset.range m, (2 + L * (1 / 2 : ℝ) ^ (i + 1)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hPos : 0 ≤ ((i + 2 : ℝ) + L) / (2 : ℝ) ^ (i + 1) := by positivity
              have hCeilLt : (r i : ℝ) < ((i + 2 : ℝ) + L) / (2 : ℝ) ^ (i + 1) + 1 :=
                Nat.ceil_lt_add_one hPos
              have hRatio1 : (i + 2 : ℝ) / (2 : ℝ) ^ (i + 1) ≤ 1 :=
                (div_le_one (by positivity)).mpr (by exact_mod_cast add_two_le_two_pow_succ i)
              have hSplit : ((i + 2 : ℝ) + L) / (2 : ℝ) ^ (i + 1) =
                  (i + 2 : ℝ) / (2 : ℝ) ^ (i + 1) + L * (1 / 2 : ℝ) ^ (i + 1) := by
                rw [add_div, one_div, inv_pow, div_eq_mul_inv]; ring
              linarith
        _ = 2 * (m : ℝ) + L * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← Finset.mul_sum]; ring
        _ ≤ 2 * (m : ℝ) + L * 1 := by
              gcongr; exact (geom_half_sum_lt_one m).le
        _ = 2 * (m : ℝ) + L := by ring
    have hPmLe : levelProb p_last p₀ r m ≤ p := by
      have h1 := levelProb_le ⟨hplPos.le, hplLe1⟩ ⟨hp₀Ioc.1.le, hp₀Ioc.2⟩ r m
      have h2 : p_last + p₀ * ∑ i ∈ Finset.range m, (r i : ℝ) ≤
          4 * q' * (1 + L) + 16 * q' * (2 * (m : ℝ) + L) := by
        have hA : p_last ≤ 4 * q' * (1 + L) := mul_le_mul_of_nonneg_left hLog2Eps (by positivity)
        have hB : p₀ * ∑ i ∈ Finset.range m, (r i : ℝ) ≤ 16 * q' * (2 * (m : ℝ) + L) :=
          mul_le_mul_of_nonneg_left hSumR (by dsimp only [p₀]; positivity)
        linarith
      have h3 : 4 * q' * (1 + L) + 16 * q' * (2 * (m : ℝ) + L) ≤
          48 * q' * Real.logb 2 ((ℓ₀ : ℝ) / ε) := by
        rw [hLogSplit]; nlinarith
      linarith
    have hPmIcc := levelProb_mem_Icc ⟨hplPos.le, hplLe1⟩ ⟨hp₀Ioc.1.le, hp₀Ioc.2⟩ r m
    exact hMeasGt.trans_le (monotoneOn_pBiasedMeasure hℱ.isUpperSet hPmIcc hp hPmLe)

end BellEpsDependent

end BooleanFunction
