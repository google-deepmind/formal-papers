/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Monotone Order-Complex Homotopy and Antitone Order-Complex Maps

This module proves Quillen's monotone homotopy lemma for geometric realizations of order complexes
of arbitrary partial orders under standard Lean axioms, without finiteness, paracompactness, or
normality hypotheses:

1. **Quillen's Monotone Homotopy Lemma:** If `f g : P →o Q` are monotone maps between arbitrary
   partial orders satisfying `f ≤ g`, then the induced continuous maps on geometric realizations
   of order complexes `(orderComplexMap f).realizationMap` and
   `(orderComplexMap g).realizationMap` are homotopic. In particular, any poset admitting a
   three-step monotone zig-zag `OrderHom.id ≥ f₁ ≤ f₂ ≥ OrderHom.const P p₀` (hence any poset
   with a top or bottom element) has a contractible order complex realization.
2. **Antitone Order-Complex Maps:** Any antitone map `f : P → Q` between preorders preserves
   chains and hence induces a canonical simplicial map
   `PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone f hf`.

## Main definitions

All public declarations live in `namespace PaperLib.AbstractSimplicialComplex`:

- `orderComplexMapOfAntitone`: simplicial map on order complexes induced by an antitone map between
  preorders.

## Main results

- `orderComplexMap_homotopic_of_le`: Quillen's monotone homotopy lemma for order complexes of
  arbitrary partial orders.
- `contractibleSpace_realization_orderComplex_of_zigzag`,
  `contractibleSpace_realization_orderComplex_of_orderTop`,
  `contractibleSpace_realization_orderComplex_of_orderBot`: contractibility of order complex
  realizations from monotone zig-zags and conical elements.
- `coe_orderComplexMapOfAntitone`, `orderComplexMapOfAntitone_apply`,
  `orderComplexMapOfAntitone_comp_orderComplexMap`,
  `orderComplexMap_comp_orderComplexMapOfAntitone`,
  `orderComplexMapOfAntitone_comp_orderComplexMapOfAntitone`: evaluation and functoriality laws for
  `orderComplexMapOfAntitone`.
- `contractibleSpace_realization_orderComplex_fin_two`,
  `not_contractibleSpace_realization_orderComplex_singleton_antichain`: positive and negative
  sharpness witnesses.

## References

* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group* (1978),
  Advances in Mathematics 28, 101–128, Section 1.3.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge University Press, Chapter 0,
  Appendix, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

order complex, monotone homotopy, Quillen lemma, antitone map, contractible realization
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike
open _root_.AbstractSimplicialComplex
open scoped ContinuousMap

universe u v

namespace PaperLib.AbstractSimplicialComplex

/-! ### 1. Auxiliary simplicial realization helpers -/

private def mkStandardSimplex {ι : Type*} {σ : Finset ι} (v : ι →₀ ℝ)
    (h0 : ∀ i, 0 ≤ v i) (h1 : v.sum (fun _ r ↦ r) = 1) (hsupp : v.support ⊆ σ) :
    StandardSimplex σ :=
  ⟨v, by
    have h := (mem_standardSimplex_iff (σ := σ) (x := v)).2 ⟨h0, h1, hsupp⟩
    simpa only [Finset.coe_image] using h⟩

private lemma isQuotientMap_sigmaFaceInclusion {ι : Type*}
    (K : _root_.AbstractSimplicialComplex ι) :
    IsQuotientMap (fun p : Σ σ : Face K, StandardSimplex σ.val ↦ faceInclusion K p.1 p.2) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨fun x ↦ ?_, fun s ↦ ?_⟩
  · refine ⟨⟨carrier K x, ⟨x.val, mem_convexHull_carrier K x⟩⟩, ?_⟩
    exact Subtype.ext (faceInclusion_val K (carrier K x) _)
  · rw [isClosed_iff_faceInclusion, isClosed_sigma_iff]
    rfl

private lemma continuous_prod_realization_iff {ι Z Y : Type*}
    (K : _root_.AbstractSimplicialComplex ι) [TopologicalSpace Z] [LocallyCompactSpace Z]
    [TopologicalSpace Y] {g : Z × Realization K → Y} :
    Continuous g ↔ ∀ σ : Face K,
      Continuous fun p : Z × StandardSimplex σ.val ↦ g (p.1, faceInclusion K σ p.2) := by
  refine ⟨fun hg σ ↦ hg.comp (continuous_fst.prodMk ((continuous_faceInclusion K σ).comp
    continuous_snd)), fun h ↦ (isQuotientMap_sigmaFaceInclusion K).continuous_lift_prod_right ?_⟩
  rw [← ((Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib).symm.comp_continuous_iff',
    continuous_sigma_iff]
  exact fun σ ↦ (h σ).comp continuous_swap

/-! ### 2. Quillen's monotone homotopy lemma for order complexes -/

section MonotoneHomotopy

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- The cumulative barycentric weight strictly below `p` at a point `x` in the geometric
realization of `orderComplex P`. -/
private def cumulLT [DecidableRel ((· < ·) : P → P → Prop)]
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) : ℝ :=
  ∑ p' ∈ x.val.support.filter (· < p), x.val p'

/-- The cumulative barycentric weight weakly below `p` (adding `x.1 p` to `cumulLT x p`). -/
private def cumulLE [DecidableRel ((· < ·) : P → P → Prop)]
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) : ℝ :=
  cumulLT x p + x.val p

/-- The weight placed on `f p` at homotopy parameter `t`. -/
private def wF [DecidableRel ((· < ·) : P → P → Prop)] (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) : ℝ :=
  max 0 (min (t : ℝ) (cumulLE x p) - cumulLT x p)

/-- The weight placed on `g p` at homotopy parameter `t`. -/
private def wG [DecidableRel ((· < ·) : P → P → Prop)] (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) : ℝ :=
  max 0 (cumulLE x p - max (t : ℝ) (cumulLT x p))

private lemma cumulLT_nonneg [DecidableRel ((· < ·) : P → P → Prop)]
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) :
    0 ≤ cumulLT x p :=
  Finset.sum_nonneg fun p' _ ↦ Realization.nonneg _ x p'

private lemma cumulLE_le_one [DecidableRel ((· < ·) : P → P → Prop)]
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) :
    cumulLE x p ≤ 1 := by
  classical
  have hsum : ∑ p' ∈ x.val.support, x.val p' = 1 := Realization.sum_eq_one _ x
  by_cases hp : p ∈ x.val.support
  · have hnot : p ∉ x.val.support.filter (· < p) := by simp
    have hsub : insert p (x.val.support.filter (· < p)) ⊆ x.val.support := by
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq'
      · exact hp
      · exact (Finset.mem_filter.1 hq').1
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ Realization.nonneg _ x q
    rw [Finset.sum_insert hnot, hsum] at hle
    unfold cumulLE cumulLT
    linarith
  · have h0 : x.val p = 0 := Finsupp.notMem_support_iff.1 hp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (· < p) x.val.support)
      fun q _ _ ↦ Realization.nonneg _ x q
    rw [hsum] at hle
    unfold cumulLE cumulLT
    linarith

private lemma cumulLE_le_cumulLT_of_lt [DecidableRel ((· < ·) : P → P → Prop)]
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P))
    {p₁ p₂ : P} (h : p₂ < p₁) : cumulLE x p₂ ≤ cumulLT x p₁ := by
  classical
  have hfilt : x.val.support.filter (· < p₂) ⊆ x.val.support.filter (· < p₁) := by
    intro q hq
    rcases Finset.mem_filter.1 hq with ⟨hq1, hq2⟩
    exact Finset.mem_filter.2 ⟨hq1, lt_trans hq2 h⟩
  by_cases hp₂ : p₂ ∈ x.val.support
  · have hnot : p₂ ∉ x.val.support.filter (· < p₂) := by simp
    have hsub : insert p₂ (x.val.support.filter (· < p₂)) ⊆ x.val.support.filter (· < p₁) := by
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq'
      · exact Finset.mem_filter.2 ⟨hp₂, h⟩
      · exact hfilt hq'
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ Realization.nonneg _ x q
    rw [Finset.sum_insert hnot] at hle
    unfold cumulLE cumulLT
    linarith
  · have h0 : x.val p₂ = 0 := Finsupp.notMem_support_iff.1 hp₂
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hfilt fun q _ _ ↦ Realization.nonneg _ x q
    unfold cumulLE cumulLT
    linarith

private lemma wF_nonneg [DecidableRel ((· < ·) : P → P → Prop)] (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) :
    0 ≤ wF t x p := le_max_left _ _

private lemma wG_nonneg [DecidableRel ((· < ·) : P → P → Prop)] (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) :
    0 ≤ wG t x p := le_max_left _ _

private lemma wF_add_wG [DecidableRel ((· < ·) : P → P → Prop)] (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) :
    wF t x p + wG t x p = x.val p := by
  have hx : 0 ≤ x.val p := Realization.nonneg _ x p
  unfold wF wG cumulLE
  rcases le_total (t : ℝ) (cumulLT x p) with h1 | h1
  · have hmin : min (t : ℝ) (cumulLT x p + x.val p) = (t : ℝ) := min_eq_left (by linarith)
    have hmax : max (t : ℝ) (cumulLT x p) = cumulLT x p := max_eq_right h1
    rw [hmin, hmax, max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rcases le_total (t : ℝ) (cumulLT x p + x.val p) with h2 | h2
    · rw [min_eq_left h2, max_eq_left h1, max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h2, max_eq_left h1, max_eq_right (by linarith), max_eq_left (by linarith)]
      ring

private lemma wF_zero [DecidableRel ((· < ·) : P → P → Prop)]
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) :
    wF 0 x p = 0 := by
  have h0 : (0 : ℝ) ≤ cumulLT x p := cumulLT_nonneg x p
  unfold wF
  refine max_eq_left ?_
  have hmin : min (0 : ℝ) (cumulLE x p) ≤ 0 := min_le_left _ _
  change min (0 : ℝ) (cumulLE x p) - cumulLT x p ≤ 0
  linarith

private lemma wG_zero [DecidableRel ((· < ·) : P → P → Prop)]
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) :
    wG 0 x p = x.val p := by
  have h := wF_add_wG 0 x p
  rw [wF_zero] at h
  linarith

private lemma wG_one [DecidableRel ((· < ·) : P → P → Prop)]
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) :
    wG 1 x p = 0 := by
  have h1 : cumulLE x p ≤ 1 := cumulLE_le_one x p
  unfold wG
  refine max_eq_left ?_
  have hmax : (1 : ℝ) ≤ max (1 : ℝ) (cumulLT x p) := le_max_left _ _
  change cumulLE x p - max (1 : ℝ) (cumulLT x p) ≤ 0
  linarith

private lemma wF_one [DecidableRel ((· < ·) : P → P → Prop)]
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (p : P) :
    wF 1 x p = x.val p := by
  have h := wF_add_wG 1 x p
  rw [wG_one] at h
  linarith

private lemma wF_eq_zero_of_eq_zero [DecidableRel ((· < ·) : P → P → Prop)] (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) {p : P} (hp : x.val p =
      0) :
    wF t x p = 0 := by
  have h := wF_add_wG t x p
  have hF := wF_nonneg t x p
  have hG := wG_nonneg t x p
  linarith

private lemma wG_eq_zero_of_eq_zero [DecidableRel ((· < ·) : P → P → Prop)] (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) {p : P} (hp : x.val p =
      0) :
    wG t x p = 0 := by
  have h := wF_add_wG t x p
  have hF := wF_nonneg t x p
  have hG := wG_nonneg t x p
  linarith

private lemma cumulLT_lt_of_wF_pos [DecidableRel ((· < ·) : P → P → Prop)] {t : unitInterval}
    {x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)} {p : P}
    (h : 0 < wF t x p) : cumulLT x p < (t : ℝ) := by
  unfold wF at h
  have hpos : 0 < min (t : ℝ) (cumulLE x p) - cumulLT x p := by
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at h
    exact lt_irrefl 0 h
  exact lt_of_lt_of_le (by linarith) (min_le_left _ _)

private lemma lt_cumulLE_of_wG_pos [DecidableRel ((· < ·) : P → P → Prop)] {t : unitInterval}
    {x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)} {p : P}
    (h : 0 < wG t x p) : (t : ℝ) < cumulLE x p := by
  unfold wG at h
  have hpos : 0 < cumulLE x p - max (t : ℝ) (cumulLT x p) := by
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at h
    exact lt_irrefl 0 h
  exact lt_of_le_of_lt (le_max_left _ _) (by linarith)

/-- The barycentric homotopy vector in `Q →₀ ℝ` interpolating between `g` (at `t = 0`) and `f`
(at `t = 1`). -/
private def orderHomotopyVec [DecidableRel ((· < ·) : P → P → Prop)] (f g : P →o Q)
    (t : unitInterval) (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    Q →₀ ℝ :=
  ∑ p ∈ x.val.support, (wF t x p • Finsupp.single (f p) 1 + wG t x p • Finsupp.single (g p) 1)

private lemma orderHomotopyVec_apply [DecidableRel ((· < ·) : P → P → Prop)] [DecidableEq Q]
    (f g : P →o Q) (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (q : Q) :
    orderHomotopyVec f g t x q =
      ∑ p ∈ x.val.support,
        (wF t x p * (if f p = q then 1 else 0) + wG t x p * (if g p = q then 1 else 0)) := by
  unfold orderHomotopyVec
  rw [sum_apply]
  simp [Finsupp.single_apply, eq_comm]

private lemma orderHomotopyVec_nonneg [DecidableRel ((· < ·) : P → P → Prop)]
    (f g : P →o Q) (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) (q : Q) :
    0 ≤ orderHomotopyVec f g t x q := by
  classical
  rw [orderHomotopyVec_apply]
  refine Finset.sum_nonneg fun p _ ↦ add_nonneg (mul_nonneg (wF_nonneg t x p) ?_)
    (mul_nonneg (wG_nonneg t x p) ?_)
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

private lemma orderHomotopyVec_sum_eq_one [DecidableRel ((· < ·) : P → P → Prop)]
    (f g : P →o Q) (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    (orderHomotopyVec f g t x).sum (fun _ r ↦ r) = 1 := by
  classical
  unfold orderHomotopyVec
  have hsum_finset : ∀ (s : Finset P) (v : P → Q →₀ ℝ),
      (∑ p ∈ s, v p).sum (fun _ r ↦ r) = ∑ p ∈ s, (v p).sum (fun _ r ↦ r) := by
    intro s v
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih,
        Finset.sum_insert ha]
  rw [hsum_finset]
  have hterm : ∀ p ∈ x.val.support,
      (wF t x p • Finsupp.single (f p) (1 : ℝ) + wG t x p • Finsupp.single (g p) (1 : ℝ)).sum
        (fun _ r ↦ r) = x.val p := fun p _ ↦ by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [smul_eq_mul, mul_one]
    exact wF_add_wG t x p
  rw [Finset.sum_congr rfl hterm]
  exact Realization.sum_eq_one _ x

private lemma exists_witness_of_mem_support_orderHomotopyVec
    [DecidableRel ((· < ·) : P → P → Prop)] (f g : P →o Q) (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) {q : Q}
    (hq : q ∈ (orderHomotopyVec f g t x).support) :
    ∃ p ∈ x.val.support, (f p = q ∧ 0 < wF t x p) ∨ (g p = q ∧ 0 < wG t x p) := by
  classical
  have hpos : 0 < orderHomotopyVec f g t x q :=
    lt_of_le_of_ne (orderHomotopyVec_nonneg f g t x q) (Ne.symm (Finsupp.mem_support_iff.1 hq))
  rw [orderHomotopyVec_apply] at hpos
  have hex : ∃ p ∈ x.val.support,
      0 < wF t x p * (if f p = q then 1 else 0) + wG t x p * (if g p = q then 1 else 0) := by
    by_contra hall
    push Not at hall
    have hle := Finset.sum_nonpos hall
    linarith
  obtain ⟨p, hp, hppos⟩ := hex
  refine ⟨p, hp, ?_⟩
  by_contra hnone
  push Not at hnone
  have h1 : wF t x p * (if f p = q then 1 else 0) = 0 := by
    by_cases hfp : f p = q
    · have hle : wF t x p ≤ 0 := hnone.1 hfp
      have hge : 0 ≤ wF t x p := wF_nonneg t x p
      simp [hfp, le_antisymm hle hge]
    · simp [hfp]
  have h2 : wG t x p * (if g p = q then 1 else 0) = 0 := by
    by_cases hgp : g p = q
    · have hle : wG t x p ≤ 0 := hnone.2 hgp
      have hge : 0 ≤ wG t x p := wG_nonneg t x p
      simp [hgp, le_antisymm hle hge]
    · simp [hgp]
  linarith

private lemma orderHomotopyVec_support_mem [DecidableRel ((· < ·) : P → P → Prop)]
    {f g : P →o Q} (hfg : f ≤ g) (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    (orderHomotopyVec f g t x).support ∈ TauCeti.AbstractSimplicialComplex.orderComplex Q := by
  rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
  refine ⟨?_, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  · -- Step 1: Nonemptiness follows from unit coordinate sum.
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsum := orderHomotopyVec_sum_eq_one f g t x
    rw [Finsupp.sum, hemp, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  · -- Step 2: Compare two active image vertices via cumulative threshold separation.
    obtain ⟨p₁, hp₁, h₁⟩ := exists_witness_of_mem_support_orderHomotopyVec f g t x hq₁
    obtain ⟨p₂, hp₂, h₂⟩ := exists_witness_of_mem_support_orderHomotopyVec f g t x hq₂
    have hchain := TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex
      (support_mem (TauCeti.AbstractSimplicialComplex.orderComplex P) x) hp₁ hp₂
    rcases h₁ with ⟨rfl, hF₁⟩ | ⟨rfl, hG₁⟩ <;> rcases h₂ with ⟨rfl, hF₂⟩ | ⟨rfl, hG₂⟩
    · exact hchain.imp (fun h ↦ f.monotone h) (fun h ↦ f.monotone h)
    · left
      have hp12 : p₁ ≤ p₂ := by
        rcases hchain with h | h
        · exact h
        · rcases eq_or_lt_of_le h with rfl | hlt
          · exact le_rfl
          · exfalso
            have h1 := cumulLT_lt_of_wF_pos hF₁
            have h2 := lt_cumulLE_of_wG_pos hG₂
            have h3 := cumulLE_le_cumulLT_of_lt x hlt
            linarith
      exact (f.monotone hp12).trans (hfg p₂)
    · right
      have hp21 : p₂ ≤ p₁ := by
        rcases hchain with h | h
        · rcases eq_or_lt_of_le h with rfl | hlt
          · exact le_rfl
          · exfalso
            have h1 := lt_cumulLE_of_wG_pos hG₁
            have h2 := cumulLT_lt_of_wF_pos hF₂
            have h3 := cumulLE_le_cumulLT_of_lt x hlt
            linarith
        · exact h
      exact (f.monotone hp21).trans (hfg p₁)
    · exact hchain.imp (fun h ↦ g.monotone h) (fun h ↦ g.monotone h)

private lemma orderHomotopyVec_zero [DecidableRel ((· < ·) : P → P → Prop)]
    (f g : P →o Q) (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    orderHomotopyVec f g 0 x = Finsupp.mapDomain g x.val := by
  unfold orderHomotopyVec
  have hterm : ∀ p ∈ x.val.support,
      wF 0 x p • Finsupp.single (f p) (1 : ℝ) + wG 0 x p • Finsupp.single (g p) (1 : ℝ) =
        Finsupp.single (g p) (x.val p) := fun p _ ↦ by
    rw [wF_zero, wG_zero, zero_smul, zero_add, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hterm]
  rfl

private lemma orderHomotopyVec_one [DecidableRel ((· < ·) : P → P → Prop)]
    (f g : P →o Q) (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    orderHomotopyVec f g 1 x = Finsupp.mapDomain f x.val := by
  unfold orderHomotopyVec
  have hterm : ∀ p ∈ x.val.support,
      wF 1 x p • Finsupp.single (f p) (1 : ℝ) + wG 1 x p • Finsupp.single (g p) (1 : ℝ) =
        Finsupp.single (f p) (x.val p) := fun p _ ↦ by
    rw [wF_one, wG_one, zero_smul, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl hterm]
  rfl

/-- The finite induced subcomplex of `orderComplex Q` on a finite subset `τ : Finset Q`. -/
private def orderComplexRestrict (τ : Finset Q) : _root_.AbstractSimplicialComplex ↥(τ : Set Q)
    where
  faces := {ρ : Finset ↥(τ : Set Q) |
    ρ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ TauCeti.AbstractSimplicialComplex.orderComplex Q}
  isRelLowerSet_faces := by
    rintro ρ₂ hρ₂
    have hne₂ : ρ₂.Nonempty := by
      have hmap_ne :=
        (TauCeti.AbstractSimplicialComplex.orderComplex Q).isRelLowerSet_faces.prop_of_mem hρ₂
      exact Finset.map_nonempty.1 hmap_ne
    refine ⟨hne₂, fun {ρ₁} hsub hne₁ ↦ ?_⟩
    have hmap_sub : ρ₁.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        ρ₂.map ⟨Subtype.val, Subtype.val_injective⟩ := Finset.map_subset_map.2 hsub
    exact (TauCeti.AbstractSimplicialComplex.orderComplex Q).isRelLowerSet_faces.mem_of_le
      hρ₂ hmap_sub hne₁.map
  singleton_mem := fun q ↦ by
    change ({q} : Finset ↥(τ : Set Q)).map ⟨Subtype.val, Subtype.val_injective⟩ ∈
      TauCeti.AbstractSimplicialComplex.orderComplex Q
    rw [Finset.map_singleton]
    exact (TauCeti.AbstractSimplicialComplex.orderComplex Q).singleton_mem q.val

private lemma orderComplexRestrict_faces_finite (τ : Finset Q) :
    (orderComplexRestrict (Q := Q) τ).faces.Finite :=
  Set.toFinite _

private def orderComplexRestrictIncl [DecidableEq Q] (τ : Finset Q) :
    PreAbstractSimplicialComplex.SimplicialMap
      (orderComplexRestrict (Q := Q) τ).toPreAbstractSimplicialComplex
      (TauCeti.AbstractSimplicialComplex.orderComplex Q).toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' := fun ρ hρ ↦ by
    have hmem : ρ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈
        TauCeti.AbstractSimplicialComplex.orderComplex Q := hρ
    simpa [Finset.map_eq_image] using hmem

private lemma cumulLT_eq_sum_of_support_subset [DecidableRel ((· < ·) : P → P → Prop)]
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P))
    {σ : Finset P} (hσ : x.val.support ⊆ σ) (p : P) :
    cumulLT x p = ∑ p' ∈ σ.filter (· < p), x.val p' := by
  unfold cumulLT
  refine Finset.sum_subset (Finset.filter_subset_filter _ hσ) fun p' hp' hnot ↦ ?_
  rw [Finset.mem_filter] at hp' hnot
  exact Finsupp.notMem_support_iff.1 fun hmem ↦ hnot ⟨hmem, hp'.2⟩

private lemma orderHomotopyVec_apply_eq_sum_of_support_subset
    [DecidableRel ((· < ·) : P → P → Prop)] [DecidableEq Q] (f g : P →o Q) (t : unitInterval)
    (x : Realization (TauCeti.AbstractSimplicialComplex.orderComplex P))
    {σ : Finset P} (hσ : x.val.support ⊆ σ) (q : Q) :
    orderHomotopyVec f g t x q =
      ∑ p ∈ σ,
        (wF t x p * (if f p = q then 1 else 0) + wG t x p * (if g p = q then 1 else 0)) := by
  rw [orderHomotopyVec_apply]
  refine Finset.sum_subset hσ fun p _ hnot ↦ ?_
  have h0 : x.val p = 0 := Finsupp.notMem_support_iff.1 hnot
  rw [wF_eq_zero_of_eq_zero t x h0, wG_eq_zero_of_eq_zero t x h0]
  ring

private def orderHomotopyFun [DecidableRel ((· < ·) : P → P → Prop)]
    {f g : P →o Q} (hfg : f ≤ g)
    (p : unitInterval × Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :
    Realization (TauCeti.AbstractSimplicialComplex.orderComplex Q) :=
  ⟨orderHomotopyVec f g p.1 p.2, mem_realization_iff.2
    ⟨(orderHomotopyVec f g p.1 p.2).support, orderHomotopyVec_support_mem hfg p.1 p.2,
      (mkStandardSimplex (orderHomotopyVec f g p.1 p.2)
        (orderHomotopyVec_nonneg f g p.1 p.2)
        (orderHomotopyVec_sum_eq_one f g p.1 p.2) Finset.Subset.rfl).property⟩⟩

private lemma continuous_orderHomotopyFun [DecidableRel ((· < ·) : P → P → Prop)]
    {f g : P →o Q} (hfg : f ≤ g) :
    Continuous (orderHomotopyFun hfg) := by
  classical
  rw [continuous_prod_realization_iff]
  intro σ
  -- Step 1: Restrict image support to the finite vertex set `τ := f(σ) ∪ g(σ)`.
  let τ : Finset Q := σ.val.image f ∪ σ.val.image g
  let Kτ : _root_.AbstractSimplicialComplex ↥(τ : Set Q) := orderComplexRestrict τ
  have hsupp_τ : ∀ (t : unitInterval) (z : StandardSimplex σ.val),
      (orderHomotopyVec f g t (faceInclusion _ σ z)).support ⊆ τ := fun t z q hq ↦ by
    obtain ⟨p, hp, hcase⟩ := exists_witness_of_mem_support_orderHomotopyVec f g t _ hq
    rw [faceInclusion_val] at hp
    have hpσ : p ∈ σ.val := StandardSimplex.support_subset z hp
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem f hpσ)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem g hpσ)
  let liftVec (p : unitInterval × StandardSimplex σ.val) : ↥(τ : Set Q) →₀ ℝ :=
    Finsupp.comapDomain Subtype.val (orderHomotopyVec f g p.1 (faceInclusion _ σ p.2))
      Subtype.val_injective.injOn
  have hmap_lift : ∀ p, Finsupp.mapDomain Subtype.val (liftVec p) =
      orderHomotopyVec f g p.1 (faceInclusion _ σ p.2) := fun p ↦
    Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective _ fun q hq ↦
      ⟨⟨q, hsupp_τ p.1 p.2 hq⟩, rfl⟩
  have hsupp_lift : ∀ p, (liftVec p).support.map ⟨Subtype.val, Subtype.val_injective⟩ =
      (orderHomotopyVec f g p.1 (faceInclusion _ σ p.2)).support := fun p ↦ by
    ext q
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finsupp.mem_support_iff, liftVec,
      Finsupp.comapDomain_apply]
    constructor
    · rintro ⟨⟨q', hq'⟩, hne, rfl⟩
      exact hne
    · intro hne
      exact ⟨⟨q, hsupp_τ p.1 p.2 (Finsupp.mem_support_iff.2 hne)⟩, hne, rfl⟩
  -- Step 2: Factor through the finite subcomplex realization `|Kτ|`.
  let Φ : unitInterval × StandardSimplex σ.val → Realization Kτ := fun p ↦
    ⟨liftVec p, mem_realization_iff.2 ⟨(liftVec p).support, by
        change (liftVec p).support.map ⟨Subtype.val, Subtype.val_injective⟩ ∈
          TauCeti.AbstractSimplicialComplex.orderComplex Q
        rw [hsupp_lift p]
        exact orderHomotopyVec_support_mem hfg p.1 _,
      (mkStandardSimplex (liftVec p)
        (fun q ↦ by
          change 0 ≤ orderHomotopyVec f g p.1 (faceInclusion _ σ p.2) q.val
          exact orderHomotopyVec_nonneg f g p.1 _ q.val)
        (by
          have h1 := orderHomotopyVec_sum_eq_one f g p.1 (faceInclusion _ σ p.2)
          rw [← hmap_lift p, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at h1
          exact h1)
        Finset.Subset.rfl).property⟩⟩
  have hfactor : (fun p : unitInterval × StandardSimplex σ.val ↦
      orderHomotopyFun hfg (p.1, faceInclusion _ σ p.2)) =
      (orderComplexRestrictIncl τ).realizationMap ∘ Φ := by
    funext p
    apply Subtype.ext
    rw [Function.comp_apply, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    exact (hmap_lift p).symm
  -- Step 3: Establish coordinatewise continuity in `ℝ^τ` via the closed embedding `|Kτ| ↪ ℝ^τ`.
  rw [hfactor]
  refine (orderComplexRestrictIncl τ).realizationMap.continuous.comp ?_
  rw [(isClosedEmbedding_realization_coe (K := Kτ)
    (orderComplexRestrict_faces_finite τ)).isEmbedding.continuous_iff]
  refine continuous_pi fun q ↦ ?_
  have hcoord_z : ∀ p' : P, Continuous fun p : unitInterval × StandardSimplex σ.val ↦ p.2.val p' :=
    fun p' ↦ (continuous_apply p').comp
      ((continuous_induced_dom (f := fun y : StandardSimplex σ.val ↦ (y.val : P → ℝ))).comp
        continuous_snd)
  have hcumulLT : ∀ p' : P, Continuous fun p : unitInterval × StandardSimplex σ.val ↦
      cumulLT (faceInclusion _ σ p.2) p' := fun p' ↦ by
    refine (continuous_finsetSum (σ.val.filter (· < p')) fun p'' _ ↦ hcoord_z p'').congr fun p ↦ ?_
    rw [cumulLT_eq_sum_of_support_subset (faceInclusion _ σ p.2)
      (by simpa [faceInclusion_val] using StandardSimplex.support_subset p.2) p']
    exact Finset.sum_congr rfl fun p'' _ ↦ by rw [faceInclusion_val]
  have hcumulLE : ∀ p' : P, Continuous fun p : unitInterval × StandardSimplex σ.val ↦
      cumulLE (faceInclusion _ σ p.2) p' := fun p' ↦
    (hcumulLT p').add ((hcoord_z p').congr fun p ↦ (congrFun (congrArg DFunLike.coe
      (faceInclusion_val _ σ p.2)) p').symm)
  have ht : Continuous fun p : unitInterval × StandardSimplex σ.val ↦ (p.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have hwF : ∀ p' : P, Continuous fun p : unitInterval × StandardSimplex σ.val ↦
      wF p.1 (faceInclusion _ σ p.2) p' := fun p' ↦
    continuous_const.max ((ht.min (hcumulLE p')).sub (hcumulLT p'))
  have hwG : ∀ p' : P, Continuous fun p : unitInterval × StandardSimplex σ.val ↦
      wG p.1 (faceInclusion _ σ p.2) p' := fun p' ↦
    continuous_const.max ((hcumulLE p').sub (ht.max (hcumulLT p')))
  have hsum_cont : Continuous fun p : unitInterval × StandardSimplex σ.val ↦
      ∑ p' ∈ σ.val, (wF p.1 (faceInclusion _ σ p.2) p' * (if f p' = q.val then 1 else 0) +
        wG p.1 (faceInclusion _ σ p.2) p' * (if g p' = q.val then 1 else 0)) :=
    continuous_finsetSum _ fun p' _ ↦
      ((hwF p').mul continuous_const).add ((hwG p').mul continuous_const)
  refine hsum_cont.congr fun p ↦ ?_
  change ∑ p' ∈ σ.val, _ = orderHomotopyVec f g p.1 (faceInclusion _ σ p.2) q.val
  exact (orderHomotopyVec_apply_eq_sum_of_support_subset f g p.1 (faceInclusion _ σ p.2)
    (by simpa [faceInclusion_val] using StandardSimplex.support_subset p.2) q.val).symm

end MonotoneHomotopy

/-- **Quillen's Monotone Homotopy Lemma:** If `f g : P →o Q` are monotone maps between partial
orders with `f ≤ g`, then the induced continuous maps on the geometric realizations of their order
complexes are homotopic. -/
theorem orderComplexMap_homotopic_of_le
    {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] [DecidableEq Q]
    {f g : P →o Q} (hfg : f ≤ g) :
    (TauCeti.AbstractSimplicialComplex.orderComplexMap f).realizationMap.Homotopic
      (TauCeti.AbstractSimplicialComplex.orderComplexMap g).realizationMap := by
  classical
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := orderHomotopyFun hfg
    continuous_toFun := continuous_orderHomotopyFun hfg
    map_zero_left := fun x ↦ Subtype.ext <| by
      change orderHomotopyVec f g 0 x = _
      rw [orderHomotopyVec_zero, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        TauCeti.AbstractSimplicialComplex.coe_orderComplexMap]
    map_one_left := fun x ↦ Subtype.ext <| by
      change orderHomotopyVec f g 1 x = _
      rw [orderHomotopyVec_one, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        TauCeti.AbstractSimplicialComplex.coe_orderComplexMap] }⟩

/-- **Three-step zig-zag contractibility criterion for order complexes:** If a partial order `P`
admits monotone maps `f₁ f₂ : P →o P` and an element `p₀ : P` with
`OrderHom.id ≥ f₁ ≤ f₂ ≥ OrderHom.const P p₀`, then `Realization (orderComplex P)` is
contractible. -/
theorem contractibleSpace_realization_orderComplex_of_zigzag
    {P : Type u} [PartialOrder P] (f₁ f₂ : P →o P) (p₀ : P)
    (h₁ : f₁ ≤ OrderHom.id) (h₂ : f₁ ≤ f₂) (h₃ : OrderHom.const P p₀ ≤ f₂) :
    ContractibleSpace (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨vertex (TauCeti.AbstractSimplicialComplex.orderComplex P) p₀, ?_⟩
  have hid : ContinuousMap.id (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) =
      (TauCeti.AbstractSimplicialComplex.orderComplexMap
        (OrderHom.id : P →o P)).realizationMap := by
    rw [TauCeti.AbstractSimplicialComplex.orderComplexMap_id,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
  have hconst : (TauCeti.AbstractSimplicialComplex.orderComplexMap
        (OrderHom.const P p₀)).realizationMap =
      ContinuousMap.const (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P))
        (vertex (TauCeti.AbstractSimplicialComplex.orderComplex P) p₀) := by
    ext x p
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      TauCeti.AbstractSimplicialComplex.coe_orderComplexMap, ContinuousMap.const_apply, vertex_val]
    change Finsupp.mapDomain (fun _ : P ↦ p₀) x.val p = Finsupp.single p₀ (1 : ℝ) p
    rw [Finsupp.mapDomain, Finsupp.sum, sum_apply]
    simp only [Finsupp.single_apply]
    by_cases hp : p = p₀
    · subst hp
      simp only [ite_true]
      exact Realization.sum_eq_one _ x
    · simp [hp]
  rw [hid, ← hconst]
  exact ((orderComplexMap_homotopic_of_le h₁).symm.trans
    (orderComplexMap_homotopic_of_le h₂)).trans
    (orderComplexMap_homotopic_of_le h₃).symm

/-- The geometric realization of the order complex of any partial order with a top element is
contractible. -/
theorem contractibleSpace_realization_orderComplex_of_orderTop
    {P : Type u} [PartialOrder P] [OrderTop P] :
    ContractibleSpace (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :=
  contractibleSpace_realization_orderComplex_of_zigzag
    OrderHom.id (OrderHom.const P ⊤) ⊤ le_rfl (fun _ ↦ le_top) le_rfl

/-- The geometric realization of the order complex of any partial order with a bottom element is
contractible. -/
theorem contractibleSpace_realization_orderComplex_of_orderBot
    {P : Type u} [PartialOrder P] [OrderBot P] :
    ContractibleSpace (Realization (TauCeti.AbstractSimplicialComplex.orderComplex P)) :=
  contractibleSpace_realization_orderComplex_of_zigzag
    (OrderHom.const P ⊥) (OrderHom.const P ⊥) ⊥ (fun _ ↦ bot_le) le_rfl le_rfl

/-- Any antitone map `f : P → Q` between preorders sends finite chains to finite chains and
therefore induces a canonical simplicial map between order complexes. -/
def orderComplexMapOfAntitone {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    [DecidableEq Q] (f : P → Q) (hf : Antitone f) :
    PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex
      (TauCeti.AbstractSimplicialComplex.orderComplex Q).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' := by
    intro σ hσ
    change σ ∈ TauCeti.AbstractSimplicialComplex.orderComplex P at hσ
    change σ.image f ∈ TauCeti.AbstractSimplicialComplex.orderComplex Q
    rw [TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff] at hσ ⊢
    refine ⟨hσ.1.image f, ?_⟩
    simpa only [Finset.coe_image] using hf.isChain_image hσ.2

/-- Underlying vertex map of `PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone`. -/
@[simp, grind =]
theorem coe_orderComplexMapOfAntitone {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    [DecidableEq Q] (f : P → Q) (hf : Antitone f) :
    ⇑(orderComplexMapOfAntitone f hf) = f := by
  rfl

/-- Pointwise vertex evaluation of
`PaperLib.AbstractSimplicialComplex.orderComplexMapOfAntitone`. -/
@[grind =]
theorem orderComplexMapOfAntitone_apply {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    [DecidableEq Q] (f : P → Q) (hf : Antitone f) (p : P) :
    orderComplexMapOfAntitone f hf p = f p := by
  rfl

/-- Composing an antitone order-complex map after a monotone order-complex map yields the
antitone order-complex map of the composite. -/
theorem orderComplexMapOfAntitone_comp_orderComplexMap
    {P : Type u} {Q : Type v} {R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    [DecidableEq Q] [DecidableEq R] (g : Q → R) (hg : Antitone g) (f : P →o Q) :
    (orderComplexMapOfAntitone g hg).comp (TauCeti.AbstractSimplicialComplex.orderComplexMap f) =
      orderComplexMapOfAntitone (g ∘ f) (hg.comp_monotone f.monotone) := by
  apply DFunLike.coe_injective
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, coe_orderComplexMapOfAntitone,
    coe_orderComplexMapOfAntitone, TauCeti.AbstractSimplicialComplex.coe_orderComplexMap]

/-- Composing a monotone order-complex map after an antitone order-complex map yields the
antitone order-complex map of the composite. -/
theorem orderComplexMap_comp_orderComplexMapOfAntitone
    {P : Type u} {Q : Type v} {R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    [DecidableEq Q] [DecidableEq R] (g : Q →o R) (f : P → Q) (hf : Antitone f) :
    (TauCeti.AbstractSimplicialComplex.orderComplexMap g).comp (orderComplexMapOfAntitone f hf) =
      orderComplexMapOfAntitone (g ∘ f) (g.monotone.comp_antitone hf) := by
  apply DFunLike.coe_injective
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
    TauCeti.AbstractSimplicialComplex.coe_orderComplexMap, coe_orderComplexMapOfAntitone,
    coe_orderComplexMapOfAntitone]

/-- Composing two antitone order-complex maps yields the monotone order-complex map of the
composite. -/
theorem orderComplexMapOfAntitone_comp_orderComplexMapOfAntitone
    {P : Type u} {Q : Type v} {R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    [DecidableEq Q] [DecidableEq R] (g : Q → R) (hg : Antitone g) (f : P → Q) (hf : Antitone f) :
    (orderComplexMapOfAntitone g hg).comp (orderComplexMapOfAntitone f hf) =
      TauCeti.AbstractSimplicialComplex.orderComplexMap ⟨g ∘ f, hg.comp hf⟩ := by
  apply DFunLike.coe_injective
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, coe_orderComplexMapOfAntitone,
    coe_orderComplexMapOfAntitone, TauCeti.AbstractSimplicialComplex.coe_orderComplexMap]
  rfl

/-! ### 3. Positive and negative sharpness witnesses -/

/-- Positive witness: the order complex of `Fin 2` has a contractible geometric realization. -/
theorem contractibleSpace_realization_orderComplex_fin_two :
    ContractibleSpace (Realization (TauCeti.AbstractSimplicialComplex.orderComplex (Fin 2))) :=
  contractibleSpace_realization_orderComplex_of_orderTop

/-- Negative sharpness witness: the two-element antichain of singleton subsets of `Fin 2`
(ordered by inclusion) has a non-contractible order complex realization, demonstrating that the
monotone zig-zag hypothesis in
`PaperLib.AbstractSimplicialComplex.contractibleSpace_realization_orderComplex_of_zigzag` cannot
be omitted. -/
theorem not_contractibleSpace_realization_orderComplex_singleton_antichain :
    ¬ ContractibleSpace
      (Realization (TauCeti.AbstractSimplicialComplex.orderComplex
        {s : Finset (Fin 2) // s.card = 1})) := by
  intro hC
  let P := {s : Finset (Fin 2) // s.card = 1}
  let L := TauCeti.AbstractSimplicialComplex.orderComplex P
  have hsub : ∀ σ : Face L, Subsingleton (StandardSimplex σ.val) := by
    intro σ
    obtain ⟨hne, hchain⟩ := (TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff').1 σ.property
    obtain ⟨a₀, ha₀⟩ := hne
    have hσeq : σ.val = {a₀} := by
      ext b
      simp only [Finset.mem_singleton]
      refine ⟨fun hb ↦ ?_, fun hba ↦ hba ▸ ha₀⟩
      rcases hchain b hb a₀ ha₀ with hba | hab
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le hba (by rw [b.property, a₀.property]))
      · exact (Subtype.ext (Finset.eq_of_subset_of_card_le hab (by rw [a₀.property,
        b.property]))).symm
    refine ⟨fun x y ↦ Subtype.ext (Finsupp.ext fun p ↦ ?_)⟩
    have hxsupp : x.val.support ⊆ {a₀} := hσeq ▸ StandardSimplex.support_subset x
    have hysupp : y.val.support ⊆ {a₀} := hσeq ▸ StandardSimplex.support_subset y
    by_cases hp : p = a₀
    · subst hp
      have hxs : x.val p = 1 := by
        have hsum := StandardSimplex.sum_eq_one x
        rw [Finsupp.sum_of_support_subset x.val hxsupp _ (fun _ _ ↦ rfl),
          Finset.sum_singleton] at hsum
        exact hsum
      have hys : y.val p = 1 := by
        have hsum := StandardSimplex.sum_eq_one y
        rw [Finsupp.sum_of_support_subset y.val hysupp _ (fun _ _ ↦ rfl),
          Finset.sum_singleton] at hsum
        exact hsum
      rw [hxs, hys]
    · have hxn : p ∉ x.val.support := fun hm ↦ hp (Finset.mem_singleton.mp (hxsupp hm))
      have hyn : p ∉ y.val.support := fun hm ↦ hp (Finset.mem_singleton.mp (hysupp hm))
      rw [Finsupp.notMem_support_iff.mp hxn, Finsupp.notMem_support_iff.mp hyn]
  have hdisc : DiscreteTopology (Realization L) := by
    rw [discreteTopology_iff_forall_isClosed]
    intro s
    rw [isClosed_iff_faceInclusion]
    intro σ
    let _ := hsub σ
    exact isClosed_discrete _
  let a : P := ⟨{0}, rfl⟩
  let b : P := ⟨{1}, rfl⟩
  have hab : a ≠ b := by decide
  have hvab : vertex L a ≠ vertex L b := fun h ↦ hab (vertex_injective _ h)
  have hclopen : IsClopen ({vertex L a} : Set (Realization L)) :=
    ⟨isClosed_discrete _, isOpen_discrete _⟩
  have huniv : ({vertex L a} : Set (Realization L)) = Set.univ :=
    (isClopen_iff.1 hclopen).resolve_left (Set.singleton_nonempty _).ne_empty
  have hbmem : vertex L b ∈ ({vertex L a} : Set (Realization L)) := by
    rw [huniv]
    exact Set.mem_univ _
  exact hvab (Set.mem_singleton_iff.1 hbmem).symm

end PaperLib.AbstractSimplicialComplex
