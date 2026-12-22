/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.LexSegment

/-!
# Macaulay Order Ideals, Gale-Even Facets, and Billera--Lee Shellings

This module develops the combinatorial Macaulay order ideal, Gale-even facet embedding, and
shelling properties for arbitrary finite $M$-sequences (`PaperLib.SimplePolytope.IsMacaulaySeq`)
used in the Billera--Lee (1981) geometric realization of simple convex polytopes.

Given $k \in \mathbb{N}$ and a sequence $g : \mathbb{N} \to \mathbb{N}$ satisfying $g_0 = 1$ and
Macaulay's upper growth bound $g_{i + 1} \le g_i^{\langle i \rangle}$ for $1 \le i < k$:
1. The union of initial lexicographic segments `PaperLib.SimplePolytope.macaulayOrderIdeal k g` in
   $g_1$ variables of degree $\le k$ is downward closed under coordinatewise order and
   degree-preserving lexicographic order, with exact degree-$i$ slice cardinality $g_i$ ($i \le k$).
2. Each exponent vector $e \in \mathbb{N}^m$ of degree $\le \lfloor d / 2 \rfloor$ embeds
   injectively via its rank sequence `PaperLib.SimplePolytope.blRank` into a $(d + 1)$-element
   Gale-even subset `PaperLib.SimplePolytope.blFacet d m e` of $\mathrm{Fin}(m + d + 1)$.
3. Ordering exponent vectors first by total degree and then by lexicographic order
   (`PaperLib.SimplePolytope.blLt`) yields a shelling with restriction face
   `PaperLib.SimplePolytope.blRestriction d m e` of cardinality $\deg(e)$.

## Main definitions

- `PaperLib.SimplePolytope.IsMacaulaySeq`: numerical Macaulay $M$-sequence conditions up to degree
  $k$.
- `PaperLib.SimplePolytope.macaulayOrderIdeal`: lexicographic Macaulay order ideal in $g_1$
  variables of degree at most $k$.
- `PaperLib.SimplePolytope.IsGaleEvenSubset`: Gale's evenness condition on subsets of `Fin m`.
- `PaperLib.SimplePolytope.blPrefixSum`, `PaperLib.SimplePolytope.blRank`,
  `PaperLib.SimplePolytope.blRankToExp`, `PaperLib.SimplePolytope.blPairLeft`,
  `PaperLib.SimplePolytope.blFacet`: rank-sequence bijection and Gale-even facet embedding.
- `PaperLib.SimplePolytope.blLt`, `PaperLib.SimplePolytope.blRestriction`: Billera--Lee shelling
  order and restriction face.

## Main results

- `PaperLib.SimplePolytope.macaulayOrderIdeal_of_le`,
  `PaperLib.SimplePolytope.macaulayOrderIdeal_lex_downward`,
  `PaperLib.SimplePolytope.card_filter_degree_macaulayOrderIdeal`: downward closure and exact
  degree-slice cardinalities of `macaulayOrderIdeal`.
- `PaperLib.SimplePolytope.isGaleEvenSubset_blFacet`, `PaperLib.SimplePolytope.blFacet_injOn`:
  Gale-evenness and injectivity of `blFacet`.
- `PaperLib.SimplePolytope.bl_shelling_inter`, `PaperLib.SimplePolytope.bl_shelling_ridge`,
  `PaperLib.SimplePolytope.bl_shelling_ridge_even`: Billera--Lee shelling intersection and ridge
  properties.

## References

* L. J. Billera and C. W. Lee, *A proof of the sufficiency of McMullen's conditions for
  $f$-vectors of simplicial convex polytopes*, J. Combin. Theory Ser. A **31** (1981), 237--255.
* F. S. Macaulay, *Some properties of enumeration in the theory of modular systems*, Proc. London
  Math. Soc. (2) **26** (1927), 531--555.
* David Allen, José J. La Luz, Guarionex Salivia, Jonathan Hardwick, *Non-detectable patterns
  hidden within sequences of bits*, arXiv:2405.03587 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimplePolytope

open Finset

/-! ### 1. Macaulay $M$-sequences and lexicographic order ideals -/

section OrderIdeal

private lemma degree_eq_sum_univ {m : ℕ} (e : Fin m →₀ ℕ) : e.degree = ∑ a : Fin m, e a := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (subset_univ _) fun _ _ ha ↦ by simpa using ha

private lemma tsub_single_add {m : ℕ} {e : Fin m →₀ ℕ} {j : Fin m} (hj : 1 ≤ e j) :
    (e - Finsupp.single j 1) + Finsupp.single j 1 = e := by
  ext a; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h <;> subst_vars <;> omega

private lemma degree_tsub_single {m : ℕ} {e : Fin m →₀ ℕ} {j : Fin m} (hj : 1 ≤ e j) :
    (e - Finsupp.single j 1).degree = e.degree - 1 := by
  have h := congrArg Finsupp.degree (tsub_single_add hj)
  rw [map_add, Finsupp.degree_single] at h; omega

private lemma card_fin_lt {k c : ℕ} (hc : c ≤ k) :
    (Finset.univ.filter fun j : Fin k ↦ j.val < c).card = c := by
  have hmap : (Finset.univ.filter fun j : Fin k ↦ j.val < c).map
      ⟨Fin.val, Fin.val_injective⟩ = range c := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_range]
    exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hc⟩, hx, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, card_range]

/-- Numerical Macaulay $M$-sequence condition up to degree `k`: `g 0 = 1` and
`g (i + 1) ≤ Nat.macaulayUpper i (g i)` for all `1 ≤ i < k`. -/
structure IsMacaulaySeq (k : ℕ) (g : ℕ → ℕ) : Prop where
  /-- Normalization `g 0 = 1`. -/
  zero_eq : g 0 = 1
  /-- Macaulay upper growth bound `g (i + 1) ≤ (g i)⟨i⟩` for `1 ≤ i < k`. -/
  macaulay : ∀ i, 1 ≤ i → i < k → g (i + 1) ≤ Nat.macaulayUpper i (g i)

/-- Binomial upper bound for a Macaulay sequence: when `1 ≤ g 1`, every `i ≤ k` satisfies
`g i ≤ (g 1 - 1 + i).choose i`. -/
theorem IsMacaulaySeq.le_choose {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g)
    (hg1 : 1 ≤ g 1) {i : ℕ} (hi : i ≤ k) :
    g i ≤ (g 1 - 1 + i).choose i := by
  induction i with
  | zero => simp [hg.zero_eq]
  | succ i ih =>
    rcases i with _ | i'
    · simp only [zero_add, Nat.choose_one_right]; omega
    · have hle := hg.macaulay (i' + 1) (by omega) (by omega)
      have hmono := Nat.macaulayUpper_mono (i' + 1) (ih (by omega))
      have hch := Nat.macaulayUpper_choose (d := i' + 1)
        (m := g 1 - 1 + (i' + 1)) (by omega) (by omega)
      rw [show g 1 - 1 + (i' + 1) + 1 = g 1 - 1 + (i' + 2) by omega] at hch
      exact hle.trans (hmono.trans hch.le)

/-- Vanishing above degree `0` when `g 1 = 0`: for any `IsMacaulaySeq k g` with `g 1 = 0`,
`g i = 0` for all `1 ≤ i ≤ k`. -/
theorem IsMacaulaySeq.eq_zero_of_one_eq_zero {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g)
    (hg1 : g 1 = 0) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ k) :
    g i = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases i with _ | i'
    · exact hg1
    · have hle := hg.macaulay (i' + 1) (by omega) (by omega)
      rw [ih (by omega) (by omega), Nat.macaulayUpper_zero_right] at hle; omega

private noncomputable def lexOrderIdealAux : (m k : ℕ) → (ℕ → ℕ) → Finset (Fin m →₀ ℕ)
  | 0, _, _ => {0}
  | r + 1, k, g => (range (k + 1)).biUnion fun i ↦ MvPolynomial.lexSeg r i (g i)

/-- The canonical lexicographic Macaulay order ideal in `g 1` variables of degree at most `k`
with slice sizes `g`. -/
noncomputable def macaulayOrderIdeal (k : ℕ) (g : ℕ → ℕ) : Finset (Fin (g 1) →₀ ℕ) :=
  lexOrderIdealAux (g 1) k g

private lemma lexSeg_mono_right {r i c₁ c₂ : ℕ} (h12 : c₁ ≤ c₂)
    (hc₂ : c₂ ≤ (r + i).choose i) :
    MvPolynomial.lexSeg r i c₁ ⊆ MvPolynomial.lexSeg r i c₂ := by
  have h := MvPolynomial.lexSeg_inter_lexSeg r i c₁ c₂ (h12.trans hc₂) hc₂
  rw [Nat.min_eq_left h12] at h; rw [← h]; exact Finset.inter_subset_right

private lemma zero_mem_lexOrderIdealAux {m k : ℕ} {g : ℕ → ℕ} (hg0 : g 0 = 1) :
    (0 : Fin m →₀ ℕ) ∈ lexOrderIdealAux m k g := by
  cases m with
  | zero => simp [lexOrderIdealAux]
  | succ r =>
    simp only [lexOrderIdealAux, mem_biUnion, mem_range]
    refine ⟨0, Nat.succ_pos k, ?_⟩
    have hprops := MvPolynomial.lexSeg_props r 0 (g 0) (by simp [hg0])
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [hprops.2.1, hg0])
    have hx0 : x = 0 := by
      have hdeg := MvPolynomial.mem_monomialExpFinset.mp (hprops.1 (hx ▸ mem_singleton_self x))
      rw [degree_eq_sum_univ] at hdeg
      ext j; exact Finset.sum_eq_zero_iff.mp hdeg j (mem_univ j)
    rw [hx, hx0]; exact mem_singleton_self 0

/-- Under `IsMacaulaySeq k g`, the zero exponent vector belongs to `macaulayOrderIdeal k g`. -/
theorem zero_mem_macaulayOrderIdeal {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g) :
    (0 : Fin (g 1) →₀ ℕ) ∈ macaulayOrderIdeal k g :=
  zero_mem_lexOrderIdealAux hg.zero_eq

private lemma mem_lexOrderIdealAux_succ_iff {r k : ℕ} {g : ℕ → ℕ}
    (hg : ∀ i ≤ k, g i ≤ (r + i).choose i) {e : Fin (r + 1) →₀ ℕ} :
    e ∈ lexOrderIdealAux (r + 1) k g ↔
      e.degree ≤ k ∧ e ∈ MvPolynomial.lexSeg r e.degree (g e.degree) := by
  simp only [lexOrderIdealAux, mem_biUnion, mem_range]
  constructor
  · rintro ⟨i, hi, hei⟩
    have hsub := (MvPolynomial.lexSeg_props r i (g i) (hg i (by omega))).1 hei
    have hdeg : e.degree = i := MvPolynomial.mem_monomialExpFinset.mp hsub
    subst hdeg; exact ⟨by omega, hei⟩
  · rintro ⟨hdeg, hei⟩; exact ⟨e.degree, by omega, hei⟩

/-- Every exponent vector in `macaulayOrderIdeal k g` has total degree at most `k`. -/
theorem degree_le_of_mem_macaulayOrderIdeal {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g)
    {e : Fin (g 1) →₀ ℕ} (he : e ∈ macaulayOrderIdeal k g) :
    e.degree ≤ k := by
  change e ∈ lexOrderIdealAux (g 1) k g at he
  generalize hm : g 1 = m at e he
  cases m with
  | zero =>
    simp only [lexOrderIdealAux, mem_singleton] at he
    subst he; simp
  | succ r =>
    have hgb : ∀ i ≤ k, g i ≤ (r + i).choose i := fun i hi ↦ by
      have h := hg.le_choose (by omega) hi
      rw [hm] at h; simpa using h
    exact ((mem_lexOrderIdealAux_succ_iff hgb).mp he).1

/-- `macaulayOrderIdeal k g` is downward closed under single-coordinate decrements. -/
theorem macaulayOrderIdeal_downward_closed {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g)
    {e : Fin (g 1) →₀ ℕ} (he : e ∈ macaulayOrderIdeal k g)
    (j : Fin (g 1)) (hj : 1 ≤ e j) :
    e - Finsupp.single j 1 ∈ macaulayOrderIdeal k g := by
  change e ∈ lexOrderIdealAux (g 1) k g at he
  change e - Finsupp.single j 1 ∈ lexOrderIdealAux (g 1) k g
  generalize hm : g 1 = m at e he j hj
  cases m with
  | zero => exact j.elim0
  | succ r =>
    have hgb : ∀ i ≤ k, g i ≤ (r + i).choose i := fun i hi ↦ by
      have h := hg.le_choose (by omega) hi
      rw [hm] at h; simpa using h
    obtain ⟨hdeg, heseg⟩ := (mem_lexOrderIdealAux_succ_iff hgb).mp he
    have hdeg_pos : 1 ≤ e.degree := by
      rw [degree_eq_sum_univ]
      exact hj.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
    have hdeg_sub := degree_tsub_single hj
    rcases eq_or_lt_of_le hdeg_pos with hd1 | hd2
    · have hzero : e - Finsupp.single j 1 = 0 := by
        rw [degree_eq_sum_univ, ← hd1, Nat.sub_self] at hdeg_sub
        ext a; exact Finset.sum_eq_zero_iff.mp hdeg_sub a (mem_univ a)
      rw [hzero]; exact zero_mem_lexOrderIdealAux hg.zero_eq
    · set i' := e.degree - 1
      have hi'_eq : i' + 1 = e.degree := by omega
      have hmac := hg.macaulay i' (by omega) (by omega)
      have hexp := MvPolynomial.expDownExt_lexSeg r i' (g i') (by omega) (hgb i' (by omega))
      have he_up : e ∈ MvPolynomial.lexSeg r (i' + 1) (Nat.macaulayUpper i' (g i')) := by
        rw [← hi'_eq] at heseg
        exact lexSeg_mono_right hmac hexp.1 heseg
      rw [← hexp.2, MvPolynomial.mem_expDownExt] at he_up
      exact (mem_lexOrderIdealAux_succ_iff hgb).mpr ⟨by omega, by rw [hdeg_sub]; exact he_up.2 j hj⟩

/-- `macaulayOrderIdeal k g` is downward closed under coordinatewise `≤`. -/
theorem macaulayOrderIdeal_of_le {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g)
    {e₁ e₂ : Fin (g 1) →₀ ℕ} (hle : e₁ ≤ e₂)
    (he₂ : e₂ ∈ macaulayOrderIdeal k g) : e₁ ∈ macaulayOrderIdeal k g := by
  induction hdiff : e₂.degree - e₁.degree generalizing e₂ with
  | zero =>
    have hdeg : e₁.degree ≤ e₂.degree := by
      rw [degree_eq_sum_univ, degree_eq_sum_univ]; exact Finset.sum_le_sum fun a _ ↦ hle a
    have heq : e₁ = e₂ := by
      have hsub : ∑ a : Fin (g 1), (e₂ a - e₁ a) = 0 := by
        have h1 := Finset.sum_add_distrib (s := Finset.univ)
          (f := fun a : Fin (g 1) ↦ e₁ a) (g := fun a : Fin (g 1) ↦ e₂ a - e₁ a)
        have h2 : ∑ a : Fin (g 1), (e₁ a + (e₂ a - e₁ a)) = ∑ a, e₂ a :=
          Finset.sum_congr rfl fun a _ ↦ Nat.add_sub_of_le (hle a)
        rw [h2, ← degree_eq_sum_univ e₁, ← degree_eq_sum_univ e₂] at h1; omega
      ext a; have := Finset.sum_eq_zero_iff.mp hsub a (mem_univ a); have := hle a; omega
    exact heq ▸ he₂
  | succ t ih =>
    have hex : ∃ j : Fin (g 1), e₁ j < e₂ j := by
      by_contra h; push Not at h
      have : e₂.degree ≤ e₁.degree := by
        rw [degree_eq_sum_univ, degree_eq_sum_univ]; exact Finset.sum_le_sum fun a _ ↦ h a
      omega
    obtain ⟨j, hj⟩ := hex
    have hj1 : 1 ≤ e₂ j := by omega
    have hle' : e₁ ≤ e₂ - Finsupp.single j 1 := fun a ↦ by
      simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · simpa using hle a
    exact ih hle' (macaulayOrderIdeal_downward_closed hg he₂ j hj1)
      (by rw [degree_tsub_single hj1]; omega)

/-- Within each fixed degree, `macaulayOrderIdeal k g` is downward closed in `toLex`. -/
theorem macaulayOrderIdeal_lex_downward {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g)
    {e₁ e₂ : Fin (g 1) →₀ ℕ} (hdeg : e₁.degree = e₂.degree)
    (he₂ : e₂ ∈ macaulayOrderIdeal k g) (hlex : toLex e₁ ≤ toLex e₂) :
    e₁ ∈ macaulayOrderIdeal k g := by
  change e₂ ∈ lexOrderIdealAux (g 1) k g at he₂
  change e₁ ∈ lexOrderIdealAux (g 1) k g
  generalize hm : g 1 = m at e₁ e₂ hdeg he₂ hlex
  cases m with
  | zero =>
    have h0 : e₁ = 0 := by ext j; exact j.elim0
    rw [h0]; exact mem_singleton_self 0
  | succ r =>
    have hgb : ∀ i ≤ k, g i ≤ (r + i).choose i := fun i hi ↦ by
      have h := hg.le_choose (by omega) hi
      rw [hm] at h; simpa using h
    obtain ⟨hdeg₂, he₂seg⟩ := (mem_lexOrderIdealAux_succ_iff hgb).mp he₂
    have hprops := MvPolynomial.lexSeg_props r e₂.degree (g e₂.degree) (hgb e₂.degree hdeg₂)
    exact (mem_lexOrderIdealAux_succ_iff hgb).mpr
      ⟨hdeg ▸ hdeg₂,
        hdeg ▸ hprops.2.2 e₁ (MvPolynomial.mem_monomialExpFinset.mpr hdeg) e₂ he₂seg hlex⟩

/-- Exact degree-slice cardinality: for every `i ≤ k`, the number of degree-`i` exponent vectors in
`macaulayOrderIdeal k g` equals `g i`. -/
theorem card_filter_degree_macaulayOrderIdeal {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g)
    {i : ℕ} (hi : i ≤ k) :
    ((macaulayOrderIdeal k g).filter fun e ↦ e.degree = i).card = g i := by
  change ((lexOrderIdealAux (g 1) k g).filter fun e ↦ e.degree = i).card = g i
  generalize hm : g 1 = m
  cases m with
  | zero =>
    have h0 : (0 : Fin 0 →₀ ℕ).degree = 0 := by simp [degree_eq_sum_univ]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [hg.zero_eq, show lexOrderIdealAux 0 k g = {0} from rfl]
      simp [Finset.filter_singleton, h0]
    · rw [hg.eq_zero_of_one_eq_zero hm hi_pos hi, show lexOrderIdealAux 0 k g = {0} from rfl]
      simp [Finset.filter_singleton, h0]
      omega
  | succ r =>
    have hgb : ∀ j ≤ k, g j ≤ (r + j).choose j := fun j hj ↦ by
      have h := hg.le_choose (by omega) hj
      rw [hm] at h; simpa using h
    have heq : (lexOrderIdealAux (r + 1) k g).filter (fun e ↦ e.degree = i) =
        MvPolynomial.lexSeg r i (g i) := by
      ext e; rw [mem_filter, mem_lexOrderIdealAux_succ_iff hgb]
      refine ⟨fun ⟨⟨_, hseg⟩, hdeg⟩ ↦ hdeg ▸ hseg, fun hseg ↦ ?_⟩
      have hdeg : e.degree = i := MvPolynomial.mem_monomialExpFinset.mp
        ((MvPolynomial.lexSeg_props r i (g i) (hgb i hi)).1 hseg)
      exact ⟨⟨hdeg ▸ hi, hdeg ▸ hseg⟩, hdeg⟩
    rw [heq, (MvPolynomial.lexSeg_props r i (g i) (hgb i hi)).2.1]

end OrderIdeal

/-! ### 2. Gale's evenness condition and Billera--Lee facet embedding -/

section GaleEmbedding

/-- Gale's evenness condition on a subset `F` of `Fin m`: between any two elements `u < v`
outside `F`, the number of elements of `F` strictly between `u` and `v` is even. -/
def IsGaleEvenSubset {m : ℕ} (F : Finset (Fin m)) : Prop :=
  ∀ u ∈ Fᶜ, ∀ v ∈ Fᶜ, u < v → Even ((F.filter fun k ↦ u < k ∧ k < v).card)

/-- Characterization of `PaperLib.SimplePolytope.IsGaleEvenSubset`. -/
theorem isGaleEvenSubset_iff {m : ℕ} {F : Finset (Fin m)} :
    IsGaleEvenSubset F ↔
      ∀ u ∈ Fᶜ, ∀ v ∈ Fᶜ, u < v → Even ((F.filter fun k ↦ u < k ∧ k < v).card) :=
  Iff.rfl

/-- Prefix sum `∑ b ≤ a, e b` of an exponent vector `e : Fin m →₀ ℕ` up to coordinate `a`. -/
def blPrefixSum {m : ℕ} (e : Fin m →₀ ℕ) (a : Fin m) : ℕ :=
  ∑ b ∈ Finset.univ.filter (· ≤ a), e b

/-- Sum formula for `PaperLib.SimplePolytope.blPrefixSum`. -/
theorem blPrefixSum_eq {m : ℕ} (e : Fin m →₀ ℕ) (a : Fin m) :
    blPrefixSum e a = ∑ b ∈ Finset.univ.filter (· ≤ a), e b := by
  rfl

/-- `blPrefixSum e` is monotone in the coordinate `a`. -/
theorem monotone_blPrefixSum {m : ℕ} (e : Fin m →₀ ℕ) : Monotone (blPrefixSum e) :=
  fun _ _ hab ↦ Finset.sum_le_sum_of_subset fun c hc ↦
    mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2.trans hab⟩

/-- Every prefix sum `blPrefixSum e a` is bounded above by `e.degree`. -/
theorem blPrefixSum_le_degree {m : ℕ} (e : Fin m →₀ ℕ) (a : Fin m) :
    blPrefixSum e a ≤ e.degree := by
  rw [degree_eq_sum_univ]; exact Finset.sum_le_sum_of_subset (filter_subset _ _)

private lemma blPrefixSum_last {r : ℕ} (e : Fin (r + 1) →₀ ℕ) :
    blPrefixSum e (Fin.last r) = e.degree := by
  rw [degree_eq_sum_univ, blPrefixSum]; congr 1; ext b; simp [Fin.le_last]

private lemma fin_antitone_filter_iff {m : ℕ} {P : Fin m → Prop} [DecidablePred P]
    (hP : ∀ {a b : Fin m}, a ≤ b → P b → P a) (a : Fin m) :
    P a ↔ a.val < (Finset.univ.filter P).card := by
  constructor
  · intro ha
    have hsub : Finset.univ.filter (fun b : Fin m ↦ b.val < a.val + 1) ⊆ Finset.univ.filter P :=
      fun b hb ↦ mem_filter.mpr ⟨mem_univ b, hP (by have := (mem_filter.mp hb).2; omega) ha⟩
    have hle := (card_fin_lt (k := m) (c := a.val + 1) a.isLt).symm.le.trans
      (Finset.card_le_card hsub)
    omega
  · intro hlt; by_contra hna
    have hsub : Finset.univ.filter P ⊆ Finset.univ.filter (fun b : Fin m ↦ b.val < a.val) :=
      fun b hb ↦ mem_filter.mpr ⟨mem_univ b, by
        by_contra hba; exact hna (hP (Fin.le_def.mpr (not_lt.mp hba)) (mem_filter.mp hb).2)⟩
    have hle := (Finset.card_le_card hsub).trans (card_fin_lt (k := m) (c := a.val) a.isLt.le).le
    omega

/-- The weakly increasing rank sequence `q_j(e) ∈ {0, ..., m}` associated to an exponent vector
`e : Fin m →₀ ℕ`: counts coordinates `a : Fin m` whose prefix sum is `≤ j`. -/
def blRank {m : ℕ} (e : Fin m →₀ ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin m ↦ blPrefixSum e a ≤ j).card

/-- `blRank e j` is bounded above by `m`. -/
theorem blRank_le {m : ℕ} (e : Fin m →₀ ℕ) (j : ℕ) : blRank e j ≤ m :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- `blRank e` is monotone in `j`. -/
theorem monotone_blRank {m : ℕ} (e : Fin m →₀ ℕ) : Monotone (blRank e) :=
  fun _ _ hij ↦ Finset.card_le_card fun a ha ↦
    mem_filter.mpr ⟨mem_univ a, (mem_filter.mp ha).2.trans hij⟩

/-- Galois connection between prefix sums and the rank sequence:
`blPrefixSum e a ≤ j ↔ a.val < blRank e j`. -/
theorem blPrefixSum_le_iff_lt_blRank {m : ℕ} (e : Fin m →₀ ℕ) (a : Fin m) (j : ℕ) :
    blPrefixSum e a ≤ j ↔ a.val < blRank e j :=
  fin_antitone_filter_iff (fun hle h ↦ (monotone_blPrefixSum e hle).trans h) a

/-- `blRank e j = m` if and only if `e.degree ≤ j`. -/
@[simp]
theorem blRank_eq_m_iff {m : ℕ} (e : Fin m →₀ ℕ) (j : ℕ) :
    blRank e j = m ↔ e.degree ≤ j := by
  cases m with
  | zero =>
    have h0 : e = 0 := by ext a; exact a.elim0
    simp [blRank, h0]
  | succ r =>
    have hle := blRank_le e j
    rw [← blPrefixSum_last e, blPrefixSum_le_iff_lt_blRank, Fin.val_last]; omega

/-- `blRank e j < m` if and only if `j < e.degree`. -/
@[simp]
theorem blRank_lt_m_iff {m : ℕ} (e : Fin m →₀ ℕ) (j : ℕ) :
    blRank e j < m ↔ j < e.degree := by
  have := blRank_le e j; have := blRank_eq_m_iff e j; omega

/-- Exponent vector reconstructed from a rank sequence `q : Fin k → ℕ` by counting occurrences of
each coordinate `a : Fin m`. -/
noncomputable def blRankToExp {m k : ℕ} (q : Fin k → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun a : Fin m ↦
    (Finset.univ.filter fun j : Fin k ↦ q j = a.val).card

/-- Coordinate evaluation of `PaperLib.SimplePolytope.blRankToExp`. -/
@[simp]
theorem blRankToExp_apply {m k : ℕ} (q : Fin k → ℕ) (a : Fin m) :
    blRankToExp q a = (Finset.univ.filter fun j : Fin k ↦ q j = a.val).card := by
  simp [blRankToExp]

private lemma blPrefixSum_rankToExp {m k : ℕ} (q : Fin k → ℕ) (a : Fin m) :
    blPrefixSum (blRankToExp q) a =
      (Finset.univ.filter fun j : Fin k ↦ q j ≤ a.val).card := by
  rw [blPrefixSum]; simp_rw [blRankToExp_apply]; rw [← Finset.card_biUnion]
  · congr 1; ext j; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨b, hba, hqb⟩ ↦ hqb ▸ hba, fun hqa ↦ ⟨⟨q j, lt_of_le_of_lt hqa a.isLt⟩, hqa, rfl⟩⟩
  · intro b₁ _ b₂ _ hne _ hs₁ hs₂ j hj
    exact False.elim
      (hne (Fin.ext ((mem_filter.mp (hs₁ hj)).2.symm.trans (mem_filter.mp (hs₂ hj)).2)))

/-- The degree of `blRankToExp q` equals the number of indices `j : Fin k` with `q j < m`. -/
theorem degree_blRankToExp {m k : ℕ} (q : Fin k → ℕ) :
    (blRankToExp (m := m) q).degree =
      (Finset.univ.filter fun j : Fin k ↦ q j < m).card := by
  rw [degree_eq_sum_univ]; simp_rw [blRankToExp_apply]; rw [← Finset.card_biUnion]
  · congr 1; ext j; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨a, hqa⟩ ↦ hqa ▸ a.isLt, fun hqm ↦ ⟨⟨q j, hqm⟩, rfl⟩⟩
  · intro b₁ _ b₂ _ hne _ hs₁ hs₂ j hj
    exact False.elim
      (hne (Fin.ext ((mem_filter.mp (hs₁ hj)).2.symm.trans (mem_filter.mp (hs₂ hj)).2)))

/-- The degree of `blRankToExp q` is at most `k`. -/
theorem degree_blRankToExp_le {m k : ℕ} (q : Fin k → ℕ) :
    (blRankToExp (m := m) q).degree ≤ k := by
  rw [degree_blRankToExp]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- Taking `blRank` of `blRankToExp q` recovers `q` for any monotone `q ≤ m`. -/
theorem blRank_blRankToExp {m k : ℕ} {q : Fin k → ℕ}
    (hq_mono : Monotone q) (hq_le : ∀ j : Fin k, q j ≤ m) (j : Fin k) :
    blRank (blRankToExp (m := m) q) j.val = q j := by
  have hiff : ∀ a : Fin m,
      a.val < blRank (blRankToExp (m := m) q) j.val ↔ a.val < q j := fun a ↦ by
    rw [← blPrefixSum_le_iff_lt_blRank, blPrefixSum_rankToExp]
    have h := (fin_antitone_filter_iff (P := fun r : Fin k ↦ q r ≤ a.val)
      (fun hle h' ↦ (hq_mono hle).trans h') j).symm
    omega
  have h1 := blRank_le (blRankToExp (m := m) q) j.val; have h2 := hq_le j
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl _
      ((hiff ⟨blRank (blRankToExp (m := m) q) j.val, lt_of_lt_of_le hlt h2⟩).mpr hlt)
  · exact lt_irrefl _ ((hiff ⟨q j, lt_of_lt_of_le hgt h1⟩).mp hgt)

/-- Applying `blRankToExp` to the rank sequence of `e` recovers `e` whenever `e.degree ≤ k`. -/
theorem blRankToExp_blRank {m k : ℕ} {e : Fin m →₀ ℕ} (he : e.degree ≤ k) :
    blRankToExp (fun j : Fin k ↦ blRank e j.val) = e := by
  ext a; rw [blRankToExp_apply]
  let lo := ∑ b ∈ Finset.univ.filter (· < a), e b
  let hi := blPrefixSum e a
  have hhi_eq : hi = lo + e a := by
    have hpart : Finset.univ.filter (· ≤ a) = insert a (Finset.univ.filter (· < a)) := by
      ext b; simp [le_iff_eq_or_lt]
    rw [show hi = ∑ b ∈ Finset.univ.filter (· ≤ a), e b from rfl, hpart,
      Finset.sum_insert (by simp), add_comm]
  have hhi_le : hi ≤ k := (blPrefixSum_le_degree e a).trans he
  have hlo_iff : ∀ j : ℕ, lo ≤ j ↔ a.val ≤ blRank e j := fun j ↦ by
    cases ha0 : a.val with
    | zero =>
      have : lo = 0 := Finset.sum_eq_zero fun b hb ↦ by have := (mem_filter.mp hb).2; omega
      simp [this]
    | succ a' =>
      let prev : Fin m := ⟨a', by omega⟩
      have hfilt : Finset.univ.filter (· < a) = Finset.univ.filter (· ≤ prev) := by
        ext b; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, prev]; omega
      rw [show lo = blPrefixSum e prev by simp [lo, blPrefixSum, hfilt],
        blPrefixSum_le_iff_lt_blRank]; simp only [prev]; omega
  have hhi_iff : ∀ j : ℕ, j < hi ↔ blRank e j ≤ a.val := fun j ↦ by
    have := blPrefixSum_le_iff_lt_blRank e a j; omega
  have hmap : (Finset.univ.filter fun j : Fin k ↦ blRank e j.val = a.val).map
      ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico lo hi := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_Ico]
    refine ⟨fun ⟨j, hj, h⟩ ↦ h ▸ ⟨(hlo_iff j.val).mpr hj.ge, (hhi_iff j.val).mpr hj.le⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, lt_of_lt_of_le hx2 hhi_le⟩, ?_, rfl⟩⟩
    dsimp only
    have := (hlo_iff x).mp hx1; have := (hhi_iff x).mp hx2; omega
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Nat.card_Ico, hhi_eq]; omega

/-- Left vertex index `p_j(e) = q_j(e) + 2 j + (d % 2)` of the `j`-th consecutive pair in the
Billera--Lee facet associated to `e : Fin m →₀ ℕ`. -/
def blPairLeft (d m : ℕ) (e : Fin m →₀ ℕ) (j : ℕ) : ℕ :=
  blRank e j + 2 * j + d % 2

/-- Arithmetic formula for `PaperLib.SimplePolytope.blPairLeft`. -/
theorem blPairLeft_eq (d m : ℕ) (e : Fin m →₀ ℕ) (j : ℕ) :
    blPairLeft d m e j = blRank e j + 2 * j + d % 2 := by
  rfl

/-- The right endpoint index `blPairLeft d m e j + 1` is strictly less than `m + d`. -/
theorem blPairLeft_succ_lt (d m : ℕ) (e : Fin m →₀ ℕ) (j : Fin (d / 2)) :
    blPairLeft d m e j.val + 1 < m + d := by
  have := blRank_le e j.val; have := j.isLt; rw [blPairLeft_eq]; omega

private def blPair (d m : ℕ) (e : Fin m →₀ ℕ) (j : Fin (d / 2)) : Finset (Fin (m + d + 1)) :=
  {⟨blPairLeft d m e j.val,
      Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_of_lt (blPairLeft_succ_lt d m e j))⟩,
   ⟨blPairLeft d m e j.val + 1,
      Nat.lt_succ_of_lt (blPairLeft_succ_lt d m e j)⟩}

private lemma card_blPair (d m : ℕ) (e : Fin m →₀ ℕ) (j : Fin (d / 2)) :
    (blPair d m e j).card = 2 := by
  refine Finset.card_pair fun h ↦ ?_
  have := congrArg Fin.val h; dsimp at this; omega

private lemma pairwiseDisjoint_blPair (d m : ℕ) (e : Fin m →₀ ℕ) (J : Finset (Fin (d / 2))) :
    (J : Set (Fin (d / 2))).PairwiseDisjoint (blPair d m e) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [blPair, mem_insert, mem_singleton, Fin.ext_iff, blPairLeft_eq] at hx₁ hx₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := monotone_blRank e hlt.le; omega
  · have := monotone_blRank e hgt.le; omega

/-- The Billera--Lee `(d + 1)`-element facet subset of `Fin (m + d + 1)` attached to an exponent
vector `e : Fin m →₀ ℕ`: `d / 2` disjoint consecutive pairs `{p_j(e), p_j(e) + 1}` together with
`Fin.last (m + d)` (and `0` when `d` is odd). -/
def blFacet (d m : ℕ) (e : Fin m →₀ ℕ) : Finset (Fin (m + d + 1)) :=
  (Finset.univ.biUnion (blPair d m e)) ∪
    ({Fin.last (m + d)} ∪ if d % 2 = 1 then {0} else ∅)

/-- Membership characterization for `PaperLib.SimplePolytope.blFacet`. -/
theorem mem_blFacet_iff {d m : ℕ} {e : Fin m →₀ ℕ} {x : Fin (m + d + 1)} :
    x ∈ blFacet d m e ↔
      (∃ j : Fin (d / 2), x.val = blPairLeft d m e j.val ∨
        x.val = blPairLeft d m e j.val + 1) ∨
      x.val = m + d ∨ (d % 2 = 1 ∧ x.val = 0) := by
  simp only [blFacet, blPair, mem_union, mem_biUnion, mem_univ, true_and,
    mem_insert, mem_singleton, Fin.ext_iff, Fin.val_last]
  split_ifs with hodd <;> simp [hodd]

/-- Every Billera--Lee facet has cardinality `d + 1`. -/
@[simp]
theorem card_blFacet (d m : ℕ) (e : Fin m →₀ ℕ) :
    (blFacet d m e).card = d + 1 := by
  let P := Finset.univ.biUnion (blPair d m e)
  let B : Finset (Fin (m + d + 1)) := {Fin.last (m + d)} ∪ if d % 2 = 1 then {0} else ∅
  change (P ∪ B).card = d + 1
  have hdisjPB : Disjoint P B := by
    rw [Finset.disjoint_left]; intro x hxP hxB
    simp only [P, blPair, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton,
      Fin.ext_iff] at hxP
    obtain ⟨j, hxj⟩ := hxP
    have hlt := blPairLeft_succ_lt d m e j
    simp only [B, mem_union, mem_singleton] at hxB
    rcases hxB with rfl | hx0
    · simp only [Fin.val_last] at hxj; omega
    · split_ifs at hx0 with hodd
      · rw [mem_singleton.mp hx0] at hxj; simp only [Fin.val_zero, blPairLeft_eq] at hxj; omega
      · exact absurd hx0 (notMem_empty _)
  have hcardP : P.card = 2 * (d / 2) := by
    rw [Finset.card_biUnion (pairwiseDisjoint_blPair d m e Finset.univ)]
    simp [card_blPair, mul_comm]
  have hcardB : B.card = 1 + d % 2 := by
    dsimp only [B]; split_ifs with hodd
    · rw [Finset.card_union_of_disjoint]
      · simp [hodd]
      · rw [Finset.disjoint_singleton]; intro h
        have := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at this; omega
    · have : d % 2 = 0 := by omega
      simp [this]
  rw [Finset.card_union_of_disjoint hdisjPB, hcardP, hcardB]; omega

/-- Every Billera--Lee facet satisfies Gale's evenness condition. -/
theorem isGaleEvenSubset_blFacet (d m : ℕ) (e : Fin m →₀ ℕ) :
    IsGaleEvenSubset (blFacet d m e) := by
  rw [isGaleEvenSubset_iff]; intro u hu v hv huv; rw [mem_compl] at hu hv
  let J : Finset (Fin (d / 2)) :=
    Finset.univ.filter fun j ↦ u.val < blPairLeft d m e j.val ∧
      blPairLeft d m e j.val + 1 < v.val
  have hpart : (blFacet d m e).filter (fun k ↦ u < k ∧ k < v) =
      J.biUnion (blPair d m e) := by
    ext x
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, blPair, mem_insert,
      mem_singleton, Fin.ext_iff, Fin.lt_def, J]
    constructor
    · rintro ⟨hxF, hux, hxv⟩
      rcases mem_blFacet_iff.mp hxF with ⟨j, hxj⟩ | hlast | ⟨_, hx0⟩
      · refine ⟨j, ⟨?_, ?_⟩, hxj⟩
        · by_contra hle
          exact hu (mem_blFacet_iff.mpr (Or.inl ⟨j, Or.inl (by omega)⟩))
        · by_contra hle
          exact hv (mem_blFacet_iff.mpr (Or.inl ⟨j, Or.inr (by omega)⟩))
      · have := v.isLt; omega
      · omega
    · rintro ⟨j, ⟨huj, hjv⟩, hxj⟩
      exact ⟨mem_blFacet_iff.mpr (Or.inl ⟨j, hxj⟩), by omega, by omega⟩
  rw [hpart, Finset.card_biUnion (pairwiseDisjoint_blPair d m e J)]
  simp only [card_blPair, Finset.sum_const, smul_eq_mul]
  exact ⟨J.card, by ring⟩

private lemma blRank_bounds_of_right_endpoints_mem {d m : ℕ} {e₁ e₂ : Fin m →₀ ℕ}
    (hmem : ∀ j : Fin (d / 2),
      (⟨blPairLeft d m e₁ j.val + 1,
        Nat.lt_succ_of_lt (blPairLeft_succ_lt d m e₁ j)⟩ : Fin (m + d + 1)) ∈ blFacet d m e₂) :
    ∀ j : Fin (d / 2),
      blRank e₁ j.val ≤ blRank e₂ j.val ∧ blRank e₂ j.val ≤ blRank e₁ j.val + 1 := by
  have hupper : ∀ j : Fin (d / 2), blRank e₂ j.val ≤ blRank e₁ j.val + 1 := by
    by_contra hall; push Not at hall
    let S := Finset.univ.filter fun j : Fin (d / 2) ↦ blRank e₁ j.val + 2 ≤ blRank e₂ j.val
    have hSne : S.Nonempty := let ⟨j, hj⟩ := hall; ⟨j, mem_filter.mpr ⟨mem_univ j, by omega⟩⟩
    let j := S.min' hSne
    have hj_bad : blRank e₁ j.val + 2 ≤ blRank e₂ j.val := (mem_filter.mp (min'_mem S hSne)).2
    have hmin : ∀ r : Fin (d / 2), r < j → blRank e₂ r.val ≤ blRank e₁ r.val + 1 := fun r hr ↦ by
      by_contra h
      exact (not_lt.mpr (min'_le S r (mem_filter.mpr ⟨mem_univ r, by omega⟩))) hr
    have hlt := blPairLeft_succ_lt d m e₁ j
    rcases mem_blFacet_iff.mp (hmem j) with ⟨r, hr⟩ | hlast | ⟨_, h0⟩
    · rcases le_or_gt j r with hjr | hrj
      · have := monotone_blRank e₂ (Fin.le_def.mp hjr)
        have : j.val ≤ r.val := hjr; simp only [blPairLeft_eq] at hr; omega
      · have := hmin r hrj; have := monotone_blRank e₁ (Fin.le_def.mp hrj.le)
        have : r.val < j.val := hrj; simp only [blPairLeft_eq] at hr; omega
    · dsimp at hlast; omega
    · dsimp [blPairLeft_eq] at h0; omega
  have hlower : ∀ j : Fin (d / 2), blRank e₁ j.val ≤ blRank e₂ j.val := by
    by_contra hall; push Not at hall
    let S := Finset.univ.filter fun j : Fin (d / 2) ↦ blRank e₂ j.val < blRank e₁ j.val
    have hSne : S.Nonempty := let ⟨j, hj⟩ := hall; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    let j := S.max' hSne
    have hj_bad : blRank e₂ j.val < blRank e₁ j.val := (mem_filter.mp (max'_mem S hSne)).2
    have hmax : ∀ r : Fin (d / 2), j < r → blRank e₁ r.val ≤ blRank e₂ r.val := fun r hr ↦ by
      by_contra h
      exact (not_lt.mpr (le_max' S r (mem_filter.mpr ⟨mem_univ r, by omega⟩))) hr
    have hlt := blPairLeft_succ_lt d m e₁ j
    rcases mem_blFacet_iff.mp (hmem j) with ⟨r, hr⟩ | hlast | ⟨_, h0⟩
    · rcases le_or_gt r j with hrj | hjr
      · have := monotone_blRank e₂ (Fin.le_def.mp hrj)
        have : r.val ≤ j.val := hrj; simp only [blPairLeft_eq] at hr; omega
      · have := hmax r hjr; have := monotone_blRank e₁ (Fin.le_def.mp hjr.le)
        have : j.val < r.val := hjr; simp only [blPairLeft_eq] at hr; omega
    · dsimp at hlast; omega
    · dsimp [blPairLeft_eq] at h0; omega
  exact fun j ↦ ⟨hlower j, hupper j⟩

/-- `blFacet d m` is injective on exponent vectors of degree at most `d / 2`. -/
theorem blFacet_injOn (d m : ℕ) :
    Set.InjOn (blFacet d m) {e : Fin m →₀ ℕ | e.degree ≤ d / 2} := by
  intro e₁ he₁ e₂ he₂ heq
  have h12 := blRank_bounds_of_right_endpoints_mem (d := d) (m := m) (e₁ := e₁) (e₂ := e₂)
    fun j ↦ heq ▸ mem_blFacet_iff.mpr (Or.inl ⟨j, Or.inr rfl⟩)
  have h21 := blRank_bounds_of_right_endpoints_mem (d := d) (m := m) (e₁ := e₂) (e₂ := e₁)
    fun j ↦ heq.symm ▸ mem_blFacet_iff.mpr (Or.inl ⟨j, Or.inr rfl⟩)
  have hr : (fun j : Fin (d / 2) ↦ blRank e₁ j.val) =
      (fun j : Fin (d / 2) ↦ blRank e₂ j.val) :=
    funext fun j ↦ le_antisymm (h12 j).1 (h21 j).1
  rw [← blRankToExp_blRank (k := d / 2) he₁, ← blRankToExp_blRank (k := d / 2) he₂, hr]

end GaleEmbedding

/-! ### 3. Billera--Lee shelling order and restriction faces -/

section Shelling

/-- The Billera--Lee strict shelling order on exponent vectors: ordered first by total degree,
then by `toLex`. -/
def blLt {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) : Prop :=
  e₁.degree < e₂.degree ∨ (e₁.degree = e₂.degree ∧ toLex e₁ < toLex e₂)

/-- `blLt` is irreflexive. -/
theorem blLt_irrefl {m : ℕ} (e : Fin m →₀ ℕ) : ¬ blLt e e := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- `blLt` is transitive. -/
theorem blLt_trans {m : ℕ} {e₁ e₂ e₃ : Fin m →₀ ℕ}
    (h12 : blLt e₁ e₂) (h23 : blLt e₂ e₃) : blLt e₁ e₃ := by
  rcases h12 with h1 | ⟨hd1, hl1⟩ <;> rcases h23 with h2 | ⟨hd2, hl2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (hd2 ▸ h1)
  · exact Or.inl (hd1.symm ▸ h2)
  · exact Or.inr ⟨hd1.trans hd2, hl1.trans hl2⟩

/-- `blLt` is trichotomous (total strict order). -/
theorem blLt_trichotomous {m : ℕ} (e₁ e₂ : Fin m →₀ ℕ) :
    blLt e₁ e₂ ∨ e₁ = e₂ ∨ blLt e₂ e₁ := by
  rcases lt_trichotomy e₁.degree e₂.degree with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (toLex e₁) (toLex e₂) with hl | hl | hl
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inl (toLex.injective hl))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hl⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The shelling restriction face `R(e) ⊆ blFacet d m e`: the left endpoints `p_j(e)` of all pairs
with `j < e.degree` (equivalently `blRank e j < m`). -/
def blRestriction (d m : ℕ) (e : Fin m →₀ ℕ) : Finset (Fin (m + d + 1)) :=
  (Finset.univ.filter fun j : Fin (d / 2) ↦ j.val < e.degree).image fun j ↦
    ⟨blPairLeft d m e j.val,
      Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_of_lt (blPairLeft_succ_lt d m e j))⟩

/-- Membership characterization for `PaperLib.SimplePolytope.blRestriction`. -/
theorem mem_blRestriction_iff {d m : ℕ} {e : Fin m →₀ ℕ} {x : Fin (m + d + 1)} :
    x ∈ blRestriction d m e ↔
      ∃ j : Fin (d / 2), j.val < e.degree ∧ x.val = blPairLeft d m e j.val := by
  simp only [blRestriction, mem_image, mem_filter, mem_univ, true_and, Fin.ext_iff]
  exact ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨j, hj, hxj.symm⟩, fun ⟨j, hj, hxj⟩ ↦ ⟨j, hj, hxj.symm⟩⟩

/-- `blRestriction d m e` is a subset of `blFacet d m e`. -/
theorem blRestriction_subset_facet (d m : ℕ) (e : Fin m →₀ ℕ) :
    blRestriction d m e ⊆ blFacet d m e := fun _ hx ↦
  let ⟨j, _, hxj⟩ := mem_blRestriction_iff.mp hx
  mem_blFacet_iff.mpr (Or.inl ⟨j, Or.inl hxj⟩)

/-- For `e.degree ≤ d / 2`, the restriction face `blRestriction d m e` has cardinality
`e.degree`. -/
theorem card_blRestriction {d m : ℕ} {e : Fin m →₀ ℕ} (he : e.degree ≤ d / 2) :
    (blRestriction d m e).card = e.degree := by
  rw [blRestriction, Finset.card_image_of_injective, card_fin_lt he]
  intro j₁ j₂ h
  have hv := congrArg Fin.val h; dsimp only at hv
  rw [blPairLeft_eq, blPairLeft_eq] at hv
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · have := monotone_blRank e (Fin.le_def.mp hlt.le); have : j₁.val < j₂.val := hlt; omega
  · exact heq
  · have := monotone_blRank e (Fin.le_def.mp hgt.le); have : j₂.val < j₁.val := hgt; omega

private lemma exists_rank_lt_of_blLt {m k : ℕ} {e₁ e₂ : Fin m →₀ ℕ}
    (he₂ : e₂.degree ≤ k) (hlt : blLt e₁ e₂) :
    ∃ j : Fin k, blRank e₂ j.val < blRank e₁ j.val := by
  rcases hlt with hdeg | ⟨hdeg, hlex⟩
  · refine ⟨⟨e₁.degree, lt_of_lt_of_le hdeg he₂⟩, ?_⟩
    dsimp only
    have h1 := (blRank_eq_m_iff e₁ e₁.degree).mpr le_rfl
    have h2 := (blRank_lt_m_iff e₂ e₁.degree).mpr hdeg; omega
  · rw [Finsupp.Lex.lt_iff] at hlex; obtain ⟨a, ha_eq, ha_lt⟩ := hlex
    simp only [ofLex_toLex] at ha_eq ha_lt
    let c_prev := ∑ b ∈ Finset.univ.filter (· < a), e₁ b
    have hprev_eq : ∑ b ∈ Finset.univ.filter (· < a), e₂ b = c_prev :=
      Finset.sum_congr rfl fun b hb ↦ (ha_eq b (mem_filter.mp hb).2).symm
    have hpart : Finset.univ.filter (· ≤ a) = insert a (Finset.univ.filter (· < a)) := by
      ext b; simp [le_iff_eq_or_lt]
    have hexp₁ : blPrefixSum e₁ a = c_prev + e₁ a := by
      rw [blPrefixSum_eq, hpart, Finset.sum_insert (by simp), add_comm]
    have hexp₂ : blPrefixSum e₂ a = c_prev + e₂ a := by
      rw [blPrefixSum_eq, hpart, Finset.sum_insert (by simp), hprev_eq, add_comm]
    let jval := c_prev + e₁ a
    have hj_lt : jval < k :=
      lt_of_lt_of_le (by omega : jval < blPrefixSum e₂ a)
        ((blPrefixSum_le_degree e₂ a).trans he₂)
    refine ⟨⟨jval, hj_lt⟩, ?_⟩
    dsimp only
    have h1 := (blPrefixSum_le_iff_lt_blRank e₁ a jval).mp (by omega)
    have h2 : ¬(a.val < blRank e₂ jval) := by
      rw [← blPrefixSum_le_iff_lt_blRank]; omega
    omega

/-- **Billera--Lee shelling intersection property**: for any earlier exponent vector `e' ≺ e`
with `e.degree ≤ d / 2`, some restriction vertex `v ∈ blRestriction d m e` lies outside
`blFacet d m e'`. -/
theorem bl_shelling_inter {d m : ℕ} {e' e : Fin m →₀ ℕ}
    (he : e.degree ≤ d / 2) (hlt : blLt e' e) :
    ∃ v ∈ blRestriction d m e, v ∉ blFacet d m e' := by
  obtain ⟨j₀, hj₀⟩ := exists_rank_lt_of_blLt he hlt
  let S := Finset.univ.filter fun j : Fin (d / 2) ↦ blRank e j.val < blRank e' j.val
  have hSne : S.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ j₀, hj₀⟩⟩
  let j := S.min' hSne
  have hj_lt : blRank e j.val < blRank e' j.val := (mem_filter.mp (min'_mem S hSne)).2
  have hmin : ∀ r : Fin (d / 2), r < j → blRank e' r.val ≤ blRank e r.val := fun r hr ↦ by
    by_contra h; exact (not_lt.mpr (min'_le S r (mem_filter.mpr ⟨mem_univ r, by omega⟩))) hr
  have hje := (blRank_lt_m_iff e j.val).mp (lt_of_lt_of_le hj_lt (blRank_le e' j.val))
  let v : Fin (m + d + 1) :=
    ⟨blPairLeft d m e j.val,
      Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_of_lt (blPairLeft_succ_lt d m e j))⟩
  refine ⟨v, mem_blRestriction_iff.mpr ⟨j, hje, rfl⟩, fun hv ↦ ?_⟩
  have hlt_v := blPairLeft_succ_lt d m e j
  rcases mem_blFacet_iff.mp hv with ⟨r, hr⟩ | hlast | ⟨_, h0⟩
  · rcases le_or_gt j r with hjr | hrj
    · have := monotone_blRank e' (Fin.le_def.mp hjr)
      have : j.val ≤ r.val := hjr; simp only [v, blPairLeft_eq] at hr; omega
    · have := hmin r hrj; have := monotone_blRank e (Fin.le_def.mp hrj.le)
      have : r.val < j.val := hrj; simp only [v, blPairLeft_eq] at hr; omega
  · dsimp [v] at hlast; omega
  · dsimp [v] at h0; rw [blPairLeft_eq] at h0; omega

private lemma mem_orderIdeal_and_le_of_rank_le {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g)
    {e : Fin (g 1) →₀ ℕ} (he : e ∈ macaulayOrderIdeal k g)
    {q : Fin k → ℕ} (hq_mono : Monotone q) (hq_le : ∀ j : Fin k, q j ≤ g 1)
    (hge : ∀ j : Fin k, blRank e j.val ≤ q j) :
    blRankToExp q ∈ macaulayOrderIdeal k g ∧
      (blRankToExp q = e ∨ blLt (blRankToExp q) e) := by
  let m := g 1
  let e' : Fin m →₀ ℕ := blRankToExp (m := m) q
  have he_deg := degree_le_of_mem_macaulayOrderIdeal hg he
  have he'_deg : e'.degree ≤ k := degree_blRankToExp_le q
  have hdeg_le : e'.degree ≤ e.degree := by
    rw [degree_blRankToExp]
    have hsub : Finset.univ.filter (fun j : Fin k ↦ q j < m) ⊆
        Finset.univ.filter (fun j : Fin k ↦ j.val < e.degree) := fun j hj ↦
      mem_filter.mpr ⟨mem_univ j,
        (blRank_lt_m_iff e j.val).mp (lt_of_le_of_lt (hge j) (mem_filter.mp hj).2)⟩
    exact (Finset.card_le_card hsub).trans (card_fin_lt he_deg).le
  let q_cut : Fin k → ℕ := fun j ↦ if j.val < e'.degree then blRank e j.val else m
  let e_cut : Fin m →₀ ℕ := blRankToExp (m := m) q_cut
  have hq_cut_mono : Monotone q_cut := fun j₁ j₂ h12 ↦ by
    dsimp only [q_cut]; split_ifs with h1 h2
    · exact monotone_blRank e (Fin.le_def.mp h12)
    · exact blRank_le e j₁.val
    · have : j₁.val ≤ j₂.val := h12; omega
    · exact le_rfl
  have hq_cut_le : ∀ j : Fin k, q_cut j ≤ m := fun j ↦ by
    dsimp only [q_cut]; split_ifs
    · exact blRank_le e j.val
    · exact le_rfl
  have he_cut_le : e_cut ≤ e := fun a ↦ by
    conv_rhs => rw [← blRankToExp_blRank (k := k) he_deg]
    rw [blRankToExp_apply, blRankToExp_apply]
    refine Finset.card_le_card fun j hj ↦ ?_
    have hqeq := (mem_filter.mp hj).2; dsimp only [q_cut] at hqeq
    split_ifs at hqeq
    · exact mem_filter.mpr ⟨mem_univ j, hqeq⟩
    · exact absurd hqeq (ne_of_gt a.isLt)
  have he_cut_mem := macaulayOrderIdeal_of_le hg he_cut_le he
  have he_cut_deg : e_cut.degree = e'.degree := by
    rw [degree_blRankToExp]
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ q_cut j < m) =
        Finset.univ.filter (fun j : Fin k ↦ j.val < e'.degree) := by
      ext j; simp only [mem_filter, mem_univ, true_and, q_cut]; split_ifs with hlt
      · simp only [hlt, iff_true]
        exact (blRank_lt_m_iff e j.val).mpr (lt_of_lt_of_le hlt hdeg_le)
      · simp [hlt]
    rw [hfilt, card_fin_lt he'_deg]
  have hlex_cut : toLex e' ≤ toLex e_cut := by
    by_contra hgt
    obtain ⟨j, hj⟩ := exists_rank_lt_of_blLt (k := k) he'_deg
      (Or.inr ⟨he_cut_deg, not_le.mp hgt⟩)
    rw [blRank_blRankToExp hq_mono hq_le j, blRank_blRankToExp hq_cut_mono hq_cut_le j] at hj
    dsimp only [q_cut] at hj; split_ifs at hj with hlt
    · exact not_lt.mpr (hge j) hj
    · have hqm : q j = m := by
        rw [← blRank_blRankToExp (m := m) hq_mono hq_le j]
        exact (blRank_eq_m_iff e' j.val).mpr (not_lt.mp hlt)
      omega
  refine ⟨macaulayOrderIdeal_lex_downward hg he_cut_deg.symm he_cut_mem hlex_cut, ?_⟩
  rcases eq_or_lt_of_le hdeg_le with hd_eq | hd_lt
  · have hcut_eq : e_cut = e := by
      conv_rhs => rw [← blRankToExp_blRank (k := k) he_deg]
      dsimp only [e_cut]; congr 1; funext j
      dsimp only [q_cut]; split_ifs
      · rfl
      · exact ((blRank_eq_m_iff e j.val).mpr (by omega)).symm
    rw [hcut_eq] at hlex_cut
    rcases eq_or_lt_of_le hlex_cut with hl | hl
    · exact Or.inl (toLex.injective hl)
    · exact Or.inr (Or.inr ⟨hd_eq, hl⟩)
  · exact Or.inr (Or.inl hd_lt)

private lemma shift_right_run {d m : ℕ} {e : Fin m →₀ ℕ}
    (j : Fin (d / 2)) (hj : blRank e j.val < m) :
    ∃ q' : Fin (d / 2) → ℕ,
      Monotone q' ∧ (∀ r, q' r ≤ m) ∧
      (∀ r, blRank e r.val ≤ q' r ∧ q' r ≤ blRank e r.val + 1) ∧
      q' j = blRank e j.val + 1 ∧
      blFacet d m e \
        {⟨blPairLeft d m e j.val,
          Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_succ_of_lt (blPairLeft_succ_lt d m e j))⟩} ⊆
        blFacet d m (blRankToExp q') := by
  let a := blRank e j.val
  let q' : Fin (d / 2) → ℕ := fun r ↦
    if j ≤ r ∧ blRank e r.val = a then a + 1 else blRank e r.val
  have hq'_mono : Monotone q' := fun r₁ r₂ h12 ↦ by
    dsimp only [q']; have := monotone_blRank e (Fin.le_def.mp h12)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have : blRank e r₂.val ≠ a := fun h ↦ h2 ⟨h1.1.trans h12, h⟩; omega
    · omega
    · exact this
  have hq'_le : ∀ r, q' r ≤ m := fun r ↦ by
    dsimp only [q']; split_ifs
    · omega
    · exact blRank_le e r.val
  refine ⟨q', hq'_mono, hq'_le, fun r ↦ by dsimp only [q']; split_ifs <;> omega,
    by simp [q', a], ?_⟩
  intro x hx; obtain ⟨hxF, hxne⟩ := mem_sdiff.mp hx; rw [mem_singleton] at hxne
  have hxne_val : x.val ≠ blPairLeft d m e j.val := fun hv ↦ hxne (Fin.ext hv)
  rcases mem_blFacet_iff.mp hxF with ⟨r, hxr⟩ | hlast | h0
  · refine mem_blFacet_iff.mpr (Or.inl ?_)
    have hrk := blRank_blRankToExp (m := m) hq'_mono hq'_le
    by_cases hcond : j ≤ r ∧ blRank e r.val = a
    · rcases hxr with hleft | hright
      · have hjr_lt : j < r := lt_of_le_of_ne hcond.1 fun h ↦ hxne_val (h ▸ hleft)
        let rprev : Fin (d / 2) := ⟨r.val - 1, by omega⟩
        have hrprev_ge : j ≤ rprev := by
          rw [Fin.le_def]; have : j.val < r.val := hjr_lt; dsimp [rprev]; omega
        have hrprev_eq : blRank e rprev.val = a := by
          have := monotone_blRank e (Fin.le_def.mp hrprev_ge)
          have := monotone_blRank e (show rprev.val ≤ r.val by dsimp [rprev]; omega); omega
        refine ⟨rprev, Or.inr ?_⟩
        rw [hleft, blPairLeft_eq, blPairLeft_eq, hrk rprev]
        simp only [q', hrprev_ge, hrprev_eq, and_self, ↓reduceIte, rprev]
        have : j.val < r.val := hjr_lt; omega
      · refine ⟨r, Or.inl ?_⟩
        rw [hright, blPairLeft_eq, blPairLeft_eq, hrk r]
        have ha : blRank e r.val = a := hcond.2
        simp only [q', hcond.1, ha, and_self, ↓reduceIte]; omega
    · refine ⟨r, ?_⟩
      rwa [blPairLeft_eq, hrk r, show q' r = blRank e r.val by simp [q', hcond], ← blPairLeft_eq]
  · exact mem_blFacet_iff.mpr (Or.inr (Or.inl hlast))
  · exact mem_blFacet_iff.mpr (Or.inr (Or.inr h0))

/-- **Billera--Lee shelling ridge property**: for every `e ∈ macaulayOrderIdeal (d / 2) g` and
every restriction vertex `v ∈ blRestriction d (g 1) e`, there exists an earlier
`e' ∈ macaulayOrderIdeal (d / 2) g` (`blLt e' e`) whose facet contains `blFacet d (g 1) e \ {v}`. -/
theorem bl_shelling_ridge {d : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq (d / 2) g)
    {e : Fin (g 1) →₀ ℕ} (he : e ∈ macaulayOrderIdeal (d / 2) g)
    {v : Fin (g 1 + d + 1)} (hv : v ∈ blRestriction d (g 1) e) :
    ∃ e' ∈ macaulayOrderIdeal (d / 2) g, blLt e' e ∧
      blFacet d (g 1) e \ {v} ⊆ blFacet d (g 1) e' := by
  obtain ⟨j, hje, hv_val⟩ := mem_blRestriction_iff.mp hv
  obtain ⟨q', hq'_mono, hq'_le, hq'_bds, hq'_j, hsub⟩ :=
    shift_right_run j ((blRank_lt_m_iff e j.val).mpr hje)
  obtain ⟨he'_mem, he'_ord⟩ := mem_orderIdeal_and_le_of_rank_le hg he hq'_mono hq'_le
    (fun r ↦ (hq'_bds r).1)
  have hne : blRankToExp q' ≠ e := fun h ↦ by
    have := blRank_blRankToExp (m := g 1) hq'_mono hq'_le j
    rw [h] at this; omega
  have hv_eq : v = ⟨blPairLeft d (g 1) e j.val,
      Nat.lt_trans (Nat.lt_succ_self _)
        (Nat.lt_succ_of_lt (blPairLeft_succ_lt d (g 1) e j))⟩ :=
    Fin.ext hv_val
  exact ⟨blRankToExp q', he'_mem, he'_ord.resolve_left hne, hv_eq.symm ▸ hsub⟩

/-- Specialization of `bl_shelling_ridge` to even dimension `2 * k`. -/
theorem bl_shelling_ridge_even {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g)
    {e : Fin (g 1) →₀ ℕ} (he : e ∈ macaulayOrderIdeal k g)
    {v : Fin (g 1 + 2 * k + 1)} (hv : v ∈ blRestriction (2 * k) (g 1) e) :
    ∃ e' ∈ macaulayOrderIdeal k g, blLt e' e ∧
      blFacet (2 * k) (g 1) e \ {v} ⊆ blFacet (2 * k) (g 1) e' := by
  have hk : (2 * k) / 2 = k := by omega
  have hg' : IsMacaulaySeq ((2 * k) / 2) g := hk.symm ▸ hg
  have he' : e ∈ macaulayOrderIdeal ((2 * k) / 2) g := hk.symm ▸ he
  have hres := bl_shelling_ridge (d := 2 * k) hg' he' hv
  rwa [hk] at hres

end Shelling

end PaperLib.SimplePolytope
