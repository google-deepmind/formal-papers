module

public import PaperLib.Combinatorics.Hypergraph.TuranDensity

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Frankl–Rödl Sparse Alteration, Turán Density Spectra, and Complete Multipartite Subhypergraphs

Probabilistic deletion construction of locally sparse `r`-uniform hypergraphs, Turán density
spectra across bounded, finite, and arbitrary forbidden families, and Erdős's complete multipartite
extremal theorem with linear-order part separation over `TauCeti.UniformHypergraph`.

## Main declarations

- `TauCeti.UniformHypergraph.IsLocallySparse`, `IsLocallySparse.mono_edges`,
  `IsLocallySparse.of_isEmbed`, `exists_locallySparse_edges_ge`
- `TauCeti.UniformHypergraph.turanSpectrumBounded`, `mem_turanSpectrumBounded_iff_finite_ncard`,
  `turanSpectrumFin`, `mem_turanSpectrumFin_iff_finite`, `turanSpectrumFin_eq_iUnion`,
  `turanSpectrumInf`, `turanSpectrumBounded_mono`, `turanSpectrumBounded_subset_turanSpectrumFin`,
  `turanSpectrumFin_subset_turanSpectrumInf`, `turanSpectrumInf_subset_Icc`,
  `singleTuranDensity_mem_turanSpectrumBounded_one`, `zero_mem_turanSpectrumBounded_one`,
  `one_mem_turanSpectrumBounded`
- `TauCeti.UniformHypergraph.HasCompleteMultipartite`, `HasCompleteMultipartite.of_iso`,
  `exists_hasCompleteMultipartite_of_edges_ge`, `exists_order_separated_subsets`
- `TauCeti.UniformHypergraph.twoEdgesFin4`,
  `exists_nontrivial_sparseAlteration_and_multipartite_witnesses`

## References

* Zilong Yan, Yuejian Peng, *Non-jumping Tur\'an densities of hypergraphs*, arXiv:2112.14943
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace TauCeti.UniformHypergraph

/-! ### Frankl–Rödl sparse probabilistic alteration -/

section SparseAlteration

/-- An `r`-uniform hypergraph `A` on `V` is **`s`-locally sparse** if every vertex subset
`V₀ : Finset V` with `r ≤ #V₀ ≤ s` induces at most `#V₀ - r + 1` hyperedges in `A`. -/
def IsLocallySparse {r : ℕ} {V : Type*} [DecidableEq V] (s : ℕ)
    (A : UniformHypergraph r V) : Prop :=
  ∀ V₀ : Finset V, r ≤ #V₀ → #V₀ ≤ s → #(A.induce V₀).edges ≤ #V₀ - r + 1

lemma isLocallySparse_def {r : ℕ} {V : Type*} [DecidableEq V] (s : ℕ)
    (A : UniformHypergraph r V) : A.IsLocallySparse s =
      ∀ V₀ : Finset V, r ≤ #V₀ → #V₀ ≤ s → #(A.induce V₀).edges ≤ #V₀ - r + 1 := by rfl

@[simp, grind =] lemma isLocallySparse_iff {r : ℕ} {V : Type*} [DecidableEq V] {s : ℕ}
    {A : UniformHypergraph r V} : A.IsLocallySparse s ↔
      ∀ V₀ : Finset V, r ≤ #V₀ → #V₀ ≤ s → #(A.induce V₀).edges ≤ #V₀ - r + 1 := Iff.rfl

/-- Passing to a subhypergraph preserves `s`-local sparsity. -/
theorem IsLocallySparse.mono_edges {r : ℕ} {V : Type*} [DecidableEq V] {s : ℕ}
    {A₁ A₂ : UniformHypergraph r V} (h : A₂.IsLocallySparse s) (hsub : A₁.edges ⊆ A₂.edges) :
    A₁.IsLocallySparse s := fun V₀ hr₀ hs₀ ↦
  (card_le_card fun _ he ↦ mem_induce_edges_iff.mpr
    ⟨hsub (mem_induce_edges_iff.mp he).1, (mem_induce_edges_iff.mp he).2⟩).trans (h V₀ hr₀ hs₀)

/-- Any `r`-uniform hypergraph admitting an embedding into an `s`-locally sparse hypergraph is
itself `s`-locally sparse. -/
theorem IsLocallySparse.of_isEmbed {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V] {s : ℕ}
    {F : UniformHypergraph r U} {A : UniformHypergraph r V} {f : U → V}
    (hA : A.IsLocallySparse s) (hf : F.IsEmbed A f) : F.IsLocallySparse s := by
  intro V₀ hr₀ hs₀; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hcard : #(V₀.image f) = #V₀ := card_image_of_injective V₀ hfinj
  have himg : #(F.induce V₀).edges ≤ #(A.induce (V₀.image f)).edges := by
    rw [← card_image_of_injective _ (Finset.image_injective hfinj)]
    refine card_le_card fun _ he' ↦ ?_
    rcases mem_image.mp he' with ⟨e, he, rfl⟩; rcases mem_induce_edges_iff.mp he with ⟨heF, heV₀⟩
    exact mem_induce_edges_iff.mpr ⟨(isHom_iff.mp hfhom) e heF, image_subset_image heV₀⟩
  exact himg.trans (hcard ▸ hA (V₀.image f) (hcard.symm ▸ hr₀) (hcard.symm ▸ hs₀))

private def denseConfigs (r s t : ℕ) : Finset (Σ _ : Finset (Fin t), Finset (Finset (Fin t))) :=
  ((Icc r s).biUnion fun k ↦ (univ : Finset (Fin t)).powersetCard k).sigma
    fun V₀ ↦ (V₀.powersetCard r).powersetCard (#V₀ - r + 2)

private noncomputable def pickDenseEdge {t : ℕ}
    (w : Σ _ : Finset (Fin t), Finset (Finset (Fin t))) : Finset (Fin t) :=
  if hw : w.2.Nonempty then hw.choose else ∅

private noncomputable def sparseAltered {r : ℕ} (s t : ℕ)
    (E : Finset (Finset (Fin t))) : UniformHypergraph r (Fin t) :=
  ⟨(E.filter fun e ↦ #e = r) \ (((denseConfigs r s t).filter fun w ↦ w.2 ⊆ E).image pickDenseEdge),
    fun _ he ↦ (mem_filter.mp (mem_sdiff.mp he).1).2⟩

private lemma isLocallySparse_sparseAltered {r s t : ℕ} (E : Finset (Finset (Fin t))) :
    (sparseAltered (r := r) s t E).IsLocallySparse s := by
  intro V₀ hr₀ hs₀; by_contra! hgt
  rcases exists_subset_card_eq (show #V₀ - r + 2 ≤
      #((sparseAltered (r := r) s t E).induce V₀).edges by omega) with ⟨B, hBsub, hBcard⟩
  have hBE : B ⊆ E := fun e he ↦
    (mem_filter.mp (mem_sdiff.mp (mem_induce_edges_iff.mp (hBsub he)).1).1).1
  have hBV₀ : B ⊆ V₀.powersetCard r := fun e he ↦
    mem_powersetCard.mpr ⟨(mem_induce_edges_iff.mp (hBsub he)).2,
      (sparseAltered s t E).edge_card e (mem_induce_edges_iff.mp (hBsub he)).1⟩
  let w : Σ _ : Finset (Fin t), Finset (Finset (Fin t)) := ⟨V₀, B⟩
  have hw_mem : w ∈ (denseConfigs r s t).filter fun w ↦ w.2 ⊆ E := mem_filter.mpr
    ⟨mem_sigma.mpr ⟨mem_biUnion.mpr ⟨#V₀, mem_Icc.mpr ⟨hr₀, hs₀⟩,
      mem_powersetCard.mpr ⟨subset_univ V₀, rfl⟩⟩, mem_powersetCard.mpr ⟨hBV₀, hBcard⟩⟩, hBE⟩
  have hBne : w.2.Nonempty := card_pos.mp (by dsimp [w]; omega)
  have hφB : pickDenseEdge w ∈ B := by
    simp only [pickDenseEdge, hBne, ↓reduceDIte]; exact hBne.choose_spec
  exact (mem_sdiff.mp (mem_induce_edges_iff.mp (hBsub hφB)).1).2
    (mem_image_of_mem pickDenseEdge hw_mem)

private lemma sum_bernoulliWeight_card_filter_subset {α β : Type*} [DecidableEq β]
    (p : ℝ) (F₀ : Finset β) (S : Finset α) {g : α → Finset β} (hg : ∀ x ∈ S, g x ⊆ F₀) :
    ∑ E ∈ F₀.powerset, Finset.bernoulliWeight p F₀ E * (#(S.filter fun x ↦ g x ⊆ E) : ℝ) =
      ∑ x ∈ S, p ^ #(g x) := by
  have hcard (E : Finset β) :
      (#(S.filter fun x ↦ g x ⊆ E) : ℝ) = ∑ x ∈ S, if g x ⊆ E then (1 : ℝ) else 0 := by
    rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
  simp_rw [hcard, mul_sum, mul_ite, mul_one, mul_zero]; rw [sum_comm]
  exact sum_congr rfl fun x hx ↦ by
    rw [← sum_filter, Finset.sum_bernoulliWeight_filter_subset p (hg x hx)]

private lemma sum_bernoulliWeight_sparseAltered_ge_sub {r s t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (t.choose r : ℝ) - ∑ w ∈ denseConfigs r s t, p ^ #w.2 ≤
      ∑ E ∈ (complete r (Fin t)).edges.powerset,
        Finset.bernoulliWeight p (complete r (Fin t)).edges E *
          (#(sparseAltered (r := r) s t E).edges : ℝ) := by
  let F₀ := (complete r (Fin t)).edges
  have hpt : ∀ E ∈ F₀.powerset,
      (#E : ℝ) - (#((denseConfigs r s t).filter fun w ↦ w.2 ⊆ E) : ℝ) ≤
        (#(sparseAltered (r := r) s t E).edges : ℝ) := fun E hE ↦ by
    have hEfilt : E.filter (fun e ↦ #e = r) = E :=
      filter_true_of_mem fun e he ↦ mem_edges_complete.mp (mem_powerset.mp hE he)
    have hcov : E ⊆ (sparseAltered (r := r) s t E).edges ∪
        ((denseConfigs r s t).filter fun w ↦ w.2 ⊆ E).image pickDenseEdge := fun e he ↦ by
      by_cases hm : e ∈ ((denseConfigs r s t).filter fun w ↦ w.2 ⊆ E).image pickDenseEdge
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hEfilt.symm ▸ he, hm⟩)
    have hreal : (#E : ℝ) ≤ (#(sparseAltered (r := r) s t E).edges : ℝ) +
        (#((denseConfigs r s t).filter fun w ↦ w.2 ⊆ E) : ℝ) := by
      exact_mod_cast ((card_le_card hcov).trans (card_union_le _ _)).trans
        (Nat.add_le_add_left card_image_le _)
    linarith
  have hEeq : ∀ E ∈ F₀.powerset, E = F₀.filter (fun e ↦ ({e} : Finset _) ⊆ E) := fun E hE ↦
    Finset.ext fun e ↦ by
      simp only [mem_filter, singleton_subset_iff]
      exact ⟨fun he ↦ ⟨mem_powerset.mp hE he, he⟩, And.right⟩
  have hexpE : ∑ E ∈ F₀.powerset, Finset.bernoulliWeight p F₀ E * (#E : ℝ) =
      p * (t.choose r : ℝ) := by
    rw [sum_congr rfl fun E hE ↦ by rw [congrArg (fun X : Finset _ ↦ (#X : ℝ)) (hEeq E hE)],
      sum_bernoulliWeight_card_filter_subset p F₀ F₀ (fun _ he ↦ singleton_subset_iff.mpr he)]
    simp [F₀, card_edges_complete, mul_comm]
  have hexpW := sum_bernoulliWeight_card_filter_subset p F₀ (denseConfigs r s t) fun w hw _ he ↦
    mem_edges_complete.mpr (mem_powersetCard.mp ((mem_powersetCard.mp (mem_sigma.mp hw).2).1 he)).2
  have hsum := sum_le_sum fun E hE ↦ mul_le_mul_of_nonneg_left (hpt E hE)
    (Finset.bernoulliWeight_nonneg hp0 hp1 F₀ E)
  simp_rw [mul_sub] at hsum; rw [sum_sub_distrib, hexpE, hexpW] at hsum; exact hsum

/-- **Frankl–Rödl sparse probabilistic alteration**: for all integers `1 ≤ r ≤ s` and real `0 ≤ c`,
every sufficiently large `t` admits an `s`-locally sparse `r`-uniform hypergraph `A` on `Fin t`
with `c * t ^ (r - 1) ≤ #A.edges`. -/
theorem exists_locallySparse_edges_ge {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) {c : ℝ} (hc : 0 ≤ c) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ A : UniformHypergraph r (Fin t),
      c * (t : ℝ) ^ (r - 1) ≤ (#A.edges : ℝ) ∧ A.IsLocallySparse s := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · refine ⟨⌈c⌉₊, fun t ht ↦ ⟨complete 1 (Fin t), ?_, fun V₀ hr₀ _ ↦ ?_⟩⟩
    · rw [card_edges_complete, Fintype.card_fin, Nat.choose_one_right, Nat.sub_self, pow_zero,
        mul_one]
      exact (Nat.le_ceil c).trans (by exact_mod_cast ht)
    · rw [edges_induce]
      exact (card_filter_edges_le _ V₀).trans_eq (by rw [Nat.choose_one_right]; omega)
  · set m : ℕ := 2 * (s - r + 2); set δ : ℝ := 1 / (m : ℝ)
    set a : ℝ := 1 / ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ))
    set C₁ : ℝ := ((s - r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (s.choose r)
    set B : ℝ := (c + C₁) / a
    refine ⟨max (2 * r) ⌈B ^ m⌉₊, fun t ht ↦ ?_⟩
    have ht2r : 2 * r ≤ t := (le_max_left _ _).trans ht
    have ht1 : 1 ≤ t := by omega
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
    have ha_pos : 0 < a := by positivity
    have hsr_pos : 0 < s - r + 1 := by omega
    have hB_pos : 0 < B := div_pos (add_pos_of_nonneg_of_pos hc (by positivity)) ha_pos
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by exact_mod_cast (show 4 ≤ m by omega))
    have htδ_ge_B : B ≤ (t : ℝ) ^ δ := by
      have hrpow := Real.rpow_le_rpow (pow_nonneg hB_pos.le m)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ht))) hδ_pos.le
      rwa [← Real.rpow_natCast B m, ← Real.rpow_mul hB_pos.le,
        show (m : ℝ) * δ = 1 from mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hrpow
    set p : ℝ := (1 / 2) * (t : ℝ) ^ (δ - 1)
    set F₀ : Finset (Finset (Fin t)) := (complete r (Fin t)).edges
    have hp0 : 0 ≤ p := mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _)
    have hp_le_rpow : p ≤ (t : ℝ) ^ (δ - 1) := by
      dsimp [p]; linarith [Real.rpow_pos_of_pos ht_pos (δ - 1)]
    have hp_half : p ≤ 1 / 2 := by
      have := Real.rpow_le_one_of_one_le_of_nonpos ht_ge1 (show δ - 1 ≤ 0 by linarith)
      change (1 / 2) * (t : ℝ) ^ (δ - 1) ≤ 1 / 2; linarith
    have hE_lower : (t : ℝ) ^ (r - 1) * (a * (t : ℝ) ^ δ) ≤ p * (t.choose r : ℝ) := by
      have ht_half : (t : ℝ) / 2 ≤ ((t + 1 - r : ℕ) : ℝ) := by
        have : (t : ℝ) ≤ 2 * ((t + 1 - r : ℕ) : ℝ) := by
          exact_mod_cast (show t ≤ 2 * (t + 1 - r) by omega)
        linarith
      have hch : (t : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤ (t.choose r : ℝ) := by
        rw [show (t : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) =
          ((t : ℝ) / 2) ^ r / (r.factorial : ℝ) by rw [div_pow]; ring]
        exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht_half r)
          (by positivity)).trans (by simpa using (Nat.pow_le_choose r t : (_ : ℝ) ≤ _))
      have hrpow : (t : ℝ) ^ (δ - 1) * (t : ℝ) ^ r = (t : ℝ) ^ (r - 1) * (t : ℝ) ^ δ := by
        have h1 : (t : ℝ) ^ (δ - 1) * (t : ℝ) = (t : ℝ) ^ δ := by
          nth_rw 2 [← Real.rpow_one (t : ℝ)]
          rw [← Real.rpow_add ht_pos]; exact congrArg ((t : ℝ) ^ ·) (by ring)
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        rw [← mul_assoc, mul_comm ((t : ℝ) ^ (δ - 1)), mul_assoc, h1]
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hch hp0)
      dsimp [a, p]; rw [pow_succ, ← mul_div_assoc ((1 / 2) * _), mul_assoc (1 / 2 : ℝ), hrpow]; ring
    have hW_upper : ∑ w ∈ denseConfigs r s t, p ^ #w.2 ≤ (t : ℝ) ^ (r - 1) * C₁ := by
      have hdisj : (Icc r s : Set ℕ).PairwiseDisjoint
          fun k ↦ (univ : Finset (Fin t)).powersetCard k := fun _ _ _ _ hne ↦
        disjoint_left.mpr fun _ h₁ h₂ ↦
          hne ((mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2)
      rw [denseConfigs, sum_sigma, sum_biUnion hdisj]
      have hk_bound : ∀ k ∈ Icc r s,
          (∑ V₀ ∈ (univ : Finset (Fin t)).powersetCard k,
            ∑ B ∈ (V₀.powersetCard r).powersetCard (#V₀ - r + 2), p ^ #B) ≤
            (2 : ℝ) ^ (s.choose r) * (t : ℝ) ^ (r - 1) := fun k hk ↦ by
        rcases mem_Icc.mp hk with ⟨hrk, hks⟩
        have hV₀ : ∀ V₀ ∈ (univ : Finset (Fin t)).powersetCard k,
            (∑ B ∈ (V₀.powersetCard r).powersetCard (#V₀ - r + 2), p ^ #B) ≤
              (2 : ℝ) ^ (s.choose r) * p ^ (k - r + 2) := fun V₀ hV₀ ↦ by
          have hV₀k : #V₀ = k := (mem_powersetCard.mp hV₀).2
          rw [hV₀k, sum_congr rfl fun B hB ↦ by rw [(mem_powersetCard.mp hB).2],
            sum_const, card_powersetCard, card_powersetCard, hV₀k, nsmul_eq_mul]
          have hle := ((k.choose r).choose_le_two_pow (k - r + 2)).trans
            (Nat.pow_le_pow_right (by omega) (Nat.choose_le_choose r hks))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (pow_nonneg hp0 _)
        calc ∑ V₀ ∈ (univ : Finset (Fin t)).powersetCard k,
                ∑ B ∈ (V₀.powersetCard r).powersetCard (#V₀ - r + 2), p ^ #B
            ≤ (2 : ℝ) ^ (s.choose r) * ((t.choose k : ℝ) * p ^ (k - r + 2)) := by
              refine (sum_le_sum hV₀).trans_eq ?_
              rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ (2 : ℝ) ^ (s.choose r) * ((t : ℝ) ^ k * ((t : ℝ) ^ (δ - 1)) ^ (k - r + 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast t.choose_le_pow k)
                (pow_le_pow_left₀ hp0 hp_le_rpow _) (pow_nonneg hp0 _) (by positivity))
                (by positivity)
          _ ≤ (2 : ℝ) ^ (s.choose r) * (t : ℝ) ^ (r - 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← Real.rpow_natCast ((t : ℝ) ^ (δ - 1)), ← Real.rpow_mul ht_pos.le,
                ← Real.rpow_natCast (t : ℝ) k, ← Real.rpow_add ht_pos,
                ← Real.rpow_natCast (t : ℝ) (r - 1)]
              refine Real.rpow_le_rpow_of_exponent_le ht_ge1 ?_
              have hrs_r : (r : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hrs
              have hks_r : (k : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hks
              have hδ_prod : δ * ((k : ℝ) - (r : ℝ) + 2) ≤ 1 / 2 := calc
                δ * ((k : ℝ) - (r : ℝ) + 2) ≤ δ * ((s : ℝ) - (r : ℝ) + 2) :=
                  mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
                _ = 1 / 2 := by
                  dsimp [δ, m]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hrs]; push_cast
                  have hpos : (0 : ℝ) < (s : ℝ) - (r : ℝ) + 2 := by linarith
                  field_simp [hpos.ne']
              rw [Nat.cast_add, Nat.cast_sub hrk, Nat.cast_sub (by omega)]; push_cast; linarith
      calc ∑ k ∈ Icc r s, ∑ V₀ ∈ (univ : Finset (Fin t)).powersetCard k,
              ∑ B ∈ (V₀.powersetCard r).powersetCard (#V₀ - r + 2), p ^ #B
          ≤ ∑ _k ∈ Icc r s, (2 : ℝ) ^ (s.choose r) * (t : ℝ) ^ (r - 1) := sum_le_sum hk_bound
        _ = (t : ℝ) ^ (r - 1) * C₁ := by
            dsimp [C₁]
            rw [sum_const, Nat.card_Icc, show s + 1 - r = s - r + 1 by omega, nsmul_eq_mul]; ring
    have hexp_ge : c * (t : ℝ) ^ (r - 1) ≤
        ∑ E ∈ F₀.powerset,
          Finset.bernoulliWeight p F₀ E * (#(sparseAltered (r := r) s t E).edges : ℝ) := by
      have hfactor : c * (t : ℝ) ^ (r - 1) ≤ (t : ℝ) ^ (r - 1) * (a * (t : ℝ) ^ δ - C₁) := by
        have := (div_le_iff₀ ha_pos).mp htδ_ge_B; rw [mul_comm ((t : ℝ) ^ (r - 1))]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hsub := sum_bernoulliWeight_sparseAltered_ge_sub (r := r) (s := s) (t := t) hp0
        (by linarith)
      linarith [show (t : ℝ) ^ (r - 1) * (a * (t : ℝ) ^ δ - C₁) =
        (t : ℝ) ^ (r - 1) * (a * (t : ℝ) ^ δ) - (t : ℝ) ^ (r - 1) * C₁ by ring]
    have hexE : ∃ E ∈ F₀.powerset,
        c * (t : ℝ) ^ (r - 1) ≤ (#(sparseAltered (r := r) s t E).edges : ℝ) := by
      by_contra! hlt
      have hw0 : 0 < Finset.bernoulliWeight p F₀ ∅ :=
        (Finset.bernoulliWeight_empty_right p F₀).symm ▸ pow_pos (by linarith) _
      have hlt_sum := sum_lt_sum (fun E hE ↦ mul_le_mul_of_nonneg_left (hlt E hE).le
        (Finset.bernoulliWeight_nonneg hp0 (by linarith) F₀ E))
        ⟨∅, empty_mem_powerset F₀, mul_lt_mul_of_pos_left (hlt ∅ (empty_mem_powerset F₀)) hw0⟩
      rw [← sum_mul, Finset.sum_bernoulliWeight_powerset, one_mul] at hlt_sum; linarith
    rcases hexE with ⟨E, _, hEcard⟩
    exact ⟨sparseAltered s t E, hEcard, isLocallySparse_sparseAltered E⟩

end SparseAlteration

/-! ### Turán density spectra -/

section TuranSpectra

/-- The **`t`-bounded Turán density spectrum** `Π_t^r` in uniformity `r`. -/
def turanSpectrumBounded (r t : ℕ) : Set ℝ :=
  {α : ℝ | ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
    #ℱ ≤ t ∧ turanDensity r (ℱ : Set _) = α}

lemma turanSpectrumBounded_def (r t : ℕ) : turanSpectrumBounded r t =
    {α : ℝ | ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
      #ℱ ≤ t ∧ turanDensity r (ℱ : Set _) = α} := by rfl

@[simp, grind =] lemma mem_turanSpectrumBounded_iff {r t : ℕ} {α : ℝ} :
    α ∈ turanSpectrumBounded r t ↔ ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
      #ℱ ≤ t ∧ turanDensity r (ℱ : Set _) = α := Iff.rfl

/-- Characterization of `turanSpectrumBounded r t` via `Set.Finite` and `Set.ncard`. -/
theorem mem_turanSpectrumBounded_iff_finite_ncard {r t : ℕ} {α : ℝ} :
    α ∈ turanSpectrumBounded r t ↔ ∃ ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)),
      ℱ.Finite ∧ ℱ.ncard ≤ t ∧ turanDensity r ℱ = α := by
  rw [mem_turanSpectrumBounded_iff]
  exact ⟨fun ⟨ℱ, hcard, hα⟩ ↦ ⟨(ℱ : Set _), ℱ.finite_toSet,
    (Set.ncard_coe_finset ℱ).trans_le hcard, hα⟩, fun ⟨ℱ, hfin, hcard, hα⟩ ↦
    ⟨hfin.toFinset, by rwa [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset],
      by rwa [hfin.coe_toFinset]⟩⟩

/-- The **finite-family Turán density spectrum** `Π_fin^r` in uniformity `r`. -/
def turanSpectrumFin (r : ℕ) : Set ℝ :=
  {α : ℝ | ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)), turanDensity r (ℱ : Set _) = α}

lemma turanSpectrumFin_def (r : ℕ) : turanSpectrumFin r =
    {α : ℝ | ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
      turanDensity r (ℱ : Set _) = α} := by rfl

@[simp, grind =] lemma mem_turanSpectrumFin_iff {r : ℕ} {α : ℝ} :
    α ∈ turanSpectrumFin r ↔ ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
      turanDensity r (ℱ : Set _) = α := Iff.rfl

/-- Characterization of `turanSpectrumFin r` via `Set.Finite`. -/
theorem mem_turanSpectrumFin_iff_finite {r : ℕ} {α : ℝ} :
    α ∈ turanSpectrumFin r ↔
      ∃ ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)), ℱ.Finite ∧ turanDensity r ℱ = α := by
  rw [mem_turanSpectrumFin_iff]
  exact ⟨fun ⟨ℱ, h⟩ ↦ ⟨(ℱ : Set _), ℱ.finite_toSet, h⟩,
    fun ⟨ℱ, hfin, h⟩ ↦ ⟨hfin.toFinset, by rwa [hfin.coe_toFinset]⟩⟩

/-- `turanSpectrumFin r` equals the rising union `⋃ t ≥ 1, turanSpectrumBounded r t`. -/
theorem turanSpectrumFin_eq_iUnion (r : ℕ) :
    turanSpectrumFin r = ⋃ t ≥ 1, turanSpectrumBounded r t := by
  ext α; simp only [mem_turanSpectrumFin_iff, Set.mem_iUnion, mem_turanSpectrumBounded_iff]
  exact ⟨fun ⟨ℱ, hα⟩ ↦ ⟨max #ℱ 1, le_max_right _ _, ℱ, le_max_left _ _, hα⟩,
    fun ⟨_, _, ℱ, _, hα⟩ ↦ ⟨ℱ, hα⟩⟩

/-- The **unrestricted Turán density spectrum** `Π_∞^r` in uniformity `r`. -/
noncomputable def turanSpectrumInf (r : ℕ) : Set ℝ := Set.range (turanDensity r)

lemma turanSpectrumInf_def (r : ℕ) : turanSpectrumInf r = Set.range (turanDensity r) := by rfl

@[simp, grind =] lemma mem_turanSpectrumInf_iff {r : ℕ} {α : ℝ} :
    α ∈ turanSpectrumInf r ↔
      ∃ ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)), turanDensity r ℱ = α := Iff.rfl

/-- Monotonicity of `turanSpectrumBounded r t` in the family-size bound `t`. -/
theorem turanSpectrumBounded_mono {r t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    turanSpectrumBounded r t₁ ⊆ turanSpectrumBounded r t₂ :=
  fun _ ⟨ℱ, hℱ, hα⟩ ↦ ⟨ℱ, hℱ.trans ht, hα⟩

/-- Every `t`-bounded Turán density spectrum is contained in `turanSpectrumFin r`. -/
theorem turanSpectrumBounded_subset_turanSpectrumFin (r t : ℕ) :
    turanSpectrumBounded r t ⊆ turanSpectrumFin r := fun _ ⟨ℱ, _, hα⟩ ↦ ⟨ℱ, hα⟩

/-- The finite-family Turán density spectrum is contained in `turanSpectrumInf r`. -/
theorem turanSpectrumFin_subset_turanSpectrumInf (r : ℕ) :
    turanSpectrumFin r ⊆ turanSpectrumInf r := fun _ ⟨ℱ, hα⟩ ↦ ⟨(ℱ : Set _), hα⟩

/-- Every unrestricted Turán density in `turanSpectrumInf r` lies in `[0, 1]`. -/
theorem turanSpectrumInf_subset_Icc (r : ℕ) : turanSpectrumInf r ⊆ Set.Icc 0 1 :=
  fun _ ⟨ℱ, hα⟩ ↦ hα ▸ ⟨turanDensity_nonneg r ℱ, turanDensity_le_one r ℱ⟩

/-- The Turán density `singleTuranDensity F` of any single finite `r`-uniform hypergraph `F`
belongs to `turanSpectrumBounded r 1`. -/
theorem singleTuranDensity_mem_turanSpectrumBounded_one {r : ℕ} {U : Type*} [Fintype U]
    (F : UniformHypergraph r U) : singleTuranDensity F ∈ turanSpectrumBounded r 1 := by
  classical
  let φ : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let F₀ : Σ m : ℕ, UniformHypergraph r (Fin m) := ⟨Fintype.card U, F.mapEquiv φ⟩
  refine mem_turanSpectrumBounded_iff.mpr ⟨{F₀}, by simp, ?_⟩
  have hfree (n : ℕ) (H : UniformHypergraph r (Fin n)) :
      H.IsFree (({F₀} : Finset _) : Set _) ↔ H.IsFree (singletonFamily F) := by
    rw [isFree_singletonFamily_iff, isFree_iff]
    simp only [coe_singleton, Set.mem_singleton_iff, forall_eq, F₀]
    exact not_congr ⟨fun h ↦ let ⟨_, hg⟩ := embeds_iff.mp h
        (hg.comp (F.isoMapEquiv φ).isInducedEmbed.isEmbed).embeds,
      fun h ↦ let ⟨_, hg⟩ := embeds_iff.mp h
        (hg.comp (F.isoMapEquiv φ).symm.isInducedEmbed.isEmbed).embeds⟩
  have hnum (n : ℕ) : turanNumber r (({F₀} : Finset _) : Set _) n =
      turanNumber r (singletonFamily F) n := by
    rw [turanNumber_def, turanNumber_def]
    congr 1; ext H; simp only [mem_freeHypergraphs_iff, hfree]
  rw [singleTuranDensity_def, turanDensity_def, turanDensity_def]; simp_rw [hnum]

/-- For every `1 ≤ r`, `0` belongs to `turanSpectrumBounded r 1`. -/
theorem zero_mem_turanSpectrumBounded_one {r : ℕ} (hr : 1 ≤ r) :
    (0 : ℝ) ∈ turanSpectrumBounded r 1 := by
  have hturan0 : singleTuranNumber (empty r (Fin 1)) r = 0 := by
    rw [singleTuranNumber_def, turanNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
    rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
    exact False.elim (hH (embeds_iff.mpr ⟨fun _ ↦ ⟨0, hr⟩, isEmbed_iff.mpr
      ⟨fun a b _ ↦ Subsingleton.elim a b, isHom_iff.mpr fun e he ↦
        False.elim (notMem_empty e (edges_empty ▸ he))⟩⟩))
  have hdens0 : singleTuranDensity (empty r (Fin 1)) = 0 := le_antisymm
    (by simpa [hturan0] using
      singleTuranDensity_le_singleTuranNumber_div_choose (empty r (Fin 1)) le_rfl)
    (singleTuranDensity_nonneg _)
  simpa [hdens0] using singleTuranDensity_mem_turanSpectrumBounded_one (empty r (Fin 1))

/-- For all `r, t : ℕ`, `1` belongs to `turanSpectrumBounded r t` (witnessed by `∅`). -/
theorem one_mem_turanSpectrumBounded (r t : ℕ) : (1 : ℝ) ∈ turanSpectrumBounded r t := by
  let ℱ₀ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)) := ∅
  refine mem_turanSpectrumBounded_iff.mpr ⟨ℱ₀, Nat.zero_le t,
    le_antisymm (turanDensity_le_one r _) ?_⟩
  rw [turanDensity_def]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩ fun _ ⟨n, hrn, h⟩ ↦ h ▸ ?_
  have hfree : (complete r (Fin n)).IsFree (ℱ₀ : Set _) :=
    isFree_iff.mpr fun _ hm ↦ False.elim (by simp [ℱ₀] at hm)
  have hnum : turanNumber r (ℱ₀ : Set _) n = n.choose r := le_antisymm (turanNumber_le_choose r _ n)
    (by simpa [card_edges_complete] using card_edges_le_turanNumber hfree)
  dsimp only; rw [hnum, div_self (by exact_mod_cast (Nat.choose_pos hrn).ne')]

end TuranSpectra

/-! ### Erdős's complete multipartite extremal lemma and order separation -/

section CompleteMultipartite

/-- A `p`-uniform hypergraph `H` on `V` **contains a complete `p`-partite subhypergraph**
`K_{t, ..., t}^{(p)}` (`H.HasCompleteMultipartite t`) if there exist `p` pairwise disjoint
`t`-element vertex subsets `A 0, ..., A (p - 1)` whose transversals all form hyperedges of `H`. -/
def HasCompleteMultipartite {p : ℕ} {V : Type*} [DecidableEq V] (t : ℕ)
    (H : UniformHypergraph p V) : Prop :=
  ∃ A : Fin p → Finset V, (∀ i, #(A i) = t) ∧ Pairwise (Disjoint on A) ∧
    ∀ f : Fin p → V, (∀ i, f i ∈ A i) → Finset.univ.image f ∈ H.edges

lemma hasCompleteMultipartite_def {p : ℕ} {V : Type*} [DecidableEq V] (t : ℕ)
    (H : UniformHypergraph p V) : H.HasCompleteMultipartite t =
      (∃ A : Fin p → Finset V, (∀ i, #(A i) = t) ∧ Pairwise (Disjoint on A) ∧
        ∀ f : Fin p → V, (∀ i, f i ∈ A i) → Finset.univ.image f ∈ H.edges) := by rfl

@[simp, grind =] lemma hasCompleteMultipartite_iff {p : ℕ} {V : Type*} [DecidableEq V] {t : ℕ}
    {H : UniformHypergraph p V} : H.HasCompleteMultipartite t ↔
      ∃ A : Fin p → Finset V, (∀ i, #(A i) = t) ∧ Pairwise (Disjoint on A) ∧
        ∀ f : Fin p → V, (∀ i, f i ∈ A i) → Finset.univ.image f ∈ H.edges := Iff.rfl

/-- Bundled hypergraph isomorphisms preserve `HasCompleteMultipartite t`. -/
theorem HasCompleteMultipartite.of_iso {p : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {t : ℕ} {F : UniformHypergraph p U} {H : UniformHypergraph p V}
    (h : F.HasCompleteMultipartite t) (φ : F.Iso H) : H.HasCompleteMultipartite t := by
  rcases hasCompleteMultipartite_iff.mp h with ⟨A, hcard, hdisj, hedges⟩
  refine hasCompleteMultipartite_iff.mpr ⟨fun i ↦ (A i).image φ,
    fun i ↦ (card_image_of_injective _ (EquivLike.injective φ)).trans (hcard i),
    fun _ _ hij ↦ (Finset.disjoint_image (EquivLike.injective φ)).mpr (hdisj hij), fun g hg ↦ ?_⟩
  let f : Fin p → U := fun i ↦ φ.toEquiv.symm (g i)
  have hf (i : Fin p) : f i ∈ A i := by
    rcases mem_image.mp (hg i) with ⟨u, hu, hEq⟩
    dsimp only [f]; rwa [← hEq, ← Iso.coe_toEquiv, φ.toEquiv.symm_apply_apply]
  have himg : univ.image g = (univ.image f).image φ := by
    rw [image_image]; refine image_congr fun i _ ↦ ?_
    dsimp only [Function.comp_apply, f]; rw [← Iso.coe_toEquiv, φ.toEquiv.apply_symm_apply]
  have hfedge : univ.image f ∈ F.edges := hedges f hf
  rw [himg]; exact (φ.mem_edges_image_iff (F.edge_card _ hfedge)).mp hfedge

private lemma max_sub_pow_le_factorial_mul_choose {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    (max (0 : ℝ) ((m : ℝ) - ((t - 1 : ℕ) : ℝ))) ^ t ≤ (t.factorial : ℝ) * (m.choose t : ℝ) := by
  by_cases htm : t ≤ m
  · have hsub : (m : ℝ) - ((t - 1 : ℕ) : ℝ) = ((m + 1 - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub ht, Nat.cast_sub (show t ≤ m + 1 by omega)]; push_cast; ring
    rw [hsub, max_eq_right (Nat.cast_nonneg _)]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m t ▸ m.pow_sub_le_descFactorial t)
  · have hle : (m : ℝ) - ((t - 1 : ℕ) : ℝ) ≤ 0 := by
      have : (m : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ t - 1 by omega)
      linarith
    rw [max_eq_left hle, zero_pow (by omega)]; positivity

private lemma sum_extVerts_eq_mul_card_edges {p' : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph (p' + 1) V) :
    ∑ f ∈ (univ : Finset V).powersetCard p',
      #((univ \ f).filter fun v ↦ insert v f ∈ H.edges) = (p' + 1) * #H.edges := by
  have h1 : ∀ f ∈ (univ : Finset V).powersetCard p',
      #((univ \ f).filter fun v ↦ insert v f ∈ H.edges) = #(H.edges.filter (f ⊆ ·)) :=
    fun f hf ↦ card_bij (fun v _ ↦ insert v f)
      (fun v hv ↦ mem_filter.mpr ⟨(mem_filter.mp hv).2, subset_insert v f⟩)
      (fun v₁ hv₁ v₂ _ hEq ↦ (mem_insert.mp (hEq ▸ mem_insert_self v₁ f)).elim id fun hmem ↦
        False.elim ((mem_sdiff.mp (mem_filter.mp hv₁).1).2 hmem))
      (fun e he ↦ by
        rcases mem_filter.mp he with ⟨heH, hfe⟩
        rcases card_eq_one.mp (by rw [card_sdiff_of_subset hfe, H.edge_card e heH,
          (mem_powersetCard.mp hf).2]; omega : #(e \ f) = 1) with ⟨v, hv⟩
        have hins : insert v f = e := by rw [← union_sdiff_of_subset hfe, hv, union_comm, insert_eq]
        exact ⟨v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v,
          (mem_sdiff.mp (hv ▸ mem_singleton_self v)).2⟩, hins ▸ heH⟩, hins⟩)
  have h2 : ∑ f ∈ (univ : Finset V).powersetCard p', #(H.edges.filter (f ⊆ ·)) =
      ∑ e ∈ H.edges, #((univ : Finset V).powersetCard p' |>.filter (· ⊆ e)) := by
    simp_rw [card_eq_sum_ones, sum_filter]; exact sum_comm
  have h3 : ∀ e ∈ H.edges, #((univ : Finset V).powersetCard p' |>.filter (· ⊆ e)) = p' + 1 :=
    fun e he ↦ by
      have heq : ((univ : Finset V).powersetCard p' |>.filter (· ⊆ e)) = e.powersetCard p' := by
        ext f; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; exact and_comm
      rw [heq, card_powersetCard, H.edge_card e he, Nat.choose_succ_self_right]
  rw [sum_congr rfl h1, h2, sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]

private lemma sum_card_linkEdges_eq_sum_choose {p' t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph (p' + 1) V) :
    ∑ T ∈ (univ : Finset V).powersetCard t,
      #(((univ \ T).powersetCard p').filter fun f ↦ ∀ v ∈ T, insert v f ∈ H.edges) =
      ∑ f ∈ (univ : Finset V).powersetCard p',
        (#((univ \ f).filter fun v ↦ insert v f ∈ H.edges)).choose t := by
  let P (f T : Finset V) : Prop := Disjoint f T ∧ ∀ v ∈ T, insert v f ∈ H.edges
  have hL : ∀ T ∈ (univ : Finset V).powersetCard t,
      #(((univ \ T).powersetCard p').filter fun f ↦ ∀ v ∈ T, insert v f ∈ H.edges) =
        #(((univ : Finset V).powersetCard p').filter fun f ↦ P f T) := fun _ _ ↦ by
    congr 1; ext f; simp only [P, mem_filter, mem_powersetCard, subset_univ, true_and, subset_sdiff,
      and_left_comm, and_assoc]
  have hR : ∀ f ∈ (univ : Finset V).powersetCard p',
      (#((univ \ f).filter fun v ↦ insert v f ∈ H.edges)).choose t =
        #(((univ : Finset V).powersetCard t).filter fun T ↦ P f T) := fun _ _ ↦ by
    rw [← card_powersetCard]; congr 1; ext T
    simp only [P, mem_powersetCard, mem_filter, subset_univ, true_and]
    exact ⟨fun ⟨hsub, hc⟩ ↦ ⟨hc, disjoint_right.mpr fun _ hvT ↦
        (mem_sdiff.mp (mem_filter.mp (hsub hvT)).1).2, fun _ hvT ↦ (mem_filter.mp (hsub hvT)).2⟩,
      fun ⟨hc, hdisj, hall⟩ ↦ ⟨fun v hvT ↦ mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ v, disjoint_right.mp hdisj hvT⟩, hall v hvT⟩, hc⟩⟩
  rw [sum_congr rfl hL, sum_congr rfl hR]; simp_rw [card_eq_sum_ones, sum_filter]; exact sum_comm

/-- **Erdős's complete multipartite extremal lemma**: for all integers `1 ≤ p`, `1 ≤ t`, and real
`0 < η`, every `p`-uniform hypergraph `H` on a sufficiently large finite vertex type `V` satisfying
`η * |V| ^ p ≤ #H.edges` contains `K_{t, ..., t}^{(p)}` (`H.HasCompleteMultipartite t`). -/
theorem exists_hasCompleteMultipartite_of_edges_ge.{u} {p t : ℕ} (hp : 1 ≤ p) (ht : 1 ≤ t)
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph p V),
      N₀ ≤ Fintype.card V → η * (Fintype.card V : ℝ) ^ p ≤ (#H.edges : ℝ) →
        H.HasCompleteMultipartite t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp; clear hp; revert η hη
  induction k with
  | zero =>
      intro η hη; refine ⟨⌈(t : ℝ) / η⌉₊, fun {V} _ _ H hn hH ↦ ?_⟩
      have ht_le : t ≤ #H.edges := Nat.cast_le.mp <| calc
        (t : ℝ) = η * ((t : ℝ) / η) := by field_simp [hη.ne']
        _ ≤ η * (Fintype.card V : ℝ) :=
              mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) hη.le
        _ ≤ (#H.edges : ℝ) := by simpa using hH
      rcases exists_subset_card_eq ht_le with ⟨E₀, hE₀, hE₀card⟩
      have h1 (e : Finset V) (he : e ∈ E₀) {x : V} (hx : x ∈ e) : e = {x} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
          (by rw [H.edge_card e (hE₀ he), card_singleton])).symm
      have hdisjE : (E₀ : Set (Finset V)).PairwiseDisjoint (fun e ↦ e) :=
        fun _ he₁ _ he₂ hne ↦ disjoint_left.mpr fun _ hx₁ hx₂ ↦
          hne ((h1 _ he₁ hx₁).trans (h1 _ he₂ hx₂).symm)
      have hScard : #(E₀.biUnion fun e ↦ e) = t := by
        rw [card_biUnion hdisjE, sum_congr rfl fun e he ↦ H.edge_card e (hE₀ he), sum_const,
          hE₀card, smul_eq_mul]; omega
      refine hasCompleteMultipartite_iff.mpr ⟨fun _ ↦ E₀.biUnion fun e ↦ e, fun _ ↦ hScard,
        fun _ _ hij ↦ False.elim (hij (Fin.ext (by omega))), fun f hf ↦ ?_⟩
      rcases mem_biUnion.mp (hf 0) with ⟨e, heE₀, hfe⟩
      have himg : (univ : Finset (Fin (0 + 1))).image f = {f 0} := Finset.ext fun x ↦ by
        simp only [mem_image, mem_univ, true_and, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ by rw [show i = 0 from Fin.ext (by omega)] at hi; exact hi.symm,
          fun h ↦ ⟨0, h.symm⟩⟩
      rw [himg, ← h1 e heE₀ hfe]; exact hE₀ heE₀
  | succ m ih =>
      intro η hη; set p' : ℕ := m + 1; set p : ℕ := p' + 1
      let η' : ℝ := ((p : ℝ) * η) ^ t / ((2 : ℝ) ^ t * (t.factorial : ℝ))
      have hη' : 0 < η' := by positivity
      rcases ih hη' with ⟨N₁, hN₁⟩
      refine ⟨max (max p' t) (max ⌈2 * ((t - 1 : ℕ) : ℝ) / ((p : ℝ) * η)⌉₊ (t + N₁)),
        fun {V} _ _ H hn hH ↦ ?_⟩
      let n : ℕ := Fintype.card V
      have htn : t ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
      have hnN₁ : t + N₁ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      let Fsub := (univ : Finset V).powersetCard p'
      let c (f : Finset V) := #((univ \ f).filter fun v ↦ insert v f ∈ H.edges)
      let linkEdges (T : Finset V) :=
        ((univ \ T).powersetCard p').filter fun f ↦ ∀ v ∈ T, insert v f ∈ H.edges
      have hM_le : (#Fsub : ℝ) ≤ (n : ℝ) ^ p' := by
        rw [show #Fsub = n.choose p' by simp [Fsub, n]]; exact_mod_cast n.choose_le_pow p'
      have hpE_ge_M : 2 * ((t - 1 : ℕ) : ℝ) * (#Fsub : ℝ) ≤ (p : ℝ) * (#H.edges : ℝ) := by
        have hceil := (div_le_iff₀ (show (0 : ℝ) < (p : ℝ) * η by positivity)).mp
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr
            (((le_max_left _ _).trans (le_max_right _ _)).trans hn)))
        calc 2 * ((t - 1 : ℕ) : ℝ) * (#Fsub : ℝ)
            ≤ ((p : ℝ) * η * (n : ℝ)) * (n : ℝ) ^ p' :=
              mul_le_mul (by linarith) hM_le (Nat.cast_nonneg _) (by positivity)
          _ = (p : ℝ) * (η * (n : ℝ) ^ p) := by rw [show p = p' + 1 from rfl, pow_succ]; ring
          _ ≤ (p : ℝ) * (#H.edges : ℝ) := mul_le_mul_of_nonneg_left hH (by positivity)
      let z (f : Finset V) : ℝ := max 0 ((c f : ℝ) - ((t - 1 : ℕ) : ℝ))
      have hsum_z_ge : ((p : ℝ) * η * (n : ℝ) ^ p) / 2 ≤ ∑ f ∈ Fsub, z f := by
        have hle := sum_le_sum (s := Fsub) fun f _ ↦ le_max_right 0 ((c f : ℝ) - ((t - 1 : ℕ) : ℝ))
        have hsc : (∑ f ∈ Fsub, (c f : ℝ)) = (p : ℝ) * (#H.edges : ℝ) := by
          exact_mod_cast sum_extVerts_eq_mul_card_edges H
        rw [sum_sub_distrib, hsc, sum_const, nsmul_eq_mul] at hle
        linarith [show (p : ℝ) * η * (n : ℝ) ^ p ≤ (p : ℝ) * (#H.edges : ℝ) from
          (mul_assoc (p : ℝ) η _).trans_le (mul_le_mul_of_nonneg_left hH (by positivity))]
      have hpow_z : (((p : ℝ) * η * (n : ℝ) ^ p) / 2) ^ t ≤
          (((n : ℝ) ^ p') ^ (t - 1) * (t.factorial : ℝ)) *
            ∑ T ∈ (univ : Finset V).powersetCard t, (#(linkEdges T) : ℝ) := by
        obtain ⟨t₀, ht₀⟩ := Nat.exists_eq_add_of_le' ht
        have hjensen : (∑ f ∈ Fsub, z f) ^ t ≤ (#Fsub : ℝ) ^ (t - 1) * ∑ f ∈ Fsub, z f ^ t := by
          subst ht₀; simpa using pow_sum_le_card_mul_sum_pow (s := Fsub) (f := z)
            (fun _ _ ↦ le_max_left _ _) t₀
        have hlink : (∑ T ∈ (univ : Finset V).powersetCard t, (#(linkEdges T) : ℝ)) =
            ∑ f ∈ Fsub, ((c f).choose t : ℝ) := by exact_mod_cast sum_card_linkEdges_eq_sum_choose H
        exact (((pow_le_pow_left₀ (by positivity) hsum_z_ge t).trans hjensen).trans
          (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _)
            (sum_le_sum fun f _ ↦ max_sub_pow_le_factorial_mul_choose ht (c f))
            (sum_nonneg fun _ _ ↦ pow_nonneg (le_max_left _ _) _) (by positivity))).trans_eq
          (by rw [← mul_sum, mul_assoc, hlink])
      have hsum_link_ge : (η' * (n : ℝ) ^ p') * (n : ℝ) ^ t ≤
          ∑ T ∈ (univ : Finset V).powersetCard t, (#(linkEdges T) : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← div_le_iff₀' (show (0 : ℝ) < ((n : ℝ) ^ p') ^ (t - 1) * (t.factorial : ℝ) by
          positivity)] at hpow_z
        refine le_trans (le_of_eq ?_) hpow_z
        have hexp_eq : p * t = p' * (t - 1) + (p' + t) := by
          obtain ⟨t₀, rfl⟩ := Nat.exists_eq_add_of_le' ht
          rw [Nat.add_sub_cancel, show p = p' + 1 from rfl]; ring
        dsimp [η']; rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, hexp_eq, pow_add, pow_add]
        field_simp [pow_ne_zero _ hn_pos.ne',
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t) : (t.factorial : ℝ) ≠ 0)]
        rw [mul_pow, show p' + t = m + 1 + t from rfl, pow_add, pow_succ]; ring
      have hexT : ∃ T ∈ (univ : Finset V).powersetCard t,
          η' * (n : ℝ) ^ p' ≤ (#(linkEdges T) : ℝ) := by
        by_contra! hlt
        have h1 := sum_lt_sum_of_nonempty
          (card_pos.mp (by rw [card_powersetCard, card_univ]; exact Nat.choose_pos htn)) hlt
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul] at h1
        have h2 := (mul_comm (n.choose t : ℝ) (η' * (n : ℝ) ^ p')).trans_le
          (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (n.choose_le_pow t)).trans_eq
            (Nat.cast_pow n t)) (by positivity))
        change _ < (n.choose t : ℝ) * (η' * (n : ℝ) ^ p') at h1; linarith
      rcases hexT with ⟨T, hTpow, hTlink⟩
      have hTcard : #T = t := (mem_powersetCard.mp hTpow).2
      let Urem : Finset V := univ \ T
      have hUcard : Fintype.card ↥Urem = n - t := by
        rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ T), card_univ, hTcard]
      let L : UniformHypergraph p' ↥Urem :=
        ⟨(univ : Finset ↥Urem).powersetCard p' |>.filter
          fun e ↦ ∀ v ∈ T, insert v (e.image Subtype.val) ∈ H.edges,
          fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩
      have hL_edges : #L.edges = #(linkEdges T) := card_bij (fun e _ ↦ e.image Subtype.val)
        (fun e he ↦ mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨fun _ hx ↦ let ⟨u, _, hu⟩ := mem_image.mp hx; hu ▸ u.property,
            (card_image_of_injective _ Subtype.val_injective).trans (L.edge_card e he)⟩,
          (mem_filter.mp he).2⟩)
        (fun _ _ _ _ hEq ↦ Finset.image_injective Subtype.val_injective hEq)
        (fun f hf ↦ by
          rcases mem_powersetCard.mp (mem_filter.mp hf).1 with ⟨hfU, hfcard⟩
          have himg : (f.subtype (· ∈ Urem)).image Subtype.val = f := by
            ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right,
              exists_eq_right]; exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfU hx, hx⟩⟩
          refine ⟨f.subtype (· ∈ Urem), mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
            by simpa [himg] using (mem_filter.mp hf).2⟩, himg⟩
          rw [← card_image_of_injective _ Subtype.val_injective, himg, hfcard])
      have hL_dense : η' * (Fintype.card ↥Urem : ℝ) ^ p' ≤ (#L.edges : ℝ) := by
        rw [hL_edges, hUcard]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.sub_le n t) _) hη'.le).trans hTlink
      rcases hasCompleteMultipartite_iff.mp (hN₁ L (by omega) hL_dense) with
        ⟨A', hA'card, hA'disj, hA'edges⟩
      let A : Fin p → Finset V := Fin.cons T (fun j : Fin p' ↦ (A' j).image Subtype.val)
      have h0j (j : Fin p') : Disjoint T ((A' j).image Subtype.val) := disjoint_right.mpr
        fun _ hx hy ↦ let ⟨u, _, hu⟩ := mem_image.mp hx; (mem_sdiff.mp (hu ▸ u.property)).2 hy
      refine hasCompleteMultipartite_iff.mpr ⟨A, fun i ↦ Fin.cases hTcard
          (fun j ↦ (card_image_of_injective _ Subtype.val_injective).trans (hA'card j)) i,
        fun i j hij ↦ ?_, fun f hf ↦ ?_⟩
      · cases i using Fin.cases <;> cases j using Fin.cases
        · exact False.elim (hij rfl)
        · exact h0j _
        · exact (h0j _).symm
        · exact (Finset.disjoint_image Subtype.val_injective).mpr
            (hA'disj fun hEq ↦ hij (congrArg Fin.succ hEq))
      · have hf_succ (j : Fin p') : ∃ u ∈ A' j, u.val = f j.succ := by
          simpa only [A, Fin.cons_succ, mem_image] using hf j.succ
        let g : Fin p' → ↥Urem := fun j ↦ (hf_succ j).choose
        have hgL := (mem_filter.mp (hA'edges g fun j ↦ (hf_succ j).choose_spec.1)).2
          (f 0) (by simpa only [A, Fin.cons_zero] using hf 0)
        have himg : insert (f 0) ((univ.image g).image Subtype.val) = univ.image f := by
          rw [image_image, image_congr fun j _ ↦
            show (Subtype.val ∘ g) j = f j.succ from (hf_succ j).choose_spec.2]
          exact Finset.ext fun x ↦ by
            simp only [mem_insert, mem_image, mem_univ, true_and]
            exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩,
              fun ⟨i, hi⟩ ↦ Fin.cases (Or.inl ·.symm) (fun j h ↦ Or.inr ⟨j, h⟩) i hi⟩
        rwa [← himg]

/-- **Order-separated subset extraction across pairwise disjoint parts**: given `1 ≤ p`, `1 ≤ T`,
and pairwise disjoint subsets `A 0, ..., A (p - 1)` of a linearly ordered type `V` each of size at
least `p * T`, there exist a permutation `σ : Equiv.Perm (Fin p)` and `T`-element subsets
`B j ⊆ A (σ j)` strictly separated in order (`B 0 < B 1 < ⋯ < B (p - 1)`). -/
theorem exists_order_separated_subsets {V : Type*} [LinearOrder V] {p T : ℕ}
    (hp : 1 ≤ p) (hT : 1 ≤ T) {A : Fin p → Finset V}
    (hcard : ∀ i, p * T ≤ #(A i)) (hdisj : Pairwise (Disjoint on A)) :
    ∃ (σ : Equiv.Perm (Fin p)) (B : Fin p → Finset V),
      (∀ j, B j ⊆ A (σ j) ∧ #(B j) = T) ∧
        ∀ ⦃i j : Fin p⦄, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a < b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  suffices hgen : ∀ (m : ℕ) (A : Fin (m + 1) → Finset V),
      (∀ i, (m + 1) * T ≤ #(A i)) → Pairwise (Disjoint on A) →
        ∃ (σ : Equiv.Perm (Fin (m + 1))) (B : Fin (m + 1) → Finset V),
          (∀ j, B j ⊆ A (σ j) ∧ #(B j) = T) ∧
            ∀ ⦃i j : Fin (m + 1)⦄, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a < b from
    hgen k A hcard hdisj
  clear hp k A hcard hdisj; intro m; induction m with
  | zero =>
      intro A hcard _
      rcases exists_subset_card_eq (by simpa using hcard 0 : T ≤ #(A 0)) with ⟨B₀, hB₀sub, hB₀card⟩
      exact ⟨Equiv.refl (Fin (0 + 1)), fun _ ↦ B₀,
        fun j ↦ by rw [show j = 0 from Fin.ext (by omega)]; exact ⟨hB₀sub, hB₀card⟩,
        fun _ _ hij ↦ False.elim (hij.ne (Fin.ext (by omega)))⟩
  | succ m ih =>
      intro A hcard hdisj; let p' : ℕ := m + 1
      have hT_le (i : Fin (p' + 1)) : T ≤ #(A i) :=
        (Nat.le_mul_of_pos_left T (show 0 < p' + 1 by omega)).trans (hcard i)
      let emb (i : Fin (p' + 1)) := (A i).orderEmbOfFin rfl
      let idxTop (i : Fin (p' + 1)) : Fin #(A i) := ⟨T - 1, by have := hT_le i; omega⟩
      let a (i : Fin (p' + 1)) : V := emb i (idxTop i)
      let Mimg : Finset V := (univ : Finset (Fin (p' + 1))).image a
      rcases mem_image.mp (min'_mem Mimg (univ_nonempty.image a)) with ⟨i₀, _, hi₀_eq⟩
      have ha_min (i : Fin (p' + 1)) : a i₀ ≤ a i :=
        hi₀_eq ▸ min'_le Mimg (a i) (mem_image_of_mem a (mem_univ i))
      let idxLo (r : Fin T) : Fin #(A i₀) := Fin.castLE (hT_le i₀) r
      let idxHi (j : Fin p') (r : Fin (p' * T)) : Fin #(A (i₀.succAbove j)) :=
        ⟨T + r.val, by
          have hr_lt : r.val < (m + 1) * T := r.isLt
          have hAi := hcard (i₀.succAbove j); rw [Nat.add_one_mul] at hAi; omega⟩
      let B₀ : Finset V := (univ : Finset (Fin T)).map
        ⟨fun r ↦ emb i₀ (idxLo r), (emb i₀).injective.comp (Fin.castLE_injective _)⟩
      let A' (j : Fin p') : Finset V := (univ : Finset (Fin (p' * T))).map
        ⟨fun r ↦ emb (i₀.succAbove j) (idxHi j r), fun _ _ h ↦
          Fin.ext (Nat.add_left_cancel (Fin.mk.inj ((emb _).injective h)))⟩
      have hA'_sub (j : Fin p') : A' j ⊆ A (i₀.succAbove j) := fun _ hx ↦ by
        rcases mem_map.mp hx with ⟨_, _, rfl⟩; exact orderEmbOfFin_mem _ rfl _
      have hA'_disj : Pairwise (Disjoint on A') := fun _ _ hj ↦
        Disjoint.mono (hA'_sub _) (hA'_sub _)
          (hdisj fun hEq ↦ hj (Fin.succAbove_right_injective hEq))
      rcases ih A' (fun j ↦ by simp [A', p']) hA'_disj with ⟨σ', B', hB'sub, hB'ord⟩
      let σfun : Fin (p' + 1) → Fin (p' + 1) :=
        Fin.cons i₀ (fun j : Fin p' ↦ i₀.succAbove (σ' j))
      have hσ_inj : Function.Injective σfun := fun x y hEq ↦ by
        cases x using Fin.cases <;> cases y using Fin.cases
        · rfl
        · exact False.elim (Fin.succAbove_ne i₀ (σ' _) hEq.symm)
        · exact False.elim (Fin.succAbove_ne i₀ (σ' _) hEq)
        · exact congrArg Fin.succ (σ'.injective (Fin.succAbove_right_injective hEq))
      refine ⟨Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj),
        Fin.cons B₀ B', fun j ↦ ?_, fun i j hij x hx y hy ↦ ?_⟩
      · cases j using Fin.cases
        · refine ⟨fun _ hx ↦ ?_, by simp [B₀]⟩
          rcases mem_map.mp hx with ⟨_, _, rfl⟩; exact orderEmbOfFin_mem _ rfl _
        · rename_i l; exact ⟨(hB'sub l).1.trans (hA'_sub (σ' l)), (hB'sub l).2⟩
      · cases i using Fin.cases <;> cases j using Fin.cases
        · exact False.elim (lt_irrefl 0 hij)
        · rename_i l
          rcases mem_map.mp hx with ⟨r₁, _, hx_eq⟩
          rcases mem_map.mp ((hB'sub l).1 hy) with ⟨r₂, _, hy_eq⟩
          have hx_le : x ≤ a i₀ := hx_eq ▸ (emb i₀).map_rel_iff.mpr
            (Fin.le_iff_val_le_val.mpr (by dsimp [idxLo, idxTop]; omega))
          have hy_gt : a (i₀.succAbove (σ' l)) < y := hy_eq ▸ (emb _).lt_iff_lt.mpr
            (Fin.lt_def.mpr (by dsimp [idxHi, idxTop]; omega))
          exact (hx_le.trans (ha_min _)).trans_lt hy_gt
        · exact False.elim (not_lt_of_gt (Fin.succ_pos _) hij)
        · exact hB'ord (Fin.succ_lt_succ_iff.mp hij) x hx y hy

end CompleteMultipartite

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete `3`-uniform hypergraph on `Fin 4` with hyperedges `{0, 1, 2}` and `{0, 1, 3}`. -/
def twoEdgesFin4 : UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}}
  edge_card e he := by
    rcases mem_insert.mp he with rfl | h
    · decide
    · rw [mem_singleton.mp h]; decide

/-- Intended-domain positive and negative `3`-uniform witnesses for `IsLocallySparse`,
`turanSpectrumBounded` / `turanSpectrumInf`, and `HasCompleteMultipartite`. -/
theorem exists_nontrivial_sparseAlteration_and_multipartite_witnesses :
    (#twoEdgesFin4.edges = 2 ∧ twoEdgesFin4.IsLocallySparse 4 ∧
      ¬ (complete 3 (Fin 4)).IsLocallySparse 4) ∧
    ((∃ α ∈ turanSpectrumBounded 3 1, (3 : ℝ) / 4 ≤ α ∧ α ≤ 9 / 10) ∧
      (-1 : ℝ) ∉ turanSpectrumInf 3 ∧ (2 : ℝ) ∉ turanSpectrumInf 3) ∧
    ((complete 3 (Fin 6)).HasCompleteMultipartite 2 ∧
      ∀ H : UniformHypergraph 3 (Fin 5), ¬ H.HasCompleteMultipartite 2) := by
  refine ⟨⟨by decide, isLocallySparse_iff.mpr fun V₀ hr₀ hV₀_le ↦ ?_, fun h ↦ ?_⟩,
    ⟨⟨singleTuranDensity (complete 3 (Fin 5)), singleTuranDensity_mem_turanSpectrumBounded_one _,
      three_fourths_le_singleTuranDensity_complete_three_five, ?_⟩,
      fun h ↦ by linarith [(turanSpectrumInf_subset_Icc 3 h).1],
      fun h ↦ by linarith [(turanSpectrumInf_subset_Icc 3 h).2]⟩, ?_⟩
  · rw [edges_induce]
    rcases (by omega : #V₀ = 3 ∨ #V₀ = 4) with hc | hc
    · exact (card_filter_edges_le _ V₀).trans_eq (by rw [hc]; decide)
    · exact (card_le_card (filter_subset _ _)).trans_eq (by rw [hc]; decide)
  · have huniv := isLocallySparse_iff.mp h univ (by simp) (by simp)
    have h4 : (Fintype.card (Fin 4)).choose 3 = 4 := by decide
    rw [induce_univ, card_edges_complete, h4] at huniv; simp at huniv
  · have hex_le : singleTuranNumber (complete 3 (Fin 5)) 5 ≤ 9 := by
      rw [singleTuranNumber_def, turanNumber_def]; refine Finset.sup_le fun H hH ↦ ?_
      rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
      have hne : H.edges ≠ (complete 3 (Fin 5)).edges := fun hEq ↦ hH <|
        embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ by
          rwa [image_id, hEq]⟩⟩
      have hlt : #H.edges < 10 := (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun e he ↦ mem_edges_complete.mpr (H.edge_card e he), hne⟩)).trans_eq
          (by rw [card_edges_complete]; decide)
      omega
    have hdiv := singleTuranDensity_le_singleTuranNumber_div_choose (complete 3 (Fin 5))
      (n := 5) (by omega)
    rw [(by decide : Nat.choose 5 3 = 10), Nat.cast_ofNat] at hdiv
    linarith [show (singleTuranNumber (complete 3 (Fin 5)) 5 : ℝ) ≤ 9 from Nat.cast_le.mpr hex_le]
  · have hdisj6 : Pairwise (Disjoint on ![(({0, 1} : Finset (Fin 6))), {2, 3}, {4, 5}]) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]
    refine ⟨hasCompleteMultipartite_iff.mpr ⟨![{0, 1}, {2, 3}, {4, 5}],
      fun i ↦ by fin_cases i <;> decide, hdisj6, fun f hf ↦ ?_⟩, fun H hH ↦ ?_⟩
    · rw [mem_edges_complete, card_image_of_injective _ fun i j hEq ↦ by
        by_contra hij; exact disjoint_left.mp (hdisj6 hij) (hf i) (hEq ▸ hf j),
        card_univ, Fintype.card_fin]
    · rcases hasCompleteMultipartite_iff.mp hH with ⟨A, hcard, hdisj, _⟩
      have hpd : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint A :=
        fun _ _ _ _ hij ↦ hdisj hij
      have h6 : #(univ.biUnion A) = 6 := by
        rw [card_biUnion hpd, sum_congr rfl fun i _ ↦ hcard i, sum_const, card_univ,
          Fintype.card_fin, smul_eq_mul]
      have : #(univ.biUnion A) ≤ 5 := (card_le_card (subset_univ _)).trans_eq (by simp)
      omega

end Witnesses

end TauCeti.UniformHypergraph
