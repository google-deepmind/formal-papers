module

public import PaperLib.Combinatorics.Hypergraph.Blowup
public import PaperLib.Combinatorics.Hypergraph.Lagrangian

import Mathlib.Algebra.BigOperators.Module

/-!
# Vertex-Weighted Hypergraph Blow-Ups and Star-Replacement Majorization

Vertex-weighted blow-ups `(w_v)_{v ∈ V} ⊗ G`, canonical isomorphism with `uniformBlowup`,
asymptotic ceiling and floor blow-up density realization of `r! * λ(G)`, uniform blow-up
Lagrangian invariance, bounded-order subhypergraph projection onto subtype-induced subhypergraphs,
and Frankl–Rödl Abel-summation star-replacement majorization for locally sparse uniform hypergraphs.

## Main declarations

- `TauCeti.UniformHypergraph.partBlowup`, `partBlowupConstIsoUniformBlowup`,
  `card_edges_partBlowup`, `cast_card_edges_partBlowup_eq_lagrangianPoly`
- `TauCeti.UniformHypergraph.exists_nat_le_edgeDensity_partBlowup_ceil`,
  `exists_nat_le_edgeDensity_partBlowup_floor`, `lagrangian_uniformBlowup`
- `TauCeti.UniformHypergraph.induceFinset`, `lagrangian_induceFinset`,
  `embeds_uniformBlowup_induceFinset_of_embeds_partBlowup`
- `TauCeti.UniformHypergraph.lagrangianPoly_le_star_of_sparse`

## References

* Zilong Yan, Yuejian Peng, *Non-jumping Tur\'an densities of hypergraphs*, arXiv:2112.14943
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### 1. Vertex-weighted blow-ups and subhypergraph projection -/

section Blowup

variable {r : ℕ} {V W : Type*}

/-- The **vertex-weighted blow-up** `(w_v)_{v ∈ V} ⊗ G` of `G` on `Σ v : V, Fin (w v)`:
hyperedges are `r`-element subsets `e'` whose first-coordinate projection `e'.image Sigma.fst` has
cardinality `r` and belongs to `G.edges`. -/
def partBlowup [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (w : V → ℕ) :
    UniformHypergraph r (Σ v : V, Fin (w v)) where
  edges := (Finset.univ.powersetCard r).filter fun e' ↦
    #(e'.image Sigma.fst) = r ∧ e'.image Sigma.fst ∈ G.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

lemma partBlowup_def [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (w : V → ℕ) :
    G.partBlowup w = ⟨(Finset.univ.powersetCard r).filter fun e' ↦
      #(e'.image Sigma.fst) = r ∧ e'.image Sigma.fst ∈ G.edges,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

@[simp, grind =] lemma mem_edges_partBlowup_iff [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {w : V → ℕ} {e' : Finset (Σ v : V, Fin (w v))} :
    e' ∈ (G.partBlowup w).edges ↔ #e' = r ∧ #(e'.image Sigma.fst) = r ∧
      e'.image Sigma.fst ∈ G.edges := by
  rw [partBlowup_def, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hc⟩, h⟩ ↦ ⟨hc, h.1, h.2⟩, fun ⟨hc, h1, h2⟩ ↦ ⟨⟨subset_univ _, hc⟩, h1, h2⟩⟩

/-- Canonical hypergraph isomorphism `(G.partBlowup (fun _ ↦ n)).Iso (G.uniformBlowup n)`
identifying constant vertex-weighted blow-ups on `Σ _ : V, Fin n` with `G.uniformBlowup n` on
`V × Fin n`. -/
def partBlowupConstIsoUniformBlowup [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    (n : ℕ) : (G.partBlowup (fun _ ↦ n)).Iso (G.uniformBlowup n) where
  toEquiv := Equiv.sigmaEquivProd V (Fin n)
  mem_edges_iff {e} he := by
    rw [mem_edges_uniformBlowup_iff, mem_edges_partBlowup_iff, card_map]
    have himg : (e.map (Equiv.sigmaEquivProd V (Fin n)).toEmbedding).image Prod.fst =
        e.image Sigma.fst := by
      ext v; simp [Equiv.sigmaEquivProd]
    rw [himg]
    exact ⟨fun ⟨_, _, hmem⟩ ↦ ⟨he, hmem⟩, fun ⟨_, hmem⟩ ↦ ⟨he, G.edge_card _ hmem, hmem⟩⟩

private lemma partBlowup_fiber_sum [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    (w : V → ℕ) (e : Finset V) (he : e ∈ G.edges) (g : (Σ v : V, Fin (w v)) → ℝ) :
    ∑ e' ∈ (G.partBlowup w).edges.filter (fun e' ↦ e'.image Sigma.fst = e), ∏ x' ∈ e', g x' =
      ∑ f ∈ Fintype.piFinset (fun u : ↥e ↦ (univ : Finset (Fin (w u.val)))),
        ∏ u : ↥e, g ⟨u.val, f u⟩ := by
  refine (sum_bij (fun (f : ∀ u : ↥e, Fin (w u.val)) _ ↦ e.attach.image fun u ↦ ⟨u.val, f u⟩)
    ?_ ?_ ?_ ?_).symm
  · intro f _; let h : ↥e → Σ v : V, Fin (w v) := fun u ↦ ⟨u.val, f u⟩
    have hinj : Function.Injective h := fun _ _ hEq ↦ Subtype.ext (congrArg Sigma.fst hEq)
    have himg : (e.attach.image h).image Sigma.fst = e := by
      ext v; simp only [h, mem_image, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, ⟨a, ha, h1⟩, h2⟩ ↦ by rw [← h2, ← h1]; exact ha,
        fun hv ↦ ⟨⟨v, f ⟨v, hv⟩⟩, ⟨v, hv, rfl⟩, rfl⟩⟩
    exact mem_filter.mpr ⟨mem_edges_partBlowup_iff.mpr
      ⟨by rw [card_image_of_injective _ hinj, card_attach, G.edge_card e he],
        by rw [himg, G.edge_card e he], by rw [himg]; exact he⟩, himg⟩
  · intro f₁ _ f₂ _ hEq; funext u
    have hmem : (⟨u.val, f₁ u⟩ : Σ v : V, Fin (w v)) ∈
        e.attach.image (fun u' ↦ (⟨u'.val, f₂ u'⟩ : Σ v : V, Fin (w v))) := by
      rw [← hEq]; exact mem_image_of_mem _ (mem_attach _ u)
    rcases mem_image.mp hmem with ⟨u', _, hu'⟩
    obtain rfl : u' = u := Subtype.ext (congrArg Sigma.fst hu')
    exact eq_of_heq (by
      have h1 : HEq (⟨u'.val, f₂ u'⟩ : Σ v : V, Fin (w v)).2
          (⟨u'.val, f₁ u'⟩ : Σ v : V, Fin (w v)).2 := by rw [hu']
      exact h1.symm)
  · intro e' he'; rcases mem_filter.mp he' with ⟨he'B, himg⟩
    have hex_mem : ∀ u : ↥e, ∃ x ∈ e', x.1 = u.val := fun u ↦ by
      rcases mem_image.mp (himg ▸ u.property : u.val ∈ e'.image Sigma.fst) with ⟨x, hx, hxu⟩
      exact ⟨x, hx, hxu⟩
    let f : ∀ u : ↥e, Fin (w u.val) := fun u ↦
      cast (congrArg (fun v ↦ Fin (w v)) (hex_mem u).choose_spec.2) (hex_mem u).choose.2
    refine ⟨f, Fintype.mem_piFinset.mpr fun _ ↦ mem_univ _, ?_⟩
    have hinj : Set.InjOn Sigma.fst (e' : Set (Σ v : V, Fin (w v))) := card_image_iff.mp
      (by rw [(mem_edges_partBlowup_iff.mp he'B).2.1, (mem_edges_partBlowup_iff.mp he'B).1])
    ext ⟨v, a⟩; simp only [mem_image, mem_attach, true_and, Subtype.exists]; constructor
    · rintro ⟨w', hw', hwEq⟩
      have hwv : w' = v := congrArg Sigma.fst hwEq; subst hwv
      have hpt : (⟨w', f ⟨w', hw'⟩⟩ : Σ v : V, Fin (w v)) = (hex_mem ⟨w', hw'⟩).choose :=
        Sigma.ext (hex_mem ⟨w', hw'⟩).choose_spec.2.symm (by dsimp only [f]; exact cast_heq _ _)
      exact hwEq ▸ (hpt ▸ (hex_mem ⟨w', hw'⟩).choose_spec.1)
    · intro hmem; have hv : v ∈ e := himg ▸ mem_image_of_mem Sigma.fst hmem
      refine ⟨v, hv, Sigma.ext rfl ?_⟩
      have hch : (hex_mem ⟨v, hv⟩).choose = ⟨v, a⟩ :=
        hinj (hex_mem ⟨v, hv⟩).choose_spec.1 hmem (hex_mem ⟨v, hv⟩).choose_spec.2
      exact (show HEq (f ⟨v, hv⟩) (hex_mem ⟨v, hv⟩).choose.2 by
        dsimp only [f]; exact cast_heq _ _).trans (by rw [hch])
  · intro f _; let h : ↥e → Σ v : V, Fin (w v) := fun u ↦ ⟨u.val, f u⟩
    have hinj : Function.Injective h := fun _ _ hEq ↦ Subtype.ext (congrArg Sigma.fst hEq)
    rw [prod_image fun _ _ _ _ hEq ↦ hinj hEq]
    exact (prod_bij (fun u _ ↦ u) (fun u _ ↦ mem_attach e u) (fun _ _ _ _ h ↦ h)
      (fun u _ ↦ ⟨u, mem_univ u, rfl⟩) (fun _ _ ↦ rfl)).symm

/-- **Exact blow-up edge count**: `#(G.partBlowup w).edges = ∑ e ∈ G.edges, ∏ v ∈ e, w v`. -/
theorem card_edges_partBlowup [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    (w : V → ℕ) : #(G.partBlowup w).edges = ∑ e ∈ G.edges, ∏ v ∈ e, w v := by
  have hcast : ((#(G.partBlowup w).edges : ℕ) : ℝ) = ((∑ e ∈ G.edges, ∏ v ∈ e, w v : ℕ) : ℝ) := by
    rw [card_eq_sum_card_fiberwise (s := (G.partBlowup w).edges) (f := fun e' ↦ e'.image Sigma.fst)
      (t := G.edges) (fun e' he' ↦ (mem_edges_partBlowup_iff.mp he').2.2), Nat.cast_sum,
      Nat.cast_sum]
    refine sum_congr rfl fun e he ↦ ?_
    have hfib := partBlowup_fiber_sum G w e he (fun _ ↦ (1 : ℝ))
    simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset,
      card_univ, Fintype.card_fin, Nat.cast_prod] at hfib ⊢
    exact hfib.trans (prod_attach e fun v ↦ (w v : ℝ))
  exact_mod_cast hcast

/-- The real edge count of `G.partBlowup w` equals `G.lagrangianPoly (fun v ↦ (w v : ℝ))`. -/
theorem cast_card_edges_partBlowup_eq_lagrangianPoly [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (w : V → ℕ) :
    ((#(G.partBlowup w).edges : ℕ) : ℝ) = G.lagrangianPoly (fun v ↦ (w v : ℝ)) := by
  rw [G.card_edges_partBlowup w, lagrangianPoly_def]; push_cast; rfl

private lemma edgeDensity_partBlowup_ge_of_bound [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (w : V → ℕ) {n : ℝ}
    (hr_card : r ≤ Fintype.card (Σ v : V, Fin (w v)))
    (hm_le : (Fintype.card (Σ v : V, Fin (w v)) : ℝ) ≤ n) :
    (r.factorial : ℝ) * G.lagrangianPoly (fun v ↦ (w v : ℝ) / n) ≤
      ((G.partBlowup w).edgeDensity : ℝ) := by
  have hcp : (0 : ℝ) < ((Fintype.card (Σ v : V, Fin (w v))).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos hr_card
  have hcle : (r.factorial : ℝ) * ((Fintype.card (Σ v : V, Fin (w v))).choose r : ℝ) ≤ n ^ r :=
    (show (r.factorial : ℝ) * ((Fintype.card (Σ v : V, Fin (w v))).choose r : ℝ) ≤
        (Fintype.card (Σ v : V, Fin (w v)) : ℝ) ^ r by
      exact_mod_cast (show r.factorial * (Fintype.card (Σ v : V, Fin (w v))).choose r ≤
        (Fintype.card (Σ v : V, Fin (w v))) ^ r from
        (Nat.descFactorial_eq_factorial_mul_choose _ r).symm ▸ Nat.descFactorial_le_pow _ r)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le r)
  have hfp : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [show G.lagrangianPoly (fun v ↦ (w v : ℝ) / n) = (#(G.partBlowup w).edges : ℝ) / n ^ r by
      rw [show (fun v ↦ (w v : ℝ) / n) = n⁻¹ • fun v ↦ (w v : ℝ) from
          funext fun _ ↦ by simp [smul_eq_mul, div_eq_inv_mul], G.lagrangianPoly_smul,
        ← G.cast_card_edges_partBlowup_eq_lagrangianPoly w, inv_pow, inv_mul_eq_div],
    edgeDensity_def]; push_cast
  calc (r.factorial : ℝ) * ((#(G.partBlowup w).edges : ℝ) / n ^ r)
      = (r.factorial : ℝ) * (#(G.partBlowup w).edges : ℝ) / n ^ r := by ring
    _ ≤ (r.factorial : ℝ) * (#(G.partBlowup w).edges : ℝ) /
          ((r.factorial : ℝ) * ((Fintype.card (Σ v : V, Fin (w v))).choose r : ℝ)) :=
        div_le_div_of_nonneg_left (mul_nonneg hfp.le (Nat.cast_nonneg _)) (mul_pos hfp hcp) hcle
    _ = (#(G.partBlowup w).edges : ℝ) /
          ((Fintype.card (Σ v : V, Fin (w v))).choose r : ℝ) := by field_simp [hfp.ne']

/-- **Asymptotic ceiling blow-up density**: for `1 ≤ r`, optimal weight `y`, and `ε > 0`,
sufficiently large ceiling blow-ups achieve edge density at least `r! * G.lagrangian - ε`. -/
theorem exists_nat_le_edgeDensity_partBlowup_ceil [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} (hr : 1 ≤ r) {y : V → ℝ} (hy : G.IsOptimalWeight y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (r.factorial : ℝ) * G.lagrangian - ε ≤
      ((G.partBlowup (fun v ↦ ⌈(n : ℝ) * y v⌉₊)).edgeDensity : ℝ) := by
  rcases isOptimalWeight_iff.mp hy with ⟨hySimp, hyEq⟩
  rcases mem_simplexSet_iff.mp hySimp with ⟨hyNN, hySum⟩
  let _ := hr; by_cases hlam : G.lagrangian = 0
  · refine ⟨0, fun n _ ↦ ?_⟩; rw [hlam, mul_zero, zero_sub]
    have hnn : (0 : ℝ) ≤ ((G.partBlowup (fun v ↦ ⌈(n : ℝ) * y v⌉₊)).edgeDensity : ℝ) := by
      exact_mod_cast (G.partBlowup (fun v ↦ ⌈(n : ℝ) * y v⌉₊)).edgeDensity_nonneg
    linarith
  · have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + (Fintype.card V : ℝ)))
        atTop (nhds 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 - (Fintype.card V : ℝ) /
          ((n : ℝ) + (Fintype.card V : ℝ))) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds
          (x := (Fintype.card V : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      refine hsub.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
      have hd : (n : ℝ) + (Fintype.card V : ℝ) ≠ 0 := by positivity
      field_simp [hd]; ring
    have hlim : Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) * G.lagrangian *
        ((n : ℝ) / ((n : ℝ) + (Fintype.card V : ℝ))) ^ r)
        atTop (nhds ((r.factorial : ℝ) * G.lagrangian)) := by
      simpa using (tendsto_const_nhds (x := (r.factorial : ℝ) * G.lagrangian)).mul (hdiv.pow r)
    rcases Metric.tendsto_atTop.mp hlim ε hε with ⟨N₁, hN₁⟩
    refine ⟨max N₁ (max r 1), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right r 1).trans ((le_max_right N₁ _).trans hn)
    let w : V → ℕ := fun v ↦ ⌈(n : ℝ) * y v⌉₊
    have hm_ge : (n : ℝ) ≤ (Fintype.card (Σ v : V, Fin (w v)) : ℝ) := by
      rw [Fintype.card_sigma]; simp only [Fintype.card_fin, Nat.cast_sum]
      calc (n : ℝ) = ∑ v : V, (n : ℝ) * y v := by rw [← mul_sum, hySum, mul_one]
        _ ≤ ∑ v : V, (w v : ℝ) := sum_le_sum fun v _ ↦ Nat.le_ceil _
    have hm_le : (Fintype.card (Σ v : V, Fin (w v)) : ℝ) ≤ (n : ℝ) + (Fintype.card V : ℝ) := by
      rw [Fintype.card_sigma]; simp only [Fintype.card_fin, Nat.cast_sum]
      calc ∑ v : V, (w v : ℝ) ≤ ∑ v : V, ((n : ℝ) * y v + 1) :=
          sum_le_sum fun v _ ↦ (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) (hyNN v))).le
        _ = (n : ℝ) + (Fintype.card V : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, hySum, mul_one, sum_const, card_univ,
            nsmul_eq_mul, mul_one]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hden : 0 < (n : ℝ) + (Fintype.card V : ℝ) := by positivity
    have hr_card : r ≤ Fintype.card (Σ v : V, Fin (w v)) := by
      have : (r : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_left r 1).trans ((le_max_right N₁ _).trans hn)
      exact_mod_cast this.trans hm_ge
    have hpoly_ge : ((n : ℝ) / ((n : ℝ) + (Fintype.card V : ℝ))) ^ r * G.lagrangian ≤
        G.lagrangianPoly (fun v ↦ (w v : ℝ) / ((n : ℝ) + (Fintype.card V : ℝ))) := by
      rw [← hyEq, lagrangianPoly_def, lagrangianPoly_def, mul_sum]; refine sum_le_sum fun e he ↦ ?_
      rw [show ((n : ℝ) / ((n : ℝ) + (Fintype.card V : ℝ))) ^ r * ∏ v ∈ e, y v =
          ∏ v ∈ e, ((n : ℝ) * y v / ((n : ℝ) + (Fintype.card V : ℝ))) by
        rw [← G.edge_card e he, ← prod_const, ← prod_mul_distrib]
        exact prod_congr rfl fun _ _ ↦ by ring]
      exact Finset.prod_le_prod₀ (fun v _ ↦ div_nonneg (mul_nonneg hnpos.le (hyNN v)) hden.le)
        (fun v _ ↦ div_le_div_of_nonneg_right (Nat.le_ceil _) hden.le)
    have hdist := hN₁ n ((le_max_left N₁ _).trans hn); rw [Real.dist_eq, abs_lt] at hdist
    have hdens := (mul_le_mul_of_nonneg_left hpoly_ge (Nat.cast_nonneg r.factorial)).trans
      (G.edgeDensity_partBlowup_ge_of_bound w hr_card hm_le)
    linarith [hdist.1, show (r.factorial : ℝ) * G.lagrangian *
      ((n : ℝ) / ((n : ℝ) + (Fintype.card V : ℝ))) ^ r =
      (r.factorial : ℝ) * (((n : ℝ) / ((n : ℝ) + (Fintype.card V : ℝ))) ^ r * G.lagrangian) by ring]

/-- **Asymptotic floor blow-up density**: for `1 ≤ r`, optimal weight `y`, and `ε > 0`,
sufficiently large floor blow-ups achieve edge density at least `r! * G.lagrangian - ε`. -/
theorem exists_nat_le_edgeDensity_partBlowup_floor [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} (hr : 1 ≤ r) {y : V → ℝ} (hy : G.IsOptimalWeight y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (r.factorial : ℝ) * G.lagrangian - ε ≤
      ((G.partBlowup (fun v ↦ ⌊(n : ℝ) * y v⌋₊)).edgeDensity : ℝ) := by
  rcases isOptimalWeight_iff.mp hy with ⟨hySimp, hyEq⟩
  rcases mem_simplexSet_iff.mp hySimp with ⟨hyNN, hySum⟩
  let _ := hr; by_cases hlam : G.lagrangian = 0
  · refine ⟨0, fun n _ ↦ ?_⟩; rw [hlam, mul_zero, zero_sub]
    have hnn : (0 : ℝ) ≤ ((G.partBlowup (fun v ↦ ⌊(n : ℝ) * y v⌋₊)).edgeDensity : ℝ) := by
      exact_mod_cast (G.partBlowup (fun v ↦ ⌊(n : ℝ) * y v⌋₊)).edgeDensity_nonneg
    linarith
  · have hcoord : ∀ v : V, Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * y v⌋₊ : ℝ) / (n : ℝ))
        atTop (nhds (y v)) := fun v ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
        simpa using (tendsto_const_nhds (x := y v)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnpos : (0 : ℝ) < n := by positivity
        have hlt := Nat.lt_floor_add_one ((n : ℝ) * y v)
        rw [← one_div, sub_div' hnpos.ne', div_le_div_iff_of_pos_right hnpos]; nlinarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnpos : (0 : ℝ) < n := by positivity
        exact div_le_of_le_mul₀ hnpos.le (hyNN v)
          (by linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hyNN v))])
    have hlim_ratio : Tendsto (fun n : ℕ ↦ (r.factorial : ℝ) *
        G.lagrangianPoly (fun v ↦ ((⌊(n : ℝ) * y v⌋₊ : ℝ) / (n : ℝ))))
        atTop (nhds ((r.factorial : ℝ) * G.lagrangian)) := by
      simpa [hyEq] using (tendsto_const_nhds (x := (r.factorial : ℝ))).mul
        (G.continuous_lagrangianPoly.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hcoord))
    have hge_r : ∀ᶠ n : ℕ in atTop, r ≤ Fintype.card (Σ v : V, Fin ⌊(n : ℝ) * y v⌋₊) := by
      have hcard_lim : Tendsto (fun n : ℕ ↦
          (Fintype.card (Σ v : V, Fin ⌊(n : ℝ) * y v⌋₊) : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]; intro B
        obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, 0 < y v₀ := by
          by_contra hall; push Not at hall
          have h0 : ∑ v : V, y v = 0 := sum_eq_zero fun v _ ↦ le_antisymm (hall v) (hyNN v)
          linarith [hySum]
        obtain ⟨N, hN⟩ := exists_nat_gt ((B + 1) / y v₀); refine ⟨N, fun n hn ↦ ?_⟩
        rw [Fintype.card_sigma]; simp only [Fintype.card_fin, Nat.cast_sum]
        have hs : (⌊(n : ℝ) * y v₀⌋₊ : ℝ) ≤ ∑ v : V, (⌊(n : ℝ) * y v⌋₊ : ℝ) :=
          single_le_sum (f := fun v : V ↦ (⌊(n : ℝ) * y v⌋₊ : ℝ))
            (fun v _ ↦ Nat.cast_nonneg _) (mem_univ v₀)
        have hlt := Nat.lt_floor_add_one ((n : ℝ) * y v₀)
        linarith [(div_lt_iff₀ hv₀).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))]
      filter_upwards [hcard_lim.eventually_ge_atTop (r : ℝ)] with n hn; exact_mod_cast hn
    rcases ((hlim_ratio.eventually (Ici_mem_nhds (by linarith :
      (r.factorial : ℝ) * G.lagrangian - ε < (r.factorial : ℝ) * G.lagrangian))).and
      (hge_r.and (eventually_ge_atTop 1))).exists_forall_of_atTop with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn ↦ ?_⟩; rcases hN₀ n hn with ⟨hpoly_ge, hm_ge_r, _⟩
    let w : V → ℕ := fun v ↦ ⌊(n : ℝ) * y v⌋₊
    exact hpoly_ge.trans (G.edgeDensity_partBlowup_ge_of_bound w hm_ge_r (by
      rw [Fintype.card_sigma]; simp only [Fintype.card_fin, Nat.cast_sum]
      calc ∑ v : V, (w v : ℝ) ≤ ∑ v : V, (n : ℝ) * y v :=
          sum_le_sum fun v _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hyNN v))
        _ = (n : ℝ) := by rw [← mul_sum, hySum, mul_one]))

private lemma lagrangian_partBlowup_const [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    {n : ℕ} (hn : 1 ≤ n) : (G.partBlowup (fun _ ↦ n)).lagrangian = G.lagrangian := by
  by_cases hV : Nonempty V
  · apply le_antisymm
    · have : Nonempty (Σ _ : V, Fin n) := ⟨⟨Classical.arbitrary V, ⟨0, hn⟩⟩⟩
      rcases (G.partBlowup (fun _ ↦ n)).exists_isOptimalWeight with ⟨z, hzOpt⟩
      rcases isOptimalWeight_iff.mp hzOpt with ⟨hzSimp, hzEq⟩
      rcases mem_simplexSet_iff.mp hzSimp with ⟨hzNN, hzSum⟩
      rw [← hzEq]
      let x : V → ℝ := fun v ↦ ∑ a : Fin n, z ⟨v, a⟩
      have hpoly : (G.partBlowup (fun _ ↦ n)).lagrangianPoly z = G.lagrangianPoly x := by
        rw [lagrangianPoly_def, lagrangianPoly_def, ← sum_fiberwise_of_maps_to
          (s := (G.partBlowup (fun _ ↦ n)).edges) (g := fun e' ↦ e'.image Sigma.fst)
          (t := G.edges) (fun e' he' ↦ (mem_edges_partBlowup_iff.mp he').2.2)]
        refine sum_congr rfl fun e he ↦ ?_
        rw [partBlowup_fiber_sum G (fun _ ↦ n) e he z,
          ← Finset.prod_univ_sum (t := fun _ : ↥e ↦ (univ : Finset (Fin n)))
            (f := fun u a ↦ z ⟨u.val, a⟩)]
        exact (prod_attach e x).symm ▸ rfl
      exact hpoly ▸ G.lagrangianPoly_le_lagrangian (mem_simplexSet_iff.mpr
        ⟨fun v ↦ sum_nonneg fun a _ ↦ hzNN ⟨v, a⟩, by simpa [x, Fintype.sum_sigma] using hzSum⟩)
    · refine lagrangian_mono_of_embeds (embeds_iff.mpr ⟨fun v ↦ ⟨v, ⟨0, hn⟩⟩, isEmbed_iff.mpr
        ⟨fun _ _ h ↦ congrArg Sigma.fst h, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
      have hinj : Function.Injective (fun v : V ↦ (⟨v, ⟨0, hn⟩⟩ : Σ _ : V, Fin n)) :=
        fun _ _ h ↦ congrArg Sigma.fst h
      rw [mem_edges_partBlowup_iff, card_image_of_injective _ hinj,
        show (e.image (fun v : V ↦ (⟨v, ⟨0, hn⟩⟩ : Σ _ : V, Fin n))).image Sigma.fst = e by
          ext v; simp, G.edge_card e he]; exact ⟨rfl, rfl, he⟩
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (Σ _ : V, Fin n) := ⟨fun x ↦ isEmptyElim x.1⟩
    rw [lagrangian_of_isEmpty, lagrangian_of_isEmpty]

/-- **Uniform blow-up Lagrangian invariance**: for `1 ≤ n`, `(G.uniformBlowup n).lagrangian =
G.lagrangian`. -/
theorem lagrangian_uniformBlowup [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    {n : ℕ} (hn : 1 ≤ n) : (G.uniformBlowup n).lagrangian = G.lagrangian :=
  (G.partBlowupConstIsoUniformBlowup n).lagrangian_eq.symm.trans (G.lagrangian_partBlowup_const hn)

/-- Finite-subset-restricted induced subhypergraph `G.induceFinset U` on `{u : V // u ∈ U}`. -/
def induceFinset [DecidableEq V] (G : UniformHypergraph r V) (U : Finset V) :
    UniformHypergraph r U where
  edges := ((univ : Finset U).powersetCard r).filter fun e ↦
    e.map (Function.Embedding.subtype _) ∈ G.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

lemma induceFinset_def [DecidableEq V] (G : UniformHypergraph r V) (U : Finset V) :
    G.induceFinset U = ⟨((univ : Finset U).powersetCard r).filter fun e ↦
      e.map (Function.Embedding.subtype _) ∈ G.edges,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

@[simp, grind =] lemma mem_edges_induceFinset_iff [DecidableEq V] {G : UniformHypergraph r V}
    {U : Finset V} {e : Finset U} :
    e ∈ (G.induceFinset U).edges ↔ e.map (Function.Embedding.subtype _) ∈ G.edges := by
  rw [induceFinset_def, mem_filter, mem_powersetCard]
  refine ⟨And.right, fun h ↦ ⟨⟨subset_univ e, ?_⟩, h⟩⟩
  have hc := G.edge_card _ h; rwa [card_map] at hc

private lemma lagrangianPoly_induce_sub_eq [DecidableEq V] (G : UniformHypergraph r V)
    {U : Finset V} (x : V → ℝ) {S : ℝ} (hSpos : 0 < S) :
    (G.induce U).lagrangianPoly x =
      S ^ r * (G.induceFinset U).lagrangianPoly (fun u : ↥U ↦ x u.val / S) := by
  let y : ↥U → ℝ := fun u ↦ x u.val / S
  have hsub_map : ∀ {e : Finset V}, e ⊆ U →
      (e.subtype (· ∈ U)).map (Function.Embedding.subtype _) = e := fun heU ↦ by
    ext v; simp only [Finset.mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun hv ↦ ⟨heU hv, hv⟩⟩
  rw [lagrangianPoly_def, lagrangianPoly_def, mul_sum]
  refine sum_bij' (fun e _ ↦ e.subtype (· ∈ U))
    (fun e' _ ↦ e'.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ ?_
  · intro e he; rw [mem_edges_induceFinset_iff, hsub_map (mem_induce_edges_iff.mp he).2]
    exact (mem_induce_edges_iff.mp he).1
  · intro e' he'; exact mem_induce_edges_iff.mpr ⟨mem_edges_induceFinset_iff.mp he',
      fun v hv ↦ by rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.property⟩
  · intro e he; exact hsub_map (mem_induce_edges_iff.mp he).2
  · intro e' _; ext ⟨v, hv⟩
    simp only [mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨w, hw, hmem, hwv⟩ ↦ by subst hwv; exact hmem, fun hm ↦ ⟨v, hv, hm, rfl⟩⟩
  · intro e he; have hs := hsub_map (mem_induce_edges_iff.mp he).2
    calc ∏ v ∈ e, x v = ∏ u ∈ e.subtype (· ∈ U), x u.val := by
          conv_lhs => rw [← hs]
          rw [prod_map]; rfl
      _ = ∏ u ∈ e.subtype (· ∈ U), (S * y u) :=
          prod_congr rfl fun u _ ↦ by simp [y, mul_div_cancel₀ _ hSpos.ne']
      _ = S ^ r * ∏ u ∈ e.subtype (· ∈ U), y u := by
          rw [prod_mul_distrib, prod_const, ← card_map (Function.Embedding.subtype (· ∈ U)),
            hs, (G.induce U).edge_card e he]

/-- For `1 ≤ r` or `U.Nonempty`, the Lagrangian of `G.induceFinset U` equals
`(G.induce U).lagrangian`. -/
theorem lagrangian_induceFinset [Fintype V] [DecidableEq V] (G : UniformHypergraph r V)
    {U : Finset V} (hU : 1 ≤ r ∨ U.Nonempty) :
    (G.induceFinset U).lagrangian = (G.induce U).lagrangian := by
  apply le_antisymm
  · refine lagrangian_mono_of_embeds (embeds_iff.mpr ⟨Subtype.val, isEmbed_iff.mpr
      ⟨Subtype.val_injective, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
    rw [mem_induce_edges_iff, show e.image Subtype.val =
      e.map (Function.Embedding.subtype (· ∈ U)) from
        (map_eq_image (Function.Embedding.subtype (· ∈ U)) e).symm]
    exact ⟨mem_edges_induceFinset_iff.mp he, fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.property⟩
  · by_cases hUne : U.Nonempty
    · have : Nonempty ↥U := ⟨⟨hUne.choose, hUne.choose_spec⟩⟩; have : Nonempty V := ⟨hUne.choose⟩
      rcases (G.induce U).exists_isOptimalWeight with ⟨x, hxOpt⟩
      rcases isOptimalWeight_iff.mp hxOpt with ⟨hxSimp, hEq⟩
      rcases mem_simplexSet_iff.mp hxSimp with ⟨hxNN, hxSum⟩
      rw [← hEq]
      let S : ℝ := ∑ v ∈ U, x v
      by_cases hS : S = 0
      · rcases Nat.eq_zero_or_pos r with rfl | hr0
        · by_cases h0 : (G.induce U).edges = ∅
          · rw [lagrangianPoly_def, h0, sum_empty]; exact (G.induceFinset U).lagrangian_nonneg
          · obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp h0
            obtain rfl : e = ∅ := card_eq_zero.mp ((G.induce U).edge_card e he)
            have h1 : (G.induce U).edges = {∅} := by
              ext f; rw [mem_singleton]
              exact ⟨fun hf ↦ card_eq_zero.mp ((G.induce U).edge_card f hf), fun hf ↦ hf ▸ he⟩
            have h2 : (G.induceFinset U).edges = {∅} := by
              ext f; rw [mem_singleton]; refine ⟨fun hf ↦ card_eq_zero.mp
                ((G.induceFinset U).edge_card f hf), fun hf ↦ ?_⟩
              rw [hf, mem_edges_induceFinset_iff]; simp [(mem_induce_edges_iff.mp he).1]
            obtain ⟨y, hy⟩ := nonempty_simplexSet ↥U
            rw [lagrangianPoly_def, h1, sum_singleton, prod_empty]
            exact (show (G.induceFinset U).lagrangianPoly y = 1 by
              rw [lagrangianPoly_def, h2, sum_singleton, prod_empty]) ▸
              (G.induceFinset U).lagrangianPoly_le_lagrangian hy
        · rw [show (G.induce U).lagrangianPoly x = 0 from by
            rw [lagrangianPoly_def]; refine sum_eq_zero fun e he ↦ ?_
            rcases (show e.Nonempty by rw [← card_pos, (G.induce U).edge_card e he]; omega) with
              ⟨v, hv⟩
            exact prod_eq_zero hv (le_antisymm
              (hS ▸ single_le_sum (fun w _ ↦ hxNN w) ((mem_induce_edges_iff.mp he).2 hv)) (hxNN v))]
          exact (G.induceFinset U).lagrangian_nonneg
      · have hSpos : 0 < S := lt_of_le_of_ne (sum_nonneg fun v _ ↦ hxNN v) (Ne.symm hS)
        let y : ↥U → ℝ := fun u ↦ x u.val / S
        have hy : y ∈ simplexSet ↥U := mem_simplexSet_iff.mpr
          ⟨fun u ↦ div_nonneg (hxNN u.val) hSpos.le, by
            simp only [y, div_eq_mul_inv]
            rw [← sum_mul, Finset.sum_coe_sort, mul_inv_cancel₀ hSpos.ne']⟩
        calc (G.induce U).lagrangianPoly x = S ^ r * (G.induceFinset U).lagrangianPoly y :=
              G.lagrangianPoly_induce_sub_eq x hSpos
          _ ≤ 1 * (G.induceFinset U).lagrangianPoly y := mul_le_mul_of_nonneg_right
              (pow_le_one₀ hSpos.le (hxSum ▸ sum_le_univ_sum_of_nonneg fun v ↦ hxNN v))
              ((G.induceFinset U).lagrangianPoly_nonneg (mem_simplexSet_iff.mp hy).1)
          _ ≤ (G.induceFinset U).lagrangian := by
              rw [one_mul]; exact (G.induceFinset U).lagrangianPoly_le_lagrangian hy
    · have hr1 : 1 ≤ r := hU.elim id (fun hne ↦ absurd hne hUne)
      rw [not_nonempty_iff_eq_empty] at hUne; subst hUne
      rw [show G.induce ∅ = empty r V by
        ext e; simp only [mem_induce_edges_iff, notMem_empty, edges_empty, iff_false, not_and]
        intro he hsub; have hc := G.edge_card e he
        rw [subset_empty.mp hsub, card_empty] at hc; omega,
        lagrangian_empty]
      exact (G.induceFinset ∅).lagrangian_nonneg

/-- **Subhypergraph blow-up projection**: if `F` on `W` (`|W| ≤ s`) embeds into `G.partBlowup w`,
then there exists `U : Finset V` with `#U ≤ Fintype.card W` such that `F` embeds into
`(G.induceFinset U).uniformBlowup s`. -/
theorem embeds_uniformBlowup_induceFinset_of_embeds_partBlowup [Fintype V] [DecidableEq V]
    [Fintype W] {F : UniformHypergraph r W} {G : UniformHypergraph r V}
    {w : V → ℕ} {s : ℕ} (hs : Fintype.card W ≤ s) (hemb : F.Embeds (G.partBlowup w)) :
    ∃ U : Finset V, #U ≤ Fintype.card W ∧ F.Embeds ((G.induceFinset U).uniformBlowup s) := by
  classical
  rcases embeds_iff.mp hemb with ⟨φ, hφ⟩; rcases isEmbed_iff.mp hφ with ⟨_, hφhom⟩
  let U : Finset V := (univ : Finset W).image (fun z ↦ (φ z).1)
  have hfc : ∀ u : ↥U, #(univ.filter fun z : W ↦ (φ z).1 = u.val) ≤ s := fun u ↦
    ((card_filter_le univ _).trans (by rw [card_univ])).trans hs
  let idx : ∀ (u : ↥U), ↥(univ.filter fun z : W ↦ (φ z).1 = u.val) ↪ Fin s := fun u ↦
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).toEmbedding.trans
      (Fin.castLEOrderEmb (hfc u)).toEmbedding
  let ψ : W → ↥U × Fin s := fun z ↦
    (⟨(φ z).1, mem_image_of_mem _ (mem_univ z)⟩,
      idx ⟨(φ z).1, mem_image_of_mem _ (mem_univ z)⟩ ⟨z, mem_filter.mpr ⟨mem_univ z, rfl⟩⟩)
  have hψ_inj : Function.Injective ψ := fun z₁ z₂ hEq ↦ by
    have hu : (φ z₁).1 = (φ z₂).1 := congrArg (fun p ↦ p.1.val) hEq
    let u₁ : ↥U := ⟨(φ z₁).1, mem_image_of_mem _ (mem_univ z₁)⟩
    have hEq' : idx u₁ ⟨z₁, mem_filter.mpr ⟨mem_univ z₁, rfl⟩⟩ =
        idx u₁ ⟨z₂, mem_filter.mpr ⟨mem_univ z₂, hu.symm⟩⟩ := by
      have hsnd : (ψ z₁).2 = (ψ z₂).2 := congrArg Prod.snd hEq
      exact hsnd.trans (by
        have h_eq : ∀ (u₂ : ↥U) (_ : u₁ = u₂) (hm₂ : (φ z₂).1 = u₂.val),
            idx u₂ ⟨z₂, mem_filter.mpr ⟨mem_univ z₂, hm₂⟩⟩ =
              idx u₁ ⟨z₂, mem_filter.mpr ⟨mem_univ z₂, hu.symm⟩⟩ := by
          intro _ hu' _; subst hu'; rfl
        exact h_eq _ (Subtype.ext hu) rfl)
    exact congrArg Subtype.val ((idx u₁).injective hEq')
  refine ⟨U, card_image_le.trans_eq card_univ,
    embeds_iff.mpr ⟨ψ, isEmbed_iff.mpr ⟨hψ_inj, isHom_iff.mpr fun e he ↦ ?_⟩⟩⟩
  rcases mem_edges_partBlowup_iff.mp (hφhom.image_mem he) with ⟨_, _, himg_edge⟩
  rw [mem_edges_uniformBlowup_iff]
  have himg_ψ : ((e.image ψ).image Prod.fst).map (Function.Embedding.subtype _) =
      (e.image φ).image Sigma.fst := by ext v; simp [ψ]
  exact ⟨by rw [card_image_of_injective _ hψ_inj, F.edge_card e he],
    mem_edges_induceFinset_iff.mpr (himg_ψ ▸ himg_edge)⟩

end Blowup

/-! ### 2. Star-replacement majorization -/

section StarReplacement

private lemma sum_Ico_const_sub_identity (z' : ℕ → ℝ) {r m : ℕ} (hr : 1 ≤ r) (hrm : r - 1 < m) :
    z' (m - 1) * ((m : ℝ) - ((r : ℝ) - 1)) +
        ∑ j ∈ Ico (r - 1) (m - 1), (z' j - z' (j + 1)) * ((j + 1 : ℝ) - ((r : ℝ) - 1)) =
      ∑ j ∈ Ico (r - 1) m, z' j := by
  let B : ℕ → ℝ := fun k ↦ ∑ l ∈ range k, if r - 1 ≤ l then (1 : ℝ) else 0
  have hB_eq : ∀ k : ℕ, r - 1 ≤ k → B k = (k : ℝ) - ((r : ℝ) - 1) := fun k hrk ↦ by
    simp only [B, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [show #(filter (fun l ↦ r - 1 ≤ l) (range k)) = k - (r - 1) by
      rw [show filter (fun l ↦ r - 1 ≤ l) (range k) = Ico (r - 1) k from by
        ext l; simp only [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico],
      Nat.cast_sub hrk, Nat.cast_sub hr]; push_cast; ring
  have hparts := Finset.sum_Ico_by_parts z' (fun l ↦ if r - 1 ≤ l then (1 : ℝ) else 0) hrm
  simp only [smul_eq_mul] at hparts
  have hB' : ∀ k, (∑ i ∈ range k, if r - 1 ≤ i then (1 : ℝ) else 0) = B k := fun _ ↦ rfl
  simp_rw [hB'] at hparts
  rw [show B (r - 1) = 0 by rw [hB_eq (r - 1) le_rfl, Nat.cast_sub hr]; push_cast; ring,
    mul_zero, sub_zero, show ∑ i ∈ Ico (r - 1) m, z' i * (if r - 1 ≤ i then 1 else 0) =
    ∑ i ∈ Ico (r - 1) m, z' i from sum_congr rfl fun i hi ↦ by simp [(mem_Ico.mp hi).1]] at hparts
  rw [hparts, hB_eq m (by omega), show ∑ i ∈ Ico (r - 1) (m - 1), (z' i - z' (i + 1)) *
      ((i + 1 : ℝ) - ((r : ℝ) - 1)) =
      -∑ i ∈ Ico (r - 1) (m - 1), (z' (i + 1) - z' i) * B (i + 1) by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun i hi ↦ ?_
    rw [hB_eq (i + 1) (by have := (mem_Ico.mp hi).1; omega)]; push_cast; ring]; ring

private lemma sum_Ico_abel_parts (a z' : ℕ → ℝ) {r m : ℕ} (hrm : r - 1 < m)
    (hA0 : ∑ i ∈ range (r - 1), a i = 0) :
    ∑ j ∈ Ico (r - 1) m, a j * z' j = z' (m - 1) * (∑ i ∈ range m, a i) +
      ∑ j ∈ Ico (r - 1) (m - 1), (z' j - z' (j + 1)) * (∑ i ∈ range (j + 1), a i) := by
  have hparts := Finset.sum_Ico_by_parts z' a hrm
  simp only [smul_eq_mul] at hparts; rw [hA0, mul_zero, sub_zero] at hparts
  rw [show ∑ j ∈ Ico (r - 1) m, a j * z' j = ∑ j ∈ Ico (r - 1) m, z' j * a j from
    sum_congr rfl fun _ _ ↦ mul_comm _ _, hparts, sub_eq_add_neg,
    show -∑ i ∈ Ico (r - 1) (m - 1), (z' (i + 1) - z' i) * (∑ k ∈ range (i + 1), a k) =
      ∑ i ∈ Ico (r - 1) (m - 1), (z' i - z' (i + 1)) * (∑ k ∈ range (i + 1), a k) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]

private lemma star_prefix_prod_le {r m : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r (Fin m)}
    {z : Fin m → ℝ} (hz_anti : Antitone z) (hz_nn : ∀ i, 0 ≤ z i)
    {e : Finset (Fin m)} (he : e ∈ H.edges) (hne : e.Nonempty) :
    ∏ v ∈ e, z v ≤ (∏ i ∈ univ.filter (fun i : Fin m ↦ i.val < r - 1), z i) * z (e.max' hne) := by
  let j := e.max' hne; let e' := e.erase j; have hj : j ∈ e := max'_mem e hne
  have hm : r ≤ m := by
    have := card_le_univ e; rw [H.edge_card e he, Fintype.card_fin] at this; exact this
  have he'_card : #e' = r - 1 := by rw [card_erase_of_mem hj, H.edge_card e he]
  rw [← mul_prod_erase e z hj, mul_comm (z j)]; refine mul_le_mul_of_nonneg_right ?_ (hz_nn j)
  let φ : Fin (r - 1) ↪o Fin m := e'.orderEmbOfFin he'_card
  change ∏ v ∈ e', z v ≤ ∏ i ∈ univ.filter (fun i : Fin m ↦ i.val < r - 1), z i
  rw [(image_orderEmbOfFin_univ e' he'_card).symm, show univ.filter (fun i : Fin m ↦ i.val < r -
      1) =
      univ.image (fun k : Fin (r - 1) ↦ ⟨k.val, by omega⟩) by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hv ↦ ⟨⟨v.val, hv⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩,
    prod_image (f := z) (g := fun k ↦ φ k) (fun _ _ _ _ h ↦ φ.injective h),
    prod_image (f := z) (g := fun k : Fin (r - 1) ↦ (⟨k.val, by omega⟩ : Fin m))
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))]
  refine Finset.prod_le_prod₀ (fun k _ ↦ hz_nn (φ k)) fun k _ ↦ hz_anti ?_
  suffices hnat : ∀ t : ℕ, ∀ (ht : t < r - 1), t ≤ (φ ⟨t, ht⟩).val from hnat k.val k.isLt
  intro t; induction t with
  | zero => intro _; exact Nat.zero_le _
  | succ t ih => intro ht; exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
      (φ.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))))

private lemma card_fin_lt_eq {m k : ℕ} (hk : k ≤ m) :
    #(univ.filter fun v : Fin m ↦ v.val < k) = k := by
  rw [show #(univ.filter fun v : Fin m ↦ v.val < k) = #(range k) from card_bij (fun v _ ↦ v.val)
    (fun _ hv ↦ mem_range.mpr (mem_filter.mp hv).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun l hl ↦ ⟨⟨l, lt_of_lt_of_le (mem_range.mp hl) hk⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hl⟩, rfl⟩), card_range]

private lemma induce_lt_edges_part {r m : ℕ} (H : UniformHypergraph r (Fin m)) (hr : 2 ≤ r)
    (k : ℕ) :
    (H.induce (univ.filter fun v : Fin m ↦ v.val < k)).edges = (range k).biUnion
      fun l ↦ H.edges.filter fun e ↦ ∃ (hne : e.Nonempty), (e.max' hne).val = l := by
  ext e; simp only [mem_induce_edges_iff, mem_biUnion, mem_range, mem_filter]; constructor
  · rintro ⟨he, hesub⟩; have hne : e.Nonempty := by rw [← card_pos, H.edge_card e he]; omega
    exact ⟨(e.max' hne).val, (mem_filter.mp (hesub (max'_mem e hne))).2, he, hne, rfl⟩
  · rintro ⟨l, hl, he, hne, hlEq⟩; refine ⟨he, fun v hv ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hvle : v.val ≤ (e.max' hne).val := le_max' e v hv; omega

/-- **Star-replacement majorization**: for `2 ≤ r`, if `H` on `Fin m` satisfies the local sparsity
bound `#(H.induce V₀).edges ≤ #V₀ - r + 1` on every subset `V₀` of size `≥ r` and `z : Fin m → ℝ`
is antitone and nonnegative, then
`H.lagrangianPoly z ≤ ∑ j ∈ univ.filter (fun j : Fin m ↦ r - 1 ≤ j.1),`
`(∏ i ∈ univ.filter (fun i : Fin m ↦ i.1 < r - 1), z i) * z j`. -/
theorem lagrangianPoly_le_star_of_sparse {r m : ℕ} (hr : 2 ≤ r) (H : UniformHypergraph r (Fin m))
    (hsparse : ∀ V₀ : Finset (Fin m), r ≤ #V₀ → #(H.induce V₀).edges ≤ #V₀ - r + 1)
    {z : Fin m → ℝ} (hz_anti : Antitone z) (hz_nonneg : ∀ i, 0 ≤ z i) :
    H.lagrangianPoly z ≤
      ∑ j ∈ univ.filter (fun j : Fin m ↦ r - 1 ≤ j.val),
        (∏ i ∈ univ.filter (fun i : Fin m ↦ i.val < r - 1), z i) * z j := by
  by_cases hm : m < r
  · have hH0 : H.edges = ∅ := by
      ext e; simp only [notMem_empty, iff_false]; intro he
      have hc := H.edge_card e he; have hle := card_le_univ e; rw [Fintype.card_fin] at hle; omega
    rw [lagrangianPoly_def, hH0, show univ.filter (fun j : Fin m ↦ r - 1 ≤ j.val) = ∅ by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega,
      sum_empty, sum_empty]
  · push Not at hm
    let P : ℝ := ∏ i ∈ univ.filter (fun i : Fin m ↦ i.val < r - 1), z i
    have hP : 0 ≤ P := prod_nonneg fun i _ ↦ hz_nonneg i
    have hmax_ge : ∀ e ∈ H.edges, ∀ (hne : e.Nonempty), r - 1 ≤ (e.max' hne).val :=
        fun e he hne ↦ by
      let j := e.max' hne
      have hle := card_le_card (show e ⊆ univ.filter fun v : Fin m ↦ v.val < j.val + 1 from
        fun v hv ↦ mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_le (le_max' e v hv)⟩)
      rw [H.edge_card e he, card_fin_lt_eq (Nat.succ_le_of_lt j.isLt)] at hle; omega
    let a : ℕ → ℝ := fun j ↦
      if hj : j < m then (#(H.edges.filter fun e ↦ ∃ (hne : e.Nonempty), (e.max' hne).val = j) : ℝ)
      else 0
    let A : ℕ → ℝ := fun k ↦ ∑ l ∈ range k, a l
    have hdisj : ∀ s : Finset ℕ, Set.PairwiseDisjoint (s : Set ℕ) fun l ↦
        H.edges.filter fun e ↦ ∃ (hne : e.Nonempty), (e.max' hne).val = l := fun _ _ _ _ _ hne ↦ by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro e he₁ he₂
      rcases (mem_filter.mp he₁).2 with ⟨_, h1⟩; rcases (mem_filter.mp he₂).2 with ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    have hA_bound : ∀ k : ℕ, r - 1 ≤ k → k ≤ m → A k ≤ (k : ℝ) - ((r : ℝ) - 1) := fun k hrk hkm ↦ by
      let V₀ : Finset (Fin m) := univ.filter fun v : Fin m ↦ v.val < k
      rw [show A k = (#(H.induce V₀).edges : ℝ) by
        rw [show (H.induce V₀).edges = (range k).biUnion fun l ↦ H.edges.filter fun e ↦
            ∃ (hne : e.Nonempty), (e.max' hne).val = l from induce_lt_edges_part H hr k,
          card_biUnion (hdisj (range k)), Nat.cast_sum]
        exact sum_congr rfl fun l hl ↦ by simp [a, lt_of_lt_of_le (mem_range.mp hl) hkm]]
      by_cases hk_r : k < r
      · rw [show (H.induce V₀).edges = ∅ by
            ext e; simp only [mem_induce_edges_iff, notMem_empty, iff_false, not_and]; intro he hsub
            have hle := card_le_card hsub; rw [H.edge_card e he, card_fin_lt_eq hkm] at hle; omega,
          card_empty, Nat.cast_zero, show k = r - 1 by omega, Nat.cast_sub (by omega : 1 ≤ r)]
        push_cast; ring_nf; exact le_rfl
      · have hsp := hsparse V₀ (by rw [card_fin_lt_eq hkm]; omega); rw [card_fin_lt_eq hkm] at hsp
        have hcast : (#(H.induce V₀).edges : ℝ) ≤ ((k - r + 1 : ℕ) : ℝ) := by exact_mod_cast hsp
        rw [Nat.cast_add, Nat.cast_sub (by omega : r ≤ k)] at hcast; push_cast at hcast; linarith
    have hA_zero : A (r - 1) = 0 := sum_eq_zero fun l hl ↦ by
      by_cases hlm : l < m
      · simp only [a, hlm, ↓reduceDIte, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
        intro e he ⟨hne, hmax⟩; have := mem_range.mp hl; linarith [hmax_ge e he hne]
      · simp [a, hlm]
    let z' : ℕ → ℝ := fun k ↦ if hk : k < m then z ⟨k, hk⟩ else 0
    let f_edge : Finset (Fin m) → ℝ := fun e ↦ if hne : e.Nonempty then P * z (e.max' hne) else 0
    have hsum_poly : H.lagrangianPoly z ≤ P * ∑ j ∈ Ico (r - 1) m, a j * z' j := by
      rw [lagrangianPoly_def]
      refine (sum_le_sum (g := f_edge) fun e he ↦ by
        have hne : e.Nonempty := by rw [← card_pos, H.edge_card e he]; omega
        rw [show f_edge e = P * z (e.max' hne) by dsimp only [f_edge]; split_ifs; rfl]
        exact star_prefix_prod_le hr hz_anti hz_nonneg he hne).trans_eq ?_
      rw [show H.edges = (Ico (r - 1) m).biUnion fun l ↦
          H.edges.filter fun e ↦ ∃ (hne : e.Nonempty), (e.max' hne).val = l by
        ext e; simp only [mem_biUnion, mem_Ico, mem_filter]
        exact ⟨fun he ↦ let hne : e.Nonempty := by rw [← card_pos, H.edge_card e he]; omega
            ⟨(e.max' hne).val, ⟨hmax_ge e he hne, (e.max' hne).isLt⟩, he, hne, rfl⟩,
          fun ⟨_, _, he, _⟩ ↦ he⟩, sum_biUnion (hdisj _), mul_sum]
      refine sum_congr rfl fun l hl ↦ ?_; have hlm : l < m := (mem_Ico.mp hl).2
      rw [sum_congr rfl (g := fun _ ↦ P * z' l) fun e he ↦ by
          rcases (mem_filter.mp he).2 with ⟨hne, hmax⟩
          rw [show f_edge e = P * z (e.max' hne) by dsimp only [f_edge]; split_ifs; rfl,
            show z' l = z ⟨l, hlm⟩ by dsimp only [z']; split_ifs; rfl]; congr 2; exact Fin.ext hmax,
        sum_const, nsmul_eq_mul, show a l = (#(H.edges.filter fun e ↦
          ∃ (hne : e.Nonempty), (e.max' hne).val = l) : ℝ) by dsimp only [a]; split_ifs; rfl]; ring
    have habel_le : z' (m - 1) * A m +
          ∑ j ∈ Ico (r - 1) (m - 1), (z' j - z' (j + 1)) * A (j + 1) ≤
        z' (m - 1) * ((m : ℝ) - ((r : ℝ) - 1)) +
          ∑ j ∈ Ico (r - 1) (m - 1), (z' j - z' (j + 1)) * ((j + 1 : ℝ) - ((r : ℝ) - 1)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (hA_bound m (by omega) le_rfl)
        (by simp [z', show m - 1 < m by omega, hz_nonneg])) (sum_le_sum fun j hj ↦ ?_)
      have hjm1 : j + 1 < m := by have := (mem_Ico.mp hj).2; omega
      exact mul_le_mul_of_nonneg_left (by
        have hb := hA_bound (j + 1) (by have := (mem_Ico.mp hj).1; omega) (by omega)
        push_cast at hb; exact hb) (by
        simp only [z', (by omega : j < m), hjm1, ↓reduceDIte, sub_nonneg]
        exact hz_anti (Fin.mk_le_mk.mpr (Nat.le_succ j)))
    calc H.lagrangianPoly z ≤ P * ∑ j ∈ Ico (r - 1) m, a j * z' j := hsum_poly
      _ = P * (z' (m - 1) * A m + ∑ j ∈ Ico (r - 1) (m - 1), (z' j - z' (j + 1)) * A (j + 1)) := by
          rw [sum_Ico_abel_parts a z' (by omega : r - 1 < m) hA_zero]
      _ ≤ P * (z' (m - 1) * ((m : ℝ) - ((r : ℝ) - 1)) +
            ∑ j ∈ Ico (r - 1) (m - 1), (z' j - z' (j + 1)) * ((j + 1 : ℝ) - ((r : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left habel_le hP
      _ = P * ∑ j ∈ Ico (r - 1) m, z' j := by
          rw [sum_Ico_const_sub_identity z' (by omega : 1 ≤ r) (by omega : r - 1 < m)]
      _ = ∑ j ∈ univ.filter (fun j : Fin m ↦ r - 1 ≤ j.val), P * z j := by
          rw [mul_sum]; exact sum_bij (fun k hk ↦ ⟨k, (mem_Ico.mp hk).2⟩)
            (fun _ hk ↦ mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hk).1⟩)
            (fun _ _ _ _ h ↦ congrArg Fin.val h)
            (fun j hj ↦ ⟨j.val, mem_Ico.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩, Fin.ext rfl⟩)
            (fun k hk ↦ by simp [z', (mem_Ico.mp hk).2])

end StarReplacement

end TauCeti.UniformHypergraph
