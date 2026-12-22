module

public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Combinatorics.Hypergraph.Linear
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import PaperLib.Combinatorics.Hypergraph.LinearTuran
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
import Mathlib.Analysis.MeanInequalities

/-!
# Spectral Shadow Bound and Clique-Expansion Embedding for Linear Uniform Hypergraphs

This module establishes two fundamental bridges between a linear `r`-uniform hypergraph `H`
(`2 ≤ r`) and its primal `2`-section (shadow graph) `H.primalGraph`.

## Main results

- `PaperLib.UniformHypergraph.spectralRadius_le_primalGraph_div`: spectral shadow inequality
  $\rho(H) \le \rho(G_2(H)) / (r - 1)$, proved via the nonnegative Perron–Frobenius eigenvector of
  the adjacency tensor of `H`, weighted AM–GM over the $\binom{r}{2}$ pairs in each hyperedge,
  linearity, and the Rayleigh bound on `H.primalGraph`.
- `PaperLib.UniformHypergraph.embeds_expansionHypergraph_top_of_dense_parts`: greedy
  clique-expansion embedding from an `m`-vertex expansion core (`m ≤ r + 1`) and `r + 1 - m` dense
  vertex classes with bounded cross-missing degree `dMiss` and `r * dMiss + (r + 1) ^ 5 < |D_i|`.
- `PaperLib.UniformHypergraph.not_completeEquipartiteGraph_isContained_primalGraph`: if
  `K_{r + 1}^+` does not embed into `H`, then `H.primalGraph` is `K_{r + 1}((r + 1)^5 + 1)`-free.

## References

- G. Gao, A. Chang, and Y. Hou, *Spectral radius on linear $r$-graphs without expanded
  $K_{r+1}$*, SIAM J. Discrete Math. 36 (2022), no. 2, 1000–1011.
* Jiang Zhou, Changjiang Bu, *Spectral characterizations of local structures of graphs and
  hypergraphs*, arXiv:2512.00896 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph
open scoped Matrix

namespace PaperLib.UniformHypergraph

/-! ### 1. Spectral Shadow Bound for Linear Uniform Hypergraphs -/

section SpectralShadow

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (a : ℝ) : (∏ i ∈ s, f i) ^ a = ∏ i ∈ s, (f i) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, Real.mul_rpow (hf x (mem_insert_self x s))
      (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma card_powersetCard_two_filter_mem {V : Type*} [DecidableEq V] {e : Finset V}
    {v : V} (hv : v ∈ e) : #((e.powersetCard 2).filter fun p ↦ v ∈ p) = #e - 1 := by
  have hbij : (e.powersetCard 2).filter (fun p ↦ v ∈ p) =
      (e.erase v).image (fun w ↦ ({v, w} : Finset V)) := by
    ext p; simp only [mem_filter, mem_powersetCard, mem_image, mem_erase]
    constructor
    · rintro ⟨⟨hpe, hp2⟩, hvp⟩
      rcases card_eq_two.mp hp2 with ⟨a, b, hab, rfl⟩
      rcases (by simpa using hvp : v = a ∨ v = b) with rfl | rfl
      · exact ⟨b, ⟨hab.symm, hpe (by simp)⟩, rfl⟩
      · exact ⟨a, ⟨hab, hpe (by simp)⟩, pair_comm v a⟩
    · rintro ⟨w, ⟨hwv, hwe⟩, rfl⟩
      refine ⟨⟨fun z hz ↦ ?_, card_pair hwv.symm⟩, by simp⟩
      rcases (by simpa using hz : z = v ∨ z = w) with rfl | rfl <;> assumption
  rw [hbij, card_image_of_injOn, card_erase_of_mem hv]
  intro w₁ hw₁ w₂ _ hEq
  dsimp only at hEq
  have hmem : w₁ ∈ ({v, w₂} : Finset V) := by rw [← hEq]; simp
  exact (by simpa using hmem : w₁ = v ∨ w₁ = w₂).resolve_left (mem_erase.mp hw₁).1

private lemma prod_powersetCard_two {V : Type*} (e : Finset V) (y : V → ℝ) :
    ∏ p ∈ e.powersetCard 2, ∏ v ∈ p, y v = ∏ v ∈ e, y v ^ (#e - 1) := by
  classical
  have h1 : ∀ p ∈ e.powersetCard 2,
      ∏ v ∈ p, y v = ∏ v ∈ e, if v ∈ p then y v else 1 := fun p hp ↦ by
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hp).1]
  rw [prod_congr rfl h1, prod_comm]
  refine prod_congr rfl fun v hv ↦ ?_
  rw [← prod_filter, prod_const, card_powersetCard_two_filter_mem hv]

private lemma choose_two_real_eq {r : ℕ} (hr : 2 ≤ r) :
    (r.choose 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  have h2 : 2 * r.choose 2 = r * (r - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]
  have h2r : (2 : ℝ) * (r.choose 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    have hcast : ((2 * r.choose 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hcast; exact hcast
  linarith

private lemma prod_edge_le_sum_pairs {V : Type*} {r : ℕ} (hr : 2 ≤ r)
    {e : Finset V} (he : #e = r) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    ∏ v ∈ e, x v ≤
      ((r.choose 2 : ℝ)⁻¹) *
        ∑ p ∈ e.powersetCard 2, ∏ v ∈ p, (x v) ^ ((r : ℝ) / 2) := by
  classical
  let y : V → ℝ := fun v ↦ (x v) ^ ((r : ℝ) / 2)
  have hy : ∀ v, 0 ≤ y v := fun v ↦ Real.rpow_nonneg (hx v) _
  let P := e.powersetCard 2
  let c : ℝ := (r.choose 2 : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hP_card : (#P : ℝ) = c := by simp [P, c, he]
  have hamgm := Real.geom_mean_le_arith_mean_weighted P (fun _ ↦ c⁻¹) (fun p ↦ ∏ v ∈ p, y v)
    (fun _ _ ↦ inv_nonneg.mpr hc_pos.le)
    (by rw [sum_const, nsmul_eq_mul, hP_card, mul_inv_cancel₀ hc_pos.ne'])
    (fun p _ ↦ prod_nonneg fun v _ ↦ hy v)
  have hlhs : ∏ p ∈ P, (∏ v ∈ p, y v) ^ c⁻¹ = ∏ v ∈ e, x v := by
    rw [← finset_prod_rpow P _ (fun p _ ↦ prod_nonneg fun v _ ↦ hy v),
      prod_powersetCard_two e y, he,
      finset_prod_rpow e _ (fun v _ ↦ pow_nonneg (hy v) _)]
    refine prod_congr rfl fun v _ ↦ ?_
    have hexp : ((r : ℝ) / 2) * ((r - 1 : ℕ) : ℝ) * c⁻¹ = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, show c = (r : ℝ) * ((r : ℝ) - 1) / 2
        from choose_two_real_eq hr]
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    calc
      (y v ^ (r - 1)) ^ c⁻¹
          = ((x v ^ ((r : ℝ) / 2)) ^ ((r - 1 : ℕ) : ℝ)) ^ c⁻¹ := by rw [Real.rpow_natCast]
      _ = (x v ^ (((r : ℝ) / 2) * ((r - 1 : ℕ) : ℝ))) ^ c⁻¹ := by rw [← Real.rpow_mul (hx v)]
      _ = x v ^ (((r : ℝ) / 2) * ((r - 1 : ℕ) : ℝ) * c⁻¹) := by rw [← Real.rpow_mul (hx v)]
      _ = x v := by rw [hexp, Real.rpow_one]
  calc
    ∏ v ∈ e, x v = ∏ p ∈ P, (∏ v ∈ p, y v) ^ c⁻¹ := hlhs.symm
    _ ≤ ∑ p ∈ P, c⁻¹ * ∏ v ∈ p, y v := hamgm
    _ = c⁻¹ * ∑ p ∈ P, ∏ v ∈ p, y v := (mul_sum P _ c⁻¹).symm

private lemma two_mul_sum_powersetCard_two {V : Type*} (e : Finset V) (y : V → ℝ) :
    2 * ∑ p ∈ e.powersetCard 2, ∏ w ∈ p, y w = ∑ uv ∈ e.offDiag, y uv.1 * y uv.2 := by
  classical
  have hmap : ∀ uv ∈ e.offDiag, ({uv.1, uv.2} : Finset V) ∈ e.powersetCard 2 := by
    intro uv huv; rcases mem_offDiag.mp huv with ⟨hu, hv, hne⟩
    refine mem_powersetCard.mpr ⟨fun w hw ↦ ?_, card_pair hne⟩
    rcases (by simpa using hw : w = uv.1 ∨ w = uv.2) with rfl | rfl <;> assumption
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rcases mem_powersetCard.mp hp with ⟨hpe, hp2⟩
  rcases card_eq_two.mp hp2 with ⟨a, b, hab, rfl⟩
  have hfib : (e.offDiag.filter fun uv ↦ ({uv.1, uv.2} : Finset V) = {a, b}) =
      {(a, b), (b, a)} := by
    ext ⟨u, v⟩; simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, huv⟩, hEq⟩
      have hu : u = a ∨ u = b := by
        have h : u ∈ ({a, b} : Finset V) := by rw [← hEq]; simp
        simpa using h
      have hv : v = a ∨ v = b := by
        have h : v ∈ ({a, b} : Finset V) := by rw [← hEq]; simp
        simpa using h
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (huv rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hpe (by simp), hpe (by simp), hab⟩, rfl⟩
      · exact ⟨⟨hpe (by simp), hpe (by simp), hab.symm⟩, pair_comm u v⟩
  rw [hfib, sum_pair (fun h ↦ hab (Prod.mk.inj h).1), prod_pair hab]; ring

private lemma two_mul_sum_pairs_eq_dotProduct_adjMatrix_mulVec {V : Type*} [Fintype V]
    {r : ℕ} {H : UniformHypergraph r V} [DecidableRel H.primalGraph.Adj]
    (hlin : H.IsLinear) (y : V → ℝ) :
    2 * ∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, ∏ w ∈ p, y w =
      y ⬝ᵥ (H.primalGraph.adjMatrix ℝ *ᵥ y) := by
  classical
  have hdisj : (H.edges : Set (Finset V)).PairwiseDisjoint Finset.offDiag := by
    intro e₁ he₁ e₂ he₂ hne; refine disjoint_left.mpr fun uv huv₁ huv₂ ↦ ?_
    rcases mem_offDiag.mp huv₁ with ⟨hu₁, hv₁, huv⟩
    rcases mem_offDiag.mp huv₂ with ⟨hu₂, hv₂, _⟩
    exact hne (hlin.eq_of_pair_subset he₁ he₂ huv hu₁ hv₁ hu₂ hv₂)
  have hbi : H.edges.biUnion Finset.offDiag =
      univ.filter fun uv : V × V ↦ H.primalGraph.Adj uv.1 uv.2 := by
    ext ⟨u, v⟩; simp only [mem_biUnion, mem_offDiag, mem_filter, mem_univ, true_and,
      primalGraph_adj]
    exact ⟨fun ⟨e, he, hu, hv, huv⟩ ↦ ⟨huv, e, he, hu, hv⟩,
      fun ⟨huv, e, he, hu, hv⟩ ↦ ⟨e, he, hu, hv, huv⟩⟩
  have hdot : y ⬝ᵥ (H.primalGraph.adjMatrix ℝ *ᵥ y) =
      ∑ uv ∈ univ.filter fun uv : V × V ↦ H.primalGraph.Adj uv.1 uv.2, y uv.1 * y uv.2 := by
    calc
      y ⬝ᵥ (H.primalGraph.adjMatrix ℝ *ᵥ y)
          = ∑ u : V, ∑ v : V, if H.primalGraph.Adj u v then y u * y v else 0 := by
        rw [dotProduct]
        refine sum_congr rfl fun u _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, mul_sum]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> ring
      _ = ∑ uv : V × V, if H.primalGraph.Adj uv.1 uv.2 then y uv.1 * y uv.2 else 0 :=
          (Fintype.sum_prod_type' _).symm
      _ = ∑ uv ∈ univ.filter fun uv : V × V ↦ H.primalGraph.Adj uv.1 uv.2, y uv.1 * y uv.2 :=
          (sum_filter _ _).symm
  calc
    2 * ∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, ∏ w ∈ p, y w
        = ∑ e ∈ H.edges, 2 * ∑ p ∈ e.powersetCard 2, ∏ w ∈ p, y w := mul_sum H.edges _ 2
    _ = ∑ e ∈ H.edges, ∑ uv ∈ e.offDiag, y uv.1 * y uv.2 :=
        sum_congr rfl fun e _ ↦ two_mul_sum_powersetCard_two e y
    _ = ∑ uv ∈ H.edges.biUnion Finset.offDiag, y uv.1 * y uv.2 := (sum_biUnion hdisj).symm
    _ = y ⬝ᵥ (H.primalGraph.adjMatrix ℝ *ᵥ y) := by rw [hbi, ← hdot]

private lemma spectralRadius_toHypergraph_isEmpty {V : Type*} [Fintype V] [IsEmpty V] {r : ℕ}
    (H : UniformHypergraph r V) : H.toHypergraph.spectralRadius r = 0 := by
  rw [Hypergraph.spectralRadius_def, Hypermatrix.spectralRadius_def]
  have hempty : { t : ℝ | ∃ μ : ℂ, Hypermatrix.IsEigenvalue (R := ℂ)
      (Hypermatrix.toComplex (H.toHypergraph.adjTensor r)) μ ∧ t = ‖μ‖ } = ∅ := by
    ext t; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨μ, ⟨z, hz, _⟩, _⟩; exact hz (Subsingleton.elim z 0)
  rw [hempty, Real.sSup_empty]

/-- **Spectral shadow inequality for linear uniform hypergraphs**: for every linear `r`-uniform
hypergraph `H` (`2 ≤ r`) on a finite vertex type `V`, the adjacency tensor spectral radius of `H`
is bounded above by `1 / (r - 1)` times the adjacency spectral radius of its primal `2`-section
`H.primalGraph`. -/
theorem spectralRadius_le_primalGraph_div {V : Type*} [Fintype V] {r : ℕ}
    (hr : 2 ≤ r) {H : UniformHypergraph r V} [DecidableRel H.primalGraph.Adj]
    (hlin : H.IsLinear) :
    H.toHypergraph.spectralRadius r ≤ H.primalGraph.adjSpectralRadius / ((r : ℝ) - 1) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectralRadius_toHypergraph_isEmpty H, SimpleGraph.adjSpectralRadius_isEmpty, zero_div]
  · let A := H.toHypergraph.adjTensor r
    let x := Hypermatrix.principalEigenvector hr A
    have hx_sph := Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr A
    rw [Hypermatrix.unitSphereNonneg_def] at hx_sph
    rcases hx_sph with ⟨hx_nonneg, hx_norm⟩
    have hedges_eq : H.toHypergraph.edgeFinset = H.edges := by
      ext e; simp [Hypergraph.mem_edgeFinset]
    have hρ : H.toHypergraph.spectralRadius r = (r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v := by
      rw [Hypergraph.spectralRadius_def,
        Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr
          (H.toHypergraph.isSymmetric_adjTensor r) (H.toHypergraph.isNonneg_adjTensor r),
        Hypergraph.eval_adjTensor (by omega) H.isUniform_toHypergraph x, hedges_eq]
    let y : V → ℝ := fun v ↦ (x v) ^ ((r : ℝ) / 2)
    have hy_dot : y ⬝ᵥ y = 1 := by
      rw [dotProduct, ← hx_norm]; refine sum_congr rfl fun v _ ↦ ?_
      calc
        y v * y v = (y v) ^ (2 : ℕ) := (sq (y v)).symm
        _ = (y v) ^ (2 : ℝ) := (Real.rpow_natCast (y v) 2).symm
        _ = (x v) ^ (((r : ℝ) / 2) * 2) := (Real.rpow_mul (hx_nonneg v) ((r : ℝ) / 2) 2).symm
        _ = (x v) ^ r := by rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    have hsum_le : ∑ e ∈ H.edges, ∏ v ∈ e, x v ≤
        ((r.choose 2 : ℝ)⁻¹) * ∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, ∏ v ∈ p, y v := by
      rw [mul_sum]
      exact sum_le_sum fun e he ↦ prod_edge_le_sum_pairs hr (H.edge_card e he) hx_nonneg
    have hpair_le : ∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, ∏ v ∈ p, y v ≤
        (1 / 2) * H.primalGraph.adjSpectralRadius := by
      have h2 := two_mul_sum_pairs_eq_dotProduct_adjMatrix_mulVec hlin y
      have hray : y ⬝ᵥ (H.primalGraph.adjMatrix ℝ *ᵥ y) ≤ H.primalGraph.adjSpectralRadius := by
        simpa [hy_dot] using SimpleGraph.adjSpectralRadius_dotProduct_mulVec_le H.primalGraph y
      linarith
    have hcoef : (r : ℝ) * ((r.choose 2 : ℝ)⁻¹ * (1 / 2)) = ((r : ℝ) - 1)⁻¹ := by
      rw [choose_two_real_eq hr]
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    have hc_pos : 0 < (r.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
    calc
      H.toHypergraph.spectralRadius r = (r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v := hρ
      _ ≤ (r : ℝ) * (((r.choose 2 : ℝ)⁻¹) *
            ∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, ∏ v ∈ p, y v) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg r)
      _ ≤ (r : ℝ) * (((r.choose 2 : ℝ)⁻¹) * ((1 / 2) * H.primalGraph.adjSpectralRadius)) := by
          gcongr
      _ = ((r : ℝ) * ((r.choose 2 : ℝ)⁻¹ * (1 / 2))) * H.primalGraph.adjSpectralRadius := by ring
      _ = H.primalGraph.adjSpectralRadius / ((r : ℝ) - 1) := by rw [hcoef]; ring

end SpectralShadow

/-! ### 2. Greedy Clique-Expansion Embedding into Linear Uniform Hypergraphs -/

section ExpansionEmbedding

private structure IsExpansionCore {V : Type*} [DecidableEq V] {r k : ℕ}
    (H : UniformHypergraph r V) (v : Fin k → V) : Prop where
  inj : Function.Injective v
  adj : ∀ a b : Fin k, a ≠ b → H.primalGraph.Adj (v a) (v b)
  disj : ∀ (a₁ b₁ a₂ b₂ : Fin k), a₁ < b₁ → a₂ < b₂ → (a₁, b₁) ≠ (a₂, b₂) →
    ∀ e₁ ∈ H.edges, v a₁ ∈ e₁ → v b₁ ∈ e₁ →
    ∀ e₂ ∈ H.edges, v a₂ ∈ e₂ → v b₂ ∈ e₂ →
    Disjoint (e₁ \ {v a₁, v b₁}) (e₂ \ {v a₂, v b₂})
  priv : ∀ (a b c : Fin k), a < b →
    ∀ e ∈ H.edges, v a ∈ e → v b ∈ e → v c ∈ e → c = a ∨ c = b

private lemma isExpansionCore_cast {V : Type*} [DecidableEq V] {r k₁ k₂ : ℕ}
    {H : UniformHypergraph r V} {v : Fin k₁ → V} (hv : IsExpansionCore H v) (hk : k₁ = k₂) :
    IsExpansionCore H (fun i : Fin k₂ ↦ v (Fin.cast hk.symm i)) := by subst hk; exact hv

private lemma isExpansionCore_extend {V : Type*} [DecidableEq V] {r k : ℕ}
    (hk : k ≤ r) {H : UniformHypergraph r V} (hlin : H.IsLinear)
    {v : Fin k → V} (hv : IsExpansionCore H v)
    {S M : Finset V} (hM_adj : ∀ w ∈ S, w ∉ M → ∀ i : Fin k, H.primalGraph.Adj (v i) w)
    (hcard : #M + (r + 1) ^ 5 < #S) :
    ∃ w ∈ S, IsExpansionCore H (Fin.snoc v w) := by
  let U : Finset V :=
    (univ.image v) ∪ univ.biUnion fun p : Fin k × Fin k ↦
      if h : p.1 < p.2 then hlin.uniqueEdge (hv.adj p.1 p.2 h.ne) else ∅
  have hv_mem_U : ∀ i : Fin k, v i ∈ U := fun i ↦
    mem_union_left _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
  have hedge_sub_U : ∀ (a b : Fin k), a < b → ∀ e ∈ H.edges, v a ∈ e → v b ∈ e → e ⊆ U := by
    intro a b hab e he ha hb z hz
    rw [(hlin.eq_uniqueEdge_iff (hv.adj a b hab.ne) he).mp ⟨ha, hb⟩] at hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨(a, b), mem_univ _, by simpa [hab] using hz⟩)
  have hU_card : #U ≤ (r + 1) ^ 3 := by
    have h1 : #(univ.image v) ≤ k := card_image_le.trans (by simp)
    have h2 : #(univ.biUnion fun p : Fin k × Fin k ↦
        if h : p.1 < p.2 then hlin.uniqueEdge (hv.adj p.1 p.2 h.ne) else ∅) ≤ k * k * r :=
      card_biUnion_le.trans <| (sum_le_sum fun p _ ↦ by
        split_ifs with h
        · exact (H.edge_card _ (hlin.uniqueEdge_mem _)).le
        · simp).trans (by simp [mul_assoc])
    have h3 : #U ≤ k + k * k * r := (card_union_le _ _).trans (Nat.add_le_add h1 h2)
    have h4 : k * k * r ≤ r * r * r := Nat.mul_le_mul_right r (Nat.mul_le_mul hk hk)
    have hexp : (r + 1) ^ 3 = r * r * r + 3 * r * r + 3 * r + 1 := by ring
    omega
  let F : Finset V :=
    U ∪ univ.biUnion fun i : Fin k ↦ U.biUnion fun u ↦
      (H.edges.filter fun e ↦ v i ∈ e ∧ u ∈ e ∧ v i ≠ u).biUnion id
  have hF_card : #F ≤ (r + 1) ^ 5 := by
    have hpair : ∀ (i : Fin k) (u : V),
        #((H.edges.filter fun e ↦ v i ∈ e ∧ u ∈ e ∧ v i ≠ u).biUnion id) ≤ r := by
      intro i u; let Eiu := H.edges.filter fun e ↦ v i ∈ e ∧ u ∈ e ∧ v i ≠ u
      have hEiu_le : #Eiu ≤ 1 := card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
        simp only [Eiu, mem_filter] at he₁ he₂
        exact hlin.eq_of_pair_subset he₁.1 he₂.1 he₁.2.2.2 he₁.2.1 he₁.2.2.1 he₂.2.1 he₂.2.2.1
      calc
        #(Eiu.biUnion id) ≤ ∑ e ∈ Eiu, #e := card_biUnion_le
        _ = #Eiu * r := by
          rw [sum_congr rfl fun e he ↦ H.edge_card e (mem_filter.mp he).1, sum_const, smul_eq_mul]
        _ ≤ 1 * r := Nat.mul_le_mul_right r hEiu_le
        _ = r := one_mul r
    have hbi : #(univ.biUnion fun i : Fin k ↦ U.biUnion fun u ↦
        (H.edges.filter fun e ↦ v i ∈ e ∧ u ∈ e ∧ v i ≠ u).biUnion id) ≤ k * (#U * r) :=
      card_biUnion_le.trans <| (sum_le_sum fun _ _ ↦ card_biUnion_le).trans <|
        (sum_le_sum fun i _ ↦ sum_le_sum fun u _ ↦ hpair i u).trans (by simp)
    have hkr : 1 + k * r ≤ (r + 1) ^ 2 := by
      have h1 : k * r ≤ r * r := Nat.mul_le_mul_right r hk
      have h2 : (r + 1) ^ 2 = r * r + 2 * r + 1 := by ring
      omega
    calc
      #F ≤ #U + k * (#U * r) := (card_union_le _ _).trans (Nat.add_le_add_left hbi _)
      _ = #U * (1 + k * r) := by ring
      _ ≤ (r + 1) ^ 3 * (r + 1) ^ 2 := Nat.mul_le_mul hU_card hkr
      _ = (r + 1) ^ 5 := by ring
  obtain ⟨w, hw⟩ : (S \ (M ∪ F)).Nonempty := by
    rw [← card_pos]
    have hsub := le_card_sdiff (M ∪ F) S
    have hMF := (card_union_le M F).trans (Nat.add_le_add_left hF_card _)
    omega
  rcases mem_sdiff.mp hw with ⟨hwS, hwMF⟩
  have hwM : w ∉ M := fun h ↦ hwMF (mem_union_left F h)
  have hwF : w ∉ F := fun h ↦ hwMF (mem_union_right M h)
  have hwU : w ∉ U := fun h ↦ hwF (mem_union_left _ h)
  have hkey : ∀ (i : Fin k) (e : Finset V), e ∈ H.edges → v i ∈ e → w ∈ e →
      ∀ u ∈ U, u ∈ e → u = v i := by
    intro i e he hvi hwe u huU hue; by_contra hne
    exact hwF (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨u, huU,
      mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hvi, hue, Ne.symm hne⟩, hwe⟩⟩⟩))
  refine ⟨w, hwS, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b' =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact (hwU (hab ▸ hv_mem_U b')).elim
    | cast a' =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact (hwU (hab ▸ hv_mem_U a')).elim
      | cast b' =>
        simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hv.inj hab)
  · intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact (hab rfl).elim
      | cast b' => simpa using (hM_adj w hwS hwM b').symm
    | cast a' =>
      induction b using Fin.lastCases with
      | last => simpa using hM_adj w hwS hwM a'
      | cast b' => simpa using hv.adj a' b' (fun h ↦ hab (congrArg Fin.castSucc h))
  · intro a₁ b₁ a₂ b₂ h₁ h₂ hne e₁ he₁ ha₁ hb₁ e₂ he₂ ha₂ hb₂
    induction a₁ using Fin.lastCases with
    | last => exact (not_lt.mpr (Fin.le_last b₁) h₁).elim
    | cast a₁' =>
      induction a₂ using Fin.lastCases with
      | last => exact (not_lt.mpr (Fin.le_last b₂) h₂).elim
      | cast a₂' =>
        induction b₁ using Fin.lastCases with
        | last =>
          induction b₂ using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at ha₁ hb₁ ha₂ hb₂ ⊢
            have ha_ne : a₁' ≠ a₂' := fun h ↦ hne (by simp [h])
            refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
            rcases mem_sdiff.mp hz₁ with ⟨hze₁, hzn₁⟩; rcases mem_sdiff.mp hz₂ with ⟨hze₂, _⟩
            have heq : e₁ = e₂ :=
              hlin.eq_of_pair_subset he₁ he₂ (fun h ↦ hzn₁ (by simp [h])) hze₁ hb₁ hze₂ hb₂
            exact ha_ne (hv.inj (hkey a₁' e₁ he₁ ha₁ hb₁ (v a₂') (hv_mem_U a₂') (heq ▸ ha₂))).symm
          | cast b₂' =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at ha₁ hb₁ ha₂ hb₂ ⊢
            have he₂U := hedge_sub_U a₂' b₂' (Fin.castSucc_lt_castSucc_iff.mp h₂) e₂ he₂ ha₂ hb₂
            refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
            rcases mem_sdiff.mp hz₁ with ⟨hze₁, hzn₁⟩; rcases mem_sdiff.mp hz₂ with ⟨hze₂, _⟩
            exact hzn₁ (by simp [hkey a₁' e₁ he₁ ha₁ hb₁ z (he₂U hze₂) hze₁])
        | cast b₁' =>
          induction b₂ using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at ha₁ hb₁ ha₂ hb₂ ⊢
            have he₁U := hedge_sub_U a₁' b₁' (Fin.castSucc_lt_castSucc_iff.mp h₁) e₁ he₁ ha₁ hb₁
            refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
            rcases mem_sdiff.mp hz₁ with ⟨hze₁, _⟩; rcases mem_sdiff.mp hz₂ with ⟨hze₂, hzn₂⟩
            exact hzn₂ (by simp [hkey a₂' e₂ he₂ ha₂ hb₂ z (he₁U hze₁) hze₂])
          | cast b₂' =>
            simp only [Fin.snoc_castSucc] at ha₁ hb₁ ha₂ hb₂ ⊢
            refine hv.disj a₁' b₁' a₂' b₂' (Fin.castSucc_lt_castSucc_iff.mp h₁)
              (Fin.castSucc_lt_castSucc_iff.mp h₂) (fun h ↦ ?_) e₁ he₁ ha₁ hb₁ e₂ he₂ ha₂ hb₂
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne rfl
  · intro a b c hab e he ha hb hc
    induction a using Fin.lastCases with
    | last => exact (not_lt.mpr (Fin.le_last b) hab).elim
    | cast a' =>
      induction b using Fin.lastCases with
      | last =>
        induction c using Fin.lastCases with
        | last => exact Or.inr rfl
        | cast c' =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at ha hb hc
          exact Or.inl (congrArg Fin.castSucc (hv.inj (hkey a' e he ha hb (v c') (hv_mem_U c') hc)))
      | cast b' =>
        have hab_lt : a' < b' := Fin.castSucc_lt_castSucc_iff.mp hab
        simp only [Fin.snoc_castSucc] at ha hb
        have heU := hedge_sub_U a' b' hab_lt e he ha hb
        induction c using Fin.lastCases with
        | last => exact (hwU (heU (by simpa using hc))).elim
        | cast c' =>
          simp only [Fin.snoc_castSucc] at hc
          rcases hv.priv a' b' c' hab_lt e he ha hb hc with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl

private lemma embeds_expansionHypergraph_top_of_isExpansionCore {V : Type*} [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) {H : UniformHypergraph r V} (hlin : H.IsLinear)
    {v : Fin (r + 1) → V} (hv : IsExpansionCore H v) :
    (graphExpansion (⊤ : SimpleGraph (Fin (r + 1))) r hr).Embeds H := by
  let G : SimpleGraph (Fin (r + 1)) := ⊤
  have hne_finset : ∀ eG : G.edgeSet, eG.val.toFinset.Nonempty := by
    rintro ⟨s, _⟩; induction s using Sym2.ind with | _ a b => exact ⟨a, by simp⟩
  let lo : G.edgeSet → Fin (r + 1) := fun eG ↦ eG.val.toFinset.min' (hne_finset eG)
  let hi : G.edgeSet → Fin (r + 1) := fun eG ↦ eG.val.toFinset.max' (hne_finset eG)
  have hlo_lt_hi : ∀ eG : G.edgeSet, lo eG < hi eG := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      refine lt_of_le_of_ne (min'_le _ _ (max'_mem _ _)) fun hEq ↦
        (SimpleGraph.top_adj a b).mp (G.mem_edgeSet.mp hs) ?_
      exact le_antisymm ((le_max' _ a (by simp)).trans (hEq.symm.le.trans (min'_le _ b (by simp))))
        ((le_max' _ b (by simp)).trans (hEq.symm.le.trans (min'_le _ a (by simp))))
  have htoFinset_eq : ∀ eG : G.edgeSet, eG.val.toFinset = {lo eG, hi eG} := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hsub : {lo ⟨s(a, b), hs⟩, hi ⟨s(a, b), hs⟩} ⊆ s(a, b).toFinset := fun x hx ↦ by
        rcases (by simpa using hx : x = lo ⟨s(a, b), hs⟩ ∨ x = hi ⟨s(a, b), hs⟩) with rfl | rfl
        exacts [min'_mem _ _, max'_mem _ _]
      have hc1 : #{lo ⟨s(a, b), hs⟩, hi ⟨s(a, b), hs⟩} = 2 := card_pair (hlo_lt_hi ⟨s(a, b), hs⟩).ne
      have hc2 : #s(a, b).toFinset = 2 := by
        rw [show s(a, b).toFinset = {a, b} by ext x; simp,
          card_pair ((SimpleGraph.top_adj a b).mp (G.mem_edgeSet.mp hs))]
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
  have hpairs_inj : Function.Injective fun eG : G.edgeSet ↦ (lo eG, hi eG) := fun e₁ e₂ hEq ↦ by
    rcases Prod.mk.inj hEq with ⟨hlo, hhi⟩
    have hset : e₁.val.toFinset = e₂.val.toFinset := by
      rw [htoFinset_eq e₁, htoFinset_eq e₂, hlo, hhi]
    exact Subtype.ext (Sym2.ext fun x ↦ by
      simpa only [Sym2.mem_toFinset] using iff_of_eq (congrArg (x ∈ ·) hset))
  let edgeOf : G.edgeSet → Finset V :=
    fun eG ↦ hlin.uniqueEdge (hv.adj (lo eG) (hi eG) (hlo_lt_hi eG).ne)
  let privOf : G.edgeSet → Finset V := fun eG ↦ edgeOf eG \ {v (lo eG), v (hi eG)}
  have hpriv_card : ∀ eG : G.edgeSet, #(privOf eG) = r - 2 := fun eG ↦ by
    have hsub : {v (lo eG), v (hi eG)} ⊆ edgeOf eG := fun x hx ↦ by
      rcases (by simpa using hx : x = v (lo eG) ∨ x = v (hi eG)) with rfl | rfl
      · exact hlin.left_mem_uniqueEdge _
      · exact hlin.right_mem_uniqueEdge _
    rw [card_sdiff_of_subset hsub, H.edge_card _ (hlin.uniqueEdge_mem _),
      card_pair (hv.inj.ne (hlo_lt_hi eG).ne)]
  let ePriv : ∀ eG : G.edgeSet, Fin (r - 2) ≃ privOf eG :=
    fun eG ↦ (equivFinOfCardEq (hpriv_card eG)).symm
  let f : Fin (r + 1) ⊕ G.edgeSet × Fin (r - 2) → V := Sum.elim v fun p ↦ (ePriv p.1 p.2).val
  have hnot_core : ∀ (i : Fin (r + 1)) (eG : G.edgeSet), v i ∉ privOf eG := fun i eG hmem ↦ by
    rcases mem_sdiff.mp hmem with ⟨hmem_e, hnot_end⟩
    rcases hv.priv (lo eG) (hi eG) i (hlo_lt_hi eG) (edgeOf eG) (hlin.uniqueEdge_mem _)
      (hlin.left_mem_uniqueEdge _) (hlin.right_mem_uniqueEdge _) hmem_e with rfl | rfl <;>
      exact hnot_end (by simp)
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨?_, isHom_iff.mpr ?_⟩⟩
  · intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (hv.inj hxy)
      | inr q =>
        dsimp only [f, Sum.elim] at hxy
        exact (hnot_core i q.1 (hxy ▸ (ePriv q.1 q.2).property)).elim
    | inr p =>
      cases y with
      | inl j =>
        dsimp only [f, Sum.elim] at hxy
        exact (hnot_core j p.1 (hxy.symm ▸ (ePriv p.1 p.2).property)).elim
      | inr q =>
        dsimp only [f, Sum.elim] at hxy
        have hpq : p.1 = q.1 := by
          by_contra hne
          have hdisj := hv.disj (lo p.1) (hi p.1) (lo q.1) (hi q.1) (hlo_lt_hi p.1) (hlo_lt_hi q.1)
            (hpairs_inj.ne hne) (edgeOf p.1) (hlin.uniqueEdge_mem _) (hlin.left_mem_uniqueEdge _)
            (hlin.right_mem_uniqueEdge _) (edgeOf q.1) (hlin.uniqueEdge_mem _)
            (hlin.left_mem_uniqueEdge _) (hlin.right_mem_uniqueEdge _)
          exact disjoint_left.mp hdisj (ePriv p.1 p.2).property (hxy ▸ (ePriv q.1 q.2).property)
        rcases p with ⟨e₁, i₁⟩; rcases q with ⟨e₂, i₂⟩; dsimp only at hpq hxy; subst hpq
        have hi_eq : i₁ = i₂ := (ePriv e₁).injective (Subtype.ext hxy)
        rw [hi_eq]
  · intro E hE
    rcases mem_edges_graphExpansion_iff.mp hE with ⟨eG, rfl⟩
    have himg : (eG.val.toFinset.map Function.Embedding.inl ∪
        univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (eG, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩).image f = edgeOf eG := by
      ext z
      simp only [image_union, mem_union, mem_image, mem_map, mem_univ, true_and,
        Function.Embedding.inl_apply]
      constructor
      · rintro (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
        · rw [htoFinset_eq eG] at ha
          rcases (by simpa using ha : a = lo eG ∨ a = hi eG) with rfl | rfl
          · exact hlin.left_mem_uniqueEdge _
          · exact hlin.right_mem_uniqueEdge _
        · exact (mem_sdiff.mp (ePriv eG i).property).1
      · intro hz
        by_cases hEnd : z ∈ ({v (lo eG), v (hi eG)} : Finset V)
        · left
          rcases (by simpa using hEnd : z = v (lo eG) ∨ z = v (hi eG)) with rfl | rfl
          · exact ⟨Sum.inl (lo eG), ⟨lo eG, by rw [htoFinset_eq]; simp, rfl⟩, rfl⟩
          · exact ⟨Sum.inl (hi eG), ⟨hi eG, by rw [htoFinset_eq]; simp, rfl⟩, rfl⟩
        · right
          have hz_priv : z ∈ privOf eG := mem_sdiff.mpr ⟨hz, hEnd⟩
          exact ⟨Sum.inr (eG, (ePriv eG).symm ⟨z, hz_priv⟩),
            ⟨(ePriv eG).symm ⟨z, hz_priv⟩, rfl⟩, by simp [f]⟩
    rw [himg]; exact hlin.uniqueEdge_mem _

/-- **Greedy clique-expansion embedding**: in a linear `r`-uniform hypergraph `H` (`2 ≤ r`),
an `m`-vertex expansion core (`m ≤ r + 1`) together with `r + 1 - m` dense vertex classes `D_i`
that are complete to the core, have bounded cross-missing degree `dMiss`, and satisfy
`r * dMiss + (r + 1) ^ 5 < |D_i|` guarantees an embedding of the `r`-uniform expansion `K_{r + 1}^+`
into `H`. -/
theorem embeds_expansionHypergraph_top_of_dense_parts
    {V : Type*} [DecidableEq V] {r m : ℕ} (hr : 2 ≤ r) (hm : m ≤ r + 1)
    {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (core : Fin m → V)
    (hcore_inj : Function.Injective core)
    (hcore_adj : ∀ a b : Fin m, a ≠ b → H.primalGraph.Adj (core a) (core b))
    (hcore_disj : ∀ (a₁ b₁ a₂ b₂ : Fin m), a₁ < b₁ → a₂ < b₂ → (a₁, b₁) ≠ (a₂, b₂) →
      ∀ e₁ ∈ H.edges, core a₁ ∈ e₁ → core b₁ ∈ e₁ →
      ∀ e₂ ∈ H.edges, core a₂ ∈ e₂ → core b₂ ∈ e₂ →
      Disjoint (e₁ \ {core a₁, core b₁}) (e₂ \ {core a₂, core b₂}))
    (hcore_priv : ∀ (a b c : Fin m), a < b →
      ∀ e ∈ H.edges, core a ∈ e → core b ∈ e →
      core c ∈ e → c = a ∨ c = b)
    (D : Fin (r + 1 - m) → Finset V)
    (hD_core : ∀ (i : Fin (r + 1 - m)) (a : Fin m) (z : V), z ∈ D i →
      H.primalGraph.Adj (core a) z)
    {dMiss : ℕ}
    (hD_miss : ∀ (i j : Fin (r + 1 - m)), i < j → ∀ z ∈ D i,
      #((D j).filter fun w ↦ ¬ H.primalGraph.Adj z w) ≤ dMiss)
    (hD_card : ∀ i : Fin (r + 1 - m), r * dMiss + (r + 1) ^ 5 < #(D i)) :
    (graphExpansion (⊤ : SimpleGraph (Fin (r + 1))) r hr).Embeds H := by
  have hind : ∀ (s : ℕ) (hs : s ≤ r + 1 - m),
      ∃ v : Fin (m + s) → V, IsExpansionCore H v ∧
        (∀ a : Fin m, v ⟨a.val, by omega⟩ = core a) ∧
        (∀ (i : ℕ) (hi : i < s), v ⟨m + i, by omega⟩ ∈ D ⟨i, by omega⟩) := by
    intro s; induction s with
    | zero =>
      intro _; exact ⟨core, ⟨hcore_inj, hcore_adj, hcore_disj, hcore_priv⟩, fun _ ↦ rfl,
        fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ s ih =>
      intro hs
      obtain ⟨v, hv, hhead, htail⟩ := ih (by omega)
      let js : Fin (r + 1 - m) := ⟨s, by omega⟩
      let M : Finset V := univ.biUnion fun i : Fin s ↦
        (D js).filter fun w ↦ ¬ H.primalGraph.Adj (v ⟨m + i.val, by omega⟩) w
      have hM_card : #M ≤ r * dMiss :=
        card_biUnion_le.trans <| (sum_le_sum fun i _ ↦
          hD_miss ⟨i.val, by omega⟩ js i.isLt _ (htail i.val i.isLt)).trans <| by
            simpa using Nat.mul_le_mul_right dMiss (by omega : s ≤ r)
      have hM_adj : ∀ w ∈ D js, w ∉ M → ∀ i : Fin (m + s), H.primalGraph.Adj (v i) w := by
        intro w hwD hwM i
        by_cases him : i.val < m
        · rw [show v i = core ⟨i.val, him⟩ by simpa using hhead ⟨i.val, him⟩]
          exact hD_core js ⟨i.val, him⟩ w hwD
        · by_contra hna; apply hwM
          let idx : Fin s := ⟨i.val - m, by omega⟩
          refine mem_biUnion.mpr ⟨idx, mem_univ idx, mem_filter.mpr ⟨hwD, ?_⟩⟩
          have heq : (⟨m + idx.val, by omega⟩ : Fin (m + s)) = i := by ext; simp [idx]; omega
          simpa [heq] using hna
      obtain ⟨w, hwD, hv'⟩ := isExpansionCore_extend (by omega) hlin hv hM_adj
        (lt_of_le_of_lt (Nat.add_le_add_right hM_card _) (hD_card js))
      refine ⟨Fin.snoc v w, hv', fun a ↦ ?_, fun i hi ↦ ?_⟩
      · have h1 : (⟨a.val, by omega⟩ : Fin (m + s + 1)) = Fin.castSucc ⟨a.val, by omega⟩ := rfl
        rw [h1, Fin.snoc_castSucc]; exact hhead a
      · by_cases his : i < s
        · have h1 : (⟨m + i, by omega⟩ : Fin (m + s + 1)) = Fin.castSucc ⟨m + i, by omega⟩ := rfl
          rw [h1, Fin.snoc_castSucc]; exact htail i his
        · have hi_eq : i = s := by omega
          subst hi_eq
          change Fin.snoc (α := fun _ ↦ V) v w (Fin.last (m + i)) ∈ D js
          rw [Fin.snoc_last]; exact hwD
  obtain ⟨v, hv, -, -⟩ := hind (r + 1 - m) le_rfl
  exact embeds_expansionHypergraph_top_of_isExpansionCore hr hlin
    (isExpansionCore_cast hv (Nat.add_sub_of_le hm))

/-- If a linear `r`-uniform hypergraph `H` (`2 ≤ r`) does not embed the `r`-uniform clique
expansion `K_{r + 1}^+`, then its primal `2`-section `H.primalGraph` is free of the complete
equipartite graph `K_{r + 1}((r + 1)^5 + 1)`. -/
theorem not_completeEquipartiteGraph_isContained_primalGraph
    {V : Type*} [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (graphExpansion (⊤ : SimpleGraph (Fin (r + 1))) r hr).Embeds H) :
    (SimpleGraph.completeEquipartiteGraph (r + 1) ((r + 1) ^ 5 + 1)).Free H.primalGraph := by
  rintro ⟨c⟩
  let t := (r + 1) ^ 5 + 1
  let D : Fin (r + 1 - 0) → Finset V := fun i ↦ univ.image fun j : Fin t ↦ c (i, j)
  have hD_miss : ∀ (i j : Fin (r + 1 - 0)), i < j → ∀ z ∈ D i,
      #((D j).filter fun w ↦ ¬ H.primalGraph.Adj z w) ≤ 0 := by
    intro i j hij z hz; rcases mem_image.mp hz with ⟨a, _, rfl⟩
    have hempty : ((D j).filter fun w ↦ ¬ H.primalGraph.Adj (c (i, a)) w) = ∅ :=
      filter_eq_empty_iff.mpr fun w hw hna ↦ by
        rcases mem_image.mp hw with ⟨b, _, rfl⟩
        exact hna (c.toHom.map_rel (SimpleGraph.completeEquipartiteGraph_adj.mpr hij.ne))
    simp only [hempty, card_empty, le_rfl]
  have hD_card : ∀ i : Fin (r + 1 - 0), r * 0 + (r + 1) ^ 5 < #(D i) := fun i ↦ by
    have hinj : Function.Injective (fun j : Fin t ↦ c (i, j)) := fun _ _ h ↦
      (Prod.mk.inj (c.injective h)).2
    have hcard : #(D i) = t := by
      dsimp only [D]; rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    rw [hcard]; dsimp [t]; omega
  exact hfree (embeds_expansionHypergraph_top_of_dense_parts hr (Nat.zero_le _) hlin Fin.elim0
    (fun a ↦ Fin.elim0 a) (fun a ↦ Fin.elim0 a) (fun a ↦ Fin.elim0 a) (fun a ↦ Fin.elim0 a)
    D (fun _ a ↦ Fin.elim0 a) hD_miss hD_card)

end ExpansionEmbedding

/-! ### 3. Fano Plane Sharpness Witness -/

section FanoWitness

/-- **Sharpness witness for `spectralRadius_le_primalGraph_div`**: the Fano plane
`fanoLinearHypergraph` is a linear `3`-uniform hypergraph on `Fin 7` whose primal graph is the
complete graph `K_7` (`adjSpectralRadius = 6`) and whose adjacency tensor spectral radius is
`3 = 6 / (3 - 1)`, attaining equality in the spectral shadow inequality. -/
theorem fanoLinearHypergraph_primalGraph_spectral_sharpness :
    fanoLinearHypergraph.IsLinear ∧
      fanoLinearHypergraph.toHypergraph.spectralRadius 3 = 3 ∧
      fanoLinearHypergraph.primalGraph = ⊤ ∧
      fanoLinearHypergraph.primalGraph.adjSpectralRadius = 6 ∧
      fanoLinearHypergraph.toHypergraph.spectralRadius 3 =
        fanoLinearHypergraph.primalGraph.adjSpectralRadius / ((3 : ℝ) - 1) := by
  have hlin : fanoLinearHypergraph.IsLinear := isLinear_fanoLinearHypergraph
  have hreg : fanoLinearHypergraph.toHypergraph.IsRegularOfDegree 3 := by
    rw [Hypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ
      fanoLinearHypergraph.toHypergraph_vertexSet]
    intro v; rw [← Hypergraph.card_incEdgeFinset]
    have hinc : fanoLinearHypergraph.toHypergraph.incEdgeFinset v =
        fanoLinearHypergraph.edges.filter (v ∈ ·) := by ext e; simp [Hypergraph.mem_incEdgeFinset]
    rw [hinc, fanoLinearHypergraph_edges_def]; fin_cases v <;> decide
  have hρH : fanoLinearHypergraph.toHypergraph.spectralRadius 3 = 3 := by
    simpa using hreg.spectralRadius_eq (r := 3) (by decide)
      fanoLinearHypergraph.toHypergraph_vertexSet fanoLinearHypergraph.isUniform_toHypergraph
  have hG : fanoLinearHypergraph.primalGraph = ⊤ := by
    ext u v; simp only [primalGraph_adj, SimpleGraph.top_adj, fanoLinearHypergraph_edges_def]
    revert u v; decide
  have hρG : fanoLinearHypergraph.primalGraph.adjSpectralRadius = 6 := by
    let iso : fanoLinearHypergraph.primalGraph ≃g (⊤ : SimpleGraph (Fin 7)) :=
      { toEquiv := Equiv.refl (Fin 7), map_rel_iff' := by intro a b; simp [hG] }
    rw [iso.adjSpectralRadius_eq, SimpleGraph.adjSpectralRadius_top]; norm_num
  refine ⟨hlin, hρH, hG, hρG, ?_⟩
  rw [hρH, hρG]; norm_num

end FanoWitness

end PaperLib.UniformHypergraph
