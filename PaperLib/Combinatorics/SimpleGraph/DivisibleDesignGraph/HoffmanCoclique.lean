/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds

/-!
# Primitive Strongly Regular Graphs and Hoffman Cocliques

This module develops primitive strongly regular graphs `PaperLib.SimpleGraph.IsPrimitiveSRG`,
Hoffman cocliques `PaperLib.SimpleGraph.IsHoffmanCoclique`, their structural and integrality
consequences on strongly regular graphs (every vertex outside `C` has `-s` neighbors in `C`,
`2 ≤ |C|`, `s ∈ ℤ≤-2`, `r ∈ ℤ≥1`, and `(k - sNat)`-regularity of `G.induce (Cᶜ : Set V)`), and
concrete witnesses on $K_3 \mathbin{\square} K_3$ and the Petersen graph `KG(5, 2)`.

## Main definitions

- `PaperLib.SimpleGraph.IsPrimitiveSRG`: finite strongly regular graph with `1 < v` such that both
  `G` and `Gᶜ` are connected.
- `PaperLib.SimpleGraph.IsHoffmanCoclique`: independent set `C` in a `k`-regular graph (`0 < k`)
  attaining the Delsarte–Hoffman ratio bound `|C| = |V| * s / (s - k)`.

## Main results

- `PaperLib.SimpleGraph.isPrimitiveSRG_iff_param`, `PaperLib.SimpleGraph.Iso.isPrimitiveSRG_iff`,
  `PaperLib.SimpleGraph.srgEigPos_pos`, `PaperLib.SimpleGraph.srgEigNeg_lt_neg_one`.
- `PaperLib.SimpleGraph.Iso.isHoffmanCoclique_iff`,
  `PaperLib.SimpleGraph.IsPrimitiveSRG.adjEigenvalues_last`,
  `PaperLib.SimpleGraph.isHoffmanCoclique_iff_isPrimitiveSRG`.
- `PaperLib.SimpleGraph.IsHoffmanCoclique.centeredIndicator_mem_adjEuclideanEigenspace`,
  `PaperLib.SimpleGraph.IsHoffmanCoclique.card_neighborFinset_inter_eq`,
  `PaperLib.SimpleGraph.IsHoffmanCoclique.ne_univ`,
  `PaperLib.SimpleGraph.IsHoffmanCoclique.nonempty_compl`.
- `PaperLib.SimpleGraph.exists_nat_srgEigNeg_of_isHoffmanCoclique`,
  `PaperLib.SimpleGraph.two_le_card_of_isHoffmanCoclique`,
  `PaperLib.SimpleGraph.exists_nat_srgEigPos_of_isHoffmanCoclique`,
  `PaperLib.SimpleGraph.nat_srgEigNeg_lt_k_of_isHoffmanCoclique`,
  `PaperLib.SimpleGraph.induce_compl_isRegularOfDegree_of_isHoffmanCoclique`.
- Concrete witnesses: `PaperLib.SimpleGraph.isSRGWith_top_fin_three_boxProd`,
  `PaperLib.SimpleGraph.isPrimitiveSRG_top_fin_three_boxProd`,
  `PaperLib.SimpleGraph.isHoffmanCoclique_top_fin_three_boxProd`,
  `PaperLib.SimpleGraph.isSRGWith_kneserGraph_fin_five_two`,
  `PaperLib.SimpleGraph.isPrimitiveSRG_kneserGraph_fin_five_two`,
  `PaperLib.SimpleGraph.isHoffmanCoclique_kneserGraph_fin_five_two`.

## References

- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012.
  DOI: 10.1007/978-1-4614-1939-6.
- A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press, 2022.
  DOI: 10.1017/9781009057226.
- W. H. Haemers and D. G. Higman, *Strongly regular graphs with strongly regular decomposition*,
  Linear Algebra Appl. 114–115 (1989), 379–398. DOI: 10.1016/0024-3795(89)90471-0.
- A. J. Hoffman and L. Howes, *On eigenvalues and colorings of graphs, II*, Ann. N.Y. Acad. Sci.
  175 (1970), 238–242. DOI: 10.1111/j.1749-6632.1970.tb45136.x.
- E. R. van Dam, *Regular graphs with four eigenvalues*, Linear Algebra Appl. 226–228 (1995),
  139–162. DOI: 10.1016/0024-3795(94)00346-F.
* Alexander L. Gavrilyuk, Vladislav V. Kabanov, *Strongly regular graphs decomposable into a
  divisible design graph and a Hoffman coclique*, arXiv:2306.08369 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Primitive Strongly Regular Graphs and Eigenvalue Bounds -/

section PrimitiveSRG

private lemma exists_nonadj_of_ne_top {V : Type*} {G : SimpleGraph V} (hntop : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h
  push Not at h
  exact hntop (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)

private lemma exists_induced_path_three_of_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {n : ℕ} {a b : V} (p : G.Walk a b), p.length = n → a ≠ b → ¬ G.Adj a b →
      ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b p hlen hab hnab
    cases p with
    | nil => exact absurd rfl hab
    | cons h1 q =>
      rename_i v
      cases q with
      | nil => exact absurd h1 hnab
      | cons h2 r =>
        rename_i c
        by_cases hac : a = c
        · subst hac; exact ih r.length (by simp [← hlen]) r rfl hab hnab
        · by_cases hadj : G.Adj a c
          · exact ih (r.length + 1) (by simp [← hlen]) (.cons hadj r) rfl hab hnab
          · exact ⟨a, v, c, h1.ne, h2.ne, hac, h1, h2, hadj⟩

private lemma mu_pos_of_isSRGWith_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : G.IsSRGWith v k ℓ μ) (hconn : G.Connected)
    (hntop : G ≠ ⊤) :
    0 < μ := by
  obtain ⟨a, b, hab, hnab⟩ := exists_nonadj_of_ne_top hntop
  obtain ⟨p⟩ := hconn a b
  obtain ⟨u, w, x, _, _, hux, huw, hwx, hnux⟩ :=
    exists_induced_path_three_of_walk p rfl hab hnab
  have hmem : w ∈ G.commonNeighbors u x := ⟨huw, hwx.symm⟩
  have hpos : 0 < Fintype.card (G.commonNeighbors u x) := Fintype.card_pos_iff.mpr ⟨⟨w, hmem⟩⟩
  rwa [hG.of_not_adj hux hnux] at hpos

/-- A finite simple graph `G` is a **primitive strongly regular graph** with parameters
`(v, k, ℓ, μ)` if it is strongly regular with `1 < v` and both `G` and `Gᶜ` are connected. -/
@[expose] def IsPrimitiveSRG {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v k ℓ μ : ℕ) : Prop :=
  G.IsSRGWith v k ℓ μ ∧ 1 < v ∧ G.Connected ∧ Gᶜ.Connected

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPrimitiveSRG`. -/
theorem isPrimitiveSRG_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v k ℓ μ : ℕ) :
    IsPrimitiveSRG G v k ℓ μ = (G.IsSRGWith v k ℓ μ ∧ 1 < v ∧ G.Connected ∧ Gᶜ.Connected) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsPrimitiveSRG`. -/
@[grind =]
theorem isPrimitiveSRG_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v k ℓ μ : ℕ) :
    IsPrimitiveSRG G v k ℓ μ ↔ G.IsSRGWith v k ℓ μ ∧ 1 < v ∧ G.Connected ∧ Gᶜ.Connected :=
  Iff.rfl

section IsPrimitiveSRGBasics

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}

/-- A primitive strongly regular graph is strongly regular with the same parameters. -/
theorem IsPrimitiveSRG.isSRGWith (hG : IsPrimitiveSRG G v k ℓ μ) : G.IsSRGWith v k ℓ μ :=
  (isPrimitiveSRG_iff G v k ℓ μ).mp hG |>.1

/-- A primitive strongly regular graph has more than one vertex. -/
theorem IsPrimitiveSRG.one_lt_card (hG : IsPrimitiveSRG G v k ℓ μ) : 1 < v :=
  (isPrimitiveSRG_iff G v k ℓ μ).mp hG |>.2.1

/-- A primitive strongly regular graph is connected. -/
theorem IsPrimitiveSRG.connected (hG : IsPrimitiveSRG G v k ℓ μ) : G.Connected :=
  (isPrimitiveSRG_iff G v k ℓ μ).mp hG |>.2.2.1

/-- The complement of a primitive strongly regular graph is connected. -/
theorem IsPrimitiveSRG.compl_connected (hG : IsPrimitiveSRG G v k ℓ μ) : Gᶜ.Connected :=
  (isPrimitiveSRG_iff G v k ℓ μ).mp hG |>.2.2.2

/-- A primitive strongly regular graph has nonempty vertex type. -/
theorem IsPrimitiveSRG.nonempty (hG : IsPrimitiveSRG G v k ℓ μ) : Nonempty V :=
  hG.connected.nonempty

end IsPrimitiveSRGBasics

/-- Parameter characterization of primitivity: `IsPrimitiveSRG G v k ℓ μ` holds if and only if
`G.IsSRGWith v k ℓ μ`, `0 < μ`, `μ < k`, and `k + 1 < v`. -/
theorem isPrimitiveSRG_iff_param {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v k ℓ μ : ℕ) :
    IsPrimitiveSRG G v k ℓ μ ↔ G.IsSRGWith v k ℓ μ ∧ 0 < μ ∧ μ < k ∧ k + 1 < v := by
  classical
  constructor
  · intro hP
    rcases (isPrimitiveSRG_iff G v k ℓ μ).mp hP with ⟨hG, hv, hconn, hcconn⟩
    have hV : 1 < Fintype.card V := hG.card.symm ▸ hv
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
    have hkn : k + 1 < v := by
      by_contra hle
      have hk_le : k ≤ v - 1 := by
        obtain ⟨x⟩ := hconn.nonempty
        rw [← hG.regular x, ← hG.card]
        exact G.degree_lt_card_verts x |> Nat.le_pred_of_lt
      have hk_eq : k = v - 1 := by omega
      have htop : G = ⊤ := by
        ext x y
        constructor
        · exact fun h ↦ h.ne
        · intro hxy
          by_contra hnxy
          have hsub : insert x (G.neighborFinset x) ⊆ Finset.univ.erase y := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩
            · exact Finset.mem_erase.mpr
                ⟨fun hzy ↦ hnxy (hzy ▸ (G.mem_neighborFinset x z).mp hz), Finset.mem_univ _⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
            G.card_neighborFinset_eq_degree, hG.regular x,
            Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hG.card] at hcard
          omega
      have hcbot : Gᶜ = ⊥ := by rw [htop, compl_top]
      obtain ⟨x, y, hxy⟩ := exists_pair_ne V
      obtain ⟨p⟩ := hcconn x y
      rw [hcbot] at p
      cases p with
      | nil => exact hxy rfl
      | cons hadj _ => exact False.elim hadj
    have hμ : 0 < μ := mu_pos_of_isSRGWith_connected hG hconn (hG.ne_top hkn)
    have hk_pos : 0 < k := hG.k_pos hμ hkn
    have hμ_le : μ ≤ k := hG.μ_le_k hkn
    have hμk : μ < k := by
      refine lt_of_le_of_ne hμ_le fun hEq ↦ ?_
      have hGc := hG.compl
      have hGc_ntop : Gᶜ ≠ ⊤ := by
        obtain ⟨x⟩ := hconn.nonempty
        have hxdeg : 0 < (G.neighborFinset x).card := by
          rw [G.card_neighborFinset_eq_degree, hG.regular x]; exact hk_pos
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hxdeg
        have hadj := (G.mem_neighborFinset x y).mp hy
        intro htop
        have hc : Gᶜ.Adj x y := htop ▸ hadj.ne
        exact hc.2 hadj
      have hμc : 0 < v - (2 * k - ℓ) := mu_pos_of_isSRGWith_connected hGc hcconn hGc_ntop
      have hpar := IsSRGWith.param_eq G hG (by omega)
      rw [hEq, mul_comm (v - k - 1) k] at hpar
      have hlk := hG.add_one_lt_k hμ hkn
      have hsub : k - ℓ - 1 = v - k - 1 := Nat.mul_left_cancel hk_pos hpar
      omega
    exact ⟨hG, hμ, hμk, hkn⟩
  · rintro ⟨hG, hμ, hμk, hkn⟩
    have hv : 1 < v := by omega
    have hconn : G.Connected := hG.connected hμ hkn
    have hlk : ℓ + 1 < k := hG.add_one_lt_k hμ hkn
    have hk_pos : 0 < k := hG.k_pos hμ hkn
    have hpar := IsSRGWith.param_eq G hG (by omega)
    have hlt_mul : k * (k - ℓ - 1) < k * (v - k - 1) := by
      rw [hpar, mul_comm (v - k - 1) μ]
      exact Nat.mul_lt_mul_of_pos_right hμk (by omega)
    have hlt_sub : k - ℓ - 1 < v - k - 1 := Nat.lt_of_mul_lt_mul_left hlt_mul
    have hμc : 0 < v - (2 * k - ℓ) := by omega
    have hkc : (v - k - 1) + 1 < v := by omega
    exact (isPrimitiveSRG_iff G v k ℓ μ).mpr ⟨hG, hv, hconn, hG.compl.connected hμc hkc⟩

section IsPrimitiveSRGParams

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}

/-- A primitive strongly regular graph has `0 < μ`. -/
theorem IsPrimitiveSRG.μ_pos (hG : IsPrimitiveSRG G v k ℓ μ) : 0 < μ :=
  ((isPrimitiveSRG_iff_param G v k ℓ μ).mp hG).2.1

/-- A primitive strongly regular graph has `μ < k`. -/
theorem IsPrimitiveSRG.μ_lt_k (hG : IsPrimitiveSRG G v k ℓ μ) : μ < k :=
  ((isPrimitiveSRG_iff_param G v k ℓ μ).mp hG).2.2.1

/-- A primitive strongly regular graph has `k + 1 < v`. -/
theorem IsPrimitiveSRG.k_add_one_lt_v (hG : IsPrimitiveSRG G v k ℓ μ) : k + 1 < v :=
  ((isPrimitiveSRG_iff_param G v k ℓ μ).mp hG).2.2.2

/-- A primitive strongly regular graph has positive valency `0 < k`. -/
theorem IsPrimitiveSRG.k_pos (hG : IsPrimitiveSRG G v k ℓ μ) : 0 < k :=
  hG.isSRGWith.k_pos hG.μ_pos hG.k_add_one_lt_v

/-- A primitive strongly regular graph satisfies `ℓ + 1 < k`. -/
theorem IsPrimitiveSRG.add_one_lt_k (hG : IsPrimitiveSRG G v k ℓ μ) : ℓ + 1 < k :=
  hG.isSRGWith.add_one_lt_k hG.μ_pos hG.k_add_one_lt_v

/-- For a primitive strongly regular graph, `srgEigNeg k ℓ μ < srgEigPos k ℓ μ`. -/
theorem IsPrimitiveSRG.srgEigNeg_lt_srgEigPos (hG : IsPrimitiveSRG G v k ℓ μ) :
    srgEigNeg k ℓ μ < srgEigPos k ℓ μ :=
  hG.isSRGWith.srgEigNeg_lt_srgEigPos hG.μ_pos hG.k_add_one_lt_v

/-- For a primitive strongly regular graph, `srgEigPos k ℓ μ < k`. -/
theorem IsPrimitiveSRG.srgEigPos_lt_k (hG : IsPrimitiveSRG G v k ℓ μ) :
    srgEigPos k ℓ μ < (k : ℝ) :=
  hG.isSRGWith.srgEigPos_lt_k hG.μ_pos hG.k_add_one_lt_v

/-- The adjacency spectrum of a primitive strongly regular graph consists precisely of
`k`, `srgEigPos k ℓ μ`, and `srgEigNeg k ℓ μ`. -/
theorem IsPrimitiveSRG.mem_adjSpectrum_iff [DecidableEq V] (hG : IsPrimitiveSRG G v k ℓ μ)
    (θ : ℝ) :
    θ ∈ G.adjSpectrum ↔ θ = (k : ℝ) ∨ θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ :=
  hG.isSRGWith.mem_adjSpectrum_iff hG.μ_pos hG.k_add_one_lt_v θ

/-- The adjacency spectrum multiset of a primitive strongly regular graph decomposes into
multiplicity `1` at `k` and positive multiplicities at `srgEigPos k ℓ μ` and `srgEigNeg k ℓ μ`. -/
theorem IsPrimitiveSRG.adjSpectrum_eq [DecidableEq V] (hG : IsPrimitiveSRG G v k ℓ μ) :
    G.adjSpectrum =
      Multiset.replicate 1 (k : ℝ) +
        Multiset.replicate (G.adjSpectrum.count (srgEigPos k ℓ μ)) (srgEigPos k ℓ μ) +
        Multiset.replicate (G.adjSpectrum.count (srgEigNeg k ℓ μ)) (srgEigNeg k ℓ μ) :=
  hG.isSRGWith.adjSpectrum_eq hG.μ_pos hG.k_add_one_lt_v

end IsPrimitiveSRGParams

private lemma iso_isSRGWith_of {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    {v k ℓ μ : ℕ} (hG : G.IsSRGWith v k ℓ μ) : H.IsSRGWith v k ℓ μ where
  card := (Fintype.card_congr e.toEquiv).symm.trans hG.card
  regular w := by
    rw [← e.apply_symm_apply w, e.degree_eq]
    exact hG.regular (e.symm w)
  of_adj w₁ w₂ hadj := by
    have h12 : G.Adj (e.symm w₁) (e.symm w₂) := e.symm.map_adj_iff.mpr hadj
    have hcard : Fintype.card (H.commonNeighbors w₁ w₂) =
        Fintype.card (G.commonNeighbors (e.symm w₁) (e.symm w₂)) :=
      Fintype.card_congr
        { toFun := fun ⟨z, hz⟩ ↦ ⟨e.symm z, e.symm.map_adj_iff.mpr hz.1,
            e.symm.map_adj_iff.mpr hz.2⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨e z,
            by simpa using e.map_adj_iff.mpr hz.1,
            by simpa using e.map_adj_iff.mpr hz.2⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _)
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _) }
    rw [hcard]
    exact hG.of_adj _ _ h12
  of_not_adj w₁ w₂ hne hnadj := by
    have hne' : e.symm w₁ ≠ e.symm w₂ := fun h ↦ hne (e.symm.injective h)
    have hn12 : ¬ G.Adj (e.symm w₁) (e.symm w₂) := fun h ↦ hnadj (e.symm.map_adj_iff.mp h)
    have hcard : Fintype.card (H.commonNeighbors w₁ w₂) =
        Fintype.card (G.commonNeighbors (e.symm w₁) (e.symm w₂)) :=
      Fintype.card_congr
        { toFun := fun ⟨z, hz⟩ ↦ ⟨e.symm z, e.symm.map_adj_iff.mpr hz.1,
            e.symm.map_adj_iff.mpr hz.2⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨e z,
            by simpa using e.map_adj_iff.mpr hz.1,
            by simpa using e.map_adj_iff.mpr hz.2⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _)
          right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _) }
    rw [hcard]
    exact hG.of_not_adj hne' hn12

/-- Primitive strongly regular graphs are preserved under graph isomorphism. -/
theorem Iso.isPrimitiveSRG_iff {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    (v k ℓ μ : ℕ) :
    IsPrimitiveSRG G v k ℓ μ ↔ IsPrimitiveSRG H v k ℓ μ := by
  classical
  let ec : Gᶜ ≃g Hᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ by simp [compl_adj, e.injective.eq_iff, e.map_adj_iff] }
  rw [PaperLib.SimpleGraph.isPrimitiveSRG_iff, PaperLib.SimpleGraph.isPrimitiveSRG_iff,
    e.connected_iff, ec.connected_iff]
  exact ⟨fun ⟨hG, h1, h2, h3⟩ ↦ ⟨iso_isSRGWith_of e hG, h1, h2, h3⟩,
    fun ⟨hH, h1, h2, h3⟩ ↦ ⟨iso_isSRGWith_of e.symm hH, h1, h2, h3⟩⟩

/-- Whenever `μ < k`, the larger non-principal SRG eigenvalue `srgEigPos k ℓ μ` is strictly
positive. -/
theorem srgEigPos_pos {k ℓ μ : ℕ} (hμk : μ < k) : 0 < srgEigPos k ℓ μ := by
  have hlt : ((ℓ : ℝ) - (μ : ℝ)) ^ 2 < srgDiscriminant k ℓ μ := by
    rw [srgDiscriminant_def]
    have hμk' : (μ : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hμk
    linarith
  have hsqrt : |((ℓ : ℝ) - (μ : ℝ))| < Real.sqrt (srgDiscriminant k ℓ μ) :=
    Real.lt_sqrt_of_sq_lt (by simpa [sq_abs] using hlt)
  have hneg : -((ℓ : ℝ) - (μ : ℝ)) < Real.sqrt (srgDiscriminant k ℓ μ) :=
    (neg_le_abs _).trans_lt hsqrt
  rw [srgEigPos_def]
  linarith

/-- For a primitive strongly regular graph, `0 < srgEigPos k ℓ μ`. -/
theorem IsPrimitiveSRG.srgEigPos_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ) :
    0 < srgEigPos k ℓ μ :=
  PaperLib.SimpleGraph.srgEigPos_pos hG.μ_lt_k

/-- Whenever `ℓ + 1 < k`, the smaller non-principal SRG eigenvalue `srgEigNeg k ℓ μ` satisfies
`srgEigNeg k ℓ μ < -1`. -/
theorem srgEigNeg_lt_neg_one {k ℓ μ : ℕ} (hlk : ℓ + 1 < k) : srgEigNeg k ℓ μ < -1 := by
  have hlt : ((ℓ : ℝ) - (μ : ℝ) + 2) ^ 2 < srgDiscriminant k ℓ μ := by
    rw [srgDiscriminant_eq_sq_add]
    have hlk' : (ℓ : ℝ) + 1 < (k : ℝ) := by exact_mod_cast hlk
    linarith
  have hsqrt : |((ℓ : ℝ) - (μ : ℝ) + 2)| < Real.sqrt (srgDiscriminant k ℓ μ) :=
    Real.lt_sqrt_of_sq_lt (by simpa [sq_abs] using hlt)
  have hle : (ℓ : ℝ) - (μ : ℝ) + 2 < Real.sqrt (srgDiscriminant k ℓ μ) :=
    (le_abs_self _).trans_lt hsqrt
  rw [srgEigNeg_def]
  linarith

/-- For a primitive strongly regular graph, `srgEigNeg k ℓ μ < -1`. -/
theorem IsPrimitiveSRG.srgEigNeg_lt_neg_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ) :
    srgEigNeg k ℓ μ < -1 :=
  PaperLib.SimpleGraph.srgEigNeg_lt_neg_one hG.add_one_lt_k

end PrimitiveSRG

/-! ### 2. Hoffman Cocliques and Regularity of the Induced Complement -/

section HoffmanCoclique

/-- A finset `C : Finset V` is a **Hoffman coclique** in a nonempty finite simple graph `G` if `C`
is an independent set and `G` is `k`-regular (`0 < k`) with `C` attaining the Delsarte–Hoffman
ratio bound `|C| = |V| * s / (s - k)`, where `s` is the least adjacency eigenvalue of `G`. -/
@[expose] def IsHoffmanCoclique {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Prop :=
  G.IsIndepSet (C : Set V) ∧
    ∃ k : ℕ, G.IsRegularOfDegree k ∧ 0 < k ∧
      (C.card : ℝ) = (Fintype.card V : ℝ) *
        G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        (G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ - k)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsHoffmanCoclique`. -/
theorem isHoffmanCoclique_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    IsHoffmanCoclique G C =
      (G.IsIndepSet (C : Set V) ∧
        ∃ k : ℕ, G.IsRegularOfDegree k ∧ 0 < k ∧
          (C.card : ℝ) = (Fintype.card V : ℝ) *
            G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
            (G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ - k)) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsHoffmanCoclique`. -/
@[grind =]
theorem isHoffmanCoclique_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    IsHoffmanCoclique G C ↔
      G.IsIndepSet (C : Set V) ∧
        ∃ k : ℕ, G.IsRegularOfDegree k ∧ 0 < k ∧
          (C.card : ℝ) = (Fintype.card V : ℝ) *
            G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
            (G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ - k) :=
  Iff.rfl

/-- Hoffman cocliques are preserved under graph isomorphism. -/
theorem Iso.isHoffmanCoclique_iff {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (C : Finset V) :
    IsHoffmanCoclique G C ↔ IsHoffmanCoclique H (C.map e.toEquiv.toEmbedding) := by
  rw [PaperLib.SimpleGraph.isHoffmanCoclique_iff, PaperLib.SimpleGraph.isHoffmanCoclique_iff]
  have hind_iff : G.IsIndepSet (C : Set V) ↔
      H.IsIndepSet ((C.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    constructor
    · intro h x hx y hy hne hadj
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact h hx' hy' (fun heq ↦ hne (congrArg e heq)) (e.map_adj_iff.mp hadj)
    · intro h x hx y hy hne hadj
      exact h (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hx))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hy))
        (fun heq ↦ hne (e.injective heq)) (e.map_adj_iff.mpr hadj)
  have hreg_iff : ∀ k : ℕ, G.IsRegularOfDegree k ↔ H.IsRegularOfDegree k := fun k ↦
    ⟨fun h w ↦ by rw [← e.apply_symm_apply w, e.degree_eq]; exact h (e.symm w),
      fun h v ↦ by rw [← e.degree_eq]; exact h (e v)⟩
  have hcardV : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have heig : G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      H.adjEigenvalues ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    let iV : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let iW : Fin (Fintype.card W) := ⟨Fintype.card W - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hspec : G.adjSpectrum = H.adjSpectrum := e.adjSpectrum_eq
    have hV_mem : G.adjEigenvalues iV ∈ H.adjSpectrum := by
      rw [← hspec, G.adjSpectrum_def]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ iV)
    have hW_mem : H.adjEigenvalues iW ∈ G.adjSpectrum := by
      rw [hspec, H.adjSpectrum_def]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ iW)
    rw [H.adjSpectrum_def] at hV_mem
    rw [G.adjSpectrum_def] at hW_mem
    obtain ⟨jW, _, hjW⟩ := Multiset.mem_map.mp hV_mem
    obtain ⟨jV, _, hjV⟩ := Multiset.mem_map.mp hW_mem
    refine le_antisymm ?_ ?_
    · rw [← hjV]
      exact G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt jV.isLt)
    · rw [← hjW]
      exact H.adjEigenvalues_antitone (Nat.le_sub_one_of_lt jW.isLt)
  have hcardC : (C.map e.toEquiv.toEmbedding).card = C.card := Finset.card_map _
  simp only [hind_iff, hreg_iff, hcardC]
  rw [heig, hcardV]

/-- For a primitive strongly regular graph with parameters `(v, k, ℓ, μ)`, the least adjacency
eigenvalue `G.adjEigenvalues ⟨Fintype.card V - 1, _⟩` equals `srgEigNeg k ℓ μ`. -/
theorem IsPrimitiveSRG.adjEigenvalues_last {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ) :
    G.adjEigenvalues ⟨Fintype.card V - 1,
      Nat.sub_lt (hG.isSRGWith.card.symm ▸ Nat.zero_lt_of_lt hG.one_lt_card) Nat.one_pos⟩ =
        srgEigNeg k ℓ μ := by
  have hcard : 0 < Fintype.card V := hG.isSRGWith.card.symm ▸ Nat.zero_lt_of_lt hG.one_lt_card
  let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hcard Nat.one_pos⟩
  change G.adjEigenvalues idx = srgEigNeg k ℓ μ
  have hmem_lam : G.adjEigenvalues idx ∈ G.adjSpectrum := by
    rw [G.adjSpectrum_def]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ idx)
  have hmem_s : srgEigNeg k ℓ μ ∈ G.adjSpectrum :=
    (hG.mem_adjSpectrum_iff _).mpr (Or.inr (Or.inr rfl))
  rw [G.adjSpectrum_def] at hmem_s
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem_s
  have hle : G.adjEigenvalues idx ≤ srgEigNeg k ℓ μ := by
    rw [← hj]
    exact G.adjEigenvalues_antitone (Nat.le_sub_one_of_lt j.isLt)
  rcases (hG.mem_adjSpectrum_iff _).mp hmem_lam with hk | hr | hs
  · rw [hk] at hle; linarith [hG.srgEigNeg_lt_srgEigPos, hG.srgEigPos_lt_k]
  · rw [hr] at hle; linarith [hG.srgEigNeg_lt_srgEigPos]
  · exact hs

/-- Characterization of `PaperLib.SimpleGraph.IsHoffmanCoclique` on a primitive strongly regular
graph in terms of `srgEigNeg k ℓ μ`. -/
theorem isHoffmanCoclique_iff_isPrimitiveSRG {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    (C : Finset V) :
    IsHoffmanCoclique G C ↔
      G.IsIndepSet (C : Set V) ∧
        (C.card : ℝ) = (v : ℝ) * srgEigNeg k ℓ μ / (srgEigNeg k ℓ μ - k) := by
  rw [isHoffmanCoclique_iff, hG.adjEigenvalues_last, hG.isSRGWith.card]
  constructor
  · rintro ⟨hS, k', hreg', _, hcard⟩
    obtain ⟨x⟩ := hG.nonempty
    have hk_eq : k' = k := by rw [← hreg' x, hG.isSRGWith.regular x]
    subst hk_eq
    exact ⟨hS, hcard⟩
  · rintro ⟨hS, hcard⟩
    exact ⟨hS, k, hG.isSRGWith.regular, hG.k_pos, hcard⟩

/-- The centered indicator vector `1_C - (|C| / |V|) 1` of a Hoffman coclique `C` belongs to the
Euclidean eigenspace of the least adjacency eigenvalue `s` of `G` (which is strictly negative). -/
theorem IsHoffmanCoclique.centeredIndicator_mem_adjEuclideanEigenspace {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : IsHoffmanCoclique G C) :
    let s := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    s < 0 ∧
      WithLp.toLp 2 (fun v ↦ (if v ∈ C then (1 : ℝ) else 0) - (C.card : ℝ) / Fintype.card V) ∈
        G.adjEuclideanEigenspace s := by
  obtain ⟨hS, k, hreg, hk, hcard⟩ := (isHoffmanCoclique_iff G C).mp hC
  let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let s : ℝ := G.adjEigenvalues idx
  let hnorm := G.isHermitian_normAdjMatrix k
  let μ_min : ℝ := hnorm.eigenvalues₀ idx
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hμ_eq : μ_min = s / (k : ℝ) := by
    have h := G.eigenvalues₀_normAdjMatrix_eq hk_pos idx
    simpa [hnorm, μ_min, s, adjEigenvalues_def] using h
  have hμ_lt : μ_min < 0 := G.eigenvalues₀_last_normAdjMatrix_lt_zero hreg hk
  have hs_lt : s < 0 := by
    have hmul : s = (k : ℝ) * μ_min := by rw [hμ_eq, mul_div_cancel₀ _ hk_pos.ne']
    rw [hmul]
    exact mul_neg_of_pos_of_neg hk_pos hμ_lt
  have hs_sub_ne : s - (k : ℝ) ≠ 0 := by linarith
  have hk_sub_ne : (k : ℝ) - s ≠ 0 := by linarith
  have h1_sub_ne : 1 - μ_min ≠ 0 := by linarith
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hratio : (C.card : ℝ) / Fintype.card V = (-μ_min) / (1 - μ_min) := by
    change (C.card : ℝ) = (Fintype.card V : ℝ) * s / (s - k) at hcard
    rw [hcard, hμ_eq]
    field_simp [hn_pos.ne', hk_pos.ne', hs_sub_ne, hk_sub_ne, h1_sub_ne]
    ring
  have hmem := G.mem_adjEuclideanEigenspace_of_hoffman_eq hreg hk hS hratio
  dsimp only at hmem
  have hks : (k : ℝ) * μ_min = s := by rw [hμ_eq, mul_div_cancel₀ _ hk_pos.ne']
  change WithLp.toLp 2 (fun v ↦ (if v ∈ C then (1 : ℝ) else 0) - (C.card : ℝ) / Fintype.card V) ∈
      G.adjEuclideanEigenspace ((k : ℝ) * μ_min) at hmem
  rw [hks] at hmem
  exact ⟨hs_lt, hmem⟩

/-- Every vertex `x ∉ C` outside a Hoffman coclique `C` in a `k`-regular graph (`1 ≤ k`) has
exactly `-s` neighbors in `C`, where `s` is the least adjacency eigenvalue of `G`. -/
theorem IsHoffmanCoclique.card_neighborFinset_inter_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : IsHoffmanCoclique G C) {x : V} (hx : x ∉ C) :
    ((G.neighborFinset x ∩ C).card : ℝ) =
      -G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  obtain ⟨_, k, hreg, hk, hcard⟩ := (isHoffmanCoclique_iff G C).mp hC
  obtain ⟨_, hmem⟩ := hC.centeredIndicator_mem_adjEuclideanEigenspace
  let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let s : ℝ := G.adjEigenvalues idx
  let y : V → ℝ := fun v ↦ (if v ∈ C then (1 : ℝ) else 0) - (C.card : ℝ) / Fintype.card V
  have heig : G.adjMatrix ℝ *ᵥ y = s • y :=
    (G.mem_adjEuclideanEigenspace_iff s (WithLp.toLp 2 y)).mp hmem
  have hx_row := congrFun heig x
  have hLHS : (G.adjMatrix ℝ *ᵥ y) x =
      ((G.neighborFinset x ∩ C).card : ℝ) - (k : ℝ) * ((C.card : ℝ) / Fintype.card V) := by
    rw [adjMatrix_mulVec_apply]
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
      hreg x, nsmul_eq_mul]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter]
  have hRHS : (s • y) x = -s * ((C.card : ℝ) / Fintype.card V) := by
    simp only [Pi.smul_apply, smul_eq_mul, y, hx, ↓reduceIte, zero_sub]
    ring
  rw [hLHS, hRHS] at hx_row
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs_sub_ne : s - (k : ℝ) ≠ 0 := by
    have hs_lt := hC.centeredIndicator_mem_adjEuclideanEigenspace.1
    change s < 0 at hs_lt
    linarith
  have hratio : (C.card : ℝ) / Fintype.card V = s / (s - k) := by
    change (C.card : ℝ) = (Fintype.card V : ℝ) * s / (s - k) at hcard
    rw [hcard]
    field_simp [hn_pos.ne', hs_sub_ne]
  have hcalc : ((G.neighborFinset x ∩ C).card : ℝ) = ((k : ℝ) - s) * (s / (s - k)) := by
    rw [← hratio]; linarith
  rw [hcalc]
  change ((k : ℝ) - s) * (s / (s - (k : ℝ))) = -s
  field_simp [hs_sub_ne]
  ring

/-- A Hoffman coclique is a proper subset of the vertex set (`C ≠ Finset.univ`). -/
theorem IsHoffmanCoclique.ne_univ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} (hC : IsHoffmanCoclique G C) :
    C ≠ Finset.univ := by
  obtain ⟨hS, k, hreg, hk, _⟩ := (isHoffmanCoclique_iff G C).mp hC
  intro huniv
  obtain ⟨x⟩ := ‹Nonempty V›
  have hxdeg : 0 < (G.neighborFinset x).card := by
    rw [G.card_neighborFinset_eq_degree, hreg x]; exact hk
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hxdeg
  have hadj := (G.mem_neighborFinset x y).mp hy
  exact hS (huniv ▸ Finset.mem_univ x) (huniv ▸ Finset.mem_univ y) hadj.ne hadj

/-- The complement `Cᶜ` of a Hoffman coclique is nonempty. -/
theorem IsHoffmanCoclique.nonempty_compl {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} (hC : IsHoffmanCoclique G C) :
    Cᶜ.Nonempty :=
  Finset.ne_empty_iff_nonempty.mp fun h ↦
    hC.ne_univ (by rw [← compl_compl C, h, Finset.compl_empty])

/-- In a primitive strongly regular graph containing a Hoffman coclique, the least eigenvalue
`srgEigNeg k ℓ μ` is a negative integer `-(sNat : ℝ)` with `2 ≤ sNat`. -/
theorem exists_nat_srgEigNeg_of_isHoffmanCoclique {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C) :
    ∃ sNat : ℕ, 2 ≤ sNat ∧ srgEigNeg k ℓ μ = -(sNat : ℝ) := by
  obtain ⟨x, hx⟩ := hC.nonempty_compl
  have hx' : x ∉ C := Finset.mem_compl.mp hx
  have hinter := hC.card_neighborFinset_inter_eq hx'
  rw [hG.adjEigenvalues_last] at hinter
  refine ⟨(G.neighborFinset x ∩ C).card, ?_, ?_⟩
  · have hlt : (1 : ℝ) < ((G.neighborFinset x ∩ C).card : ℝ) := by
      linarith [hinter, hG.srgEigNeg_lt_neg_one]
    exact_mod_cast hlt
  · linarith

/-- Every Hoffman coclique in a primitive strongly regular graph has cardinality at least `2`. -/
theorem two_le_card_of_isHoffmanCoclique {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ} (hG : IsPrimitiveSRG G v k ℓ μ)
    {C : Finset V} (hC : IsHoffmanCoclique G C) :
    2 ≤ C.card := by
  obtain ⟨sNat, hs2, hs⟩ := exists_nat_srgEigNeg_of_isHoffmanCoclique hG hC
  have hkn : k + 1 < v := hG.k_add_one_lt_v
  have hv : 1 < v := hG.one_lt_card
  have heq := ((isHoffmanCoclique_iff_isPrimitiveSRG hG C).mp hC).2
  rw [hs] at heq
  have hden : -(sNat : ℝ) - (k : ℝ) < 0 := by
    have : (2 : ℝ) ≤ (sNat : ℝ) := by exact_mod_cast hs2
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmul : (C.card : ℝ) * ((k : ℝ) + (sNat : ℝ)) = (v : ℝ) * (sNat : ℝ) := by
    rw [heq]
    field_simp [hden.ne]
    ring
  by_contra hlt
  have hc1 : (C.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : C.card ≤ 1)
  have hks_pos : (0 : ℝ) < (k : ℝ) + (sNat : ℝ) := by
    have : (2 : ℝ) ≤ (sNat : ℝ) := by exact_mod_cast hs2
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hle1 : (v : ℝ) * (sNat : ℝ) ≤ (k : ℝ) + (sNat : ℝ) := by nlinarith
  have hle2 : ((v : ℝ) - 1) * (sNat : ℝ) ≤ (k : ℝ) := by linarith
  have hv1_real : (1 : ℝ) < (v : ℝ) := Nat.one_lt_cast.mpr hv
  have hv1 : (0 : ℝ) < (v : ℝ) - 1 := by linarith
  have hs2' : (2 : ℝ) ≤ (sNat : ℝ) := by exact_mod_cast hs2
  have h2 : (2 : ℝ) * ((v : ℝ) - 1) ≤ ((v : ℝ) - 1) * (sNat : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < (v : ℝ) - 1 := by
    have hk1 : (k : ℝ) + 1 < (v : ℝ) := by exact_mod_cast hkn
    linarith
  linarith

/-- In a primitive strongly regular graph containing a Hoffman coclique, the larger non-principal
eigenvalue `srgEigPos k ℓ μ` is a positive integer `(rNat : ℝ)` with `1 ≤ rNat`. -/
theorem exists_nat_srgEigPos_of_isHoffmanCoclique {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C) :
    ∃ rNat : ℕ, 1 ≤ rNat ∧ srgEigPos k ℓ μ = (rNat : ℝ) := by
  obtain ⟨sNat, _, hs⟩ := exists_nat_srgEigNeg_of_isHoffmanCoclique hG hC
  have hsum := srgEigPos_add_srgEigNeg k ℓ μ
  let z : ℤ := (ℓ : ℤ) - (μ : ℤ) + (sNat : ℤ)
  have hr_eq : srgEigPos k ℓ μ = (z : ℝ) := by
    simp only [z, Int.cast_add, Int.cast_sub, Int.cast_natCast]
    linarith [hsum, hs]
  have hz_pos : 0 < z := by exact_mod_cast hr_eq ▸ hG.srgEigPos_pos
  refine ⟨z.toNat, by omega, ?_⟩
  rw [hr_eq, ← Int.cast_natCast, Int.toNat_of_nonneg hz_pos.le]

/-- If `srgEigNeg k ℓ μ = -(sNat : ℝ)` in a primitive strongly regular graph with a Hoffman
coclique `C`, then `sNat < k` (in particular `sNat ≤ k`). -/
theorem nat_srgEigNeg_lt_k_of_isHoffmanCoclique {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C)
    {sNat : ℕ} (hs : srgEigNeg k ℓ μ = -(sNat : ℝ)) :
    sNat < k := by
  obtain ⟨rNat, hr1, hr⟩ := exists_nat_srgEigPos_of_isHoffmanCoclique hG hC
  have hΔ := (hG.isSRGWith.srgDiscriminant_pos hG.μ_pos hG.k_add_one_lt_v).le
  have hmul := srgEigPos_mul_srgEigNeg hΔ
  rw [hr, hs] at hmul
  have hk_eq : k = rNat * sNat + μ := by
    have hk_real : (k : ℝ) = (rNat : ℝ) * (sNat : ℝ) + (μ : ℝ) := by linarith
    exact_mod_cast hk_real
  have hμ_pos : 0 < μ := hG.μ_pos
  nlinarith

/-- For a primitive strongly regular graph `G` with a Hoffman coclique `C` and least eigenvalue
`srgEigNeg k ℓ μ = -(sNat : ℝ)`, the induced subgraph `G.induce (Cᶜ : Set V)` is regular of degree
`k - sNat`. -/
theorem induce_compl_isRegularOfDegree_of_isHoffmanCoclique {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k ℓ μ : ℕ}
    (hG : IsPrimitiveSRG G v k ℓ μ) {C : Finset V} (hC : IsHoffmanCoclique G C)
    {sNat : ℕ} (hs : srgEigNeg k ℓ μ = -(sNat : ℝ)) :
    (G.induce (Cᶜ : Set V)).IsRegularOfDegree (k - sNat) := by
  intro x
  have hx_not : x.val ∉ C := Finset.mem_coe.not.mp x.property
  have hinter_real : ((G.neighborFinset x.val ∩ C).card : ℝ) = (sNat : ℝ) := by
    have h := hC.card_neighborFinset_inter_eq hx_not
    rw [hG.adjEigenvalues_last, hs, neg_neg] at h
    exact h
  have hinter : (G.neighborFinset x.val ∩ C).card = sNat := by exact_mod_cast hinter_real
  have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset x.val) C
  rw [G.card_neighborFinset_eq_degree, hG.isSRGWith.regular x.val, hinter] at hsplit
  rw [← card_neighborFinset_eq_degree]
  have hcard_eq : ((G.induce (Cᶜ : Set V)).neighborFinset x).card =
      (G.neighborFinset x.val \ C).card := by
    refine Finset.card_bij (fun y _ ↦ y.val) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighborFinset, induce_adj] at hy
      exact Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset x.val y.val).mpr hy, Finset.mem_coe.not.mp y.property⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro w hw
      obtain ⟨hadj, hnot⟩ := Finset.mem_sdiff.mp hw
      exact ⟨⟨w, Finset.mem_coe.not.mpr hnot⟩,
        (mem_neighborFinset _ _ _).mpr ((G.mem_neighborFinset x.val w).mp hadj), rfl⟩
  omega

end HoffmanCoclique

/-! ### 3. Concrete `[Nontrivial]` Witnesses for `IsPrimitiveSRG` and `IsHoffmanCoclique` -/

section ConcreteWitnesses

/-- The $3 \times 3$ Rook's graph `K_3 □ K_3` is strongly regular with parameters `(9, 4, 1, 2)`.
-/
theorem isSRGWith_top_fin_three_boxProd
    [inst : DecidableRel ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj] :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).IsSRGWith 9 4 1 2 := by
  let dec : DecidableRel ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj :=
    fun x y ↦ inferInstanceAs (Decidable (x.1 ≠ y.1 ∧ x.2 = y.2 ∨ x.2 ≠ y.2 ∧ x.1 = y.1))
  have hinst : inst = dec := Subsingleton.elim _ _
  subst hinst
  refine
    { card := by decide
      regular := fun x ↦ by
        rw [← card_neighborFinset_eq_degree]
        revert x
        decide
      of_adj := fun u v huv ↦ by
        rw [← Set.toFinset_card]
        revert u v huv
        decide
      of_not_adj := fun u v hne hnadj ↦ by
        rw [← Set.toFinset_card]
        revert u v hne hnadj
        decide }

/-- The $3 \times 3$ Rook's graph `K_3 □ K_3` is a primitive strongly regular graph with
parameters `(9, 4, 1, 2)`. -/
theorem isPrimitiveSRG_top_fin_three_boxProd
    [DecidableRel ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj] :
    IsPrimitiveSRG ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) 9 4 1 2 :=
  (isPrimitiveSRG_iff_param _ 9 4 1 2).mpr
    ⟨isSRGWith_top_fin_three_boxProd, by decide, by decide, by decide⟩

/-- The diagonal `{(0, 0), (1, 1), (2, 2)}` is a Hoffman coclique in `K_3 □ K_3`. -/
theorem isHoffmanCoclique_top_fin_three_boxProd
    [DecidableRel ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj] :
    IsHoffmanCoclique ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3)))
      ({(0, 0), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) := by
  rw [isHoffmanCoclique_iff_isPrimitiveSRG isPrimitiveSRG_top_fin_three_boxProd]
  have hind : ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).IsIndepSet
      (({(0, 0), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
    intro u hu v hv huv hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp at huv hadj
  have hdisc : srgDiscriminant 4 1 2 = 9 := by rw [srgDiscriminant_def]; norm_num
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs_val : srgEigNeg 4 1 2 = -2 := by rw [srgEigNeg_def, hdisc, hsqrt9]; norm_num
  have hcard : ({(0, 0), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)).card = 3 := by decide
  refine ⟨hind, ?_⟩
  rw [hcard, hs_val]
  norm_num

/-- The Petersen graph `kneserGraph (Fin 5) 2` is strongly regular with parameters `(10, 3, 0, 1)`.
-/
theorem isSRGWith_kneserGraph_fin_five_two :
    (kneserGraph (Fin 5) 2).IsSRGWith 10 3 0 1 where
  card := by rw [card_finset_card_eq 2, Fintype.card_fin]; decide
  regular s := by
    rw [← card_neighborFinset_eq_degree]
    have hcard_bij : ((kneserGraph (Fin 5) 2).neighborFinset s).card =
        (s.valᶜ.powersetCard 2).card := by
      refine Finset.card_bij (fun t _ ↦ t.val) ?_ ?_ ?_
      · intro t ht
        rw [mem_neighborFinset, kneserGraph_adj_iff_disjoint (by omega)] at ht
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_compl_iff_disjoint_left.mpr ht, t.property⟩
      · intro t₁ _ t₂ _ h
        exact Subtype.ext h
      · intro u hu
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hu
        refine ⟨⟨u, hcard⟩, ?_, rfl⟩
        rw [mem_neighborFinset, kneserGraph_adj_iff_disjoint (by omega)]
        exact Finset.subset_compl_iff_disjoint_left.mp hsub
    have hcompl_card : s.valᶜ.card = 3 := by
      rw [Finset.card_compl, Fintype.card_fin, s.property]
    rw [hcard_bij, Finset.card_powersetCard, hcompl_card]
    decide
  of_adj s t hadj := by
    rw [kneserGraph_adj_iff_disjoint (by omega)] at hadj
    have hu_card : (s.val ∪ t.val).card = 4 := by
      rw [Finset.card_union_of_disjoint hadj, s.property, t.property]
    have hcompl_card : (s.val ∪ t.val)ᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hu_card]
    have hempty : IsEmpty ((kneserGraph (Fin 5) 2).commonNeighbors s t) := ⟨fun ⟨u, hu⟩ ↦ by
      rw [mem_commonNeighbors] at hu
      have hds := (kneserGraph_adj_iff_disjoint (by omega) s u).mp hu.1
      have hdt := (kneserGraph_adj_iff_disjoint (by omega) t u).mp hu.2
      have hsub : u.val ⊆ (s.val ∪ t.val)ᶜ := Finset.subset_compl_iff_disjoint_left.mpr
        (Finset.disjoint_union_left.mpr ⟨hds, hdt⟩)
      have hle := Finset.card_le_card hsub
      rw [u.property, hcompl_card] at hle
      omega⟩
    exact Fintype.card_eq_zero
  of_not_adj s t hne hnadj := by
    rw [kneserGraph_adj_iff_disjoint (by omega), Finset.not_disjoint_iff_nonempty_inter] at hnadj
    have hinter_pos : 1 ≤ (s.val ∩ t.val).card := Finset.card_pos.mpr hnadj
    have hinter_lt : (s.val ∩ t.val).card < 2 := by
      by_contra hge
      have hle : 2 ≤ (s.val ∩ t.val).card := by omega
      have hs_eq : s.val ∩ t.val = s.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [s.property]; exact hle)
      have ht_eq : s.val ∩ t.val = t.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [t.property]; exact hle)
      exact hne (Subtype.ext (hs_eq.symm.trans ht_eq))
    have hinter_eq : (s.val ∩ t.val).card = 1 := by omega
    have hunion_card : (s.val ∪ t.val).card = 3 := by
      have h := Finset.card_union_add_card_inter s.val t.val
      rw [s.property, t.property, hinter_eq] at h
      omega
    have hcompl_card : (s.val ∪ t.val)ᶜ.card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hunion_card]
    let u₀ : {u : Finset (Fin 5) // u.card = 2} := ⟨(s.val ∪ t.val)ᶜ, hcompl_card⟩
    have hu₀_mem : u₀ ∈ (kneserGraph (Fin 5) 2).commonNeighbors s t := by
      rw [mem_commonNeighbors, kneserGraph_adj_iff_disjoint (by omega),
        kneserGraph_adj_iff_disjoint (by omega)]
      have hdisj :=
        Finset.subset_compl_iff_disjoint_left.mp (Finset.Subset.rfl : u₀.val ⊆ (s.val ∪ t.val)ᶜ)
      exact Finset.disjoint_union_left.mp hdisj
    have huniq : Unique ((kneserGraph (Fin 5) 2).commonNeighbors s t) :=
      { default := ⟨u₀, hu₀_mem⟩
        uniq := fun ⟨u, hu⟩ ↦ Subtype.ext <| Subtype.ext <| by
          rw [mem_commonNeighbors, kneserGraph_adj_iff_disjoint (by omega),
            kneserGraph_adj_iff_disjoint (by omega)] at hu
          have hsub : u.val ⊆ (s.val ∪ t.val)ᶜ := Finset.subset_compl_iff_disjoint_left.mpr
            (Finset.disjoint_union_left.mpr hu)
          exact Finset.eq_of_subset_of_card_le hsub (by rw [u.property, hcompl_card]) }
    exact Fintype.card_unique

/-- The Petersen graph `kneserGraph (Fin 5) 2` is a primitive strongly regular graph with
parameters `(10, 3, 0, 1)`. -/
theorem isPrimitiveSRG_kneserGraph_fin_five_two :
    IsPrimitiveSRG (kneserGraph (Fin 5) 2) 10 3 0 1 :=
  (isPrimitiveSRG_iff_param _ 10 3 0 1).mpr
    ⟨isSRGWith_kneserGraph_fin_five_two, by decide, by decide, by decide⟩

/-- The `4`-star `{s | 0 ∈ s}` is a Hoffman coclique in the Petersen graph `kneserGraph (Fin 5) 2`.
-/
theorem isHoffmanCoclique_kneserGraph_fin_five_two :
    let _hne : Nonempty {s : Finset (Fin 5) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩
    IsHoffmanCoclique (kneserGraph (Fin 5) 2)
      (Finset.univ.filter fun s : {s : Finset (Fin 5) // s.card = 2} ↦ (0 : Fin 5) ∈ s.val) := by
  intro _hne
  let C : Finset {s : Finset (Fin 5) // s.card = 2} :=
    Finset.univ.filter fun s ↦ (0 : Fin 5) ∈ s.val
  rw [isHoffmanCoclique_iff_isPrimitiveSRG isPrimitiveSRG_kneserGraph_fin_five_two]
  have hind : (kneserGraph (Fin 5) 2).IsIndepSet (C : Set {s : Finset (Fin 5) // s.card = 2}) := by
    intro s hs t ht _ hadj
    have hs0 : (0 : Fin 5) ∈ s.val := (Finset.mem_filter.mp hs).2
    have ht0 : (0 : Fin 5) ∈ t.val := (Finset.mem_filter.mp ht).2
    exact Finset.disjoint_left.mp hadj.2 hs0 ht0
  have hcardC : C.card = 4 := by
    have hbij : (Finset.univ.erase (0 : Fin 5)).card = C.card := by
      refine Finset.card_bij
        (fun x hx ↦ ⟨{0, x}, Finset.card_pair (Finset.mem_erase.mp hx).1.symm⟩) ?_ ?_ ?_
      · intro x _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      · intro x₁ hx₁ x₂ hx₂ h
        have hmem : x₁ ∈ ({0, x₁} : Finset (Fin 5)) := by simp
        have hval : ({0, x₁} : Finset (Fin 5)) = {0, x₂} := congrArg Subtype.val h
        rw [hval] at hmem
        rcases Finset.mem_insert.mp hmem with h0 | h12
        · exact absurd h0 (Finset.mem_erase.mp hx₁).1
        · exact Finset.mem_singleton.mp h12
      · intro s hs
        have hs0 : (0 : Fin 5) ∈ s.val := (Finset.mem_filter.mp hs).2
        have h1 : (s.val.erase 0).card = 1 := by rw [Finset.card_erase_of_mem hs0, s.property]
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have hx_mem : x ∈ s.val.erase 0 := by rw [hx]; exact Finset.mem_singleton_self x
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx_mem).1
        refine ⟨x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩, Subtype.ext ?_⟩
        rw [← Finset.insert_erase hs0, hx]
    rw [← hbij]
    decide
  have hdisc : srgDiscriminant 3 0 1 = 9 := by rw [srgDiscriminant_def]; norm_num
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs_val : srgEigNeg 3 0 1 = -2 := by rw [srgEigNeg_def, hdisc, hsqrt9]; norm_num
  refine ⟨hind, ?_⟩
  change (C.card : ℝ) = (10 : ℝ) * srgEigNeg 3 0 1 / (srgEigNeg 3 0 1 - 3)
  rw [hcardC, hs_val]
  norm_num

end ConcreteWitnesses

end PaperLib.SimpleGraph
