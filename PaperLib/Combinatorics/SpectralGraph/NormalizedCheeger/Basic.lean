/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Graph Volume, Edge Cheeger Constant, and Second Normalized Laplacian Eigenvalue

This module develops the basic combinatorial and spectral invariants needed for the normalized
Cheeger inequality on finite simple graphs `SimpleGraph V`:

1. **Graph volume (`PaperLib.SimpleGraph.volume`)**: degree sum over a vertex finset, with empty/
   singleton/universe evaluations, complement sum identity, monotonicity, isomorphism invariance,
   strict positivity on connected nontrivial graphs, regular-graph evaluation, and edge-boundary
   bound `(G.edgeBoundaryFinset S).card ≤ PaperLib.SimpleGraph.volume G S`.
2. **Cheeger cut ratio and edge Cheeger constant (`PaperLib.SimpleGraph.cheegerCutRatio`,
   `PaperLib.SimpleGraph.edgeCheegerConstant`)**: cut expansion `|∂_G S| / min (vol S) (vol Sᶜ)`
   and its minimum over proper nonempty cuts when `2 ≤ Fintype.card V` (defaulting to `0`
   otherwise), proving `[0, 1]`-enclosure, complement symmetry, cut attainment, strict positivity
   on connected graphs with `2 ≤ Fintype.card V`, and isomorphism invariance.
3. **Second-smallest normalized Laplacian eigenvalue
   (`PaperLib.SimpleGraph.normLapSecondEigenvalue`)**: the eigenvalue
   `eigenvalues₀ ⟨Fintype.card V - 2, _⟩` of `G.normLapMatrix` (defaulting to `0` when
   `Fintype.card V ≤ 1`), `[0, 2]`-enclosure, isomorphism invariance, kernel characterization
   `ker ℒ(G) = span {√deg}` and strict spectral gap `0 < ν₂(G)` on connected graphs, variational
   Rayleigh lower bound and eigenfunction attainment in `G.lapMatrix ℝ` generalized-eigenvector
   form, and the regular-graph identity `ν₂(G) = a(G) / k`.
4. **Concrete witnesses**: evaluations of `PaperLib.SimpleGraph.edgeCheegerConstant` and
   `PaperLib.SimpleGraph.normLapSecondEigenvalue` on `K₂ = (⊤ : SimpleGraph (Fin 2))` (`1` and
   `2`) and the edgeless graph `(⊥ : SimpleGraph (Fin 2))` (`0` and `0`).

## Main definitions

- `PaperLib.SimpleGraph.volume`: degree sum `∑ v ∈ S, G.degree v` of a vertex finset `S`.
- `PaperLib.SimpleGraph.cheegerCutRatio`: cut ratio `|∂_G S| / min (vol S) (vol Sᶜ)`.
- `PaperLib.SimpleGraph.edgeCheegerConstant`: minimum of `cheegerCutRatio` over proper nonempty
  cuts when `2 ≤ Fintype.card V`, and `0` otherwise.
- `PaperLib.SimpleGraph.normLapSecondEigenvalue`: second-smallest eigenvalue `ν₂(G)` of
  `G.normLapMatrix` when `2 ≤ Fintype.card V`, and `0` otherwise.

## Main results

- **Graph volume**: `PaperLib.SimpleGraph.volume_def`, `PaperLib.SimpleGraph.volume_empty`,
  `PaperLib.SimpleGraph.volume_singleton`, `PaperLib.SimpleGraph.volume_mono`,
  `PaperLib.SimpleGraph.volume_univ`, `PaperLib.SimpleGraph.volume_add_volume_compl`,
  `PaperLib.SimpleGraph.Iso.volume_image`,
  `PaperLib.SimpleGraph.Connected.volume_pos_of_nonempty`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.volume_eq`,
  `PaperLib.SimpleGraph.card_edgeBoundaryFinset_le_volume`.
- **Cheeger cut ratio & edge Cheeger constant**: `PaperLib.SimpleGraph.cheegerCutRatio_def`,
  `PaperLib.SimpleGraph.cheegerCutRatio_nonneg`, `PaperLib.SimpleGraph.cheegerCutRatio_compl`,
  `PaperLib.SimpleGraph.cheegerCutRatio_le_one`,
  `PaperLib.SimpleGraph.Connected.cheegerCutRatio_pos`,
  `PaperLib.SimpleGraph.Iso.card_edgeBoundaryFinset_image`,
  `PaperLib.SimpleGraph.Iso.cheegerCutRatio_image`,
  `PaperLib.SimpleGraph.edgeCheegerConstant_def`,
  `PaperLib.SimpleGraph.edgeCheegerConstant_of_card_le_one`,
  `PaperLib.SimpleGraph.edgeCheegerConstant_nonneg`,
  `PaperLib.SimpleGraph.edgeCheegerConstant_le_one`,
  `PaperLib.SimpleGraph.edgeCheegerConstant_le_cheegerCutRatio`,
  `PaperLib.SimpleGraph.exists_finset_cheegerCutRatio_eq_edgeCheegerConstant`,
  `PaperLib.SimpleGraph.Connected.edgeCheegerConstant_pos`,
  `PaperLib.SimpleGraph.Iso.edgeCheegerConstant_eq`,
  `PaperLib.SimpleGraph.edgeCheegerConstant_bot`.
- **Second normalized Laplacian eigenvalue & variational theory**:
  `PaperLib.SimpleGraph.normLapSecondEigenvalue_def`,
  `PaperLib.SimpleGraph.normLapSecondEigenvalue_of_card_le_one`,
  `PaperLib.SimpleGraph.normLapSecondEigenvalue_nonneg`,
  `PaperLib.SimpleGraph.normLapSecondEigenvalue_le_two`,
  `PaperLib.SimpleGraph.Iso.normLapSecondEigenvalue_eq`,
  `PaperLib.SimpleGraph.normLapSecondEigenvalue_bot`,
  `PaperLib.SimpleGraph.eigenvalues₀_last_normLapMatrix_eq_zero`,
  `PaperLib.SimpleGraph.Connected.normLapMatrix_mulVec_eq_zero_iff`,
  `PaperLib.SimpleGraph.Connected.ker_toEuclideanLin_normLapMatrix`,
  `PaperLib.SimpleGraph.Connected.normLapSecondEigenvalue_pos`,
  `PaperLib.SimpleGraph.Connected.normLapSecondEigenvalue_mul_sum_degree_sq_le`,
  `PaperLib.SimpleGraph.Connected.exists_eigenfunction_normLapSecondEigenvalue`,
  `PaperLib.SimpleGraph.normLapMatrix_eq_inv_smul_lapMatrix_of_regular`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.edgeCheegerConstant_top_fin_two`,
  `PaperLib.SimpleGraph.edgeCheegerConstant_bot_fin_two`,
  `PaperLib.SimpleGraph.normLapSecondEigenvalue_top_fin_two`,
  `PaperLib.SimpleGraph.normLapSecondEigenvalue_bot_fin_two`.

## References

- N. Alon and V. D. Milman, *λ₁, isoperimetric inequalities for graphs, and superconcentrators*,
  J. Combin. Theory Ser. B 38 (1985), no. 1, 73–88, DOI 10.1016/0095-8956(85)90092-9.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, vol. 184, Springer, 1998,
  DOI 10.1007/978-1-4612-0619-4.
- F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics,
  vol. 92, AMS, 1997, DOI 10.1090/cbms/092.
- F. Chung, *Laplacians and the Cheeger inequality for directed graphs*, Ann. Comb. 9 (2005),
  no. 1, 1–19, DOI 10.1007/s00026-005-0237-z.
- B. Mohar, *Isoperimetric numbers of graphs*, J. Combin. Theory Ser. B 47 (1989), no. 3,
  274–291, DOI 10.1016/0095-8956(89)90029-4.
- B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics,
  EMS Press, 2018, DOI 10.4171/188.
* M. Rajesh Kannan, Rahul Roy, *On the $l_\infty$-analog of Algebraic Connectivity*,
  arXiv:2507.22015 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Graph Volume -/

section Volume

/-- The volume `vol_G(S)` of a vertex finset `S` in a finite simple graph `G`, defined as the sum
of the degrees of the vertices in `S`. -/
noncomputable def volume {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  let _ := Classical.decRel G.Adj
  ∑ v ∈ S, G.degree v

/-- Definitional expansion of `PaperLib.SimpleGraph.volume`. -/
theorem volume_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    volume G S = ∑ v ∈ S, G.degree v := by
  unfold volume
  congr!

/-- The volume of the empty vertex finset is `0`. -/
@[simp, grind =]
theorem volume_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    volume G ∅ = 0 := by
  classical
  simp [volume_def]

/-- The volume of a singleton vertex finset `{v}` equals `G.degree v`. -/
@[simp, grind =]
theorem volume_singleton {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    volume G {v} = G.degree v := by
  simp [volume_def]

/-- Graph volume is monotone with respect to finset inclusion. -/
@[gcongr]
theorem volume_mono {V : Type*} [Fintype V] (G : SimpleGraph V) {S T : Finset V}
    (h : S ⊆ T) :
    volume G S ≤ volume G T := by
  classical
  rw [volume_def, volume_def]
  exact Finset.sum_le_sum_of_subset h

/-- The total volume of a finite simple graph equals twice its number of edges. -/
theorem volume_univ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    volume G Finset.univ = 2 * G.edgeFinset.card := by
  rw [volume_def]
  exact G.sum_degrees_eq_twice_card_edges

/-- The volumes of a vertex finset and its complement sum to the total volume of the graph. -/
theorem volume_add_volume_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    volume G S + volume G Sᶜ = volume G Finset.univ := by
  classical
  simp only [volume_def]
  exact Finset.sum_add_sum_compl S (fun v ↦ G.degree v)

/-- Graph isomorphisms preserve vertex-set volumes under `Finset.image`. -/
@[simp, grind =]
theorem Iso.volume_image {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    volume H (S.image e) = volume G S := by
  classical
  rw [volume_def, volume_def, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  exact Finset.sum_congr rfl fun v _ ↦ e.degree_eq v

/-- In a connected graph on a nontrivial finite vertex type, every nonempty vertex subset has
strictly positive volume. -/
theorem Connected.volume_pos_of_nonempty {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    0 < volume G S := by
  classical
  obtain ⟨v, hv⟩ := hS
  rw [volume_def]
  have hdeg : 0 < G.degree v := hconn.preconnected.degree_pos_of_nontrivial v
  exact lt_of_lt_of_le hdeg (Finset.single_le_sum (fun x _ ↦ Nat.zero_le (G.degree x)) hv)

/-- In a `k`-regular finite graph, the volume of `S` equals `S.card * k`. -/
theorem IsRegularOfDegree.volume_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hreg : G.IsRegularOfDegree k) (S : Finset V) :
    volume G S = S.card * k := by
  classical
  rw [volume_def]
  trans ∑ _v ∈ S, k
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    convert hreg.degree_eq v
  · simp

/-- The edge boundary size of `S` is at most the volume of `S`. -/
theorem card_edgeBoundaryFinset_le_volume {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.edgeBoundaryFinset S).card ≤ volume G S := by
  rw [volume_def, G.sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset S]
  exact Nat.le_add_left _ _

end Volume

/-! ### 2. Cheeger Cut Ratio and Edge Cheeger Constant -/

section CheegerConstant

/-- The Cheeger cut ratio (conductance) of a vertex finset `S` in a finite simple graph `G`:
`|∂_G S| / min (vol_G S) (vol_G Sᶜ)`. When the denominator is `0`, division in `ℝ` defaults to `0`.
-/
noncomputable def cheegerCutRatio {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  ((G.edgeBoundaryFinset S).card : ℝ) / (min (volume G S) (volume G Sᶜ) : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.cheegerCutRatio`. -/
theorem cheegerCutRatio_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    cheegerCutRatio G S =
      ((G.edgeBoundaryFinset S).card : ℝ) / (min (volume G S) (volume G Sᶜ) : ℝ) := by
  unfold cheegerCutRatio
  congr!

/-- The Cheeger cut ratio is always nonnegative. -/
theorem cheegerCutRatio_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    0 ≤ cheegerCutRatio G S := by
  classical
  rw [cheegerCutRatio_def]
  positivity

/-- Complement symmetry of `PaperLib.SimpleGraph.cheegerCutRatio`. -/
@[simp, grind =]
theorem cheegerCutRatio_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    cheegerCutRatio G Sᶜ = cheegerCutRatio G S := by
  classical
  rw [cheegerCutRatio_def, cheegerCutRatio_def, G.edgeBoundaryFinset_compl, compl_compl, min_comm]

/-- The Cheeger cut ratio is always at most `1`. -/
theorem cheegerCutRatio_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    cheegerCutRatio G S ≤ 1 := by
  classical
  rw [cheegerCutRatio_def, ← Nat.cast_min]
  by_cases h0 : min (volume G S) (volume G Sᶜ) = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (min (volume G S) (volume G Sᶜ) : ℕ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hleS : (G.edgeBoundaryFinset S).card ≤ volume G S :=
      card_edgeBoundaryFinset_le_volume G S
    have hleSc : (G.edgeBoundaryFinset S).card ≤ volume G Sᶜ := by
      rw [← G.edgeBoundaryFinset_compl S]
      exact card_edgeBoundaryFinset_le_volume G Sᶜ
    have hle : ((G.edgeBoundaryFinset S).card : ℝ) ≤ (min (volume G S) (volume G Sᶜ) : ℕ) := by
      exact_mod_cast le_min hleS hleSc
    exact (div_le_one hpos).mpr hle

/-- In a connected graph, every proper nonempty vertex cut has strictly positive Cheeger cut
ratio. -/
theorem Connected.cheegerCutRatio_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    0 < cheegerCutRatio G S := by
  classical
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hSc
  have huv : u ≠ v := fun heq ↦ by
    subst heq
    exact (Finset.mem_compl.mp hv) hu
  have hnt : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  have hvolS : 0 < volume G S := Connected.volume_pos_of_nonempty hconn ⟨u, hu⟩
  have hvolSc : 0 < volume G Sᶜ := Connected.volume_pos_of_nonempty hconn ⟨v, hv⟩
  have hden : (0 : ℝ) < (min (volume G S) (volume G Sᶜ) : ℕ) :=
    Nat.cast_pos.mpr (lt_min hvolS hvolSc)
  have hnum : 0 < (G.edgeBoundaryFinset S).card := by
    obtain ⟨w⟩ := hconn u v
    obtain ⟨d, -, hd1, hd2⟩ :=
      w.exists_boundary_dart (S : Set V) hu (by simpa [Finset.mem_compl] using hv)
    exact Finset.card_pos.mpr
      ⟨s(d.fst, d.snd), sym2_mem_edgeBoundaryFinset_iff.mpr ⟨d.adj, Or.inl ⟨hd1, hd2⟩⟩⟩
  rw [cheegerCutRatio_def, ← Nat.cast_min]
  exact div_pos (Nat.cast_pos.mpr hnum) hden

/-- Graph isomorphisms preserve the number of edges crossing `S` under `Finset.image`. -/
@[simp, grind =]
theorem Iso.card_edgeBoundaryFinset_image {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (S : Finset V) :
    (H.edgeBoundaryFinset (S.image e)).card = (G.edgeBoundaryFinset S).card := by
  symm
  refine Finset.card_bij (fun x _ ↦ x.map e) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h) ?_
  · intro x hx
    induction x using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, hcross⟩ := sym2_mem_edgeBoundaryFinset_iff.mp hx
      rw [Sym2.map_mk, sym2_mem_edgeBoundaryFinset_iff]
      refine ⟨e.map_adj_iff.mpr huv, ?_⟩
      rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact Or.inl ⟨Finset.mem_image_of_mem e hu, fun hm ↦
          let ⟨_, hz, hze⟩ := Finset.mem_image.mp hm; hv (e.injective hze ▸ hz)⟩
      · exact Or.inr ⟨Finset.mem_image_of_mem e hv, fun hm ↦
          let ⟨_, hz, hze⟩ := Finset.mem_image.mp hm; hu (e.injective hze ▸ hz)⟩
  · intro y hy
    induction y using Sym2.inductionOn with
    | _ u' v' =>
      obtain ⟨huv', hcross'⟩ := sym2_mem_edgeBoundaryFinset_iff.mp hy
      refine ⟨s(e.symm u', e.symm v'), sym2_mem_edgeBoundaryFinset_iff.mpr
        ⟨e.symm.map_adj_iff.mpr huv', ?_⟩, by simp⟩
      rcases hcross' with ⟨hu', hv'⟩ | ⟨hv', hu'⟩
      · obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hu'
        exact Or.inl ⟨by rwa [← hze, e.symm_apply_apply],
          fun h ↦ hv' (Finset.mem_image.mpr ⟨_, h, e.apply_symm_apply v'⟩)⟩
      · obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hv'
        exact Or.inr ⟨by rwa [← hze, e.symm_apply_apply],
          fun h ↦ hu' (Finset.mem_image.mpr ⟨_, h, e.apply_symm_apply u'⟩)⟩

private lemma image_compl_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    (S.image e)ᶜ = Sᶜ.image e := by
  ext w
  simp only [Finset.mem_compl, Finset.mem_image]
  constructor
  · intro hw
    refine ⟨e.symm w, fun h ↦ hw ⟨e.symm w, h, e.apply_symm_apply w⟩, e.apply_symm_apply w⟩
  · rintro ⟨v, hv, rfl⟩ ⟨z, hz, hze⟩
    exact hv (e.injective hze ▸ hz)

/-- Graph isomorphisms preserve Cheeger cut ratios under `Finset.image`. -/
@[simp, grind =]
theorem Iso.cheegerCutRatio_image {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    cheegerCutRatio H (S.image e) = cheegerCutRatio G S := by
  classical
  rw [cheegerCutRatio_def, cheegerCutRatio_def, Iso.card_edgeBoundaryFinset_image e,
    Iso.volume_image e, image_compl_iso, Iso.volume_image e]

/-- The edge Cheeger constant (conductance) `h(G)` of a finite simple graph `G`, defined as the
minimum of `PaperLib.SimpleGraph.cheegerCutRatio G S` over all proper nonempty vertex subsets `S`
when `2 ≤ Fintype.card V`, and `0` otherwise. -/
noncomputable def edgeCheegerConstant {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V
  if 2 ≤ Fintype.card V then
    sInf ((fun S ↦ cheegerCutRatio G S) '' {S : Finset V | S.Nonempty ∧ Sᶜ.Nonempty})
  else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeCheegerConstant`. -/
theorem edgeCheegerConstant_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    edgeCheegerConstant G =
      if 2 ≤ Fintype.card V then
        sInf ((fun S ↦ cheegerCutRatio G S) '' {S : Finset V | S.Nonempty ∧ Sᶜ.Nonempty})
      else 0 := by
  unfold edgeCheegerConstant
  congr!

/-- On vertex sets of cardinality at most `1`, `PaperLib.SimpleGraph.edgeCheegerConstant` equals
`0`. -/
theorem edgeCheegerConstant_of_card_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 1) :
    edgeCheegerConstant G = 0 := by
  classical
  rw [edgeCheegerConstant_def, ite_eq_right (by omega)]

private lemma proper_cuts_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) :
    ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  exact ⟨{a}, Finset.singleton_nonempty a, ⟨b, Finset.mem_compl.mpr (by simp [hab.symm])⟩⟩

/-- The edge Cheeger constant is always nonnegative. -/
theorem edgeCheegerConstant_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ edgeCheegerConstant G := by
  classical
  rw [edgeCheegerConstant_def]
  split_ifs
  · exact Real.sInf_nonneg fun _ ⟨S, _, hS⟩ ↦ hS ▸ cheegerCutRatio_nonneg G S
  · exact le_rfl

/-- The edge Cheeger constant is always at most `1`. -/
theorem edgeCheegerConstant_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    edgeCheegerConstant G ≤ 1 := by
  classical
  rw [edgeCheegerConstant_def]
  split_ifs with hV
  · obtain ⟨S, hS, hSc⟩ := proper_cuts_nonempty hV
    have hbdd : BddBelow
        ((fun S ↦ cheegerCutRatio G S) '' {S : Finset V | S.Nonempty ∧ Sᶜ.Nonempty}) :=
      ⟨0, fun _ ⟨T, _, hT⟩ ↦ hT ▸ cheegerCutRatio_nonneg G T⟩
    exact (csInf_le hbdd ⟨S, ⟨hS, hSc⟩, rfl⟩).trans (cheegerCutRatio_le_one G S)
  · norm_num

/-- Every proper nonempty vertex cut `S` bounds `PaperLib.SimpleGraph.edgeCheegerConstant G` from
above by `PaperLib.SimpleGraph.cheegerCutRatio G S`. -/
theorem edgeCheegerConstant_le_cheegerCutRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    edgeCheegerConstant G ≤ cheegerCutRatio G S := by
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hSc
  have huv : u ≠ v := fun heq ↦ (Finset.mem_compl.mp (heq ▸ hv)) hu
  have hnt : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  have hV : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [edgeCheegerConstant_def, ite_eq_left hV]
  have hbdd : BddBelow
      ((fun T ↦ cheegerCutRatio G T) '' {T : Finset V | T.Nonempty ∧ Tᶜ.Nonempty}) :=
    ⟨0, fun _ ⟨T, _, hT⟩ ↦ hT ▸ cheegerCutRatio_nonneg G T⟩
  exact csInf_le hbdd ⟨S, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩

/-- When `2 ≤ Fintype.card V`, `PaperLib.SimpleGraph.edgeCheegerConstant` is attained by some
proper nonempty vertex subset `S`. -/
theorem exists_finset_cheegerCutRatio_eq_edgeCheegerConstant {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧
      cheegerCutRatio G S = edgeCheegerConstant G := by
  let cuts : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ S.Nonempty ∧ Sᶜ.Nonempty
  obtain ⟨S₀, hS₀, hS₀c⟩ := proper_cuts_nonempty hV
  have hcuts_ne : cuts.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀, hS₀c⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := cuts.exists_min_image (cheegerCutRatio G) hcuts_ne
  obtain ⟨hS, hSc⟩ := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, hS, hSc, le_antisymm ?_ (edgeCheegerConstant_le_cheegerCutRatio G hS hSc)⟩
  rw [edgeCheegerConstant_def, ite_eq_left hV]
  refine le_csInf ⟨cheegerCutRatio G S, S, ⟨hS, hSc⟩, rfl⟩ ?_
  rintro _ ⟨T, ⟨hT, hTc⟩, rfl⟩
  exact hS_min T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hTc⟩)

/-- For a connected graph on at least two vertices, `PaperLib.SimpleGraph.edgeCheegerConstant` is
strictly positive. -/
theorem Connected.edgeCheegerConstant_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) :
    0 < edgeCheegerConstant G := by
  classical
  obtain ⟨S, hS, hSc, hEq⟩ := exists_finset_cheegerCutRatio_eq_edgeCheegerConstant G hV
  rw [← hEq]
  exact Connected.cheegerCutRatio_pos hconn hS hSc

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.edgeCheegerConstant`. -/
theorem Iso.edgeCheegerConstant_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    edgeCheegerConstant H = edgeCheegerConstant G := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [edgeCheegerConstant_def, edgeCheegerConstant_def]
  by_cases hV : 2 ≤ Fintype.card V
  · have hW : 2 ≤ Fintype.card W := hcard ▸ hV
    rw [ite_eq_left hW, ite_eq_left hV]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨T, ⟨hT, hTc⟩, rfl⟩
      refine ⟨T.image e.symm, ⟨hT.image e.symm, ?_⟩, ?_⟩
      · rw [image_compl_iso e.symm T]
        exact hTc.image e.symm
      · have himg : (T.image e.symm).image e = T := by
          ext w
          simp only [Finset.mem_image]
          exact ⟨fun ⟨v, ⟨z, hz, hzv⟩, hvw⟩ ↦ by rwa [← hvw, ← hzv, e.apply_symm_apply],
            fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
        rw [← Iso.cheegerCutRatio_image e (T.image e.symm), himg]
    · rintro ⟨S, ⟨hS, hSc⟩, rfl⟩
      refine ⟨S.image e, ⟨hS.image e, ?_⟩, Iso.cheegerCutRatio_image e S⟩
      rw [image_compl_iso]
      exact hSc.image e
  · have hW : ¬ 2 ≤ Fintype.card W := hcard ▸ hV
    rw [ite_eq_right hW, ite_eq_right hV]

/-- The edgeless graph `⊥` has edge Cheeger constant `0`. -/
@[simp]
theorem edgeCheegerConstant_bot {V : Type*} [Fintype V] :
    edgeCheegerConstant (⊥ : SimpleGraph V) = 0 := by
  classical
  by_cases hV : 2 ≤ Fintype.card V
  · obtain ⟨S, hS, hSc⟩ := proper_cuts_nonempty hV
    refine le_antisymm ?_ (edgeCheegerConstant_nonneg _)
    refine (edgeCheegerConstant_le_cheegerCutRatio (⊥ : SimpleGraph V) hS hSc).trans_eq ?_
    rw [cheegerCutRatio_def]
    have hbd : ((⊥ : SimpleGraph V).edgeBoundaryFinset S).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [sym2_mem_edgeBoundaryFinset_iff, bot_adj] at he
        exact he.1
    simp [hbd]
  · exact edgeCheegerConstant_of_card_le_one _ (by omega)

end CheegerConstant

/-! ### 3. Second Normalized Laplacian Eigenvalue and Variational Rayleigh Theory -/

section SecondEigenvalue

/-- The second-smallest eigenvalue `ν₂(G)` of the normalized graph Laplacian `G.normLapMatrix`,
defined as `eigenvalues₀ ⟨Fintype.card V - 2, _⟩` when `2 ≤ Fintype.card V`, and `0` otherwise. -/
noncomputable def normLapSecondEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  if h : 2 ≤ Fintype.card V then
    G.isHermitian_normLapMatrix.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
  else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.normLapSecondEigenvalue`. -/
theorem normLapSecondEigenvalue_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    normLapSecondEigenvalue G =
      if h : 2 ≤ Fintype.card V then
        G.isHermitian_normLapMatrix.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
      else 0 := by
  unfold normLapSecondEigenvalue
  congr!

/-- On vertex sets of cardinality at most `1`, `PaperLib.SimpleGraph.normLapSecondEigenvalue`
equals `0`. -/
theorem normLapSecondEigenvalue_of_card_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 1) :
    normLapSecondEigenvalue G = 0 := by
  classical
  rw [normLapSecondEigenvalue_def, dite_eq_right (by omega)]

/-- The second-smallest normalized Laplacian eigenvalue is always nonnegative. -/
theorem normLapSecondEigenvalue_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ normLapSecondEigenvalue G := by
  classical
  rw [normLapSecondEigenvalue_def]
  split_ifs
  · exact G.eigenvalues₀_normLapMatrix_nonneg _
  · exact le_rfl

/-- The second-smallest normalized Laplacian eigenvalue is always at most `2`. -/
theorem normLapSecondEigenvalue_le_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    normLapSecondEigenvalue G ≤ 2 := by
  classical
  rw [normLapSecondEigenvalue_def]
  split_ifs
  · exact G.eigenvalues₀_normLapMatrix_le_two _
  · norm_num

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.normLapSecondEigenvalue`. -/
theorem Iso.normLapSecondEigenvalue_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    normLapSecondEigenvalue H = normLapSecondEigenvalue G := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [normLapSecondEigenvalue_def, normLapSecondEigenvalue_def]
  by_cases hV : 2 ≤ Fintype.card V
  · have hW : 2 ≤ Fintype.card W := hcard ▸ hV
    rw [dite_eq_left hW, dite_eq_left hV, e.eigenvalues₀_normLapMatrix_eq]
    exact congrArg G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.ext (by simp [hcard]))
  · have hW : ¬ 2 ≤ Fintype.card W := hcard ▸ hV
    rw [dite_eq_right hW, dite_eq_right hV]

/-- The edgeless graph `⊥` has second-smallest normalized Laplacian eigenvalue `0`. -/
@[simp]
theorem normLapSecondEigenvalue_bot {V : Type*} [Fintype V] :
    normLapSecondEigenvalue (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [normLapSecondEigenvalue_def]
  split_ifs with hV
  · let hH := (⊥ : SimpleGraph V).isHermitian_normLapMatrix
    have heq : hH.eigenvalues = 0 := hH.eigenvalues_eq_zero_iff.mpr normLapMatrix_bot
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
    have hval := congrFun heq (e idx)
    simpa [Matrix.IsHermitian.eigenvalues, e] using hval
  · rfl

private lemma dotProduct_mulVec_eq_sum_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (y : V → ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      hA.eigenvectorBasis.reindex e.symm
    let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (y ⬝ᵥ y = ∑ i : Fin (Fintype.card V), (b.repr yL i) ^ 2) ∧
      (y ⬝ᵥ (A *ᵥ y) = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i * (b.repr yL i) ^ 2) := by
  intro e b yL
  have hnorm : y ⬝ᵥ y = ∑ i : Fin (Fintype.card V), (b.repr yL i) ^ 2 := by
    calc y ⬝ᵥ y = ‖yL‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [yL, dotProduct, Real.norm_eq_abs, sq]
      _ = ‖b.repr yL‖ ^ 2 := (LinearIsometryEquiv.norm_map b.repr yL).symm ▸ rfl
      _ = ∑ i : Fin (Fintype.card V), (b.repr yL i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs]
  have hrepr : ∀ j : Fin (Fintype.card V),
      b.repr (Matrix.toEuclideanLin A yL) j = hA.eigenvalues₀ j * b.repr yL j := fun j ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply, yL]
    have hsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA
    have hBj : A *ᵥ ⇑(b j) = hA.eigenvalues₀ j • ⇑(b j) := by
      have hev := hA.mulVec_eigenvectorBasis (e j)
      simpa [b, Matrix.IsHermitian.eigenvalues, e] using hev
    rw [dotProduct_comm, ← hsymm.dotProduct_mulVec_comm, hBj, dotProduct_smul, smul_eq_mul]
  have hquad : y ⬝ᵥ (A *ᵥ y) =
      ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i * (b.repr yL i) ^ 2 := by
    calc y ⬝ᵥ (A *ᵥ y) = ⟪yL, Matrix.toEuclideanLin A yL⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
          rfl
      _ = ⟪b.repr yL, b.repr (Matrix.toEuclideanLin A yL)⟫_ℝ :=
          (b.repr.inner_map_map _ _).symm
      _ = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i * (b.repr yL i) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hnorm, hquad⟩

/-- On any nonempty finite simple graph, the smallest sorted eigenvalue of `G.normLapMatrix` is
`0`. -/
theorem eigenvalues₀_last_normLapMatrix_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.isHermitian_normLapMatrix.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
  let hH := G.isHermitian_normLapMatrix
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  by_cases hbot : G = ⊥
  · subst hbot
    have heq : hH.eigenvalues = 0 := hH.eigenvalues_eq_zero_iff.mpr normLapMatrix_bot
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    simpa [hH, Matrix.IsHermitian.eigenvalues, e] using congrFun heq (e last)
  · have hadj : ∃ u v : V, G.Adj u v := by
      by_contra hnone; push Not at hnone
      exact hbot (by ext u v; simp only [bot_adj, iff_false]; exact hnone u v)
    obtain ⟨u, v, huv⟩ := hadj
    let s : V → ℝ := fun w ↦ Real.sqrt (G.degree w)
    have hs_ne : s ≠ 0 := fun h0 ↦
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr huv.degree_pos_left)).ne' (congrFun h0 u)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b := hH.eigenvectorBasis.reindex e.symm
    obtain ⟨hnorm, hquad⟩ := dotProduct_mulVec_eq_sum_eigenvalues₀ hH s
    change s ⬝ᵥ s = ∑ i : Fin (Fintype.card V), (b.repr (WithLp.toLp 2 s) i) ^ 2 at hnorm
    change s ⬝ᵥ (G.normLapMatrix *ᵥ s) =
      ∑ i : Fin (Fintype.card V), hH.eigenvalues₀ i * (b.repr (WithLp.toLp 2 s) i) ^ 2 at hquad
    rw [G.normLapMatrix_mulVec_sqrtDeg_eq_zero, dotProduct_zero] at hquad
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (G.eigenvalues₀_normLapMatrix_nonneg i) (sq_nonneg _)).mp hquad.symm
    have hnorm_pos : 0 < s ⬝ᵥ s :=
      let ⟨w, hw⟩ := Function.ne_iff.mp hs_ne
      Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨w, Finset.mem_univ w, mul_self_pos.mpr hw⟩
    rw [hnorm] at hnorm_pos
    have hex : ∃ i : Fin (Fintype.card V), (b.repr (WithLp.toLp 2 s) i) ^ 2 ≠ 0 := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ i : Fin (Fintype.card V), (b.repr (WithLp.toLp 2 s) i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hnone i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀_eig : hH.eigenvalues₀ i₀ = 0 :=
      (mul_eq_zero.mp (hall_zero i₀ (Finset.mem_univ i₀))).resolve_right hi₀
    exact le_antisymm
      ((hH.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i₀.isLt)).trans_eq hi₀_eig)
      (G.eigenvalues₀_normLapMatrix_nonneg last)

/-- On a connected graph with `2 ≤ Fintype.card V`, a vector lies in the kernel of
`G.normLapMatrix` if and only if it is a scalar multiple of `v ↦ √(deg_G(v))`. -/
theorem Connected.normLapMatrix_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hV : 2 ≤ Fintype.card V)
    (y : V → ℝ) :
    G.normLapMatrix *ᵥ y = 0 ↔ ∃ c : ℝ, y = c • fun v ↦ Real.sqrt (G.degree v) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hy
    have hconst := (G.normLapMatrix_mulVec_eq_zero_iff y).mp hy
    have hreach : ∀ u v : V,
        y u / Real.sqrt (G.degree u) = y v / Real.sqrt (G.degree v) := fun u v ↦ by
      obtain ⟨w⟩ := hconn u v
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hconst _ _ hadj).trans ih
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨y v₀ / Real.sqrt (G.degree v₀), funext fun v ↦ ?_⟩
    have hv_pos : 0 < Real.sqrt (G.degree v) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hconn.preconnected.degree_pos_of_nontrivial v))
    have heq : y v / Real.sqrt (G.degree v) = y v₀ / Real.sqrt (G.degree v₀) := hreach v v₀
    rw [Pi.smul_apply, smul_eq_mul, ← heq, div_mul_cancel₀ _ hv_pos.ne']
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, G.normLapMatrix_mulVec_sqrtDeg_eq_zero, smul_zero]

/-- On a connected graph with `2 ≤ Fintype.card V`, the kernel of
`Matrix.toEuclideanLin G.normLapMatrix` is spanned by `v ↦ √(deg_G(v))`. -/
theorem Connected.ker_toEuclideanLin_normLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) :
    LinearMap.ker (Matrix.toEuclideanLin G.normLapMatrix) =
      Submodule.span ℝ {WithLp.toLp 2 fun v ↦ Real.sqrt (G.degree v)} := by
  ext yL
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hy
    have hy0 : G.normLapMatrix *ᵥ ⇑yL = 0 := by
      ext v
      have hv := congrArg (fun z : EuclideanSpace ℝ V ↦ z v) hy
      simpa [Matrix.toLpLin_apply] using hv
    obtain ⟨c, hc⟩ := (Connected.normLapMatrix_mulVec_eq_zero_iff hconn hV (⇑yL)).mp hy0
    refine ⟨c, PiLp.ext fun v ↦ ?_⟩
    simpa using (congrFun hc v).symm
  · rintro ⟨c, rfl⟩
    apply PiLp.ext
    intro v
    have hzero : G.normLapMatrix *ᵥ (c • fun w ↦ Real.sqrt (G.degree w)) = 0 := by
      rw [Matrix.mulVec_smul, G.normLapMatrix_mulVec_sqrtDeg_eq_zero, smul_zero]
    rw [Matrix.toLpLin_apply]
    exact congrFun hzero v

private lemma mem_ker_toEuclideanLin_normLapMatrix_of_eigenvalue_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {i : Fin (Fintype.card V)}
    (hi : G.isHermitian_normLapMatrix.eigenvalues₀ i = 0) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      G.isHermitian_normLapMatrix.eigenvectorBasis.reindex e.symm
    b i ∈ LinearMap.ker (Matrix.toEuclideanLin G.normLapMatrix) := by
  intro e b
  rw [LinearMap.mem_ker]
  apply PiLp.ext
  intro v
  have hev := G.isHermitian_normLapMatrix.mulVec_eigenvectorBasis (e i)
  have hmul : G.normLapMatrix *ᵥ ⇑(b i) = 0 := by
    have hev' : G.normLapMatrix *ᵥ ⇑(b i) =
        G.isHermitian_normLapMatrix.eigenvalues₀ i • ⇑(b i) := by
      simpa [b, Matrix.IsHermitian.eigenvalues, e] using hev
    rw [hev', hi, zero_smul]
  rw [Matrix.toLpLin_apply]
  exact congrFun hmul v

private lemma Connected.exists_scalar_last_eigenvector_normLapMatrix {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      G.isHermitian_normLapMatrix.eigenvectorBasis.reindex e.symm
    let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    let sL : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ Real.sqrt (G.degree v)
    ∃ c : ℝ, c ≠ 0 ∧ b last = c • sL := by
  intro e b last sL
  have : Nonempty V := hconn.nonempty
  have hker : b last ∈ LinearMap.ker (Matrix.toEuclideanLin G.normLapMatrix) :=
    mem_ker_toEuclideanLin_normLapMatrix_of_eigenvalue_zero
      (eigenvalues₀_last_normLapMatrix_eq_zero G)
  rw [Connected.ker_toEuclideanLin_normLapMatrix hconn hV, Submodule.mem_span_singleton] at hker
  obtain ⟨c, hc⟩ := hker
  refine ⟨c, ?_, hc.symm⟩
  intro hc0
  have hb0 : b last = 0 := by rw [← hc, hc0, zero_smul]
  have hnorm : ‖b last‖ = 1 := b.orthonormal.1 last
  rw [hb0, norm_zero] at hnorm
  norm_num at hnorm

/-- On a connected finite simple graph with `2 ≤ Fintype.card V`, the second-smallest normalized
Laplacian eigenvalue is strictly positive. -/
theorem Connected.normLapSecondEigenvalue_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) :
    0 < normLapSecondEigenvalue G := by
  classical
  rw [normLapSecondEigenvalue_def, dite_eq_left hV]
  refine lt_of_le_of_ne (G.eigenvalues₀_normLapMatrix_nonneg _) (Ne.symm ?_)
  intro heq0
  let b := G.isHermitian_normLapMatrix.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  let i₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  obtain ⟨c, hc_ne, hc_eq⟩ := Connected.exists_scalar_last_eigenvector_normLapMatrix hconn hV
  have hker₂ : b i₂ ∈ LinearMap.ker (Matrix.toEuclideanLin G.normLapMatrix) :=
    mem_ker_toEuclideanLin_normLapMatrix_of_eigenvalue_zero heq0
  rw [Connected.ker_toEuclideanLin_normLapMatrix hconn hV, Submodule.mem_span_singleton] at hker₂
  obtain ⟨c₂, hc₂⟩ := hker₂
  have horth : ⟪b last, b i₂⟫_ℝ = 0 := b.orthonormal.2 (by simp [i₂, last, Fin.ext_iff]; omega)
  have hsL_eq : b i₂ = (c₂ * c⁻¹) • b last := by
    rw [hc_eq, smul_smul, ← hc₂]; congr 1; field_simp [hc_ne]
  rw [hsL_eq, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 last, one_pow,
    mul_one] at horth
  have hnorm : ‖b i₂‖ = 1 := b.orthonormal.1 i₂
  rw [show b i₂ = 0 by rw [hsL_eq, horth, zero_smul], norm_zero] at hnorm
  norm_num at hnorm

/-- Variational Rayleigh lower bound for `PaperLib.SimpleGraph.normLapSecondEigenvalue`: on a
connected graph with `2 ≤ Fintype.card V`, every `f : V → ℝ` orthogonal to `G.degree`
(`∑ v, deg(v) * f(v) = 0`) satisfies `ν₂(G) * ∑ v, deg(v) * f(v)^2 ≤ fᵀ L(G) f`. -/
theorem Connected.normLapSecondEigenvalue_mul_sum_degree_sq_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) (f : V → ℝ) (hf : ∑ v : V, (G.degree v : ℝ) * f v = 0) :
    normLapSecondEigenvalue G * ∑ v : V, (G.degree v : ℝ) * f v ^ 2 ≤
      f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
  let hH := G.isHermitian_normLapMatrix
  let b := hH.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  let i₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  let sL : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ Real.sqrt (G.degree v)
  let y : V → ℝ := G.sqrtDegMatrix *ᵥ f
  let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
  obtain ⟨c, _, hc_eq⟩ := Connected.exists_scalar_last_eigenvector_normLapMatrix hconn hV
  have hinner_s : ⟪sL, yL⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    calc ∑ v : V, Real.sqrt (G.degree v) * y v
        = ∑ v : V, (G.degree v : ℝ) * f v := Finset.sum_congr rfl fun v _ ↦ by
          dsimp only [y]
          rw [sqrtDegMatrix_mulVec_apply, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ = 0 := hf
  have hrepr_last : b.repr yL last = 0 := by
    rw [b.repr_apply_apply, hc_eq, inner_smul_left, conj_trivial, hinner_s, mul_zero]
  obtain ⟨hnorm, hquad⟩ := dotProduct_mulVec_eq_sum_eigenvalues₀ hH y
  change y ⬝ᵥ y = ∑ i : Fin (Fintype.card V), (b.repr yL i) ^ 2 at hnorm
  change y ⬝ᵥ (G.normLapMatrix *ᵥ y) =
    ∑ i : Fin (Fintype.card V), hH.eigenvalues₀ i * (b.repr yL i) ^ 2 at hquad
  have hy_sq : y ⬝ᵥ y = ∑ v : V, (G.degree v : ℝ) * f v ^ 2 := by
    simp only [dotProduct, y, sqrtDegMatrix_mulVec_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [show (Real.sqrt (G.degree v) * f v) * (Real.sqrt (G.degree v) * f v) =
        (Real.sqrt (G.degree v) * Real.sqrt (G.degree v)) * f v ^ 2 by ring,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [← G.dotProduct_normLapMatrix_mulVec_sqrtDeg f]
  change y ⬝ᵥ (G.normLapMatrix *ᵥ y) ≥
    normLapSecondEigenvalue G * ∑ v : V, (G.degree v : ℝ) * f v ^ 2
  rw [← hy_sq, hnorm, hquad, normLapSecondEigenvalue_def, dite_eq_left hV, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = last
  · subst hi; rw [hrepr_last, zero_pow two_ne_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (hH.eigenvalues₀_antitone (by
      simp only [Fin.le_def]
      have hne : i.val ≠ last.val := fun h ↦ hi (Fin.ext h)
      have hlt : i.val < Fintype.card V := i.isLt
      simp only [last] at hne; omega)) (sq_nonneg _)

/-- Attainment of `PaperLib.SimpleGraph.normLapSecondEigenvalue`: on a connected graph with
`2 ≤ Fintype.card V`, there exists a nonzero `G.degree`-orthogonal function `f : V → ℝ` satisfying
the generalized eigenvalue equation `G.lapMatrix ℝ *ᵥ f = ν₂(G) • (v ↦ deg_G(v) * f v)`. -/
theorem Connected.exists_eigenfunction_normLapSecondEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) :
    ∃ f : V → ℝ, f ≠ 0 ∧ ∑ v : V, (G.degree v : ℝ) * f v = 0 ∧
      G.lapMatrix ℝ *ᵥ f = normLapSecondEigenvalue G • fun v ↦ (G.degree v : ℝ) * f v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let hH := G.isHermitian_normLapMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := hH.eigenvectorBasis.reindex e.symm
  let i₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  let sL : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ Real.sqrt (G.degree v)
  let y₀ : EuclideanSpace ℝ V := b i₂
  let f : V → ℝ := G.invSqrtDegMatrix *ᵥ ⇑y₀
  have hsqrt_f : G.sqrtDegMatrix *ᵥ f = ⇑y₀ := by
    ext v; dsimp only [f]
    rw [sqrtDegMatrix_mulVec_apply, invSqrtDegMatrix_mulVec_apply]
    exact mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (hconn.preconnected.degree_pos_of_nontrivial v))).ne' _
  have hy_deg : ∀ v : V, Real.sqrt (G.degree v) * y₀ v = (G.degree v : ℝ) * f v := fun v ↦ by
    have hv : (G.sqrtDegMatrix *ᵥ f) v = y₀ v := congrFun hsqrt_f v
    rw [sqrtDegMatrix_mulVec_apply] at hv
    rw [← hv, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hf0
    have hy0 : y₀ = 0 := PiLp.ext fun v ↦ by
      have h0 := congrFun hsqrt_f v; rw [hf0, Matrix.mulVec_zero] at h0; exact h0.symm
    have hnorm : ‖y₀‖ = 1 := b.orthonormal.1 i₂
    rw [hy0, norm_zero] at hnorm; norm_num at hnorm
  · obtain ⟨c, hc_ne, hc_eq⟩ := Connected.exists_scalar_last_eigenvector_normLapMatrix hconn hV
    have horth : ⟪b last, y₀⟫_ℝ = 0 := b.orthonormal.2 (by simp [i₂, last, Fin.ext_iff]; omega)
    rw [hc_eq, inner_smul_left, conj_trivial] at horth
    have hs_inner : ⟪sL, y₀⟫_ℝ = 0 := (mul_eq_zero.mp horth).resolve_left hc_ne
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hs_inner
    exact (Finset.sum_congr rfl fun v _ ↦ (hy_deg v).symm).trans hs_inner
  · have hev : G.normLapMatrix *ᵥ ⇑y₀ = normLapSecondEigenvalue G • ⇑y₀ := by
      rw [normLapSecondEigenvalue_def, dite_eq_left hV]
      simpa [b, y₀, Matrix.IsHermitian.eigenvalues, e] using hH.mulVec_eigenvectorBasis (e i₂)
    calc G.lapMatrix ℝ *ᵥ f
        = (G.sqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix) *ᵥ f := by
          rw [G.sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix]
      _ = G.sqrtDegMatrix *ᵥ (G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = normLapSecondEigenvalue G • (G.sqrtDegMatrix *ᵥ ⇑y₀) := by
          rw [hsqrt_f, hev, Matrix.mulVec_smul]
      _ = normLapSecondEigenvalue G • fun v ↦ (G.degree v : ℝ) * f v := by
          congr 1; ext v; rw [sqrtDegMatrix_mulVec_apply, hy_deg v]

/-- On a `k`-regular graph with `1 ≤ k`, the normalized Laplacian equals `(1 / k) • G.lapMatrix ℝ`.
-/
theorem normLapMatrix_eq_inv_smul_lapMatrix_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) :
    G.normLapMatrix = (1 / (k : ℝ)) • G.lapMatrix ℝ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [normLapMatrix_apply_self_of_degree_pos G (by rw [hreg.degree_eq u]; exact hk)]
    simp [lapMatrix, degMatrix, adjMatrix_apply, hreg.degree_eq u, inv_mul_cancel₀ hk_pos.ne']
  · by_cases hadj : G.Adj u v
    · rw [normLapMatrix_apply_of_adj G hadj, hreg.degree_eq u, hreg.degree_eq v]
      simp [lapMatrix, degMatrix, huv, adjMatrix_apply, hadj,
        Real.sqrt_mul_self hk_pos.le, div_eq_inv_mul]
    · rw [normLapMatrix_apply_of_ne_not_adj G huv hadj]
      simp [lapMatrix, degMatrix, huv, adjMatrix_apply, hadj]

end SecondEigenvalue

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- On `Fin 2`, the complete graph `K₂` has edge Cheeger constant `1`. -/
theorem edgeCheegerConstant_top_fin_two :
    edgeCheegerConstant (⊤ : SimpleGraph (Fin 2)) = 1 := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hV : 2 ≤ Fintype.card (Fin 2) := by simp
  obtain ⟨S, hS, hSc, hEq⟩ := exists_finset_cheegerCutRatio_eq_edgeCheegerConstant G hV
  rw [← hEq]
  have hcardS : 0 < S.card := Finset.card_pos.mpr hS
  have hcardSc : 0 < Sᶜ.card := Finset.card_pos.mpr hSc
  have hsum : S.card + Sᶜ.card = 2 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hS1 : S.card = 1 := by omega
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS1
  have hcut_eq : cheegerCutRatio G {u} = 1 := by
    have hvol : ∀ x : Fin 2, volume G {x} = 1 := fun x ↦ by
      rw [volume_singleton]
      exact IsRegularOfDegree.top.degree_eq x
    have hc : ({u} : Finset (Fin 2))ᶜ = {1 - u} := by
      fin_cases u <;> decide
    have hbd : (G.edgeBoundaryFinset {u}).card = 1 := by
      rw [G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Finset.sum_singleton]
      fin_cases u <;> decide
    rw [cheegerCutRatio_def, hc, hvol u, hvol (1 - u), hbd]
    norm_num
  exact hcut_eq

/-- On `Fin 2`, the edgeless graph `⊥` has edge Cheeger constant `0`. -/
theorem edgeCheegerConstant_bot_fin_two :
    edgeCheegerConstant (⊥ : SimpleGraph (Fin 2)) = 0 :=
  edgeCheegerConstant_bot

/-- On `Fin 2`, the complete graph `K₂` has second-smallest normalized Laplacian eigenvalue `2`. -/
theorem normLapSecondEigenvalue_top_fin_two :
    normLapSecondEigenvalue (⊤ : SimpleGraph (Fin 2)) = 2 := by
  rw [normLapSecondEigenvalue_def, dite_eq_left (by simp)]
  exact eigenvalues₀_normLapMatrix_top_fin_two_zero

/-- On `Fin 2`, the edgeless graph `⊥` has second-smallest normalized Laplacian eigenvalue `0`. -/
theorem normLapSecondEigenvalue_bot_fin_two :
    normLapSecondEigenvalue (⊥ : SimpleGraph (Fin 2)) = 0 :=
  normLapSecondEigenvalue_bot

end Witnesses

end PaperLib.SimpleGraph
