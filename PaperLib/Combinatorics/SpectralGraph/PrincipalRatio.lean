/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Principal Eigenvector, Principal Ratio, and Degree-Radius Spectral Gaps

This module develops the Perron–Frobenius principal eigenvector
`SimpleGraph.principalEigenvector`, the principal eigenvector ratio `SimpleGraph.principalRatio`,
distance/diameter exponential bounds on the principal ratio, regular spectral radius
characterizations, the quadratic-mean degree lower bound on the adjacency spectral radius, and
the Cioabă–Gregory–Nikiforov (2007) spectral gap lower bound
`1 / (|V| * (diam(G) + 1)) ≤ Δ(G) - ρ(G)` for non-regular connected finite simple graphs,
all under standard Lean axioms.

## Main declarations

- **Principal eigenvector (
 )**: `SimpleGraph.principalEigenvector`,
  `SimpleGraph.principalEigenvector_def`, `SimpleGraph.principalEigenvector_congr`,
  `SimpleGraph.principalEigenvector_of_not_connected`,
  `SimpleGraph.Connected.principalEigenvector_pos`,
  `SimpleGraph.Connected.principalEigenvector_nonneg`,
  `SimpleGraph.Connected.principalEigenvector_ne_zero`,
  `SimpleGraph.Connected.dotProduct_principalEigenvector_self`,
  `SimpleGraph.Connected.adjMatrix_mulVec_principalEigenvector`,
  `SimpleGraph.Connected.sum_neighborFinset_principalEigenvector`,
  `SimpleGraph.Connected.principalEigenvector_eq_of_pos_unit`,
  `SimpleGraph.Connected.exists_pos_smul_principalEigenvector_of_nonneg_mulVec_eq_smul`,
  `SimpleGraph.Connected.principalEigenvector_comp_aut`,
  `SimpleGraph.Iso.principalEigenvector_comp`.
- **Principal ratio (
 )**: `SimpleGraph.principalRatio`,
  `SimpleGraph.principalRatio_def`, `SimpleGraph.principalRatio_of_not_connected`,
  `SimpleGraph.principalRatio_congr`, `SimpleGraph.Connected.principalRatio_eq_sup'_div_inf'`,
  `SimpleGraph.Connected.principalRatio_pos`, `SimpleGraph.Connected.one_le_principalRatio`,
  `SimpleGraph.Connected.div_le_principalRatio`,
  `SimpleGraph.Connected.exists_max_min_principalRatio`, `SimpleGraph.Iso.principalRatio_eq`,
  `SimpleGraph.Connected.principalRatio_eq_one_iff_isRegular`.
- **Distance & diameter bounds**:
  `SimpleGraph.Connected.principalEigenvector_div_le_adjSpectralRadius_pow_dist`,
  `SimpleGraph.Connected.principalRatio_le_adjSpectralRadius_pow_diam`,
  `SimpleGraph.Connected.principalRatio_le_maxDegree_pow_diam`,
  `SimpleGraph.Connected.principalRatio_le_card_sub_one_pow_diam`.
- **Regularity & quadratic-mean degree**:
  `SimpleGraph.adjSpectralRadius_eq_of_isRegularOfDegree`,
  `SimpleGraph.IsRegularOfDegree.adjSpectralRadius_eq_of_connected`,
  `SimpleGraph.Connected.adjSpectralRadius_eq_maxDegree_iff_isRegular`,
  `SimpleGraph.sqrt_sum_sq_degree_div_card_le_adjSpectralRadius`.
- **Cioabă–Gregory–Nikiforov (2007)**:
  `SimpleGraph.Connected.cioabaGregoryNikiforov_maxDegree_sub_adjSpectralRadius`.
- **Concrete witnesses**:
  `SimpleGraph.principalRatio_completeGraph_fin_three`,
  `SimpleGraph.principalRatio_pathGraph_three`,
  `SimpleGraph.cioabaGregoryNikiforov_pathGraph_three_witness`.

## References

* Yueheng Zhang, *On the principal eigenvector of a graph*, arXiv:2107.14421 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-! ### 1. Principal Eigenvector -/

section PrincipalEigenvector

/-- The canonical Perron–Frobenius principal eigenvector of a finite simple graph `G`:
when `G` is connected, the unique strictly positive `ℓ²`-unit eigenvector of `G.adjMatrix ℝ`
for `G.adjSpectralRadius`; when `¬ G.Connected`, the zero vector. -/
noncomputable def principalEigenvector (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℝ :=
  let _ := Classical.propDecidable G.Connected
  if hG : G.Connected then
    Classical.choose hG.exists_pos_unit_eigenvector_adjSpectralRadius
  else
    0

/-- Definitional unfolding of `SimpleGraph.principalEigenvector`. -/
theorem principalEigenvector_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.principalEigenvector =
      let _ := Classical.propDecidable G.Connected
      if hG : G.Connected then
        Classical.choose hG.exists_pos_unit_eigenvector_adjSpectralRadius
      else
        0 := by
  rfl

/-- When `G` is not connected, `G.principalEigenvector = 0`. -/
theorem principalEigenvector_of_not_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ¬ G.Connected) :
    G.principalEigenvector = 0 := by
  rw [principalEigenvector_def]
  split_ifs
  rfl

private lemma principalEigenvector_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    (∀ i, 0 < G.principalEigenvector i) ∧
      G.principalEigenvector ⬝ᵥ G.principalEigenvector = 1 ∧
      G.adjMatrix ℝ *ᵥ G.principalEigenvector =
        G.adjSpectralRadius • G.principalEigenvector := by
  rw [principalEigenvector_def]
  split_ifs
  exact Classical.choose_spec hG.exists_pos_unit_eigenvector_adjSpectralRadius

/-- Every entry of `G.principalEigenvector` is strictly positive when `G` is connected. -/
theorem Connected.principalEigenvector_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) :
    0 < G.principalEigenvector v :=
  (principalEigenvector_spec hG).1 v

/-- Every entry of `G.principalEigenvector` is nonnegative when `G` is connected. -/
theorem Connected.principalEigenvector_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) :
    0 ≤ G.principalEigenvector v :=
  (hG.principalEigenvector_pos v).le

/-- For a connected finite simple graph, `G.principalEigenvector ≠ 0`. -/
theorem Connected.principalEigenvector_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.principalEigenvector ≠ 0 := by
  obtain ⟨v₀⟩ := hG.nonempty
  exact Function.ne_iff.mpr ⟨v₀, (hG.principalEigenvector_pos v₀).ne'⟩

/-- The `ℓ²`-norm squared of `G.principalEigenvector` is `1` when `G` is connected. -/
theorem Connected.dotProduct_principalEigenvector_self {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.principalEigenvector ⬝ᵥ G.principalEigenvector = 1 :=
  (principalEigenvector_spec hG).2.1

/-- `G.principalEigenvector` is an eigenvector of `G.adjMatrix ℝ` with eigenvalue
`G.adjSpectralRadius` when `G` is connected. -/
theorem Connected.adjMatrix_mulVec_principalEigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.adjMatrix ℝ *ᵥ G.principalEigenvector = G.adjSpectralRadius • G.principalEigenvector :=
  (principalEigenvector_spec hG).2.2

/-- Coordinate form of the principal eigenvector equation for connected `G`:
`∑ w ∈ G.neighborFinset v, G.principalEigenvector w = G.adjSpectralRadius *
G.principalEigenvector v`. -/
theorem Connected.sum_neighborFinset_principalEigenvector {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    ∑ w ∈ G.neighborFinset v, G.principalEigenvector w =
      G.adjSpectralRadius * G.principalEigenvector v := by
  simpa [adjMatrix_mulVec_apply] using congrFun hG.adjMatrix_mulVec_principalEigenvector v

/-- Uniqueness of the positive `ℓ²`-unit eigenvector on a connected finite simple graph: any
strictly positive unit eigenvector of `G.adjMatrix ℝ` equals `G.principalEigenvector`. -/
theorem Connected.principalEigenvector_eq_of_pos_unit {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {v : V → ℝ} (hv_pos : ∀ i, 0 < v i) (hv1 : v ⬝ᵥ v = 1) {r : ℝ}
    (heig : G.adjMatrix ℝ *ᵥ v = r • v) :
    v = G.principalEigenvector := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨i₀⟩ := hG.nonempty
    have huniq : Finset.univ = ({i₀} : Finset V) := by
      ext i; simp [Subsingleton.elim i i₀]
    have hv_sq : v i₀ * v i₀ = 1 := by
      simpa [dotProduct, huniq] using hv1
    have hq_sq : G.principalEigenvector i₀ * G.principalEigenvector i₀ = 1 := by
      simpa [dotProduct, huniq] using hG.dotProduct_principalEigenvector_self
    have hv_eq : v i₀ = 1 := by nlinarith [hv_pos i₀]
    have hq_eq : G.principalEigenvector i₀ = 1 := by nlinarith [hG.principalEigenvector_pos i₀]
    ext i
    rw [Subsingleton.elim i i₀, hv_eq, hq_eq]
  · have hv_nn : (0 : V → ℝ) ≤ v := fun i ↦ (hv_pos i).le
    obtain ⟨i₀⟩ := hG.nonempty
    have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨i₀, (hv_pos i₀).ne'⟩
    obtain ⟨c, hc_pos, hvc⟩ :=
      hG.isIrreducible_adjMatrix.exists_pos_eq_smul_of_mulVec_eq_smul
        hG.principalEigenvector_pos hG.adjMatrix_mulVec_principalEigenvector hv_nn hv_ne heig
    have hc_sq : c * c = 1 := by
      have hdot := hv1
      rw [hvc, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        hG.dotProduct_principalEigenvector_self, mul_one] at hdot
      exact hdot
    have hc_one : c = 1 := by nlinarith
    rw [hvc, hc_one, one_smul]

/-- Every nonzero nonnegative eigenvector of `G.adjMatrix ℝ` on a connected finite simple graph is
a positive scalar multiple of `G.principalEigenvector`. -/
theorem Connected.exists_pos_smul_principalEigenvector_of_nonneg_mulVec_eq_smul
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ} (heig : G.adjMatrix ℝ *ᵥ w = r • w) :
    ∃ c : ℝ, 0 < c ∧ w = c • G.principalEigenvector := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨i₀⟩ := hG.nonempty
    have hw_pos : 0 < w i₀ := hG.pos_of_adjMatrix_mulVec_eq_smul hw hw0 heig i₀
    have hq_pos : 0 < G.principalEigenvector i₀ := hG.principalEigenvector_pos i₀
    refine ⟨w i₀ / G.principalEigenvector i₀, div_pos hw_pos hq_pos, ?_⟩
    ext i
    rw [Subsingleton.elim i i₀, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hq_pos.ne']
  · exact hG.isIrreducible_adjMatrix.exists_pos_eq_smul_of_mulVec_eq_smul
      hG.principalEigenvector_pos hG.adjMatrix_mulVec_principalEigenvector hw hw0 heig

/-- `SimpleGraph.principalEigenvector` is independent of the choice of `DecidableRel` instance. -/
theorem principalEigenvector_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @principalEigenvector V _ G d₁ = @principalEigenvector V _ G d₂ := by
  by_cases hG : G.Connected
  · have hA : (let _ := d₁; G.adjMatrix ℝ) = (let _ := d₂; G.adjMatrix ℝ) := by
      ext i j; simp only [adjMatrix_apply]; split_ifs <;> rfl
    have hρ : @adjSpectralRadius V _ G d₁ = @adjSpectralRadius V _ G d₂ :=
      adjSpectralRadius_congr d₁ d₂
    let v₁ := @principalEigenvector V _ G d₁
    have hv₁_pos : ∀ i, 0 < v₁ i := @Connected.principalEigenvector_pos V _ G d₁ hG
    have hv₁_dot : v₁ ⬝ᵥ v₁ = 1 := @Connected.dotProduct_principalEigenvector_self V _ G d₁ hG
    have hv₁_eig : (let _ := d₂; G.adjMatrix ℝ) *ᵥ v₁ = @adjSpectralRadius V _ G d₂ • v₁ := by
      rw [← hA, ← hρ]
      exact @Connected.adjMatrix_mulVec_principalEigenvector V _ G d₁ hG
    exact @Connected.principalEigenvector_eq_of_pos_unit V _ G d₂ hG v₁ hv₁_pos hv₁_dot
      (@adjSpectralRadius V _ G d₂) hv₁_eig
  · rw [@principalEigenvector_of_not_connected V _ G d₁ hG,
      @principalEigenvector_of_not_connected V _ G d₂ hG]

/-- Automorphism invariance of the principal eigenvector on a connected finite simple graph. -/
theorem Connected.principalEigenvector_comp_aut {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (e : G ≃g G) (v : V) :
    G.principalEigenvector (e v) = G.principalEigenvector v := by
  let u : V → ℝ := fun x ↦ G.principalEigenvector (e x)
  have hu_pos : ∀ x, 0 < u x := fun x ↦ hG.principalEigenvector_pos (e x)
  have hu_dot : u ⬝ᵥ u = 1 := by
    simp only [dotProduct, u]
    have hsum : (∑ x : V, G.principalEigenvector (e x) * G.principalEigenvector (e x)) =
        ∑ y : V, G.principalEigenvector y * G.principalEigenvector y :=
      Equiv.sum_comp e.toEquiv (fun y ↦ G.principalEigenvector y * G.principalEigenvector y)
    rw [hsum]
    exact hG.dotProduct_principalEigenvector_self
  have hu_eig : G.adjMatrix ℝ *ᵥ u = G.adjSpectralRadius • u := by
    ext x
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ y ∈ G.neighborFinset x, u y
          = ∑ y : V, if G.Adj x y then G.principalEigenvector (e y) else 0 := by
            rw [neighborFinset_eq_filter, Finset.sum_filter]
      _ = ∑ y : V, if G.Adj (e x) (e y) then G.principalEigenvector (e y) else 0 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp only [e.map_rel_iff]
      _ = ∑ z : V, if G.Adj (e x) z then G.principalEigenvector z else 0 :=
            Equiv.sum_comp e.toEquiv
              (fun z ↦ if G.Adj (e x) z then G.principalEigenvector z else 0)
      _ = ∑ z ∈ G.neighborFinset (e x), G.principalEigenvector z := by
            rw [neighborFinset_eq_filter, Finset.sum_filter]
      _ = G.adjSpectralRadius * u x := hG.sum_neighborFinset_principalEigenvector (e x)
  exact congrFun (hG.principalEigenvector_eq_of_pos_unit hu_pos hu_dot hu_eig) v

/-- Graph isomorphisms preserve `SimpleGraph.principalEigenvector`. -/
theorem Iso.principalEigenvector_comp {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    H.principalEigenvector (e v) = G.principalEigenvector v := by
  by_cases hG : G.Connected
  · have hH : H.Connected := e.connected_iff.mp hG
    let u : V → ℝ := fun x ↦ H.principalEigenvector (e x)
    have hu_pos : ∀ x, 0 < u x := fun x ↦ hH.principalEigenvector_pos (e x)
    have hu_dot : u ⬝ᵥ u = 1 := by
      simp only [dotProduct, u]
      have hsum : (∑ x : V, H.principalEigenvector (e x) * H.principalEigenvector (e x)) =
          ∑ y : W, H.principalEigenvector y * H.principalEigenvector y :=
        Equiv.sum_comp e.toEquiv (fun y ↦ H.principalEigenvector y * H.principalEigenvector y)
      rw [hsum]
      exact hH.dotProduct_principalEigenvector_self
    have hu_eig : G.adjMatrix ℝ *ᵥ u = G.adjSpectralRadius • u := by
      ext x
      rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ y ∈ G.neighborFinset x, u y
            = ∑ y : V, if G.Adj x y then H.principalEigenvector (e y) else 0 := by
              rw [neighborFinset_eq_filter, Finset.sum_filter]
        _ = ∑ y : V, if H.Adj (e x) (e y) then H.principalEigenvector (e y) else 0 := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp only [e.map_rel_iff]
        _ = ∑ z : W, if H.Adj (e x) z then H.principalEigenvector z else 0 :=
              Equiv.sum_comp e.toEquiv
                (fun z ↦ if H.Adj (e x) z then H.principalEigenvector z else 0)
        _ = ∑ z ∈ H.neighborFinset (e x), H.principalEigenvector z := by
              rw [neighborFinset_eq_filter, Finset.sum_filter]
        _ = H.adjSpectralRadius * H.principalEigenvector (e x) :=
              hH.sum_neighborFinset_principalEigenvector (e x)
        _ = G.adjSpectralRadius * u x := by rw [e.adjSpectralRadius_eq]
    exact congrFun (hG.principalEigenvector_eq_of_pos_unit hu_pos hu_dot hu_eig) v
  · have hH : ¬ H.Connected := mt e.connected_iff.mpr hG
    rw [principalEigenvector_of_not_connected hH, principalEigenvector_of_not_connected hG,
      Pi.zero_apply, Pi.zero_apply]

end PrincipalEigenvector

/-! ### 2. Principal Ratio -/

section PrincipalRatio

/-- The **principal ratio** `γ(G)` of a finite simple graph `G`: when `G` is connected, the ratio
`(max_v q_v) / (min_v q_v)` of the maximum and minimum entries of `G.principalEigenvector`;
when `¬ G.Connected`, `0`. -/
noncomputable def principalRatio (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  let _ := Classical.propDecidable G.Connected
  if hG : G.Connected then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty) G.principalEigenvector /
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty) G.principalEigenvector
  else
    0

/-- Definitional unfolding of `SimpleGraph.principalRatio`. -/
theorem principalRatio_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.principalRatio =
      let _ := Classical.propDecidable G.Connected
      if hG : G.Connected then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty) G.principalEigenvector /
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty) G.principalEigenvector
      else
        0 := by
  rfl

/-- When `G` is not connected, `G.principalRatio = 0`. -/
theorem principalRatio_of_not_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ¬ G.Connected) :
    G.principalRatio = 0 := by
  rw [principalRatio_def]
  split_ifs
  rfl

/-- For connected `G`, `G.principalRatio` equals `sup' q / inf' q`. -/
theorem Connected.principalRatio_eq_sup'_div_inf' {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.principalRatio =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.nonempty) G.principalEigenvector /
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hG.nonempty) G.principalEigenvector := by
  rw [principalRatio_def]
  split_ifs
  rfl

/-- `SimpleGraph.principalRatio` is independent of the choice of `DecidableRel` instance. -/
theorem principalRatio_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @principalRatio V _ G d₁ = @principalRatio V _ G d₂ := by
  by_cases hG : G.Connected
  · rw [@Connected.principalRatio_eq_sup'_div_inf' V _ G d₁ hG,
      @Connected.principalRatio_eq_sup'_div_inf' V _ G d₂ hG,
      principalEigenvector_congr d₁ d₂]
  · rw [@principalRatio_of_not_connected V _ G d₁ hG,
      @principalRatio_of_not_connected V _ G d₂ hG]

/-- For a connected finite simple graph, `0 < G.principalRatio`. -/
theorem Connected.principalRatio_pos {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    0 < G.principalRatio := by
  rw [hG.principalRatio_eq_sup'_div_inf']
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hG.nonempty
  obtain ⟨v₀⟩ := hG.nonempty
  have hsup : 0 < Finset.univ.sup' hne G.principalEigenvector :=
    (hG.principalEigenvector_pos v₀).trans_le
      (Finset.le_sup' G.principalEigenvector (Finset.mem_univ v₀))
  have hinf : 0 < Finset.univ.inf' hne G.principalEigenvector :=
    (Finset.lt_inf'_iff hne).mpr fun v _ ↦ hG.principalEigenvector_pos v
  exact div_pos hsup hinf

/-- For a connected finite simple graph, `1 ≤ G.principalRatio`. -/
theorem Connected.one_le_principalRatio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    1 ≤ G.principalRatio := by
  rw [hG.principalRatio_eq_sup'_div_inf']
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hG.nonempty
  have hinf_pos : 0 < Finset.univ.inf' hne G.principalEigenvector :=
    (Finset.lt_inf'_iff hne).mpr fun v _ ↦ hG.principalEigenvector_pos v
  obtain ⟨v₀⟩ := hG.nonempty
  have hle : Finset.univ.inf' hne G.principalEigenvector ≤
      Finset.univ.sup' hne G.principalEigenvector :=
    (Finset.inf'_le G.principalEigenvector (Finset.mem_univ v₀)).trans
      (Finset.le_sup' G.principalEigenvector (Finset.mem_univ v₀))
  exact (one_le_div hinf_pos).mpr hle

/-- For any two vertices `u, v` of a connected finite simple graph,
`G.principalEigenvector u / G.principalEigenvector v ≤ G.principalRatio`. -/
theorem Connected.div_le_principalRatio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (u v : V) :
    G.principalEigenvector u / G.principalEigenvector v ≤ G.principalRatio := by
  rw [hG.principalRatio_eq_sup'_div_inf']
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hG.nonempty
  have hinf_pos : 0 < Finset.univ.inf' hne G.principalEigenvector :=
    (Finset.lt_inf'_iff hne).mpr fun w _ ↦ hG.principalEigenvector_pos w
  have hu : G.principalEigenvector u ≤ Finset.univ.sup' hne G.principalEigenvector :=
    Finset.le_sup' G.principalEigenvector (Finset.mem_univ u)
  have hv : Finset.univ.inf' hne G.principalEigenvector ≤ G.principalEigenvector v :=
    Finset.inf'_le G.principalEigenvector (Finset.mem_univ v)
  exact div_le_div₀ ((hG.principalEigenvector_nonneg u).trans hu) hu hinf_pos hv

/-- Attainment of `G.principalRatio` at vertices `u` maximizing and `v` minimizing
`G.principalEigenvector`. -/
theorem Connected.exists_max_min_principalRatio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    ∃ u v : V, G.principalRatio = G.principalEigenvector u / G.principalEigenvector v ∧
      (∀ w : V, G.principalEigenvector w ≤ G.principalEigenvector u) ∧
      (∀ w : V, G.principalEigenvector v ≤ G.principalEigenvector w) := by
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hG.nonempty
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup' hne G.principalEigenvector
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_inf' hne G.principalEigenvector
  refine ⟨u, v, ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [hG.principalRatio_eq_sup'_div_inf', hu, hv]
  · rw [← hu]; exact Finset.le_sup' G.principalEigenvector (Finset.mem_univ w)
  · rw [← hv]; exact Finset.inf'_le G.principalEigenvector (Finset.mem_univ w)

/-- Graph isomorphisms preserve `SimpleGraph.principalRatio`. -/
theorem Iso.principalRatio_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.principalRatio = H.principalRatio := by
  by_cases hG : G.Connected
  · have hH : H.Connected := e.connected_iff.mp hG
    obtain ⟨u₁, v₁, hrat₁, -, -⟩ := hG.exists_max_min_principalRatio
    obtain ⟨u₂, v₂, hrat₂, -, -⟩ := hH.exists_max_min_principalRatio
    refine le_antisymm ?_ ?_
    · rw [hrat₁, ← e.principalEigenvector_comp u₁, ← e.principalEigenvector_comp v₁]
      exact hH.div_le_principalRatio (e u₁) (e v₁)
    · rw [hrat₂, ← e.symm.principalEigenvector_comp u₂, ← e.symm.principalEigenvector_comp v₂]
      exact hG.div_le_principalRatio (e.symm u₂) (e.symm v₂)
  · have hH : ¬ H.Connected := mt e.connected_iff.mpr hG
    rw [principalRatio_of_not_connected hG, principalRatio_of_not_connected hH]

/-- A connected finite simple graph has `G.principalRatio = 1` if and only if it is regular. -/
theorem Connected.principalRatio_eq_one_iff_isRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.principalRatio = 1 ↔ ∃ d : ℕ, G.IsRegularOfDegree d := by
  constructor
  · intro h1
    obtain ⟨u, v, hrat, hmax, hmin⟩ := hG.exists_max_min_principalRatio
    have hq_pos : ∀ w, 0 < G.principalEigenvector w := hG.principalEigenvector_pos
    have huv : G.principalEigenvector u = G.principalEigenvector v := by
      have hdiv : G.principalEigenvector u / G.principalEigenvector v = 1 := hrat.symm.trans h1
      exact (div_eq_one_iff_eq (hq_pos v).ne').mp hdiv
    have hconst : ∀ w : V, G.principalEigenvector w = G.principalEigenvector u := fun w ↦
      le_antisymm (hmax w) (huv ▸ hmin w)
    have hdeg_eq : ∀ w : V, (G.degree w : ℝ) = G.adjSpectralRadius := fun w ↦ by
      have hrow := hG.sum_neighborFinset_principalEigenvector w
      have hsum : ∑ z ∈ G.neighborFinset w, G.principalEigenvector z =
          (G.degree w : ℝ) * G.principalEigenvector u := by
        calc
          ∑ z ∈ G.neighborFinset w, G.principalEigenvector z
              = ∑ _z ∈ G.neighborFinset w, G.principalEigenvector u :=
                Finset.sum_congr rfl fun z _ ↦ hconst z
          _ = (G.degree w : ℝ) * G.principalEigenvector u := by
                rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
      rw [hsum, hconst w] at hrow
      exact mul_right_cancel₀ (hq_pos u).ne' hrow
    obtain ⟨v₀⟩ := hG.nonempty
    refine ⟨G.degree v₀, fun w ↦ Nat.cast_injective (R := ℝ) ?_⟩
    rw [hdeg_eq w, hdeg_eq v₀]
  · rintro ⟨d, hd⟩
    have : Nonempty V := hG.nonempty
    let c₀ : ℝ := (Real.sqrt (Fintype.card V : ℝ))⁻¹
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hc₀_pos : 0 < c₀ := inv_pos.mpr (Real.sqrt_pos.mpr hcard_pos)
    let w : V → ℝ := Function.const V c₀
    have hw_pos : ∀ i, 0 < w i := fun _ ↦ hc₀_pos
    have hw_dot : w ⬝ᵥ w = 1 := by
      simp only [dotProduct, w, Function.const_apply, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have hsq : c₀ * c₀ = (Fintype.card V : ℝ)⁻¹ := by
        simp only [c₀, ← mul_inv, Real.mul_self_sqrt hcard_pos.le]
      rw [hsq, mul_inv_cancel₀ hcard_pos.ne']
    have hw_eig : G.adjMatrix ℝ *ᵥ w = (d : ℝ) • w := by
      ext v
      rw [adjMatrix_mulVec_const_apply_of_regular hd, Pi.smul_apply, smul_eq_mul]
      rfl
    have hq_eq : w = G.principalEigenvector :=
      hG.principalEigenvector_eq_of_pos_unit hw_pos hw_dot hw_eig
    obtain ⟨u, v, hrat, -, -⟩ := hG.exists_max_min_principalRatio
    rw [hrat, ← hq_eq]
    simp only [w, Function.const_apply, div_self hc₀_pos.ne']

end PrincipalRatio

/-! ### 3. Distance and Diameter Bounds on the Principal Ratio -/

section DistanceDiameterBounds

private lemma one_le_adjSpectralRadius_of_connected_nontrivial [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    1 ≤ G.adjSpectralRadius := by
  have hmin : 1 ≤ G.minDegree := by
    have : Nonempty V := hG.nonempty
    refine G.le_minDegree_of_forall_le_degree 1 fun v ↦ ?_
    obtain ⟨w, hne⟩ := exists_ne v
    obtain ⟨p⟩ := hG v w
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset G v _).mpr hadj⟩
  exact le_trans (by exact_mod_cast hmin) G.minDegree_le_adjSpectralRadius

/-- For any vertices `i, j` in a connected finite simple graph `G`,
`G.principalEigenvector j / G.principalEigenvector i ≤ G.adjSpectralRadius ^ G.dist i j`. -/
theorem Connected.principalEigenvector_div_le_adjSpectralRadius_pow_dist {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (i j : V) :
    G.principalEigenvector j / G.principalEigenvector i ≤ G.adjSpectralRadius ^ G.dist i j := by
  have hwalk : ∀ {a b : V} (p : G.Walk a b),
      G.principalEigenvector b ≤ G.adjSpectralRadius ^ p.length * G.principalEigenvector a := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a k b hadj q ih =>
      have hstep : G.principalEigenvector k ≤
          G.adjSpectralRadius * G.principalEigenvector a := by
        rw [← hG.sum_neighborFinset_principalEigenvector a]
        exact Finset.single_le_sum (fun w _ ↦ hG.principalEigenvector_nonneg w)
          ((mem_neighborFinset G a k).mpr hadj)
      calc
        G.principalEigenvector b
            ≤ G.adjSpectralRadius ^ q.length * G.principalEigenvector k := ih
        _ ≤ G.adjSpectralRadius ^ q.length *
              (G.adjSpectralRadius * G.principalEigenvector a) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg G.adjSpectralRadius_nonneg _)
        _ = G.adjSpectralRadius ^ (Walk.cons hadj q).length * G.principalEigenvector a := by
            rw [Walk.length_cons, pow_succ, mul_assoc]
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist i j
  have hle := hwalk p
  rw [hp] at hle
  exact (div_le_iff₀ (hG.principalEigenvector_pos i)).mpr hle

/-- Diameter bound in terms of spectral radius: for a connected finite simple graph,
`G.principalRatio ≤ G.adjSpectralRadius ^ G.diam`. -/
theorem Connected.principalRatio_le_adjSpectralRadius_pow_diam {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.principalRatio ≤ G.adjSpectralRadius ^ G.diam := by
  obtain ⟨u, v, hrat, -, -⟩ := hG.exists_max_min_principalRatio
  have hdiv : G.principalRatio ≤ G.adjSpectralRadius ^ G.dist v u := by
    rw [hrat]
    exact hG.principalEigenvector_div_le_adjSpectralRadius_pow_dist v u
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have huv : v = u := Subsingleton.elim v u
    have hdiam : G.diam = 0 := diam_eq_zero.mpr (Or.inr hsub)
    rw [huv, dist_self] at hdiv
    rw [hdiam]
    exact hdiv
  · have : Nonempty V := hG.nonempty
    have hdiam_ne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
    have hdist_le : G.dist v u ≤ G.diam := G.dist_le_diam hdiam_ne
    have h1 : 1 ≤ G.adjSpectralRadius := one_le_adjSpectralRadius_of_connected_nontrivial hG
    exact hdiv.trans (pow_le_pow_right₀ h1 hdist_le)

/-- Diameter bound in terms of maximum degree: for a connected finite simple graph,
`G.principalRatio ≤ (G.maxDegree : ℝ) ^ G.diam`. -/
theorem Connected.principalRatio_le_maxDegree_pow_diam {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.principalRatio ≤ (G.maxDegree : ℝ) ^ G.diam :=
  hG.principalRatio_le_adjSpectralRadius_pow_diam.trans
    (pow_le_pow_left₀ G.adjSpectralRadius_nonneg G.adjSpectralRadius_le_maxDegree G.diam)

/-- Diameter bound in terms of vertex count: for a connected finite simple graph,
`G.principalRatio ≤ ((Fintype.card V : ℝ) - 1) ^ G.diam`. -/
theorem Connected.principalRatio_le_card_sub_one_pow_diam {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.principalRatio ≤ ((Fintype.card V : ℝ) - 1) ^ G.diam := by
  have : Nonempty V := hG.nonempty
  have hmax_le : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hlt : G.maxDegree ≤ Fintype.card V - 1 := Nat.le_pred_of_lt G.maxDegree_lt_card_verts
    calc
      (G.maxDegree : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hlt
      _ = (Fintype.card V : ℝ) - 1 := by rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  exact hG.principalRatio_le_maxDegree_pow_diam.trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le G.diam)

end DistanceDiameterBounds

/-! ### 4. Regularity Characterizations and Quadratic-Mean Degree Bound -/

section RegularAndQuadMean

/-- On a nonempty finite vertex type, a `d`-regular simple graph has adjacency spectral radius
equal to `d`. -/
theorem adjSpectralRadius_eq_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.adjSpectralRadius = d := by
  have hle : G.adjSpectralRadius ≤ d := by
    simpa [hd.maxDegree_eq] using G.adjSpectralRadius_le_maxDegree
  have hge : (d : ℝ) ≤ G.adjSpectralRadius := by
    simpa [hd.minDegree_eq] using G.minDegree_le_adjSpectralRadius
  exact le_antisymm hle hge

/-- For a connected `d`-regular finite simple graph, `G.adjSpectralRadius = d`. -/
theorem IsRegularOfDegree.adjSpectralRadius_eq_of_connected {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.adjSpectralRadius = d :=
  have := hG.nonempty
  adjSpectralRadius_eq_of_isRegularOfDegree hd

/-- A connected finite simple graph has `G.adjSpectralRadius = G.maxDegree` if and only if it is
regular. -/
theorem Connected.adjSpectralRadius_eq_maxDegree_iff_isRegular {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius = (G.maxDegree : ℝ) ↔ ∃ d : ℕ, G.IsRegularOfDegree d := by
  constructor
  · intro hrho
    have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty_iff.mpr hG.nonempty
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup' hne G.principalEigenvector
    have hmax : ∀ w : V, G.principalEigenvector w ≤ G.principalEigenvector u := fun w ↦ by
      rw [← hu]; exact Finset.le_sup' G.principalEigenvector (Finset.mem_univ w)
    have hstep : ∀ {a b : V}, G.Adj a b →
        G.principalEigenvector a = G.principalEigenvector u →
        G.principalEigenvector b = G.principalEigenvector u := by
      intro a b hab ha
      have hsum_eq :
          ∑ z ∈ G.neighborFinset a, (G.principalEigenvector u - G.principalEigenvector z) =
            ((G.degree a : ℝ) - (G.maxDegree : ℝ)) * G.principalEigenvector u := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
          hG.sum_neighborFinset_principalEigenvector a, hrho, ha]
        ring
      have hterm_nn : ∀ z ∈ G.neighborFinset a,
          0 ≤ G.principalEigenvector u - G.principalEigenvector z := fun z _ ↦
        sub_nonneg.mpr (hmax z)
      have hsum_nn : 0 ≤ ∑ z ∈ G.neighborFinset a,
          (G.principalEigenvector u - G.principalEigenvector z) :=
        Finset.sum_nonneg hterm_nn
      have hdeg_le : (G.degree a : ℝ) - (G.maxDegree : ℝ) ≤ 0 :=
        sub_nonpos.mpr (Nat.cast_le.mpr (G.degree_le_maxDegree a))
      have hmul_np : ((G.degree a : ℝ) - (G.maxDegree : ℝ)) * G.principalEigenvector u ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hdeg_le (hG.principalEigenvector_nonneg u)
      have hsum_zero : ∑ z ∈ G.neighborFinset a,
          (G.principalEigenvector u - G.principalEigenvector z) = 0 :=
        le_antisymm (hsum_eq ▸ hmul_np) hsum_nn
      have hb_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero b
        ((mem_neighborFinset G a b).mpr hab)
      exact (sub_eq_zero.mp hb_zero).symm
    have hconst : ∀ w : V, G.principalEigenvector w = G.principalEigenvector u := by
      intro w
      obtain ⟨p⟩ := hG u w
      have hwalk : ∀ {x y : V} (p : G.Walk x y),
          G.principalEigenvector x = G.principalEigenvector u →
          G.principalEigenvector y = G.principalEigenvector u := by
        intro x y p hx
        induction p with
        | nil => exact hx
        | cons hadj _ ih => exact ih (hstep hadj hx)
      exact hwalk p rfl
    refine ⟨G.maxDegree, fun w ↦ Nat.cast_injective (R := ℝ) ?_⟩
    have hrow := hG.sum_neighborFinset_principalEigenvector w
    have hsum : ∑ z ∈ G.neighborFinset w, G.principalEigenvector z =
        (G.degree w : ℝ) * G.principalEigenvector u := by
      calc
        ∑ z ∈ G.neighborFinset w, G.principalEigenvector z
            = ∑ _z ∈ G.neighborFinset w, G.principalEigenvector u :=
              Finset.sum_congr rfl fun z _ ↦ hconst z
        _ = (G.degree w : ℝ) * G.principalEigenvector u := by
              rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
    rw [hsum, hconst w, hrho] at hrow
    exact mul_right_cancel₀ (hG.principalEigenvector_pos u).ne' hrow
  · rintro ⟨d, hd⟩
    have : Nonempty V := hG.nonempty
    rw [adjSpectralRadius_eq_of_isRegularOfDegree hd, hd.maxDegree_eq]

private lemma dotProduct_mulVec_self_le_adjSpectralRadius_sq_mul (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ G.adjSpectralRadius ^ 2 * (x ⬝ᵥ x) := by
  classical
  let hA := G.isHermitian_adjMatrix_real
  let b := hA.eigenvectorBasis
  let y : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let z : EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.adjMatrix ℝ) y
  have hz_ofLp : WithLp.ofLp z = G.adjMatrix ℝ *ᵥ x := rfl
  have hinner_yy : x ⬝ᵥ x = ∑ k : V, inner ℝ (b k) y ^ 2 := by
    have hparse := b.sum_sq_norm_inner_right y
    simp only [Real.norm_eq_abs, sq_abs] at hparse
    have hnorm : ‖y‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [y, dotProduct, sq, Real.norm_eq_abs]
    rw [← hnorm, hparse]
  have hinner_zz : (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      ∑ k : V, inner ℝ (b k) z ^ 2 := by
    have hparse := b.sum_sq_norm_inner_right z
    simp only [Real.norm_eq_abs, sq_abs] at hparse
    have hnorm : ‖z‖ ^ 2 = (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [hz_ofLp, dotProduct, sq, Real.norm_eq_abs]
    rw [← hnorm, hparse]
  have hbk_z : ∀ k : V, inner ℝ (b k) z = hA.eigenvalues k * inner ℝ (b k) y := by
    intro k
    have hsym : (Matrix.toEuclideanLin (G.adjMatrix ℝ)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
    have hAbk : Matrix.toEuclideanLin (G.adjMatrix ℝ) (b k) = hA.eigenvalues k • b k :=
      WithLp.ofLp_injective 2 (by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, b] using hA.mulVec_eigenvectorBasis k)
    calc
      inner ℝ (b k) z = inner ℝ (Matrix.toEuclideanLin (G.adjMatrix ℝ) (b k)) y :=
        (hsym (b k) y).symm
      _ = inner ℝ (hA.eigenvalues k • b k) y := by rw [hAbk]
      _ = hA.eigenvalues k * inner ℝ (b k) y := inner_smul_left _ _ _
  rw [hinner_zz, hinner_yy, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [hbk_z k, mul_pow]
  have habs : |hA.eigenvalues k| ≤ G.adjSpectralRadius :=
    (G.isSymm_adjMatrix (α := ℝ)).abs_eigenvalue_le_realSpectralRadius k
  have hsq : hA.eigenvalues k ^ 2 ≤ G.adjSpectralRadius ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Quadratic-mean degree lower bound** on the adjacency spectral radius of any finite simple
graph: `√((∑ v, G.degree v ^ 2) / |V|) ≤ G.adjSpectralRadius`. -/
theorem sqrt_sum_sq_degree_div_card_le_adjSpectralRadius (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Real.sqrt ((∑ v : V, (G.degree v : ℝ) ^ 2) / Fintype.card V) ≤ G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [adjSpectralRadius_isEmpty]
  · let ones : V → ℝ := Function.const V 1
    have hdot_mul : (G.adjMatrix ℝ *ᵥ ones) ⬝ᵥ (G.adjMatrix ℝ *ᵥ ones) =
        ∑ v : V, (G.degree v : ℝ) ^ 2 := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [adjMatrix_mulVec_const_apply, mul_one, sq]
    have hdot_ones : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by
      simp [dotProduct, ones]
    have hle := dotProduct_mulVec_self_le_adjSpectralRadius_sq_mul G ones
    rw [hdot_mul, hdot_ones] at hle
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv : (∑ v : V, (G.degree v : ℝ) ^ 2) / Fintype.card V ≤ G.adjSpectralRadius ^ 2 :=
      (div_le_iff₀ hcard_pos).mpr (by linarith)
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq G.adjSpectralRadius_nonneg)

end RegularAndQuadMean

/-! ### 5. Cioabă–Gregory–Nikiforov (2007) Spectral Gap Bound -/

section CioabaGregoryNikiforov

private lemma sum_path_diff_sq_le_lapMatrix_dotProduct {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {u v : V} (p : G.Walk v u) (hp : p.IsPath) (q : V → ℝ) :
    ∑ i : Fin p.length, (q (p.getVert i.val) - q (p.getVert (i.val + 1))) ^ 2 ≤
      q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q) := by
  have hgetVert_inj : ∀ {a b : ℕ}, a ≤ p.length → b ≤ p.length →
      p.getVert a = p.getVert b → a = b := by
    intro a b ha hb heq
    have ha_lt : a < p.support.length := p.length_support ▸ Nat.lt_add_one_of_le ha
    have hb_lt : b < p.support.length := p.length_support ▸ Nat.lt_add_one_of_le hb
    rw [p.getVert_eq_support_getElem ha, p.getVert_eq_support_getElem hb] at heq
    exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq
  let f : Fin p.length ⊕ Fin p.length → V × V := fun s ↦
    match s with
    | .inl i => (p.getVert i.val, p.getVert (i.val + 1))
    | .inr i => (p.getVert (i.val + 1), p.getVert i.val)
  have hf_inj : Function.Injective f := by
    rintro (i | i) (j | j) h
    · have hi := hgetVert_inj i.isLt.le j.isLt.le (congrArg Prod.fst h)
      exact congrArg Sum.inl (Fin.ext hi)
    · have h1 := hgetVert_inj i.isLt.le (Nat.succ_le_of_lt j.isLt) (congrArg Prod.fst h)
      have h2 := hgetVert_inj (Nat.succ_le_of_lt i.isLt) j.isLt.le (congrArg Prod.snd h)
      omega
    · have h1 := hgetVert_inj (Nat.succ_le_of_lt i.isLt) j.isLt.le (congrArg Prod.fst h)
      have h2 := hgetVert_inj i.isLt.le (Nat.succ_le_of_lt j.isLt) (congrArg Prod.snd h)
      omega
    · have hi := hgetVert_inj i.isLt.le j.isLt.le (congrArg Prod.snd h)
      exact congrArg Sum.inr (Fin.ext hi)
  have hlap : q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q) =
      (1 / 2 : ℝ) * ∑ e : V × V, if G.Adj e.1 e.2 then (q e.1 - q e.2) ^ 2 else 0 := by
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ q, Fintype.sum_prod_type]
    ring
  have hsum_sub :
      ∑ s : Fin p.length ⊕ Fin p.length,
          (if G.Adj (f s).1 (f s).2 then (q (f s).1 - q (f s).2) ^ 2 else 0) ≤
        ∑ e : V × V, if G.Adj e.1 e.2 then (q e.1 - q e.2) ^ 2 else 0 := by
    rw [← Finset.sum_image (f := fun e : V × V ↦ if G.Adj e.1 e.2 then (q e.1 - q e.2) ^ 2 else 0)
      (by intro a _ b _ hab; exact hf_inj hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ ?_
    split_ifs <;> positivity
  have hsum_lhs :
      ∑ s : Fin p.length ⊕ Fin p.length,
          (if G.Adj (f s).1 (f s).2 then (q (f s).1 - q (f s).2) ^ 2 else 0) =
        2 * ∑ i : Fin p.length, (q (p.getVert i.val) - q (p.getVert (i.val + 1))) ^ 2 := by
    rw [Fintype.sum_sum_type, two_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hadj : G.Adj (p.getVert i.val) (p.getVert (i.val + 1)) := p.adj_getVert_succ i.isLt
      simp [f, hadj]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hadj : G.Adj (p.getVert (i.val + 1)) (p.getVert i.val) :=
          (p.adj_getVert_succ i.isLt).symm
      simp only [f, hadj, ↓reduceIte]
      ring
  rw [hlap]
  linarith

/-- **Cioabă–Gregory–Nikiforov (2007) spectral gap bound**: for every connected non-regular finite
simple graph `G`,
`1 / (|V| * (diam(G) + 1)) ≤ Δ(G) - ρ(G)`. -/
theorem Connected.cioabaGregoryNikiforov_maxDegree_sub_adjSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hnreg : ¬ ∃ d : ℕ, G.IsRegularOfDegree d) :
    1 / ((Fintype.card V : ℝ) * ((G.diam : ℝ) + 1)) ≤
      (G.maxDegree : ℝ) - G.adjSpectralRadius := by
  classical
  have : Nonempty V := hG.nonempty
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnreg ⟨0, fun v ↦ by simp⟩
  have hdiam_pos : (0 : ℝ) < G.diam := by
    have h0 : G.diam ≠ 0 := connected_iff_diam_ne_zero.mp hG
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let q : V → ℝ := G.principalEigenvector
  have hq_dot : q ⬝ᵥ q = 1 := hG.dotProduct_principalEigenvector_self
  have hq_eig : G.adjMatrix ℝ *ᵥ q = G.adjSpectralRadius • q :=
    hG.adjMatrix_mulVec_principalEigenvector
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup' hne q
  have hu_max : ∀ w : V, q w ≤ q u := fun w ↦ by
    rw [← hu]; exact Finset.le_sup' q (Finset.mem_univ w)
  have hu_sq : 1 / (Fintype.card V : ℝ) ≤ q u ^ 2 := by
    have hsum : (1 : ℝ) ≤ (Fintype.card V : ℝ) * q u ^ 2 := by
      calc
        (1 : ℝ) = ∑ w : V, q w ^ 2 := by
          rw [← hq_dot]; simp only [dotProduct, sq]
        _ ≤ ∑ _w : V, q u ^ 2 := Finset.sum_le_sum fun w _ ↦
          pow_le_pow_left₀ (hG.principalEigenvector_nonneg w) (hu_max w) 2
        _ = (Fintype.card V : ℝ) * q u ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (div_le_iff₀' hcard_pos).mpr hsum
  obtain ⟨v, hv_ne⟩ : ∃ v : V, G.degree v ≠ G.maxDegree := by
    by_contra hall
    push Not at hall
    exact hnreg ⟨G.maxDegree, hall⟩
  have hv_gap : (1 : ℝ) ≤ (G.maxDegree : ℝ) - (G.degree v : ℝ) := by
    have hlt : G.degree v < G.maxDegree := lt_of_le_of_ne (G.degree_le_maxDegree v) hv_ne
    have : G.degree v + 1 ≤ G.maxDegree := hlt
    have hcast : (G.degree v : ℝ) + 1 ≤ (G.maxDegree : ℝ) := by exact_mod_cast this
    linarith
  have hid : (G.maxDegree : ℝ) - G.adjSpectralRadius =
      (∑ i : V, ((G.maxDegree : ℝ) - (G.degree i : ℝ)) * q i ^ 2) +
        q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q) := by
    have hlap : q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q) =
        (∑ i : V, (G.degree i : ℝ) * q i ^ 2) - G.adjSpectralRadius := by
      rw [lapMatrix, Matrix.sub_mulVec, dotProduct_sub, dotProduct_mulVec_degMatrix, hq_eig,
        dotProduct_smul, smul_eq_mul, hq_dot, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hmax : (G.maxDegree : ℝ) = ∑ i : V, (G.maxDegree : ℝ) * q i ^ 2 := by
      calc
        (G.maxDegree : ℝ) = (G.maxDegree : ℝ) * (q ⬝ᵥ q) := by rw [hq_dot, mul_one]
        _ = (G.maxDegree : ℝ) * ∑ i : V, q i ^ 2 := by simp only [dotProduct, sq]
        _ = ∑ i : V, (G.maxDegree : ℝ) * q i ^ 2 := Finset.mul_sum _ _ _
    rw [hlap]
    calc
      (G.maxDegree : ℝ) - G.adjSpectralRadius
          = (∑ i : V, (G.maxDegree : ℝ) * q i ^ 2) - G.adjSpectralRadius := by
            congr 1
      _ = (∑ i : V, ((G.maxDegree : ℝ) - (G.degree i : ℝ)) * q i ^ 2) +
            ((∑ i : V, (G.degree i : ℝ) * q i ^ 2) - G.adjSpectralRadius) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          ring
  have hdeg_term : q v ^ 2 ≤ ∑ i : V, ((G.maxDegree : ℝ) - (G.degree i : ℝ)) * q i ^ 2 := by
    have hnn : ∀ i : V, 0 ≤ ((G.maxDegree : ℝ) - (G.degree i : ℝ)) * q i ^ 2 := fun i ↦
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (G.degree_le_maxDegree i))) (sq_nonneg _)
    have hv_le : q v ^ 2 ≤ ((G.maxDegree : ℝ) - (G.degree v : ℝ)) * q v ^ 2 := by
      nlinarith [sq_nonneg (q v)]
    exact hv_le.trans (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ v))
  rw [hid]
  obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist v u
  by_cases hlen0 : p.length = 0
  · have hvu : v = u := Walk.eq_of_length_eq_zero hlen0
    have hlap_nn : 0 ≤ q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q) := by
      rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ q]
      positivity
    have hdenom : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) * ((G.diam : ℝ) + 1) :=
      le_mul_of_one_le_right hcard_pos.le (by linarith)
    have hinv : 1 / ((Fintype.card V : ℝ) * ((G.diam : ℝ) + 1)) ≤ 1 / (Fintype.card V : ℝ) :=
      one_div_le_one_div_of_le hcard_pos hdenom
    linarith [hvu ▸ hu_sq]
  · have htel :
        q v - q u = ∑ i : Fin p.length, (q (p.getVert i.val) - q (p.getVert (i.val + 1))) := by
      have htel_nat : ∀ m ≤ p.length,
          q (p.getVert 0) - q (p.getVert m) =
            ∑ i ∈ Finset.range m, (q (p.getVert i) - q (p.getVert (i + 1))) := by
        intro m _
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih (by omega)]
          ring
      calc
        q v - q u = q (p.getVert 0) - q (p.getVert p.length) := by
          rw [p.getVert_zero, p.getVert_length]
        _ = ∑ i ∈ Finset.range p.length, (q (p.getVert i) - q (p.getVert (i + 1))) :=
          htel_nat p.length le_rfl
        _ = ∑ i : Fin p.length, (q (p.getVert i.val) - q (p.getVert (i.val + 1))) :=
          (Fin.sum_univ_eq_sum_range _ _).symm
    have hcs : (q u - q v) ^ 2 ≤ (p.length : ℝ) *
        ∑ i : Fin p.length, (q (p.getVert i.val) - q (p.getVert (i.val + 1))) ^ 2 := by
      rw [show (q u - q v) ^ 2 = (q v - q u) ^ 2 by ring, htel]
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p.length)))
        (f := fun i ↦ q (p.getVert i.val) - q (p.getVert (i.val + 1)))
    have hsum_lap :
        ∑ i : Fin p.length, (q (p.getVert i.val) - q (p.getVert (i.val + 1))) ^ 2 ≤
          q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q) :=
      sum_path_diff_sq_le_lapMatrix_dotProduct p hp_path q
    have hlen_le_diam : (p.length : ℝ) ≤ (G.diam : ℝ) := by
      have hdiam_ne : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
      exact Nat.cast_le.mpr (hp_len ▸ G.dist_le_diam hdiam_ne)
    have hlap_lb : (q u - q v) ^ 2 / (G.diam : ℝ) ≤ q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q) := by
      have h1 : (q u - q v) ^ 2 ≤ (G.diam : ℝ) * (q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q)) := by
        calc
          (q u - q v) ^ 2
              ≤ (p.length : ℝ) *
                  ∑ i : Fin p.length, (q (p.getVert i.val) - q (p.getVert (i.val + 1))) ^ 2 := hcs
          _ ≤ (G.diam : ℝ) *
                  ∑ i : Fin p.length, (q (p.getVert i.val) - q (p.getVert (i.val + 1))) ^ 2 :=
              mul_le_mul_of_nonneg_right hlen_le_diam
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ ≤ (G.diam : ℝ) * (q ⬝ᵥ (G.lapMatrix ℝ *ᵥ q)) :=
              mul_le_mul_of_nonneg_left hsum_lap hdiam_pos.le
      exact (div_le_iff₀' hdiam_pos).mpr h1
    have halg : q u ^ 2 / ((G.diam : ℝ) + 1) ≤ q v ^ 2 + (q u - q v) ^ 2 / (G.diam : ℝ) := by
      have hd1 : (0 : ℝ) < (G.diam : ℝ) + 1 := by linarith
      rw [div_le_iff₀ hd1]
      have hsq : 0 ≤ (((G.diam : ℝ) + 1) * q v - q u) ^ 2 := sq_nonneg _
      have hclear : (G.diam : ℝ) * (q u ^ 2) ≤
          (G.diam : ℝ) * ((q v ^ 2 + (q u - q v) ^ 2 / (G.diam : ℝ)) * ((G.diam : ℝ) + 1)) := by
        have hmul : (G.diam : ℝ) * ((q u - q v) ^ 2 / (G.diam : ℝ)) = (q u - q v) ^ 2 :=
          mul_div_cancel₀ _ hdiam_pos.ne'
        nlinarith
      exact le_of_mul_le_mul_left hclear hdiam_pos
    have hmain :
        1 / ((Fintype.card V : ℝ) * ((G.diam : ℝ) + 1)) ≤ q u ^ 2 / ((G.diam : ℝ) + 1) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hu_sq (by linarith)
    linarith

end CioabaGregoryNikiforov

/-! ### 6. Concrete Witnesses -/

section Witnesses

/-- Regularity witness: the complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`) has
`principalRatio = 1`. -/
theorem principalRatio_completeGraph_fin_three :
    (⊤ : SimpleGraph (Fin 3)).principalRatio = 1 :=
  (connected_top (V := Fin 3)).principalRatio_eq_one_iff_isRegular.mpr ⟨2, IsRegularOfDegree.top⟩

/-- Non-regular connected witness: the `3`-vertex path `pathGraph 3` has principal eigenvector
`![1 / 2, √2 / 2, 1 / 2]` and `principalRatio = √2`. -/
theorem principalRatio_pathGraph_three :
    (pathGraph 3).principalRatio = Real.sqrt 2 := by
  have hP3 : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let v : Fin 3 → ℝ := ![1 / 2, Real.sqrt 2 / 2, 1 / 2]
  have hv_pos : ∀ i : Fin 3, 0 < v i := fun i ↦ by
    fin_cases i
    · norm_num [v]
    · exact div_pos hsqrt_pos (by norm_num)
    · norm_num [v]
  have hv_dot : v ⬝ᵥ v = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith
  have hv_eig : (pathGraph 3).adjMatrix ℝ *ᵥ v = Real.sqrt 2 • v := by
    ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, v]
      norm_num; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, v]
      norm_num
      nlinarith
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, v]
      norm_num; ring
  have hq : v = (pathGraph 3).principalEigenvector :=
    hP3.principalEigenvector_eq_of_pos_unit hv_pos hv_dot hv_eig
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hle_sup : ∀ w ∈ (Finset.univ : Finset (Fin 3)),
      (pathGraph 3).principalEigenvector w ≤ Real.sqrt 2 / 2 := fun w _ ↦ by
    rw [← hq]
    fin_cases w <;> simp [v] <;> linarith
  have hge_inf : ∀ w ∈ (Finset.univ : Finset (Fin 3)),
      (1 / 2 : ℝ) ≤ (pathGraph 3).principalEigenvector w := fun w _ ↦ by
    rw [← hq]
    fin_cases w <;> simp [v]; linarith
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (pathGraph 3).principalEigenvector =
      Real.sqrt 2 / 2 :=
    le_antisymm (Finset.sup'_le _ _ hle_sup)
      ((by rw [← hq]; simp [v] : Real.sqrt 2 / 2 = (pathGraph 3).principalEigenvector 1).trans_le
        (Finset.le_sup' (pathGraph 3).principalEigenvector (Finset.mem_univ 1)))
  have hinf_eq :
      Finset.univ.inf' Finset.univ_nonempty (pathGraph 3).principalEigenvector = 1 / 2 :=
    le_antisymm
      ((Finset.inf'_le (pathGraph 3).principalEigenvector (Finset.mem_univ 0)).trans_eq
        (by rw [← hq]; simp [v]))
      (Finset.le_inf' _ _ hge_inf)
  rw [hP3.principalRatio_eq_sup'_div_inf', hsup_eq, hinf_eq]
  ring

/-- Concrete Cioabă–Gregory–Nikiforov spectral gap witness on `pathGraph 3`:
`1 / (3 * (diam(P₃) + 1)) ≤ Δ(P₃) - ρ(P₃)`. -/
theorem cioabaGregoryNikiforov_pathGraph_three_witness :
    1 / ((3 : ℝ) * (((pathGraph 3).diam : ℝ) + 1)) ≤
      ((pathGraph 3).maxDegree : ℝ) - (pathGraph 3).adjSpectralRadius := by
  have hP3 : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hnreg : ¬ ∃ d : ℕ, (pathGraph 3).IsRegularOfDegree d := by
    rintro ⟨d, hd⟩
    have h0 : (pathGraph 3).degree 0 = 1 := by decide
    have h1 : (pathGraph 3).degree 1 = 2 := by decide
    have hd0 := hd 0
    have hd1 := hd 1
    omega
  simpa [Fintype.card_fin] using
    hP3.cioabaGregoryNikiforov_maxDegree_sub_adjSpectralRadius hnreg

end Witnesses

end SimpleGraph
