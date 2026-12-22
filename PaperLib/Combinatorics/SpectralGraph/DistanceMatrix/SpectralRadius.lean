/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.DistanceMatrix.Basic

/-!
# Distance Spectral Radius and Extremal Graph Transmissions

This module develops the real distance spectral radius
`PaperLib.SimpleGraph.distSpectralRadius` of finite simple graphs under standard Lean axioms via
`Matrix.realSpectralRadius` applied to `SimpleGraph.distanceMatrix ℝ`, establishes its symmetric
eigenvalue bridges, isomorphism invariance, Rayleigh bounds, complete-graph evaluation, connected
irreducibility and Perron–Frobenius positivity, and the maximum row-sum characterization
`PaperLib.SimpleGraph.distSpectralRadius G = G.maxTransmission` iff
`PaperLib.SimpleGraph.IsTransmissionRegular G`. It also develops sharp upper and lower bounds on
vertex transmissions and maximum transmissions of connected finite simple graphs and trees,
characterizing the extremal families (`⊤`, `pathGraph`, and `starGraph`), together with concrete
`[Nontrivial]` witnesses.

## Main declarations

- **Distance spectral radius & Perron–Frobenius theory (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.distSpectralRadius`, `PaperLib.SimpleGraph.distSpectralRadius_def`,
  `PaperLib.SimpleGraph.distSpectralRadius_nonneg`,
  `PaperLib.SimpleGraph.distSpectralRadius_isEmpty`,
  `PaperLib.SimpleGraph.distSpectralRadius_bot`,
  `PaperLib.SimpleGraph.distSpectralRadius_of_subsingleton`,
  `PaperLib.SimpleGraph.distSpectralRadius_eq_maxEigenvalue`,
  `PaperLib.SimpleGraph.distSpectralRadius_eq_eigenvalues₀_zero`,
  `PaperLib.SimpleGraph.Iso.distSpectralRadius_eq`,
  `PaperLib.SimpleGraph.distSpectralRadius_dotProduct_mulVec_le`,
  `PaperLib.SimpleGraph.le_distSpectralRadius_of_dotProduct_mulVec`,
  `PaperLib.SimpleGraph.distSpectralRadius_top`,
  `PaperLib.SimpleGraph.Connected.isIrreducible_distanceMatrix`,
  `PaperLib.SimpleGraph.Connected.exists_pos_unit_eigenvector_distSpectralRadius`,
  `PaperLib.SimpleGraph.Connected.distSpectralRadius_pos`,
  `PaperLib.SimpleGraph.distSpectralRadius_le_maxTransmission`,
  `PaperLib.SimpleGraph.Connected.distSpectralRadius_eq_maxTransmission_iff`.
- **Extremal transmissions of connected finite simple graphs (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.Connected.card_sub_one_le_transmission`,
  `PaperLib.SimpleGraph.Connected.card_sub_one_le_maxTransmission`,
  `PaperLib.SimpleGraph.Connected.maxTransmission_eq_card_sub_one_iff_eq_top`,
  `PaperLib.SimpleGraph.Connected.maxTransmission_eq_card_sub_one_iff_iso_complete`,
  `PaperLib.SimpleGraph.Connected.transmission_le_card_mul_sub_one_div_two`,
  `PaperLib.SimpleGraph.Connected.maxTransmission_le_card_mul_sub_one_div_two`,
  `PaperLib.SimpleGraph.Connected.maxTransmission_eq_card_mul_sub_one_div_two_iff_iso_pathGraph`.
- **Tree pendant maximizers & star graph characterization (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.IsTree.degree_eq_one_of_transmission_eq_maxTransmission`,
  `PaperLib.SimpleGraph.IsTree.two_mul_card_sub_three_le_maxTransmission`,
  `PaperLib.SimpleGraph.IsTree.maxTransmission_eq_two_mul_card_sub_three_iff_exists_starGraph`,
  `PaperLib.SimpleGraph.IsTree.maxTransmission_eq_two_mul_card_sub_three_iff_iso_starGraph`.
- **Concrete `[Nontrivial]` witnesses (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.distSpectralRadius_top_fin_three`,
  `PaperLib.SimpleGraph.distSpectralRadius_eq_maxTransmission_top_fin_three`,
  `PaperLib.SimpleGraph.distSpectralRadius_lt_maxTransmission_pathGraph_three`,
  `PaperLib.SimpleGraph.distSpectralRadius_pathGraph_three_lt_three`,
  `PaperLib.SimpleGraph.not_distSpectralRadius_pos_fin_one`.

## References

* R. B. Bapat, *Graphs and Matrices*, Springer, 2010, doi:10.1007/978-1-4471-6569-9.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics
  in Applied Mathematics, vol. 9, SIAM, 1994, doi:10.1137/1.9781611971262.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* M. Aouchiche and P. Hansen, *Distance spectra of graphs: a survey*, Linear Algebra Appl.
  **458** (2014), 301–386, doi:10.1016/j.laa.2014.06.010.
* G. Indulal, *Sharp bounds on the distance spectral radius and the distance energy of
  graphs*, Linear Algebra Appl. **430** (2008), no. 1, 106–113,
  doi:10.1016/j.laa.2008.07.005.
* D. Stevanović and A. Ilić, *Distance spectral radius of trees with fixed maximum degree*,
  Electron. J. Linear Algebra **20** (2010), doi:10.13001/1081-3810.1366.
* M. Rajesh Kannan, Rahul Roy, *On the $l_\infty$-analog of Algebraic Connectivity*,
  arXiv:2507.22015 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Distance Spectral Radius and Maximum Transmission Characterization -/

section DistanceSpectralRadius

variable {V W : Type*} [Fintype V]

/-- The *distance spectral radius* `ρ_D(G)` of a finite simple graph `G`, defined as the real
spectral radius of its real all-pairs distance matrix `G.distanceMatrix ℝ`. -/
noncomputable def distSpectralRadius (G : SimpleGraph V) : ℝ :=
  (G.distanceMatrix ℝ).realSpectralRadius

/-- Definitional expansion of `PaperLib.SimpleGraph.distSpectralRadius`. -/
theorem distSpectralRadius_def (G : SimpleGraph V) :
    distSpectralRadius G = (G.distanceMatrix ℝ).realSpectralRadius := by
  rfl

/-- Nonnegativity of `PaperLib.SimpleGraph.distSpectralRadius`. -/
theorem distSpectralRadius_nonneg (G : SimpleGraph V) : 0 ≤ distSpectralRadius G :=
  (G.distanceMatrix ℝ).realSpectralRadius_nonneg

/-- On an empty vertex type, the distance spectral radius of any graph is `0`. -/
@[simp]
theorem distSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    distSpectralRadius G = 0 :=
  (G.distanceMatrix ℝ).realSpectralRadius_isEmpty

/-- On any finite vertex type, the edgeless graph `⊥` has distance spectral radius `0`. -/
@[simp]
theorem distSpectralRadius_bot : distSpectralRadius (⊥ : SimpleGraph V) = 0 := by
  have hbot : (⊥ : SimpleGraph V).distanceMatrix ℝ = 0 := by
    ext u v
    simp [distanceMatrix_apply]
  rw [distSpectralRadius_def, hbot, Matrix.realSpectralRadius_zero]

/-- On any subsingleton finite vertex type, the distance spectral radius of `G` is `0`. -/
theorem distSpectralRadius_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    distSpectralRadius G = 0 := by
  have hzero : G.distanceMatrix ℝ = 0 := by
    ext u v
    rw [Subsingleton.elim v u, distanceMatrix_self, Matrix.zero_apply]
  rw [distSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- On a nonempty finite vertex type, `distSpectralRadius G` equals the largest eigenvalue
`maxEigenvalue` of `G.distanceMatrix ℝ`. -/
theorem distSpectralRadius_eq_maxEigenvalue [Nonempty V] (G : SimpleGraph V) :
    distSpectralRadius G = (G.isSymm_distanceMatrix ℝ).maxEigenvalue :=
  (G.isSymm_distanceMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg G.distanceMatrix_nonneg

/-- On a nonempty finite vertex type (`0 < Fintype.card V`), `distSpectralRadius G` equals the
leading entry `eigenvalues₀ ⟨0, hV⟩` of the antitone distance spectrum. -/
theorem distSpectralRadius_eq_eigenvalues₀_zero [DecidableEq V] (G : SimpleGraph V)
    (hV : 0 < Fintype.card V) :
    distSpectralRadius G = (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨0, hV⟩ := by
  have : Nonempty V := Fintype.card_pos_iff.mp hV
  rw [distSpectralRadius_eq_maxEigenvalue,
    (G.isSymm_distanceMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero]

/-- Rayleigh upper bound for the distance spectral radius:
`c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) ≤ distSpectralRadius G * (c ⬝ᵥ c)` for every `c : V → ℝ`. -/
theorem distSpectralRadius_dotProduct_mulVec_le (G : SimpleGraph V) (c : V → ℝ) :
    c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) ≤ distSpectralRadius G * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [distSpectralRadius_eq_maxEigenvalue]
    exact (G.isSymm_distanceMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul c

/-- Rayleigh lower bound for the distance spectral radius: if `c ≠ 0` and
`r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c)`, then `r ≤ distSpectralRadius G`. -/
theorem le_distSpectralRadius_of_dotProduct_mulVec {G : SimpleGraph V} {c : V → ℝ}
    (hc : c ≠ 0) {r : ℝ} (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c)) :
    r ≤ distSpectralRadius G := by
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact le_of_mul_le_mul_right (hrc.trans (distSpectralRadius_dotProduct_mulVec_le G c)) hc_pos

private lemma iso_distSpectralRadius_le [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : distSpectralRadius G ≤ distSpectralRadius H := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [distSpectralRadius_isEmpty, distSpectralRadius_isEmpty]
  · obtain ⟨v, hv1, heig⟩ := (G.isSymm_distanceMatrix ℝ).exists_unit_eigenvector_maxEigenvalue
    rw [← distSpectralRadius_eq_maxEigenvalue G] at heig
    let w : W → ℝ := fun a ↦ v (e.toEquiv.symm a)
    have hw1 : w ⬝ᵥ w = 1 := by
      simpa only [dotProduct, w] using
        (Fintype.sum_equiv e.toEquiv.symm (fun a ↦ v (e.toEquiv.symm a) * v (e.toEquiv.symm a))
          (fun i ↦ v i * v i) fun _ ↦ rfl).trans hv1
    have hDw_vec : ∀ a : W,
        (H.distanceMatrix ℝ *ᵥ w) a = (G.distanceMatrix ℝ *ᵥ v) (e.toEquiv.symm a) := fun a ↦ by
      rw [← e.reindex_distanceMatrix ℝ, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Fintype.sum_equiv e.toEquiv.symm _ _ fun b ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, w]
      rfl
    have hDw : w ⬝ᵥ (H.distanceMatrix ℝ *ᵥ w) = v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) := by
      simp only [dotProduct, hDw_vec, w]
      exact Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
    have hG_ray : v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) = distSpectralRadius G := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hH_ray := distSpectralRadius_dotProduct_mulVec_le H w
    rw [hDw, hG_ray, hw1, mul_one] at hH_ray
    exact hH_ray

/-- Isomorphic finite simple graphs have equal distance spectral radii. -/
theorem Iso.distSpectralRadius_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : distSpectralRadius G = distSpectralRadius H :=
  le_antisymm (iso_distSpectralRadius_le e) (iso_distSpectralRadius_le e.symm)

/-- The complete graph `⊤ : SimpleGraph V` on any finite vertex type has distance spectral radius
`(Fintype.card V - 1 : ℕ)` (which is `0` when `Fintype.card V ≤ 1`). -/
theorem distSpectralRadius_top :
    distSpectralRadius (⊤ : SimpleGraph V) = (Fintype.card V - 1 : ℕ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [distSpectralRadius_isEmpty, Fintype.card_eq_zero]
    simp
  · rw [distSpectralRadius_def]
    refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (⊤ : SimpleGraph V).distanceMatrix_nonneg
      (v := fun _ : V ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ?_
    ext u
    simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← Nat.cast_sum, ← transmission_def, transmission_top]

omit [Fintype V] in
/-- For any connected simple graph on a nontrivial vertex type, `G.distanceMatrix ℝ` is
irreducible. -/
theorem Connected.isIrreducible_distanceMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : (G.distanceMatrix ℝ).IsIrreducible := by
  let q : Quiver V := (G.distanceMatrix ℝ).toQuiver
  refine ⟨G.distanceMatrix_nonneg, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hki⟩ := exists_ne i
    have hik : (0 : ℝ) < G.distanceMatrix ℝ i k := by
      rw [distanceMatrix_apply]
      exact Nat.cast_pos.mpr (hG.pos_dist_of_ne hki.symm)
    have hki_pos : (0 : ℝ) < G.distanceMatrix ℝ k i := by
      rw [distanceMatrix_apply]
      exact Nat.cast_pos.mpr (hG.pos_dist_of_ne hki)
    let e₁ : @Quiver.Hom V q i k := PLift.up hik
    let e₂ : @Quiver.Hom V q k i := PLift.up hki_pos
    refine ⟨(@Quiver.Hom.toPath V q i k e₁).comp (@Quiver.Hom.toPath V q k i e₂), ?_⟩
    rw [@Quiver.Path.length_comp V q, @Quiver.Path.length_toPath V q,
      @Quiver.Path.length_toPath V q]
    exact Nat.zero_lt_succ 1
  · have hij_pos : (0 : ℝ) < G.distanceMatrix ℝ i j := by
      rw [distanceMatrix_apply]
      exact Nat.cast_pos.mpr (hG.pos_dist_of_ne hij)
    let e : @Quiver.Hom V q i j := PLift.up hij_pos
    refine ⟨@Quiver.Hom.toPath V q i j e, ?_⟩
    rw [@Quiver.Path.length_toPath V q]
    exact Nat.zero_lt_one

/-- Every connected finite simple graph on a nontrivial vertex type admits a strictly positive unit
eigenvector for its distance spectral radius `distSpectralRadius G`. -/
theorem Connected.exists_pos_unit_eigenvector_distSpectralRadius
    {G : SimpleGraph V} (hG : G.Connected) :
    ∃ v : V → ℝ, (∀ u, 0 < v u) ∧ v ⬝ᵥ v = 1 ∧
      G.distanceMatrix ℝ *ᵥ v = distSpectralRadius G • v := by
  have : Nonempty V := hG.nonempty
  let D : Matrix V V ℝ := G.distanceMatrix ℝ
  have hD : D.IsSymm := G.isSymm_distanceMatrix ℝ
  obtain ⟨w, hw1, heig⟩ := hD.exists_unit_eigenvector_maxEigenvalue
  let v : V → ℝ := fun u ↦ |w u|
  have hv1 : v ⬝ᵥ v = 1 := by
    have hsq : v ⬝ᵥ v = w ⬝ᵥ w := by
      simp only [dotProduct, v]
      exact Finset.sum_congr rfl fun u _ ↦ abs_mul_abs_self (w u)
    exact hsq.trans hw1
  have hw_ray : w ⬝ᵥ (D *ᵥ w) = hD.maxEigenvalue := by
    rw [heig, dotProduct_smul, smul_eq_mul, hw1, mul_one]
  have hw_le_v : w ⬝ᵥ (D *ᵥ w) ≤ v ⬝ᵥ (D *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ D u j := G.distanceMatrix_nonneg u j
    calc w u * (D u j * w j)
        ≤ |w u * (D u j * w j)| := le_abs_self _
      _ = |w u| * (|D u j| * |w j|) := by rw [abs_mul, abs_mul]
      _ = v u * (D u j * v j) := by rw [abs_of_nonneg hnn]
  have hv_le : v ⬝ᵥ (D *ᵥ v) ≤ hD.maxEigenvalue := by
    have hray := hD.dotProduct_mulVec_le_maxEigenvalue_mul v
    rwa [hv1, mul_one] at hray
  have hv_att : v ⬝ᵥ (D *ᵥ v) = hD.maxEigenvalue * (v ⬝ᵥ v) := by
    rw [hv1, mul_one]
    exact le_antisymm hv_le (hw_ray ▸ hw_le_v)
  have hv_eig : D *ᵥ v = distSpectralRadius G • v := by
    rw [distSpectralRadius_eq_maxEigenvalue G]
    exact hD.mulVec_eq_maxEigenvalue_smul_of_dotProduct hv_att
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨u₀, hu₀_ne⟩ := Function.ne_iff.mp hv_ne
  have hu₀_pos : 0 < v u₀ := (abs_nonneg (w u₀)).lt_of_ne' hu₀_ne
  refine ⟨v, fun u ↦ ?_, hv1, hv_eig⟩
  by_cases hu : u = u₀
  · exact hu ▸ hu₀_pos
  · have hrow : distSpectralRadius G * v u = ∑ j : V, D u j * v j := by
      have hcongr := congrFun hv_eig u
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hcongr.symm
    have hterm_ge : v u₀ ≤ D u u₀ * v u₀ := by
      have hdist1 : (1 : ℝ) ≤ D u u₀ := by
        dsimp only [D]
        rw [distanceMatrix_apply, Nat.one_le_cast]
        exact hG.pos_dist_of_ne hu
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hdist1 hu₀_pos.le
    have hsum_ge : D u u₀ * v u₀ ≤ ∑ j : V, D u j * v j :=
      Finset.single_le_sum (f := fun j ↦ D u j * v j)
        (fun j _ ↦ mul_nonneg (G.distanceMatrix_nonneg u j) (abs_nonneg (w j)))
        (Finset.mem_univ u₀)
    have hmul_pos : 0 < distSpectralRadius G * v u := lt_of_lt_of_le hu₀_pos (by linarith)
    exact pos_of_mul_pos_right hmul_pos (distSpectralRadius_nonneg G)

/-- A connected finite simple graph on a nontrivial vertex type has strictly positive distance
spectral radius. -/
theorem Connected.distSpectralRadius_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    0 < distSpectralRadius G := by
  obtain ⟨u⟩ := hG.nonempty
  obtain ⟨w, hwu⟩ := exists_ne u
  let c : V → ℝ := fun _ ↦ 1
  have hc_ne : c ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 u)
  have hc1 : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := c)).mpr hc_ne
  have hsum_pos : 0 < c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) := by
    have hterm : (0 : ℝ) < G.distanceMatrix ℝ u w := by
      rw [distanceMatrix_apply]
      exact Nat.cast_pos.mpr (hG.pos_dist_of_ne hwu.symm)
    have hrow : G.distanceMatrix ℝ u w ≤ ∑ j : V, G.distanceMatrix ℝ u j :=
      Finset.single_le_sum (f := fun j ↦ G.distanceMatrix ℝ u j)
        (fun j _ ↦ G.distanceMatrix_nonneg u j) (Finset.mem_univ w)
    have htot : ∑ j : V, G.distanceMatrix ℝ u j ≤
        ∑ i : V, ∑ j : V, G.distanceMatrix ℝ i j :=
      Finset.single_le_sum (f := fun i ↦ ∑ j : V, G.distanceMatrix ℝ i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ G.distanceMatrix_nonneg i j)
        (Finset.mem_univ u)
    simpa only [dotProduct, Matrix.mulVec, c, one_mul, mul_one] using
      lt_of_lt_of_le hterm (hrow.trans htot)
  have hray := distSpectralRadius_dotProduct_mulVec_le G c
  exact pos_of_mul_pos_left (lt_of_lt_of_le hsum_pos hray) hc1.le

/-- The distance spectral radius of any finite simple graph `G` is bounded above by its maximum
vertex transmission `G.maxTransmission`. -/
theorem distSpectralRadius_le_maxTransmission (G : SimpleGraph V) :
    distSpectralRadius G ≤ G.maxTransmission := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [distSpectralRadius_isEmpty]
    exact Nat.cast_nonneg _
  · obtain ⟨w, hw1, heig⟩ := (G.isSymm_distanceMatrix ℝ).exists_unit_eigenvector_maxEigenvalue
    rw [← distSpectralRadius_eq_maxEigenvalue G] at heig
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun u ↦ |w u|) Finset.univ_nonempty
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hw_ne
    have hwk_pos : 0 < |w k| :=
      lt_of_lt_of_le (abs_pos.mpr hu₀) (hk u₀ (Finset.mem_univ u₀))
    have hrow : distSpectralRadius G * |w k| ≤ (G.maxTransmission : ℝ) * |w k| := by
      have hcoord := congrArg abs (congrFun heig k)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (distSpectralRadius_nonneg G)] at hcoord
      calc distSpectralRadius G * |w k|
          = |∑ j : V, G.distanceMatrix ℝ k j * w j| := by
            simpa only [Matrix.mulVec, dotProduct] using hcoord.symm
        _ ≤ ∑ j : V, |G.distanceMatrix ℝ k j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : V, G.distanceMatrix ℝ k j * |w j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (G.distanceMatrix_nonneg k j)]
        _ ≤ ∑ j : V, G.distanceMatrix ℝ k j * |w k| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j))
              (G.distanceMatrix_nonneg k j)
        _ = (G.transmission k : ℝ) * |w k| := by
            rw [← Finset.sum_mul, transmission_def, Nat.cast_sum]
            rfl
        _ ≤ (G.maxTransmission : ℝ) * |w k| := by
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (G.transmission_le_maxTransmission k)) hwk_pos.le
    exact le_of_mul_le_mul_right hrow hwk_pos

/-- **Maximum row-sum characterization**: on a connected finite simple graph on a nontrivial vertex
type, `distSpectralRadius G = G.maxTransmission` if and only if `G` is transmission-regular. -/
theorem Connected.distSpectralRadius_eq_maxTransmission_iff [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    distSpectralRadius G = G.maxTransmission ↔ IsTransmissionRegular G := by
  constructor
  · intro heq
    obtain ⟨v, hv_pos, _, heig⟩ := Connected.exists_pos_unit_eigenvector_distSpectralRadius hG
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have hrow : (G.maxTransmission : ℝ) * v k = ∑ j : V, G.distanceMatrix ℝ k j * v j := by
      have hcongr := congrFun heig k
      rw [Pi.smul_apply, smul_eq_mul, heq] at hcongr
      simpa only [Matrix.mulVec, dotProduct] using hcongr.symm
    have hsum_le : ∑ j : V, G.distanceMatrix ℝ k j * v j ≤
        ∑ j : V, G.distanceMatrix ℝ k j * v k :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (G.distanceMatrix_nonneg k j)
    have htr_le : ∑ j : V, G.distanceMatrix ℝ k j * v k ≤ (G.maxTransmission : ℝ) * v k := by
      have htr : ∑ j : V, G.distanceMatrix ℝ k j = (G.transmission k : ℝ) := by
        rw [transmission_def, Nat.cast_sum]
        rfl
      rw [← Finset.sum_mul, htr]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (G.transmission_le_maxTransmission k)) (hv_pos k).le
    have hsum_eq : ∑ j : V, G.distanceMatrix ℝ k j * v j =
        ∑ j : V, G.distanceMatrix ℝ k j * v k :=
      le_antisymm hsum_le (hrow ▸ htr_le)
    have hdiff_zero : ∑ j : V, G.distanceMatrix ℝ k j * (v k - v j) = 0 := by
      have : ∑ j : V, G.distanceMatrix ℝ k j * (v k - v j) =
          ∑ j : V, (G.distanceMatrix ℝ k j * v k - G.distanceMatrix ℝ k j * v j) :=
        Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
      rw [this, Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (G.distanceMatrix_nonneg k j) (sub_nonneg.mpr (hk j (Finset.mem_univ j)))).mp
      hdiff_zero
    have hv_const : ∀ j : V, v j = v k := fun j ↦ by
      by_cases hjk : j = k
      · exact hjk ▸ rfl
      · have hd : G.distanceMatrix ℝ k j ≠ 0 := by
          rw [distanceMatrix_apply]
          exact (Nat.cast_pos.mpr (hG.pos_dist_of_ne (Ne.symm hjk))).ne'
        have hsub0 : v k - v j = 0 :=
          (mul_eq_zero.mp (hterm_zero j (Finset.mem_univ j))).resolve_left hd
        exact (sub_eq_zero.mp hsub0).symm
    refine isTransmissionRegular_iff.mpr ⟨G.maxTransmission, fun u ↦ ?_⟩
    have hrow_u := congrFun heig u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, heq] at hrow_u
    have hrew : ∑ j : V, G.distanceMatrix ℝ u j * v j = (G.transmission u : ℝ) * v k := by
      calc ∑ j : V, G.distanceMatrix ℝ u j * v j
          = ∑ j : V, G.distanceMatrix ℝ u j * v k :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hv_const j]
        _ = (∑ j : V, G.distanceMatrix ℝ u j) * v k := (Finset.sum_mul _ _ _).symm
        _ = (G.transmission u : ℝ) * v k := by
            rw [transmission_def, Nat.cast_sum]
            rfl
    rw [hrew, hv_const u] at hrow_u
    exact Nat.cast_injective (mul_right_cancel₀ (hv_pos k).ne' hrow_u)
  · intro hreg
    have : Nonempty V := hG.nonempty
    rw [distSpectralRadius_def]
    refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.distanceMatrix_nonneg
      (v := fun _ : V ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) ?_
    ext u
    simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← Nat.cast_sum, ← transmission_def, hreg.transmission_eq_maxTransmission u]

end DistanceSpectralRadius

/-! ### 2. Extremal Transmissions of Connected Finite Simple Graphs -/

section ConnectedExtremalTransmissions

variable {V : Type*} [Fintype V]

/-- Every vertex `u` of a connected finite simple graph `G` has transmission at least
`Fintype.card V - 1`. -/
theorem Connected.card_sub_one_le_transmission {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    Fintype.card V - 1 ≤ G.transmission u := by
  classical
  rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ G.dist u v) (Finset.mem_univ u),
    dist_self, zero_add]
  calc Fintype.card V - 1
      = (Finset.univ.erase u).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    _ = ∑ _v ∈ Finset.univ.erase u, 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ.erase u, G.dist u v :=
        Finset.sum_le_sum fun v hv ↦ hG.pos_dist_of_ne (Finset.mem_erase.mp hv).1.symm

/-- The maximum transmission of a connected finite simple graph `G` is at least
`Fintype.card V - 1`. -/
theorem Connected.card_sub_one_le_maxTransmission {G : SimpleGraph V} (hG : G.Connected) :
    Fintype.card V - 1 ≤ G.maxTransmission := by
  obtain ⟨u⟩ := hG.nonempty
  exact (Connected.card_sub_one_le_transmission hG u).trans (G.transmission_le_maxTransmission u)

/-- Among connected finite simple graphs on a nontrivial vertex type `V`, the lower bound
`G.maxTransmission = Fintype.card V - 1` holds if and only if `G = ⊤`. -/
theorem Connected.maxTransmission_eq_card_sub_one_iff_eq_top [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.maxTransmission = Fintype.card V - 1 ↔ G = ⊤ := by
  classical
  constructor
  · intro heq
    rw [eq_top_iff_forall_eccent_eq_one]
    intro u
    have htr_eq : G.transmission u = Fintype.card V - 1 :=
      le_antisymm ((G.transmission_le_maxTransmission u).trans heq.le)
        (Connected.card_sub_one_le_transmission hG u)
    rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ G.dist u v)
      (Finset.mem_univ u), dist_self, zero_add] at htr_eq
    have hsum_one : ∑ v ∈ Finset.univ.erase u, G.dist u v =
        ∑ _v ∈ Finset.univ.erase u, 1 := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] using htr_eq
    have hdist1 : ∀ v ∈ Finset.univ.erase u, 1 = G.dist u v :=
      (Finset.sum_eq_sum_iff_of_le fun v hv ↦
        hG.pos_dist_of_ne (Finset.mem_erase.mp hv).1.symm).mp hsum_one.symm
    rw [eccent_eq_one_iff]
    intro v huv
    exact dist_eq_one_iff_adj.mp
      (hdist1 v (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)).symm
  · rintro rfl
    exact maxTransmission_top

/-- Among connected finite simple graphs on a nontrivial vertex type `V`,
`G.maxTransmission = Fintype.card V - 1` holds if and only if `G` is isomorphic to the complete
graph on `Fin (Fintype.card V)`. -/
theorem Connected.maxTransmission_eq_card_sub_one_iff_iso_complete [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.maxTransmission = Fintype.card V - 1 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  constructor
  · intro heq
    have htop := (Connected.maxTransmission_eq_card_sub_one_iff_eq_top hG).mp heq
    subst htop
    refine ⟨{ toEquiv := Fintype.equivFin V, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    simp [(Fintype.equivFin V).injective.eq_iff]
  · rintro ⟨e⟩
    rw [e.maxTransmission_eq, maxTransmission_top, Fintype.card_fin]

private lemma sum_Icc_one_mul_two (d : ℕ) : 2 * ∑ r ∈ Finset.Icc 1 d, r = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    linarith

private lemma biUnion_sphereFinset_Icc_sup_eq_erase [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    (Finset.Icc 1 (Finset.univ.sup' ⟨u, Finset.mem_univ u⟩ (G.dist u))).biUnion
      (G.sphereFinset u) = Finset.univ.erase u := by
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Connected.mem_sphereFinset_iff hG,
    Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun ⟨r, ⟨hr1, _⟩, hr⟩ hwu ↦ ?_, fun hwu ↦ ⟨G.dist u w, ⟨?_, ?_⟩, rfl⟩⟩
  · subst hwu
    simp at hr
    omega
  · exact hG.pos_dist_of_ne hwu.symm
  · exact Finset.le_sup' (G.dist u) (Finset.mem_univ w)

private lemma transmission_add_sq_le {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    let d := Finset.univ.sup' ⟨u, Finset.mem_univ u⟩ (G.dist u)
    d ≤ Fintype.card V - 1 ∧
      2 * G.transmission u + (Fintype.card V - 1 - d) * (Fintype.card V - d) ≤
        Fintype.card V * (Fintype.card V - 1) := by
  classical
  intro d
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hbi : (Finset.Icc 1 d).biUnion (G.sphereFinset u) = Finset.univ.erase u :=
    biUnion_sphereFinset_Icc_sup_eq_erase hG u
  have hcard_sum : ∑ r ∈ Finset.Icc 1 d, (G.sphereFinset u r).card = Fintype.card V - 1 := by
    rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ G.disjoint_sphereFinset u hne), hbi,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have htr_sum : ∑ r ∈ Finset.Icc 1 d, r * (G.sphereFinset u r).card = G.transmission u := by
    have hpair : ∀ r ∈ Finset.Icc 1 d,
        r * (G.sphereFinset u r).card = ∑ v ∈ G.sphereFinset u r, G.dist u v := fun r _ ↦ by
      have hsum : ∑ v ∈ G.sphereFinset u r, G.dist u v = ∑ _v ∈ G.sphereFinset u r, r :=
        Finset.sum_congr rfl fun v hv ↦ (Connected.mem_sphereFinset_iff hG).mp hv
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hpair,
      ← Finset.sum_biUnion fun _ _ _ _ hne ↦ G.disjoint_sphereFinset u hne, hbi,
      transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ G.dist u v)
        (Finset.mem_univ u), dist_self, zero_add]
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' ⟨u, Finset.mem_univ u⟩ (G.dist u)
  have hge1 : ∀ r ∈ Finset.Icc 1 d, 1 ≤ (G.sphereFinset u r).card := fun r hr ↦
    (Connected.nonempty_sphereFinset_of_le_dist hG
      ((Finset.mem_Icc.mp hr).2.trans_eq hv₀)).card_pos
  have hd_le : d ≤ Fintype.card V - 1 := by
    calc d = (Finset.Icc 1 d).card := by simp
      _ = ∑ _r ∈ Finset.Icc 1 d, 1 := by simp
      _ ≤ ∑ r ∈ Finset.Icc 1 d, (G.sphereFinset u r).card := Finset.sum_le_sum hge1
      _ = Fintype.card V - 1 := hcard_sum
  have hdiff_sum : ∑ r ∈ Finset.Icc 1 d, ((G.sphereFinset u r).card - 1) =
      Fintype.card V - 1 - d := by
    have hadd : ∑ r ∈ Finset.Icc 1 d, (1 + ((G.sphereFinset u r).card - 1)) =
        ∑ r ∈ Finset.Icc 1 d, (G.sphereFinset u r).card :=
      Finset.sum_congr rfl fun r hr ↦ Nat.add_sub_cancel' (hge1 r hr)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
      hcard_sum] at hadd
    omega
  have htr_le : G.transmission u ≤
      (∑ r ∈ Finset.Icc 1 d, r) + d * (Fintype.card V - 1 - d) := by
    rw [← htr_sum, ← hdiff_sum, Finset.mul_sum]
    calc ∑ r ∈ Finset.Icc 1 d, r * (G.sphereFinset u r).card
        = ∑ r ∈ Finset.Icc 1 d, r * (1 + ((G.sphereFinset u r).card - 1)) :=
          Finset.sum_congr rfl fun r hr ↦ by rw [Nat.add_sub_cancel' (hge1 r hr)]
      _ = (∑ r ∈ Finset.Icc 1 d, r) +
            ∑ r ∈ Finset.Icc 1 d, r * ((G.sphereFinset u r).card - 1) := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      _ ≤ (∑ r ∈ Finset.Icc 1 d, r) +
            ∑ r ∈ Finset.Icc 1 d, d * ((G.sphereFinset u r).card - 1) := by
          gcongr with r hr
          exact (Finset.mem_Icc.mp hr).2
  have h2tr : 2 * G.transmission u ≤ d * (d + 1) + 2 * d * (Fintype.card V - 1 - d) := by
    have hmul2 := Nat.mul_le_mul_left 2 htr_le
    rw [mul_add, sum_Icc_one_mul_two, ← mul_assoc] at hmul2
    exact hmul2
  set k : ℕ := Fintype.card V - 1 - d
  have h1 : Fintype.card V - d = k + 1 := by omega
  have h2 : Fintype.card V - 1 = d + k := by omega
  have h3 : Fintype.card V = d + k + 1 := by omega
  have hid : d * (d + 1) + 2 * d * k + k * (k + 1) = Fintype.card V * (Fintype.card V - 1) := by
    rw [h2, h3]
    ring
  refine ⟨hd_le, ?_⟩
  rw [h1]
  linarith

/-- Every vertex `u` of a connected finite simple graph `G` has transmission at most
`Fintype.card V * (Fintype.card V - 1) / 2`. -/
theorem Connected.transmission_le_card_mul_sub_one_div_two {G : SimpleGraph V} (hG : G.Connected)
    (u : V) :
    G.transmission u ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
  have hle := (transmission_add_sq_le hG u).2
  have hev : 2 * (Fintype.card V * (Fintype.card V - 1) / 2) =
      Fintype.card V * (Fintype.card V - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
  omega

/-- The maximum transmission of a connected finite simple graph `G` is at most
`Fintype.card V * (Fintype.card V - 1) / 2`. -/
theorem Connected.maxTransmission_le_card_mul_sub_one_div_two {G : SimpleGraph V}
    (hG : G.Connected) :
    G.maxTransmission ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
  rw [maxTransmission_def]
  exact Finset.sup_le fun u _ ↦ Connected.transmission_le_card_mul_sub_one_div_two hG u

/-- **Path characterization of maximum transmission**: among connected finite simple graphs on a
nontrivial vertex type `V`, `G.maxTransmission = Fintype.card V * (Fintype.card V - 1) / 2` if and
only if `G` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem Connected.maxTransmission_eq_card_mul_sub_one_div_two_iff_iso_pathGraph [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.maxTransmission = Fintype.card V * (Fintype.card V - 1) / 2 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  constructor
  · intro heq
    have : Nonempty V := hG.nonempty
    have h2V : 2 ≤ Fintype.card V := Fintype.one_lt_card
    obtain ⟨u, hu⟩ := G.exists_transmission_eq_maxTransmission
    set d := Finset.univ.sup' ⟨u, Finset.mem_univ u⟩ (G.dist u)
    obtain ⟨hd_le, hineq⟩ := transmission_add_sq_le hG u
    have hev : 2 * (Fintype.card V * (Fintype.card V - 1) / 2) =
        Fintype.card V * (Fintype.card V - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
    have hmul0 : (Fintype.card V - 1 - d) * (Fintype.card V - d) = 0 := by
      have : 2 * G.transmission u = Fintype.card V * (Fintype.card V - 1) := by
        rw [hu, heq, hev]
      dsimp only [d] at hineq ⊢
      omega
    have hpos_nd : 0 < Fintype.card V - d := by omega
    have hsub0 : Fintype.card V - 1 - d = 0 := (mul_eq_zero.mp hmul0).resolve_right hpos_nd.ne'
    have hd_eq : d = Fintype.card V - 1 := by omega
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup' ⟨u, Finset.mem_univ u⟩ (G.dist u)
    have hv₀_dist : G.dist u v₀ = Fintype.card V - 1 := hv₀.symm.trans hd_eq
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v₀
    have : p.length = Fintype.card V - 1 := hp.trans hv₀_dist
    have hdist_vert : ∀ i : Fin (Fintype.card V), G.dist u (p.getVert i.val) = i.val := fun i ↦ by
      have hi_le : i.val ≤ p.length := by omega
      have h1 : G.dist u (p.getVert i.val) ≤ i.val := by
        have htake := dist_le (p.take i.val)
        rwa [Walk.take_length, min_eq_left hi_le] at htake
      have h2 : G.dist (p.getVert i.val) v₀ ≤ p.length - i.val := by
        have hdrop := dist_le (p.drop i.val)
        rwa [Walk.drop_length] at hdrop
      have htri := hG.dist_triangle (u := u) (v := p.getVert i.val) (w := v₀)
      omega
    let f : Fin (Fintype.card V) → V := fun i ↦ p.getVert i.val
    have hinj : Function.Injective f := fun i j hij ↦ Fin.ext <| by
      have := congrArg (G.dist u) hij
      rwa [hdist_vert i, hdist_vert j] at this
    let e : Fin (Fintype.card V) ≃ V :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, Fintype.card_fin (Fintype.card V)⟩)
    have hiso : pathGraph (Fintype.card V) ≃g G :=
      { toEquiv := e
        map_rel_iff' := fun {i j} ↦ by
          change G.Adj (f i) (f j) ↔ (pathGraph (Fintype.card V)).Adj i j
          constructor
          · intro hadj
            have hne : i ≠ j := fun hij ↦ G.ne_of_adj hadj (congrArg f hij)
            have hval_ne : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
            have h1 : G.dist u (f i) ≤ G.dist u (f j) + 1 :=
              (hG.dist_triangle (v := f j)).trans (by rw [dist_eq_one_iff_adj.mpr hadj.symm])
            have h2 : G.dist u (f j) ≤ G.dist u (f i) + 1 :=
              (hG.dist_triangle (v := f i)).trans (by rw [dist_eq_one_iff_adj.mpr hadj])
            rw [hdist_vert i, hdist_vert j] at h1 h2
            rw [pathGraph_adj]
            omega
          · intro hadj
            rw [pathGraph_adj] at hadj
            rcases hadj with h | h
            · have hfj : f j = p.getVert (i.val + 1) := by
                change p.getVert j.val = p.getVert (i.val + 1)
                rw [h]
              rw [hfj]
              exact p.adj_getVert_succ (by omega)
            · have hfi : f i = p.getVert (j.val + 1) := by
                change p.getVert i.val = p.getVert (j.val + 1)
                rw [h]
              rw [hfi]
              exact (p.adj_getVert_succ (by omega)).symm }
    exact ⟨hiso.symm⟩
  · rintro ⟨e⟩
    rw [e.maxTransmission_eq, maxTransmission_pathGraph]

end ConnectedExtremalTransmissions

/-! ### 3. Tree Pendant Maximizers and Star Graph Extremal Characterization -/

section TreeExtremalTransmissions

private lemma tree_dist_add_one_of_adj_mem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u x z : V} (hx : T.Adj u x) :
    (T.dist x z < T.dist u z ∧ T.dist u z = T.dist x z + 1) ∨
      (T.dist u z ≤ T.dist x z ∧ T.dist x z = T.dist u z + 1) := by
  rcases hT.dist_eq_dist_add_one_of_adj z hx with h | h
  · rw [dist_comm (u := z) (v := u), dist_comm (u := z) (v := x)] at h
    exact Or.inl ⟨by omega, h⟩
  · rw [dist_comm (u := z) (v := u), dist_comm (u := z) (v := x)] at h
    exact Or.inr ⟨by omega, h⟩

private lemma not_mem_support_of_dist_lt {V : Type*} {T : SimpleGraph V} {u x z : V}
    (hlt : T.dist u z = T.dist x z + 1) {p : T.Walk x z} (hlp : p.length = T.dist x z) :
    u ∉ p.support := fun hu ↦ by
  classical
  have hsplit : p.length = (p.takeUntil u hu).length + (p.dropUntil u hu).length := by
    have hsum := congrArg Walk.length (p.take_spec hu)
    rw [Walk.length_append] at hsum
    exact hsum.symm
  have hdrop : T.dist u z ≤ (p.dropUntil u hu).length := dist_le _
  omega

variable {V : Type*} [Fintype V]

private lemma tree_transmission_adj_balance {T : SimpleGraph V} (hT : T.IsTree)
    {u x : V} (hx : T.Adj u x) :
    T.transmission x + 2 * (Finset.univ.filter fun z : V ↦ T.dist x z < T.dist u z).card =
      T.transmission u + Fintype.card V := by
  classical
  let S := Finset.univ.filter fun z : V ↦ T.dist x z < T.dist u z
  have hS : ∀ z ∈ S, T.dist x z + 1 = T.dist u z := fun z hz ↦
    ((tree_dist_add_one_of_adj_mem hT hx).resolve_right fun h ↦
      (Finset.mem_filter.mp hz).2.not_ge h.1).2.symm
  have hSc : ∀ z ∈ Sᶜ, T.dist x z = T.dist u z + 1 := fun z hz ↦
    ((tree_dist_add_one_of_adj_mem hT hx).resolve_left fun h ↦ by
      have : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, h.1⟩
      exact (Finset.mem_compl.mp hz) this).2
  have h1 : ∑ z ∈ S, T.dist x z + S.card = ∑ z ∈ S, T.dist u z := by
    calc ∑ z ∈ S, T.dist x z + S.card
        = ∑ z ∈ S, (T.dist x z + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ z ∈ S, T.dist u z := Finset.sum_congr rfl hS
  have h2 : ∑ z ∈ Sᶜ, T.dist x z = ∑ z ∈ Sᶜ, T.dist u z + (Fintype.card V - S.card) := by
    calc ∑ z ∈ Sᶜ, T.dist x z
        = ∑ z ∈ Sᶜ, (T.dist u z + 1) := Finset.sum_congr rfl hSc
      _ = ∑ z ∈ Sᶜ, T.dist u z + Sᶜ.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ z ∈ Sᶜ, T.dist u z + (Fintype.card V - S.card) := by
          rw [Finset.card_compl]
  have hsum_x : T.transmission x = ∑ z ∈ S, T.dist x z + ∑ z ∈ Sᶜ, T.dist x z := by
    rw [transmission_def, Finset.sum_add_sum_compl]
  have hsum_u : T.transmission u = ∑ z ∈ S, T.dist u z + ∑ z ∈ Sᶜ, T.dist u z := by
    rw [transmission_def, Finset.sum_add_sum_compl]
  have hcard_le : S.card ≤ Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_le_univ S
  change T.transmission x + 2 * S.card = T.transmission u + Fintype.card V
  omega

private lemma tree_disjoint_closer_sets {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (hv : T.Adj u v) (hw : T.Adj u w) (hvw : v ≠ w) :
    Disjoint (Finset.univ.filter fun z : V ↦ T.dist v z < T.dist u z)
      (Finset.univ.filter fun z : V ↦ T.dist w z < T.dist u z) := by
  refine Finset.disjoint_left.mpr fun z hzv hzw ↦ ?_
  have hv_lt : T.dist v z < T.dist u z := (Finset.mem_filter.mp hzv).2
  have hw_lt : T.dist w z < T.dist u z := (Finset.mem_filter.mp hzw).2
  have hv_eq : T.dist u z = T.dist v z + 1 :=
    ((tree_dist_add_one_of_adj_mem hT hv).resolve_right fun h ↦ hv_lt.not_ge h.1).2
  have hw_eq : T.dist u z = T.dist w z + 1 :=
    ((tree_dist_add_one_of_adj_mem hT hw).resolve_right fun h ↦ hw_lt.not_ge h.1).2
  obtain ⟨pv, hpv, hlpv⟩ := hT.connected.exists_path_of_dist v z
  obtain ⟨pw, hpw, hlpw⟩ := hT.connected.exists_path_of_dist w z
  have heq_walk : pv.cons hv = pw.cons hw :=
    (hT.existsUnique_path u z).unique
      ((Walk.cons_isPath_iff hv pv).mpr ⟨hpv, not_mem_support_of_dist_lt hv_eq hlpv⟩)
      ((Walk.cons_isPath_iff hw pw).mpr ⟨hpw, not_mem_support_of_dist_lt hw_eq hlpw⟩)
  have hget1 := congrArg (fun p : T.Walk u z ↦ p.getVert 1) heq_walk
  simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hget1
  exact hvw hget1

/-- Every vertex of a nontrivial finite tree `T` that attains `T.maxTransmission` is a leaf
(`T.degree u = 1`). -/
theorem IsTree.degree_eq_one_of_transmission_eq_maxTransmission [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u : V} (hu : T.transmission u = T.maxTransmission) :
    T.degree u = 1 := by
  classical
  have hdeg_pos : 1 ≤ T.degree u := by
    obtain ⟨y, hyu⟩ := exists_ne u
    obtain ⟨p⟩ := hT.connected u y
    cases p with
    | nil => exact absurd rfl hyu
    | @cons _ w _ huw _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (T.mem_neighborFinset u w).mpr huw⟩
  by_contra hne1
  have hdeg2 : 1 < (T.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨v, hv_mem, w, hw_mem, hvw⟩ := Finset.one_lt_card.mp hdeg2
  have hv : T.Adj u v := (T.mem_neighborFinset u v).mp hv_mem
  have hw : T.Adj u w := (T.mem_neighborFinset u w).mp hw_mem
  set Sv := Finset.univ.filter fun z : V ↦ T.dist v z < T.dist u z
  set Sw := Finset.univ.filter fun z : V ↦ T.dist w z < T.dist u z
  have hdisj : Disjoint Sv Sw := tree_disjoint_closer_sets hT hv hw hvw
  have hsub : Sv ∪ Sw ⊆ Finset.univ.erase u := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨fun hzu ↦ ?_, Finset.mem_univ z⟩
    subst hzu
    rcases Finset.mem_union.mp hz with h | h <;> simp [Sv, Sw] at h
  have hsum_card : Sv.card + Sw.card ≤ Fintype.card V - 1 := by
    calc Sv.card + Sw.card
        = (Sv ∪ Sw).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ.erase u).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hbal_v : T.transmission v + 2 * Sv.card = T.transmission u + Fintype.card V :=
    tree_transmission_adj_balance hT hv
  have hbal_w : T.transmission w + 2 * Sw.card = T.transmission u + Fintype.card V :=
    tree_transmission_adj_balance hT hw
  have hlt : 2 * Sv.card < Fintype.card V ∨ 2 * Sw.card < Fintype.card V := by omega
  rcases hlt with hlt_v | hlt_w
  · have htr_lt : T.transmission u < T.transmission v := by omega
    have hv_le := T.transmission_le_maxTransmission v
    omega
  · have htr_lt : T.transmission u < T.transmission w := by omega
    have hw_le := T.transmission_le_maxTransmission w
    omega

private lemma tree_maxTransmission_pendant_decomp [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    let _ := Classical.decEq V
    ∃ u r : V, r ≠ u ∧ T.Adj u r ∧ (∀ w, T.Adj u w → w = r) ∧
      T.maxTransmission = 1 + ∑ v ∈ (Finset.univ.erase u).erase r, T.dist u v ∧
      ∀ v ∈ (Finset.univ.erase u).erase r, 2 ≤ T.dist u v := by
  classical
  intro _
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨u, hu⟩ := T.exists_transmission_eq_maxTransmission
  obtain ⟨r, hur, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp
    (IsTree.degree_eq_one_of_transmission_eq_maxTransmission hT hu)
  have hru_ne : r ≠ u := hur.ne.symm
  have hr_mem : r ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hru_ne, Finset.mem_univ r⟩
  refine ⟨u, r, hru_ne, hur, huniq, ?_, ?_⟩
  · rw [← hu, transmission_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ T.dist u v)
      (Finset.mem_univ u), dist_self, zero_add, ← Finset.add_sum_erase _ _ hr_mem,
      dist_eq_one_iff_adj.mpr hur]
  · intro v hv
    have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
    have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    exact hT.connected.one_lt_dist_of_ne_of_not_adj hvu.symm (fun hadj ↦ hvr (huniq v hadj))

/-- In any finite tree `T` on at least `2` vertices, `2 * Fintype.card V - 3 ≤ T.maxTransmission`.
-/
theorem IsTree.two_mul_card_sub_three_le_maxTransmission {T : SimpleGraph V} (hT : T.IsTree)
    (hV : 2 ≤ Fintype.card V) :
    2 * Fintype.card V - 3 ≤ T.maxTransmission := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, r, hru_ne, _, _, hdecomp, hge2⟩ := tree_maxTransmission_pendant_decomp hT
  have hr_mem : r ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hru_ne, Finset.mem_univ r⟩
  have hsum_ge : 2 * (Fintype.card V - 2) ≤
      ∑ v ∈ (Finset.univ.erase u).erase r, T.dist u v := by
    calc 2 * (Fintype.card V - 2)
        = ∑ _v ∈ (Finset.univ.erase u).erase r, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_erase_of_mem hr_mem,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
          omega
      _ ≤ ∑ v ∈ (Finset.univ.erase u).erase r, T.dist u v := Finset.sum_le_sum hge2
  omega

/-- Among finite trees on at least `3` vertices, `T.maxTransmission = 2 * Fintype.card V - 3` if
and only if `T = starGraph r` for some center vertex `r : V`. -/
theorem IsTree.maxTransmission_eq_two_mul_card_sub_three_iff_exists_starGraph {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 3 ≤ Fintype.card V) :
    T.maxTransmission = 2 * Fintype.card V - 3 ↔ ∃ r : V, T = starGraph r := by
  classical
  constructor
  · intro heq
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, r, hru_ne, hur, huniq, hdecomp, hge2⟩ := tree_maxTransmission_pendant_decomp hT
    have hr_mem : r ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hru_ne, Finset.mem_univ r⟩
    have hsum_eq : ∑ _v ∈ (Finset.univ.erase u).erase r, 2 =
        ∑ v ∈ (Finset.univ.erase u).erase r, T.dist u v := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_erase_of_mem hr_mem,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    have hdist2 : ∀ v ∈ (Finset.univ.erase u).erase r, T.dist u v = 2 := fun v hv ↦
      ((Finset.sum_eq_sum_iff_of_le fun w hw ↦ hge2 w hw).mp hsum_eq v hv).symm
    have hr_univ : T.IsUniversal r := fun v hrv ↦ by
      by_cases hvu : v = u
      · exact hvu ▸ hur.symm
      · have hv_mem : v ∈ (Finset.univ.erase u).erase r :=
          Finset.mem_erase.mpr ⟨hrv.symm, Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩⟩
        have hdv := hdist2 v hv_mem
        obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
        have hplen : p.length = 2 := hp.trans hdv
        have hux : T.Adj u (p.getVert 1) := by
          simpa using p.adj_getVert_succ (i := 0) (by omega)
        have hxv : T.Adj (p.getVert 1) (p.getVert 2) :=
          p.adj_getVert_succ (i := 1) (by omega)
        have hx_eq : p.getVert 1 = r := huniq _ hux
        have hp2 : p.getVert 2 = v := hplen ▸ p.getVert_length
        rwa [hx_eq, hp2] at hxv
    exact ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three hr_univ hT.isAcyclic.cliqueFree_three⟩
  · rintro ⟨r, rfl⟩
    exact maxTransmission_starGraph r (by omega)

/-- Among finite trees on at least `3` vertices, `T.maxTransmission = 2 * Fintype.card V - 3` if
and only if `T` is isomorphic to `starGraph ⟨0, by omega⟩` on `Fin (Fintype.card V)`. -/
theorem IsTree.maxTransmission_eq_two_mul_card_sub_three_iff_iso_starGraph {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 3 ≤ Fintype.card V) :
    T.maxTransmission = 2 * Fintype.card V - 3 ↔
      Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) := by
  constructor
  · intro heq
    obtain ⟨r, rfl⟩ :=
      (IsTree.maxTransmission_eq_two_mul_card_sub_three_iff_exists_starGraph hT hV).mp heq
    let e₀ := Fintype.equivFin V
    let e : V ≃ Fin (Fintype.card V) := e₀.trans (Equiv.swap (e₀ r) ⟨0, by omega⟩)
    have her : e r = ⟨0, by omega⟩ := by simp [e]
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    simp only [starGraph_adj, ne_eq, ← her, e.injective.eq_iff]
  · rintro ⟨e⟩
    rw [e.maxTransmission_eq, maxTransmission_starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))
      (by simp only [Fintype.card_fin]; omega), Fintype.card_fin]

end TreeExtremalTransmissions

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete distance spectral radius witness on `⊤ : SimpleGraph (Fin 3)`:
`ρ_D(K₃) = 2`. -/
theorem distSpectralRadius_top_fin_three :
    distSpectralRadius (⊤ : SimpleGraph (Fin 3)) = 2 := by
  rw [distSpectralRadius_top, Fintype.card_fin]
  norm_num

/-- Equality witness for `distSpectralRadius G = G.maxTransmission` on `⊤ : SimpleGraph (Fin 3)`.
-/
theorem distSpectralRadius_eq_maxTransmission_top_fin_three :
    distSpectralRadius (⊤ : SimpleGraph (Fin 3)) = (⊤ : SimpleGraph (Fin 3)).maxTransmission :=
  (Connected.distSpectralRadius_eq_maxTransmission_iff (connected_top (V := Fin 3))).mpr
    isTransmissionRegular_top_fin_three

/-- Strict inequality witness for `distSpectralRadius G < G.maxTransmission` on `pathGraph 3`. -/
theorem distSpectralRadius_lt_maxTransmission_pathGraph_three :
    distSpectralRadius (pathGraph 3) < (pathGraph 3).maxTransmission :=
  (distSpectralRadius_le_maxTransmission (pathGraph 3)).lt_of_ne
    (mt (Connected.distSpectralRadius_eq_maxTransmission_iff (connected_pathGraph_add_one 2)).mp
      not_isTransmissionRegular_pathGraph_three)

/-- Concrete strict numerical bound witness on `pathGraph 3`: `ρ_D(P₃) < 3`. -/
theorem distSpectralRadius_pathGraph_three_lt_three :
    distSpectralRadius (pathGraph 3) < 3 := by
  have hlt := distSpectralRadius_lt_maxTransmission_pathGraph_three
  rw [maxTransmission_pathGraph] at hlt
  norm_num at hlt
  exact hlt

/-- Sharpness of `[Nontrivial V]` in `PaperLib.SimpleGraph.Connected.distSpectralRadius_pos`: on
`Fin 1`, `ρ_D(K₁) = 0`. -/
theorem not_distSpectralRadius_pos_fin_one :
    ¬ (0 : ℝ) < distSpectralRadius (⊥ : SimpleGraph (Fin 1)) := by
  simp

end Witnesses

end PaperLib.SimpleGraph
