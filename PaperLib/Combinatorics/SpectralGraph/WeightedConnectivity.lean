/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Optimization.Conic.Spectrahedron
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Weighted Graph Algebraic Connectivity and Semidefinite Characterization

This module develops the variational theory of the algebraic connectivity (Fiedler value) for
real symmetric matrices and finite undirected weighted graphs (`ElectricalNetwork.ResistorNetwork`),
together with concavity of affine matrix pencils and the exact linear matrix inequality (LMI)
characterization via the centering orthogonal projection `Matrix.centeringProj`:

1. **Matrix Fiedler value**: `Matrix.fiedlerValue` defined variationally as the infimum of
   `u ⬝ᵥ L.mulVec u` over unit mean-zero vectors `u : V → ℝ` (`∑ x, u x ^ 2 = 1`, `∑ x, u x = 0`),
   Rayleigh lower bounds, Fiedler eigenvector attainment, and `IsLeast` characterization for
   symmetric matrices annihilating `1`.
2. **Weighted graph algebraic connectivity**:
   `ElectricalNetwork.ResistorNetwork.algebraicConnectivity`, identification with
   `Matrix.fiedlerValue N.laplacianMatrix` and `SimpleGraph.algebraicConnectivity`, Fiedler's
   connectivity criterion (`0 < N.algebraicConnectivity ↔ N.Connected`), edge-weight monotonicity,
   and first-order Fiedler perturbation upper bounds under parallel weight addition and single-edge
   augmentation (`ElectricalNetwork.singleEdgeNetwork`).
3. **Concavity and semidefinite characterization**: concavity of `x ↦ Matrix.fiedlerValue
   (Matrix.lmiEval L₀ L x)` on convex sets, exact LMI equivalence
   `s • Matrix.centeringProj V ≤ L ↔ s ≤ Matrix.fiedlerValue L`, and dimensionality sharpness when
   `|V|⁻¹` is replaced by `J⁻¹` for `J > |V|`.

## Main declarations

- **Symmetric matrix Fiedler value**: `Matrix.fiedlerValue`, `Matrix.fiedlerValue_def`,
  `Matrix.fiedlerValue_of_subsingleton`, `Matrix.fiedlerValue_le_dotProduct`,
  `Matrix.fiedlerValue_mul_sum_sq_le`, `Matrix.exists_unit_eigenvector_fiedlerValue`,
  `Matrix.isLeast_fiedlerValue`, `Matrix.fiedlerValue_le_of_eigenvector`.
- **Weighted network algebraic connectivity and perturbation bounds**:
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_def`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_eq_fiedlerValue`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_eq_sInf_laplacianMatrix`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_of_subsingleton`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_nonneg`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_mul_sum_sq_le`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_mul_sum_sq_le_laplacianMatrix`,
  `ElectricalNetwork.ResistorNetwork.exists_unit_eigenvector_algebraicConnectivity`,
  `ElectricalNetwork.ResistorNetwork.isLeast_algebraicConnectivity`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_le_of_eigenvector`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_pos_iff_connected`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_mono`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_add_le`,
  `ElectricalNetwork.singleEdgeNetwork`, `ElectricalNetwork.singleEdgeNetwork_conductance`,
  `ElectricalNetwork.dirichletEnergy_singleEdgeNetwork`,
  `ElectricalNetwork.ResistorNetwork.algebraicConnectivity_add_singleEdge_le`,
  `SimpleGraph.resistorNetwork_algebraicConnectivity`.
- **Concavity and semidefinite characterization**: `Matrix.concaveOn_fiedlerValue`,
  `Matrix.concaveOn_fiedlerValue_lmiEval`, `Matrix.smul_centeringProj_le_iff_le_fiedlerValue`,
  `ElectricalNetwork.ResistorNetwork.smul_centeringProj_le_laplacianMatrix_iff`,
  `Matrix.not_smul_one_sub_inv_allOnes_le_of_lt`.

## References

* Mohammed Saif, Shahrokh Valaee, *Maximizing Connectivity of Uplink RIS-Assisted UAV Networks*,
  arXiv:2606.11523 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Matrix Fiedler Value and Spectral Attainment -/

namespace Matrix

section FiedlerValue

variable {V : Type*} [Fintype V]

/-- The Fiedler value (algebraic connectivity) $\lambda_2(L)$ of a real matrix `L`, defined
variationally as the infimum of `u ⬝ᵥ L.mulVec u` over unit mean-zero vectors `u : V → ℝ`. -/
@[expose]
noncomputable def fiedlerValue (L : Matrix V V ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
    r = u ⬝ᵥ L.mulVec u}

/-- Definitional unfolding of `Matrix.fiedlerValue`. -/
lemma fiedlerValue_def (L : Matrix V V ℝ) :
    fiedlerValue L =
      sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ L.mulVec u} := rfl

private lemma unit_meanZero_nonempty [Nontrivial V] :
    ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 := by
  classical
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  let c : ℝ := (Real.sqrt 2)⁻¹
  let u : V → ℝ := fun x ↦ (if x = v₀ then c else 0) - if x = v₁ then c else 0
  refine ⟨u, ?_, ?_⟩
  · have hterm : ∀ x : V, u x ^ 2 =
        (if x = v₀ then c ^ 2 else 0) + if x = v₁ then c ^ 2 else 0 := fun x ↦ by
      rcases eq_or_ne x v₀ with rfl | h0 <;> rcases eq_or_ne x v₁ with rfl | h1
      · exact False.elim (hne rfl)
      · simp [u, h1]
      · simp [u, h0]
      · simp [u, h0, h1]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hc2 : c ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  · simp only [u, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      sub_self]

private lemma rayleighSet_bddBelow (L : Matrix V V ℝ) :
    BddBelow {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = u ⬝ᵥ L.mulVec u} := by
  refine ⟨-(∑ i : V, ∑ j : V, |L i j|), ?_⟩
  rintro r ⟨u, hu1, _, rfl⟩
  have hu_le : ∀ x : V, |u x| ≤ 1 := fun x ↦ by
    have hle := Finset.single_le_sum (fun y _ ↦ sq_nonneg (u y)) (Finset.mem_univ x)
    rw [hu1] at hle
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) (by norm_num))
  have hterm : ∀ i j : V, -|L i j| ≤ u i * (L i j * u j) := fun i j ↦ by
    have habs : |u i * (L i j * u j)| ≤ |L i j| := by
      rw [abs_mul, abs_mul]
      calc |u i| * (|L i j| * |u j|)
            ≤ 1 * (|L i j| * 1) :=
              mul_le_mul (hu_le i) (mul_le_mul_of_nonneg_left (hu_le j) (abs_nonneg _))
                (by positivity) (by norm_num)
        _ = |L i j| := by ring
    exact neg_le_of_abs_le habs
  simp only [dotProduct, Matrix.mulVec, ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j

/-- On any subsingleton vertex set, `Matrix.fiedlerValue` equals `0`. -/
theorem fiedlerValue_of_subsingleton [Subsingleton V] (L : Matrix V V ℝ) :
    fiedlerValue L = 0 := by
  rw [fiedlerValue_def]
  suffices h : {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = u ⬝ᵥ L.mulVec u} = ∅ by
    rw [h, Real.sInf_empty]
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u hu1 hu0 _
  by_cases hne : Nonempty V
  · obtain ⟨x₀⟩ := hne
    have huniq : Finset.univ = ({x₀} : Finset V) := by
      ext x; simp [Subsingleton.elim x x₀]
    rw [huniq, Finset.sum_singleton] at hu0 hu1
    rw [hu0] at hu1
    norm_num at hu1
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp at hu1

/-- For any unit mean-zero vector `u`, `Matrix.fiedlerValue L ≤ u ⬝ᵥ L.mulVec u`. -/
theorem fiedlerValue_le_dotProduct (L : Matrix V V ℝ) {u : V → ℝ}
    (hu1 : (∑ x : V, u x ^ 2) = 1) (hu0 : (∑ x : V, u x) = 0) :
    fiedlerValue L ≤ u ⬝ᵥ L.mulVec u :=
  csInf_le (rayleighSet_bddBelow L) ⟨u, hu1, hu0, rfl⟩

/-- Variational Rayleigh lower bound for `Matrix.fiedlerValue`: for any mean-zero vector
`u : V → ℝ` (`∑ x, u x = 0`), `Matrix.fiedlerValue L * ∑ x, u x ^ 2 ≤ u ⬝ᵥ L.mulVec u`. -/
theorem fiedlerValue_mul_sum_sq_le (L : Matrix V V ℝ) {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    fiedlerValue L * ∑ x : V, u x ^ 2 ≤ u ⬝ᵥ L.mulVec u := by
  set s : ℝ := ∑ x : V, u x ^ 2
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hs0 : s = 0
  · have hu_zero : ∀ x : V, u x = 0 := fun x ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hs0 x (Finset.mem_univ x))
    have hu_fun : u = 0 := funext hu_zero
    simp [hs0, hu_fun]
  · set c : ℝ := (Real.sqrt s)⁻¹
    let v : V → ℝ := fun x ↦ c * u x
    have hc2 : c ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs_nn]
    have hv1 : ∑ x : V, v x ^ 2 = 1 := by
      calc ∑ x : V, (c * u x) ^ 2
          = c ^ 2 * ∑ x : V, u x ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
        _ = s⁻¹ * s := by rw [hc2]
        _ = 1 := inv_mul_cancel₀ hs0
    have hv0 : ∑ x : V, v x = 0 := by
      calc ∑ x : V, c * u x
          = c * ∑ x : V, u x := (Finset.mul_sum Finset.univ u c).symm
        _ = 0 := by rw [hu, mul_zero]
    have hv_quad : v ⬝ᵥ L.mulVec v = s⁻¹ * (u ⬝ᵥ L.mulVec u) := by
      simp only [dotProduct, Matrix.mulVec, v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      calc (c * u i) * (L i j * (c * u j))
          = c ^ 2 * (u i * (L i j * u j)) := by ring
        _ = s⁻¹ * (u i * (L i j * u j)) := by rw [hc2]
    have hle := fiedlerValue_le_dotProduct L hv1 hv0
    rw [hv_quad] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hs_nn
    rwa [mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one] at hmul

private lemma inner_euclideanSpace_eq_dotProduct (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫_ℝ = (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp y) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_euclideanSpace_eq_sum_sq (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ v : V, (WithLp.ofLp x v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- On any nontrivial finite vertex set, for every symmetric matrix `L` with `L.mulVec 1 = 0`,
`Matrix.fiedlerValue L` is attained by a unit mean-zero eigenvector of `L`. -/
theorem exists_unit_eigenvector_fiedlerValue [Nontrivial V] {L : Matrix V V ℝ}
    (hL : L.IsSymm) (hL1 : L.mulVec (1 : V → ℝ) = 0) :
    ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      L.mulVec u = fiedlerValue L • u := by
  classical
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W ↔ ∑ x : V, WithLp.ofLp v x = 0 := by
    intro v
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_euclideanSpace_eq_dotProduct,
      dotProduct]
    simp [ones]
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin L
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hL)
  have hT_ones : T ones = 0 := by
    apply PiLp.ext
    intro x
    have hrow := congr_fun hL1 x
    simpa [T, Matrix.toLpLin_apply, ones, Pi.one_def] using hrow
  have hW_inv : ∀ v ∈ W, T v ∈ W := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hT_symm v ones, hT_ones, inner_zero_right]
  let TW : W →ₗ[ℝ] W := T.restrict hW_inv
  have hTW_symm : TW.IsSymmetric := hT_symm.restrict_invariant hW_inv
  set m : ℕ := Module.finrank ℝ W
  have hm_pos : 0 < m := by
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne V
    let w₀ : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (fun x : V ↦ (if x = x₀ then (1 : ℝ) else 0) - if x = x₁ then 1 else 0)
    have hw₀_mem : w₀ ∈ W := (hmem_W w₀).mpr (by simp [w₀, Finset.sum_sub_distrib])
    have hw₀_ne : (⟨w₀, hw₀_mem⟩ : W) ≠ 0 := by
      intro h0
      have hx₀ := congr_fun (congrArg WithLp.ofLp (congrArg Subtype.val h0)) x₀
      simp [w₀, hne] at hx₀
    have : Nontrivial W := ⟨⟨⟨w₀, hw₀_mem⟩, 0, hw₀_ne⟩⟩
    exact Module.finrank_pos
  let bW : OrthonormalBasis (Fin m) ℝ W := hTW_symm.eigenvectorBasis rfl
  let lamW : Fin m → ℝ := hTW_symm.eigenvalues rfl
  let kmin : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  have hmin : ∀ i : Fin m, lamW kmin ≤ lamW i := fun i ↦
    hTW_symm.eigenvalues_antitone rfl (by simp only [kmin, Fin.le_def]; omega)
  let u₀ : V → ℝ := WithLp.ofLp (bW kmin : EuclideanSpace ℝ V)
  have hu₀_sq : ∑ x : V, u₀ x ^ 2 = 1 := by
    rw [← norm_sq_euclideanSpace_eq_sum_sq (bW kmin : EuclideanSpace ℝ V)]
    change ‖(bW kmin : W)‖ ^ 2 = 1
    rw [bW.orthonormal.1 kmin, one_pow]
  have hu₀_sum : ∑ x : V, u₀ x = 0 := (hmem_W (bW kmin : EuclideanSpace ℝ V)).mp (bW kmin).property
  have hu₀_eig : L.mulVec u₀ = lamW kmin • u₀ := by
    have h1 : TW (bW kmin) = lamW kmin • bW kmin := hTW_symm.apply_eigenvectorBasis rfl kmin
    have h2 : T (bW kmin : EuclideanSpace ℝ V) =
        lamW kmin • (bW kmin : EuclideanSpace ℝ V) := congrArg Subtype.val h1
    have h3 : L.mulVec u₀ = WithLp.ofLp (T (bW kmin : EuclideanSpace ℝ V)) := rfl
    rw [h3, h2]
    rfl
  have hle : fiedlerValue L ≤ lamW kmin := by
    have hdot : u₀ ⬝ᵥ L.mulVec u₀ = lamW kmin := by
      rw [hu₀_eig, dotProduct_smul, smul_eq_mul]
      have h1 : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
      rw [h1, mul_one]
    exact hdot ▸ fiedlerValue_le_dotProduct L hu₀_sq hu₀_sum
  have hge : lamW kmin ≤ fiedlerValue L := by
    rw [fiedlerValue_def]
    refine le_csInf ⟨lamW kmin, u₀, hu₀_sq, hu₀_sum, ?_⟩ ?_
    · rw [hu₀_eig, dotProduct_smul, smul_eq_mul]
      have h1 : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
      rw [h1, mul_one]
    · rintro r ⟨u, hu1, hu0, rfl⟩
      let v : EuclideanSpace ℝ V := WithLp.toLp 2 u
      have hv_mem : v ∈ W := (hmem_W v).mpr hu0
      let w : W := ⟨v, hv_mem⟩
      have hw_norm : ∑ i : Fin m, ⟪bW i, w⟫_ℝ ^ 2 = 1 := by
        have hparseval := bW.sum_sq_norm_inner_right w
        simp only [Real.norm_eq_abs, sq_abs] at hparseval
        rw [hparseval]
        change ‖v‖ ^ 2 = 1
        rw [norm_sq_euclideanSpace_eq_sum_sq]
        exact hu1
      have hw_quad : u ⬝ᵥ (L *ᵥ u) = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
        have hrepr : w = ∑ i : Fin m, ⟪bW i, w⟫_ℝ • bW i := (bW.sum_repr' w).symm
        have hTWw : TW w = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i := by
          conv_lhs => rw [hrepr]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have heig_i : TW (bW i) = lamW i • bW i := hTW_symm.apply_eigenvectorBasis rfl i
          rw [map_smul, heig_i, smul_smul, mul_comm]
        calc u ⬝ᵥ (L *ᵥ u)
            = ⟪v, T v⟫_ℝ := (inner_euclideanSpace_eq_dotProduct v (T v)).symm
          _ = ⟪w, TW w⟫_ℝ := rfl
          _ = ⟪w, ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i⟫_ℝ := by rw [hTWw]
          _ = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) * ⟪w, bW i⟫_ℝ := by
              rw [inner_sum]
              exact Finset.sum_congr rfl fun i _ ↦
                inner_smul_right w (bW i) (⟪bW i, w⟫_ℝ * lamW i)
          _ = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm w (bW i)]
              ring
      rw [hw_quad]
      calc lamW kmin
          = lamW kmin * ∑ i : Fin m, ⟪bW i, w⟫_ℝ ^ 2 := by rw [hw_norm, mul_one]
        _ = ∑ i : Fin m, lamW kmin * ⟪bW i, w⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  have heq : fiedlerValue L = lamW kmin := le_antisymm hle hge
  exact ⟨u₀, hu₀_sq, hu₀_sum, heq.symm ▸ hu₀_eig⟩

/-- On any nontrivial finite vertex set, for every symmetric matrix `L` with `L.mulVec 1 = 0`,
`Matrix.fiedlerValue L` is the least element of the variational Rayleigh-quotient set. -/
theorem isLeast_fiedlerValue [Nontrivial V] {L : Matrix V V ℝ}
    (hL : L.IsSymm) (hL1 : L.mulVec (1 : V → ℝ) = 0) :
    IsLeast {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = u ⬝ᵥ L.mulVec u} (fiedlerValue L) := by
  obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_fiedlerValue hL hL1
  refine ⟨⟨u, hu1, hu0, ?_⟩, fun r ⟨v, hv1, hv0, hr⟩ ↦ hr ▸ fiedlerValue_le_dotProduct L hv1 hv0⟩
  rw [heig, dotProduct_smul, smul_eq_mul]
  have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
  rw [hdot, mul_one]

/-- Any nonzero mean-zero eigenvector of `L` provides an upper bound on `Matrix.fiedlerValue L`. -/
theorem fiedlerValue_le_of_eigenvector (L : Matrix V V ℝ) {u : V → ℝ} {μ : ℝ}
    (hu_ne : u ≠ 0) (hu_sum : ∑ x : V, u x = 0) (heig : L.mulVec u = μ • u) :
    fiedlerValue L ≤ μ := by
  have hsq_pos : 0 < ∑ x : V, u x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
  have hle := fiedlerValue_mul_sum_sq_le L hu_sum
  have hdot : u ⬝ᵥ L.mulVec u = μ * ∑ x : V, u x ^ 2 := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, sq]
  rw [hdot] at hle
  exact le_of_mul_le_mul_right hle hsq_pos

end FiedlerValue

end Matrix

/-! ### 2. Weighted Graph Algebraic Connectivity and Perturbation Bounds -/

namespace ElectricalNetwork

section WeightedConnectivity

variable {V : Type*}

/-- Undirected weighted graph on `V` having a single undirected edge between distinct vertices
`u` and `v` of nonnegative weight `w` (and zero weight if `u = v`). -/
@[expose]
def singleEdgeNetwork (V : Type*) [DecidableEq V] (u v : V) (w : ℝ) (hw : 0 ≤ w) :
    ResistorNetwork V where
  conductance x y :=
    if u = v then 0 else if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then w else 0
  conductance_nonneg x y := by
    split_ifs
    · exact le_rfl
    · exact hw
    · exact le_rfl
  conductance_symm x y := by
    have hiff : ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ↔ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by
      tauto
    simp only [hiff]
  conductance_self x := by
    split_ifs with h1 h2
    · rfl
    · exfalso; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h1 rfl
    · rfl

/-- Pointwise edge conductance of `ElectricalNetwork.singleEdgeNetwork`. -/
@[simp, grind =]
theorem singleEdgeNetwork_conductance [DecidableEq V] (u v : V) (w : ℝ) (hw : 0 ≤ w)
    (x y : V) :
    (singleEdgeNetwork V u v w hw).conductance x y =
      if u = v then 0 else if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then w else 0 := rfl

/-- Dirichlet energy of `ElectricalNetwork.singleEdgeNetwork V u v w hw` for distinct vertices
`u ≠ v`. -/
theorem dirichletEnergy_singleEdgeNetwork [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    (w : ℝ) (hw : 0 ≤ w) (x : V → ℝ) :
    (singleEdgeNetwork V u v w hw).dirichletEnergy x = w * (x u - x v) ^ 2 := by
  rw [ResistorNetwork.dirichletEnergy_eq_half_sum_sq]
  have hinner : ∀ a : V,
      (∑ b : V, (singleEdgeNetwork V u v w hw).conductance a b * (x a - x b) ^ 2) =
        (if a = u then w * (x u - x v) ^ 2 else 0) +
          if a = v then w * (x u - x v) ^ 2 else 0 := fun a ↦ by
    rcases eq_or_ne a u with rfl | hau <;> rcases eq_or_ne a v with rfl | hav
    · exact absurd rfl huv
    · have hrow : (∑ b : V, (singleEdgeNetwork V a v w hw).conductance a b * (x a - x b) ^ 2) =
          w * (x a - x v) ^ 2 := by
        rw [Finset.sum_eq_single v]
        · simp [huv]
        · intro b _ hbv
          simp [huv, hbv]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ v))
      rw [hrow]
      simp [huv]
    · have hrow : (∑ b : V, (singleEdgeNetwork V u a w hw).conductance a b * (x a - x b) ^ 2) =
          w * (x a - x u) ^ 2 := by
        rw [Finset.sum_eq_single u]
        · simp [huv]
        · intro b _ hbu
          simp [huv, huv.symm, hbu]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ u))
      rw [hrow]
      simp only [ite_true, huv.symm, ite_false, zero_add]
      ring
    · have hrow : (∑ b : V, (singleEdgeNetwork V u v w hw).conductance a b * (x a - x b) ^ 2) =
          0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [huv, hau, hav]
      rw [hrow]
      simp [hau, hav]
  simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

namespace ResistorNetwork

variable [Fintype V]

/-- The algebraic connectivity (Fiedler value) $a(N)$ of a finite undirected weighted graph `N`,
defined variationally as the infimum of
$\frac{1}{2} \sum_{x, y} N.\mathrm{conductance}(x, y) (u(x) - u(y))^2$ over all unit mean-zero
vectors `u : V → ℝ` (`∑ x, u x ^ 2 = 1` and `∑ x, u x = 0`). -/
@[expose]
noncomputable def algebraicConnectivity (N : ResistorNetwork V) : ℝ :=
  sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
    r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (u x - u y) ^ 2}

/-- Definitional unfolding of `ElectricalNetwork.ResistorNetwork.algebraicConnectivity`. -/
lemma algebraicConnectivity_def (N : ResistorNetwork V) :
    N.algebraicConnectivity =
      sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (u x - u y) ^ 2} := rfl

/-- Identification of `N.algebraicConnectivity` with `Matrix.fiedlerValue N.laplacianMatrix`. -/
theorem algebraicConnectivity_eq_fiedlerValue [DecidableEq V] (N : ResistorNetwork V) :
    N.algebraicConnectivity = Matrix.fiedlerValue N.laplacianMatrix := by
  rw [algebraicConnectivity_def, Matrix.fiedlerValue_def]
  congr 1
  ext r
  simp_rw [N.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq]

/-- Variational characterization of `N.algebraicConnectivity` in terms of `N.laplacianMatrix`. -/
theorem algebraicConnectivity_eq_sInf_laplacianMatrix [DecidableEq V] (N : ResistorNetwork V) :
    N.algebraicConnectivity =
      sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ N.laplacianMatrix.mulVec u} :=
  N.algebraicConnectivity_eq_fiedlerValue

/-- On any subsingleton vertex set, `N.algebraicConnectivity` equals `0`. -/
theorem algebraicConnectivity_of_subsingleton [Subsingleton V] (N : ResistorNetwork V) :
    N.algebraicConnectivity = 0 := by
  classical
  rw [N.algebraicConnectivity_eq_fiedlerValue]
  exact Matrix.fiedlerValue_of_subsingleton N.laplacianMatrix

/-- `N.algebraicConnectivity` is always nonnegative. -/
theorem algebraicConnectivity_nonneg (N : ResistorNetwork V) : 0 ≤ N.algebraicConnectivity := by
  rw [algebraicConnectivity_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨u, _, _, rfl⟩
  exact mul_nonneg (by norm_num) <| Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (N.conductance_nonneg x y) (sq_nonneg _)

/-- Variational Rayleigh lower bound (edge-difference form): for every mean-zero vector
`u : V → ℝ`, `N.algebraicConnectivity * ∑ x, u x ^ 2 ≤ N.dirichletEnergy u`. -/
theorem algebraicConnectivity_mul_sum_sq_le (N : ResistorNetwork V) {u : V → ℝ}
    (hu : ∑ x : V, u x = 0) :
    N.algebraicConnectivity * ∑ x : V, u x ^ 2 ≤
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (u x - u y) ^ 2 := by
  classical
  rw [N.algebraicConnectivity_eq_fiedlerValue, ← N.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq]
  exact Matrix.fiedlerValue_mul_sum_sq_le N.laplacianMatrix hu

/-- Variational Rayleigh lower bound (Laplacian quadratic-form version): for every mean-zero vector
`u : V → ℝ`, `N.algebraicConnectivity * ∑ x, u x ^ 2 ≤ u ⬝ᵥ N.laplacianMatrix.mulVec u`. -/
theorem algebraicConnectivity_mul_sum_sq_le_laplacianMatrix [DecidableEq V] (N : ResistorNetwork V)
    {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    N.algebraicConnectivity * ∑ x : V, u x ^ 2 ≤ u ⬝ᵥ N.laplacianMatrix.mulVec u := by
  rw [N.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq]
  exact N.algebraicConnectivity_mul_sum_sq_le hu

/-- On any nontrivial finite vertex set, `N.algebraicConnectivity` is attained by a unit mean-zero
eigenvector of `N.laplacianMatrix`. -/
theorem exists_unit_eigenvector_algebraicConnectivity [Nontrivial V] [DecidableEq V]
    (N : ResistorNetwork V) :
    ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      N.laplacianMatrix.mulVec u = N.algebraicConnectivity • u := by
  rw [N.algebraicConnectivity_eq_fiedlerValue]
  exact Matrix.exists_unit_eigenvector_fiedlerValue N.laplacianMatrix_transpose
    (N.laplacianMatrix_mulVec_const 1)

/-- On any nontrivial finite vertex set, `N.algebraicConnectivity` is the least element of the
variational Rayleigh-quotient set. -/
theorem isLeast_algebraicConnectivity [Nontrivial V] (N : ResistorNetwork V) :
    IsLeast {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (u x - u y) ^ 2}
      N.algebraicConnectivity := by
  classical
  have hL := Matrix.isLeast_fiedlerValue N.laplacianMatrix_transpose
    (N.laplacianMatrix_mulVec_const 1)
  rw [← N.algebraicConnectivity_eq_fiedlerValue] at hL
  convert hL using 2
  ext r
  simp_rw [N.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq]

/-- Any nonzero mean-zero eigenvector of `N.laplacianMatrix` provides an upper bound on
`N.algebraicConnectivity`. -/
theorem algebraicConnectivity_le_of_eigenvector [DecidableEq V] (N : ResistorNetwork V)
    {u : V → ℝ} {μ : ℝ} (hu_ne : u ≠ 0) (hu_sum : ∑ x : V, u x = 0)
    (heig : N.laplacianMatrix.mulVec u = μ • u) :
    N.algebraicConnectivity ≤ μ := by
  rw [N.algebraicConnectivity_eq_fiedlerValue]
  exact Matrix.fiedlerValue_le_of_eigenvector N.laplacianMatrix hu_ne hu_sum heig

/-- Fiedler's connectivity criterion for weighted graphs: on any nontrivial finite vertex set,
`0 < N.algebraicConnectivity` if and only if `N` is connected. -/
theorem algebraicConnectivity_pos_iff_connected [Nontrivial V] (N : ResistorNetwork V) :
    0 < N.algebraicConnectivity ↔ N.Connected := by
  classical
  constructor
  · intro hpos
    by_contra hnc
    obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
    have hnotall : ¬ ∀ y : V, N.supportGraph.Reachable x₀ y := fun hall ↦
      hnc (SimpleGraph.Connected.mk fun x y ↦ (hall x).symm.trans (hall y))
    push Not at hnotall
    obtain ⟨y₀, hy₀⟩ := hnotall
    let s : Finset V := Finset.univ.filter fun x ↦ N.supportGraph.Reachable x₀ x
    have hx₀_mem : x₀ ∈ s := by simp [s]
    have hy₀_nmem : y₀ ∉ s := by simp [s, hy₀]
    set a : ℝ := (s.card : ℝ)
    set b : ℝ := ((Finset.univ \ s).card : ℝ)
    have hb_pos : 0 < b := Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨y₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₀, hy₀_nmem⟩⟩)
    let u : V → ℝ := fun x ↦ if x ∈ s then b else -a
    have hu0 : ∑ x : V, u x = 0 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ s) (f := u)]
      have h1 : ∑ x ∈ s, u x = a * b := by
        calc ∑ x ∈ s, u x
            = ∑ _x ∈ s, b := Finset.sum_congr rfl fun x hx ↦ by simp [u, hx]
          _ = a * b := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ x ∈ Finset.univ \ s, u x = -(b * a) := by
        calc ∑ x ∈ Finset.univ \ s, u x
            = ∑ _x ∈ Finset.univ \ s, (-a) :=
              Finset.sum_congr rfl fun x hx ↦ by simp [u, (Finset.mem_sdiff.mp hx).2]
          _ = -(b * a) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1, h2]; ring
    have hu_sq_pos : 0 < ∑ x : V, u x ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, by
        simp [u, hx₀_mem, sq_pos_of_pos hb_pos]⟩
    have hray0 :
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (u x - u y) ^ 2 = 0 := by
      have hterm : ∀ x y : V, N.conductance x y * (u x - u y) ^ 2 = 0 := fun x y ↦ by
        rcases eq_or_lt_of_le (N.conductance_nonneg x y) with hc0 | hcpos
        · rw [← hc0, zero_mul]
        · have hiff : x ∈ s ↔ y ∈ s := by
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
            have hadj : N.supportGraph.Adj x y := hcpos
            exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
          simp [u, hiff]
      rw [Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ hterm x y, mul_zero]
    have hle := N.algebraicConnectivity_mul_sum_sq_le hu0
    rw [hray0] at hle
    linarith [mul_pos hpos hu_sq_pos]
  · intro hconn
    by_contra hnp
    have hzero : N.algebraicConnectivity = 0 :=
      le_antisymm (not_lt.mp hnp) N.algebraicConnectivity_nonneg
    obtain ⟨u, hu1, hu0, heig⟩ := N.exists_unit_eigenvector_algebraicConnectivity
    rw [hzero, zero_smul] at heig
    have hconst := (N.laplacianMatrix_mulVec_eq_zero_iff u).mp heig
    obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
    have hall : ∀ x : V, u x = u x₀ := fun x ↦ hconst x x₀ (hconn.preconnected x x₀)
    have hsum : (Fintype.card V : ℝ) * u x₀ = 0 := by simpa [hall] using hu0
    have hux₀ : u x₀ = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hu_zero : ∀ x : V, u x = 0 := fun x ↦ (hall x).trans hux₀
    simp [hu_zero] at hu1

/-- Edge-weight monotonicity of `N.algebraicConnectivity`: increasing conductances can only
increase algebraic connectivity. -/
theorem algebraicConnectivity_mono {N₁ N₂ : ResistorNetwork V}
    (hle : ∀ x y, N₁.conductance x y ≤ N₂.conductance x y) :
    N₁.algebraicConnectivity ≤ N₂.algebraicConnectivity := by
  classical
  by_cases hsub : Subsingleton V
  · rw [N₁.algebraicConnectivity_of_subsingleton, N₂.algebraicConnectivity_of_subsingleton]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨u, hu1, hu0, heig⟩ := N₂.exists_unit_eigenvector_algebraicConnectivity
    have h1 := N₁.algebraicConnectivity_mul_sum_sq_le_laplacianMatrix hu0
    rw [hu1, mul_one] at h1
    have h2 : N₂.algebraicConnectivity = u ⬝ᵥ N₂.laplacianMatrix.mulVec u := by
      rw [heig, dotProduct_smul, smul_eq_mul]
      have hdot : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu1
      rw [hdot, mul_one]
    rw [h2]
    exact h1.trans (dotProduct_laplacianMatrix_le_of_le hle u)

/-- First-order Fiedler perturbation upper bound for parallel weight addition `N₁.add N₂`: for any
unit mean-zero Fiedler eigenvector `v` of `N₁`,
`(N₁.add N₂).algebraicConnectivity ≤ N₁.algebraicConnectivity + N₂.dirichletEnergy v`. -/
theorem algebraicConnectivity_add_le (N₁ N₂ : ResistorNetwork V) {v : V → ℝ}
    (hv1 : (∑ x : V, v x ^ 2) = 1) (hv0 : (∑ x : V, v x) = 0)
    (hray : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N₁.conductance x y * (v x - v y) ^ 2 =
      N₁.algebraicConnectivity) :
    (N₁.add N₂).algebraicConnectivity ≤
      N₁.algebraicConnectivity +
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N₂.conductance x y * (v x - v y) ^ 2 := by
  classical
  rw [(N₁.add N₂).algebraicConnectivity_eq_fiedlerValue, laplacianMatrix_add]
  have hle := Matrix.fiedlerValue_le_dotProduct (N₁.laplacianMatrix + N₂.laplacianMatrix) hv1 hv0
  rw [Matrix.add_mulVec, dotProduct_add, N₁.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq,
    N₂.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq, hray] at hle
  exact hle

/-- First-order Fiedler perturbation upper bound for adding a single undirected edge `(u, w)`
(`u ≠ w`) of weight `w₀ ≥ 0` to `N`: `(N.add (singleEdgeNetwork V u w w₀ hw₀)).algebraicConnectivity
≤ N.algebraicConnectivity + w₀ * (v u - v w) ^ 2`. -/
theorem algebraicConnectivity_add_singleEdge_le [DecidableEq V]
    (N : ResistorNetwork V) {u w : V} (huw : u ≠ w) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) {v : V → ℝ}
    (hv1 : (∑ x : V, v x ^ 2) = 1) (hv0 : (∑ x : V, v x) = 0)
    (hray : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, N.conductance x y * (v x - v y) ^ 2 =
      N.algebraicConnectivity) :
    (N.add (singleEdgeNetwork V u w w₀ hw₀)).algebraicConnectivity ≤
      N.algebraicConnectivity + w₀ * (v u - v w) ^ 2 := by
  have h := N.algebraicConnectivity_add_le (singleEdgeNetwork V u w w₀ hw₀) hv1 hv0 hray
  rwa [← ResistorNetwork.dirichletEnergy_eq_half_sum_sq,
    dirichletEnergy_singleEdgeNetwork huw w₀ hw₀ v] at h

end ResistorNetwork

end WeightedConnectivity

end ElectricalNetwork

namespace SimpleGraph

open ElectricalNetwork

/-- Unit-resistance network algebraic connectivity `(G.resistorNetwork 1).algebraicConnectivity`
equals `G.algebraicConnectivity`. -/
theorem resistorNetwork_algebraicConnectivity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.resistorNetwork 1).algebraicConnectivity = G.algebraicConnectivity := by
  classical
  rw [ResistorNetwork.algebraicConnectivity_def, SimpleGraph.algebraicConnectivity_def]
  congr 1
  ext r
  have hsum : ∀ u : V → ℝ,
      (∑ x : V, ∑ y : V, (G.resistorNetwork 1).conductance x y * (u x - u y) ^ 2) =
        ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := fun u ↦ by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : G.Adj x y
    · simp [hadj]
    · simp [hadj]
  simp_rw [hsum]

end SimpleGraph

/-! ### 3. Concavity and Semidefinite Characterization of the Fiedler Value -/

namespace Matrix

section ConcavityAndSdp

variable {V : Type*} [Fintype V]

/-- On any nontrivial finite vertex set, `Matrix.fiedlerValue` is concave on every convex set
of real square matrices. -/
theorem concaveOn_fiedlerValue [Nontrivial V] {S : Set (Matrix V V ℝ)} (hS : Convex ℝ S) :
    ConcaveOn ℝ S (fiedlerValue (V := V)) := by
  refine ⟨hS, fun L₁ _ L₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨u₀, hu₀1, hu₀0⟩ := unit_meanZero_nonempty (V := V)
  have hne :
      {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ (a • L₁ + b • L₂).mulVec u}.Nonempty :=
    ⟨u₀ ⬝ᵥ (a • L₁ + b • L₂).mulVec u₀, u₀, hu₀1, hu₀0, rfl⟩
  rw [fiedlerValue_def (a • L₁ + b • L₂)]
  refine le_csInf hne ?_
  rintro r ⟨u, hu1, hu0, rfl⟩
  have h1 : fiedlerValue L₁ ≤ u ⬝ᵥ L₁.mulVec u := fiedlerValue_le_dotProduct L₁ hu1 hu0
  have h2 : fiedlerValue L₂ ≤ u ⬝ᵥ L₂.mulVec u := fiedlerValue_le_dotProduct L₂ hu1 hu0
  have hlin : u ⬝ᵥ (a • L₁ + b • L₂).mulVec u =
      a * (u ⬝ᵥ L₁.mulVec u) + b * (u ⬝ᵥ L₂.mulVec u) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Concavity of the Fiedler value composed with an affine linear matrix pencil
`x ↦ Matrix.lmiEval L₀ L x` on any convex set `C : Set (ι → ℝ)`. -/
theorem concaveOn_fiedlerValue_lmiEval [Nontrivial V] {ι : Type*} [Fintype ι]
    (L₀ : Matrix V V ℝ) (L : ι → Matrix V V ℝ) {C : Set (ι → ℝ)} (hC : Convex ℝ C) :
    ConcaveOn ℝ C (fun x ↦ fiedlerValue (lmiEval L₀ L x)) := by
  refine ⟨hC, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [lmiEval_affine_combo hab]
  exact (concaveOn_fiedlerValue (V := V) convex_univ).2 trivial trivial ha hb hab

/-- **Exact semidefinite (LMI) characterization of the Fiedler value**: for any symmetric matrix
`L` annihilating the all-ones vector (`L.mulVec 1 = 0`),
`s • Matrix.centeringProj V ≤ L ↔ s ≤ Matrix.fiedlerValue L`. -/
theorem smul_centeringProj_le_iff_le_fiedlerValue [DecidableEq V] [Nontrivial V]
    {L : Matrix V V ℝ} (hL : L.IsSymm) (hL1 : L.mulVec (1 : V → ℝ) = 0) (s : ℝ) :
    s • centeringProj V ≤ L ↔ s ≤ fiedlerValue L := by
  have hsym_diff : (L - s • centeringProj V).IsSymm :=
    hL.sub ((isSymm_centeringProj V).smul s)
  have hquad_eq : ∀ y : V → ℝ,
      let u := centeringProj V *ᵥ y
      y ⬝ᵥ (L - s • centeringProj V).mulVec y = u ⬝ᵥ L.mulVec u - s * ∑ v : V, u v ^ 2 := by
    intro y u
    set c : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ v : V, y v
    have hy_decomp : y = u + fun _ ↦ c := funext fun v ↦ by
      simp [u, centeringProj_mulVec_apply, c]
    have hu_sum : ∑ v : V, u v = 0 := sum_centeringProj_mulVec V y
    have hMc : centeringProj V *ᵥ (fun _ : V ↦ c) = 0 := by
      have hc_eq : (fun _ : V ↦ c) = c • (1 : V → ℝ) := funext fun _ ↦ by simp
      rw [hc_eq, Matrix.mulVec_smul, centeringProj_mulVec_one, smul_zero]
    have hMu : centeringProj V *ᵥ u = u := centeringProj_mulVec_eq_self_of_sum_eq_zero V hu_sum
    have hMy : centeringProj V *ᵥ y = u := by
      rw [hy_decomp, Matrix.mulVec_add, hMu, hMc, add_zero]
    have hLc : L.mulVec (fun _ : V ↦ c) = 0 := by
      have hc_eq : (fun _ : V ↦ c) = c • (1 : V → ℝ) := funext fun _ ↦ by simp
      rw [hc_eq, Matrix.mulVec_smul, hL1, smul_zero]
    have hLy : L.mulVec y = L.mulVec u := by
      rw [hy_decomp, Matrix.mulVec_add, hLc, add_zero]
    have hc_dot_u : (fun _ : V ↦ c) ⬝ᵥ u = 0 := by
      simp [dotProduct, ← Finset.mul_sum, hu_sum]
    have hc_dot_Lu : (fun _ : V ↦ c) ⬝ᵥ L.mulVec u = 0 := by
      rw [dotProduct_mulVec, ← hL.eq, vecMul_transpose, hLc, zero_dotProduct]
    have hyMy : y ⬝ᵥ (centeringProj V *ᵥ y) = ∑ v : V, u v ^ 2 := by
      rw [hMy, hy_decomp, add_dotProduct, hc_dot_u, add_zero]
      simp [dotProduct, sq]
    have hyLy : y ⬝ᵥ L.mulVec y = u ⬝ᵥ L.mulVec u := by
      rw [hLy, hy_decomp, add_dotProduct, hc_dot_Lu, add_zero]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hyLy, hyMy]
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpsd⟩
    obtain ⟨u₀, hu₀1, hu₀0⟩ := unit_meanZero_nonempty (V := V)
    rw [fiedlerValue_def]
    refine le_csInf ⟨u₀ ⬝ᵥ L.mulVec u₀, u₀, hu₀1, hu₀0, rfl⟩ ?_
    rintro r ⟨u, hu1, hu0, rfl⟩
    have hq := hpsd u
    simp only [star_trivial] at hq
    rw [hquad_eq u] at hq
    have hMu : centeringProj V *ᵥ u = u := centeringProj_mulVec_eq_self_of_sum_eq_zero V hu0
    rw [hMu, hu1, mul_one] at hq
    linarith
  · intro hs
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsym_diff, fun y ↦ ?_⟩
    simp only [star_trivial, hquad_eq y]
    set u := centeringProj V *ᵥ y
    have hu_sum : ∑ v : V, u v = 0 := sum_centeringProj_mulVec V y
    have hray := fiedlerValue_mul_sum_sq_le L hu_sum
    have hmul := mul_le_mul_of_nonneg_right hs
      (Finset.sum_nonneg (s := Finset.univ) fun v _ ↦ sq_nonneg (u v))
    linarith

/-- **Dimensionality sharpness of the SDP centering denominator**: for any matrix `L` annihilating
`1` (`L.mulVec 1 = 0`), any scalar `J_card > |V|`, and any `s > 0`, replacing `|V|⁻¹` by
`J_card⁻¹` in `s • (1 - J_card⁻¹ • J) ≤ L` fails whenever `Nonempty V`. -/
theorem not_smul_one_sub_inv_allOnes_le_of_lt [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hL1 : L.mulVec (1 : V → ℝ) = 0) {J_card s : ℝ}
    (hJ : (Fintype.card V : ℝ) < J_card) (hs : 0 < s) :
    ¬ (s • ((1 : Matrix V V ℝ) - J_card⁻¹ • ElectricalNetwork.allOnesMatrix V) ≤ L) := by
  intro hle
  rw [Matrix.le_iff] at hle
  have hquad := hle.dotProduct_mulVec_nonneg (1 : V → ℝ)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hL1,
    zero_sub] at hquad
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
  have h1J1 : (1 : V → ℝ) ⬝ᵥ (ElectricalNetwork.allOnesMatrix V).mulVec (1 : V → ℝ) =
      (Fintype.card V : ℝ) ^ 2 := by
    rw [ElectricalNetwork.dotProduct_allOnesMatrix_mulVec]
    simp
  rw [dotProduct_neg, dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    h11, h1J1] at hquad
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hJ_pos : 0 < J_card := hn_pos.trans hJ
  have hfac : -(s * (n - J_card⁻¹ * n ^ 2)) = s * n * (n / J_card - 1) := by ring
  rw [hfac] at hquad
  have hlt : n / J_card < 1 := (div_lt_one hJ_pos).mpr hJ
  have hneg : s * n * (n / J_card - 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hs hn_pos) (sub_neg.mpr hlt)
  linarith

end ConcavityAndSdp

end Matrix

namespace ElectricalNetwork

namespace ResistorNetwork

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact semidefinite (LMI) characterization of weighted graph algebraic connectivity**:
`s • Matrix.centeringProj V ≤ N.laplacianMatrix ↔ s ≤ N.algebraicConnectivity`. -/
theorem smul_centeringProj_le_laplacianMatrix_iff [Nontrivial V] (N : ResistorNetwork V) (s : ℝ) :
    s • Matrix.centeringProj V ≤ N.laplacianMatrix ↔ s ≤ N.algebraicConnectivity := by
  rw [N.algebraicConnectivity_eq_fiedlerValue]
  exact Matrix.smul_centeringProj_le_iff_le_fiedlerValue N.laplacianMatrix_transpose
    (N.laplacianMatrix_mulVec_const 1) s

end ResistorNetwork

end ElectricalNetwork
