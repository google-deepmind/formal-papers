module

public import PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.ChebyshevProtocol
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Analysis.Convex.FiniteMean

/-!
# Chebyshev-Accelerated Decentralized Gossip Mixing

Spectral gap, positive-semidefinite gossip-mixing matrices over connected undirected graphs,
bridges to `Matrix.IsBalancedConsensus` and `Matrix.liuMorseMatrix` in
`PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.ChebyshevProtocol`, Chebyshev-accelerated
two-step gossip dynamics on `PiLp 2` over any real inner product space `E`, exact consensus-mean
invariance, and accelerated geometric contraction rate in terms of
`Real.sqrt (Matrix.hermitianSpectralGap ...)`.

## Main declarations

* `Matrix.secondLargestEigenvalue`, `Matrix.secondLargestEigenvalue_def`,
  `Matrix.hermitianSpectralGap`, `Matrix.hermitianSpectralGap_def`.
* `Matrix.IsGossipMixing`, `Matrix.isGossipMixing_def`, `Matrix.isGossipMixing_iff`,
  `Matrix.IsGossipMixing.isHermitian`, `Matrix.IsGossipMixing.isSymm`,
  `Matrix.IsGossipMixing.transpose_mulVec_const_one`,
  `Matrix.IsGossipMixing.isBalancedConsensus`, `Matrix.IsGossipMixing.of_connected`.
* `Matrix.eigenvalues_mem_Icc_zero_one`, `Matrix.eigenvalues₀_zero_eq_one`,
  `Matrix.secondLargestEigenvalue_nonneg`, `Matrix.secondLargestEigenvalue_lt_one`,
  `Matrix.hermitianSpectralGap_pos`, `Matrix.hermitianSpectralGap_le_one`,
  `Matrix.l2OpNorm_sub_completeConsensus_eq_secondLargestEigenvalue`.
* `Matrix.chebyshevGossipParam`, `Matrix.chebyshevGossipParam_def`,
  `Matrix.chebyshevGossipParam_zero`, `Matrix.chebyshevGossipParam_nonneg`,
  `Matrix.chebyshevGossipParam_lt_one`, `Matrix.accGossip`,
  `Matrix.accGossip_def`, `Matrix.accGossip_zero`,
  `Matrix.accGossip_eq_kronIdMap_liuMorseMatrix`.
* `Matrix.finiteMean_kronIdMap_eq`, `Matrix.finiteMean_accGossip`,
  `Matrix.norm_accGossip_sub_mean_le`.
* `Matrix.not_isGossipMixing_one_finTwo`, `Matrix.not_isGossipMixing_neg_eig_finTwo`.

## References

* G. H. Golub and R. S. Varga, "Chebyshev semi-iterative methods, successive overrelaxation
  iterative methods, and second order Richardson iterative methods," *Numer. Math.* 3:157–168,
  1961, `doi:10.1007/bf01386014`.
* R. S. Varga, *Matrix Iterative Analysis*, 2nd ed., Springer, 2000,
  `doi:10.1007/978-3-642-05156-2`.
* R. Berthier, F. Bach, and P. Gaillard, "Accelerated Gossip in Networks of Given Dimension
  Using Jacobi Polynomial Iterations," *SIAM J. Math. Data Sci.* 2(1):24–47, 2020,
  `doi:10.1137/19m1244822`.
* N. Loizou and P. Richtárik, "Revisiting Randomized Gossip Algorithms: General Framework,
  Convergence Rates and Novel Block and Accelerated Protocols," *IEEE Trans. Inform. Theory*
  67(12):8300–8324, 2021, `doi:10.1109/tit.2021.3113285`.
* Luo Luo, Xue Cui, Tingkai Jia, Cheng Chen, *Decentralized Stochastic Nonconvex Optimization
  under the $(L_0,L_1)$-Smoothness*, arXiv:2509.08726 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped InnerProductSpace

/-! ### 1. Spectral Gap and Gossip-Mixing Matrices -/

section SpectralGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Second largest eigenvalue `λ₂(W) = eigenvalues₀ 1` of a Hermitian real matrix when
`2 ≤ card ι`, and `0` when `card ι < 2`. -/
@[expose]
noncomputable def secondLargestEigenvalue {W : Matrix ι ι ℝ} (hW : W.IsHermitian) : ℝ :=
  if h : 2 ≤ Fintype.card ι then hW.eigenvalues₀ ⟨1, by omega⟩ else 0

/-- Definitional unfolding lemma for `Matrix.secondLargestEigenvalue`. -/
theorem secondLargestEigenvalue_def {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    secondLargestEigenvalue hW =
      if h : 2 ≤ Fintype.card ι then hW.eigenvalues₀ ⟨1, by omega⟩ else 0 := rfl

/-- Spectral gap `γ(W) = 1 - λ₂(W)` of a Hermitian real matrix (`1` when `card ι < 2`). -/
@[expose]
noncomputable def hermitianSpectralGap {W : Matrix ι ι ℝ} (hW : W.IsHermitian) : ℝ :=
  1 - secondLargestEigenvalue hW

/-- Definitional unfolding lemma for `Matrix.hermitianSpectralGap`. -/
theorem hermitianSpectralGap_def {W : Matrix ι ι ℝ} (hW : W.IsHermitian) :
    hermitianSpectralGap hW = 1 - secondLargestEigenvalue hW := rfl

/-- A real matrix `W : Matrix ι ι ℝ` is *gossip mixing* when `W` and `1 - W` are positive
semidefinite, `W` fixes constant vectors (`W *ᵥ 1 = 1`), and `ker (1 - W)` consists solely of
constant vectors. -/
class IsGossipMixing (W : Matrix ι ι ℝ) : Prop where
  /-- `W` is symmetric positive semidefinite. -/
  posSemidef : W.PosSemidef
  /-- `1 - W` is symmetric positive semidefinite (eigenvalues of `W` lie below `1`). -/
  one_sub_posSemidef : (1 - W).PosSemidef
  /-- `W` fixes the all-ones vector. -/
  mulVec_const_one : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1
  /-- Every vector in `ker (1 - W)` is constant across `ι`. -/
  ker_one_sub_le_const : ∀ x : ι → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : ι, x i = x j

/-- Definitional characterization of `Matrix.IsGossipMixing`. -/
theorem isGossipMixing_def (W : Matrix ι ι ℝ) :
    IsGossipMixing W ↔
      W.PosSemidef ∧ (1 - W).PosSemidef ∧ W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        ∀ x : ι → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : ι, x i = x j :=
  ⟨fun h ↦ ⟨h.posSemidef, h.one_sub_posSemidef, h.mulVec_const_one, h.ker_one_sub_le_const⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Grind characterization of `Matrix.IsGossipMixing`. -/
@[grind =] theorem isGossipMixing_iff (W : Matrix ι ι ℝ) :
    IsGossipMixing W ↔
      W.PosSemidef ∧ (1 - W).PosSemidef ∧ W *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        ∀ x : ι → ℝ, (1 - W) *ᵥ x = 0 → ∀ i j : ι, x i = x j :=
  isGossipMixing_def W

/-- Every gossip-mixing matrix is Hermitian. -/
theorem IsGossipMixing.isHermitian (W : Matrix ι ι ℝ) [hW : IsGossipMixing W] : W.IsHermitian :=
  hW.posSemidef.isHermitian

/-- Every gossip-mixing matrix is symmetric. -/
theorem IsGossipMixing.isSymm (W : Matrix ι ι ℝ) [hW : IsGossipMixing W] : W.IsSymm :=
  isHermitian_iff_isSymm.mp (IsGossipMixing.isHermitian W)

/-- Every gossip-mixing matrix is column-stochastic (`Wᵀ *ᵥ 1 = 1`). -/
theorem IsGossipMixing.transpose_mulVec_const_one (W : Matrix ι ι ℝ) [hW : IsGossipMixing W] :
    Wᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  rw [(IsGossipMixing.isSymm W).eq, hW.mulVec_const_one]

/-- Every gossip-mixing matrix is a balanced consensus matrix (`Matrix.IsBalancedConsensus`). -/
theorem IsGossipMixing.isBalancedConsensus (W : Matrix ι ι ℝ) [hW : IsGossipMixing W] :
    W.IsBalancedConsensus :=
  ⟨hW.mulVec_const_one, by
    rw [← mulVec_transpose]; exact IsGossipMixing.transpose_mulVec_const_one W⟩

private lemma dotProduct_one_sub_mulVec_eq {W : Matrix ι ι ℝ} (hWsym : W.IsSymm)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (x : ι → ℝ) :
    x ⬝ᵥ ((1 - W) *ᵥ x) = (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (x i - x j) ^ 2 := by
  have hrow : ∀ i : ι, ∑ j : ι, W i j = 1 := fun i ↦ by
    have hi := congrFun hW1 i
    simpa [mulVec, dotProduct] using hi
  have hcol : ∀ j : ι, ∑ i : ι, W i j = 1 := fun j ↦ by
    have hsym : ∀ i, W i j = W j i := fun i ↦ congrFun (congrFun hWsym.eq j) i
    simp_rw [hsym]; exact hrow j
  have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  have hxw : x ⬝ᵥ (W *ᵥ x) = ∑ i, x i * ∑ j, W i j * x j := rfl
  have hexp : (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (x i - x j) ^ 2 =
      (1 / 2 : ℝ) * (∑ i, ∑ j, W i j * x i ^ 2 - 2 * ∑ i, x i * ∑ j, W i j * x j +
        ∑ i, ∑ j, W i j * x j ^ 2) := by
    congr 1; simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hs1 : ∑ i, ∑ j, W i j * x i ^ 2 = ∑ i, x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hrow i, one_mul]
  have hs2 : ∑ i, ∑ j, W i j * x j ^ 2 = ∑ j, x j ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hcol j, one_mul]
  rw [hexp, hs1, hs2, ← hxw, sub_mulVec, one_mulVec, dotProduct_sub, hxx]; ring

/-- Connected graph bridge: any symmetric PSD row-stochastic matrix with nonnegative entries
that are strictly positive along every edge of a connected graph `G` is gossip mixing. -/
theorem IsGossipMixing.of_connected [Nonempty ι] {G : SimpleGraph ι} (hG : G.Connected)
    {W : Matrix ι ι ℝ} (hWsym : W.IsSymm) (hWpsd : W.PosSemidef) (hWnn : ∀ i j, 0 ≤ W i j)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (hWadj : ∀ i j, G.Adj i j → 0 < W i j) :
    IsGossipMixing W := by
  refine ⟨hWpsd, ?_, hW1, fun x hx i j ↦ ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_one.sub (isHermitian_iff_isSymm.mpr hWsym)) fun x ↦ ?_
    rw [star_trivial, dotProduct_one_sub_mulVec_eq hWsym hW1 x]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hWnn a b) (sq_nonneg _))
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have hWx : W *ᵥ x = x := (sub_eq_zero.mp (by simpa [sub_mulVec, one_mulVec] using hx)).symm
    have hstep : ∀ u v : ι, G.Adj u v → x u = x i₀ → x v = x i₀ := fun u v huv hu ↦ by
      have hrow : ∑ k : ι, W u k = 1 := by simpa [mulVec, dotProduct] using congrFun hW1 u
      have hsum : ∑ k : ι, W u k * (x i₀ - x k) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
        calc x i₀ - ∑ k, W u k * x k = x u - (W *ᵥ x) u := by rw [hu]; rfl
          _ = 0 := by rw [congrFun hWx u, sub_self]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hWnn u k) (sub_nonneg.mpr (hi₀ k (Finset.mem_univ k)))).mp hsum v
          (Finset.mem_univ v)
      exact (mul_eq_zero.mp hterm).elim (fun h0 ↦ absurd h0 (hWadj u v huv).ne')
        fun hd ↦ (sub_eq_zero.mp hd).symm
    have hconst : ∀ v : ι, x v = x i₀ := fun v ↦ by
      obtain ⟨w⟩ := hG.preconnected i₀ v
      suffices ∀ {a b : ι}, G.Walk a b → x a = x i₀ → x b = x i₀ from this w rfl
      intro a b w ha
      induction w with
      | nil => exact ha
      | @cons u m t hum _ ih => exact ih (hstep u m hum ha)
    exact (hconst i).trans (hconst j).symm

private lemma eigenvectorBasis_dotProduct_self {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (i : ι) :
    (hW.eigenvectorBasis i : ι → ℝ) ⬝ᵥ ⇑(hW.eigenvectorBasis i) = 1 := by
  have h : ‖hW.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hW.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h; simpa [dotProduct, sq] using h

private lemma dotProduct_mulVec_spectral_real {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (y : ι → ℝ) :
    y ⬝ᵥ (W *ᵥ y) =
      ∑ k, hW.eigenvalues k * ((star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ =
      star (hW.eigenvectorUnitary : Matrix ι ι ℝ) := by simp [Matrix.star_eq_conjTranspose]
  have hspec : W = (hW.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hW.eigenvalues *
      star (hW.eigenvectorUnitary : Matrix ι ι ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hW.spectral_theorem
  conv_lhs => rw [hspec]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    hUs]
  simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]

private lemma dotProduct_self_eq_sum_star_unitary {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (y : ι → ℝ) :
    y ⬝ᵥ y = ∑ k, ((star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (star (hW.eigenvectorUnitary : Matrix ι ι ℝ))ᵀ = hW.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
      (star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mulVec]
  simpa [dotProduct, sq] using h1.symm

/-- Every eigenvalue of a gossip-mixing matrix lies in `[0, 1]`. -/
theorem eigenvalues_mem_Icc_zero_one {W : Matrix ι ι ℝ} [hgm : IsGossipMixing W]
    (hW : W.IsHermitian) (i : ι) :
    0 ≤ hW.eigenvalues i ∧ hW.eigenvalues i ≤ 1 := by
  refine ⟨hgm.posSemidef.eigenvalues_nonneg i, ?_⟩
  let v : ι → ℝ := ⇑(hW.eigenvectorBasis i)
  have hnn : 0 ≤ v ⬝ᵥ ((1 - W) *ᵥ v) := by
    simpa [star_trivial] using hgm.one_sub_posSemidef.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, one_mulVec, dotProduct_sub, hW.mulVec_eigenvectorBasis i, dotProduct_smul,
    smul_eq_mul, eigenvectorBasis_dotProduct_self hW i, mul_one] at hnn
  linarith

/-- On a nonempty finite domain, the top eigenvalue `eigenvalues₀ 0` of a gossip-mixing matrix
equals `1`. -/
theorem eigenvalues₀_zero_eq_one [Nonempty ι] {W : Matrix ι ι ℝ} [hgm : IsGossipMixing W]
    (hW : W.IsHermitian) :
    hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have heig0 : hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      hW.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by simp [e, IsHermitian.eigenvalues]
  have hle : hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1 :=
    heig0 ▸ (eigenvalues_mem_Icc_zero_one hW _).2
  let r := consensusUnitVec ι
  have hWr : W *ᵥ r = r := by
    simpa [r, consensusUnitVec_def, mulVec_smul] using
      congrArg ((Real.sqrt (Fintype.card ι))⁻¹ • ·) hgm.mulVec_const_one
  have hge : 1 ≤ hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    calc (1 : ℝ) = r ⬝ᵥ r := consensusUnitVec_dotProduct_self.symm
      _ = r ⬝ᵥ (W *ᵥ r) := by rw [hWr]
      _ = ∑ k, hW.eigenvalues k *
            ((star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ r) k) ^ 2 :=
          dotProduct_mulVec_spectral_real hW r
      _ ≤ ∑ k, hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
            ((star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ r) k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hW.eigenvalues₀_antitone (Fin.zero_le _)) (sq_nonneg _)
      _ = hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (r ⬝ᵥ r) := by
          rw [← Finset.mul_sum, ← dotProduct_self_eq_sum_star_unitary hW r]
      _ = hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
          rw [consensusUnitVec_dotProduct_self, mul_one]
  exact le_antisymm hle hge

/-- For any gossip-mixing matrix, `0 ≤ secondLargestEigenvalue`. -/
theorem secondLargestEigenvalue_nonneg {W : Matrix ι ι ℝ} [IsGossipMixing W]
    (hW : W.IsHermitian) :
    0 ≤ secondLargestEigenvalue hW := by
  rw [secondLargestEigenvalue_def]
  split_ifs with hcard
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have heig : hW.eigenvalues₀ ⟨1, by omega⟩ = hW.eigenvalues (e ⟨1, by omega⟩) := by
      simp [e, IsHermitian.eigenvalues]
    exact heig ▸ (eigenvalues_mem_Icc_zero_one hW _).1
  · exact le_rfl

/-- For any gossip-mixing matrix, `secondLargestEigenvalue < 1` strictly. -/
theorem secondLargestEigenvalue_lt_one {W : Matrix ι ι ℝ} [hgm : IsGossipMixing W]
    (hW : W.IsHermitian) :
    secondLargestEigenvalue hW < 1 := by
  rw [secondLargestEigenvalue_def]
  split_ifs with hcard
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have heig (k : Fin (Fintype.card ι)) : hW.eigenvalues (e k) = hW.eigenvalues₀ k := by
      simp [e, IsHermitian.eigenvalues]
    let idx0 : Fin (Fintype.card ι) := ⟨0, by omega⟩
    let idx1 : Fin (Fintype.card ι) := ⟨1, by omega⟩
    have h0 : hW.eigenvalues₀ idx0 = 1 := eigenvalues₀_zero_eq_one hW
    have hle : hW.eigenvalues₀ idx1 ≤ 1 := h0 ▸ hW.eigenvalues₀_antitone (Fin.zero_le idx1)
    by_contra hge; push Not at hge
    have h1 : hW.eigenvalues₀ idx1 = 1 := le_antisymm hle hge
    let v₀ : ι → ℝ := ⇑(hW.eigenvectorBasis (e idx0))
    let v₁ : ι → ℝ := ⇑(hW.eigenvectorBasis (e idx1))
    have hker0 : (1 - W) *ᵥ v₀ = 0 := by
      rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, heig idx0, h0, one_smul, sub_self]
    have hker1 : (1 - W) *ᵥ v₁ = 0 := by
      rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, heig idx1, h1, one_smul, sub_self]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hc0 : ∀ i, v₀ i = v₀ i₀ := fun i ↦ hgm.ker_one_sub_le_const v₀ hker0 i i₀
    have hc1 : ∀ i, v₁ i = v₁ i₀ := fun i ↦ hgm.ker_one_sub_le_const v₁ hker1 i i₀
    have h01 : v₀ ⬝ᵥ v₁ = 0 := by
      simpa [v₀, v₁, PiLp.inner_apply, dotProduct, mul_comm] using
        hW.eigenvectorBasis.orthonormal.2 (e.injective.ne (by simp [idx0, idx1])).symm
    have hv0 : v₀ ⬝ᵥ v₀ = 1 := eigenvectorBasis_dotProduct_self hW (e idx0)
    have hv1 : v₁ ⬝ᵥ v₁ = 1 := eigenvectorBasis_dotProduct_self hW (e idx1)
    have hmul : (Fintype.card ι : ℝ) * v₀ i₀ * v₁ i₀ = 0 := by
      simpa [dotProduct, hc0, hc1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        using h01
    have hsq0 : (Fintype.card ι : ℝ) * (v₀ i₀ * v₀ i₀) = 1 := by
      simpa [dotProduct, hc0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hv0
    have hsq1 : (Fintype.card ι : ℝ) * (v₁ i₀ * v₁ i₀) = 1 := by
      simpa [dotProduct, hc1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hv1
    rcases mul_eq_zero.mp hmul with h0' | h1'
    · exact (mul_eq_zero.mp h0').elim (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (fun hzv ↦ by simp [hzv] at hsq0)
    · simp [h1'] at hsq1
  · exact zero_lt_one

/-- For any gossip-mixing matrix, the spectral gap is strictly positive
(`0 < hermitianSpectralGap`). -/
theorem hermitianSpectralGap_pos {W : Matrix ι ι ℝ} [IsGossipMixing W] (hW : W.IsHermitian) :
    0 < hermitianSpectralGap hW :=
  sub_pos.mpr (secondLargestEigenvalue_lt_one hW)

/-- For any gossip-mixing matrix, `hermitianSpectralGap ≤ 1`. -/
theorem hermitianSpectralGap_le_one {W : Matrix ι ι ℝ} [IsGossipMixing W] (hW : W.IsHermitian) :
    hermitianSpectralGap hW ≤ 1 :=
  sub_le_self 1 (secondLargestEigenvalue_nonneg hW)

/-- Spectral bridge: for every gossip-mixing matrix `W`, the Euclidean `ℓ²` disagreement operator
norm `‖toEuclideanCLM (W - completeConsensus ι)‖` equals `secondLargestEigenvalue hW`. -/
theorem l2OpNorm_sub_completeConsensus_eq_secondLargestEigenvalue {W : Matrix ι ι ℝ}
    [hgm : IsGossipMixing W] (hW : W.IsHermitian) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ =
      secondLargestEigenvalue hW := by
  have hbal : W.IsBalancedConsensus := IsGossipMixing.isBalancedConsensus W
  by_cases hcard : 2 ≤ Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    set lam := secondLargestEigenvalue hW
    have hlam0 : 0 ≤ lam := secondLargestEigenvalue_nonneg hW
    have hlam1 : lam < 1 := secondLargestEigenvalue_lt_one hW
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    refine le_antisymm ?_ ?_
    · set A := W - completeConsensus ι
      set hA := hW.sub isHermitian_completeConsensus
      have hX : Polynomial.aeval A (Polynomial.X : Polynomial ℝ) = A := Polynomial.aeval_X A
      rw [← hX]
      refine l2OpNorm_aeval_le_of_isHermitian hA hlam0 fun i ↦ ?_
      simp only [Polynomial.eval_X]
      set μ := hA.eigenvalues i
      have hμ0 : 0 ≤ μ :=
        eigenvalue_nonneg_of_posSemidef_sub_completeConsensus hbal hgm.posSemidef i
      rw [abs_of_nonneg hμ0]
      rcases hμ0.eq_or_lt with hμz | hμ_pos
      · exact hμz ▸ hlam0
      · set v : ι → ℝ := ⇑(hA.eigenvectorBasis i)
        have heigA : A *ᵥ v = μ • v := hA.mulVec_eigenvectorBasis i
        have hAT1 : Aᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
          dsimp only [A]
          rw [transpose_sub, transpose_completeConsensus, sub_mulVec,
            completeConsensus_mulVec_const, IsGossipMixing.transpose_mulVec_const_one W, sub_self]
        have hsum_v : ∑ j, v j = 0 := by
          have h1A : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (A *ᵥ v) = 0 := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hAT1, zero_dotProduct]
          rw [heigA, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h1A
          simpa [dotProduct] using h1A.resolve_left hμ_pos.ne'
        have hJv : completeConsensus ι *ᵥ v = 0 := by
          ext j; simp [completeConsensus_mulVec_apply, hsum_v]
        have hWv : W *ᵥ v = μ • v := by
          have h1 : A *ᵥ v = W *ᵥ v - completeConsensus ι *ᵥ v := sub_mulVec _ _ _
          rw [heigA, hJv, sub_zero] at h1
          exact h1.symm
        have hvv : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hA i
        have hμ_eq : μ = v ⬝ᵥ (W *ᵥ v) := by
          rw [hWv, dotProduct_smul, smul_eq_mul, hvv, mul_one]
        rw [hμ_eq, dotProduct_mulVec_spectral_real hW v]
        calc ∑ k, hW.eigenvalues k *
                ((star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ v) k) ^ 2
            ≤ ∑ k, lam * ((star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ v) k) ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              by_cases hk1 : hW.eigenvalues k = 1
              · have hcoord0 : (star (hW.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ v) k = 0 := by
                  let u : ι → ℝ := ⇑(hW.eigenvectorBasis k)
                  have hker : (1 - W) *ᵥ u = 0 := by
                    rw [sub_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis, hk1, one_smul, sub_self]
                  have hconst := hgm.ker_one_sub_le_const u hker
                  simp only [mulVec, dotProduct, star_apply, star_trivial,
                    IsHermitian.eigenvectorUnitary_apply]
                  calc ∑ j, u j * v j = ∑ j, u k * v j :=
                        Finset.sum_congr rfl fun j _ ↦ by rw [hconst j k]
                    _ = u k * ∑ j, v j := by rw [← Finset.mul_sum]
                    _ = 0 := by rw [hsum_v, mul_zero]
                simp [hcoord0]
              · have hkle : hW.eigenvalues k ≤ lam := by
                  let idx := e.symm k
                  have heq : hW.eigenvalues k = hW.eigenvalues₀ idx := by
                    simp [idx, e, IsHermitian.eigenvalues]
                  have hne0 : idx ≠ ⟨0, Fintype.card_pos⟩ := fun h0 ↦
                    hk1 (by rw [heq, h0, eigenvalues₀_zero_eq_one hW])
                  have hpos : 1 ≤ idx.val := Nat.pos_of_ne_zero fun h0 ↦ hne0 (Fin.ext h0)
                  rw [heq, show lam = secondLargestEigenvalue hW from rfl]
                  simp only [secondLargestEigenvalue_def, hcard, ↓reduceDIte]
                  exact hW.eigenvalues₀_antitone (Fin.le_def.mpr hpos)
                exact mul_le_mul_of_nonneg_right hkle (sq_nonneg _)
          _ = lam * (v ⬝ᵥ v) := by
              rw [← Finset.mul_sum, ← dotProduct_self_eq_sum_star_unitary hW v]
          _ = lam := by rw [hvv, mul_one]
    · let idx1 : Fin (Fintype.card ι) := ⟨1, by omega⟩
      let v₁ : EuclideanSpace ℝ ι := hW.eigenvectorBasis (e idx1)
      have hv₁_norm : ‖v₁‖ = 1 := hW.eigenvectorBasis.orthonormal.1 (e idx1)
      have heig1 : hW.eigenvalues (e idx1) = lam := by
        simp [lam, secondLargestEigenvalue_def, hcard, e, IsHermitian.eigenvalues, idx1]
      have hWv₁ : W *ᵥ v₁.ofLp = lam • v₁.ofLp := by
        simpa [v₁, heig1] using hW.mulVec_eigenvectorBasis (e idx1)
      have hsum₁ : ∑ j, v₁.ofLp j = 0 := by
        have hs := hbal.sum_mulVec v₁.ofLp
        rw [hWv₁] at hs
        have hsmul : ∑ j, (lam • v₁.ofLp) j = lam * ∑ j, v₁.ofLp j := by
          simp [← Finset.mul_sum]
        rw [hsmul] at hs
        nlinarith
      have hJv₁ : completeConsensus ι *ᵥ v₁.ofLp = 0 := by
        ext j; simp [completeConsensus_mulVec_apply, hsum₁]
      have hAv₁ : toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι) v₁ = lam • v₁ := by
        apply WithLp.ofLp_injective
        rw [ofLp_toEuclideanCLM, sub_mulVec, hWv₁, hJv₁, sub_zero]
        rfl
      have hle := (toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)).le_opNorm v₁
      rw [hAv₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0, hv₁_norm, mul_one, mul_one] at hle
      exact hle
  · simp only [secondLargestEigenvalue_def, hcard, ↓reduceDIte]
    have hWJ : W = completeConsensus ι := by
      ext i j
      have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hcard1 : Fintype.card ι = 1 := by
        have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
        omega
      have hrow : ∑ k : ι, W i k = 1 := (isBalancedConsensus_iff_sum.mp hbal).1 i
      have hsum : ∑ k : ι, W i k = W i j := by
        rw [Finset.sum_eq_single j]
        · intro k _ hne; exact absurd (Subsingleton.elim k j) hne
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [completeConsensus_apply, hcard1, Nat.cast_one, inv_one, ← hsum, hrow]
    rw [hWJ, sub_self, map_zero, norm_zero]

end SpectralGap

/-! ### 2. Chebyshev-Accelerated Gossip Iteration -/

section ChebyshevGossipDef

/-- Optimal Chebyshev momentum parameter `η(λ) = (1 - √(1 - λ²)) / (1 + √(1 - λ²))`,
factored onto `Polynomial.chebyshevGossipMomentum (lam ^ 2)`. -/
@[expose]
noncomputable def chebyshevGossipParam (lam : ℝ) : ℝ :=
  Polynomial.chebyshevGossipMomentum (lam ^ 2)

/-- Definitional unfolding lemma for `Matrix.chebyshevGossipParam`. -/
theorem chebyshevGossipParam_def (lam : ℝ) :
    chebyshevGossipParam lam =
      (1 - Real.sqrt (1 - lam ^ 2)) / (1 + Real.sqrt (1 - lam ^ 2)) := rfl

/-- At `lam = 0`, the Chebyshev gossip parameter vanishes. -/
@[simp] theorem chebyshevGossipParam_zero : chebyshevGossipParam 0 = 0 := by
  simp [chebyshevGossipParam]

/-- `Matrix.chebyshevGossipParam lam` is nonnegative for every `lam : ℝ`. -/
theorem chebyshevGossipParam_nonneg (lam : ℝ) : 0 ≤ chebyshevGossipParam lam :=
  Polynomial.chebyshevGossipMomentum_nonneg (sq_nonneg lam)

/-- `Matrix.chebyshevGossipParam lam < 1` whenever `|lam| < 1`. -/
theorem chebyshevGossipParam_lt_one {lam : ℝ} (hlam : |lam| < 1) :
    chebyshevGossipParam lam < 1 :=
  Polynomial.chebyshevGossipMomentum_lt_one (by nlinarith [abs_lt.mp hlam])

/-- `K`-th iterate of Chebyshev-accelerated decentralized gossip with parameter
`η = chebyshevGossipParam (secondLargestEigenvalue hW)`. -/
@[expose]
noncomputable def accGossip {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (Y : PiLp 2 fun _ : ι ↦ E) (K : ℕ) : PiLp 2 fun _ : ι ↦ E :=
  (accGossipState W (chebyshevGossipParam (secondLargestEigenvalue hW)) Y K).2

/-- Definitional unfolding lemma for `Matrix.accGossip`. -/
theorem accGossip_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    [DecidableEq ι] (W : Matrix ι ι ℝ) (hW : W.IsHermitian) (Y : PiLp 2 fun _ : ι ↦ E)
    (K : ℕ) :
    accGossip W hW Y K =
      (accGossipState W (chebyshevGossipParam (secondLargestEigenvalue hW)) Y K).2 := rfl

/-- Base case `accGossip W hW Y 0 = Y`. -/
@[simp] theorem accGossip_zero {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (Y : PiLp 2 fun _ : ι ↦ E) :
    accGossip W hW Y 0 = Y := rfl

/-- Exact representation of `Matrix.accGossip` as the Kronecker lift of `Matrix.liuMorseMatrix`. -/
theorem accGossip_eq_kronIdMap_liuMorseMatrix {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    (Y : PiLp 2 fun _ : ι ↦ E) (K : ℕ) :
    accGossip W hW Y K =
      kronIdMap (liuMorseMatrix W (chebyshevGossipParam (secondLargestEigenvalue hW)) K) Y :=
  accGossipState_snd_eq_kronIdMap_liuMorseMatrix W _ Y K

end ChebyshevGossipDef

/-! ### 3. Mean Invariance and Chebyshev Contraction Rate -/

section ChebyshevContraction

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Any column-stochastic matrix (`Wᵀ *ᵥ 1 = 1`) preserves `TauCeti.finiteMean ℝ` under the
Kronecker lift `kronIdMap W`. -/
theorem finiteMean_kronIdMap_eq {W : Matrix ι ι ℝ} (hWT : Wᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (x : PiLp 2 fun _ : ι ↦ E) :
    TauCeti.finiteMean ℝ (kronIdMap W x) = TauCeti.finiteMean ℝ x := by
  rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum]
  congr 1
  simp only [kronIdMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : ∑ i : ι, W i j = 1 := by
    simpa [mulVec, dotProduct] using congrFun hWT j
  rw [← Finset.sum_smul, hcol, one_smul]

/-- Every iterate of Chebyshev-accelerated gossip preserves the agent mean
`TauCeti.finiteMean ℝ`. -/
theorem finiteMean_accGossip [DecidableEq ι] {W : Matrix ι ι ℝ} [IsGossipMixing W]
    (hW : W.IsHermitian) (Y : PiLp 2 fun _ : ι ↦ E) (K : ℕ) :
    TauCeti.finiteMean ℝ (accGossip W hW Y K) = TauCeti.finiteMean ℝ Y := by
  rw [accGossip_eq_kronIdMap_liuMorseMatrix]
  have hbal := (IsGossipMixing.isBalancedConsensus W).liuMorseMatrix
    (chebyshevGossipParam (secondLargestEigenvalue hW)) K
  exact finiteMean_kronIdMap_eq hbal.transpose.mulVec_one Y

/-- Chebyshev-accelerated decentralized gossip converges geometrically in `L²(ι; E)` to the
agent mean `TauCeti.finiteMean ℝ Y` for any real inner product space `E` and any gossip-mixing
matrix `W`, with rate bounded by
`1 - (1 - 1 / √2) * √(hermitianSpectralGap (IsGossipMixing.isHermitian W))`
and constant prefactor `√14`. -/
theorem norm_accGossip_sub_mean_le [DecidableEq ι] [Nonempty ι] {W : Matrix ι ι ℝ}
    [hgm : IsGossipMixing W] (hW : W.IsHermitian) (Y : PiLp 2 fun _ : ι ↦ E) (K : ℕ) :
    let yMean : PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 fun _ ↦ TauCeti.finiteMean ℝ Y
    ‖accGossip W hW Y K - yMean‖ ≤
      Real.sqrt 14 * (1 - (1 - 1 / Real.sqrt 2) *
        Real.sqrt (hermitianSpectralGap (IsGossipMixing.isHermitian W))) ^ K * ‖Y - yMean‖ := by
  intro yMean
  have hyMean : yMean = kronIdMap (completeConsensus ι) Y := by
    ext i
    rw [kronIdMap_completeConsensus_apply,
      TauCeti.sum_eq_card_smul_finiteMean (R := ℝ) Y.ofLp,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hbal : W.IsBalancedConsensus := IsGossipMixing.isBalancedConsensus W
  have hσ : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ =
      secondLargestEigenvalue hW :=
    l2OpNorm_sub_completeConsensus_eq_secondLargestEigenvalue hW
  have hlam0 : 0 ≤ secondLargestEigenvalue hW := secondLargestEigenvalue_nonneg hW
  have hlam1 : secondLargestEigenvalue hW < 1 := secondLargestEigenvalue_lt_one hW
  have hρ_lt : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (W - completeConsensus ι)‖ ^ 2 < 1 := by
    rw [hσ]; nlinarith
  have hgeo := norm_kronIdMap_liuMorseMatrix_sub_completeConsensus_le_geometric
    hbal hgm.posSemidef hρ_lt Y K
  dsimp only at hgeo
  rw [hσ] at hgeo
  rw [accGossip_eq_kronIdMap_liuMorseMatrix, hyMean]
  change ‖kronIdMap (liuMorseMatrix W
      (Polynomial.chebyshevGossipMomentum (secondLargestEigenvalue hW ^ 2)) K) Y -
      kronIdMap (completeConsensus ι) Y‖ ≤ _
  refine hgeo.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hgap_eq : hermitianSpectralGap (IsGossipMixing.isHermitian W) =
      1 - secondLargestEigenvalue hW := rfl
  rw [hgap_eq]
  have h2_le : (2 : ℝ) ≤ Real.sqrt 14 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcoef : 1 - 1 / Real.sqrt 2 ≤ 1 / Real.sqrt 2 := by
    have hge1 : 1 ≤ 2 / Real.sqrt 2 := (le_div_iff₀ hsq2_pos).mpr (by linarith)
    linarith [show 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = 2 / Real.sqrt 2 by ring]
  have hbase_nn : 0 ≤ 1 - (1 / Real.sqrt 2) * Real.sqrt (1 - secondLargestEigenvalue hW) := by
    have h1 : Real.sqrt (1 - secondLargestEigenvalue hW) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1 - secondLargestEigenvalue hW ≤ 1 by linarith)
    have h2 : 1 / Real.sqrt 2 ≤ 1 :=
      (div_le_one hsq2_pos).mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    nlinarith [Real.sqrt_nonneg (1 - secondLargestEigenvalue hW)]
  have hbase_le : 1 - (1 / Real.sqrt 2) * Real.sqrt (1 - secondLargestEigenvalue hW) ≤
      1 - (1 - 1 / Real.sqrt 2) * Real.sqrt (1 - secondLargestEigenvalue hW) := by
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (Real.sqrt_nonneg (1 - secondLargestEigenvalue hW))
    linarith
  exact mul_le_mul h2_le (pow_le_pow_left₀ hbase_nn hbase_le K) (pow_nonneg hbase_nn K)
    (Real.sqrt_nonneg _)

end ChebyshevContraction

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

-- Non-vacuity check on `Fin 2`: `Matrix.psdGossipFin2 = [[4/5, 1/5], [1/5, 4/5]]` is gossip
-- mixing with `secondLargestEigenvalue = 3/5`, `hermitianSpectralGap = 2/5`, and
-- `chebyshevGossipParam = 1/9`.
example :
    let W : Matrix (Fin 2) (Fin 2) ℝ := psdGossipFin2
    IsGossipMixing W ∧
      ∀ hW : W.IsHermitian,
        secondLargestEigenvalue hW = 3 / 5 ∧
          hermitianSpectralGap hW = 2 / 5 ∧
          chebyshevGossipParam (secondLargestEigenvalue hW) = 1 / 9 := by
  intro W
  have hgm : IsGossipMixing W :=
    IsGossipMixing.of_connected (G := SimpleGraph.completeGraph (Fin 2)) SimpleGraph.connected_top
      posSemidef_psdGossipFin2.isHermitian.isSymm posSemidef_psdGossipFin2
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W])
      isBalancedConsensus_psdGossipFin2.mulVec_one
      (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [W])
  refine ⟨hgm, fun hW ↦ ?_⟩
  have hW_sub : W - completeConsensus (Fin 2) = (3 / 5 : ℝ) • consensusProjMatrix (Fin 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, consensusProjMatrix_apply] <;> norm_num
  have hsle : secondLargestEigenvalue hW = 3 / 5 := by
    rw [← l2OpNorm_sub_completeConsensus_eq_secondLargestEigenvalue hW, hW_sub, map_smul,
      norm_smul, l2OpNorm_consensusProjMatrix]
    norm_num
  have hgap : hermitianSpectralGap hW = 2 / 5 := by rw [hermitianSpectralGap_def, hsle]; norm_num
  have hparam : chebyshevGossipParam (secondLargestEigenvalue hW) = 1 / 9 := by
    rw [hsle, chebyshevGossipParam_def]
    have hsqrt : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
      rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num
  exact ⟨hsle, hgap, hparam⟩

-- Non-vacuity check on `Fin 3` via `Matrix.IsGossipMixing.of_connected` for the lazy
-- complete-graph averaging matrix `W = Matrix.of (fun i j ↦ if i = j then 1/2 else 1/4)`.
example :
    IsGossipMixing
      (Matrix.of fun i j : Fin 3 ↦ if i = j then (1 / 2 : ℝ) else 1 / 4) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 1 / 4
  have hsym : W.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hpsd : W.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsym) fun x ↦ by
      have hq : star x ⬝ᵥ (W *ᵥ x) =
          1 / 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 1 / 4 * (x 0 + x 1 + x 2) ^ 2 := by
        simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, W]; ring
      rw [hq]; positivity
  have h1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, W] <;> norm_num
  exact IsGossipMixing.of_connected (G := SimpleGraph.completeGraph (Fin 3))
    SimpleGraph.connected_top hsym hpsd
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W]) h1
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [W])

/-- Negative sharpness witness: the disconnected identity matrix `1 : Matrix (Fin 2) (Fin 2) ℝ`
fails `Matrix.IsGossipMixing` because `ker (1 - 1)` contains non-constant vectors. -/
theorem not_isGossipMixing_one_finTwo : ¬ IsGossipMixing (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h0 : (1 - (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) = 0 := by simp
  have hconst := h.ker_one_sub_le_const _ h0 0 1
  simp at hconst

/-- Negative sharpness witness: the symmetric flip matrix `[[0, 1], [1, 0]]` on `Fin 2` fails
`Matrix.IsGossipMixing` because it has a negative eigenvalue `-1` (`¬ W.PosSemidef`). -/
theorem not_isGossipMixing_neg_eig_finTwo :
    ¬ IsGossipMixing (Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) := by
  intro h
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hnn : 0 ≤ star x ⬝ᵥ
      ((Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) *ᵥ x) :=
    h.posSemidef.dotProduct_mulVec_nonneg x
  have hval : star x ⬝ᵥ
      ((Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1) *ᵥ x) = -2 := by
    simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, x]
    norm_num
  linarith

end Witnesses

end Matrix
