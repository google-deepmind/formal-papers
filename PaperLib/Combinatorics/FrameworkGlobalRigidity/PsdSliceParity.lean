module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.ConstantRank
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Geometry.Manifold.Boundary.OneDimensional
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Parity Obstruction for Linear Projections of Low-Rank PSD Matrix Cones

This module proves a real-analytic parity obstruction for linear maps
$L \colon \mathbb{R}^{\ell \times \ell} \to H$ into a Euclidean space $H$ of dimension
$D = d\ell - \binom{d}{2}$ ($1 \le d < \ell$): if $L$ annihilates no nonzero Gram matrix
$C^\top C$ ($C \in \mathbb{R}^{d \times \ell}$), is non-surjective on the rank-$\le d$ PSD cone,
and hits $L(C_0^\top C_0)$ uniquely and regularly at a rank-$d$ point $C_0$, then a contradiction
arises from Sard's theorem and the even-boundary-cardinality theorem for compact $1$-manifolds
with boundary.

## Main declarations

* `EuclideanGeometry.not_unique_preimage_psdGram_linearMap`: main parity contradiction for linear
  projections of the rank-$\le d$ positive semidefinite Gram cone.
-/

@[expose] public section

open scoped ContDiff Matrix Topology InnerProductSpace

namespace EuclideanGeometry

section PsdGramHelpers

private def gramFun {d l : ℕ} (C : Matrix (Fin d) (Fin l) ℝ) : Fin l → Fin l → ℝ :=
  fun i j ↦ (Cᵀ * C) i j

private def psdCone (l d : ℕ) : Set (Fin l → Fin l → ℝ) :=
  {X | ∃ C : Matrix (Fin d) (Fin l) ℝ, X = gramFun C}

private def psdRankEq (l s : ℕ) : Set (Fin l → Fin l → ℝ) :=
  {X | ∃ C : Matrix (Fin s) (Fin l) ℝ, C.rank = s ∧ X = gramFun C}

private lemma matrix_of_gramFun {d l : ℕ} (C : Matrix (Fin d) (Fin l) ℝ) :
    Matrix.of (gramFun C) = Cᵀ * C := by
  ext i j; rfl

private lemma gramFun_smul {d l : ℕ} (r : ℝ) (C : Matrix (Fin d) (Fin l) ℝ) :
    gramFun (r • C) = (r ^ 2) • gramFun C := by
  ext i j
  simp only [gramFun, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul, sq, mul_assoc]

private lemma smul_mem_psdCone {l d : ℕ} {X : Fin l → Fin l → ℝ} (hX : X ∈ psdCone l d)
    {c : ℝ} (hc : 0 ≤ c) : c • X ∈ psdCone l d := by
  rcases hX with ⟨C, rfl⟩
  refine ⟨Real.sqrt c • C, ?_⟩
  rw [gramFun_smul, Real.sq_sqrt hc]

private lemma ker_transpose_mul_self {s l : ℕ} (C : Matrix (Fin s) (Fin l) ℝ) :
    LinearMap.ker (Cᵀ * C).mulVecLin = LinearMap.ker C.mulVecLin := by
  ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
  have hdot : (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = 0 := by
    calc (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = (v ᵥ* Cᵀ) ⬝ᵥ (C *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ ((Cᵀ * C) *ᵥ v) := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [h, dotProduct_zero]
  ext i
  have hsum : ∑ k : Fin s, (C *ᵥ v) k ^ 2 = 0 := by simpa [dotProduct, sq] using hdot
  exact sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
    hsum i (Finset.mem_univ i)

private lemma rank_transpose_mul_self {s l : ℕ} (C : Matrix (Fin s) (Fin l) ℝ) :
    (Cᵀ * C).rank = C.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Cᵀ * C).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [ker_transpose_mul_self C] at h1; rw [Matrix.finrank_range_mulVecLin] at h1 h2; omega

private lemma sum_sq_eq_sum_diag_gramFun {d l : ℕ} (C : Matrix (Fin d) (Fin l) ℝ) :
    ∑ i : Fin d, ∑ j : Fin l, C i j ^ 2 = ∑ j : Fin l, gramFun C j j := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp [gramFun, Matrix.mul_apply, sq]

private lemma norm_le_sqrt_card_mul_norm_gramFun {d l : ℕ} (C : Matrix (Fin d) (Fin l) ℝ)
    (i : Fin d) (j : Fin l) : |C i j| ≤ Real.sqrt ((l : ℝ) * ‖gramFun C‖) := by
  have hsq : C i j ^ 2 ≤ (l : ℝ) * ‖gramFun C‖ := by
    calc C i j ^ 2 ≤ ∑ b : Fin l, C i b ^ 2 :=
            Finset.single_le_sum (fun b _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ a : Fin d, ∑ b : Fin l, C a b ^ 2 :=
            Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
              (Finset.mem_univ i)
      _ = ∑ b : Fin l, gramFun C b b := sum_sq_eq_sum_diag_gramFun C
      _ ≤ ∑ _b : Fin l, ‖gramFun C‖ := Finset.sum_le_sum fun b _ ↦
            (le_abs_self _).trans ((norm_le_pi_norm (gramFun C b) b).trans (norm_le_pi_norm _ b))
      _ = (l : ℝ) * ‖gramFun C‖ := by simp
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

private lemma continuous_gramFun {d l : ℕ} :
    Continuous (fun C : Fin d → Fin l → ℝ ↦ gramFun (Matrix.of C)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [gramFun, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]; fun_prop

private lemma isClosed_psdCone (l d : ℕ) : IsClosed (psdCone l d) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u X hu hlim
  choose C hC using hu
  have hM : ∀ᶠ n in Filter.atTop, ‖u n‖ ≤ ‖X‖ + 1 := by
    filter_upwards [hlim (Metric.ball_mem_nhds X zero_lt_one)] with n hn
    have hdist : ‖u n - X‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hn
    calc ‖u n‖ = ‖(u n - X) + X‖ := by abel_nf
      _ ≤ ‖u n - X‖ + ‖X‖ := norm_add_le _ _
      _ ≤ ‖X‖ + 1 := by linarith
  let R : ℝ := Real.sqrt ((l : ℝ) * (‖X‖ + 1))
  have hmem : ∀ᶠ n in Filter.atTop,
      (fun i j ↦ C n i j) ∈ Metric.closedBall (0 : Fin d → Fin l → ℝ) R := by
    filter_upwards [hM] with n hn
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs]
    have hle := norm_le_sqrt_card_mul_norm_gramFun (C n) i j
    rw [← hC n] at hle
    exact hle.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg l)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hmem
  have hcomp : IsCompact (Metric.closedBall (0 : Fin d → Fin l → ℝ) R) :=
    isCompact_closedBall _ _
  obtain ⟨C₀, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun k ↦ hN (k + N) (Nat.le_add_left N k))
  have hlim1 : Filter.Tendsto (fun k ↦ u (φ k + N)) Filter.atTop (𝓝 X) :=
    hlim.comp ((Filter.tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
  have hlim2 : Filter.Tendsto (fun k ↦ u (φ k + N)) Filter.atTop
      (𝓝 (gramFun (Matrix.of C₀))) := by
    have hcomp' := (continuous_gramFun.tendsto C₀).comp hφ_lim
    refine hcomp'.congr fun k ↦ ?_
    exact (hC (φ k + N)).symm
  exact ⟨Matrix.of C₀, tendsto_nhds_unique hlim1 hlim2⟩

private lemma exists_fullRank_factor {d l : ℕ} (C : Matrix (Fin d) (Fin l) ℝ) :
    ∃ (s : ℕ), s ≤ d ∧ gramFun C ∈ psdRankEq l s := by
  let col : Fin l → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 (fun i ↦ C i j)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range col)
  let s : ℕ := Module.finrank ℝ W
  have hs_le : s ≤ d := by
    have := Submodule.finrank_le W
    simpa [s, finrank_euclideanSpace_fin] using this
  let b : OrthonormalBasis (Fin s) ℝ W := stdOrthonormalBasis ℝ W
  let D : Matrix (Fin s) (Fin l) ℝ :=
    Matrix.of fun r j ↦ ⟪(b r : EuclideanSpace ℝ (Fin d)), col j⟫_ℝ
  have hgram : gramFun C = gramFun D := by
    ext i j
    have hi : col i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hj : col j ∈ W := Submodule.subset_span ⟨j, rfl⟩
    have hinner : ⟪(⟨col i, hi⟩ : W), (⟨col j, hj⟩ : W)⟫_ℝ =
        ∑ r : Fin s, ⟪(b r : EuclideanSpace ℝ (Fin d)), col i⟫_ℝ *
          ⟪(b r : EuclideanSpace ℝ (Fin d)), col j⟫_ℝ := by
      have hrepr := b.repr.inner_map_map ⟨col i, hi⟩ ⟨col j, hj⟩
      rw [PiLp.inner_apply] at hrepr
      rw [← hrepr]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [b.repr_apply_apply, RCLike.inner_apply, mul_comm]
    have hcol : ⟪col i, col j⟫_ℝ = gramFun C i j := by
      rw [PiLp.inner_apply]
      simp only [col, gramFun, Matrix.mul_apply, Matrix.transpose_apply, RCLike.inner_apply,
        conj_trivial, mul_comm]
    calc gramFun C i j = ⟪col i, col j⟫_ℝ := hcol.symm
      _ = ⟪(⟨col i, hi⟩ : W), (⟨col j, hj⟩ : W)⟫_ℝ := rfl
      _ = ∑ r : Fin s, ⟪(b r : EuclideanSpace ℝ (Fin d)), col i⟫_ℝ *
            ⟪(b r : EuclideanSpace ℝ (Fin d)), col j⟫_ℝ := hinner
      _ = gramFun D i j := by simp [D, gramFun, Matrix.mul_apply]
  have hDrank : D.rank = s := by
    have hC_eq_s : C.rank = s := by
      let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
      have hrange : LinearMap.range (e.toLinearMap.comp C.mulVecLin) = W := by
        rw [LinearMap.range_comp, Matrix.range_mulVecLin, Submodule.map_span]
        congr 1
        ext v
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
        exact exists_congr fun j ↦ by
          change WithLp.toLp 2 (C.col j) = v ↔ col j = v
          rfl
      have hfin := LinearEquiv.finrank_map_eq e (LinearMap.range C.mulVecLin)
      rw [← LinearMap.range_comp, hrange, Matrix.finrank_range_mulVecLin] at hfin
      exact hfin.symm
    have hrank_eq : D.rank = C.rank := by
      rw [← rank_transpose_mul_self D, ← rank_transpose_mul_self C, ← matrix_of_gramFun D,
        ← matrix_of_gramFun C, hgram]
    omega
  exact ⟨s, hs_le, D, hDrank, hgram⟩

private lemma posDef_exists_transpose_mul_self {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    (hA : A.PosDef) : ∃ R : Matrix (Fin s) (Fin s) ℝ, Rᵀ * R = A := by
  let U : Matrix (Fin s) (Fin s) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℝ)
  let D : Matrix (Fin s) (Fin s) ℝ :=
    Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i))
  refine ⟨D * Uᵀ, ?_⟩
  have hD : Dᵀ * D = Matrix.diagonal (hA.isHermitian.eigenvalues) := by
    ext i j
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [Real.mul_self_sqrt (hA.eigenvalues_pos i).le]
    · simp [hij]
  calc (D * Uᵀ)ᵀ * (D * Uᵀ) = U * (Dᵀ * D) * Uᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (hA.isHermitian.eigenvalues) * Uᵀ := by rw [hD]
    _ = A := by
          have hspec := hA.isHermitian.spectral_theorem
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hspec.symm

end PsdGramHelpers

section SchurCharts

private abbrev SymCoords (s : ℕ) := {p : Fin s × Fin s // p.1 ≤ p.2} → ℝ

private abbrev SchurParam (l s : ℕ) := SymCoords s × (Fin s → Fin (l - s) → ℝ)

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  simp [Nat.choose_succ_succ, add_comm]

private lemma choose_two_add_succ (n : ℕ) : n.choose 2 + (n + 1).choose 2 = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (n + 1).choose 2 + (n + 1 + 1).choose 2
        = (n.choose 2 + (n + 1).choose 2) + (2 * n + 1) := by
          rw [choose_two_succ (n + 1), choose_two_succ n]; ring
      _ = (n + 1) * (n + 1) := by rw [ih]; ring

private lemma gramDim_step {l s : ℕ} (hsl : s ≤ l) :
    s * l - s.choose 2 + (l - s) = (s + 1) * l - (s + 1).choose 2 := by
  have h1 : s.choose 2 ≤ s * s := by have := choose_two_add_succ s; omega
  have h2 : s * s ≤ s * l := Nat.mul_le_mul_left s hsl
  have h3 : (s + 1) * l = s * l + l := by ring
  rw [choose_two_succ, h3]; omega

private lemma gramDim_mono {l a b : ℕ} (hab : a ≤ b) (hbl : b ≤ l) :
    a * l - a.choose 2 ≤ b * l - b.choose 2 := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hstep := gramDim_step (l := l) (by omega : m ≤ l)
    change a * l - a.choose 2 ≤ (m + 1) * l - (m + 1).choose 2; omega

private lemma card_upperTri (s : ℕ) :
    Fintype.card {p : Fin s × Fin s // p.1 ≤ p.2} = (s + 1).choose 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    let e : {p : Fin (s + 1) × Fin (s + 1) // p.1 ≤ p.2} ≃
        {p : Fin s × Fin s // p.1 ≤ p.2} ⊕ Fin (s + 1) :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if h : j.val < s then Sum.inl ⟨⟨⟨i.val, lt_of_le_of_lt hij h⟩, ⟨j.val, h⟩⟩, hij⟩
          else Sum.inr i
        invFun := fun
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨⟨i.castSucc, j.castSucc⟩, hij⟩
          | Sum.inr i => ⟨⟨i, Fin.last s⟩, Fin.le_last i⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          by_cases h : j.val < s
          · simp [h, Fin.castSucc]
          · have hj : j = Fin.last s := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
            subst hj; simp
        right_inv := fun
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => by simp [Fin.castSucc, j.isLt]
          | Sum.inr i => by simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin, choose_two_succ (s + 1)]

private lemma finrank_schurParam {l s : ℕ} (hsl : s ≤ l) :
    Module.finrank ℝ (SchurParam l s) = s * l - s.choose 2 := by
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, card_upperTri,
    Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  have h1 := choose_two_add_succ s
  have h2 : s * (l - s) + s * s = s * l := by rw [← Nat.mul_add, Nat.sub_add_cancel hsl]
  omega

private def symOfCoords {s : ℕ} (a : SymCoords s) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩

private lemma symOfCoords_isSymm {s : ℕ} (a : SymCoords s) : (symOfCoords a).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, symOfCoords, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · have : i = j := le_antisymm h2 h1; subst this; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2

private lemma contDiff_symOfCoords_apply {s : ℕ} (i j : Fin s) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun a : SymCoords s ↦ symOfCoords a i j) := by
  simp only [symOfCoords, Matrix.of_apply]
  split_ifs with h
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {p : Fin s × Fin s // p.1 ≤ p.2} ↦ ℝ)
      ⟨(i, j), h⟩).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {p : Fin s × Fin s // p.1 ≤ p.2} ↦ ℝ)
      ⟨(j, i), le_of_not_ge h⟩).contDiff

private def schurOpen (l s : ℕ) : Set (SchurParam l s) :=
  {z | (symOfCoords z.1).PosDef}

private lemma isOpen_posDef_symCoords (s : ℕ) :
    IsOpen {a : SymCoords s | (symOfCoords a).PosDef} := by
  cases s with
  | zero =>
    have h : {a : SymCoords 0 | (symOfCoords a).PosDef} = Set.univ :=
      Set.eq_univ_of_forall fun a ↦ Matrix.posDef_iff_dotProduct_mulVec.mpr
        ⟨Matrix.isHermitian_iff_isSymm.mpr (symOfCoords_isSymm a),
          fun _ hv ↦ (hv (Subsingleton.elim _ _)).elim⟩
    rw [h]
    exact isOpen_univ
  | succ s =>
    rw [isOpen_iff_mem_nhds]
    intro a₀ ha₀
    let S : Set (Fin (s + 1) → ℝ) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨Pi.single 0 1, ?_⟩
      simp [S, Pi.norm_single]
    let q : SymCoords (s + 1) × (Fin (s + 1) → ℝ) → ℝ :=
      fun av ↦ av.2 ⬝ᵥ (symOfCoords av.1 *ᵥ av.2)
    have hq_cont : Continuous q := by
      have hA : ∀ i j : Fin (s + 1), Continuous (fun av : SymCoords (s + 1) × (Fin (s + 1) → ℝ) ↦
          symOfCoords av.1 i j) := fun i j ↦
        (contDiff_symOfCoords_apply i j).continuous.comp continuous_fst
      simp only [q, dotProduct, Matrix.mulVec]
      fun_prop
    have hq_pos : ∀ v ∈ S, 0 < q (a₀, v) := fun v hv ↦ by
      have hv0 : v ≠ 0 := by
        intro h0
        simp [S, h0] at hv
      have h := ha₀.dotProduct_mulVec_pos hv0
      simpa [q] using h
    have hmin_cont : ContinuousOn (fun v ↦ q (a₀, v)) S :=
      (hq_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨v₀, hv₀S, hv₀min⟩ := hS_comp.exists_isMinOn hS_ne hmin_cont
    set m := q (a₀, v₀)
    have hm : 0 < m := hq_pos v₀ hv₀S
    have hopen_prod : IsOpen (q ⁻¹' Set.Ioi (m / 2)) := isOpen_Ioi.preimage hq_cont
    have hslice : ({a₀} : Set (SymCoords (s + 1))) ×ˢ S ⊆ q ⁻¹' Set.Ioi (m / 2) := by
      rintro ⟨a, v⟩ ⟨ha, hv⟩
      rw [Set.mem_singleton_iff] at ha
      dsimp only at ha
      rw [ha]
      have hge : m ≤ q (a₀, v) := hv₀min hv
      change m / 2 < q (a₀, v)
      linarith
    obtain ⟨U, V, hUo, _, ha₀U, hSV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hS_comp hopen_prod hslice
    have ha₀U' : a₀ ∈ U := ha₀U (Set.mem_singleton a₀)
    refine Filter.mem_of_superset (hUo.mem_nhds ha₀U') fun a ha ↦ ?_
    change (symOfCoords a).PosDef
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (symOfCoords_isSymm a), fun v hv ↦ ?_⟩
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Fin (s + 1) → ℝ := ‖v‖⁻¹ • v
    have huS : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hu_pos : m / 2 < q (a, u) := hUV ⟨ha, hSV huS⟩
    have hscale : q (a, v) = ‖v‖ ^ 2 * q (a, u) := by
      have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
      conv_lhs => rw [hv_eq]
      simp only [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hq_v_pos : 0 < q (a, v) := by
      rw [hscale]
      exact mul_pos (sq_pos_of_pos hnv) (by linarith)
    simpa [q] using hq_v_pos

private lemma isOpen_schurOpen (l s : ℕ) : IsOpen (schurOpen l s) :=
  (isOpen_posDef_symCoords s).preimage continuous_fst

private noncomputable def schurPerm {l s : ℕ} (I : Finset (Fin l)) (hI : I.card = s) :
    Fin l ≃ Fin s ⊕ Fin (l - s) := by
  let e1 : {x : Fin l // x ∈ I} ≃ Fin s := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI])
  let e2 : {x : Fin l // x ∉ I} ≃ Fin (l - s) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI])
  exact (Equiv.sumCompl (fun x : Fin l ↦ x ∈ I)).symm.trans (Equiv.sumCongr e1 e2)

private noncomputable def schurChart {l s : ℕ} (I : Finset (Fin l)) (hI : I.card = s)
    (z : SchurParam l s) : Fin l → Fin l → ℝ :=
  let σ := schurPerm I hI
  let A := symOfCoords z.1; let B := Matrix.of z.2; let E := Bᵀ * A⁻¹ * B
  fun r c ↦ match σ r, σ c with
    | Sum.inl i, Sum.inl j => A i j | Sum.inl i, Sum.inr j => B i j
    | Sum.inr i, Sum.inl j => B j i | Sum.inr i, Sum.inr j => E i j

private noncomputable def schurProj {l s : ℕ} (I : Finset (Fin l)) (hI : I.card = s) :
    (Fin l → Fin l → ℝ) →L[ℝ] SchurParam l s :=
  let σ := schurPerm I hI
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦
        (fun p ↦ X (σ.symm (Sum.inl p.val.1)) (σ.symm (Sum.inl p.val.2)),
         fun i j ↦ X (σ.symm (Sum.inl i)) (σ.symm (Sum.inr j)))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma schurProj_schurChart {l s : ℕ} (I : Finset (Fin l)) (hI : I.card = s)
    (z : SchurParam l s) : schurProj I hI (schurChart I hI z) = z := by
  rcases z with ⟨a, B⟩; ext p
  · simp [schurProj, schurChart, symOfCoords, p.property]
  · simp [schurProj, schurChart]

private lemma contDiff_det_of_contDiff {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : E → Matrix (Fin s) (Fin s) ℝ)
    (hM : ∀ i j, ContDiff ℝ (⊤ : ℕ∞ω) (fun x ↦ M x i j)) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun x ↦ (M x).det) := by
  have hdet : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin s), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin s, M x (σ i) i := by
    ext x; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const ?_
  have hprod : ∀ t : Finset (Fin s),
      ContDiff ℝ (⊤ : ℕ∞ω) (fun x ↦ ∏ i ∈ t, M x (σ i) i) := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simpa using contDiff_const
    | cons a t ha ih => simp only [Finset.prod_cons]; exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

private lemma contDiffOn_symOfCoords_inv_apply {s : ℕ} (i j : Fin s) :
    ContDiffOn ℝ (⊤ : ℕ∞ω) (fun a : SymCoords s ↦ (symOfCoords a)⁻¹ i j)
      {a | (symOfCoords a).PosDef} := by
  have hdet : ContDiff ℝ (⊤ : ℕ∞ω) (fun a : SymCoords s ↦ (symOfCoords a).det) :=
    contDiff_det_of_contDiff symOfCoords contDiff_symOfCoords_apply
  have hadj : ContDiff ℝ (⊤ : ℕ∞ω) (fun a : SymCoords s ↦ (symOfCoords a).adjugate i j) := by
    have heq : (fun a : SymCoords s ↦ (symOfCoords a).adjugate i j) =
        fun a ↦ ((symOfCoords a).updateRow j (Pi.single i (1 : ℝ))).det := by
      ext a
      exact Matrix.adjugate_apply (symOfCoords a) i j
    rw [heq]
    refine contDiff_det_of_contDiff _ fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self]
      exact contDiff_const
    · simp only [Matrix.updateRow_ne hr]
      exact contDiff_symOfCoords_apply r c
  have hinv_eq : ∀ a ∈ {a : SymCoords s | (symOfCoords a).PosDef},
      (symOfCoords a)⁻¹ i j = (symOfCoords a).det⁻¹ * (symOfCoords a).adjugate i j := fun a _ ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine (ContDiffOn.mul (hdet.contDiffOn.inv fun a ha ↦ ?_) hadj.contDiffOn).congr hinv_eq
  exact ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit).ne_zero

private lemma contDiffOn_schurChart {l s : ℕ} (I : Finset (Fin l)) (hI : I.card = s) :
    ContDiffOn ℝ (⊤ : ℕ∞ω) (schurChart I hI) (schurOpen l s) := by
  have hB : ∀ (p : Fin s) (q : Fin (l - s)),
      ContDiff ℝ (⊤ : ℕ∞ω) (fun z : SchurParam l s ↦ z.2 p q) := fun p q ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l - s) ↦ ℝ) q).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ Fin (l - s) → ℝ) p)).contDiff.comp
        contDiff_snd
  rw [contDiffOn_pi]
  intro r
  rw [contDiffOn_pi]
  intro c
  dsimp only [schurChart]
  cases hσr : schurPerm I hI r with
  | inl i =>
    cases hσc : schurPerm I hI c with
    | inl j =>
      exact ((contDiff_symOfCoords_apply i j).comp contDiff_fst).contDiffOn
    | inr j =>
      exact (hB i j).contDiffOn
  | inr i =>
    cases hσc : schurPerm I hI c with
    | inl j =>
      exact (hB j i).contDiffOn
    | inr j =>
      have hE : (fun z : SchurParam l s ↦
          ((Matrix.of z.2)ᵀ * (symOfCoords z.1)⁻¹ * Matrix.of z.2) i j) =
          fun z ↦ ∑ q : Fin s, (∑ p : Fin s, z.2 p i * (symOfCoords z.1)⁻¹ p q) * z.2 q j := by
        ext z
        simp [Matrix.mul_apply]
      rw [hE]
      refine ContDiffOn.sum fun q _ ↦ ContDiffOn.mul ?_ (hB q j).contDiffOn
      refine ContDiffOn.sum fun p _ ↦ ContDiffOn.mul (hB p i).contDiffOn ?_
      exact (contDiffOn_symOfCoords_inv_apply p q).comp contDiff_fst.contDiffOn fun _ hz ↦ hz

private lemma schurChart_mem_psdRankEq {l s : ℕ} (I : Finset (Fin l)) (hI : I.card = s)
    {z : SchurParam l s} (hz : z ∈ schurOpen l s) :
    schurChart I hI z ∈ psdRankEq l s := by
  let σ := schurPerm I hI
  let A := symOfCoords z.1
  let B := Matrix.of z.2
  obtain ⟨R, hR⟩ := posDef_exists_transpose_mul_self hz
  have hR_unit : IsUnit R := by
    have hdet : R.det ^ 2 = A.det := by
      calc R.det ^ 2 = Rᵀ.det * R.det := by rw [sq, Matrix.det_transpose]
        _ = (Rᵀ * R).det := (Matrix.det_mul _ _).symm
        _ = A.det := by rw [hR]
    have hAdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hz.isUnit).ne_zero
    have hRdet : R.det ≠ 0 := fun h0 ↦ hAdet (by rw [← hdet, h0]; norm_num)
    exact (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hRdet)
  have hRT_inv : Rᵀ * (Rᵀ)⁻¹ = 1 := by
    rw [← Matrix.transpose_nonsing_inv, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit), Matrix.transpose_one]
  have hA_inv : A⁻¹ = R⁻¹ * (Rᵀ)⁻¹ := by
    dsimp only [A]
    rw [← hR, Matrix.mul_inv_rev]
  let C : Matrix (Fin s) (Fin l) ℝ :=
    Matrix.of fun p c ↦
      match σ c with
      | Sum.inl j => R p j
      | Sum.inr j => ((Rᵀ)⁻¹ * B) p j
  have hgram : schurChart I hI z = gramFun C := by
    ext r c
    simp only [schurChart, gramFun, Matrix.mul_apply, Matrix.transpose_apply, C, Matrix.of_apply]
    cases hσr : σ r with
    | inl i =>
      cases hσc : σ c with
      | inl j =>
        change A i j = ∑ p : Fin s, R p i * R p j
        dsimp only [A]
        rw [← hR, Matrix.mul_apply]
        simp
      | inr j =>
        change B i j = ∑ p : Fin s, R p i * ((Rᵀ)⁻¹ * B) p j
        have h := congr_fun (congr_fun (show Rᵀ * ((Rᵀ)⁻¹ * B) = B by
          rw [← Matrix.mul_assoc, hRT_inv, Matrix.one_mul]) i) j
        simpa [Matrix.mul_apply] using h.symm
    | inr i =>
      cases hσc : σ c with
      | inl j =>
        change B j i = ∑ p : Fin s, ((Rᵀ)⁻¹ * B) p i * R p j
        have h := congr_fun (congr_fun (show Rᵀ * ((Rᵀ)⁻¹ * B) = B by
          rw [← Matrix.mul_assoc, hRT_inv, Matrix.one_mul]) j) i
        simpa [Matrix.mul_apply, mul_comm] using h.symm
      | inr j =>
        change (Bᵀ * A⁻¹ * B) i j = ∑ p : Fin s, ((Rᵀ)⁻¹ * B) p i * ((Rᵀ)⁻¹ * B) p j
        have h : ((Rᵀ)⁻¹ * B)ᵀ * ((Rᵀ)⁻¹ * B) = Bᵀ * A⁻¹ * B := by
          rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
            Matrix.mul_assoc, ← Matrix.mul_assoc R⁻¹, ← hA_inv, Matrix.mul_assoc]
        have hij := congr_fun (congr_fun h i) j
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at hij
        exact hij.symm
  have hCrank : C.rank = s := by
    have hle : C.rank ≤ s := by
      have h := Submodule.finrank_le (LinearMap.range C.mulVecLin)
      rw [← Matrix.finrank_range_mulVecLin]
      simpa [Module.finrank_fintype_fun_eq_card] using h
    have hge : s ≤ C.rank := by
      rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      refine ⟨(Equiv.refl (Fin s)).toEmbedding,
        (Function.Embedding.inl.trans σ.symm.toEmbedding), ?_⟩
      have hsub : C.submatrix (Equiv.refl (Fin s)).toEmbedding
          (Function.Embedding.inl.trans σ.symm.toEmbedding) = R := by
        ext i j
        simp [C, σ.apply_symm_apply]
      rw [hsub]
      exact ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit).ne_zero
    omega
  exact ⟨C, hCrank, hgram⟩

private lemma schurChart_schurProj_eq_of_gramFun {l s : ℕ} (I : Finset (Fin l)) (hI : I.card = s)
    {C : Matrix (Fin s) (Fin l) ℝ}
    (hpd : schurProj I hI (gramFun C) ∈ schurOpen l s) :
    schurChart I hI (schurProj I hI (gramFun C)) = gramFun C := by
  let σ := schurPerm I hI
  let C1 : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun p j ↦ C p (σ.symm (Sum.inl j))
  let C2 : Matrix (Fin s) (Fin (l - s)) ℝ := Matrix.of fun p j ↦ C p (σ.symm (Sum.inr j))
  have hA : symOfCoords (schurProj I hI (gramFun C)).1 = C1ᵀ * C1 := by
    ext i j
    simp only [symOfCoords, schurProj, Matrix.of_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, gramFun, Matrix.mul_apply, Matrix.transpose_apply, C1]
    split_ifs with hij
    · rfl
    · refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hB : Matrix.of (schurProj I hI (gramFun C)).2 = C1ᵀ * C2 := by
    ext i j
    simp [schurProj, gramFun, Matrix.mul_apply, C1, C2, σ]
  have hC1_det : C1.det ≠ 0 := by
    have hpd' : (C1ᵀ * C1).PosDef := hA ▸ hpd
    have hdet : (C1ᵀ * C1).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hpd'.isUnit).ne_zero
    rw [Matrix.det_mul, Matrix.det_transpose] at hdet
    exact fun h0 ↦ hdet (by rw [h0, mul_zero])
  have hC1_unit : IsUnit C1.det := isUnit_iff_ne_zero.mpr hC1_det
  have hC1T_unit : IsUnit C1ᵀ.det := by rwa [Matrix.det_transpose]
  have hE : (C1ᵀ * C2)ᵀ * (C1ᵀ * C1)⁻¹ * (C1ᵀ * C2) = C2ᵀ * C2 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_inv_rev,
      Matrix.mul_assoc C2ᵀ, Matrix.mul_assoc C2ᵀ, ← Matrix.mul_assoc C1 C1⁻¹,
      Matrix.mul_nonsing_inv C1 hC1_unit, Matrix.one_mul, ← Matrix.mul_assoc (C1ᵀ)⁻¹ C1ᵀ,
      Matrix.nonsing_inv_mul C1ᵀ hC1T_unit, Matrix.one_mul]
  ext r c; dsimp only [schurChart]; rw [hA, hB, hE]
  have hr : σ.symm (σ r) = r := σ.symm_apply_apply r
  have hc : σ.symm (σ c) = c := σ.symm_apply_apply c
  cases hσr : σ r <;> cases hσc : σ c <;>
    simp only [C1, C2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, gramFun] <;>
    rw [← hσr, hr, ← hσc, hc]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma exists_schurChart_of_rank_eq {l s : ℕ} {C : Matrix (Fin s) (Fin l) ℝ}
    (hC : C.rank = s) :
    ∃ (I : Finset (Fin l)) (hI : I.card = s), schurProj I hI (gramFun C) ∈ schurOpen l s := by
  have hge : s ≤ C.rank := hC.ge
  obtain ⟨r, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hge
  let I : Finset (Fin l) := Finset.univ.image c
  have hI : I.card = s := by
    rw [Finset.card_image_of_injective _ c.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨I, hI, ?_⟩
  let σ := schurPerm I hI
  let C1 : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun p j ↦ C p (σ.symm (Sum.inl j))
  have hA : symOfCoords (schurProj I hI (gramFun C)).1 = C1ᵀ * C1 := by
    ext i j
    simp only [symOfCoords, schurProj, Matrix.of_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, gramFun, Matrix.mul_apply, Matrix.transpose_apply, C1]
    split_ifs with hij
    · rfl
    · refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  change (symOfCoords (schurProj I hI (gramFun C)).1).PosDef
  rw [hA, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by simp [Matrix.IsSymm, Matrix.transpose_mul]),
    fun v hv ↦ ?_⟩
  have hperm : ∀ j : Fin s, ∃ k : Fin s, c k = σ.symm (Sum.inl j) := by
    intro j
    have hmem : σ.symm (Sum.inl j) ∈ I := by
      by_cases hm : σ.symm (Sum.inl j) ∈ I
      · exact hm
      · exfalso
        have h1 : schurPerm I hI (σ.symm (Sum.inl j)) = Sum.inl j := σ.apply_symm_apply _
        have h2 : (Equiv.sumCompl (fun x : Fin l ↦ x ∈ I)).symm (σ.symm (Sum.inl j)) =
            Sum.inr ⟨σ.symm (Sum.inl j), hm⟩ := by
          apply (Equiv.sumCompl _).injective
          simp
        rw [schurPerm, Equiv.trans_apply, h2, Equiv.sumCongr_apply, Sum.map_inr] at h1
        cases h1
    simpa [I] using hmem
  choose f hf using hperm
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have h1 := congrArg c h
    rw [hf j₁, hf j₂] at h1
    exact Sum.inl.inj (σ.symm.injective h1)
  let e_col : Equiv.Perm (Fin s) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let e_row : Equiv.Perm (Fin s) :=
    Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective)
  have hsub : C1.submatrix e_row id = (C.submatrix r c).submatrix id e_col := by
    ext i j
    simp [C1, e_row, e_col, hf j]
  have hC1_det : C1.det ≠ 0 := by
    intro h0
    have h1 : (C1.submatrix e_row id).det = 0 := by
      rw [Matrix.det_permute, h0, mul_zero]
    rw [hsub, Matrix.det_permute', mul_eq_zero] at h1
    rcases h1 with hsign | hdet0
    · exact (Units.ne_zero _) (by exact_mod_cast hsign)
    · exact hdet hdet0
  have hC1v : C1 *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det C1).mpr
      (isUnit_iff_ne_zero.mpr hC1_det))
    exact hinj (by rw [h0, Matrix.mulVec_zero])
  have hdot : star v ⬝ᵥ ((C1ᵀ * C1) *ᵥ v) = ∑ p : Fin s, (C1 *ᵥ v) p ^ 2 := by
    calc star v ⬝ᵥ ((C1ᵀ * C1) *ᵥ v) = v ⬝ᵥ (C1ᵀ *ᵥ (C1 *ᵥ v)) := by
            simp [Matrix.mulVec_mulVec]
      _ = (C1 *ᵥ v) ⬝ᵥ (C1 *ᵥ v) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = ∑ p : Fin s, (C1 *ᵥ v) p ^ 2 := by simp [dotProduct, sq]
  rw [hdot]
  obtain ⟨p, hp⟩ : ∃ p, (C1 *ᵥ v) p ≠ 0 := by
    by_contra h
    push Not at h
    exact hC1v (funext h)
  exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨p, Finset.mem_univ p, sq_pos_of_ne_zero hp⟩

private lemma fderiv_schurChart_eq_gramDeriv {l d : ℕ} (I : Finset (Fin l)) (hI : I.card = d)
    {C₀ : Matrix (Fin d) (Fin l) ℝ}
    (hpd : schurProj I hI (gramFun C₀) ∈ schurOpen l d) (v : SchurParam l d) :
    ∃ U : Matrix (Fin d) (Fin l) ℝ,
      fderiv ℝ (schurChart I hI) (schurProj I hI (gramFun C₀)) v =
        fun i j ↦ (Uᵀ * C₀ + C₀ᵀ * U) i j := by
  let σ := schurPerm I hI
  let C1 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun p j ↦ C₀ p (σ.symm (Sum.inl j))
  let C2 : Matrix (Fin d) (Fin (l - d)) ℝ := Matrix.of fun p j ↦ C₀ p (σ.symm (Sum.inr j))
  have hA : symOfCoords (schurProj I hI (gramFun C₀)).1 = C1ᵀ * C1 := by
    ext i j
    simp only [symOfCoords, schurProj, Matrix.of_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, gramFun, Matrix.mul_apply, Matrix.transpose_apply, C1]
    split_ifs with hij
    · rfl
    · refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hC1_det : C1.det ≠ 0 := by
    have hpd' : (C1ᵀ * C1).PosDef := hA ▸ hpd
    have hdet : (C1ᵀ * C1).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hpd'.isUnit).ne_zero
    rw [Matrix.det_mul, Matrix.det_transpose] at hdet
    exact fun h0 ↦ hdet (by rw [h0, mul_zero])
  have hC1T_unit : IsUnit C1ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hC1_det
  let ΔA : Matrix (Fin d) (Fin d) ℝ := symOfCoords v.1
  let ΔB : Matrix (Fin d) (Fin (l - d)) ℝ := Matrix.of v.2
  let U1 : Matrix (Fin d) (Fin d) ℝ := ((1 / 2 : ℝ) • (C1ᵀ)⁻¹) * ΔA
  let U2 : Matrix (Fin d) (Fin (l - d)) ℝ := (C1ᵀ)⁻¹ * (ΔB - U1ᵀ * C2)
  let U : Matrix (Fin d) (Fin l) ℝ :=
    Matrix.of fun p c ↦
      match σ c with
      | Sum.inl j => U1 p j
      | Sum.inr j => U2 p j
  refine ⟨U, ?_⟩
  have hU1_eq : U1ᵀ * C1 + C1ᵀ * U1 = ΔA := by
    have h1 : C1ᵀ * U1 = (1 / 2 : ℝ) • ΔA := by
      simp only [U1, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv C1ᵀ hC1T_unit, Matrix.one_mul]
    have h2 : U1ᵀ * C1 = (1 / 2 : ℝ) • ΔA := by
      have ht := congrArg Matrix.transpose h1
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
        (symOfCoords_isSymm v.1).eq] at ht
    rw [h2, h1, ← add_smul]; norm_num
  have hU2_eq : U1ᵀ * C2 + C1ᵀ * U2 = ΔB := by
    simp only [U2, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv C1ᵀ hC1T_unit, Matrix.one_mul,
      add_sub_cancel]
  have hproj_U : schurProj I hI (fun i j ↦ (Uᵀ * C₀ + C₀ᵀ * U) i j) = v := by
    rcases v with ⟨va, vB⟩
    apply Prod.ext
    · ext p
      change (Uᵀ * C₀ + C₀ᵀ * U) (σ.symm (Sum.inl p.val.1)) (σ.symm (Sum.inl p.val.2)) = va p
      have hterm : (Uᵀ * C₀ + C₀ᵀ * U) (σ.symm (Sum.inl p.val.1)) (σ.symm (Sum.inl p.val.2)) =
          (U1ᵀ * C1 + C1ᵀ * U1) p.val.1 p.val.2 := by
        simp [U, C1, Matrix.mul_apply, Function.swap, σ.apply_symm_apply]
      rw [hterm, hU1_eq]; simp [ΔA, symOfCoords, p.property]
    · ext i j
      change (Uᵀ * C₀ + C₀ᵀ * U) (σ.symm (Sum.inl i)) (σ.symm (Sum.inr j)) = vB i j
      have hterm : (Uᵀ * C₀ + C₀ᵀ * U) (σ.symm (Sum.inl i)) (σ.symm (Sum.inr j)) =
          (U1ᵀ * C2 + C1ᵀ * U2) i j := by
        simp [U, C1, C2, Matrix.mul_apply, Function.swap, σ.apply_symm_apply]
      rw [hterm, hU2_eq]; rfl
  let γ : ℝ → (Fin l → Fin l → ℝ) := fun t ↦ gramFun (C₀ + t • U)
  have hγ_fderiv : HasFDerivAt γ
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((Uᵀ * C₀ + C₀ᵀ * U) i j)) 0 := by
    rw [hasFDerivAt_pi]; intro i; rw [hasFDerivAt_pi]; intro j
    have hexp : (fun t : ℝ ↦ γ t i j) =
        fun t ↦ (C₀ᵀ * C₀) i j + t * (Uᵀ * C₀ + C₀ᵀ * U) i j + t * t * (Uᵀ * U) i j := by
      ext t
      simp only [γ, gramFun, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ γ t i j) ((Uᵀ * C₀ + C₀ᵀ * U) i j) 0 := by
      rw [hexp]
      have h1 := ((hasDerivAt_const (0 : ℝ) ((C₀ᵀ * C₀) i j)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const ((Uᵀ * C₀ + C₀ᵀ * U) i j))).add
        (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const ((Uᵀ * U) i j))
      convert h1 using 1
      · funext t; simp [Pi.add_apply, Pi.mul_apply]
      · simp
    exact hd.hasFDerivAt
  have hγ_deriv : HasDerivAt γ (fun i j ↦ (Uᵀ * C₀ + C₀ᵀ * U) i j) 0 := by
    have h := hγ_fderiv.hasDerivAt
    have heq : (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((Uᵀ * C₀ + C₀ᵀ * U) i j)) 1 =
        fun i j ↦ (Uᵀ * C₀ + C₀ᵀ * U) i j := by ext i j; simp
    rwa [heq] at h
  have hγ_cont : ContinuousAt γ 0 := hγ_deriv.continuousAt
  have hγ0 : γ 0 = gramFun C₀ := by simp [γ]
  have hev_open : ∀ᶠ t in 𝓝 (0 : ℝ), schurProj I hI (γ t) ∈ schurOpen l d :=
    ((schurProj I hI).continuous.continuousAt.comp hγ_cont).preimage_mem_nhds
      ((isOpen_schurOpen l d).mem_nhds (by simpa [hγ0] using hpd))
  have hev_eq : γ =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ schurChart I hI (schurProj I hI (γ t))) := by
    filter_upwards [hev_open] with t ht using (schurChart_schurProj_eq_of_gramFun I hI ht).symm
  have hchart_diff : HasFDerivAt (schurChart I hI)
      (fderiv ℝ (schurChart I hI) (schurProj I hI (gramFun C₀)))
      (schurProj I hI (gramFun C₀)) := by
    have hc := (contDiffOn_schurChart I hI).contDiffAt ((isOpen_schurOpen l d).mem_nhds hpd)
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hproj_deriv : HasDerivAt (fun t ↦ schurProj I hI (γ t)) v 0 := by
    have h := (schurProj I hI).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_deriv
    rwa [hproj_U] at h
  have hcomp_deriv : HasDerivAt (fun t ↦ schurChart I hI (schurProj I hI (γ t)))
      (fderiv ℝ (schurChart I hI) (schurProj I hI (gramFun C₀)) v) 0 := by
    have hchart_diff' : HasFDerivAt (schurChart I hI)
        (fderiv ℝ (schurChart I hI) (schurProj I hI (gramFun C₀)))
        (schurProj I hI (γ 0)) := by rwa [hγ0]
    exact hchart_diff'.comp_hasDerivAt (0 : ℝ) hproj_deriv
  exact (hγ_deriv.congr_of_eventuallyEq hev_eq.symm).unique hcomp_deriv |>.symm

end SchurCharts

section ParityObstruction

private lemma exists_pos_cone_bound {d l : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (Fin l → Fin l → ℝ) →ₗ[ℝ] H)
    (hker : ∀ C : Matrix (Fin d) (Fin l) ℝ, L (gramFun C) = 0 → Cᵀ * C = 0)
    (C₀ : Matrix (Fin d) (Fin l) ℝ) (hC₀_ne : gramFun C₀ ≠ 0) :
    ∃ c > 0, ∀ X ∈ psdCone l d, c * ‖X‖ ≤ ‖L X‖ := by
  let S : Set (Fin l → Fin l → ℝ) := psdCone l d ∩ Metric.sphere 0 1
  have hS_comp : IsCompact S := (isCompact_sphere 0 1).inter_left (isClosed_psdCone l d)
  have hS_ne : S.Nonempty := by
    have hn : 0 < ‖gramFun C₀‖ := norm_pos_iff.mpr hC₀_ne
    refine ⟨‖gramFun C₀‖⁻¹ • gramFun C₀,
      smul_mem_psdCone ⟨C₀, rfl⟩ (inv_nonneg.mpr hn.le), ?_⟩
    simp [norm_smul, inv_mul_cancel₀ hn.ne']
  have hL_cont : Continuous (fun X ↦ ‖L X‖) :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  obtain ⟨Xₘ, hXₘS, hXₘmin⟩ := hS_comp.exists_isMinOn hS_ne hL_cont.continuousOn
  have hXₘ_pos : 0 < ‖L Xₘ‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    rcases hXₘS.1 with ⟨C, rfl⟩
    have hC0 := hker C h0
    have hX0 : gramFun C = 0 := by ext i j; simp [gramFun, hC0]
    have hnorm1 : ‖gramFun C‖ = 1 := by simpa using hXₘS.2
    rw [hX0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  refine ⟨‖L Xₘ‖, hXₘ_pos, fun X hX ↦ ?_⟩
  by_cases hX0 : X = 0
  · simp [hX0]
  · have hn : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    have hmem : ‖X‖⁻¹ • X ∈ S :=
      ⟨smul_mem_psdCone hX (inv_nonneg.mpr hn.le), by
        simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
    have hle : ‖L Xₘ‖ ≤ ‖L (‖X‖⁻¹ • X)‖ := hXₘmin hmem
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)] at hle
    calc ‖L Xₘ‖ * ‖X‖ ≤ (‖X‖⁻¹ * ‖L X‖) * ‖X‖ :=
            mul_le_mul_of_nonneg_right hle hn.le
      _ = ‖L X‖ := by field_simp [hn.ne']

private lemma isClosed_image_psdCone {d l : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (Fin l → Fin l → ℝ) →ₗ[ℝ] H) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ X ∈ psdCone l d, c * ‖X‖ ≤ ‖L X‖) :
    IsClosed (L '' psdCone l d) := by
  rw [← isSeqClosed_iff_isClosed]
  intro y y₀ hy hlim
  choose X hX_mem hLX using hy
  have hM : ∀ᶠ n in Filter.atTop, ‖y n‖ ≤ ‖y₀‖ + 1 := by
    filter_upwards [hlim (Metric.ball_mem_nhds y₀ zero_lt_one)] with n hn
    have hdist : ‖y n - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hn
    have htri := norm_add_le (y n - y₀) y₀
    rw [sub_add_cancel] at htri
    linarith
  have hmem : ∀ᶠ n in Filter.atTop,
      X n ∈ Metric.closedBall (0 : Fin l → Fin l → ℝ) ((‖y₀‖ + 1) / c) := by
    filter_upwards [hM] with n hn
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hbound (X n) (hX_mem n)
    rw [hLX n] at h1
    rw [le_div_iff₀ hc, mul_comm]
    exact h1.trans hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hmem
  obtain ⟨X₀, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Fin l → Fin l → ℝ) ((‖y₀‖ + 1) / c)).tendsto_subseq
      (fun k ↦ hN (k + N) (Nat.le_add_left N k))
  have hX₀_mem : X₀ ∈ psdCone l d :=
    (isClosed_psdCone l d).mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun k ↦ hX_mem _)
  have hlim1 : Filter.Tendsto (fun k ↦ y (φ k + N)) Filter.atTop (𝓝 y₀) :=
    hlim.comp ((Filter.tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
  have hlim2 : Filter.Tendsto (fun k ↦ y (φ k + N)) Filter.atTop (𝓝 (L X₀)) := by
    have h := (L.continuous_of_finiteDimensional.tendsto X₀).comp hφ_lim
    exact h.congr fun k ↦ hLX (φ k + N)
  exact ⟨X₀, hX₀_mem, tendsto_nhds_unique hlim2 hlim1⟩

private lemma isCompact_psdCone_inter_preimage {d l : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (Fin l → Fin l → ℝ) →ₗ[ℝ] H) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ X ∈ psdCone l d, c * ‖X‖ ≤ ‖L X‖) {K : Set H} (hK : IsCompact K) :
    IsCompact (psdCone l d ∩ L ⁻¹' K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : H)
  have hclosed : IsClosed (psdCone l d ∩ L ⁻¹' K) :=
    (isClosed_psdCone l d).inter (hK.isClosed.preimage L.continuous_of_finiteDimensional)
  have hsub : psdCone l d ∩ L ⁻¹' K ⊆ Metric.closedBall 0 (max R 0 / c) := by
    rintro X ⟨hX, hLX⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hbound X hX
    have h2 : ‖L X‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hLX
    rw [le_div_iff₀ hc, mul_comm]
    exact h1.trans (h2.trans (le_max_left _ _))
  exact (isCompact_closedBall 0 (max R 0 / c)).of_isClosed_subset hclosed hsub

/-- **Parity obstruction for linear projections of low-rank PSD Gram cones.**
Let $1 \le d < \ell$ and let $L \colon \mathbb{R}^{\ell \times \ell} \to H$ be a linear map into
a real inner product space of dimension $D = d\ell - \binom{d}{2}$. If $L$ kills no nonzero Gram
matrix $C^\top C$ ($C \in \mathbb{R}^{d \times \ell}$), is non-surjective on the Gram cone
$\{C^\top C\}$, and attains $L(C_0^\top C_0)$ uniquely and regularly at a rank-$d$ matrix $C_0$,
then a contradiction follows from Sard's theorem and the even-boundary-cardinality theorem for
compact $1$-manifolds with boundary. -/
theorem not_unique_preimage_psdGram_linearMap {d l : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (hd : 1 ≤ d) (hl : d < l)
    (hH : Module.finrank ℝ H = d * l - d.choose 2)
    (L : (Fin l → Fin l → ℝ) →ₗ[ℝ] H)
    (hker : ∀ C : Matrix (Fin d) (Fin l) ℝ,
      L (fun i j ↦ (Cᵀ * C) i j) = 0 → Cᵀ * C = 0)
    (C₀ : Matrix (Fin d) (Fin l) ℝ) (hC₀ : C₀.rank = d)
    (huniq : ∀ C : Matrix (Fin d) (Fin l) ℝ,
      L (fun i j ↦ (Cᵀ * C) i j) = L (fun i j ↦ (C₀ᵀ * C₀) i j) → Cᵀ * C = C₀ᵀ * C₀)
    (hreg : ∀ U : Matrix (Fin d) (Fin l) ℝ,
      L (fun i j ↦ (Uᵀ * C₀ + C₀ᵀ * U) i j) = 0 → Uᵀ * C₀ + C₀ᵀ * U = 0)
    (y₁ : H) (hy₁ : ∀ C : Matrix (Fin d) (Fin l) ℝ,
      L (fun i j ↦ (Cᵀ * C) i j) ≠ y₁) :
    False := by
  classical
  let X₀ : Fin l → Fin l → ℝ := gramFun C₀
  let y₀ : H := L X₀
  have hX₀_ne : X₀ ≠ 0 := by
    intro h0
    have hM0 : C₀ᵀ * C₀ = 0 := by
      rw [← matrix_of_gramFun C₀]
      ext i j; exact congr_fun (congr_fun h0 i) j
    have hr : (C₀ᵀ * C₀).rank = 0 := by rw [hM0, Matrix.rank_zero]
    rw [rank_transpose_mul_self, hC₀] at hr
    omega
  obtain ⟨c, hc_pos, hbound⟩ := exists_pos_cone_bound L hker C₀ hX₀_ne
  have hclosed_img : IsClosed (L '' psdCone l d) := isClosed_image_psdCone L hc_pos hbound
  -- Step 1: Local diffeomorphism at X₀ in a Schur chart I₀.
  obtain ⟨I₀, hI₀, hz₀_open⟩ := exists_schurChart_of_rank_eq hC₀
  let z₀ : SchurParam l d := schurProj I₀ hI₀ X₀
  let F₀ : SchurParam l d → H := fun z ↦ L (schurChart I₀ hI₀ z)
  have hF₀_smooth : ContDiffOn ℝ (⊤ : ℕ∞ω) F₀ (schurOpen l d) :=
    (L.toContinuousLinearMap.contDiff).comp_contDiffOn (contDiffOn_schurChart I₀ hI₀)
  have hF₀_inj : Function.Injective (fderiv ℝ F₀ z₀) := by
    have hdiff_chart : DifferentiableAt ℝ (schurChart I₀ hI₀) z₀ :=
      ((contDiffOn_schurChart I₀ hI₀).contDiffAt
        ((isOpen_schurOpen l d).mem_nhds hz₀_open)).differentiableAt (by simp)
    have hfderiv_F₀ : fderiv ℝ F₀ z₀ =
        L.toContinuousLinearMap.comp (fderiv ℝ (schurChart I₀ hI₀) z₀) :=
      (L.toContinuousLinearMap.hasFDerivAt.comp z₀ hdiff_chart.hasFDerivAt).fderiv
    have hfderiv_proj : (schurProj I₀ hI₀).comp (fderiv ℝ (schurChart I₀ hI₀) z₀) =
        ContinuousLinearMap.id ℝ (SchurParam l d) := by
      have hid : (schurProj I₀ hI₀ ∘ schurChart I₀ hI₀) = id :=
        funext (schurProj_schurChart I₀ hI₀)
      have hcomp := ((schurProj I₀ hI₀).hasFDerivAt.comp z₀ hdiff_chart.hasFDerivAt).fderiv
      change fderiv ℝ (schurProj I₀ hI₀ ∘ schurChart I₀ hI₀) z₀ = _ at hcomp
      rw [hid, fderiv_id] at hcomp
      exact hcomp.symm
    change Function.Injective (fderiv ℝ F₀ z₀).toLinearMap
    rw [← LinearMap.ker_eq_bot (f := (fderiv ℝ F₀ z₀).toLinearMap), Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    obtain ⟨U, hU⟩ := fderiv_schurChart_eq_gramDeriv I₀ hI₀ hz₀_open v
    have hLU : L (fun i j ↦ (Uᵀ * C₀ + C₀ᵀ * U) i j) = 0 := by
      have hv' : (fderiv ℝ F₀ z₀) v = 0 := hv
      rw [hfderiv_F₀, ContinuousLinearMap.comp_apply, hU] at hv'
      exact hv'
    have hU0 : Uᵀ * C₀ + C₀ᵀ * U = 0 := hreg U hLU
    have hchart0 : fderiv ℝ (schurChart I₀ hI₀) z₀ v = 0 := by rw [hU, hU0]; rfl
    have hv0 := congrArg (fun f : SchurParam l d →L[ℝ] SchurParam l d ↦ f v) hfderiv_proj
    simp only [ContinuousLinearMap.comp_apply, hchart0, map_zero,
      ContinuousLinearMap.id_apply] at hv0
    exact hv0.symm
  have hF₀_bij : Function.Bijective (fderiv ℝ F₀ z₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_schurParam hl.le, hH])).mp hF₀_inj |> fun hsurj ↦ ⟨hF₀_inj, hsurj⟩
  let eF₀ : SchurParam l d ≃L[ℝ] H :=
    (LinearEquiv.ofBijective (fderiv ℝ F₀ z₀).toLinearMap hF₀_bij).toContinuousLinearEquiv
  obtain ⟨e₀, he₀_eq, hz₀_src, he₀_sub, _⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hF₀_smooth (isOpen_schurOpen l d) hz₀_open
      (by simp) (e := eF₀) (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hy₀_tgt : y₀ ∈ e₀.target := by
    have h1 : e₀ z₀ = y₀ := by
      rw [he₀_eq]
      dsimp only [F₀, y₀, z₀]
      rw [schurChart_schurProj_eq_of_gramFun I₀ hI₀ hz₀_open]
    rw [← h1]
    exact e₀.map_source hz₀_src
  -- Step 2: Ball B(y₀, ε₀) where psdCone preimages are unique and equal schurChart(e₀.symm y).
  have hball0 : ∃ ε₀ > 0, Metric.ball y₀ ε₀ ⊆ e₀.target ∧
      ∀ X ∈ psdCone l d, L X ∈ Metric.ball y₀ ε₀ → X = schurChart I₀ hI₀ (e₀.symm (L X)) := by
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp e₀.open_target y₀ hy₀_tgt
    by_contra hcontra
    push Not at hcontra
    have hex : ∀ n : ℕ, ∃ X ∈ psdCone l d,
        L X ∈ Metric.ball y₀ (r₀ / (n + 1 : ℝ)) ∧ X ≠ schurChart I₀ hI₀ (e₀.symm (L X)) := by
      intro n
      have hε : 0 < r₀ / (n + 1 : ℝ) := div_pos hr₀ (by positivity)
      have hsub : Metric.ball y₀ (r₀ / (n + 1 : ℝ)) ⊆ e₀.target :=
        (Metric.ball_subset_ball (div_le_self hr₀.le (by linarith))).trans hr₀_sub
      exact hcontra (r₀ / (n + 1 : ℝ)) hε hsub
    choose Xn hXn_cone hXn_ball hXn_ne using hex
    have hLX_lim : Filter.Tendsto (fun n ↦ L (Xn n)) Filter.atTop (𝓝 y₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (r₀ / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : dist (L (Xn n)) y₀ < r₀ / (n + 1 : ℝ) := hXn_ball n
      have h2 : r₀ / (n + 1 : ℝ) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h3 : r₀ / ε < (n + 1 : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
        exact (div_lt_iff₀ hε).mp h3 |> fun h' ↦ by linarith
      exact h1.trans h2
    have hK_comp : IsCompact (Metric.closedBall y₀ r₀) := isCompact_closedBall _ _
    have hXn_in : ∀ n, Xn n ∈ psdCone l d ∩ L ⁻¹' Metric.closedBall y₀ r₀ := fun n ↦
      ⟨hXn_cone n, Metric.ball_subset_closedBall
        ((Metric.ball_subset_ball (div_le_self hr₀.le (by linarith))) (hXn_ball n))⟩
    obtain ⟨Xstar, hXstar_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_psdCone_inter_preimage L hc_pos hbound hK_comp).tendsto_subseq hXn_in
    have hLXstar_eq : L Xstar = y₀ := by
      have h1 := (L.continuous_of_finiteDimensional.tendsto Xstar).comp hφ_lim
      have h2 := hLX_lim.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hXstar_eq : Xstar = X₀ := by
      rcases hXstar_mem.1 with ⟨C, rfl⟩
      have hCeq := huniq C hLXstar_eq
      ext i j; exact congr_fun (congr_fun hCeq i) j
    rw [hXstar_eq] at hφ_lim
    have hev_src : ∀ᶠ k in Filter.atTop, schurProj I₀ hI₀ (Xn (φ k)) ∈ e₀.source :=
      ((schurProj I₀ hI₀).continuous.tendsto X₀).comp hφ_lim |>.eventually
        (e₀.open_source.mem_nhds hz₀_src)
    obtain ⟨k, hk⟩ := hev_src.exists
    rcases hXn_cone (φ k) with ⟨Ck, hCk⟩
    have hopen_k : schurProj I₀ hI₀ (gramFun Ck) ∈ schurOpen l d := by
      rw [← hCk]; exact he₀_sub hk
    have hchart_k : Xn (φ k) = schurChart I₀ hI₀ (schurProj I₀ hI₀ (Xn (φ k))) := by
      rw [hCk, schurChart_schurProj_eq_of_gramFun I₀ hI₀ hopen_k]
    have he₀_apply : e₀ (schurProj I₀ hI₀ (Xn (φ k))) = L (Xn (φ k)) := by
      rw [he₀_eq]; dsimp only [F₀]; rw [← hchart_k]
    have hinv_k : schurProj I₀ hI₀ (Xn (φ k)) = e₀.symm (L (Xn (φ k))) := by
      rw [← he₀_apply, e₀.left_inv hk]
    exact hXn_ne (φ k) (by rw [← hinv_k]; exact hchart_k)
  obtain ⟨ε₀, hε₀, hball0_sub, hball0_uniq⟩ := hball0
  -- Step 3: Open ball around y₁ disjoint from L '' psdCone l d.
  have hy₁_notMem : y₁ ∉ L '' psdCone l d := by
    rintro ⟨X, ⟨C, rfl⟩, hLX⟩
    exact hy₁ C hLX
  obtain ⟨ε₁, hε₁, hball1_disj⟩ :=
    Metric.isOpen_iff.mp hclosed_img.isOpen_compl y₁ hy₁_notMem
  have hv₀_ne : y₁ - y₀ ≠ 0 := by
    intro h0
    have heq : y₁ = y₀ := sub_eq_zero.mp h0
    exact hy₁_notMem ⟨X₀, ⟨C₀, rfl⟩, heq.symm⟩
  -- Step 4: Orthogonal projection π : H →L[ℝ] P along v₀ := y₁ - y₀ and Sard regular value w ∈ P.
  let v₀ : H := y₁ - y₀
  let P : Submodule ℝ H := (Submodule.span ℝ {v₀})ᗮ
  let π : H →L[ℝ] P := P.orthogonalProjectionOnto
  let tCoord : H →L[ℝ] ℝ := (1 / ‖v₀‖ ^ 2) • innerSL ℝ v₀
  have hv₀_norm : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀_ne
  have hπ_v₀ : π v₀ = 0 := by
    have hv₀_mem : v₀ ∈ Submodule.span ℝ {v₀} := Submodule.subset_span (Set.mem_singleton v₀)
    have horth : ∀ u ∈ P, ⟪u, v₀⟫_ℝ = 0 := fun u hu ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hu v₀ hv₀_mem
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
      ((Submodule.mem_orthogonal P v₀).mpr horth)
  have ht_v₀ : tCoord v₀ = 1 := by
    simp only [tCoord, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, one_div]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hv₀_norm)
  have ht_P : ∀ u : P, tCoord (u : H) = 0 := fun u ↦ by
    simp only [tCoord, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    have h0 : ⟪v₀, (u : H)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp u.property v₀ (Submodule.subset_span (Set.mem_singleton v₀))
    rw [h0, mul_zero]
  have hdecomp : ∀ y : H, y = (π y : H) + tCoord y • v₀ := fun y ↦ by
    have hsub : y - (π y : H) ∈ Pᗮ := Submodule.sub_starProjection_mem_orthogonal y
    rw [Submodule.orthogonal_orthogonal] at hsub
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hsub
    have h1 : y = (π y : H) + a • v₀ := sub_eq_iff_eq_add'.mp ha.symm
    have ha_eq : tCoord y = a := by
      conv_lhs => rw [h1]
      rw [map_add, ht_P, zero_add, map_smul, ht_v₀, smul_eq_mul, mul_one]
    rwa [ha_eq]
  have hD_ge2 : 2 ≤ d * l - d.choose 2 := by
    have h1 := gramDim_mono (l := l) hd hl.le
    have h2 : 1 * l - (1 : ℕ).choose 2 = l := by simp
    omega
  have hfinP : Module.finrank ℝ P = d * l - d.choose 2 - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    rw [finrank_span_singleton hv₀_ne, hH] at hadd
    change 1 + Module.finrank ℝ P = _ at hadd; omega
  -- Choose a Borel Haar measure on P and pick w ∈ B_P(π y₀, min ε₀ ε₁) avoiding all bad sets.
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  let ν : MeasureTheory.Measure P := MeasureTheory.Measure.addHaar
  let ε : ℝ := min ε₀ ε₁
  have hε_pos : 0 < ε := lt_min hε₀ hε₁
  let BadLow : Set P :=
    ⋃ (s : Fin d) (I : {I : Finset (Fin l) // I.card = s.val}),
      (fun z ↦ π (L (schurChart I.val I.property z))) '' schurOpen l s.val
  let BadCrit : Set P :=
    ⋃ (I : {I : Finset (Fin l) // I.card = d}),
      (fun z ↦ π (L (schurChart I.val I.property z))) ''
        (schurOpen l d ∩ {z | ¬ Function.Surjective
          (fderiv ℝ (fun z' ↦ π (L (schurChart I.val I.property z'))) z)})
  have hBadLow_null : ν BadLow = 0 := by
    refine MeasureTheory.measure_iUnion_null fun s ↦ MeasureTheory.measure_iUnion_null fun I ↦ ?_
    have hdiff : DifferentiableOn ℝ (fun z ↦ π (L (schurChart I.val I.property z)))
      (schurOpen l s.val) :=
      ((π.comp L.toContinuousLinearMap).contDiff.comp_contDiffOn
        (contDiffOn_schurChart I.val I.property)).differentiableOn (by simp)
    have hdim : Module.finrank ℝ (SchurParam l s.val) < Module.finrank ℝ P := by
      rw [finrank_schurParam (s.isLt.trans hl).le, hfinP]
      have hstep := gramDim_step (l := l) (s.isLt.trans hl).le
      have hmono := gramDim_mono (l := l) (show s.val + 1 ≤ d by omega) hl.le
      have hs_lt : s.val < d := s.isLt
      omega
    exact hdiff.addHaar_image_eq_zero_of_finrank_lt_finrank ν hdim
  have hBadCrit_null : ν BadCrit = 0 := by
    refine MeasureTheory.measure_iUnion_null fun I ↦ ?_
    have hsm : ∀ z ∈ schurOpen l d,
        ContDiffAt ℝ (⊤ : ℕ∞ω) (fun z' ↦ π (L (schurChart I.val I.property z'))) z := fun z hz ↦
      ((π.comp L.toContinuousLinearMap).contDiff.comp_contDiffOn
        (contDiffOn_schurChart I.val I.property)).contDiffAt ((isOpen_schurOpen l d).mem_nhds hz)
    exact TauCeti.addHaar_image_criticalPoints_eq_zero ν hsm (by simp)
  have hBad_null : ν (BadLow ∪ BadCrit) = 0 :=
    MeasureTheory.measure_union_null hBadLow_null hBadCrit_null
  have hballP_pos : 0 < ν (Metric.ball (π y₀) ε) :=
    Metric.isOpen_ball.measure_pos ν ⟨π y₀, Metric.mem_ball_self hε_pos⟩
  obtain ⟨w, hw_ball, hw_notBad⟩ : ∃ w ∈ Metric.ball (π y₀) ε, w ∉ BadLow ∪ BadCrit := by
    by_contra h
    push Not at h
    have h0 : ν (Metric.ball (π y₀) ε) = 0 := MeasureTheory.measure_mono_null h hBad_null
    exact hballP_pos.ne' h0
  -- Step 5: Define the shifted line segment [y₀', y₁'] over w and its preimage C.
  let shift : H := ((w - π y₀ : P) : H)
  let y₀' : H := y₀ + shift; let y₁' : H := y₀' + v₀
  have hshift_norm : ‖shift‖ < ε := by simpa [shift, Metric.mem_ball, dist_eq_norm] using hw_ball
  have hy₀'_ball : y₀' ∈ Metric.ball y₀ ε₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [y₀', add_sub_cancel_left] using hshift_norm.trans_le (min_le_left ε₀ ε₁)
  have hy₁'_ball : y₁' ∈ Metric.ball y₁ ε₁ := by
    rw [Metric.mem_ball, dist_eq_norm, show y₁' - y₁ = shift by dsimp only [y₁', y₀', v₀]; abel]
    exact hshift_norm.trans_le (min_le_right ε₀ ε₁)
  have hπ_y₀' : π y₀' = w := by
    have hπ_shift : π shift = w - π y₀ := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
    simp [y₀', map_add, hπ_shift]
  have hy_line_iff : ∀ y : H, (∃ t ∈ Set.Icc (0 : ℝ) 1, y = y₀' + t • v₀) ↔
      π y = w ∧ tCoord (y - y₀') ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    refine ⟨fun ⟨t, ht, hy⟩ ↦ ?_, fun ⟨hπy, hty⟩ ↦ ⟨tCoord (y - y₀'), hty, ?_⟩⟩
    · refine ⟨by rw [hy, map_add, hπ_y₀', map_smul, hπ_v₀, smul_zero, add_zero], ?_⟩
      simpa [hy, add_sub_cancel_left, map_smul, ht_v₀] using ht
    · have hd := hdecomp (y - y₀')
      have hπ0 : π (y - y₀') = 0 := by rw [map_sub, hπy, hπ_y₀', sub_self]
      rw [hπ0, Submodule.coe_zero, zero_add] at hd; exact eq_add_of_sub_eq' hd
  let Kseg : Set H := (fun t : ℝ ↦ y₀' + t • v₀) '' Set.Icc (0 : ℝ) 1
  have hKseg_comp : IsCompact Kseg :=
    isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  let Cset : Set (Fin l → Fin l → ℝ) := psdCone l d ∩ L ⁻¹' Kseg
  have hCset_comp : IsCompact Cset := isCompact_psdCone_inter_preimage L hc_pos hbound hKseg_comp
  let _ : CompactSpace Cset := isCompact_iff_compactSpace.mp hCset_comp
  have hCset_rank : ∀ X : Cset, X.val ∈ psdRankEq l d := by
    intro ⟨X, hXcone, hXL⟩; rcases hXcone with ⟨C, rfl⟩
    obtain ⟨s, hs_le, D, hDrank, hgram⟩ := exists_fullRank_factor C
    by_cases hsd : s = d
    · subst hsd; exact ⟨D, hDrank, hgram⟩
    · exfalso
      obtain ⟨I, hI, hopen⟩ := exists_schurChart_of_rank_eq hDrank
      have hπLX : π (L (gramFun C)) = w :=
        ((hy_line_iff _).mp (by rcases hXL with ⟨t, ht, hEq⟩; exact ⟨t, ht, hEq.symm⟩)).1
      refine hw_notBad (Or.inl (Set.mem_iUnion.mpr ⟨⟨s, lt_of_le_of_ne hs_le hsd⟩,
        Set.mem_iUnion.mpr ⟨⟨I, hI⟩, ⟨schurProj I hI (gramFun D), hopen, ?_⟩⟩⟩))
      dsimp only; rw [schurChart_schurProj_eq_of_gramFun I hI hopen, ← hgram, hπLX]
  have hCset_t_mem : ∀ X : Cset, tCoord (L X.val - y₀') ∈ Set.Icc (0 : ℝ) 1 := fun X ↦
    ((hy_line_iff _).mp (by rcases X.property.2 with ⟨t, ht, hEq⟩; exact ⟨t, ht, hEq.symm⟩)).2
  have hCset_π : ∀ X : Cset, π (L X.val) = w := fun X ↦
    ((hy_line_iff _).mp (by rcases X.property.2 with ⟨t, ht, hEq⟩; exact ⟨t, ht, hEq.symm⟩)).1
  have hCset_t_lt_one : ∀ X : Cset, tCoord (L X.val - y₀') < 1 := fun X ↦ by
    refine lt_of_le_of_ne (hCset_t_mem X).2 fun h1 ↦ ?_
    have hLX : L X.val = y₁' := by
      rcases (hy_line_iff (L X.val)).mpr ⟨hCset_π X, hCset_t_mem X⟩ with ⟨t, _, hEq⟩
      have ht : t = 1 := by
        simpa [h1, add_sub_cancel_left, map_smul, ht_v₀] using
          (congrArg (fun y ↦ tCoord (y - y₀')) hEq).symm
      rw [hEq, ht, one_smul]
    exact hball1_disj hy₁'_ball ⟨X.val, X.property.1, hLX⟩
  let X₀'val : Fin l → Fin l → ℝ := schurChart I₀ hI₀ (e₀.symm y₀')
  have hX₀'_mem_cone : X₀'val ∈ psdCone l d := by
    have hsrc := e₀.map_target (hball0_sub hy₀'_ball)
    obtain ⟨C, _, hC⟩ := schurChart_mem_psdRankEq I₀ hI₀ (he₀_sub hsrc)
    exact ⟨C, hC⟩
  have hLX₀' : L X₀'val = y₀' := by
    have h := e₀.right_inv (hball0_sub hy₀'_ball); rwa [he₀_eq] at h
  let X₀' : Cset := ⟨X₀'val, hX₀'_mem_cone, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hLX₀']⟩⟩
  have ht_eq_zero_iff : ∀ X : Cset, tCoord (L X.val - y₀') = 0 ↔ X = X₀' := fun X ↦ by
    refine ⟨fun ht0 ↦ ?_, fun hEq ↦ by rw [hEq]; simp [X₀', hLX₀']⟩
    have hLX : L X.val = y₀' := by
      have hd := hdecomp (L X.val - y₀')
      have hπ0 : π (L X.val - y₀') = 0 := by rw [map_sub, hCset_π X, hπ_y₀', sub_self]
      rw [hπ0, ht0, Submodule.coe_zero, zero_smul, add_zero] at hd; exact sub_eq_zero.mp hd
    exact Subtype.ext (by
      have h := hball0_uniq X.val X.property.1 (hLX ▸ hy₀'_ball); rwa [hLX] at h)
  -- Step 7: Boundary chart Cset → EuclideanHalfSpace 1 around X₀'.
  have hcont0 : Continuous (fun y : EuclideanHalfSpace 1 ↦ y.val 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtypeVal
  have hc_bdry : ∃ c : OpenPartialHomeomorph Cset (EuclideanHalfSpace 1),
      X₀' ∈ c.source ∧ (c X₀').val 0 = 0 := by
    have hcont_seg : Continuous (fun t : ℝ ↦ y₀' + t • v₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.preimage hcont_seg) (0 : ℝ) (by simpa using hy₀'_ball)
    let δ : ℝ := min δ₀ 1
    have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
    have hseg_ball : ∀ t : ℝ, 0 ≤ t → t < δ → y₀' + t • v₀ ∈ Metric.ball y₀ ε₀ := fun t ht0 htδ ↦
      hδ₀_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
        exact lt_of_lt_of_le htδ (min_le_left _ _))
    let N₀ : Set Cset := {X : Cset | tCoord (L X.val - y₀') < δ}
    have hN₀_open : IsOpen N₀ := isOpen_Iio.preimage (tCoord.continuous.comp
      ((L.continuous_of_finiteDimensional.comp continuous_subtypeVal).sub continuous_const))
    have hX₀'_N₀ : X₀' ∈ N₀ := by
      change tCoord (L X₀'.val - y₀') < δ; rw [hLX₀', sub_self, map_zero]; exact hδ
    let V₀ : Set (EuclideanHalfSpace 1) := {w | w.val 0 < δ}
    have hV₀_open : IsOpen V₀ := isOpen_Iio.preimage hcont0
    let invH : EuclideanHalfSpace 1 → Cset := fun w ↦
      if hw : w ∈ V₀ then
        ⟨schurChart I₀ hI₀ (e₀.symm (y₀' + w.val 0 • v₀)),
          by
            have hsrc := e₀.map_target (hball0_sub (hseg_ball (w.val 0) w.property hw))
            obtain ⟨C, _, hC⟩ := schurChart_mem_psdRankEq I₀ hI₀ (he₀_sub hsrc)
            exact ⟨C, hC⟩,
          ⟨w.val 0, ⟨w.property, hw.le.trans (min_le_right _ _)⟩, by
            have h := e₀.right_inv (hball0_sub (hseg_ball (w.val 0) w.property hw))
            rw [he₀_eq] at h; exact h.symm⟩⟩
      else X₀'
    have hinvH_eq : ∀ w : EuclideanHalfSpace 1, w ∈ V₀ →
        (invH w).val = schurChart I₀ hI₀ (e₀.symm (y₀' + w.val 0 • v₀)) := fun w hw ↦ by
      simp [invH, hw]
    have hL_invH : ∀ w : EuclideanHalfSpace 1, w ∈ V₀ →
        L (invH w).val = y₀' + w.val 0 • v₀ := fun w hw ↦ by
      rw [hinvH_eq w hw]
      have h := e₀.right_inv (hball0_sub (hseg_ball (w.val 0) w.property hw))
      rwa [he₀_eq] at h
    let c : OpenPartialHomeomorph Cset (EuclideanHalfSpace 1) :=
      { toFun := fun X ↦ ⟨WithLp.toLp 2 (fun _ ↦ tCoord (L X.val - y₀')), (hCset_t_mem X).1⟩
        invFun := invH
        source := N₀
        target := V₀
        map_source' := fun _ hX ↦ hX
        map_target' := fun w hw ↦ by
          change tCoord (L (invH w).val - y₀') < δ
          rw [hL_invH w hw, add_sub_cancel_left, map_smul, ht_v₀, smul_eq_mul, mul_one]; exact hw
        left_inv' := fun X hX ↦ Subtype.ext <| by
          have hmem : L X.val ∈ Metric.ball y₀ ε₀ := by
            have hd := hdecomp (L X.val - y₀')
            have hπ0 : π (L X.val - y₀') = 0 := by rw [map_sub, hCset_π X, hπ_y₀', sub_self]
            rw [hπ0, Submodule.coe_zero, zero_add] at hd
            rw [eq_add_of_sub_eq' hd]
            exact hseg_ball _ (hCset_t_mem X).1 hX
          rw [hinvH_eq _ hX]
          have hLX : y₀' + tCoord (L X.val - y₀') • v₀ = L X.val := by
            have hd := hdecomp (L X.val - y₀')
            have hπ0 : π (L X.val - y₀') = 0 := by rw [map_sub, hCset_π X, hπ_y₀', sub_self]
            rw [hπ0, Submodule.coe_zero, zero_add] at hd; exact (eq_add_of_sub_eq' hd).symm
          change schurChart I₀ hI₀ (e₀.symm (y₀' + tCoord (L X.val - y₀') • v₀)) = X.val
          rw [hLX]; exact (hball0_uniq X.val X.property.1 hmem).symm
        right_inv' := fun w hw ↦ Subtype.ext <| PiLp.ext fun i ↦ by
          fin_cases i; dsimp only
          rw [hL_invH w hw, add_sub_cancel_left, map_smul, ht_v₀, smul_eq_mul, mul_one]; rfl
        open_source := hN₀_open
        open_target := hV₀_open
        continuousOn_toFun := Continuous.continuousOn <| Continuous.subtype_mk
          ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦
            tCoord.continuous.comp ((L.continuous_of_finiteDimensional.comp
              continuous_subtypeVal).sub continuous_const))) _
        continuousOn_invFun := by
          refine continuousOn_iff_continuous_domRestrict.mpr (Continuous.subtype_mk ?_ _)
          have hEq : (fun w : V₀ ↦ (invH w.val).val) =
              fun w : V₀ ↦ schurChart I₀ hI₀ (e₀.symm (y₀' + w.val.val 0 • v₀)) :=
            funext fun w ↦ hinvH_eq w.val w.property
          change Continuous (fun w : V₀ ↦ (invH w.val).val); rw [hEq]
          have h1 : Continuous (fun w : V₀ ↦ e₀.symm (y₀' + w.val.val 0 • v₀)) :=
            e₀.continuousOn_symm.comp_continuous
              (continuous_const.add ((hcont0.comp continuous_subtypeVal).smul continuous_const))
              fun w ↦ hball0_sub (hseg_ball (w.val.val 0) w.val.property w.property)
          exact (contDiffOn_schurChart I₀ hI₀).continuousOn.comp_continuous h1
            fun w ↦ he₀_sub (e₀.map_target (hball0_sub (hseg_ball (w.val.val 0)
              w.val.property w.property))) }
    refine ⟨c, hX₀'_N₀, ?_⟩
    change tCoord (L X₀'.val - y₀') = 0; rw [hLX₀', sub_self, map_zero]
  -- Step 8: Interior local homeomorphism V ≃ₜ N (V ⊆ ℝ open) around every X ≠ X₀'.
  have hint : ∀ x ∉ ({X₀'} : Set Cset),
      ∃ N : Set Cset, IsOpen N ∧ x ∈ N ∧ ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
    intro X hX_ne
    have ht_pos : 0 < tCoord (L X.val - y₀') :=
      lt_of_le_of_ne (hCset_t_mem X).1 fun h0 ↦ hX_ne ((ht_eq_zero_iff X).mp h0.symm)
    have ht_lt1 : tCoord (L X.val - y₀') < 1 := hCset_t_lt_one X
    obtain ⟨Cx, hCx_rank, hCx_gram⟩ := hCset_rank X
    obtain ⟨I, hI, hz_open⟩ := exists_schurChart_of_rank_eq hCx_rank
    let z : SchurParam l d := schurProj I hI X.val
    have hz_open' : z ∈ schurOpen l d := by rwa [← hCx_gram] at hz_open
    have hchart_z : schurChart I hI z = X.val := by
      dsimp only [z]; rw [hCx_gram]; exact schurChart_schurProj_eq_of_gramFun I hI hz_open
    let g : SchurParam l d → P := fun z' ↦ π (L (schurChart I hI z'))
    have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞ω) g (schurOpen l d) :=
      (π.comp L.toContinuousLinearMap).contDiff.comp_contDiffOn (contDiffOn_schurChart I hI)
    have hgz : g z = w := by simp only [g, hchart_z, hCset_π X]
    have hg_surj : Function.Surjective (fderiv ℝ g z) := by
      by_contra hnot
      exact hw_notBad (Or.inr (Set.mem_iUnion.mpr ⟨⟨I, hI⟩, ⟨z, ⟨hz_open', hnot⟩, hgz⟩⟩))
    have hrank_max : ∀ z' ∈ schurOpen l d,
        Module.finrank ℝ (LinearMap.range (fderiv ℝ g z').toLinearMap) ≤
          Module.finrank ℝ (LinearMap.range (fderiv ℝ g z).toLinearMap) := fun z' _ ↦ by
      rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top]; exact Submodule.finrank_le _
    obtain ⟨φ, hz_φsrc, hφ_sub, _, _, _, _, hφ_level⟩ :=
      hg_smooth.exists_openPartialHomeomorph_apply_eq_iff_mem_ker (isOpen_schurOpen l d)
        hz_open' (by simp) hrank_max
    let Kz : Submodule ℝ (SchurParam l d) := LinearMap.ker (fderiv ℝ g z).toLinearMap
    have hfinKz : Module.finrank ℝ Kz = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ g z).toLinearMap
      rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, finrank_schurParam hl.le, hfinP] at hrn
      change _ + Module.finrank ℝ Kz = _ at hrn; omega
    let tMap : SchurParam l d → ℝ := fun z' ↦ tCoord (L (schurChart I hI z') - y₀')
    have htMap_cont : ContinuousOn tMap φ.source :=
      tCoord.continuous.comp_continuousOn ((L.continuous_of_finiteDimensional.comp_continuousOn
        ((contDiffOn_schurChart I hI).continuousOn.mono hφ_sub)).sub continuousOn_const)
    let W : Set (SchurParam l d) := φ.source ∩ tMap ⁻¹' Set.Ioo (0 : ℝ) 1
    have hW_open : IsOpen W := htMap_cont.isOpen_inter_preimage φ.open_source isOpen_Ioo
    have hzW : z ∈ W := ⟨hz_φsrc, by
      change tCoord (L (schurChart I hI z) - y₀') ∈ Set.Ioo (0 : ℝ) 1
      rw [hchart_z]; exact ⟨ht_pos, ht_lt1⟩⟩
    let N : Set Cset := {Y : Cset | schurProj I hI Y.val ∈ W}
    have hN_open : IsOpen N :=
      hW_open.preimage ((schurProj I hI).continuous.comp continuous_subtypeVal)
    have hXN : X ∈ N := hzW
    let eR : Kz ≃L[ℝ] ℝ :=
      (LinearEquiv.ofFinrankEq Kz ℝ (by rw [hfinKz, Module.finrank_self])).toContinuousLinearEquiv
    let V : Set ℝ := {r : ℝ | (eR.symm r : SchurParam l d) ∈ φ '' W}
    have hV_open : IsOpen V := (φ.isOpen_image_of_subset_source hW_open
      Set.inter_subset_left).preimage (continuous_subtypeVal.comp eR.symm.continuous)
    have hY_chart : ∀ Y : Cset, Y ∈ N → schurChart I hI (schurProj I hI Y.val) = Y.val := by
      intro Y hYN; rcases Y.property.1 with ⟨Cy, hCy⟩
      have hopenY : schurProj I hI (gramFun Cy) ∈ schurOpen l d := by rw [← hCy]; exact hφ_sub hYN.1
      rw [hCy]; exact schurChart_schurProj_eq_of_gramFun I hI hopenY
    let toN : V → N := fun r ↦
      let u : SchurParam l d := (eR.symm r.val : SchurParam l d)
      have hu_tgt : u ∈ φ.target := by
        rcases r.property with ⟨z', hz'W, hz'eq⟩
        dsimp only [u]; rw [← hz'eq]; exact φ.map_source hz'W.1
      have hsymm_W : φ.symm u ∈ W := by
        rcases r.property with ⟨z', hz'W, hz'eq⟩
        dsimp only [u]; rw [← hz'eq, φ.left_inv hz'W.1]; exact hz'W
      have hg_eq : g (φ.symm u) = w := by
        rw [← hgz, hφ_level (φ.symm u) hsymm_W.1, φ.right_inv hu_tgt]
        exact (eR.symm r.val).property
      ⟨⟨schurChart I hI (φ.symm u),
        by obtain ⟨C, _, hC⟩ := schurChart_mem_psdRankEq I hI (hφ_sub hsymm_W.1); exact ⟨C, hC⟩,
        by
          obtain ⟨t, ht, hEq⟩ := (hy_line_iff _).mpr ⟨hg_eq, hsymm_W.2.1.le, hsymm_W.2.2.le⟩
          exact ⟨t, ht, hEq.symm⟩⟩,
        by change schurProj I hI (schurChart I hI (φ.symm u)) ∈ W; rwa [schurProj_schurChart]⟩
    let invN : N → V := fun Y ↦
      have hker_mem : φ (schurProj I hI Y.val.val) ∈ Kz := by
        rw [← hφ_level (schurProj I hI Y.val.val) Y.property.1, hgz]
        change π (L (schurChart I hI (schurProj I hI Y.val.val))) = w
        rw [hY_chart Y.val Y.property, hCset_π Y.val]
      ⟨eR ⟨φ (schurProj I hI Y.val.val), hker_mem⟩, by
        change (eR.symm (eR ⟨φ (schurProj I hI Y.val.val), hker_mem⟩) : SchurParam l d) ∈ φ '' W
        rw [eR.symm_apply_apply]; exact ⟨schurProj I hI Y.val.val, Y.property, rfl⟩⟩
    have htoN_cont : Continuous toN := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have h1 : Continuous (fun r : V ↦ φ.symm (eR.symm r.val : SchurParam l d)) :=
        φ.continuousOn_symm.comp_continuous
          (continuous_subtypeVal.comp (eR.symm.continuous.comp continuous_subtypeVal)) fun r ↦ by
            rcases r.property with ⟨z', hz'W, hz'eq⟩; rw [← hz'eq]; exact φ.map_source hz'W.1
      exact (contDiffOn_schurChart I hI).continuousOn.comp_continuous h1 fun r ↦ by
        rcases r.property with ⟨z', hz'W, hz'eq⟩
        rw [← hz'eq, φ.left_inv hz'W.1]; exact hφ_sub hz'W.1
    have hinvN_cont : Continuous invN := Continuous.subtype_mk
      (eR.continuous.comp (Continuous.subtype_mk (φ.continuousOn.comp_continuous
        ((schurProj I hI).continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal))
        fun Y ↦ Y.property.1) _)) _
    let e : V ≃ₜ N :=
      { toFun := toN, invFun := invN
        left_inv := fun r ↦ Subtype.ext <| by
          rcases r.property with ⟨z', hz'W, hz'eq⟩
          change eR ⟨φ (schurProj I hI (schurChart I hI (φ.symm (eR.symm r.val : SchurParam l d)))),
            _⟩ = r.val
          have hval : φ (schurProj I hI (schurChart I hI
              (φ.symm (eR.symm r.val : SchurParam l d)))) = (eR.symm r.val : SchurParam l d) := by
            rw [schurProj_schurChart, φ.right_inv (by rw [← hz'eq]; exact φ.map_source hz'W.1)]
          exact (congrArg eR (Subtype.ext hval)).trans (eR.apply_symm_apply r.val)
        right_inv := fun Y ↦ Subtype.ext <| Subtype.ext <| by
          change schurChart I hI (φ.symm (eR.symm (eR ⟨φ (schurProj I hI Y.val.val), _⟩) :
            SchurParam l d)) = Y.val.val
          rw [eR.symm_apply_apply]
          change schurChart I hI (φ.symm (φ (schurProj I hI Y.val.val))) = Y.val.val
          rw [φ.left_inv Y.property.1, hY_chart Y.val Y.property]
        continuous_toFun := htoN_cont, continuous_invFun := hinvN_cont }
    exact ⟨N, hN_open, hXN, V, hV_open, ⟨e⟩⟩
  have heven : Even ({X₀'} : Set Cset).ncard := by
    have hc : ∀ x : Cset, ∃ c : OpenPartialHomeomorph Cset (EuclideanHalfSpace 1),
        x ∈ c.source ∧ ((c x).val 0 = 0 ↔ x ∈ ({X₀'} : Set Cset)) := by
      intro x
      by_cases hxB : x ∈ ({X₀'} : Set Cset)
      · rw [Set.mem_singleton_iff] at hxB; subst hxB
        obtain ⟨c, hxc, hc0⟩ := hc_bdry
        exact ⟨c, hxc, iff_of_true hc0 rfl⟩
      · obtain ⟨N, hN_open, hxN, V₀, hV₀_open, ⟨e⟩⟩ := hint x hxB
        let r₀ : ℝ := (e.symm ⟨x, hxN⟩).val
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hV₀_open r₀ (e.symm ⟨x, hxN⟩).property
        have hIoo_sub : Set.Ioo (r₀ - δ) (r₀ + δ) ⊆ V₀ := fun t ht ↦ hδ_ball
          (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
        let U : Set Cset :=
          {z : Cset | ∃ h : z ∈ N, (e.symm ⟨z, h⟩).val ∈ Set.Ioo (r₀ - δ) (r₀ + δ)}
        have hU_open : IsOpen U := by
          have hEq : U = Subtype.val '' {y : N | (e.symm y).val ∈ Set.Ioo (r₀ - δ) (r₀ + δ)} := by
            ext z
            exact ⟨fun ⟨h, hh⟩ ↦ ⟨⟨z, h⟩, hh, rfl⟩, fun ⟨y, hy, hyz⟩ ↦ hyz ▸ ⟨y.property, hy⟩⟩
          rw [hEq]
          exact hN_open.isOpenMap_subtypeVal _
            (isOpen_Ioo.preimage (continuous_subtypeVal.comp e.symm.continuous))
        have hxU : x ∈ U :=
          ⟨hxN, by change r₀ ∈ Set.Ioo (r₀ - δ) (r₀ + δ); exact ⟨by linarith, by linarith⟩⟩
        let V : Set (EuclideanHalfSpace 1) := {w | 0 < w.val 0 ∧ w.val 0 < 2 * δ}
        have hV_open : IsOpen V := (isOpen_Ioi.preimage hcont0).inter (isOpen_Iio.preimage hcont0)
        let toH : Cset → EuclideanHalfSpace 1 := fun z ↦
          if hz : z ∈ U then
            ⟨WithLp.toLp 2 (fun _ ↦ (e.symm ⟨z, hz.choose⟩).val - (r₀ - δ)),
              by linarith [hz.choose_spec.1]⟩
          else ⟨WithLp.toLp 2 0, le_rfl⟩
        let invH : EuclideanHalfSpace 1 → Cset := fun w ↦
          if hw : w ∈ V then
            (e ⟨w.val 0 + (r₀ - δ), hIoo_sub ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩).val
          else x
        have htoH_eq : ∀ z (hz : z ∈ U), (toH z).val 0 = (e.symm ⟨z, hz.choose⟩).val - (r₀ - δ) :=
          fun z hz ↦ by simp only [toH, hz, ↓reduceDIte]
        have hinvH_eq : ∀ w (hw : w ∈ V), invH w =
            (e ⟨w.val 0 + (r₀ - δ), hIoo_sub ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩).val :=
          fun w hw ↦ by simp [invH, hw]
        let c : OpenPartialHomeomorph Cset (EuclideanHalfSpace 1) :=
          { toFun := toH, invFun := invH, source := U, target := V
            map_source' := fun z hz ↦ by
              change 0 < (toH z).val 0 ∧ (toH z).val 0 < 2 * δ
              rw [htoH_eq z hz]
              exact ⟨by linarith [hz.choose_spec.1], by linarith [hz.choose_spec.2]⟩
            map_target' := fun w hw ↦ by
              have hw' : w.val 0 + (r₀ - δ) ∈ V₀ :=
                hIoo_sub ⟨by linarith [hw.1], by linarith [hw.2]⟩
              rw [hinvH_eq w hw]
              refine ⟨(e ⟨_, hw'⟩).property, ?_⟩
              have h1 : (⟨(e ⟨w.val 0 + (r₀ - δ), hw'⟩).val,
                  (e ⟨w.val 0 + (r₀ - δ), hw'⟩).property⟩ : N) = e ⟨w.val 0 + (r₀ - δ), hw'⟩ :=
                Subtype.ext rfl
              rw [h1, e.symm_apply_apply]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
            left_inv' := fun z hz ↦ by
              have hmem : toH z ∈ V := by
                change 0 < (toH z).val 0 ∧ (toH z).val 0 < 2 * δ
                rw [htoH_eq z hz]
                exact ⟨by linarith [hz.choose_spec.1], by linarith [hz.choose_spec.2]⟩
              have hmem' : (toH z).val 0 + (r₀ - δ) ∈ V₀ :=
                hIoo_sub ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
              rw [hinvH_eq (toH z) hmem]
              have h1 : (⟨(toH z).val 0 + (r₀ - δ), hmem'⟩ : V₀) =
                  e.symm ⟨z, hz.choose⟩ := Subtype.ext (by dsimp only; rw [htoH_eq z hz]; ring)
              rw [h1, e.apply_symm_apply]
            right_inv' := fun w hw ↦ Subtype.ext <| PiLp.ext fun i ↦ by
              fin_cases i; change (toH (invH w)).val 0 = w.val 0
              have hw' : w.val 0 + (r₀ - δ) ∈ V₀ :=
                hIoo_sub ⟨by linarith [hw.1], by linarith [hw.2]⟩
              have hw_mem : invH w ∈ U := by
                rw [hinvH_eq w hw]
                refine ⟨(e ⟨_, hw'⟩).property, ?_⟩
                have h1 : (⟨(e ⟨w.val 0 + (r₀ - δ), hw'⟩).val,
                    (e ⟨w.val 0 + (r₀ - δ), hw'⟩).property⟩ : N) = e ⟨w.val 0 + (r₀ - δ), hw'⟩ :=
                  Subtype.ext rfl
                rw [h1, e.symm_apply_apply]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
              rw [htoH_eq (invH w) hw_mem]
              have h1 : (⟨invH w, hw_mem.choose⟩ : N) = e ⟨w.val 0 + (r₀ - δ), hw'⟩ :=
                Subtype.ext (hinvH_eq w hw)
              rw [h1, e.symm_apply_apply]; dsimp only; ring
            open_source := hU_open, open_target := hV_open
            continuousOn_toFun := by
              refine continuousOn_iff_continuous_domRestrict.mpr (Continuous.subtype_mk ?_ _)
              have hEq : (fun z : U ↦ (toH z.val).val) = fun z : U ↦ WithLp.toLp 2
                  (fun _ : Fin 1 ↦ (e.symm ⟨z.val, z.property.choose⟩).val - (r₀ - δ)) :=
                funext fun z ↦ PiLp.ext fun i ↦ by fin_cases i; exact htoH_eq z.val z.property
              change Continuous (fun z : U ↦ (toH z.val).val); rw [hEq]
              exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦
                (continuous_subtypeVal.comp (e.symm.continuous.comp
                  (Continuous.subtype_mk continuous_subtypeVal _))).sub continuous_const)
            continuousOn_invFun := by
              refine continuousOn_iff_continuous_domRestrict.mpr ?_
              have hEq : (fun w : V ↦ invH w.val) = fun w : V ↦ (e ⟨w.val.val 0 + (r₀ - δ),
                  hIoo_sub ⟨by linarith [w.property.1], by linarith [w.property.2]⟩⟩).val :=
                funext fun w ↦ hinvH_eq w.val w.property
              change Continuous (fun w : V ↦ invH w.val); rw [hEq]
              exact continuous_subtypeVal.comp (e.continuous.comp (Continuous.subtype_mk
                ((hcont0.comp continuous_subtypeVal).add continuous_const) _)) }
        refine ⟨c, hxU, iff_of_false ?_ hxB⟩
        change (toH x).val 0 ≠ 0; rw [htoH_eq x hxU]
        exact ne_of_gt (by linarith [hxU.choose_spec.1])
    choose c hxc hcB using hc
    let _ : ChartedSpace (EuclideanHalfSpace 1) Cset :=
      { atlas := Set.range c, chartAt := c, mem_chart_source := hxc,
        chart_mem_atlas := Set.mem_range_self }
    have hbdry_eq : (modelWithCornersEuclideanHalfSpace 1).boundary Cset = ({X₀'} : Set Cset) := by
      ext x; rw [TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_one_iff (hxc x)]
      exact hcB x
    rw [← hbdry_eq]
    exact TauCeti.ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one
  rw [Set.ncard_singleton] at heven
  exact Nat.not_even_one heven

end ParityObstruction

end EuclideanGeometry
