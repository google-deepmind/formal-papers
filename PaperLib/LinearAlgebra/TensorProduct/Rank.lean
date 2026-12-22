module

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Tensor Rank, Multilinear Rank, Real QR Bridges, and Orthogonal Tucker Decompositions

This module develops coordinate-tensor canonical polyadic (CP) rank, mode-$k$ unfolding calculus
and multilinear rank `Matrix.multilinearRank`, real orthogonal CP rank, real QR and column-space
orthonormal factorizations bridging `Householder` to `Matrix.IsOrthonormalCols`, and orthogonal
Tucker decompositions inside `namespace Matrix`.

## Main declarations

* `Matrix.IsCPDecomp`, `Matrix.eCPRank`, `Matrix.cpRank`, `Matrix.modeUnfold`,
  `Matrix.bipartitionUnfold`, `Matrix.rank_sum_smul_vecMulVec_le`,
  `Matrix.rank_modeUnfold_le_cpRank`, `Matrix.rank_bipartitionUnfold_le_cpRank`,
  `Matrix.modeUnfold_injective`, `Matrix.frobeniusNorm_modeUnfold`: weighted canonical polyadic
  decompositions (working uniformly including `d = 0`), extended and finite CP rank with full
  algebraic and invariance API, mode/bipartition unfolding rank lower bounds, and mode-$k$
  unfolding calculus with Frobenius isometry.
* `Matrix.multilinearRank`, `Matrix.multilinearRank_le_dim`, `Matrix.multilinearRank_le_cpRank`,
  `Matrix.multilinearRank_add_le`, `Matrix.multilinearRank_smul_eq`: multilinear (Tucker) rank
  tuple `k ↦ (modeUnfold k A).rank` over commutative semirings and fields.
* `Matrix.IsOrthogonalCPDecomp`, `Matrix.IsNormalizedOrthogonalCPD`, `Matrix.eOrthogonalRank`,
  `Matrix.orthogonalRank`, `Matrix.cpRank_le_orthogonalRank`,
  `Matrix.sq_frobeniusNorm_of_isNormalizedOrthogonalCPD`: real Frobenius-orthogonal CP
  decompositions, normalized orthogonal decompositions, orthogonal tensor rank, and Pythagorean
  squared Frobenius norm identities.
* `Matrix.isUnitaryCols_real_iff_isOrthonormalCols`, `Matrix.exists_real_qr`,
  `Matrix.exists_real_thin_qr`, `Matrix.exists_real_rank_qr`,
  `Matrix.exists_real_colSpace_factor`, `Matrix.exists_orthonormalCols_extension`: real QR bridges
  from unitary Householder factorizations to `Matrix.orthogonalGroup`, `Matrix.IsOrthonormalCols`,
  upper-trapezoidal `min m n` factors, exact-rank column-space orthonormal factorizations, and
  orthonormal column extension.
* `Matrix.TuckerDecomp`, `Matrix.TuckerDecomp.eval`, `Matrix.TuckerDecomp.IsOrthogonal`,
  `Matrix.stackedModeMatrix`, `Matrix.sum_smul_outerProd_eq_multilinearContract`,
  `Matrix.exists_orthogonalTucker_of_sum_outerProd`,
  `Matrix.exists_rankOrthogonalTucker_of_sum_outerProd`: bundled Tucker decompositions, orthogonal
  Frobenius isometry, and conversion of weighted sums of outer products into orthogonal Tucker
  decompositions (with upper-trapezoidal core sparsity or exact column-space mode ranks).
* `Matrix.cpRank_outerProd_one_fin_two`, `Matrix.orthogonalRank_outerProd_one_fin_two`,
  `Matrix.not_isCPDecomp_idTensorFinTwo_one`, `Matrix.cpRank_idTensorFinTwo`,
  `Matrix.orthogonalRank_idTensorFinTwo`, `Matrix.multilinearRank_idTensorFinTwo`,
  `Matrix.exists_isOrthogonal_tuckerDecomp_fin_two`,
  `Matrix.exists_not_isOrthogonal_tuckerDecomp_fin_two`: concrete `2 × 2` rank, multilinear rank,
  and orthogonal Tucker non-vacuity and sharpness witnesses.

## References

* L. R. Tucker, "Some mathematical notes on three-mode factor analysis", *Psychometrika* 31
  (1966), 279–311.
* L. De Lathauwer, B. De Moor, and J. Vandewalle, "A multilinear singular value decomposition",
  *SIAM J. Matrix Anal. Appl.* 21 (2000), no. 4, 1253–1278.
* T. G. Kolda and B. W. Bader, "Tensor decompositions and applications", *SIAM Rev.* 51 (2009),
  no. 3, 455–500.
* J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics 128,
  AMS, 2012.
* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer, 2012.
-/

public section

namespace Matrix

open scoped InnerProductSpace

/-! ### Shared `ℕ∞` infimum-rank and finite-sum helpers -/

section SharedHelpers

private lemma sInf_natPred_eq_find {P : ℕ → Prop} [DecidablePred P] {N : ℕ} (hN : P N) :
    sInf {r : ℕ∞ | ∃ m : ℕ, r = m ∧ P m} = (Nat.find (⟨N, hN⟩ : ∃ m, P m) : ℕ∞) := by
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) ⟨_, rfl, Nat.find_spec (⟨N, hN⟩ : ∃ m, P m)⟩
  · refine le_csInf ⟨N, N, rfl, hN⟩ ?_
    rintro _ ⟨m, rfl, hm⟩; exact Nat.cast_le.mpr (Nat.find_min' _ hm)

private lemma sInf_natPred_ne_top {P : ℕ → Prop} {N : ℕ} (hN : P N) :
    sInf {r : ℕ∞ | ∃ m : ℕ, r = m ∧ P m} ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top N) (csInf_le (OrderBot.bddBelow _) ⟨N, rfl, hN⟩)

private lemma natPred_toNat_sInf {P : ℕ → Prop} {N : ℕ} (hN : P N) :
    P (sInf {r : ℕ∞ | ∃ m : ℕ, r = m ∧ P m}).toNat := by
  classical
  rw [sInf_natPred_eq_find hN, ENat.toNat_natCast]; exact Nat.find_spec (⟨N, hN⟩ : ∃ m, P m)

private lemma toNat_sInf_le_of_pred {P : ℕ → Prop} {m : ℕ} (hm : P m) :
    (sInf {r : ℕ∞ | ∃ k : ℕ, r = k ∧ P k}).toNat ≤ m := by
  have hle : sInf {r : ℕ∞ | ∃ k : ℕ, r = k ∧ P k} ≤ (m : ℕ∞) :=
    csInf_le (OrderBot.bddBelow _) ⟨m, rfl, hm⟩
  rwa [← ENat.natCast_toNat (sInf_natPred_ne_top hm), Nat.cast_le] at hle

private lemma le_toNat_sInf_iff {P : ℕ → Prop} {N : ℕ} (hN : P N) {r : ℕ} :
    r ≤ (sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ P m}).toNat ↔ ∀ m : ℕ, P m → r ≤ m :=
  ⟨fun hr m hm ↦ hr.trans (toNat_sInf_le_of_pred (m := m) hm),
    fun hall ↦ hall _ (natPred_toNat_sInf hN)⟩

private lemma sum_smul_outerProd_extend {d r₁ r₂ : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (hle : r₁ ≤ r₂) (c : Fin r₁ → R) (u : Fin r₁ → (k : Fin d) → Fin (n k) → R) :
    ∑ t : Fin r₁, c t • outerProd (u t) =
      ∑ t : Fin r₂,
        (if ht : t.val < r₁ then c ⟨t.val, ht⟩ else 0) •
          outerProd (if ht : t.val < r₁ then u ⟨t.val, ht⟩ else 0) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hle)))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hle hab]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [t.isLt]
  · intro t _ hnot
    have hge : ¬ t.val < r₁ := fun hlt ↦
      hnot (Finset.mem_image.mpr ⟨⟨t.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hge]

private lemma eq_sum_stdBasis_outerProd {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) :
    A = ∑ t : Fin (∏ k : Fin d, n k),
      A ((colMajorEquiv n).symm t) •
        outerProd (fun k ↦ (Pi.single ((colMajorEquiv n).symm t k) (1 : R) : Fin (n k) → R)) := by
  let e := colMajorEquiv n
  ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outerProd_single_one]
  rw [Finset.sum_eq_single (e i)]
  · simp [e]
  · intro t _ hne
    have hne' : i ≠ e.symm t := fun h ↦ hne (e.symm.injective (by simpa [e] using h.symm))
    simp [e, Pi.single_eq_of_ne hne']
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

end SharedHelpers

/-! ### 1. Canonical polyadic (CP) rank and unfolding lower bounds -/

section CPRank
variable {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- A multiway coordinate tensor `A` admits a *canonical polyadic (CP) decomposition* of length `r`
if it can be written as a weighted sum `∑ t : Fin r, c t • outerProd (u t)` of `r` rank-one outer
products. -/
@[expose] def IsCPDecomp (A : ((k : Fin d) → Fin (n k)) → R) (r : ℕ) : Prop :=
  ∃ (c : Fin r → R) (u : Fin r → (k : Fin d) → Fin (n k) → R),
    A = ∑ t : Fin r, c t • outerProd (u t)

/-- Definitional expansion of `Matrix.IsCPDecomp`. -/
theorem isCPDecomp_def (A : ((k : Fin d) → Fin (n k)) → R) (r : ℕ) :
    IsCPDecomp A r ↔
      ∃ (c : Fin r → R) (u : Fin r → (k : Fin d) → Fin (n k) → R),
        A = ∑ t : Fin r, c t • outerProd (u t) := Iff.rfl

/-- For positive order `0 < d`, weighted CP decompositions coincide with unweighted sums of
rank-one outer products (absorbing each scalar weight into mode `0`). -/
theorem isCPDecomp_iff_unweighted (hd : 0 < d) {A : ((k : Fin d) → Fin (n k)) → R} {r : ℕ} :
    IsCPDecomp A r ↔
      ∃ u : Fin r → (k : Fin d) → Fin (n k) → R, A = ∑ t : Fin r, outerProd (u t) := by
  constructor
  · rintro ⟨c, u, rfl⟩
    let k₀ : Fin d := ⟨0, hd⟩
    refine ⟨fun t ↦ Function.update (u t) k₀ (c t • u t k₀), Finset.sum_congr rfl fun t _ ↦ ?_⟩
    rw [outerProd_update_smul, Function.update_eq_self]
  · rintro ⟨u, rfl⟩; exact ⟨fun _ ↦ 1, u, by simp⟩

/-- The zero tensor admits a CP decomposition of length `0`. -/
theorem isCPDecomp_zero : IsCPDecomp (0 : ((k : Fin d) → Fin (n k)) → R) 0 :=
  ⟨Fin.elim0, Fin.elim0, by simp⟩

/-- Every rank-one outer product admits a CP decomposition of length `1`. -/
theorem isCPDecomp_outerProd (u : (k : Fin d) → Fin (n k) → R) : IsCPDecomp (outerProd u) 1 :=
  ⟨fun _ ↦ 1, fun _ ↦ u, by simp⟩

/-- Monotonicity of `Matrix.IsCPDecomp` in the number of terms `r`. -/
theorem IsCPDecomp.mono {A : ((k : Fin d) → Fin (n k)) → R} {r₁ r₂ : ℕ}
    (h : IsCPDecomp A r₁) (hle : r₁ ≤ r₂) : IsCPDecomp A r₂ := by
  rcases h with ⟨c, u, rfl⟩; exact ⟨_, _, sum_smul_outerProd_extend hle c u⟩

/-- Adding two tensors adds their CP decomposition lengths. -/
theorem IsCPDecomp.add {A B : ((k : Fin d) → Fin (n k)) → R} {r₁ r₂ : ℕ}
    (hA : IsCPDecomp A r₁) (hB : IsCPDecomp B r₂) : IsCPDecomp (A + B) (r₁ + r₂) := by
  rcases hA with ⟨c₁, u₁, rfl⟩; rcases hB with ⟨c₂, u₂, rfl⟩
  refine ⟨Fin.addCases c₁ c₂, Fin.addCases u₁ u₂, ?_⟩
  rw [Fin.sum_univ_add]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Scalar multiplication preserves CP decomposition length. -/
theorem IsCPDecomp.smul {A : ((k : Fin d) → Fin (n k)) → R} {r : ℕ} (a : R)
    (hA : IsCPDecomp A r) : IsCPDecomp (a • A) r := by
  rcases hA with ⟨c, u, rfl⟩
  exact ⟨fun t ↦ a * c t, u, by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_smul ..⟩

/-- Mode permutation preserves CP decomposition length. -/
theorem IsCPDecomp.permuteModes {A : ((k : Fin d) → Fin (n k)) → R} {r : ℕ}
    (σ : Fin d ≃ Fin d) (hA : IsCPDecomp A r) : IsCPDecomp (Matrix.permuteModes R σ A) r := by
  rcases hA with ⟨c, u, rfl⟩
  refine ⟨c, fun t k' ↦ u t (σ k'), ?_⟩
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, permuteModes_outerProd]

/-- Casting mode dimensions along an equality preserves CP decomposition length. -/
theorem IsCPDecomp.castDimTensor {n₁ n₂ : Fin d → ℕ} (heq : n₁ = n₂)
    {A : ((k : Fin d) → Fin (n₁ k)) → R} {r : ℕ} (hA : IsCPDecomp A r) :
    IsCPDecomp (castDimTensor heq A) r := by subst heq; simpa only [castDimTensor_rfl] using hA

/-- Every finite coordinate tensor admits a standard-basis CP decomposition of length `∏ k, n k`. -/
theorem exists_isCPDecomp (A : ((k : Fin d) → Fin (n k)) → R) :
    IsCPDecomp A (∏ k : Fin d, n k) := ⟨_, _, eq_sum_stdBasis_outerProd A⟩

/-- The extended canonical polyadic (CP) rank of a coordinate tensor `A` in `ℕ∞`. -/
@[expose] noncomputable def eCPRank (A : ((k : Fin d) → Fin (n k)) → R) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ m : ℕ, r = m ∧ IsCPDecomp A m}

/-- Definitional expansion of `Matrix.eCPRank`. -/
theorem eCPRank_def (A : ((k : Fin d) → Fin (n k)) → R) :
    eCPRank A = sInf {r : ℕ∞ | ∃ m : ℕ, r = m ∧ IsCPDecomp A m} := rfl

/-- The canonical polyadic (CP) rank of a coordinate tensor `A` in `ℕ`. -/
@[expose] noncomputable def cpRank (A : ((k : Fin d) → Fin (n k)) → R) : ℕ :=
  (eCPRank A).toNat

/-- Definitional expansion of `Matrix.cpRank`. -/
theorem cpRank_def (A : ((k : Fin d) → Fin (n k)) → R) : cpRank A = (eCPRank A).toNat := rfl

/-- The extended CP rank of every finite coordinate tensor is finite (`≠ ⊤`). -/
theorem eCPRank_ne_top (A : ((k : Fin d) → Fin (n k)) → R) : eCPRank A ≠ ⊤ :=
  sInf_natPred_ne_top (exists_isCPDecomp A)

/-- Casting `Matrix.cpRank A` to `ℕ∞` recovers `Matrix.eCPRank A`. -/
@[simp, grind =] theorem coe_cpRank_eq_eCPRank (A : ((k : Fin d) → Fin (n k)) → R) :
    (cpRank A : ℕ∞) = eCPRank A := ENat.natCast_toNat (eCPRank_ne_top A)

/-- Every coordinate tensor `A` realizes a CP decomposition of length `cpRank A`. -/
theorem isCPDecomp_cpRank (A : ((k : Fin d) → Fin (n k)) → R) : IsCPDecomp A (cpRank A) :=
  natPred_toNat_sInf (exists_isCPDecomp A)

/-- Upper-bound characterization: `cpRank A ≤ r ↔ IsCPDecomp A r`. -/
theorem cpRank_le_iff {A : ((k : Fin d) → Fin (n k)) → R} {r : ℕ} :
    cpRank A ≤ r ↔ IsCPDecomp A r :=
  ⟨fun hle ↦ (isCPDecomp_cpRank A).mono hle, fun h ↦ toNat_sInf_le_of_pred h⟩

/-- Any CP decomposition of length `r` bounds `cpRank A ≤ r`. -/
theorem cpRank_le_of_isCPDecomp {A : ((k : Fin d) → Fin (n k)) → R} {r : ℕ}
    (h : IsCPDecomp A r) : cpRank A ≤ r := cpRank_le_iff.mpr h

/-- Lower-bound characterization: `r ≤ cpRank A` iff every CP decomposition has length `≥ r`. -/
theorem le_cpRank_iff {A : ((k : Fin d) → Fin (n k)) → R} {r : ℕ} :
    r ≤ cpRank A ↔ ∀ m : ℕ, IsCPDecomp A m → r ≤ m := le_toNat_sInf_iff (exists_isCPDecomp A)

/-- The CP rank of the zero tensor is `0`. -/
@[simp, grind =] theorem cpRank_zero : cpRank (0 : ((k : Fin d) → Fin (n k)) → R) = 0 :=
  Nat.eq_zero_of_le_zero (cpRank_le_of_isCPDecomp isCPDecomp_zero)

/-- A tensor has CP rank `0` if and only if it is the zero tensor. -/
@[simp, grind =] theorem cpRank_eq_zero_iff {A : ((k : Fin d) → Fin (n k)) → R} :
    cpRank A = 0 ↔ A = 0 := by
  rw [← Nat.le_zero, cpRank_le_iff, isCPDecomp_def]
  exact ⟨fun ⟨_, _, h⟩ ↦ by simpa using h, fun h ↦ h ▸ isCPDecomp_zero⟩

/-- Every rank-one outer product has CP rank at most `1`. -/
theorem cpRank_outerProd_le_one (u : (k : Fin d) → Fin (n k) → R) : cpRank (outerProd u) ≤ 1 :=
  cpRank_le_of_isCPDecomp (isCPDecomp_outerProd u)

/-- Every nonzero rank-one outer product has CP rank exactly `1`. -/
theorem cpRank_outerProd_eq_one {u : (k : Fin d) → Fin (n k) → R} (hu : outerProd u ≠ 0) :
    cpRank (outerProd u) = 1 := by
  have hle := cpRank_outerProd_le_one u
  have hne : cpRank (outerProd u) ≠ 0 := mt cpRank_eq_zero_iff.mp hu
  omega

/-- Exact value of `Matrix.cpRank (outerProd u)`. -/
theorem cpRank_outerProd (u : (k : Fin d) → Fin (n k) → R) :
    cpRank (outerProd u) = @ite ℕ (outerProd u = 0) (Classical.propDecidable _) 0 1 := by
  by_cases h : outerProd u = 0 <;> simp [h, cpRank_outerProd_eq_one]

/-- Subadditivity of CP rank: `cpRank (A + B) ≤ cpRank A + cpRank B`. -/
theorem cpRank_add_le (A B : ((k : Fin d) → Fin (n k)) → R) :
    cpRank (A + B) ≤ cpRank A + cpRank B :=
  cpRank_le_of_isCPDecomp ((isCPDecomp_cpRank A).add (isCPDecomp_cpRank B))

/-- Scaling a tensor does not increase its CP rank. -/
theorem cpRank_smul_le (a : R) (A : ((k : Fin d) → Fin (n k)) → R) : cpRank (a • A) ≤ cpRank A :=
  cpRank_le_of_isCPDecomp ((isCPDecomp_cpRank A).smul a)

/-- Over a field, nonzero scalar multiplication preserves CP rank. -/
theorem cpRank_smul_eq {K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    (A : ((k : Fin d) → Fin (n k)) → K) : cpRank (a • A) = cpRank A :=
  le_antisymm (cpRank_smul_le a A) <|
    calc cpRank A = cpRank (a⁻¹ • (a • A)) := by rw [inv_smul_smul₀ ha]
      _ ≤ cpRank (a • A) := cpRank_smul_le a⁻¹ (a • A)

/-- Mode permutation preserves CP rank. -/
@[simp, grind =] theorem cpRank_permuteModes (σ : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → R) : cpRank (permuteModes R σ A) = cpRank A := by
  refine le_antisymm (cpRank_le_of_isCPDecomp ((isCPDecomp_cpRank A).permuteModes σ)) ?_
  set r := cpRank (permuteModes R σ A)
  rcases isCPDecomp_cpRank (permuteModes R σ A) with ⟨c, u', hu'⟩
  refine cpRank_le_of_isCPDecomp ⟨c, fun t k θ_k ↦
    u' t (σ.symm k) (cast (congr_arg (fun j ↦ Fin (n j)) (σ.apply_symm_apply k)).symm θ_k), ?_⟩
  have hsymm : A = (permuteModes R σ).symm (∑ t : Fin r, c t • outerProd (u' t)) := by
    rw [← hu', LinearEquiv.symm_apply_apply]
  rw [hsymm, map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, permuteModes_symm_outerProd]

/-- Casting mode dimensions along an equality preserves CP rank. -/
@[simp, grind =] theorem cpRank_castDimTensor {n₁ n₂ : Fin d → ℕ} (heq : n₁ = n₂)
    (A : ((k : Fin d) → Fin (n₁ k)) → R) : cpRank (castDimTensor heq A) = cpRank A := by
  subst heq; simp

/-- The CP rank of any coordinate tensor is bounded by the product of its mode dimensions. -/
theorem cpRank_le_prod (A : ((k : Fin d) → Fin (n k)) → R) : cpRank A ≤ ∏ k : Fin d, n k :=
  cpRank_le_of_isCPDecomp (exists_isCPDecomp A)

end CPRank

section UnfoldingRankBounds
variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- Any weighted sum of `r` outer-product matrices `c t • vecMulVec (a t) (b t)` has matrix rank
at most `r`. -/
theorem rank_sum_smul_vecMulVec_le {α β K : Type*} [Finite β] [CommSemiring K]
    [StrongRankCondition K] {r : ℕ} (c : Fin r → K) (a : Fin r → α → K) (b : Fin r → β → K) :
    (∑ t : Fin r, c t • Matrix.vecMulVec (a t) (b t)).rank ≤ r := by
  let P : Matrix α (Fin r) K := Matrix.of fun i t ↦ c t * a t i
  let Q : Matrix (Fin r) β K := Matrix.of fun t j ↦ b t j
  have hfac : (∑ t : Fin r, c t • Matrix.vecMulVec (a t) (b t)) = P * Q := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      Matrix.mul_apply, P, Q, of_apply, mul_assoc]
  rw [hfac]; exact (rank_mul_le_left P Q).trans (by simpa using P.rank_le_card_width)

/-- Mode-`k` matricization (unfolding) of a `d`-way coordinate tensor `A` into a matrix with rows
indexed by `Fin (n k)` and columns indexed by the complementary multi-indices. -/
@[expose] def modeUnfold (k : Fin d) (A : ((j : Fin d) → Fin (n j)) → R) :
    Matrix (Fin (n k)) ((j : {j : Fin d // j ≠ k}) → Fin (n j)) R :=
  Matrix.of fun i rest ↦ A fun j ↦ if h : j = k then h ▸ i else rest ⟨j, h⟩

/-- Definitional expansion of `Matrix.modeUnfold`. -/
theorem modeUnfold_def (k : Fin d) (A : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k A =
      Matrix.of fun i rest ↦ A fun j ↦ if h : j = k then h ▸ i else rest ⟨j, h⟩ := rfl

/-- Entrywise evaluation of `Matrix.modeUnfold`. -/
@[simp, grind =] theorem modeUnfold_apply (k : Fin d) (A : ((j : Fin d) → Fin (n j)) → R)
    (i : Fin (n k)) (rest : (j : {j : Fin d // j ≠ k}) → Fin (n j)) :
    modeUnfold k A i rest = A fun j ↦ if h : j = k then h ▸ i else rest ⟨j, h⟩ := rfl

/-- Mode-`k` unfolding is injective for every mode `k : Fin d`. -/
theorem modeUnfold_injective (k : Fin d) :
    Function.Injective (modeUnfold (R := R) (n := n) k) := fun _ _ h ↦ funext fun idx ↦ by
  simpa only [modeUnfold_apply, show (fun j ↦ if hj : j = k then hj ▸ idx k else idx j) = idx
    from funext fun j ↦ by split_ifs with hj <;> [subst hj; skip] <;> rfl] using
      congr_arg (fun M ↦ M (idx k) (fun j ↦ idx j.val)) h

/-- Mode-`k` unfolding sends `0` to `0`. -/
theorem modeUnfold_zero [Zero R] (k : Fin d) :
    modeUnfold k (0 : ((j : Fin d) → Fin (n j)) → R) = 0 := by ext i rest; simp [modeUnfold_apply]

/-- Mode-`k` unfolding vanishes if and only if the tensor is `0`. -/
theorem modeUnfold_eq_zero_iff [Zero R] (k : Fin d)
    {A : ((j : Fin d) → Fin (n j)) → R} : modeUnfold k A = 0 ↔ A = 0 :=
  ⟨fun h ↦ modeUnfold_injective k (h.trans (modeUnfold_zero k).symm), (· ▸ modeUnfold_zero k)⟩

/-- Mode-`k` unfolding commutes with entrywise tensor addition. -/
theorem modeUnfold_add [Add R] (k : Fin d) (A B : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (A + B) = modeUnfold k A + modeUnfold k B := by ext i rest; simp [modeUnfold_apply]

/-- Mode-`k` unfolding commutes with entrywise tensor subtraction. -/
theorem modeUnfold_sub [Sub R] (k : Fin d) (A B : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (A - B) = modeUnfold k A - modeUnfold k B := by ext i rest; simp [modeUnfold_apply]

/-- Mode-`k` unfolding commutes with scalar multiplication. -/
theorem modeUnfold_smul {S : Type*} [SMul S R] (k : Fin d) (c : S)
    (A : ((j : Fin d) → Fin (n j)) → R) : modeUnfold k (c • A) = c • modeUnfold k A := by
  ext i rest; simp [modeUnfold_apply]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm isometry of mode-`k` unfolding. -/
theorem frobeniusNorm_modeUnfold_sq (k : Fin d) (A : ((j : Fin d) → Fin (n j)) → ℝ) :
    ‖modeUnfold k A‖ ^ 2 = frobeniusNorm A ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, sq_frobeniusNorm,
    frobeniusInner_def, ← Fintype.sum_prod_type
      (f := fun p : Fin (n k) × ((j : {j : Fin d // j ≠ k}) → Fin (n j)) ↦
        modeUnfold k A p.1 p.2 * modeUnfold k A p.1 p.2)]
  symm; let e := Equiv.piSplitAt k (fun j ↦ Fin (n j))
  refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
  rw [show modeUnfold k A (e idx).1 (e idx).2 = A idx by
    rw [modeUnfold_apply]; congr 1; funext j; split_ifs with hj <;> [subst hj; skip] <;> simp [e]]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm isometry of mode-`k` unfolding: `‖modeUnfold k A‖_F = frobeniusNorm A`. -/
theorem frobeniusNorm_modeUnfold (k : Fin d) (A : ((j : Fin d) → Fin (n j)) → ℝ) :
    ‖modeUnfold k A‖ = frobeniusNorm A :=
  (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg A)).mp (frobeniusNorm_modeUnfold_sq k A)

/-- Mode-`k` unfolding of a rank-one outer product is a rank-one outer-product matrix. -/
theorem modeUnfold_outerProd [CommSemiring R] (k : Fin d) (u : (j : Fin d) → Fin (n j) → R) :
    modeUnfold k (outerProd u) =
      vecMulVec (u k) (fun rest ↦ ∏ j : {j : Fin d // j ≠ k}, u j.val (rest j)) := by
  ext i rest; simp only [modeUnfold_apply, outerProd_apply, vecMulVec_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; simp only [↓reduceDIte]; congr 1
  exact (Finset.prod_subtype (Finset.univ.erase k)
    (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
    (fun j ↦ u j (if h : j = k then h ▸ i else rest ⟨j, h⟩))).trans
    (Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj])

/-- Every mode-`k` unfolding rank is a lower bound on `Matrix.cpRank`. -/
theorem rank_modeUnfold_le_cpRank {K : Type*} [CommSemiring K] [StrongRankCondition K] (k : Fin d)
    (A : ((j : Fin d) → Fin (n j)) → K) : (modeUnfold k A).rank ≤ cpRank A := by
  set r := cpRank A; rcases isCPDecomp_cpRank A with ⟨c, u, hA⟩
  have hunf : modeUnfold k A =
      ∑ t : Fin r, c t •
        vecMulVec (u t k) (fun rest ↦ ∏ j : {j : Fin d // j ≠ k}, u t j.val (rest j)) := by
    rw [hA]; ext i rest
    simp only [modeUnfold_apply, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, ← modeUnfold_outerProd]; rfl
  rw [hunf]; exact rank_sum_smul_vecMulVec_le c _ _

/-- General bipartition matricization (unfolding) of a `d`-way coordinate tensor `A` grouping
modes satisfying `p` as rows and modes satisfying `¬ p` as columns. -/
@[expose] def bipartitionUnfold (p : Fin d → Prop) [DecidablePred p]
    (A : ((j : Fin d) → Fin (n j)) → R) :
    Matrix ((j : {j : Fin d // p j}) → Fin (n j))
      ((j : {j : Fin d // ¬ p j}) → Fin (n j)) R :=
  Matrix.of fun i₁ i₂ ↦ A fun j ↦ if h : p j then i₁ ⟨j, h⟩ else i₂ ⟨j, h⟩

/-- Definitional expansion of `Matrix.bipartitionUnfold`. -/
theorem bipartitionUnfold_def (p : Fin d → Prop) [DecidablePred p]
    (A : ((j : Fin d) → Fin (n j)) → R) :
    bipartitionUnfold p A =
      Matrix.of fun i₁ i₂ ↦ A fun j ↦ if h : p j then i₁ ⟨j, h⟩ else i₂ ⟨j, h⟩ := rfl

/-- Entrywise evaluation of `Matrix.bipartitionUnfold`. -/
@[simp, grind =] theorem bipartitionUnfold_apply (p : Fin d → Prop) [DecidablePred p]
    (A : ((j : Fin d) → Fin (n j)) → R) (i₁ : (j : {j : Fin d // p j}) → Fin (n j))
    (i₂ : (j : {j : Fin d // ¬ p j}) → Fin (n j)) :
    bipartitionUnfold p A i₁ i₂ = A fun j ↦ if h : p j then i₁ ⟨j, h⟩ else i₂ ⟨j, h⟩ := rfl

/-- Bipartition unfolding of a rank-one outer product is a rank-one outer-product matrix. -/
theorem bipartitionUnfold_outerProd [CommSemiring R] (p : Fin d → Prop) [DecidablePred p]
    (u : (j : Fin d) → Fin (n j) → R) :
    bipartitionUnfold p (outerProd u) =
      vecMulVec (fun i₁ ↦ ∏ j : {j : Fin d // p j}, u j.val (i₁ j))
        (fun i₂ ↦ ∏ j : {j : Fin d // ¬ p j}, u j.val (i₂ j)) := by
  ext i₁ i₂; simp only [bipartitionUnfold_apply, outerProd_apply, vecMulVec_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]; congr 1
  · exact (Finset.prod_subtype (Finset.univ.filter p)
      (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
      (fun j ↦ u j (if h : p j then i₁ ⟨j, h⟩ else i₂ ⟨j, h⟩))).trans
      (Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj])
  · exact (Finset.prod_subtype (Finset.univ.filter (fun j ↦ ¬ p j))
      (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
      (fun j ↦ u j (if h : p j then i₁ ⟨j, h⟩ else i₂ ⟨j, h⟩))).trans
      (Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj])

/-- Every bipartition unfolding rank is a lower bound on `Matrix.cpRank`. -/
theorem rank_bipartitionUnfold_le_cpRank {K : Type*} [CommSemiring K] [StrongRankCondition K]
    (p : Fin d → Prop) [DecidablePred p] (A : ((j : Fin d) → Fin (n j)) → K) :
    (bipartitionUnfold p A).rank ≤ cpRank A := by
  set r := cpRank A; rcases isCPDecomp_cpRank A with ⟨c, u, hA⟩
  have hunf : bipartitionUnfold p A =
      ∑ t : Fin r, c t •
        vecMulVec (fun i₁ ↦ ∏ j : {j : Fin d // p j}, u t j.val (i₁ j))
          (fun i₂ ↦ ∏ j : {j : Fin d // ¬ p j}, u t j.val (i₂ j)) := by
    rw [hA]; ext i₁ i₂
    simp only [bipartitionUnfold_apply, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, ← bipartitionUnfold_outerProd]; rfl
  rw [hunf]; exact rank_sum_smul_vecMulVec_le c _ _

end UnfoldingRankBounds

/-! ### 1b. Multilinear (Tucker) rank -/

section MultilinearRank

/-- The multilinear (Tucker) rank tuple `k ↦ (modeUnfold k A).rank` of a `d`-way tensor `A`. -/
@[expose] noncomputable def multilinearRank {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) : Fin d → ℕ := fun k ↦ (modeUnfold k A).rank

/-- Definitional expansion of `Matrix.multilinearRank`. -/
theorem multilinearRank_def {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) :
    multilinearRank A = fun k ↦ (modeUnfold k A).rank := rfl

/-- Coordinate evaluation of `Matrix.multilinearRank`. -/
@[simp, grind =] theorem multilinearRank_apply {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) :
    multilinearRank A k = (modeUnfold k A).rank := rfl

/-- The multilinear rank of the zero tensor is `0`. -/
@[simp, grind =] theorem multilinearRank_zero {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [Nontrivial K] : multilinearRank (0 : ((k : Fin d) → Fin (n k)) → K) = 0 := by
  funext k; rw [multilinearRank_apply, modeUnfold_zero, Matrix.rank_zero]; rfl

/-- Over a field `K`, `multilinearRank A k = 0` holds if and only if `A = 0`. -/
@[grind =] theorem multilinearRank_apply_eq_zero_iff {d : ℕ} {n : Fin d → ℕ} {K : Type*}
    [Field K] (A : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) :
    multilinearRank A k = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, (· ▸ congr_fun multilinearRank_zero k)⟩
  have hbot : LinearMap.range (modeUnfold k A).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp
      ((Matrix.finrank_range_mulVecLin (modeUnfold k A)).trans
        ((multilinearRank_apply A k).symm.trans h))
  refine (modeUnfold_eq_zero_iff k).mp ?_; ext i rest; classical
  have hmem : (modeUnfold k A).mulVecLin (Pi.single rest 1) ∈
      LinearMap.range (modeUnfold k A).mulVecLin := LinearMap.mem_range_self _ _
  rw [hbot, Submodule.mem_bot] at hmem; simpa [mulVec_single] using congr_fun hmem i

/-- Over a field `K` and for positive tensor order `0 < d`, `multilinearRank A = 0 ↔ A = 0`. -/
@[simp, grind =] theorem multilinearRank_eq_zero_iff {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ}
    {K : Type*} [Field K] {A : ((k : Fin d) → Fin (n k)) → K} :
    multilinearRank A = 0 ↔ A = 0 :=
  ⟨fun h ↦ (multilinearRank_apply_eq_zero_iff A ⟨0, hd⟩).mp (congr_fun h ⟨0, hd⟩),
    (· ▸ multilinearRank_zero)⟩

/-- Mode-`k` multilinear rank is bounded above by the ambient mode dimension `n k`. -/
theorem multilinearRank_le_dim {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] (A : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) :
    multilinearRank A k ≤ n k := by
  rw [multilinearRank_apply]; simpa using (modeUnfold k A).rank_le_card_height

/-- Mode-`k` multilinear rank is bounded above by the product of complementary mode dimensions. -/
theorem multilinearRank_le_prod_compl {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] (A : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) :
    multilinearRank A k ≤ ∏ j : {j : Fin d // j ≠ k}, n j.val := by
  rw [multilinearRank_apply]
  simpa only [Fintype.card_pi, Fintype.card_fin] using (modeUnfold k A).rank_le_card_width

/-- Mode-`k` multilinear rank is bounded above by the canonical polyadic rank `cpRank A`. -/
theorem multilinearRank_le_cpRank {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] (A : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) :
    multilinearRank A k ≤ cpRank A := rank_modeUnfold_le_cpRank k A

/-- Scalar multiplication does not increase `Matrix.multilinearRank` over a field `K`. -/
theorem multilinearRank_smul_le {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] (a : K)
    (A : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) :
    multilinearRank (a • A) k ≤ multilinearRank A k := by
  rw [multilinearRank_apply, multilinearRank_apply, modeUnfold_smul,
    ← finrank_span_range_col, ← finrank_span_range_col]
  have : FiniteDimensional K (Submodule.span K (Set.range (modeUnfold k A).col)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  exact Submodule.finrank_mono (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦
    hj ▸ Submodule.smul_mem _ a (Submodule.subset_span ⟨j, rfl⟩))

/-- Nonzero scalar multiplication over a field preserves `Matrix.multilinearRank`. -/
theorem multilinearRank_smul_eq {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] {a : K}
    (ha : a ≠ 0) (A : ((k : Fin d) → Fin (n k)) → K) :
    multilinearRank (a • A) = multilinearRank A := by
  funext k; rw [multilinearRank_apply, multilinearRank_apply, modeUnfold_smul]
  exact rank_smul_of_mem_nonZeroDivisors (modeUnfold k A) (mem_nonZeroDivisors_of_ne_zero ha)

/-- Subadditivity of `Matrix.multilinearRank` over a field `K`. -/
theorem multilinearRank_add_le {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (A B : ((k : Fin d) → Fin (n k)) → K) (k : Fin d) :
    multilinearRank (A + B) k ≤ multilinearRank A k + multilinearRank B k := by
  simp only [multilinearRank_apply, modeUnfold_add, ← finrank_span_range_col]
  let SA := Submodule.span K (Set.range (modeUnfold k A).col)
  let SB := Submodule.span K (Set.range (modeUnfold k B).col)
  have : FiniteDimensional K SA := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have : FiniteDimensional K SB := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have : FiniteDimensional K ↥(SA ⊔ SB) := Submodule.finiteDimensional_sup SA SB
  have hle : Submodule.span K (Set.range (modeUnfold k A + modeUnfold k B).col) ≤ SA ⊔ SB :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq SA SB
  have hmono := Submodule.finrank_mono hle
  change Module.finrank K ↥(Submodule.span K (Set.range (modeUnfold k A + modeUnfold k B).col)) ≤
    Module.finrank K ↥SA + Module.finrank K ↥SB
  omega

/-- Every rank-one outer product has mode-`k` multilinear rank at most `1`. -/
theorem multilinearRank_outerProd_le_one {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommSemiring K]
    [StrongRankCondition K] (u : (j : Fin d) → Fin (n j) → K) (k : Fin d) :
    multilinearRank (outerProd u) k ≤ 1 := by
  rw [multilinearRank_apply, modeUnfold_outerProd]; exact Matrix.rank_vecMulVec_le _ _

/-- Over a field `K`, every nonzero rank-one outer product has mode-`k` multilinear rank `1`. -/
theorem multilinearRank_outerProd_eq_one {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    {u : (j : Fin d) → Fin (n j) → K} (hu : outerProd u ≠ 0) (k : Fin d) :
    multilinearRank (outerProd u) k = 1 := by
  have hle := multilinearRank_outerProd_le_one u k
  have hne := mt (multilinearRank_apply_eq_zero_iff (outerProd u) k).mp hu
  omega

/-- Exact value of `Matrix.multilinearRank (outerProd u) k` over a field `K`. -/
theorem multilinearRank_outerProd {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
    (u : (j : Fin d) → Fin (n j) → K) (k : Fin d) :
    multilinearRank (outerProd u) k = @ite ℕ (outerProd u = 0) (Classical.propDecidable _) 0 1 := by
  split_ifs with h
  · rw [h, multilinearRank_zero]; rfl
  · exact multilinearRank_outerProd_eq_one h k

end MultilinearRank

/-! ### 2. Real orthogonal CP rank -/

section OrthogonalRank
variable {d : ℕ} {n : Fin d → ℕ}

/-- A real coordinate tensor `A` admits an *orthogonal CP decomposition* of length `r` if it is a
sum of `r` pairwise Frobenius-orthogonal weighted rank-one outer products. -/
@[expose] def IsOrthogonalCPDecomp (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : ℕ) : Prop :=
  ∃ (c : Fin r → ℝ) (u : Fin r → (k : Fin d) → Fin (n k) → ℝ),
    A = ∑ t : Fin r, c t • outerProd (u t) ∧
    Pairwise fun i j ↦ frobeniusInner (c i • outerProd (u i)) (c j • outerProd (u j)) = 0

/-- Definitional expansion of `Matrix.IsOrthogonalCPDecomp`. -/
theorem isOrthogonalCPDecomp_def (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : ℕ) :
    IsOrthogonalCPDecomp A r ↔
      ∃ (c : Fin r → ℝ) (u : Fin r → (k : Fin d) → Fin (n k) → ℝ),
        A = ∑ t : Fin r, c t • outerProd (u t) ∧
        Pairwise fun i j ↦ frobeniusInner (c i • outerProd (u i)) (c j • outerProd (u j)) = 0 :=
  Iff.rfl

/-- A real coordinate tensor `A` admits a *normalized orthogonal CP decomposition* of length `r` if
it is a weighted sum of `r` pairwise Frobenius-orthogonal rank-one outer products whose mode
vectors all have unit Euclidean norm (`u t k ⬝ᵥ u t k = 1`). -/
@[expose] def IsNormalizedOrthogonalCPD (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : ℕ) : Prop :=
  ∃ (c : Fin r → ℝ) (u : Fin r → (k : Fin d) → Fin (n k) → ℝ),
    A = ∑ t : Fin r, c t • outerProd (u t) ∧
    (∀ t k, dotProduct (u t k) (u t k) = 1) ∧
    Pairwise fun i j ↦ frobeniusInner (outerProd (u i)) (outerProd (u j)) = 0

/-- Definitional expansion of `Matrix.IsNormalizedOrthogonalCPD`. -/
theorem isNormalizedOrthogonalCPD_def (A : ((k : Fin d) → Fin (n k)) → ℝ) (r : ℕ) :
    IsNormalizedOrthogonalCPD A r ↔
      ∃ (c : Fin r → ℝ) (u : Fin r → (k : Fin d) → Fin (n k) → ℝ),
        A = ∑ t : Fin r, c t • outerProd (u t) ∧
        (∀ t k, dotProduct (u t k) (u t k) = 1) ∧
        Pairwise fun i j ↦ frobeniusInner (outerProd (u i)) (outerProd (u j)) = 0 :=
  Iff.rfl

/-- Every normalized orthogonal CP decomposition is an orthogonal CP decomposition. -/
theorem IsNormalizedOrthogonalCPD.isOrthogonalCPDecomp {A : ((k : Fin d) → Fin (n k)) → ℝ}
    {r : ℕ} (h : IsNormalizedOrthogonalCPD A r) : IsOrthogonalCPDecomp A r := by
  rcases h with ⟨c, u, hA, -, horth⟩
  refine ⟨c, u, hA, fun i j hij ↦ ?_⟩; dsimp only
  rw [frobeniusInner_smul_left, frobeniusInner_smul_right, horth hij, mul_zero, mul_zero]

/-- Every orthogonal CP decomposition is in particular a CP decomposition. -/
theorem IsOrthogonalCPDecomp.isCPDecomp {A : ((k : Fin d) → Fin (n k)) → ℝ} {r : ℕ}
    (h : IsOrthogonalCPDecomp A r) : IsCPDecomp A r := by
  rcases h with ⟨c, u, hA, -⟩; exact ⟨c, u, hA⟩

/-- The zero tensor admits an orthogonal CP decomposition of length `0`. -/
theorem isOrthogonalCPDecomp_zero :
    IsOrthogonalCPDecomp (0 : ((k : Fin d) → Fin (n k)) → ℝ) 0 :=
  ⟨Fin.elim0, Fin.elim0, by simp, fun i ↦ Fin.elim0 i⟩

/-- Every rank-one outer product admits an orthogonal CP decomposition of length `1`. -/
theorem isOrthogonalCPDecomp_outerProd (u : (k : Fin d) → Fin (n k) → ℝ) :
    IsOrthogonalCPDecomp (outerProd u) 1 :=
  ⟨fun _ ↦ 1, fun _ ↦ u, by simp, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- Monotonicity of `Matrix.IsOrthogonalCPDecomp` in the number of terms `r`. -/
theorem IsOrthogonalCPDecomp.mono {A : ((k : Fin d) → Fin (n k)) → ℝ} {r₁ r₂ : ℕ}
    (h : IsOrthogonalCPDecomp A r₁) (hle : r₁ ≤ r₂) : IsOrthogonalCPDecomp A r₂ := by
  rcases h with ⟨c, u, rfl, horth⟩
  refine ⟨_, _, sum_smul_outerProd_extend hle c u, fun i j hij ↦ ?_⟩; dsimp only
  by_cases hi : i.val < r₁
  · by_cases hj : j.val < r₁
    · have hne : (⟨i.val, hi⟩ : Fin r₁) ≠ ⟨j.val, hj⟩ := fun heq ↦ hij (Fin.ext (Fin.mk.inj heq))
      simpa [hi, hj] using horth hne
    · simp [hj]
  · simp [hi]

/-- Scalar multiplication preserves orthogonal CP decomposition length. -/
theorem IsOrthogonalCPDecomp.smul {A : ((k : Fin d) → Fin (n k)) → ℝ} {r : ℕ} (a : ℝ)
    (hA : IsOrthogonalCPDecomp A r) : IsOrthogonalCPDecomp (a • A) r := by
  rcases hA with ⟨c, u, rfl, horth⟩
  refine ⟨fun t ↦ a * c t, u, ?_, fun i j hij ↦ ?_⟩
  · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_smul ..
  · dsimp only
    rw [mul_smul, mul_smul, frobeniusInner_smul_left, frobeniusInner_smul_right, horth hij,
      mul_zero, mul_zero]

/-- Mode permutation preserves orthogonal CP decomposition length. -/
theorem IsOrthogonalCPDecomp.permuteModes {A : ((k : Fin d) → Fin (n k)) → ℝ} {r : ℕ}
    (σ : Fin d ≃ Fin d) (hA : IsOrthogonalCPDecomp A r) :
    IsOrthogonalCPDecomp (Matrix.permuteModes ℝ σ A) r := by
  rcases hA with ⟨c, u, rfl, horth⟩
  refine ⟨c, fun t k' ↦ u t (σ k'), ?_, fun i j hij ↦ ?_⟩
  · rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, permuteModes_outerProd]
  · dsimp only
    have heq : ∀ t, c t • outerProd (fun k' ↦ u t (σ k')) =
        Matrix.permuteModes ℝ σ (c t • outerProd (u t)) := fun t ↦ by
      rw [map_smul, permuteModes_outerProd]
    rw [heq i, heq j]; exact (frobeniusInner_permuteModes σ _ _).trans (horth hij)

/-- Casting mode dimensions along an equality preserves orthogonal CP decomposition length. -/
theorem IsOrthogonalCPDecomp.castDimTensor {n₁ n₂ : Fin d → ℕ} (heq : n₁ = n₂)
    {A : ((k : Fin d) → Fin (n₁ k)) → ℝ} {r : ℕ} (hA : IsOrthogonalCPDecomp A r) :
    IsOrthogonalCPDecomp (castDimTensor heq A) r := by
  subst heq; simpa only [castDimTensor_rfl] using hA

/-- Every real finite coordinate tensor admits a normalized orthogonal CP decomposition of length
`∏ k, n k` via the standard coordinate basis. -/
theorem exists_isNormalizedOrthogonalCPD (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    IsNormalizedOrthogonalCPD A (∏ k : Fin d, n k) := by
  refine ⟨_, _, eq_sum_stdBasis_outerProd A, fun t k ↦ by simp [dotProduct, Pi.single_apply], ?_⟩
  intro i j hij; rw [frobeniusInner_outerProd_eq_zero_iff]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun h ↦ hij ((colMajorEquiv n).symm.injective h))
  exact ⟨k, by simp [dotProduct, Pi.single_apply, hk.symm]⟩

/-- Every real finite coordinate tensor admits an orthogonal CP decomposition of length
`∏ k, n k`. -/
theorem exists_isOrthogonalCPDecomp (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    IsOrthogonalCPDecomp A (∏ k : Fin d, n k) :=
  (exists_isNormalizedOrthogonalCPD A).isOrthogonalCPDecomp

/-- The extended orthogonal CP rank of a real coordinate tensor `A` in `ℕ∞`. -/
@[expose] noncomputable def eOrthogonalRank (A : ((k : Fin d) → Fin (n k)) → ℝ) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ m : ℕ, r = m ∧ IsOrthogonalCPDecomp A m}

/-- Definitional expansion of `Matrix.eOrthogonalRank`. -/
theorem eOrthogonalRank_def (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    eOrthogonalRank A = sInf {r : ℕ∞ | ∃ m : ℕ, r = m ∧ IsOrthogonalCPDecomp A m} := rfl

/-- The orthogonal CP rank of a real coordinate tensor `A` in `ℕ`. -/
@[expose] noncomputable def orthogonalRank (A : ((k : Fin d) → Fin (n k)) → ℝ) : ℕ :=
  (eOrthogonalRank A).toNat

/-- Definitional expansion of `Matrix.orthogonalRank`. -/
theorem orthogonalRank_def (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    orthogonalRank A = (eOrthogonalRank A).toNat := rfl

/-- The extended orthogonal rank of every finite real coordinate tensor is finite (`≠ ⊤`). -/
theorem eOrthogonalRank_ne_top (A : ((k : Fin d) → Fin (n k)) → ℝ) : eOrthogonalRank A ≠ ⊤ :=
  sInf_natPred_ne_top (exists_isOrthogonalCPDecomp A)

/-- Casting `Matrix.orthogonalRank A` to `ℕ∞` recovers `Matrix.eOrthogonalRank A`. -/
@[simp, grind =] theorem coe_orthogonalRank_eq_eOrthogonalRank
    (A : ((k : Fin d) → Fin (n k)) → ℝ) : (orthogonalRank A : ℕ∞) = eOrthogonalRank A :=
  ENat.natCast_toNat (eOrthogonalRank_ne_top A)

/-- Every real coordinate tensor `A` realizes an orthogonal CP decomposition of length
`orthogonalRank A`. -/
theorem isOrthogonalCPDecomp_orthogonalRank (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    IsOrthogonalCPDecomp A (orthogonalRank A) := natPred_toNat_sInf (exists_isOrthogonalCPDecomp A)

/-- Upper-bound characterization: `orthogonalRank A ≤ r ↔ IsOrthogonalCPDecomp A r`. -/
theorem orthogonalRank_le_iff {A : ((k : Fin d) → Fin (n k)) → ℝ} {r : ℕ} :
    orthogonalRank A ≤ r ↔ IsOrthogonalCPDecomp A r :=
  ⟨fun hle ↦ (isOrthogonalCPDecomp_orthogonalRank A).mono hle, fun h ↦ toNat_sInf_le_of_pred h⟩

/-- Any orthogonal CP decomposition of length `r` bounds `orthogonalRank A ≤ r`. -/
theorem orthogonalRank_le_of_isOrthogonalCPDecomp {A : ((k : Fin d) → Fin (n k)) → ℝ} {r : ℕ}
    (h : IsOrthogonalCPDecomp A r) : orthogonalRank A ≤ r := orthogonalRank_le_iff.mpr h

/-- Lower-bound characterization: `r ≤ orthogonalRank A` iff every orthogonal CP decomposition has
length `≥ r`. -/
theorem le_orthogonalRank_iff {A : ((k : Fin d) → Fin (n k)) → ℝ} {r : ℕ} :
    r ≤ orthogonalRank A ↔ ∀ m : ℕ, IsOrthogonalCPDecomp A m → r ≤ m :=
  le_toNat_sInf_iff (exists_isOrthogonalCPDecomp A)

/-- CP rank is always bounded above by orthogonal CP rank: `cpRank A ≤ orthogonalRank A`. -/
theorem cpRank_le_orthogonalRank (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    cpRank A ≤ orthogonalRank A :=
  cpRank_le_of_isCPDecomp (isOrthogonalCPDecomp_orthogonalRank A).isCPDecomp

/-- The orthogonal rank of the zero tensor is `0`. -/
@[simp, grind =] theorem orthogonalRank_zero :
    orthogonalRank (0 : ((k : Fin d) → Fin (n k)) → ℝ) = 0 :=
  Nat.eq_zero_of_le_zero (orthogonalRank_le_of_isOrthogonalCPDecomp isOrthogonalCPDecomp_zero)

/-- A real tensor has orthogonal rank `0` if and only if it is the zero tensor. -/
@[simp, grind =] theorem orthogonalRank_eq_zero_iff {A : ((k : Fin d) → Fin (n k)) → ℝ} :
    orthogonalRank A = 0 ↔ A = 0 := by
  rw [← Nat.le_zero, orthogonalRank_le_iff, isOrthogonalCPDecomp_def]
  exact ⟨fun ⟨_, _, h, _⟩ ↦ by simpa using h, fun h ↦ h ▸ isOrthogonalCPDecomp_zero⟩

/-- Every rank-one outer product has orthogonal rank at most `1`. -/
theorem orthogonalRank_outerProd_le_one (u : (k : Fin d) → Fin (n k) → ℝ) :
    orthogonalRank (outerProd u) ≤ 1 :=
  orthogonalRank_le_of_isOrthogonalCPDecomp (isOrthogonalCPDecomp_outerProd u)

/-- Every nonzero rank-one outer product has orthogonal rank exactly `1`. -/
theorem orthogonalRank_outerProd_eq_one {u : (k : Fin d) → Fin (n k) → ℝ} (hu : outerProd u ≠ 0) :
    orthogonalRank (outerProd u) = 1 := by
  have hle := orthogonalRank_outerProd_le_one u
  have hne : orthogonalRank (outerProd u) ≠ 0 := mt orthogonalRank_eq_zero_iff.mp hu
  omega

/-- Scaling a real tensor does not increase its orthogonal rank. -/
theorem orthogonalRank_smul_le (a : ℝ) (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    orthogonalRank (a • A) ≤ orthogonalRank A :=
  orthogonalRank_le_of_isOrthogonalCPDecomp ((isOrthogonalCPDecomp_orthogonalRank A).smul a)

/-- Nonzero real scalar multiplication preserves orthogonal rank. -/
theorem orthogonalRank_smul_eq {a : ℝ} (ha : a ≠ 0) (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    orthogonalRank (a • A) = orthogonalRank A :=
  le_antisymm (orthogonalRank_smul_le a A) <|
    calc orthogonalRank A = orthogonalRank (a⁻¹ • (a • A)) := by rw [inv_smul_smul₀ ha]
      _ ≤ orthogonalRank (a • A) := orthogonalRank_smul_le a⁻¹ (a • A)

/-- Mode permutation preserves orthogonal rank. -/
@[simp, grind =] theorem orthogonalRank_permuteModes (σ : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    orthogonalRank (permuteModes ℝ σ A) = orthogonalRank A := by
  refine le_antisymm
    (orthogonalRank_le_of_isOrthogonalCPDecomp
      ((isOrthogonalCPDecomp_orthogonalRank A).permuteModes σ)) ?_
  set r := orthogonalRank (permuteModes ℝ σ A)
  rcases isOrthogonalCPDecomp_orthogonalRank (permuteModes ℝ σ A) with ⟨c, u', hu', horth⟩
  let u : Fin r → (k : Fin d) → Fin (n k) → ℝ := fun t k θ_k ↦
    u' t (σ.symm k) (cast (congr_arg (fun j ↦ Fin (n j)) (σ.apply_symm_apply k)).symm θ_k)
  have hterm : ∀ t, permuteModes ℝ σ (c t • outerProd (u t)) = c t • outerProd (u' t) := fun t ↦ by
    have hsymm : (permuteModes ℝ σ).symm (c t • outerProd (u' t)) = c t • outerProd (u t) := by
      rw [map_smul, permuteModes_symm_outerProd]
    rw [← hsymm, LinearEquiv.apply_symm_apply]
  refine orthogonalRank_le_of_isOrthogonalCPDecomp ⟨c, u, ?_, fun i j hij ↦ ?_⟩
  · apply (permuteModes ℝ σ).injective; rw [hu', map_sum]
    exact (Finset.sum_congr rfl fun t _ ↦ hterm t).symm
  · dsimp only; rw [← frobeniusInner_permuteModes σ, hterm i, hterm j, horth hij]

/-- Casting mode dimensions along an equality preserves orthogonal rank. -/
@[simp, grind =] theorem orthogonalRank_castDimTensor {n₁ n₂ : Fin d → ℕ} (heq : n₁ = n₂)
    (A : ((k : Fin d) → Fin (n₁ k)) → ℝ) :
    orthogonalRank (castDimTensor heq A) = orthogonalRank A := by subst heq; simp

/-- The orthogonal rank of any real coordinate tensor is bounded by `∏ k, n k`. -/
theorem orthogonalRank_le_prod (A : ((k : Fin d) → Fin (n k)) → ℝ) :
    orthogonalRank A ≤ ∏ k : Fin d, n k :=
  orthogonalRank_le_of_isOrthogonalCPDecomp (exists_isOrthogonalCPDecomp A)

/-- Pythagorean squared Frobenius norm for an explicit normalized orthogonal CP sum:
`‖∑ t, c t • outerProd (u t)‖_F² = ∑ t, (c t)²`. -/
theorem sq_frobeniusNorm_sum_of_normalized_orthogonal {r : ℕ}
    (c : Fin r → ℝ) (u : Fin r → (k : Fin d) → Fin (n k) → ℝ)
    (hunit : ∀ t k, dotProduct (u t k) (u t k) = 1)
    (horth : Pairwise fun i j ↦ frobeniusInner (outerProd (u i)) (outerProd (u j)) = 0) :
    frobeniusNorm (∑ t : Fin r, c t • outerProd (u t)) ^ 2 = ∑ t : Fin r, c t ^ 2 := by
  have horth' : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).Pairwise
      fun i j ↦ frobeniusInner (c i • outerProd (u i)) (c j • outerProd (u j)) = 0 := by
    intro i _ j _ hij
    rw [frobeniusInner_smul_left, frobeniusInner_smul_right, horth hij, mul_zero, mul_zero]
  rw [sq_frobeniusNorm_sum_of_pairwise_orthogonal Finset.univ _ horth']
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hnorm : frobeniusNorm (outerProd (u t)) = 1 := by
    rw [frobeniusNorm_outerProd]
    exact Finset.prod_eq_one fun k _ ↦ by rw [hunit t k, Real.sqrt_one]
  rw [frobeniusNorm_smul, hnorm, mul_one, sq_abs]

/-- Any tensor admitting a normalized orthogonal CP decomposition satisfies the Pythagorean
squared Frobenius norm identity `‖A‖_F² = ∑ t, (c t)²` for its weights `c`. -/
theorem sq_frobeniusNorm_of_isNormalizedOrthogonalCPD {r : ℕ}
    {A : ((k : Fin d) → Fin (n k)) → ℝ} (hA : IsNormalizedOrthogonalCPD A r) :
    ∃ (c : Fin r → ℝ) (u : Fin r → (k : Fin d) → Fin (n k) → ℝ),
      A = ∑ t : Fin r, c t • outerProd (u t) ∧
      (∀ t k, dotProduct (u t k) (u t k) = 1) ∧
      (Pairwise fun i j ↦ frobeniusInner (outerProd (u i)) (outerProd (u j)) = 0) ∧
      frobeniusNorm A ^ 2 = ∑ t : Fin r, c t ^ 2 := by
  rcases hA with ⟨c, u, rfl, hunit, horth⟩
  exact ⟨c, u, rfl, hunit, horth, sq_frobeniusNorm_sum_of_normalized_orthogonal c u hunit horth⟩

end OrthogonalRank

/-! ### 3. Real QR and column-space orthonormal factorization bridges -/

section RealQRBridges

/-- Over `ℝ`, unitary columns (`Qᴴ * Q = 1`) coincide with orthonormal columns (`Qᵀ * Q = 1`). -/
theorem isUnitaryCols_real_iff_isOrthonormalCols {m n : Type*} [Fintype m] [DecidableEq n]
    (Q : Matrix m n ℝ) : Q.IsUnitaryCols ↔ Q.IsOrthonormalCols := by
  rw [isUnitaryCols_iff, isOrthonormalCols_iff, conjTranspose_eq_transpose_of_trivial]

/-- **Real full rectangular QR factorization**: every real `m × n` matrix factors as `A = Q * R`
with `Q ∈ orthogonalGroup (Fin m) ℝ` and `R` upper trapezoidal. -/
theorem exists_real_qr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin m) (Fin m) ℝ, ∃ R : Matrix (Fin m) (Fin n) ℝ,
      Q ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ R.IsUpperTrapezoidal ∧ A = Q * R := by
  obtain ⟨Q, hQ, R, hR, -, hA⟩ := exists_qr_factorization A
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [mem_orthogonalGroup_iff']
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff').mp hQ
  exact ⟨Q, R, hQ_orth, hR, hA⟩

/-- **Real thin QR factorization**: for `n ≤ m`, every real `m × n` matrix factors as `A = Q * R`
with `Q.IsOrthonormalCols` and `R` upper triangular. -/
theorem exists_real_thin_qr {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin m) (Fin n) ℝ, ∃ R : Matrix (Fin n) (Fin n) ℝ,
      Q.IsOrthonormalCols ∧ R.IsUpperTriangular ∧ A = Q * R := by
  obtain ⟨Q, R, hQ, hR, -, hA, -⟩ := exists_thin_qr_factorization hmn A
  exact ⟨Q, R, (isUnitaryCols_real_iff_isOrthonormalCols Q).mp hQ, hR, hA⟩

/-- **Real economy (`min m n`) QR factorization**: every real `m × n` matrix factors as
`A = Q * R` with `Q : Matrix (Fin m) (Fin (min m n)) ℝ` having orthonormal columns and
`R : Matrix (Fin (min m n)) (Fin n) ℝ` upper trapezoidal. -/
theorem exists_real_rank_qr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin m) (Fin (min m n)) ℝ, ∃ R : Matrix (Fin (min m n)) (Fin n) ℝ,
      Q.IsOrthonormalCols ∧ R.IsUpperTrapezoidal ∧ A = Q * R := by
  obtain ⟨Q₀, R₀, hQ₀, hR₀, hA⟩ := exists_real_qr A
  have hkm : min m n ≤ m := Nat.min_le_left m n
  let Q : Matrix (Fin m) (Fin (min m n)) ℝ := Q₀.submatrix id (Fin.castLE hkm)
  let R : Matrix (Fin (min m n)) (Fin n) ℝ := R₀.submatrix (Fin.castLE hkm) id
  have hQ : Q.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; rw [mem_orthogonalGroup_iff'] at hQ₀; ext i j
    have hQQ : (Q₀ᵀ * Q₀) (Fin.castLE hkm i) (Fin.castLE hkm j) =
        (1 : Matrix (Fin m) (Fin m) ℝ) (Fin.castLE hkm i) (Fin.castLE hkm j) := by rw [hQ₀]
    simpa only [Q, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using hQQ
  have hR : R.IsUpperTrapezoidal := isUpperTrapezoidal_iff.mpr fun i j hji ↦
    isUpperTrapezoidal_iff.mp hR₀ (Fin.castLE hkm i) j (by simpa using hji)
  have hQR : A = Q * R := by
    rw [hA]; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hkm)))]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hkm hab]; rfl
    · intro l _ hl
      have hge : min m n ≤ l.val := by
        by_contra hlt
        exact hl (Finset.mem_image.mpr ⟨⟨l.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      have hnl : n ≤ l.val := by have := l.isLt; omega
      rw [isUpperTrapezoidal_iff.mp hR₀ l j (lt_of_lt_of_le j.isLt hnl), mul_zero]
  exact ⟨Q, R, hQ, hR, hQR⟩

/-- **Real exact-rank column-space orthonormal factorization**: every real `m × n` matrix factors
as `A = Q * R` with `Q : Matrix (Fin m) (Fin A.rank) ℝ` having orthonormal columns. -/
theorem exists_real_colSpace_factor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin m) (Fin A.rank) ℝ, ∃ R : Matrix (Fin A.rank) (Fin n) ℝ,
      Q.IsOrthonormalCols ∧ A = Q * R := by
  let e : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    LinearMap.range (e.toLinearMap.comp A.mulVecLin)
  have hfin : Module.finrank ℝ S = A.rank := by
    rw [show S = Submodule.map e.toLinearMap (LinearMap.range A.mulVecLin) from
      LinearMap.range_comp A.mulVecLin e.toLinearMap, LinearEquiv.finrank_map_eq,
      Matrix.finrank_range_mulVecLin]
  let b : OrthonormalBasis (Fin A.rank) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr hfin)
  let Q : Matrix (Fin m) (Fin A.rank) ℝ :=
    Matrix.of fun i k ↦ (b k : EuclideanSpace ℝ (Fin m)).ofLp i
  have hQ : Q.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext k₁ k₂; rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪(b k₁ : EuclideanSpace ℝ (Fin m)), (b k₂ : EuclideanSpace ℝ (Fin m))⟫_ℝ =
        if k₁ = k₂ then 1 else 0 := by
      simpa [Submodule.coe_inner, eq_comm] using orthonormal_iff_ite.mp b.orthonormal k₁ k₂
    rw [← hinner, PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Q, mul_comm]
  refine ⟨Q, Qᵀ * A, hQ, ?_⟩; ext i j
  let v : EuclideanSpace ℝ (Fin m) := e (A.col j)
  have hvS : v ∈ S := ⟨Pi.single j 1, by simp [LinearMap.comp_apply, mulVec_single, v]⟩
  have hrepr := congr_arg (fun x : S ↦ (x : EuclideanSpace ℝ (Fin m)).ofLp i)
    (b.sum_repr ⟨v, hvS⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply,
    Submodule.coe_inner] at hrepr
  have hvi : v.ofLp i = A i j := rfl
  rw [← hvi, ← hrepr, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply, PiLp.inner_apply, mul_comm]; congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by simp [Q, v, e, col_apply, mul_comm]

/-- Restricting columns of a real orthonormal-column matrix along an injective index map preserves
column orthonormality. -/
theorem isOrthonormalCols_submatrix {m n p : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) {f : Fin p → Fin n} (hf : Function.Injective f) :
    (Q.submatrix id f).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]; ext i j
  have hij : (Qᵀ * Q) (f i) (f j) = (1 : Matrix (Fin n) (Fin n) ℝ) (f i) (f j) := by
    rw [isOrthonormalCols_iff.mp hQ]
  simpa [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff] using hij

/-- Any real `m × r₀` matrix `Q₀` with orthonormal columns extends for `r₀ ≤ r ≤ m` to a real
`m × r` orthonormal-column matrix `Q` via an isometric column embedding `Q₀ = Q * E`. -/
theorem exists_orthonormalCols_extension {m r₀ r : ℕ} (hr₀ : r₀ ≤ r) (hr : r ≤ m)
    {Q₀ : Matrix (Fin m) (Fin r₀) ℝ} (hQ₀ : Q₀.IsOrthonormalCols) :
    ∃ (Q : Matrix (Fin m) (Fin r) ℝ) (E : Matrix (Fin r) (Fin r₀) ℝ),
      Q.IsOrthonormalCols ∧ E.IsOrthonormalCols ∧ Q₀ = Q * E := by
  obtain ⟨Q_full, R_full, hQ_full, hR_full, hQR⟩ := exists_real_qr Q₀
  let Q := Q_full.submatrix id (Fin.castLE hr)
  let E := R_full.submatrix (Fin.castLE hr) id
  have hQ : Q.IsOrthonormalCols := isOrthonormalCols_submatrix
    (isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ_full))
    (Fin.castLE_injective hr)
  have hQE : Q₀ = Q * E := by
    rw [hQR]; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr)))]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hr hab]; rfl
    · intro l _ hl
      have hge : r ≤ l.val := Nat.le_of_not_lt fun hlt ↦
        hl (Finset.mem_image.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [isUpperTrapezoidal_iff.mp hR_full l j (lt_of_lt_of_le j.isLt (hr₀.trans hge)), mul_zero]
  have hE : E.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    calc Eᵀ * E = Eᵀ * ((Qᵀ * Q) * E) := by rw [isOrthonormalCols_iff.mp hQ, Matrix.one_mul]
      _ = (Q * E)ᵀ * (Q * E) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q₀ᵀ * Q₀ := by rw [← hQE]
      _ = 1 := isOrthonormalCols_iff.mp hQ₀
  exact ⟨Q, E, hQ, hE, hQE⟩

end RealQRBridges

/-! ### 4. Orthogonal Tucker decompositions and sum-of-outer-products conversion -/

section TuckerDecomp

/-- A bundled order-`d` *Tucker decomposition* of ambient shape `n : Fin d → ℕ` and multilinear
core shape `r : Fin d → ℕ` over `R`, consisting of a core tensor `core` and mode factor matrices
`factors k : Matrix (Fin (n k)) (Fin (r k)) R`. -/
@[ext]
structure TuckerDecomp (d : ℕ) (n r : Fin d → ℕ) (R : Type*) where
  /-- The multilinear core tensor of dimensions `r 0 × ⋯ × r (d - 1)`. -/
  core : ((k : Fin d) → Fin (r k)) → R
  /-- Mode-`k` factor matrix `factors k : Matrix (Fin (n k)) (Fin (r k)) R`. -/
  factors : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) R

variable {d : ℕ} {n r : Fin d → ℕ} {R : Type*}

/-- Multilinear evaluation of a `Matrix.TuckerDecomp` as `multilinearContract T.factors T.core`. -/
@[expose] def TuckerDecomp.eval [CommSemiring R] (T : TuckerDecomp d n r R) :
    ((k : Fin d) → Fin (n k)) → R := multilinearContract T.factors T.core

/-- Definitional expansion of `Matrix.TuckerDecomp.eval`. -/
theorem TuckerDecomp.eval_def [CommSemiring R] (T : TuckerDecomp d n r R) :
    T.eval = multilinearContract T.factors T.core := rfl

/-- Coordinate evaluation of `Matrix.TuckerDecomp.eval` at a multi-index `i`. -/
@[simp, grind =] theorem TuckerDecomp.eval_apply [CommSemiring R] (T : TuckerDecomp d n r R)
    (i : (k : Fin d) → Fin (n k)) :
    T.eval i = ∑ idx : (k : Fin d) → Fin (r k),
      (∏ k : Fin d, T.factors k (i k) (idx k)) * T.core idx :=
  multilinearContract_apply T.factors T.core i

/-- Evaluating a `Matrix.TuckerDecomp` agrees with sequential mode-by-mode contraction
`Matrix.seqModeProd`. -/
theorem TuckerDecomp.eval_eq_seqModeProd [CommSemiring R] (T : TuckerDecomp d n r R) :
    T.eval = castDimTensor (seqModeProdDim_self r n) (seqModeProd T.factors T.core d le_rfl) :=
  (seqModeProd_eq_multilinearContract T.factors T.core).symm

/-- A `Matrix.TuckerDecomp` is *orthogonal* if every mode factor matrix `T.factors k` has
orthonormal columns. -/
@[expose] def TuckerDecomp.IsOrthogonal [Semiring R] (T : TuckerDecomp d n r R) : Prop :=
  ∀ k : Fin d, (T.factors k).IsOrthonormalCols

/-- Definitional expansion of `Matrix.TuckerDecomp.IsOrthogonal`. -/
theorem TuckerDecomp.isOrthogonal_def [Semiring R] (T : TuckerDecomp d n r R) :
    T.IsOrthogonal ↔ ∀ k : Fin d, (T.factors k).IsOrthonormalCols := Iff.rfl

/-- Simplification characterization of `Matrix.TuckerDecomp.IsOrthogonal`. -/
@[simp, grind =] theorem TuckerDecomp.isOrthogonal_iff [Semiring R] {T : TuckerDecomp d n r R} :
    T.IsOrthogonal ↔ ∀ k : Fin d, (T.factors k).IsOrthonormalCols := Iff.rfl

/-- Orthogonal Tucker evaluation preserves the real Frobenius norm: `‖T.eval‖_F = ‖T.core‖_F`. -/
theorem TuckerDecomp.frobeniusNorm_eval_eq_frobeniusNorm_core {T : TuckerDecomp d n r ℝ}
    (hT : T.IsOrthogonal) : frobeniusNorm T.eval = frobeniusNorm T.core :=
  frobeniusNorm_multilinearContract_of_isOrthonormalCols hT T.core

/-- Orthogonal Tucker evaluation preserves the real Frobenius inner product between decompositions
sharing the same orthonormal mode factors. -/
theorem TuckerDecomp.frobeniusInner_eval_eq_frobeniusInner_core {T₁ T₂ : TuckerDecomp d n r ℝ}
    (hT₁ : T₁.IsOrthogonal) (hfac : T₁.factors = T₂.factors) :
    frobeniusInner T₁.eval T₂.eval = frobeniusInner T₁.core T₂.core := by
  rw [TuckerDecomp.eval_def, TuckerDecomp.eval_def, ← hfac]
  exact frobeniusInner_multilinearContract_of_isOrthonormalCols hT₁ T₁.core T₂.core

/-- The `n k × R_terms` mode-`k` factor matrix obtained by stacking the `k`-th mode vectors
`u t k` as columns for `t : Fin R_terms`. -/
@[expose] def stackedModeMatrix {R_terms : ℕ} (u : Fin R_terms → (k : Fin d) → Fin (n k) → R)
    (k : Fin d) : Matrix (Fin (n k)) (Fin R_terms) R := Matrix.of fun i t ↦ u t k i

/-- Definitional expansion of `Matrix.stackedModeMatrix`. -/
theorem stackedModeMatrix_def {R_terms : ℕ} (u : Fin R_terms → (k : Fin d) → Fin (n k) → R)
    (k : Fin d) : stackedModeMatrix u k = Matrix.of fun i t ↦ u t k i := rfl

/-- Entrywise evaluation of `Matrix.stackedModeMatrix`. -/
@[simp, grind =] theorem stackedModeMatrix_apply {R_terms : ℕ}
    (u : Fin R_terms → (k : Fin d) → Fin (n k) → R) (k : Fin d) (i : Fin (n k))
    (t : Fin R_terms) : stackedModeMatrix u k i t = u t k i := rfl

/-- **CP-to-Tucker contraction identity**: if every stacked mode matrix factors as
`stackedModeMatrix u k = Q k * Rmat k`, then the weighted sum of outer products equals the
multilinear contraction along `Q` of the core `idx ↦ ∑ t, c t * ∏ k, Rmat k (idx k) t`. -/
theorem sum_smul_outerProd_eq_multilinearContract {R_terms : ℕ} [CommSemiring R]
    (c : Fin R_terms → R) (u : Fin R_terms → (k : Fin d) → Fin (n k) → R)
    (Q : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) R)
    (Rmat : (k : Fin d) → Matrix (Fin (r k)) (Fin R_terms) R)
    (hfac : ∀ k : Fin d, stackedModeMatrix u k = Q k * Rmat k) :
    ∑ t : Fin R_terms, c t • outerProd (u t) =
      multilinearContract Q
        (fun idx ↦ ∑ t : Fin R_terms, c t * ∏ k : Fin d, Rmat k (idx k) t) := by
  have hterm : ∀ t : Fin R_terms,
      outerProd (u t) = multilinearContract Q (outerProd (fun k j ↦ Rmat k j t)) := fun t ↦ by
    rw [multilinearContract_outerProd]; congr 1; funext k i
    have hik := congr_fun (congr_fun (hfac k) i) t
    simpa [stackedModeMatrix_apply, Matrix.mul_apply, mulVec, dotProduct] using hik
  have hsum :
      (fun idx : (k : Fin d) → Fin (r k) ↦
          ∑ t : Fin R_terms, c t * ∏ k : Fin d, Rmat k (idx k) t) =
        ∑ t : Fin R_terms, c t • outerProd (fun k j ↦ Rmat k j t) := by
    ext idx; simp [Finset.sum_apply, outerProd_apply]
  rw [hsum, multilinearContract_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [multilinearContract_smul, ← hterm t]

/-- **QR-based orthogonal Tucker conversion**: every real weighted sum of `R_terms` rank-one outer
products equals `T.eval` for an orthogonal Tucker decomposition of mode ranks `min (n k) R_terms`
whose core inherits upper-trapezoidal sparsity
(`T.core idx ≠ 0 → ∃ t, c t ≠ 0 ∧ ∀ k, idx k ≤ t`). -/
theorem exists_orthogonalTucker_of_sum_outerProd {R_terms : ℕ} (c : Fin R_terms → ℝ)
    (u : Fin R_terms → (k : Fin d) → Fin (n k) → ℝ) :
    ∃ T : TuckerDecomp d n (fun k ↦ min (n k) R_terms) ℝ,
      T.IsOrthogonal ∧
      T.eval = ∑ t : Fin R_terms, c t • outerProd (u t) ∧
      ∀ idx, T.core idx ≠ 0 → ∃ t : Fin R_terms, c t ≠ 0 ∧ ∀ k : Fin d, (idx k : ℕ) ≤ t.val := by
  choose Q Rmat hQ hR hfac using fun k : Fin d ↦ exists_real_rank_qr (stackedModeMatrix u k)
  refine ⟨⟨fun idx ↦ ∑ t : Fin R_terms, c t * ∏ k : Fin d, Rmat k (idx k) t, Q⟩,
    hQ, (sum_smul_outerProd_eq_multilinearContract c u Q Rmat hfac).symm, fun idx hnz ↦ ?_⟩
  dsimp only at hnz
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  refine ⟨t, left_ne_zero_of_mul ht, fun k ↦ ?_⟩
  have hRk : Rmat k (idx k) t ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) k (Finset.mem_univ k)
  by_contra hlt
  exact hRk (isUpperTrapezoidal_iff.mp (hR k) (idx k) t (Nat.lt_of_not_le hlt))

/-- **Column-space orthogonal Tucker conversion**: every real weighted sum of `R_terms` rank-one
outer products equals `T.eval` for an orthogonal Tucker decomposition whose mode-`k` core dimension
is the exact column rank `(stackedModeMatrix u k).rank`. -/
theorem exists_rankOrthogonalTucker_of_sum_outerProd {R_terms : ℕ} (c : Fin R_terms → ℝ)
    (u : Fin R_terms → (k : Fin d) → Fin (n k) → ℝ) :
    ∃ T : TuckerDecomp d n (fun k ↦ (stackedModeMatrix u k).rank) ℝ,
      T.IsOrthogonal ∧ T.eval = ∑ t : Fin R_terms, c t • outerProd (u t) := by
  choose Q Rmat hQ hfac using fun k : Fin d ↦ exists_real_colSpace_factor (stackedModeMatrix u k)
  exact ⟨⟨fun idx ↦ ∑ t : Fin R_terms, c t * ∏ k : Fin d, Rmat k (idx k) t, Q⟩,
    hQ, (sum_smul_outerProd_eq_multilinearContract c u Q Rmat hfac).symm⟩

end TuckerDecomp

/-! ### 5. Concrete `2 × 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- The `2 × 2` real identity coordinate tensor on `n = ![2, 2]`, equal to `1` on the diagonal
`(i 0).1 = (i 1).1` and `0` off the diagonal. -/
@[expose] def idTensorFinTwo : ((k : Fin 2) → Fin (![2, 2] k)) → ℝ :=
  fun i ↦ if (i 0 : ℕ) = (i 1 : ℕ) then 1 else 0

/-- Definitional expansion of `Matrix.idTensorFinTwo`. -/
theorem idTensorFinTwo_def :
    idTensorFinTwo = fun i : (k : Fin 2) → Fin (![2, 2] k) ↦
      if (i 0 : ℕ) = (i 1 : ℕ) then (1 : ℝ) else 0 := rfl

/-- Coordinate evaluation of `Matrix.idTensorFinTwo`. -/
@[simp, grind =] theorem idTensorFinTwo_apply (i : (k : Fin 2) → Fin (![2, 2] k)) :
    idTensorFinTwo i = if (i 0 : ℕ) = (i 1 : ℕ) then 1 else 0 := rfl

private lemma outerProd_one_fin_two_ne_zero :
    outerProd (1 : (k : Fin 2) → Fin (![2, 2] k) → ℝ) ≠ 0 := fun h ↦ by
  have h0 := congr_fun h (fun k ↦ ⟨0, by fin_cases k <;> decide⟩); simp at h0

/-- Concrete `2 × 2` witness: the all-ones rank-one outer product has CP rank `1`. -/
theorem cpRank_outerProd_one_fin_two :
    cpRank (outerProd (1 : (k : Fin 2) → Fin (![2, 2] k) → ℝ)) = 1 :=
  cpRank_outerProd_eq_one outerProd_one_fin_two_ne_zero

/-- Concrete `2 × 2` witness: the all-ones rank-one outer product has orthogonal rank `1`. -/
theorem orthogonalRank_outerProd_one_fin_two :
    orthogonalRank (outerProd (1 : (k : Fin 2) → Fin (![2, 2] k) → ℝ)) = 1 :=
  orthogonalRank_outerProd_eq_one outerProd_one_fin_two_ne_zero

private lemma rank_modeUnfold_idTensorFinTwo :
    (modeUnfold (0 : Fin 2) idTensorFinTwo).rank = 2 := by
  let e₀ : Fin (![2, 2] 0) ≃ Fin 2 := finCongr rfl
  let e : ((j : {j : Fin 2 // j ≠ 0}) → Fin (![2, 2] j)) ≃ Fin 2 :=
    { toFun := fun rest ↦ rest ⟨1, by decide⟩
      invFun := fun a j ↦ match j with | ⟨⟨0, _⟩, hj⟩ => absurd rfl hj | ⟨⟨1, _⟩, _⟩ => a
      left_inv := fun rest ↦ funext fun ⟨⟨j, hlt⟩, hj⟩ ↦
        match j, hlt, hj with | 0, _, hj => absurd rfl hj | 1, _, _ => rfl
      right_inv := fun _ ↦ rfl }
  have hsub : modeUnfold (0 : Fin 2) idTensorFinTwo =
      (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix e₀ e := by
    ext i rest
    simp only [modeUnfold_apply, idTensorFinTwo_apply, submatrix_apply, Matrix.one_apply,
      ↓reduceDIte, Fin.ext_iff]; rfl
  rw [hsub, rank_submatrix, rank_one, Fintype.card_fin]

private lemma rank_modeUnfold_idTensorFinTwo_one :
    (modeUnfold (1 : Fin 2) idTensorFinTwo).rank = 2 := by
  let e₀ : Fin (![2, 2] 1) ≃ Fin 2 := finCongr rfl
  let e : ((j : {j : Fin 2 // j ≠ 1}) → Fin (![2, 2] j)) ≃ Fin 2 :=
    { toFun := fun rest ↦ rest ⟨0, by decide⟩
      invFun := fun a j ↦ match j with | ⟨⟨0, _⟩, _⟩ => a | ⟨⟨1, _⟩, hj⟩ => absurd rfl hj
      left_inv := fun rest ↦ funext fun ⟨⟨j, hlt⟩, hj⟩ ↦
        match j, hlt, hj with | 0, _, _ => rfl | 1, _, hj => absurd rfl hj
      right_inv := fun _ ↦ rfl }
  have hsub : modeUnfold (1 : Fin 2) idTensorFinTwo =
      (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix e₀ e := by
    ext i rest
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [modeUnfold_apply, idTensorFinTwo_apply, submatrix_apply, Matrix.one_apply,
      h01, ↓reduceDIte]
    exact if_congr ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩ rfl rfl
  rw [hsub, rank_submatrix, rank_one, Fintype.card_fin]

/-- The `2 × 2` identity tensor `idTensorFinTwo` has multilinear rank `![2, 2]`. -/
theorem multilinearRank_idTensorFinTwo : multilinearRank idTensorFinTwo = ![2, 2] := by
  funext k; fin_cases k
  · simpa [multilinearRank_apply] using rank_modeUnfold_idTensorFinTwo
  · simpa [multilinearRank_apply] using rank_modeUnfold_idTensorFinTwo_one

private lemma isOrthogonalCPDecomp_idTensorFinTwo_two :
    IsOrthogonalCPDecomp idTensorFinTwo 2 := by
  let u : Fin 2 → (k : Fin 2) → Fin (![2, 2] k) → ℝ := fun t _ a ↦ if a.val = t.val then 1 else 0
  refine ⟨fun _ ↦ 1, u, ?_, fun i j hij ↦ ?_⟩
  · ext x
    simp only [idTensorFinTwo_apply, Finset.sum_apply, one_smul, outerProd_apply,
      Fin.prod_univ_two, Fin.sum_univ_two, u, Fin.val_zero, Fin.val_one]
    have hx0 : (x 0 : ℕ) = 0 ∨ (x 0 : ℕ) = 1 := by have hlt : (x 0 : ℕ) < 2 := (x 0).isLt; omega
    have hx1 : (x 1 : ℕ) = 0 ∨ (x 1 : ℕ) = 1 := by have hlt : (x 1 : ℕ) < 2 := (x 1).isLt; omega
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;> simp [h0, h1]
  · dsimp only; simp only [one_smul]; rw [frobeniusInner_outerProd_eq_zero_iff]
    refine ⟨0, Finset.sum_eq_zero fun a _ ↦ ?_⟩
    have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    by_cases hai : a.val = i.val <;> simp [u, hai, hval]

/-- Concrete `2 × 2` witness: the identity tensor has CP rank `2`. -/
theorem cpRank_idTensorFinTwo : cpRank idTensorFinTwo = 2 := by
  have hge : 2 ≤ cpRank idTensorFinTwo := by
    have hrank := rank_modeUnfold_le_cpRank (0 : Fin 2) idTensorFinTwo
    rwa [rank_modeUnfold_idTensorFinTwo] at hrank
  have hle : cpRank idTensorFinTwo ≤ 2 :=
    cpRank_le_of_isCPDecomp isOrthogonalCPDecomp_idTensorFinTwo_two.isCPDecomp
  omega

/-- Concrete `2 × 2` witness: the identity tensor has orthogonal rank `2`. -/
theorem orthogonalRank_idTensorFinTwo : orthogonalRank idTensorFinTwo = 2 := by
  have hge : 2 ≤ orthogonalRank idTensorFinTwo := by
    have hle := cpRank_le_orthogonalRank idTensorFinTwo; rwa [cpRank_idTensorFinTwo] at hle
  have hle : orthogonalRank idTensorFinTwo ≤ 2 :=
    orthogonalRank_le_of_isOrthogonalCPDecomp isOrthogonalCPDecomp_idTensorFinTwo_two
  omega

/-- Negative sharpness witness: the `2 × 2` identity tensor has no rank-`1` CP decomposition. -/
theorem not_isCPDecomp_idTensorFinTwo_one : ¬ IsCPDecomp idTensorFinTwo 1 := fun h ↦ by
  have hle := cpRank_le_of_isCPDecomp h; rw [cpRank_idTensorFinTwo] at hle; omega

/-- Negative witness: the `2 × 2` identity tensor has no rank-`1` orthogonal CP decomposition. -/
theorem not_isOrthogonalCPDecomp_idTensorFinTwo_one : ¬ IsOrthogonalCPDecomp idTensorFinTwo 1 :=
  fun h ↦ not_isCPDecomp_idTensorFinTwo_one h.isCPDecomp

/-- Negative witness: the `2 × 2` identity tensor has no rank-`1` normalized orthogonal CPD. -/
theorem not_isNormalizedOrthogonalCPD_idTensorFinTwo_one :
    ¬ IsNormalizedOrthogonalCPD idTensorFinTwo 1 :=
  fun h ↦ not_isOrthogonalCPDecomp_idTensorFinTwo_one h.isOrthogonalCPDecomp

/-- Positive non-vacuity witness for `Matrix.TuckerDecomp.IsOrthogonal` on `2 × 2` real tensors
built from `Matrix.givensFinTwo` with nonzero core and nonzero evaluation. -/
theorem exists_isOrthogonal_tuckerDecomp_fin_two :
    ∃ T : TuckerDecomp 2 ![2, 2] ![2, 2] ℝ, T.IsOrthogonal ∧ T.eval ≠ 0 := by
  let G : (k : Fin 2) → Matrix (Fin (![2, 2] k)) (Fin (![2, 2] k)) ℝ
    | ⟨0, _⟩ => givensFinTwo | ⟨1, _⟩ => givensFinTwo
  let T : TuckerDecomp 2 ![2, 2] ![2, 2] ℝ := ⟨idTensorFinTwo, G⟩
  have hT : T.IsOrthogonal := fun k ↦ by fin_cases k <;> exact isOrthonormalCols_givensFinTwo
  refine ⟨T, hT, fun hzero ↦ ?_⟩
  have hnorm := T.frobeniusNorm_eval_eq_frobeniusNorm_core hT
  rw [hzero, frobeniusNorm_zero] at hnorm
  have h00 := congr_fun ((frobeniusNorm_eq_zero _).mp hnorm.symm)
    (fun k ↦ ⟨0, by fin_cases k <;> decide⟩)
  simp [T, idTensorFinTwo_apply] at h00

/-- Negative non-tautology witness for `Matrix.TuckerDecomp.IsOrthogonal` on `2 × 2` real tensors
with zero factor matrices. -/
theorem exists_not_isOrthogonal_tuckerDecomp_fin_two :
    ∃ T : TuckerDecomp 2 ![2, 2] ![2, 2] ℝ, ¬ T.IsOrthogonal :=
  ⟨⟨idTensorFinTwo, fun _ ↦ 0⟩, fun hT ↦
    @not_isOrthonormalCols_zero _ _ _ _ ⟨⟨0, by decide⟩⟩ _ _ _ (hT 0)⟩

end Witnesses

end Matrix
