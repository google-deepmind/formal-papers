module

public import PaperLib.LinearAlgebra.LeonardPair.LeonardSystem
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-!
# Split Bases, Split Sequences, and Parameter Arrays for Leonard Systems

Theory of bidiagonal matrices, split polynomials, split bases, first and second split sequences,
and parameter arrays for bundled Leonard systems
$\Phi = (A; \{E_i\}_{i=0}^d; A^*; \{E^*_i\}_{i=0}^d)$ over an arbitrary field $K$:

1. **Bidiagonal matrices and scaled-transpose duality** (`Matrix.splitLowerBidiag`,
   `Matrix.splitUpperBidiag`, `Matrix.bidiagSymmScale`):
   - Unit-subdiagonal lower bidiagonal matrices and $\varphi$-superdiagonal upper bidiagonal
     matrices, together with their mutual conjugation under `Matrix.scaledTranspose`.
2. **Split polynomials** (`Module.End.tauPoly`, `Module.End.etaPoly`):
   - Monic rising-index and falling-index spectral polynomials $\tau_k$ and $\eta_k$, degrees,
     divisibility, and full-length spectral annihilation.
3. **Split bases and split sequences** (`Module.End.LeonardSys.IsSplitBasis`,
   `Module.End.LeonardSys.firstSplitSeq`, `Module.End.LeonardSys.secondSplitSeq`):
   - Existence and uniqueness of split bases and split sequences, nonvanishing of all split
     scalars $\varphi_k, \phi_k \neq 0$, and adapted construction `splitBasisOfMemRange`.
4. **Parameter arrays, $D_4$ symmetries, affine transformations, and isomorphism invariance**
   (`Module.End.ParamArray`, `Module.End.LeonardSys.paramArray`):
   - Transformation formulas for `firstSplitSeq`, `secondSplitSeq`, and `paramArray` under
     `dual`, `down`, `ddown`, `affine`, `mapAlgEquiv`, and `IsIsomorphic`.

## Main declarations

- `Matrix.splitLowerBidiag`, `Matrix.splitUpperBidiag`, `Matrix.bidiagSymmScale`,
  `Matrix.unop_scaledTranspose_splitLowerBidiag`, `Matrix.unop_scaledTranspose_splitUpperBidiag`.
- `Module.End.tauPoly`, `Module.End.etaPoly`, `Module.End.aeval_tauPoly_length`.
- `Module.End.LeonardSys.IsSplitBasis`, `Module.End.LeonardSys.splitBasisOfMemRange`,
  `Module.End.LeonardSys.exists_isSplitBasis`, `Module.End.LeonardSys.existsUnique_splitSeq`,
  `Module.End.LeonardSys.firstSplitSeq`, `Module.End.LeonardSys.secondSplitSeq`.
- `Module.End.ParamArray`, `Module.End.LeonardSys.paramArray`,
  `Module.End.LeonardSys.dual_paramArray`, `Module.End.LeonardSys.down_paramArray`,
  `Module.End.LeonardSys.ddown_paramArray`, `Module.End.LeonardSys.affine_paramArray`,
  `Module.End.LeonardSys.IsIsomorphic.paramArray_eq`.

## References

* Kazumasa Nomura, Paul Terwilliger, *Compatibility and companions for Leonard pairs*,
  arXiv:2112.13326 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Polynomial
open scoped Matrix

namespace Matrix

section Bidiagonal
variable {R : Type*} {d : ℕ}

/-- Lower bidiagonal `n × n` matrix with diagonal `θ` and unit subdiagonal entries (`1` at
`(i, j)` when `j + 1 = i`, and `0` elsewhere). -/
def splitLowerBidiag [Zero R] [One R] {n : ℕ} (θ : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if (i : ℕ) = (j : ℕ) then θ i else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0

lemma splitLowerBidiag_def [Zero R] [One R] {n : ℕ} (θ : Fin n → R) :
    splitLowerBidiag θ = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) = (j : ℕ) then θ i else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := rfl

@[simp, grind =] lemma splitLowerBidiag_diag [Zero R] [One R] {n : ℕ} (θ : Fin n → R) (i : Fin n) :
    splitLowerBidiag θ i i = θ i := by simp [splitLowerBidiag_def]

@[simp, grind =] lemma splitLowerBidiag_subdiag [Zero R] [One R] (θ : Fin (d + 1) → R) (k : Fin d) :
    splitLowerBidiag θ k.succ k.castSucc = 1 := by
  simp [splitLowerBidiag_def, Fin.val_succ, Fin.val_castSucc]

/-- Off-diagonal, off-subdiagonal entries of `Matrix.splitLowerBidiag` vanish. -/
theorem splitLowerBidiag_eq_zero_of_ne [Zero R] [One R] {n : ℕ} (θ : Fin n → R) {i j : Fin n}
    (hij : i ≠ j) (hsub : (j : ℕ) + 1 ≠ (i : ℕ)) : splitLowerBidiag θ i j = 0 := by
  simp [splitLowerBidiag_def, Fin.val_ne_of_ne hij, hsub]

/-- Upper bidiagonal `(d + 1) × (d + 1)` matrix with diagonal `θstar` and superdiagonal `φ`
(`φ k` at `(k.castSucc, k.succ)`, and `0` elsewhere). -/
def splitUpperBidiag [Zero R] (θstar : Fin (d + 1) → R) (φ : Fin d → R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun (i j : Fin (d + 1)) ↦
    if (i : ℕ) = (j : ℕ) then θstar i
    else if h : (i : ℕ) + 1 = (j : ℕ) then φ ⟨i.val, by have := j.isLt; omega⟩ else 0

lemma splitUpperBidiag_def [Zero R] (θstar : Fin (d + 1) → R) (φ : Fin d → R) :
    splitUpperBidiag θstar φ = Matrix.of fun (i j : Fin (d + 1)) ↦
      if (i : ℕ) = (j : ℕ) then θstar i
      else if h : (i : ℕ) + 1 = (j : ℕ) then φ ⟨i.val, by have := j.isLt; omega⟩ else 0 := rfl

@[simp, grind =] lemma splitUpperBidiag_diag [Zero R] (θstar : Fin (d + 1) → R) (φ : Fin d → R)
    (i : Fin (d + 1)) : splitUpperBidiag θstar φ i i = θstar i := by simp [splitUpperBidiag_def]

@[simp, grind =] lemma splitUpperBidiag_superdiag [Zero R] (θstar : Fin (d + 1) → R) (φ : Fin d → R)
    (k : Fin d) : splitUpperBidiag θstar φ k.castSucc k.succ = φ k := by
  simp [splitUpperBidiag_def, Fin.val_castSucc]

/-- Off-diagonal, off-superdiagonal entries of `Matrix.splitUpperBidiag` vanish. -/
theorem splitUpperBidiag_eq_zero_of_ne [Zero R] (θstar : Fin (d + 1) → R) (φ : Fin d → R)
    {i j : Fin (d + 1)} (hij : i ≠ j) (hsup : (i : ℕ) + 1 ≠ (j : ℕ)) :
    splitUpperBidiag θstar φ i j = 0 := by
  simp [splitUpperBidiag_def, Fin.val_ne_of_ne hij, hsup]

end Bidiagonal

section BidiagScale
variable {K : Type*} [Field K] {d : ℕ}

/-- Cumulative diagonal scaling sequence `s 0 = 1`, `s (k + 1) = φ k * s k` intertwining
`Matrix.splitLowerBidiag` and `Matrix.splitUpperBidiag` under `Matrix.scaledTranspose`. -/
def bidiagSymmScale (φ : Fin d → K) : Fin (d + 1) → K :=
  Fin.induction 1 fun k acc ↦ φ k * acc

lemma bidiagSymmScale_def (φ : Fin d → K) :
    bidiagSymmScale φ = Fin.induction 1 fun k acc ↦ φ k * acc := rfl

@[simp, grind =] lemma bidiagSymmScale_zero (φ : Fin d → K) : bidiagSymmScale φ 0 = 1 := rfl

@[simp, grind =] lemma bidiagSymmScale_succ (φ : Fin d → K) (k : Fin d) :
    bidiagSymmScale φ k.succ = φ k * bidiagSymmScale φ k.castSucc := rfl

/-- When all entries of `φ` are nonzero, every entry of `bidiagSymmScale φ` is nonzero. -/
theorem bidiagSymmScale_ne_zero {φ : Fin d → K} (hφ : ∀ k : Fin d, φ k ≠ 0)
    (i : Fin (d + 1)) : bidiagSymmScale φ i ≠ 0 :=
  Fin.induction one_ne_zero (fun k ih ↦ mul_ne_zero (hφ k) ih) i

/-- Scaled transpose of `splitLowerBidiag θstar` along `bidiagSymmScale φ` equals
`splitUpperBidiag θstar φ`. -/
theorem unop_scaledTranspose_splitLowerBidiag (θstar : Fin (d + 1) → K) {φ : Fin d → K}
    (hs : ∀ i : Fin (d + 1), bidiagSymmScale φ i ≠ 0) :
    (scaledTranspose (bidiagSymmScale φ) hs (splitLowerBidiag θstar)).unop =
      splitUpperBidiag θstar φ := by
  ext i j
  rw [unop_scaledTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rw [splitLowerBidiag_diag, splitUpperBidiag_diag]
    calc (bidiagSymmScale φ i)⁻¹ * θstar i * bidiagSymmScale φ i
        = θstar i * ((bidiagSymmScale φ i)⁻¹ * bidiagSymmScale φ i) := by ring
      _ = θstar i := by rw [inv_mul_cancel₀ (hs i), mul_one]
  · by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
    · let k : Fin d := ⟨i.val, by have := j.isLt; omega⟩
      rw [show i = k.castSucc from Fin.ext rfl, show j = k.succ from Fin.ext hsup.symm,
        splitLowerBidiag_subdiag, splitUpperBidiag_superdiag, bidiagSymmScale_succ, mul_one,
        mul_comm (φ k), ← mul_assoc, inv_mul_cancel₀ (hs k.castSucc), one_mul]
    · rw [splitLowerBidiag_eq_zero_of_ne θstar (Ne.symm hij) hsup,
        splitUpperBidiag_eq_zero_of_ne θstar φ hij hsup, mul_zero, zero_mul]

/-- Scaled transpose of `splitUpperBidiag θ φ` along `bidiagSymmScale φ` equals
`splitLowerBidiag θ`. -/
theorem unop_scaledTranspose_splitUpperBidiag (θ : Fin (d + 1) → K) {φ : Fin d → K}
    (hs : ∀ i : Fin (d + 1), bidiagSymmScale φ i ≠ 0) :
    (scaledTranspose (bidiagSymmScale φ) hs (splitUpperBidiag θ φ)).unop =
      splitLowerBidiag θ := by
  have hinv := (scaledTranspose (bidiagSymmScale φ) hs).symm_apply_apply (splitLowerBidiag θ)
  have h1 : scaledTranspose (bidiagSymmScale φ) hs (splitLowerBidiag θ) =
      MulOpposite.op (splitUpperBidiag θ φ) :=
    MulOpposite.unop_injective (unop_scaledTranspose_splitLowerBidiag θ hs)
  rwa [h1] at hinv

end BidiagScale
end Matrix

namespace Module.End

section SplitPolynomials
variable {K : Type*} [Field K] {d : ℕ}

/-- Rising-index split polynomial $\tau_k(X) = \prod_{j < k} (X - \theta_j) \in K[X]$. -/
noncomputable def tauPoly {n : ℕ} (θ : Fin n → K) (k : ℕ) : K[X] :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), (X - C (θ j))

/-- Falling-index split polynomial $\eta_k(X) = \prod_{j < k} (X - \theta_{d - j}) \in K[X]$. -/
noncomputable def etaPoly (θ : Fin (d + 1) → K) (k : ℕ) : K[X] :=
  tauPoly (θ ∘ Fin.rev) k

lemma tauPoly_def {n : ℕ} (θ : Fin n → K) (k : ℕ) :
    tauPoly θ k = ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), (X - C (θ j)) := rfl

lemma etaPoly_def (θ : Fin (d + 1) → K) (k : ℕ) : etaPoly θ k = tauPoly (θ ∘ Fin.rev) k := rfl

@[simp, grind =] lemma tauPoly_zero {n : ℕ} (θ : Fin n → K) : tauPoly θ 0 = 1 := by
  simp [tauPoly_def]

/-- Step recurrence $\tau_{i+1}(X) = \tau_i(X)(X - \theta_i)$ for `i : Fin n`. -/
theorem tauPoly_succ {n : ℕ} (θ : Fin n → K) (i : Fin n) :
    tauPoly θ ((i : ℕ) + 1) = tauPoly θ i * (X - C (θ i)) := by
  have hset : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim Or.inr (fun h ↦ Or.inl (Fin.ext h)),
      fun h ↦ h.elim (fun hj ↦ by subst hj; omega) (fun hj ↦ by omega)⟩
  rw [tauPoly_def, tauPoly_def, hset, Finset.prod_insert (by simp), mul_comm]

@[simp, grind =] lemma etaPoly_zero (θ : Fin (d + 1) → K) : etaPoly θ 0 = 1 :=
  tauPoly_zero (θ ∘ Fin.rev)

/-- Step recurrence $\eta_{i+1}(X) = \eta_i(X)(X - \theta_{d-i})$ for `i : Fin (d + 1)`. -/
theorem etaPoly_succ (θ : Fin (d + 1) → K) (i : Fin (d + 1)) :
    etaPoly θ ((i : ℕ) + 1) = etaPoly θ i * (X - C (θ (Fin.rev i))) :=
  tauPoly_succ (θ ∘ Fin.rev) i

/-- Every `tauPoly θ k` is monic. -/
theorem monic_tauPoly {n : ℕ} (θ : Fin n → K) (k : ℕ) : (tauPoly θ k).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (θ j)

/-- For `k ≤ n`, `tauPoly θ k` has degree `k`. -/
@[simp, grind =]
theorem natDegree_tauPoly {n : ℕ} (θ : Fin n → K) {k : ℕ} (hk : k ≤ n) :
    (tauPoly θ k).natDegree = k := by
  rw [tauPoly_def, natDegree_prod _ _ fun j _ ↦ (monic_X_sub_C (θ j)).ne_zero]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
      (X - C (θ j)).natDegree = (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)).card := by simp
  rw [hsum]
  let e : {j : Fin n // (j : ℕ) < k} ≃ Fin k :=
    ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, hj⟩, fun ⟨m, hm⟩ ↦ ⟨⟨m, Nat.lt_of_lt_of_le hm hk⟩, hm⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  simpa [Fintype.card_subtype] using Fintype.card_congr e

/-- Every `etaPoly θ k` is monic. -/
theorem monic_etaPoly (θ : Fin (d + 1) → K) (k : ℕ) : (etaPoly θ k).Monic :=
  monic_tauPoly (θ ∘ Fin.rev) k

/-- For `k ≤ d + 1`, `etaPoly θ k` has degree `k`. -/
@[simp, grind =]
theorem natDegree_etaPoly (θ : Fin (d + 1) → K) {k : ℕ} (hk : k ≤ d + 1) :
    (etaPoly θ k).natDegree = k := natDegree_tauPoly (θ ∘ Fin.rev) hk

/-- Divisibility `tauPoly θ k ∣ tauPoly θ m` whenever `k ≤ m`. -/
theorem tauPoly_dvd_of_le {n : ℕ} (θ : Fin n → K) {k m : ℕ} (hkm : k ≤ m) :
    tauPoly θ k ∣ tauPoly θ m := by
  rw [tauPoly_def, tauPoly_def]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega

/-- Full-length spectral polynomial annihilation: for `hE : IsPrimIdempotentOrdering A E` with
`E : Fin n → Module.End K V`, `aeval A (tauPoly hE.eigenvalueSeq n) = 0`. -/
theorem aeval_tauPoly_length {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}
    {A : Module.End K V} {E : Fin n → Module.End K V} (hE : IsPrimIdempotentOrdering A E) :
    Polynomial.aeval A (tauPoly hE.eigenvalueSeq n) = 0 := by
  have hfilter : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n) = Finset.univ := by ext j; simp
  rw [tauPoly_def, hfilter]
  exact aeval_prod_X_sub_C_eq_zero hE.injective_eigenvalueSeq
    (hE.apply_A_adapted hE.someBasis_mem_range)

end SplitPolynomials

/-- Bundled parameter array $(\theta; \theta^*; \varphi; \phi)$ of diameter `d` over `K`. -/
@[ext]
structure ParamArray (K : Type*) (d : ℕ) where
  /-- Primary eigenvalue sequence $\theta_0, \dots, \theta_d$. -/
  theta : Fin (d + 1) → K
  /-- Dual eigenvalue sequence $\theta^*_0, \dots, \theta^*_d$. -/
  thetaStar : Fin (d + 1) → K
  /-- First split sequence $\varphi_1, \dots, \varphi_d$. -/
  varphi : Fin d → K
  /-- Second split sequence $\phi_1, \dots, \phi_d$. -/
  phi : Fin d → K

namespace LeonardSys

section SplitBasis
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

/-- An ordered basis `b` of `V` is a *split basis* of `Φ : LeonardSys K V d` with split sequence
`φ : Fin d → K` when `Φ.A` has matrix `Matrix.splitLowerBidiag Φ.theta` and `Φ.Astar` has matrix
`Matrix.splitUpperBidiag Φ.thetaStar φ` in `b`. -/
def IsSplitBasis (Φ : LeonardSys K V d) (b : Module.Basis (Fin (d + 1)) K V)
    (φ : Fin d → K) : Prop :=
  LinearMap.toMatrix b b Φ.A = Matrix.splitLowerBidiag Φ.theta ∧
    LinearMap.toMatrix b b Φ.Astar = Matrix.splitUpperBidiag Φ.thetaStar φ

lemma isSplitBasis_def (Φ : LeonardSys K V d) (b : Module.Basis (Fin (d + 1)) K V)
    (φ : Fin d → K) : Φ.IsSplitBasis b φ ↔
      LinearMap.toMatrix b b Φ.A = Matrix.splitLowerBidiag Φ.theta ∧
        LinearMap.toMatrix b b Φ.Astar = Matrix.splitUpperBidiag Φ.thetaStar φ := Iff.rfl

@[grind =] lemma isSplitBasis_iff {Φ : LeonardSys K V d} {b : Module.Basis (Fin (d + 1)) K V}
    {φ : Fin d → K} : Φ.IsSplitBasis b φ ↔
      LinearMap.toMatrix b b Φ.A = Matrix.splitLowerBidiag Φ.theta ∧
        LinearMap.toMatrix b b Φ.Astar = Matrix.splitUpperBidiag Φ.thetaStar φ := Iff.rfl

private lemma toMatrix_eq_splitLowerBidiag_iff (b : Module.Basis (Fin (d + 1)) K V)
    (T : Module.End K V) (θ : Fin (d + 1) → K) :
    LinearMap.toMatrix b b T = Matrix.splitLowerBidiag θ ↔
      (∀ k : Fin d, T (b k.castSucc) = θ k.castSucc • b k.castSucc + b k.succ) ∧
        T (b (Fin.last d)) = θ (Fin.last d) • b (Fin.last d) := by
  constructor
  · intro hmat
    have hrepr : ∀ i j, b.repr (T (b j)) i = Matrix.splitLowerBidiag θ i j := fun i j ↦ by
      rw [← LinearMap.toMatrix_apply, hmat]
    refine ⟨fun k ↦ b.repr.injective (Finsupp.ext fun i ↦ ?_),
      b.repr.injective (Finsupp.ext fun i ↦ ?_)⟩
    · rw [hrepr, map_add, map_smul, b.repr_self, b.repr_self, add_apply,
        smul_apply, smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hik : i = k.castSucc
      · subst hik
        have hne : k.castSucc ≠ k.succ :=
          Fin.ne_of_val_ne (by simp [Fin.val_succ, Fin.val_castSucc])
        simp [hne]
      · by_cases his : i = k.succ
        · subst his; simp [hik]
        · have hsub : (k.castSucc : ℕ) + 1 ≠ (i : ℕ) := fun h ↦
            his (Fin.ext (by rw [Fin.val_succ, ← h, Fin.val_castSucc]))
          rw [Matrix.splitLowerBidiag_eq_zero_of_ne θ hik hsub]; simp [hik, his]
    · rw [hrepr, map_smul, b.repr_self, smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases hil : i = Fin.last d
      · subst hil; simp
      · have hsub : (Fin.last d : ℕ) + 1 ≠ (i : ℕ) := by have := i.isLt; simp; omega
        rw [Matrix.splitLowerBidiag_eq_zero_of_ne θ hil hsub]; simp [hil]
  · rintro ⟨hstep, hlast⟩
    ext i j; rw [LinearMap.toMatrix_apply]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · rw [hstep k, map_add, map_smul, b.repr_self, b.repr_self, add_apply,
        smul_apply, smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hik : i = k.castSucc
      · subst hik
        have hne : k.castSucc ≠ k.succ :=
          Fin.ne_of_val_ne (by simp [Fin.val_succ, Fin.val_castSucc])
        simp [hne]
      · by_cases his : i = k.succ
        · subst his; simp [hik]
        · have hsub : (k.castSucc : ℕ) + 1 ≠ (i : ℕ) := fun h ↦
            his (Fin.ext (by rw [Fin.val_succ, ← h, Fin.val_castSucc]))
          rw [Matrix.splitLowerBidiag_eq_zero_of_ne θ hik hsub]; simp [hik, his]
    · rw [hlast, map_smul, b.repr_self, smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases hil : i = Fin.last d
      · subst hil; simp
      · have hsub : (Fin.last d : ℕ) + 1 ≠ (i : ℕ) := by have := i.isLt; simp; omega
        rw [Matrix.splitLowerBidiag_eq_zero_of_ne θ hil hsub]; simp [hil]

private lemma toMatrix_eq_splitUpperBidiag_iff (b : Module.Basis (Fin (d + 1)) K V)
    (T : Module.End K V) (θstar : Fin (d + 1) → K) (φ : Fin d → K) :
    LinearMap.toMatrix b b T = Matrix.splitUpperBidiag θstar φ ↔
      T (b 0) = θstar 0 • b 0 ∧
        ∀ k : Fin d, T (b k.succ) = φ k • b k.castSucc + θstar k.succ • b k.succ := by
  constructor
  · intro hmat
    have hrepr : ∀ i j, b.repr (T (b j)) i = Matrix.splitUpperBidiag θstar φ i j := fun i j ↦ by
      rw [← LinearMap.toMatrix_apply, hmat]
    refine ⟨b.repr.injective (Finsupp.ext fun i ↦ ?_),
      fun k ↦ b.repr.injective (Finsupp.ext fun i ↦ ?_)⟩
    · rw [hrepr, map_smul, b.repr_self, smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · rw [Matrix.splitUpperBidiag_eq_zero_of_ne θstar φ hi0 (by simp)]; simp [hi0]
    · rw [hrepr, map_add, map_smul, map_smul, b.repr_self, b.repr_self, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Finsupp.single_apply,
        Finsupp.single_apply]
      by_cases his : i = k.succ
      · subst his
        have hne : k.succ ≠ k.castSucc :=
          Fin.ne_of_val_ne (by simp [Fin.val_succ, Fin.val_castSucc])
        simp [hne]
      · by_cases hik : i = k.castSucc
        · subst hik; simp [his]
        · have hsup : (i : ℕ) + 1 ≠ (k.succ : ℕ) := fun h ↦
            hik (Fin.ext (by rw [Fin.val_succ] at h; rw [Fin.val_castSucc]; omega))
          rw [Matrix.splitUpperBidiag_eq_zero_of_ne θstar φ his hsup]
          simp [hik, his]
  · rintro ⟨hzero, hstep⟩
    ext i j; rw [LinearMap.toMatrix_apply]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · rw [hzero, map_smul, b.repr_self, smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · rw [Matrix.splitUpperBidiag_eq_zero_of_ne θstar φ hi0 (by simp)]; simp [hi0]
    · rw [hstep k, map_add, map_smul, map_smul, b.repr_self, b.repr_self, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Finsupp.single_apply,
        Finsupp.single_apply]
      by_cases his : i = k.succ
      · subst his
        have hne : k.succ ≠ k.castSucc :=
          Fin.ne_of_val_ne (by simp [Fin.val_succ, Fin.val_castSucc])
        simp [hne]
      · by_cases hik : i = k.castSucc
        · subst hik; simp [his]
        · have hsup : (i : ℕ) + 1 ≠ (k.succ : ℕ) := fun h ↦
            hik (Fin.ext (by rw [Fin.val_succ] at h; rw [Fin.val_castSucc]; omega))
          rw [Matrix.splitUpperBidiag_eq_zero_of_ne θstar φ his hsup]
          simp [hik, his]

private lemma repr_sum {ι α : Type*} (B : Module.Basis ι K V) (s : Finset α) (f : α → V)
    (j : ι) : B.repr (∑ x ∈ s, f x) j = ∑ x ∈ s, B.repr (f x) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private noncomputable def adaptedDualBasis (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) :
    Module.Basis (Fin (d + 1)) K V :=
  let hEs := Φ.isStandardOrdering_Estar.isPrimIdempotentOrdering
  hEs.basisOfMemRange (fun i ↦ if i = 0 then v₀ else hEs.someBasis i)
    (fun i ↦ by
      split_ifs with hi
      · exact hi ▸ hv₀_mem
      · exact hEs.someBasis_mem_range i)
    (fun i ↦ by
      split_ifs with hi
      · exact hv₀_ne
      · exact hEs.someBasis.ne_zero i)

private lemma adaptedDualBasis_zero (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) :
    adaptedDualBasis Φ hv₀_mem hv₀_ne 0 = v₀ := by simp [adaptedDualBasis]

private lemma adaptedDualBasis_mem_range (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) (i : Fin (d + 1)) :
    adaptedDualBasis Φ hv₀_mem hv₀_ne i ∈ LinearMap.range (Φ.Estar i) := by
  simp only [adaptedDualBasis, IsPrimIdempotentOrdering.basisOfMemRange_apply]
  split_ifs with hi
  · exact hi ▸ hv₀_mem
  · exact Φ.isStandardOrdering_Estar.1.someBasis_mem_range i

private lemma repr_tauPoly_sum (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) (i j : Fin (d + 1)) :
    (adaptedDualBasis Φ hv₀_mem hv₀_ne).repr
        ((Polynomial.aeval Φ.A (tauPoly Φ.theta i)) v₀) j =
      ∑ r ∈ Finset.range ((i : ℕ) + 1), (tauPoly Φ.theta i).coeff r *
        ((LinearMap.toMatrix (adaptedDualBasis Φ hv₀_mem hv₀_ne)
          (adaptedDualBasis Φ hv₀_mem hv₀_ne) Φ.A) ^ r) j 0 := by
  let bstar := adaptedDualBasis Φ hv₀_mem hv₀_ne
  let p := tauPoly Φ.theta (i : ℕ)
  have hdeg : p.natDegree = (i : ℕ) := natDegree_tauPoly Φ.theta (Nat.le_of_lt i.isLt)
  have hp : p = ∑ r ∈ Finset.range ((i : ℕ) + 1), monomial r (p.coeff r) :=
    as_sum_range' p ((i : ℕ) + 1) (by omega)
  have hv₀ : v₀ = bstar 0 := (adaptedDualBasis_zero Φ hv₀_mem hv₀_ne).symm
  change bstar.repr ((Polynomial.aeval Φ.A p) v₀) j =
    ∑ r ∈ Finset.range ((i : ℕ) + 1), p.coeff r * ((LinearMap.toMatrix bstar bstar Φ.A) ^ r) j 0
  conv_lhs => rw [hp, hv₀, map_sum, LinearMap.sum_apply, repr_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpow : bstar.repr ((Φ.A ^ r) (bstar 0)) j =
      ((LinearMap.toMatrix bstar bstar Φ.A) ^ r) j 0 := by
    rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_pow]
  simp [aeval_monomial, ← Algebra.smul_def, hpow]

private lemma repr_tauPoly_eq_zero_of_lt (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0)
    {i j : Fin (d + 1)} (hij : i < j) :
    (adaptedDualBasis Φ hv₀_mem hv₀_ne).repr
        ((Polynomial.aeval Φ.A (tauPoly Φ.theta i)) v₀) j = 0 := by
  have hM := (Φ.isStandardOrdering_Estar.isLeonardBasis_of_mem_range
    (adaptedDualBasis_mem_range Φ hv₀_mem hv₀_ne)).2
  rw [repr_tauPoly_sum Φ hv₀_mem hv₀_ne i j]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr_lt : r < (j : ℕ) := by
    have := Finset.mem_range.mp hr; have : (i : ℕ) < (j : ℕ) := hij; omega
  rw [hM.isTridiagonal.pow_apply_eq_zero_of_lt (by simp [hr_lt]), mul_zero]

private lemma repr_tauPoly_diag_ne_zero (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) (i : Fin (d + 1)) :
    (adaptedDualBasis Φ hv₀_mem hv₀_ne).repr
        ((Polynomial.aeval Φ.A (tauPoly Φ.theta i)) v₀) i ≠ 0 := by
  have hM := (Φ.isStandardOrdering_Estar.isLeonardBasis_of_mem_range
    (adaptedDualBasis_mem_range Φ hv₀_mem hv₀_ne)).2
  have hdeg : (tauPoly Φ.theta (i : ℕ)).natDegree = (i : ℕ) :=
    natDegree_tauPoly Φ.theta (Nat.le_of_lt i.isLt)
  have hlead : (tauPoly Φ.theta (i : ℕ)).coeff (i : ℕ) = 1 := by
    conv_lhs => arg 2; rw [← hdeg]
    exact (monic_tauPoly Φ.theta (i : ℕ)).leadingCoeff
  rw [repr_tauPoly_sum Φ hv₀_mem hv₀_ne i i, Finset.sum_eq_single (i : ℕ)]
  · rw [hlead, one_mul]; exact hM.pow_apply_ne_zero_of_eq (by simp)
  · intro r hr hri
    have hr_lt : r < (i : ℕ) := by have := Finset.mem_range.mp hr; omega
    rw [hM.isTridiagonal.pow_apply_eq_zero_of_lt (by simp [hr_lt]), mul_zero]
  · simp

/-- For any nonzero `v₀ ∈ LinearMap.range (Φ.Estar 0)`, the rising-polynomial vectors
`i ↦ (aeval Φ.A (tauPoly Φ.theta i)) v₀` are `K`-linearly independent. -/
theorem linearIndependent_tauPoly_apply (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) :
    LinearIndependent K
      (fun i : Fin (d + 1) ↦ (Polynomial.aeval Φ.A (tauPoly Φ.theta i)) v₀) := by
  let bstar := adaptedDualBasis Φ hv₀_mem hv₀_ne
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hstep : ∀ t : ℕ, (ht : t ≤ d) → c ⟨d - t, by omega⟩ = 0 := fun t ↦ by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht; let m : Fin (d + 1) := ⟨d - t, by omega⟩
      have hm_eq : bstar.repr (∑ i : Fin (d + 1),
          c i • (Polynomial.aeval Φ.A (tauPoly Φ.theta i)) v₀) m = 0 := by
        rw [hc, map_zero, zero_apply]
      rw [repr_sum, Finset.sum_eq_single m] at hm_eq
      · rw [map_smul, smul_apply, smul_eq_mul] at hm_eq
        exact (mul_eq_zero.mp hm_eq).resolve_right (repr_tauPoly_diag_ne_zero Φ hv₀_mem hv₀_ne m)
      · intro i _ him
        rw [map_smul, smul_apply, smul_eq_mul]
        rcases lt_trichotomy i m with hlt | rfl | hgt
        · rw [repr_tauPoly_eq_zero_of_lt Φ hv₀_mem hv₀_ne hlt, mul_zero]
        · exact absurd rfl him
        · have hm_val : (m : ℕ) = d - t := rfl
          have ht' : d - (i : ℕ) < t := by have := i.isLt; have : (m : ℕ) < (i : ℕ) := hgt; omega
          have hi_eq : i = ⟨d - (d - (i : ℕ)), by omega⟩ := by
            apply Fin.ext; simp; have := i.isLt; omega
          rw [hi_eq, ih (d - (i : ℕ)) ht' (Nat.sub_le d i), zero_mul]
      · simp
  intro i
  have hi_eq : i = ⟨d - (d - (i : ℕ)), by omega⟩ := by apply Fin.ext; simp; have := i.isLt; omega
  exact hi_eq ▸ hstep (d - (i : ℕ)) (Nat.sub_le d i)

/-- The split basis `i ↦ aeval Φ.A (tauPoly Φ.theta i) v₀` constructed from any nonzero vector
`v₀ ∈ LinearMap.range (Φ.Estar 0)`. -/
noncomputable def splitBasisOfMemRange (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) :
    Module.Basis (Fin (d + 1)) K V :=
  have : FiniteDimensional K V := Φ.finiteDimensional
  basisOfLinearIndependentOfCardEqFinrank (Φ.linearIndependent_tauPoly_apply hv₀_mem hv₀_ne)
    (by rw [Fintype.card_fin, Φ.finrank_eq])

@[simp, grind =] lemma splitBasisOfMemRange_apply (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) (i : Fin (d + 1)) :
    Φ.splitBasisOfMemRange hv₀_mem hv₀_ne i =
      (Polynomial.aeval Φ.A (tauPoly Φ.theta i)) v₀ := by simp [splitBasisOfMemRange]

lemma splitBasisOfMemRange_zero (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) :
    Φ.splitBasisOfMemRange hv₀_mem hv₀_ne 0 = v₀ := by simp

private lemma toMatrix_A_splitBasisOfMemRange (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) :
    LinearMap.toMatrix (Φ.splitBasisOfMemRange hv₀_mem hv₀_ne)
      (Φ.splitBasisOfMemRange hv₀_mem hv₀_ne) Φ.A = Matrix.splitLowerBidiag Φ.theta := by
  let b := Φ.splitBasisOfMemRange hv₀_mem hv₀_ne
  have hb_eq := Φ.splitBasisOfMemRange_apply hv₀_mem hv₀_ne
  rw [toMatrix_eq_splitLowerBidiag_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hrec : tauPoly Φ.theta (k.succ : ℕ) =
        (X - C (Φ.theta k.castSucc)) * tauPoly Φ.theta (k.castSucc : ℕ) := by
      rw [Fin.val_succ, ← Fin.val_castSucc, tauPoly_succ, mul_comm]
    have hb_succ : b k.succ = Φ.A (b k.castSucc) - Φ.theta k.castSucc • b k.castSucc := by
      rw [hb_eq k.succ, hb_eq k.castSucc, hrec, map_mul, map_sub, aeval_X, aeval_C,
        mul_apply_eq_comp, LinearMap.sub_apply, algebraMap_end_apply]
    rw [hb_succ, add_sub_cancel]
  · have hrec : tauPoly Φ.theta (d + 1) =
        (X - C (Φ.theta (Fin.last d))) * tauPoly Φ.theta (Fin.last d : ℕ) := by
      simpa [mul_comm] using tauPoly_succ Φ.theta (Fin.last d)
    have hzero : (Polynomial.aeval Φ.A (tauPoly Φ.theta (d + 1))) v₀ = 0 := by
      rw [Φ.theta_def, aeval_tauPoly_length Φ.isStandardOrdering_E.1, LinearMap.zero_apply]
    rw [hrec, map_mul, map_sub, aeval_X, aeval_C, mul_apply_eq_comp, LinearMap.sub_apply,
      algebraMap_end_apply, ← hb_eq (Fin.last d)] at hzero
    exact sub_eq_zero.mp hzero

private lemma finrank_span_basis_image
    (B : Module.Basis (Fin (d + 1)) K V) (S : Set (Fin (d + 1))) [Fintype S] :
    Module.finrank K (Submodule.span K (B '' S)) = Fintype.card S := by
  have hli : LinearIndependent K (fun x : S ↦ B x) :=
    B.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [Set.image_eq_range B S, finrank_span_eq_card hli]

private lemma span_splitBasis_le_eq (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) (m : Fin (d + 1)) :
    Submodule.span K (Φ.splitBasisOfMemRange hv₀_mem hv₀_ne '' {i : Fin (d + 1) | i ≤ m}) =
      Submodule.span K (adaptedDualBasis Φ hv₀_mem hv₀_ne '' {i : Fin (d + 1) | i ≤ m}) := by
  classical
  have : FiniteDimensional K V := Φ.finiteDimensional
  let b := Φ.splitBasisOfMemRange hv₀_mem hv₀_ne
  let bstar := adaptedDualBasis Φ hv₀_mem hv₀_ne
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (by rw [finrank_span_basis_image b, finrank_span_basis_image bstar])
  rw [Submodule.span_le]; rintro _ ⟨i, hi_le, rfl⟩
  rw [← bstar.sum_repr (b i)]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rcases le_or_gt k m with hkm | hmk
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hkm, rfl⟩)
  · have h0 : bstar.repr (b i) k = 0 := by
      rw [show b i = (Polynomial.aeval Φ.A (tauPoly Φ.theta i)) v₀ from
        Φ.splitBasisOfMemRange_apply hv₀_mem hv₀_ne i]
      exact repr_tauPoly_eq_zero_of_lt Φ hv₀_mem hv₀_ne (lt_of_le_of_lt hi_le hmk)
    rw [h0, zero_smul]; exact Submodule.zero_mem _

private lemma span_splitBasis_ge_eq (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) (j : Fin (d + 1)) :
    Submodule.span K (Φ.splitBasisOfMemRange hv₀_mem hv₀_ne '' {k : Fin (d + 1) | j ≤ k}) =
      Submodule.span K
        (Φ.isStandardOrdering_E.1.someBasis '' {m : Fin (d + 1) | j ≤ m}) := by
  classical
  have : FiniteDimensional K V := Φ.finiteDimensional
  let b := Φ.splitBasisOfMemRange hv₀_mem hv₀_ne
  let hE := Φ.isStandardOrdering_E.isPrimIdempotentOrdering
  let bE := hE.someBasis
  have hbE_act : ∀ m : Fin (d + 1), Φ.A (bE m) = Φ.theta m • bE m :=
    hE.apply_A_adapted hE.someBasis_mem_range
  have hact_tau : ∀ m : Fin (d + 1),
      (Polynomial.aeval Φ.A (tauPoly Φ.theta (j : ℕ))) (bE m) =
        (tauPoly Φ.theta (j : ℕ)).eval (Φ.theta m) • bE m := fun m ↦ by
    rw [aeval_eq_sum_primitiveIdempotent Φ.injective_theta hbE_act, LinearMap.sum_apply,
      Finset.sum_eq_single m]
    · rw [LinearMap.smul_apply, primitiveIdempotent_apply_eigenbasis Φ.injective_theta hbE_act]
      simp
    · intro r _ hrm
      rw [LinearMap.smul_apply, primitiveIdempotent_apply_eigenbasis Φ.injective_theta hbE_act]
      simp [hrm]
    · simp
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (by rw [finrank_span_basis_image b, finrank_span_basis_image bE])
  rw [Submodule.span_le]; rintro _ ⟨k, hjk, rfl⟩
  obtain ⟨q, hq⟩ := tauPoly_dvd_of_le Φ.theta (show (j : ℕ) ≤ (k : ℕ) from hjk)
  let u : V := (Polynomial.aeval Φ.A q) v₀
  have hbk : b k = (Polynomial.aeval Φ.A (tauPoly Φ.theta j)) u := by
    rw [show b k = (Polynomial.aeval Φ.A (tauPoly Φ.theta k)) v₀ from
      Φ.splitBasisOfMemRange_apply hv₀_mem hv₀_ne k, hq, map_mul, mul_apply_eq_comp]
  rw [hbk, ← bE.sum_repr u, map_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [map_smul, hact_tau m]
  rcases lt_or_ge m j with hmj | hjm
  · have hev : (tauPoly Φ.theta (j : ℕ)).eval (Φ.theta m) = 0 := by
      rw [tauPoly_def, eval_prod]
      exact Finset.prod_eq_zero (i := m)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ m, (hmj : (m : ℕ) < (j : ℕ))⟩) (by simp)
    rw [hev, zero_smul, smul_zero]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hjm, rfl⟩))

private lemma toMatrix_Astar_splitBasisOfMemRange (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) :
    ∃ φ : Fin d → K,
      LinearMap.toMatrix (Φ.splitBasisOfMemRange hv₀_mem hv₀_ne)
        (Φ.splitBasisOfMemRange hv₀_mem hv₀_ne) Φ.Astar =
        Matrix.splitUpperBidiag Φ.thetaStar φ := by
  let b := Φ.splitBasisOfMemRange hv₀_mem hv₀_ne
  let bstar := adaptedDualBasis Φ hv₀_mem hv₀_ne
  have hb_lt : ∀ {j i : Fin (d + 1)}, j < i → bstar.repr (b j) i = 0 := fun {j i} hji ↦ by
    rw [show b j = (Polynomial.aeval Φ.A (tauPoly Φ.theta j)) v₀ from
      Φ.splitBasisOfMemRange_apply hv₀_mem hv₀_ne j]
    exact repr_tauPoly_eq_zero_of_lt Φ hv₀_mem hv₀_ne hji
  have hbstar_act : ∀ i : Fin (d + 1), Φ.Astar (bstar i) = Φ.thetaStar i • bstar i :=
    Φ.isStandardOrdering_Estar.1.apply_A_adapted (adaptedDualBasis_mem_range Φ hv₀_mem hv₀_ne)
  have hupper : ∀ j : Fin (d + 1),
      (Φ.Astar - algebraMap K (Module.End K V) (Φ.thetaStar j)) (b j) ∈
        Submodule.span K (b '' {i : Fin (d + 1) | i < j}) := fun j ↦ by
    have hspan_lt : Submodule.span K (bstar '' {i : Fin (d + 1) | i < j}) ≤
        Submodule.span K (b '' {i : Fin (d + 1) | i < j}) := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
      · have hemp : {i : Fin (d + 1) | i < j} = ∅ := by ext i; simp [Fin.lt_def, hj0]
        simp [hemp]
      · let m : Fin (d + 1) := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
        have heq : {i : Fin (d + 1) | i < j} = {i : Fin (d + 1) | i ≤ m} := by
          ext i; simp only [Set.mem_ofPred_eq, Fin.lt_def, Fin.le_def, m]; omega
        rw [heq, span_splitBasis_le_eq Φ hv₀_mem hv₀_ne m]
    apply hspan_lt
    have hsum : (Φ.Astar - algebraMap K (Module.End K V) (Φ.thetaStar j)) (b j) =
        ∑ i : Fin (d + 1), bstar.repr (b j) i •
          (Φ.Astar - algebraMap K (Module.End K V) (Φ.thetaStar j)) (bstar i) := by
      conv_lhs => rw [← bstar.sum_repr (b j)]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    rw [hsum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [LinearMap.sub_apply, hbstar_act i, algebraMap_end_apply, ← sub_smul]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hij, rfl⟩))
    · simp
    · rw [hb_lt hji, zero_smul]; exact Submodule.zero_mem _
  have hrepr_outside_span : ∀ {S : Set (Fin (d + 1))} {x : V} {r : Fin (d + 1)},
      x ∈ Submodule.span K (b '' S) → r ∉ S → b.repr x r = 0 := fun {S x r} hx hr ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ b.repr y r = 0)
      (fun y hy ↦ ?_) (by simp) (fun y z _ _ hy hz ↦ by simp [hy, hz])
      (fun c y _ hy ↦ by simp [hy]) hx
    rcases hy with ⟨k, hkS, rfl⟩
    have hkr : k ≠ r := fun h ↦ hr (h ▸ hkS)
    simp [b.repr_self, hkr]
  have hdiag : ∀ j : Fin (d + 1), LinearMap.toMatrix b b Φ.Astar j j = Φ.thetaStar j := fun j ↦ by
    have h0 := hrepr_outside_span (hupper j) (r := j) (by simp)
    rw [LinearMap.sub_apply, algebraMap_end_apply, map_sub, map_smul, b.repr_self,
      sub_apply, smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one,
      sub_eq_zero, ← LinearMap.toMatrix_apply] at h0; exact h0
  have hbelow : ∀ {i j : Fin (d + 1)}, j < i → LinearMap.toMatrix b b Φ.Astar i j = 0 :=
    fun {i j} hji ↦ by
      have h0 := hrepr_outside_span (hupper j) (r := i) (by simp [not_lt.mpr (le_of_lt hji)])
      have hne : i ≠ j := ne_of_gt hji
      rw [LinearMap.sub_apply, algebraMap_end_apply, map_sub, map_smul, b.repr_self,
        sub_apply, smul_apply, smul_eq_mul, Finsupp.single_apply] at h0
      simp only [hne, ↓reduceIte, mul_zero, sub_zero, ← LinearMap.toMatrix_apply] at h0; exact h0
  have habove : ∀ {i j : Fin (d + 1)}, (i : ℕ) + 1 < (j : ℕ) →
      LinearMap.toMatrix b b Φ.Astar i j = 0 := fun {i j} hij ↦ by
    let j' : Fin (d + 1) := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
    let bE := Φ.isStandardOrdering_E.1.someBasis
    have hbE_LB : IsLeonardBasis Φ.A Φ.Astar bE :=
      Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range
        Φ.isStandardOrdering_E.1.someBasis_mem_range
    have hbj_mem : b j ∈ Submodule.span K (bE '' {m : Fin (d + 1) | j ≤ m}) := by
      rw [← span_splitBasis_ge_eq Φ hv₀_mem hv₀_ne j]
      exact Submodule.subset_span ⟨j, (le_rfl : j ≤ j), rfl⟩
    have hAstar_mem : Φ.Astar (b j) ∈ Submodule.span K (b '' {k : Fin (d + 1) | j' ≤ k}) := by
      rw [span_splitBasis_ge_eq Φ hv₀_mem hv₀_ne j']
      refine Submodule.span_induction
        (p := fun y _ ↦ Φ.Astar y ∈ Submodule.span K (bE '' {n : Fin (d + 1) | j' ≤ n}))
        (fun y hy ↦ ?_) (by simp)
        (fun y z _ _ hy hz ↦ by rw [map_add]; exact Submodule.add_mem _ hy hz)
        (fun c y _ hy ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hy) hbj_mem
      rcases hy with ⟨m, hjm, rfl⟩; rw [← bE.sum_repr (Φ.Astar (bE m))]
      refine Submodule.sum_mem _ fun n _ ↦ ?_
      rcases le_or_gt j' n with hjn | hnj
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hjn, rfl⟩)
      · have hdist : 1 < |(n : ℤ) - (m : ℤ)| := by
          have : (n : ℕ) < (j' : ℕ) := hnj; have : (j : ℕ) ≤ (m : ℕ) := hjm
          have hj'_val : (j' : ℕ) = (j : ℕ) - 1 := rfl; rw [abs_of_neg (by omega)]; omega
        have h0 : bE.repr (Φ.Astar (bE m)) n = 0 := by
          rw [← LinearMap.toMatrix_apply]; exact hbE_LB.2.eq_zero_of_dist_gt_one hdist
        rw [h0, zero_smul]; exact Submodule.zero_mem _
    have hnot : i ∉ {k : Fin (d + 1) | j' ≤ k} := fun hi_mem ↦ by
      have hi_le : (j' : ℕ) ≤ (i : ℕ) := hi_mem
      have hj'_val : (j' : ℕ) = (j : ℕ) - 1 := rfl; omega
    rw [LinearMap.toMatrix_apply]
    exact hrepr_outside_span (x := Φ.Astar (b j)) hAstar_mem hnot
  let φ : Fin d → K := fun k ↦ LinearMap.toMatrix b b Φ.Astar k.castSucc k.succ
  refine ⟨φ, Matrix.ext fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rw [hdiag i, Matrix.splitUpperBidiag_diag]
  · by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
    · let k : Fin d := ⟨i.val, by have := j.isLt; omega⟩
      rw [show i = k.castSucc from Fin.ext rfl, show j = k.succ from Fin.ext hsup.symm,
        Matrix.splitUpperBidiag_superdiag]
    · rw [Matrix.splitUpperBidiag_eq_zero_of_ne Φ.thetaStar φ hij hsup]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact habove (by omega)
      · exact hbelow hgt

/-- Every split sequence `φ` of a split basis `b` of `Φ` has all entries nonzero. -/
theorem IsSplitBasis.ne_zero {Φ : LeonardSys K V d} {b : Module.Basis (Fin (d + 1)) K V}
    {φ : Fin d → K} (hb : Φ.IsSplitBasis b φ) (k : Fin d) : φ k ≠ 0 := by
  intro hk0
  obtain ⟨hA_step, hA_last⟩ := (toMatrix_eq_splitLowerBidiag_iff b Φ.A Φ.theta).mp hb.1
  obtain ⟨-, hAs_step⟩ := (toMatrix_eq_splitUpperBidiag_iff b Φ.Astar Φ.thetaStar φ).mp hb.2
  let W : Submodule K V := Submodule.span K (b '' {i : Fin (d + 1) | k.succ ≤ i})
  have hrepr_zero : ∀ {x : V}, x ∈ W → b.repr x 0 = 0 := fun {x} hx ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ b.repr y 0 = 0)
      (fun y hy ↦ ?_) (by simp) (fun y z _ _ hy hz ↦ by simp [hy, hz])
      (fun c y _ hy ↦ by simp [hy]) hx
    rcases hy with ⟨i, hi, rfl⟩
    have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hi
    simp [b.repr_self, hi0]
  have hA_inv : ∀ x ∈ W, Φ.A x ∈ W := fun x hx ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ Φ.A y ∈ W) (fun y hy ↦ ?_) (by simp)
      (fun y z _ _ hy hz ↦ by rw [map_add]; exact W.add_mem hy hz)
      (fun c y _ hy ↦ by rw [map_smul]; exact W.smul_mem c hy) hx
    rcases hy with ⟨j, hj, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨m, rfl⟩ | rfl
    · rw [hA_step m]
      exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨m.castSucc, hj, rfl⟩))
        (Submodule.subset_span ⟨m.succ, le_trans hj (Fin.le_def.mpr (by
          simp [Fin.val_castSucc, Fin.val_succ])), rfl⟩)
    · rw [hA_last]; exact W.smul_mem _ (Submodule.subset_span ⟨Fin.last d, hj, rfl⟩)
  have hAstar_inv : ∀ x ∈ W, Φ.Astar x ∈ W := fun x hx ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ Φ.Astar y ∈ W) (fun y hy ↦ ?_) (by simp)
      (fun y z _ _ hy hz ↦ by rw [map_add]; exact W.add_mem hy hz)
      (fun c y _ hy ↦ by rw [map_smul]; exact W.smul_mem c hy) hx
    rcases hy with ⟨j, hj, rfl⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
    · simp at hj
    · rw [hAs_step m]
      rcases eq_or_lt_of_le (show k.succ ≤ m.succ from hj) with heq | hlt
      · obtain rfl : m = k := Fin.succ_injective d heq.symm
        rw [hk0, zero_smul, zero_add]
        exact W.smul_mem _ (Submodule.subset_span ⟨m.succ, (le_rfl : m.succ ≤ m.succ), rfl⟩)
      · have hm_ge : k.succ ≤ m.castSucc := Fin.le_def.mpr (by
          have : (k.succ : ℕ) < (m.succ : ℕ) := hlt
          simp [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega)
        exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨m.castSucc, hm_ge, rfl⟩))
          (W.smul_mem _ (Submodule.subset_span ⟨m.succ, hj, rfl⟩))
  let S : Subalgebra K (Module.End K V) :=
    { carrier := {T | ∀ x ∈ W, T x ∈ W}
      mul_mem' := fun h₁ h₂ x hx ↦ h₁ _ (h₂ x hx)
      one_mem' := fun _ hx ↦ hx
      add_mem' := fun h₁ h₂ x hx ↦ W.add_mem (h₁ x hx) (h₂ x hx)
      zero_mem' := fun _ _ ↦ W.zero_mem
      algebraMap_mem' := fun c x hx ↦ by rw [algebraMap_end_apply]; exact W.smul_mem c hx }
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← Φ.adjoin_A_Astar_eq_top, Algebra.adjoin_le_iff]
    rintro T (rfl | rfl)
    · exact hA_inv
    · exact hAstar_inv
  let T₀ : Module.End K V := b.constr K fun _ ↦ b 0
  have hT₀ : T₀ ∈ S := by rw [htop]; trivial
  have hb0_mem : b 0 ∈ W :=
    b.constr_basis K (fun _ ↦ b 0) k.succ ▸
      hT₀ (b k.succ) (Submodule.subset_span ⟨k.succ, (le_rfl : k.succ ≤ k.succ), rfl⟩)
  have h0 := hrepr_zero hb0_mem
  rw [b.repr_self, Finsupp.single_eq_same] at h0; exact one_ne_zero h0

/-- In any split basis `b` of `Φ`, `b i = aeval Φ.A (tauPoly Φ.theta i) (b 0)` for all `i`. -/
theorem IsSplitBasis.apply_eq_aeval_tauPoly {Φ : LeonardSys K V d}
    {b : Module.Basis (Fin (d + 1)) K V} {φ : Fin d → K}
    (hb : Φ.IsSplitBasis b φ) (i : Fin (d + 1)) :
    b i = (Polynomial.aeval Φ.A (tauPoly Φ.theta i)) (b 0) := by
  obtain ⟨hcol, -⟩ := (toMatrix_eq_splitLowerBidiag_iff b Φ.A Φ.theta).mp hb.1
  refine Fin.induction (by simp) (fun k ih ↦ ?_) i
  have hrec : tauPoly Φ.theta (k.succ : ℕ) =
      (X - C (Φ.theta k.castSucc)) * tauPoly Φ.theta (k.castSucc : ℕ) := by
    rw [Fin.val_succ, ← Fin.val_castSucc, tauPoly_succ, mul_comm]
  rw [hrec, map_mul, mul_apply_eq_comp, ← ih, map_sub, aeval_X, aeval_C,
    LinearMap.sub_apply, algebraMap_end_apply, hcol k, add_sub_cancel_left]

/-- In any split basis `b` of `Φ`, `b 0 ∈ LinearMap.range (Φ.Estar 0)`. -/
theorem IsSplitBasis.zero_mem_range_Estar {Φ : LeonardSys K V d}
    {b : Module.Basis (Fin (d + 1)) K V} {φ : Fin d → K} (hb : Φ.IsSplitBasis b φ) :
    b 0 ∈ LinearMap.range (Φ.Estar 0) := by
  rw [Φ.range_Estar 0, Module.End.mem_eigenspace_iff]
  exact ((toMatrix_eq_splitUpperBidiag_iff b Φ.Astar Φ.thetaStar φ).mp hb.2).1

/-- Uniqueness of the split sequence: any two split bases `(b, φ)` and `(b', φ')` of `Φ` have
`φ' = φ` and differ by a nonzero scalar multiple `b' = c • b`. -/
theorem IsSplitBasis.eq_and_exists_smul {Φ : LeonardSys K V d}
    {b b' : Module.Basis (Fin (d + 1)) K V} {φ φ' : Fin d → K}
    (hb : Φ.IsSplitBasis b φ) (hb' : Φ.IsSplitBasis b' φ') :
    φ' = φ ∧ ∃ c : K, c ≠ 0 ∧ ∀ i : Fin (d + 1), b' i = c • b i := by
  have hEs := Φ.isStandardOrdering_Estar.isPrimIdempotentOrdering
  obtain ⟨u₀, _, hu₀_span⟩ :=
    (_root_.finrank_eq_one_iff' (K := K) (V := LinearMap.range (Φ.Estar 0))).mp
      (hEs.finrank_range_eq_one 0)
  obtain ⟨c₀, hc₀⟩ := hu₀_span ⟨b 0, hb.zero_mem_range_Estar⟩
  obtain ⟨c₁, hc₁⟩ := hu₀_span ⟨b' 0, hb'.zero_mem_range_Estar⟩
  have hc₀_val : c₀ • (u₀ : V) = b 0 := congrArg Subtype.val hc₀
  have hc₁_val : c₁ • (u₀ : V) = b' 0 := congrArg Subtype.val hc₁
  have hc₀_ne : c₀ ≠ 0 := by rintro rfl; simp at hc₀_val; exact b.ne_zero 0 hc₀_val.symm
  have hc₁_ne : c₁ ≠ 0 := by rintro rfl; simp at hc₁_val; exact b'.ne_zero 0 hc₁_val.symm
  let c : K := c₁ * c₀⁻¹
  have hc_ne : c ≠ 0 := mul_ne_zero hc₁_ne (inv_ne_zero hc₀_ne)
  have hb0_eq : b' 0 = c • b 0 := by
    rw [← hc₁_val, ← hc₀_val, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_ne, mul_one]
  have hbi_eq : ∀ i : Fin (d + 1), b' i = c • b i := fun i ↦ by
    rw [hb'.apply_eq_aeval_tauPoly i, hb.apply_eq_aeval_tauPoly i, hb0_eq, map_smul]
  obtain ⟨-, hcol⟩ := (toMatrix_eq_splitUpperBidiag_iff b Φ.Astar Φ.thetaStar φ).mp hb.2
  obtain ⟨-, hcol'⟩ := (toMatrix_eq_splitUpperBidiag_iff b' Φ.Astar Φ.thetaStar φ').mp hb'.2
  refine ⟨funext fun k ↦ ?_, c, hc_ne, hbi_eq⟩
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_val_ne (by simp [Fin.val_succ, Fin.val_castSucc])
  have h1 : Φ.Astar (b' k.succ) =
      (c * φ' k) • b k.castSucc + (c * Φ.thetaStar k.succ) • b k.succ := by
    rw [hcol' k, hbi_eq k.castSucc, hbi_eq k.succ, smul_smul, smul_smul,
      mul_comm (φ' k) c, mul_comm (Φ.thetaStar k.succ) c]
  have h2 : Φ.Astar (b' k.succ) =
      (c * φ k) • b k.castSucc + (c * Φ.thetaStar k.succ) • b k.succ := by
    rw [hbi_eq k.succ, map_smul, hcol k, smul_add, smul_smul, smul_smul]
  have heq := congrArg (fun v ↦ b.repr v k.castSucc) (h1.symm.trans h2)
  simp only [map_add, map_smul, b.repr_self, add_apply, smul_apply, smul_eq_mul,
    Finsupp.single_apply, ↓reduceIte, hne, mul_one, mul_zero, add_zero] at heq
  exact mul_left_cancel₀ hc_ne heq

/-- Existence of a split basis and nonzero split sequence for any Leonard system `Φ`. -/
theorem exists_isSplitBasis (Φ : LeonardSys K V d) :
    ∃ (b : Module.Basis (Fin (d + 1)) K V) (φ : Fin d → K),
      Φ.IsSplitBasis b φ ∧ ∀ k : Fin d, φ k ≠ 0 := by
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ :=
    Φ.isStandardOrdering_Estar.isPrimIdempotentOrdering.exists_mem_range_ne_zero 0
  obtain ⟨φ, hAstar⟩ := toMatrix_Astar_splitBasisOfMemRange Φ hv₀_mem hv₀_ne
  have hb : Φ.IsSplitBasis (Φ.splitBasisOfMemRange hv₀_mem hv₀_ne) φ :=
    ⟨toMatrix_A_splitBasisOfMemRange Φ hv₀_mem hv₀_ne, hAstar⟩
  exact ⟨Φ.splitBasisOfMemRange hv₀_mem hv₀_ne, φ, hb, hb.ne_zero⟩

/-- Existence and uniqueness of the split sequence `φ : Fin d → K` of a Leonard system `Φ`. -/
theorem existsUnique_splitSeq (Φ : LeonardSys K V d) :
    ∃! φ : Fin d → K, ∃ b : Module.Basis (Fin (d + 1)) K V, Φ.IsSplitBasis b φ := by
  obtain ⟨b, φ, hb, -⟩ := Φ.exists_isSplitBasis
  exact ⟨φ, ⟨b, hb⟩, fun φ' ⟨b', hb'⟩ ↦ (hb.eq_and_exists_smul hb').1⟩

/-- The *first split sequence* $\varphi_1, \dots, \varphi_d \in K$ (indexed by `Fin d`) of a
Leonard system `Φ`. -/
noncomputable def firstSplitSeq (Φ : LeonardSys K V d) : Fin d → K :=
  Φ.existsUnique_splitSeq.choose

lemma firstSplitSeq_def (Φ : LeonardSys K V d) :
    Φ.firstSplitSeq = Φ.existsUnique_splitSeq.choose := rfl

/-- Every Leonard system `Φ` admits a split basis realizing `Φ.firstSplitSeq`. -/
theorem exists_isSplitBasis_firstSplitSeq (Φ : LeonardSys K V d) :
    ∃ b : Module.Basis (Fin (d + 1)) K V, Φ.IsSplitBasis b Φ.firstSplitSeq :=
  Φ.existsUnique_splitSeq.choose_spec.1

/-- Any split sequence `φ` admitting a split basis of `Φ` equals `Φ.firstSplitSeq`. -/
theorem IsSplitBasis.eq_firstSplitSeq {Φ : LeonardSys K V d}
    {b : Module.Basis (Fin (d + 1)) K V} {φ : Fin d → K} (hb : Φ.IsSplitBasis b φ) :
    φ = Φ.firstSplitSeq :=
  Φ.existsUnique_splitSeq.choose_spec.2 φ ⟨b, hb⟩

/-- For every nonzero `v₀ ∈ LinearMap.range (Φ.Estar 0)`, `Φ.splitBasisOfMemRange hv₀_mem hv₀_ne`
is a split basis of `Φ` with split sequence `Φ.firstSplitSeq`. -/
theorem isSplitBasis_splitBasisOfMemRange (Φ : LeonardSys K V d) {v₀ : V}
    (hv₀_mem : v₀ ∈ LinearMap.range (Φ.Estar 0)) (hv₀_ne : v₀ ≠ 0) :
    Φ.IsSplitBasis (Φ.splitBasisOfMemRange hv₀_mem hv₀_ne) Φ.firstSplitSeq := by
  obtain ⟨φ, hAstar⟩ := toMatrix_Astar_splitBasisOfMemRange Φ hv₀_mem hv₀_ne
  have hb : Φ.IsSplitBasis (Φ.splitBasisOfMemRange hv₀_mem hv₀_ne) φ :=
    ⟨toMatrix_A_splitBasisOfMemRange Φ hv₀_mem hv₀_ne, hAstar⟩
  rwa [hb.eq_firstSplitSeq] at hb

/-- Every entry of `Φ.firstSplitSeq` is nonzero. -/
theorem firstSplitSeq_ne_zero (Φ : LeonardSys K V d) (i : Fin d) :
    Φ.firstSplitSeq i ≠ 0 := by
  obtain ⟨b, hb⟩ := Φ.exists_isSplitBasis_firstSplitSeq; exact hb.ne_zero i

/-- The *second split sequence* $\phi_1, \dots, \phi_d \in K$ (indexed by `Fin d`) of a Leonard
system `Φ`, defined as the first split sequence of `Φ.ddown`. -/
noncomputable def secondSplitSeq (Φ : LeonardSys K V d) : Fin d → K :=
  Φ.ddown.firstSplitSeq

lemma secondSplitSeq_def (Φ : LeonardSys K V d) : Φ.secondSplitSeq = Φ.ddown.firstSplitSeq := rfl

/-- Every entry of `Φ.secondSplitSeq` is nonzero. -/
theorem secondSplitSeq_ne_zero (Φ : LeonardSys K V d) (i : Fin d) :
    Φ.secondSplitSeq i ≠ 0 := Φ.ddown.firstSplitSeq_ne_zero i

end SplitBasis

section SymmetriesAndParamArray
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] {d : ℕ}

/-- Bundled parameter array `⟨Φ.theta, Φ.thetaStar, Φ.firstSplitSeq, Φ.secondSplitSeq⟩` of a
Leonard system `Φ`. -/
noncomputable def paramArray (Φ : LeonardSys K V d) : ParamArray K d :=
  ⟨Φ.theta, Φ.thetaStar, Φ.firstSplitSeq, Φ.secondSplitSeq⟩

lemma paramArray_def (Φ : LeonardSys K V d) :
    Φ.paramArray = ⟨Φ.theta, Φ.thetaStar, Φ.firstSplitSeq, Φ.secondSplitSeq⟩ := rfl

@[simp, grind =] lemma paramArray_theta (Φ : LeonardSys K V d) :
    Φ.paramArray.theta = Φ.theta := rfl

@[simp, grind =] lemma paramArray_thetaStar (Φ : LeonardSys K V d) :
    Φ.paramArray.thetaStar = Φ.thetaStar := rfl

@[simp, grind =] lemma paramArray_varphi (Φ : LeonardSys K V d) :
    Φ.paramArray.varphi = Φ.firstSplitSeq := rfl

@[simp, grind =] lemma paramArray_phi (Φ : LeonardSys K V d) :
    Φ.paramArray.phi = Φ.secondSplitSeq := rfl

private lemma toMatrix_map_conjAlgEquiv {n : ℕ} (b : Module.Basis (Fin n) K V)
    (e : V ≃ₗ[K] V') (X : Module.End K V) :
    LinearMap.toMatrix (b.map e) (b.map e) (e.conjAlgEquiv K X) =
      LinearMap.toMatrix b b X := by
  ext i j; simp [LinearMap.toMatrix_apply, LinearEquiv.conjAlgEquiv_apply, Module.Basis.map_repr]

@[simp, grind =]
theorem mapAlgEquiv_firstSplitSeq (Φ : LeonardSys K V d)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (Φ.mapAlgEquiv σ).firstSplitSeq = Φ.firstSplitSeq := by
  obtain ⟨b, hb⟩ := Φ.exists_isSplitBasis_firstSplitSeq
  obtain ⟨f, rfl⟩ := σ.eq_linearEquivConjAlgEquiv
  have hb' : (Φ.mapAlgEquiv (f.conjAlgEquiv K)).IsSplitBasis (b.map f) Φ.firstSplitSeq :=
    ⟨by rw [mapAlgEquiv_A, toMatrix_map_conjAlgEquiv, hb.1, mapAlgEquiv_theta],
      by rw [mapAlgEquiv_Astar, toMatrix_map_conjAlgEquiv, hb.2, mapAlgEquiv_thetaStar]⟩
  exact hb'.eq_firstSplitSeq.symm

@[simp, grind =]
theorem mapAlgEquiv_secondSplitSeq (Φ : LeonardSys K V d)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (Φ.mapAlgEquiv σ).secondSplitSeq = Φ.secondSplitSeq := by
  have hdd : (Φ.mapAlgEquiv σ).ddown = Φ.ddown.mapAlgEquiv σ := by ext <;> rfl
  rw [secondSplitSeq_def, hdd, mapAlgEquiv_firstSplitSeq, secondSplitSeq_def]

@[simp, grind =]
theorem mapAlgEquiv_paramArray (Φ : LeonardSys K V d)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (Φ.mapAlgEquiv σ).paramArray = Φ.paramArray := by ext <;> simp

/-- Isomorphic Leonard systems have equal parameter arrays. -/
theorem IsIsomorphic.paramArray_eq {Φ : LeonardSys K V d} {Φ' : LeonardSys K V' d}
    (h : Φ.IsIsomorphic Φ') : Φ'.paramArray = Φ.paramArray := by
  rcases (isIsomorphic_iff_exists_mapAlgEquiv Φ Φ').mp h with ⟨σ, rfl⟩
  exact Φ.mapAlgEquiv_paramArray σ

@[simp, grind =]
theorem dual_firstSplitSeq (Φ : LeonardSys K V d) :
    Φ.dual.firstSplitSeq = Φ.firstSplitSeq := by
  obtain ⟨b, hb⟩ := Φ.exists_isSplitBasis_firstSplitSeq
  have hs := Matrix.bidiagSymmScale_ne_zero Φ.firstSplitSeq_ne_zero
  let τ := scaledEndTranspose b (Matrix.bidiagSymmScale Φ.firstSplitSeq) hs
  let σ : Module.End K V ≃ₐ[K] Module.End K V := Φ.dagger.trans τ.symm
  have hτ_symm : ∀ X : Module.End K V, τ.symm (MulOpposite.op X) = (τ X).unop := fun X ↦ by
    have h1 := unop_scaledEndTranspose_unop b (Matrix.bidiagSymmScale Φ.firstSplitSeq) hs X
    exact (congrArg τ.symm (MulOpposite.unop_injective h1)).symm.trans (τ.symm_apply_apply _)
  have hb' : (Φ.dual.mapAlgEquiv σ).IsSplitBasis b Φ.firstSplitSeq := by
    refine ⟨?_, ?_⟩
    · have hA : (Φ.dual.mapAlgEquiv σ).A = (τ Φ.Astar).unop := by
        change τ.symm (Φ.dagger Φ.Astar) = _
        rw [show Φ.dagger Φ.Astar = MulOpposite.op Φ.Astar from
          MulOpposite.unop_injective Φ.dagger_Astar, hτ_symm]
      rw [hA, toMatrix_unop_scaledEndTranspose, ← Matrix.unop_scaledTranspose _ hs, hb.2,
        Matrix.unop_scaledTranspose_splitUpperBidiag, mapAlgEquiv_theta, dual_theta]
    · have hAs : (Φ.dual.mapAlgEquiv σ).Astar = (τ Φ.A).unop := by
        change τ.symm (Φ.dagger Φ.A) = _
        rw [show Φ.dagger Φ.A = MulOpposite.op Φ.A from
          MulOpposite.unop_injective Φ.dagger_A, hτ_symm]
      rw [hAs, toMatrix_unop_scaledEndTranspose, ← Matrix.unop_scaledTranspose _ hs, hb.1,
        Matrix.unop_scaledTranspose_splitLowerBidiag, mapAlgEquiv_thetaStar, dual_thetaStar]
  rw [← Φ.dual.mapAlgEquiv_firstSplitSeq σ, hb'.eq_firstSplitSeq]

@[simp, grind =] lemma ddown_firstSplitSeq (Φ : LeonardSys K V d) :
    Φ.ddown.firstSplitSeq = Φ.secondSplitSeq := rfl

@[simp, grind =] lemma ddown_secondSplitSeq (Φ : LeonardSys K V d) :
    Φ.ddown.secondSplitSeq = Φ.firstSplitSeq := by rw [secondSplitSeq_def, ddown_ddown]

private lemma transpose_submatrix_rev_splitLowerBidiag (θ : Fin (d + 1) → K) :
    ((Matrix.splitLowerBidiag θ).submatrix Fin.rev Fin.rev)ᵀ =
      Matrix.splitLowerBidiag (θ ∘ Fin.rev) := by
  ext i j; rw [Matrix.transpose_apply, Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
    · let k : Fin d := ⟨j.val, by have := i.isLt; omega⟩
      have hj : j = k.castSucc := Fin.ext rfl
      have hi : i = k.succ := Fin.ext hsub.symm
      let k' : Fin d := Fin.rev k
      have hri : Fin.rev i = k'.castSucc := Fin.ext (by
        rw [hi]; simp [k', Fin.val_rev, Fin.val_succ, Fin.val_castSucc])
      have hrj : Fin.rev j = k'.succ := Fin.ext (by
        rw [hj]; simp [k', Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega)
      rw [hri, hrj, hi, hj, Matrix.splitLowerBidiag_subdiag, Matrix.splitLowerBidiag_subdiag]
    · have hne_rev : Fin.rev j ≠ Fin.rev i := fun h ↦ hij (Fin.rev_injective h).symm
      have hsub_rev : (Fin.rev i : ℕ) + 1 ≠ (Fin.rev j : ℕ) := by
        have := i.isLt; have := j.isLt; simp [Fin.val_rev]; omega
      rw [Matrix.splitLowerBidiag_eq_zero_of_ne θ hne_rev hsub_rev,
        Matrix.splitLowerBidiag_eq_zero_of_ne (θ ∘ Fin.rev) hij hsub]

private lemma transpose_submatrix_rev_splitUpperBidiag (θstar : Fin (d + 1) → K) (φ : Fin d → K) :
    ((Matrix.splitUpperBidiag θstar φ).submatrix Fin.rev Fin.rev)ᵀ =
      Matrix.splitUpperBidiag (θstar ∘ Fin.rev) (φ ∘ Fin.rev) := by
  ext i j; rw [Matrix.transpose_apply, Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
    · let k : Fin d := ⟨i.val, by have := j.isLt; omega⟩
      have hi : i = k.castSucc := Fin.ext rfl
      have hj : j = k.succ := Fin.ext hsup.symm
      let k' : Fin d := Fin.rev k
      have hrj : Fin.rev j = k'.castSucc := Fin.ext (by
        rw [hj]; simp [k', Fin.val_rev, Fin.val_succ, Fin.val_castSucc])
      have hri : Fin.rev i = k'.succ := Fin.ext (by
        rw [hi]; simp [k', Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega)
      rw [hrj, hri, hi, hj, Matrix.splitUpperBidiag_superdiag, Matrix.splitUpperBidiag_superdiag]
      rfl
    · have hne_rev : Fin.rev j ≠ Fin.rev i := fun h ↦ hij (Fin.rev_injective h).symm
      have hsup_rev : (Fin.rev j : ℕ) + 1 ≠ (Fin.rev i : ℕ) := by
        have := i.isLt; have := j.isLt; simp [Fin.val_rev]; omega
      rw [Matrix.splitUpperBidiag_eq_zero_of_ne θstar φ hne_rev hsup_rev,
        Matrix.splitUpperBidiag_eq_zero_of_ne (θstar ∘ Fin.rev) (φ ∘ Fin.rev) hij hsup]

private lemma ddown_down_firstSplitSeq (Φ : LeonardSys K V d) :
    Φ.ddown.down.firstSplitSeq = Φ.firstSplitSeq ∘ Fin.rev := by
  obtain ⟨b, hb⟩ := Φ.exists_isSplitBasis_firstSplitSeq
  let brev : Module.Basis (Fin (d + 1)) K V := b.reindex Fin.revPerm
  have htoMat_brev : ∀ X : Module.End K V,
      LinearMap.toMatrix brev brev X = (LinearMap.toMatrix b b X).submatrix Fin.rev Fin.rev := by
    intro X; ext i j
    have hbrev_apply : ∀ m, brev m = b (Fin.rev m) := fun m ↦ by simp [brev]
    have hbrev_repr : ∀ x m, brev.repr x m = b.repr x (Fin.rev m) := fun x m ↦ by
      conv_lhs => rw [← b.sum_repr x]
      rw [repr_sum, Finset.sum_eq_single (Fin.rev m)]
      · rw [← hbrev_apply m, map_smul, brev.repr_self, smul_apply, smul_eq_mul,
          Finsupp.single_eq_same, mul_one]
      · intro r _ hr
        have hrm : m ≠ Fin.rev r := fun h ↦ hr (by rw [h, Fin.rev_rev])
        rw [← Fin.rev_rev r, ← hbrev_apply (Fin.rev r), map_smul, brev.repr_self,
          smul_apply, smul_eq_mul, Finsupp.single_apply]
        simp [hrm]
      · simp
    simp [LinearMap.toMatrix_apply, hbrev_apply, hbrev_repr]
  have hs1 : ∀ _ : Fin (d + 1), (1 : K) ≠ 0 := fun _ ↦ one_ne_zero
  let τ := scaledEndTranspose brev (fun _ ↦ 1) hs1
  let σ : Module.End K V ≃ₐ[K] Module.End K V := Φ.dagger.trans τ.symm
  have hτ_symm : ∀ X : Module.End K V, τ.symm (MulOpposite.op X) = (τ X).unop := fun X ↦ by
    have h1 := unop_scaledEndTranspose_unop brev (fun _ ↦ 1) hs1 X
    exact (congrArg τ.symm (MulOpposite.unop_injective h1)).symm.trans (τ.symm_apply_apply _)
  have hdiag1 : Matrix.diagonal (fun _ : Fin (d + 1) ↦ (1 : K)) = 1 := Matrix.diagonal_one
  have hdiag1_inv : Matrix.diagonal (fun _ : Fin (d + 1) ↦ (1 : K)⁻¹) = 1 := by
    simp [Matrix.diagonal_one]
  have hb' : (Φ.ddown.down.mapAlgEquiv σ).IsSplitBasis brev (Φ.firstSplitSeq ∘ Fin.rev) := by
    refine ⟨?_, ?_⟩
    · have hA : (Φ.ddown.down.mapAlgEquiv σ).A = (τ Φ.A).unop := by
        change τ.symm (Φ.dagger Φ.A) = _
        rw [show Φ.dagger Φ.A = MulOpposite.op Φ.A from MulOpposite.unop_injective Φ.dagger_A,
          hτ_symm]
      rw [hA, toMatrix_unop_scaledEndTranspose, hdiag1_inv, hdiag1, Matrix.one_mul, Matrix.mul_one,
        htoMat_brev, hb.1, transpose_submatrix_rev_splitLowerBidiag, mapAlgEquiv_theta, down_theta,
        ddown_theta]
    · have hAs : (Φ.ddown.down.mapAlgEquiv σ).Astar = (τ Φ.Astar).unop := by
        change τ.symm (Φ.dagger Φ.Astar) = _
        rw [show Φ.dagger Φ.Astar = MulOpposite.op Φ.Astar from
          MulOpposite.unop_injective Φ.dagger_Astar, hτ_symm]
      rw [hAs, toMatrix_unop_scaledEndTranspose, hdiag1_inv, hdiag1, Matrix.one_mul, Matrix.mul_one,
        htoMat_brev, hb.2, transpose_submatrix_rev_splitUpperBidiag, mapAlgEquiv_thetaStar,
        down_thetaStar, ddown_thetaStar]
  rw [← Φ.ddown.down.mapAlgEquiv_firstSplitSeq σ, hb'.eq_firstSplitSeq]

@[simp, grind =] theorem down_firstSplitSeq (Φ : LeonardSys K V d) :
    Φ.down.firstSplitSeq = Φ.secondSplitSeq ∘ Fin.rev := by
  have h := ddown_down_firstSplitSeq Φ.ddown; rwa [ddown_ddown, ddown_firstSplitSeq] at h

@[simp, grind =] theorem down_secondSplitSeq (Φ : LeonardSys K V d) :
    Φ.down.secondSplitSeq = Φ.firstSplitSeq ∘ Fin.rev := by
  rw [secondSplitSeq_def, down_ddown_comm, ddown_down_firstSplitSeq]

@[simp, grind =] theorem dual_secondSplitSeq (Φ : LeonardSys K V d) :
    Φ.dual.secondSplitSeq = Φ.secondSplitSeq ∘ Fin.rev := by
  have h : Φ.dual.ddown.dual = Φ.down := by ext <;> simp
  rw [secondSplitSeq_def, ← Φ.dual.ddown.dual_firstSplitSeq, h, down_firstSplitSeq]

/-- Parameter array of the dual system `Φ.dual`. -/
@[simp, grind =] theorem dual_paramArray (Φ : LeonardSys K V d) :
    Φ.dual.paramArray = ⟨Φ.thetaStar, Φ.theta, Φ.firstSplitSeq, Φ.secondSplitSeq ∘ Fin.rev⟩ := by
  ext <;> simp

/-- Parameter array of the first inverted system `Φ.down`. -/
@[simp, grind =] theorem down_paramArray (Φ : LeonardSys K V d) :
    Φ.down.paramArray =
      ⟨Φ.theta, Φ.thetaStar ∘ Fin.rev,
        Φ.secondSplitSeq ∘ Fin.rev, Φ.firstSplitSeq ∘ Fin.rev⟩ := by
  ext <;> simp

/-- Parameter array of the second inverted system `Φ.ddown`. -/
@[simp, grind =] theorem ddown_paramArray (Φ : LeonardSys K V d) :
    Φ.ddown.paramArray =
      ⟨Φ.theta ∘ Fin.rev, Φ.thetaStar, Φ.secondSplitSeq, Φ.firstSplitSeq⟩ := by
  ext <;> simp

@[simp, grind =]
theorem affine_firstSplitSeq (Φ : LeonardSys K V d) (ξ ζ ξstar ζstar : K)
    (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).firstSplitSeq =
      fun i ↦ ξ * ξstar * Φ.firstSplitSeq i := by
  obtain ⟨b, hb⟩ := Φ.exists_isSplitBasis_firstSplitSeq
  obtain ⟨hA_step, hA_last⟩ := (toMatrix_eq_splitLowerBidiag_iff b Φ.A Φ.theta).mp hb.1
  obtain ⟨hAs_zero, hAs_step⟩ :=
    (toMatrix_eq_splitUpperBidiag_iff b Φ.Astar Φ.thetaStar Φ.firstSplitSeq).mp hb.2
  let b' : Module.Basis (Fin (d + 1)) K V :=
    b.unitsSMul fun i ↦ Units.mk0 (ξ ^ (i : ℕ)) (pow_ne_zero _ hξ)
  have hb' : ∀ i : Fin (d + 1), b' i = (ξ ^ (i : ℕ)) • b i := fun i ↦ by
    rw [Module.Basis.unitsSMul_apply, Units.smul_def]; rfl
  have hb_split : (Φ.affine ξ ζ ξstar ζstar hξ hξstar).IsSplitBasis b'
      (fun k ↦ ξ * ξstar * Φ.firstSplitSeq k) := by
    refine ⟨(toMatrix_eq_splitLowerBidiag_iff _ _ _).mpr ⟨fun k ↦ ?_, ?_⟩,
      (toMatrix_eq_splitUpperBidiag_iff _ _ _ _).mpr ⟨?_, fun k ↦ ?_⟩⟩
    · rw [affine_A, affine_theta, hb' k.castSucc, hb' k.succ, LinearMap.add_apply,
        LinearMap.smul_apply, algebraMap_end_apply, map_smul, hA_step k, Fin.val_castSucc,
        Fin.val_succ, pow_succ']
      module
    · rw [affine_A, affine_theta, hb' (Fin.last d), LinearMap.add_apply, LinearMap.smul_apply,
        algebraMap_end_apply, map_smul, hA_last]
      module
    · rw [affine_Astar, affine_thetaStar, hb' 0, LinearMap.add_apply, LinearMap.smul_apply,
        algebraMap_end_apply, map_smul, hAs_zero]
      module
    · rw [affine_Astar, affine_thetaStar, hb' k.succ, hb' k.castSucc, LinearMap.add_apply,
        LinearMap.smul_apply, algebraMap_end_apply, map_smul, hAs_step k, Fin.val_succ,
        Fin.val_castSucc, pow_succ']
      module
  exact hb_split.eq_firstSplitSeq.symm

@[simp, grind =]
theorem affine_secondSplitSeq (Φ : LeonardSys K V d) (ξ ζ ξstar ζstar : K)
    (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).secondSplitSeq =
      fun i ↦ ξ * ξstar * Φ.secondSplitSeq i := by
  have hdd : (Φ.affine ξ ζ ξstar ζstar hξ hξstar).ddown =
      Φ.ddown.affine ξ ζ ξstar ζstar hξ hξstar := by ext <;> rfl
  rw [secondSplitSeq_def, hdd, affine_firstSplitSeq, secondSplitSeq_def]

/-- Parameter array of an affine transformation of `Φ`. -/
@[simp, grind =]
theorem affine_paramArray (Φ : LeonardSys K V d) (ξ ζ ξstar ζstar : K)
    (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).paramArray =
      ⟨fun i ↦ ξ * Φ.theta i + ζ, fun i ↦ ξstar * Φ.thetaStar i + ζstar,
        fun i ↦ ξ * ξstar * Φ.firstSplitSeq i, fun i ↦ ξ * ξstar * Φ.secondSplitSeq i⟩ := by
  ext <;> simp

end SymmetriesAndParamArray

section Witnesses

/-- Concrete positive non-vacuity witness on `Fin 2 → ℚ` admitting a split basis with nonzero
first and second split sequences. -/
theorem exists_isSplitBasis_fin_two :
    ∃ (Φ : LeonardSys ℚ (Fin 2 → ℚ) 1) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)),
      Φ.IsSplitBasis b Φ.firstSplitSeq ∧ Φ.firstSplitSeq 0 ≠ 0 ∧ Φ.secondSplitSeq 0 ≠ 0 := by
  obtain ⟨Φ⟩ := nonempty_leonardSys_fin_two
  obtain ⟨b, hb⟩ := Φ.exists_isSplitBasis_firstSplitSeq
  exact ⟨Φ, b, hb, Φ.firstSplitSeq_ne_zero 0, Φ.secondSplitSeq_ne_zero 0⟩

/-- Concrete negative non-tautology witness on `Fin 2 → ℚ`: an `E`-adapted diagonalizing basis is
never a split basis for any sequence `φ`, and the zero sequence `0` never arises from any basis. -/
theorem exists_not_isSplitBasis_fin_two :
    ∃ (Φ : LeonardSys ℚ (Fin 2 → ℚ) 1) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)),
      (∀ φ : Fin 1 → ℚ, ¬ Φ.IsSplitBasis b φ) ∧
        (∀ b' : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ), ¬ Φ.IsSplitBasis b' (fun _ ↦ 0)) := by
  obtain ⟨Φ⟩ := nonempty_leonardSys_fin_two
  let hE := Φ.isStandardOrdering_E.isPrimIdempotentOrdering
  refine ⟨Φ, hE.someBasis, fun φ hsplit ↦ ?_, fun b' hsplit ↦ hsplit.ne_zero 0 rfl⟩
  have hdiag := hE.toMatrix_eq_diagonal hE.someBasis_mem_range
  have hentry := congr_fun (congr_fun (hdiag.symm.trans hsplit.1) 1) 0
  have hlhs : Matrix.diagonal hE.eigenvalueSeq (1 : Fin 2) 0 = 0 :=
    Matrix.diagonal_apply_ne _ (by decide)
  have hrhs : Matrix.splitLowerBidiag Φ.theta (1 : Fin 2) 0 = 1 :=
    Matrix.splitLowerBidiag_subdiag Φ.theta 0
  exact zero_ne_one (hlhs.symm.trans (hentry.trans hrhs))

end Witnesses

end LeonardSys

end Module.End
