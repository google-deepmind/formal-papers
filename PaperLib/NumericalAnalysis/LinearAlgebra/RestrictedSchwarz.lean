module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Restricted Additive Schwarz and ORAS Domain Decomposition Preconditioners

Matrix theory of Boolean subdomain restriction matrices, discrete partitions of unity,
Optimized Restricted Additive Schwarz (ORAS) preconditioners
$M_{\mathrm{ORAS}}^{-1} = \sum_s R_s^{\mathrm{T}} D_s A_s^{-1} R_s$, and right-preconditioned
GMRES residual invariance over commutative rings and `RCLike` fields $\mathbb{R}, \mathbb{C}$.

## Main declarations

- **Boolean restriction & extension**: `Matrix.boolRestriction`, `Matrix.boolRestriction_def`,
  `Matrix.boolRestriction_apply`, `Matrix.boolRestriction_mulVec`,
  `Matrix.boolRestriction_transpose_mulVec`, `Matrix.boolRestriction_mul_transpose`,
  `Matrix.boolRestriction_transpose_mul`, `Matrix.boolRestriction_transpose_mul_diagonal_mul`,
  `Matrix.boolRestriction_mul_diagonal_mul_transpose`.
- **Discrete partition of unity**: `Matrix.IsDiscretePartitionOfUnity`,
  `Matrix.isDiscretePartitionOfUnity_def`, `Matrix.isDiscretePartitionOfUnity_iff`,
  `Matrix.isDiscretePartitionOfUnity_boolRestriction_iff`, `Matrix.subdomainMultiplicity`,
  `Matrix.invMultiplicityWeight`, `Matrix.isDiscretePartitionOfUnity_invMultiplicityWeight`.
- **ORAS preconditioner & exactness theorems**: `Matrix.orasPrecondInv`,
  `Matrix.orasPrecondInv_def`, `Matrix.orasPrecondInv_mulVec`, `Matrix.orasPrecondInv_one`,
  `Matrix.orasPrecondInv_unique`, `Matrix.mul_orasPrecondInv_unique`,
  `Matrix.orasPrecondInv_diagonal`, `Matrix.mul_orasPrecondInv_diagonal`,
  `Matrix.mul_orasPrecondInv_of_pairwiseDisjoint`, `Matrix.orasPrecondInv_mul_of_pairwiseDisjoint`.
- **Right-preconditioned GMRES residual invariance**: `Matrix.rightPrecondOp_mulVec_eq_iff`,
  `Matrix.linearResidual_rightPrecondOp`, `Matrix.norm_linearResidual_rightPrecondOp`,
  `Matrix.isLeast_norm_linearResidual_rightPrecondOp_gmresIterate`,
  `Matrix.norm_linearResidual_rightPrecondOp_gmresIterate_one_eq_zero`.
- **Sharpness**: `Matrix.exists_unscaled_additiveSchwarz_ne_one_fin_two`.

## References

* Niall Bootland, Sahar Borzooei, Victorita Dolean, Pierre-Henri Tournier, *Numerical assessment
  of PML transmission conditions in a domain decomposition method for the Helmholtz equation*,
  arXiv:2211.06859 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Boolean Restriction Matrices and Discrete Partitions of Unity -/

section BooleanRestriction

variable {N Ns R : Type*} [DecidableEq N] [Semiring R]

/-- The **Boolean restriction matrix** $R_s \in M_{N_s \times N}(R)$ associated with a
local-to-global unknown inclusion $\iota_s : N_s \to N$, defined entrywise by
$(R_s)_{i,j} = \delta_{\iota_s(i), j}$. -/
@[expose]
def boolRestriction (ι : Ns → N) : Matrix Ns N R :=
  Matrix.of fun i j ↦ if ι i = j then 1 else 0

/-- Definitional expansion of `Matrix.boolRestriction`. -/
theorem boolRestriction_def (ι : Ns → N) :
    (boolRestriction ι : Matrix Ns N R) = Matrix.of fun i j ↦ if ι i = j then 1 else 0 := rfl

/-- Entry evaluation of `Matrix.boolRestriction`. -/
@[simp, grind =]
theorem boolRestriction_apply (ι : Ns → N) (i : Ns) (j : N) :
    (boolRestriction ι : Matrix Ns N R) i j = if ι i = j then 1 else 0 := rfl

/-- Action of `boolRestriction ι` on a global vector `v : N → R`: `(R_s v)_i = v (ι i)`. -/
@[simp, grind =]
theorem boolRestriction_mulVec [Fintype N] (ι : Ns → N) (v : N → R) (i : Ns) :
    ((boolRestriction ι : Matrix Ns N R) *ᵥ v) i = v (ι i) := by
  simp [mulVec, dotProduct]

/-- Action of the extension matrix `(boolRestriction ι)ᵀ` on a local vector `w : Ns → R`:
`(R_sᵀ w)_j = ∑_{i : ι i = j} w i`. -/
theorem boolRestriction_transpose_mulVec [Fintype Ns] (ι : Ns → N) (w : Ns → R) (j : N) :
    ((boolRestriction ι : Matrix Ns N R)ᵀ *ᵥ w) j =
      ∑ i ∈ Finset.univ.filter (fun i ↦ ι i = j), w i := by
  simp [mulVec, dotProduct, Finset.sum_filter]

/-- When `ι : Ns → N` is injective, `R_s * R_sᵀ = 1` on `Ns`. -/
@[simp, grind =]
theorem boolRestriction_mul_transpose [Fintype N] [DecidableEq Ns] {ι : Ns → N}
    (hι : Function.Injective ι) :
    (boolRestriction ι : Matrix Ns N R) * (boolRestriction ι : Matrix Ns N R)ᵀ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (ι i₁)]
  · simp only [transpose_apply, boolRestriction_apply, ↓reduceIte, one_mul]
    by_cases h : i₁ = i₂
    · subst h; simp
    · have hne : ι i₂ ≠ ι i₁ := fun heq ↦ h (hι heq.symm)
      simp [h, hne]
  · intro j _ hj
    simp [boolRestriction_apply, Ne.symm hj]
  · intro hmem
    exact absurd (Finset.mem_univ (ι i₁)) hmem

/-- When `ι : Ns → N` is injective, `R_sᵀ * R_s` is the diagonal indicator of `Set.range ι`. -/
theorem boolRestriction_transpose_mul [Fintype Ns] {ι : Ns → N} (hι : Function.Injective ι) :
    (boolRestriction ι : Matrix Ns N R)ᵀ * (boolRestriction ι : Matrix Ns N R) =
      Matrix.diagonal (fun j : N ↦ if ∃ i, ι i = j then (1 : R) else 0) := by
  classical
  ext j₁ j₂
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte]
    by_cases hex : ∃ i, ι i = j₁
    · rcases hex with ⟨i₀, hi₀⟩
      simp only [show ∃ i, ι i = j₁ from ⟨i₀, hi₀⟩, ↓reduceIte]
      rw [Finset.sum_eq_single i₀]
      · simp [transpose_apply, boolRestriction_apply, hi₀]
      · intro i _ hne
        have hne' : ι i ≠ j₁ := fun h ↦ hne (hι (h.trans hi₀.symm))
        simp [transpose_apply, boolRestriction_apply, hne']
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    · simp only [hex, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : ι i ≠ j₁ := fun h ↦ hex ⟨i, h⟩
      simp [transpose_apply, boolRestriction_apply, hne]
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : ι i = j₁
    · simp [transpose_apply, boolRestriction_apply, h1, hj]
    · simp [transpose_apply, boolRestriction_apply, h1]

/-- Weighted restriction-extension product `R_sᵀ * diagonal d * R_s` is always diagonal, with
`(j, j)` entry `∑_{i : ι i = j} d i`. -/
theorem boolRestriction_transpose_mul_diagonal_mul [Fintype Ns] [DecidableEq Ns]
    (ι : Ns → N) (d : Ns → R) :
    (boolRestriction ι : Matrix Ns N R)ᵀ * Matrix.diagonal d *
        (boolRestriction ι : Matrix Ns N R) =
      Matrix.diagonal (fun j : N ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ ι i = j), d i) := by
  ext j₁ j₂
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases hi : ι i = j₁ <;> simp [transpose_apply, boolRestriction_apply, hi]
    · intro k _ hki
      simp [hki]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases h1 : ι i = j₁
      · simp [transpose_apply, boolRestriction_apply, h1, hj]
      · simp [transpose_apply, boolRestriction_apply, h1]
    · intro k _ hki
      simp [hki]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem

/-- Local Galerkin restriction of a diagonal matrix `diagonal a` along an injective inclusion `ι` is
the diagonal matrix `diagonal (a ∘ ι)`. -/
@[simp, grind =]
theorem boolRestriction_mul_diagonal_mul_transpose [Fintype N] [DecidableEq Ns] {ι : Ns → N}
    (hι : Function.Injective ι) (a : N → R) :
    (boolRestriction ι : Matrix Ns N R) * Matrix.diagonal a *
        (boolRestriction ι : Matrix Ns N R)ᵀ =
      Matrix.diagonal (fun i : Ns ↦ a (ι i)) := by
  ext i₁ i₂
  rw [Matrix.mul_apply, diagonal_apply]
  rw [Finset.sum_eq_single (ι i₂)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (ι i₁)]
    · by_cases h12 : i₁ = i₂
      · subst h12; simp [transpose_apply, boolRestriction_apply]
      · have hne : ι i₁ ≠ ι i₂ := fun h ↦ h12 (hι h)
        simp [transpose_apply, boolRestriction_apply, h12, hne]
    · intro j _ hj
      simp [boolRestriction_apply, Ne.symm hj]
    · intro hmem
      exact absurd (Finset.mem_univ (ι i₁)) hmem
  · intro j _ hj
    simp [transpose_apply, boolRestriction_apply, Ne.symm hj]
  · intro hmem
    exact absurd (Finset.mem_univ (ι i₂)) hmem

end BooleanRestriction

/-! ### 2. Discrete Partition of Unity and Inverse-Multiplicity Weights -/

section PartitionOfUnity

variable {S N R : Type*} [Fintype S] [DecidableEq N] [Semiring R]
  {Ns : S → Type*} [∀ s, Fintype (Ns s)]

/-- A family of weighting matrices `D s` forms a **discrete partition of unity** for the
restriction family `R_mat` if `∑ s, (R_mat s)ᵀ * D s * R_mat s = 1`. -/
@[expose]
def IsDiscretePartitionOfUnity (R_mat : ∀ s, Matrix (Ns s) N R)
    (D : ∀ s, Matrix (Ns s) (Ns s) R) : Prop :=
  ∑ s : S, (R_mat s)ᵀ * D s * R_mat s = 1

/-- Definitional unfolding of `Matrix.IsDiscretePartitionOfUnity`. -/
theorem isDiscretePartitionOfUnity_def (R_mat : ∀ s, Matrix (Ns s) N R)
    (D : ∀ s, Matrix (Ns s) (Ns s) R) :
    IsDiscretePartitionOfUnity R_mat D ↔ ∑ s : S, (R_mat s)ᵀ * D s * R_mat s = 1 := Iff.rfl

/-- Characterization of `Matrix.IsDiscretePartitionOfUnity`. -/
theorem isDiscretePartitionOfUnity_iff (R_mat : ∀ s, Matrix (Ns s) N R)
    (D : ∀ s, Matrix (Ns s) (Ns s) R) :
    IsDiscretePartitionOfUnity R_mat D ↔ ∑ s : S, (R_mat s)ᵀ * D s * R_mat s = 1 := Iff.rfl

/-- Pointwise characterization of a discrete partition of unity for Boolean restriction matrices
and diagonal weights `D s = Matrix.diagonal (d s)`. -/
theorem isDiscretePartitionOfUnity_boolRestriction_iff [∀ s, DecidableEq (Ns s)]
    (ι : ∀ s, Ns s → N) (d : ∀ s, Ns s → R) :
    IsDiscretePartitionOfUnity (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R))
        (fun s ↦ Matrix.diagonal (d s)) ↔
      ∀ j : N, ∑ s : S, ∑ i ∈ Finset.univ.filter (fun i ↦ ι s i = j), d s i = 1 := by
  rw [isDiscretePartitionOfUnity_def]
  have hsum :
      (∑ s : S, (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ * Matrix.diagonal (d s) *
          (boolRestriction (ι s) : Matrix (Ns s) N R)) =
        Matrix.diagonal (fun j : N ↦
          ∑ s : S, ∑ i ∈ Finset.univ.filter (fun i ↦ ι s i = j), d s i) := by
    calc
      (∑ s : S, (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ * Matrix.diagonal (d s) *
          (boolRestriction (ι s) : Matrix (Ns s) N R))
          = ∑ s : S, Matrix.diagonal (fun j : N ↦
              ∑ i ∈ Finset.univ.filter (fun i ↦ ι s i = j), d s i) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            exact boolRestriction_transpose_mul_diagonal_mul (ι s) (d s)
      _ = Matrix.diagonal (fun j : N ↦
            ∑ s : S, ∑ i ∈ Finset.univ.filter (fun i ↦ ι s i = j), d s i) := by
            ext j₁ j₂
            by_cases hj : j₁ = j₂
            · subst hj; simp [Matrix.sum_apply]
            · simp [Matrix.sum_apply, hj]
  rw [hsum]
  constructor
  · intro h j
    have hj := congr_fun (congr_fun h j) j
    simpa [diagonal_apply, Matrix.one_apply] using hj
  · intro h
    ext j₁ j₂
    by_cases hj : j₁ = j₂
    · subst hj
      simpa [diagonal_apply, Matrix.one_apply] using h j₁
    · simp [hj]

end PartitionOfUnity

section Multiplicity

variable {S N : Type*} [Fintype S] {Ns : S → Type*}

/-- Number of subdomains `s : S` whose local unknown range `Set.range (ι s)` contains global
unknown `j : N`. -/
@[expose]
noncomputable def subdomainMultiplicity (ι : ∀ s, Ns s → N) (j : N) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : S ↦ ∃ i : Ns s, ι s i = j)).card

/-- Definitional expansion of `Matrix.subdomainMultiplicity`. -/
theorem subdomainMultiplicity_def (ι : ∀ s, Ns s → N) (j : N) :
    subdomainMultiplicity ι j =
      @Finset.card S (@Finset.filter S (fun s : S ↦ ∃ i : Ns s, ι s i = j)
        (Classical.decPred _) Finset.univ) := rfl

/-- Positivity of `subdomainMultiplicity` when the subdomains cover `N`. -/
theorem subdomainMultiplicity_pos_of_cover {ι : ∀ s, Ns s → N}
    (hcover : ∀ j : N, ∃ s : S, ∃ i : Ns s, ι s i = j) (j : N) :
    0 < subdomainMultiplicity ι j := by
  classical
  rcases hcover j with ⟨s, i, hi⟩
  rw [subdomainMultiplicity_def]
  exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨i, hi⟩⟩⟩

/-- Canonical inverse-multiplicity partition-of-unity weight `d_s(i) = (m(ι_s(i)))⁻¹` in a field
`K`. -/
@[expose]
noncomputable def invMultiplicityWeight {K : Type*} [Field K] (ι : ∀ s, Ns s → N)
    (s : S) (i : Ns s) : K :=
  ((subdomainMultiplicity ι (ι s i) : K))⁻¹

/-- Definitional expansion of `Matrix.invMultiplicityWeight`. -/
theorem invMultiplicityWeight_def {K : Type*} [Field K] (ι : ∀ s, Ns s → N) (s : S) (i : Ns s) :
    (invMultiplicityWeight ι s i : K) = ((subdomainMultiplicity ι (ι s i) : K))⁻¹ := rfl

/-- Over a field of characteristic zero, the inverse-multiplicity weights form a discrete partition
of unity for any injective overlapping covering of `N`. -/
theorem isDiscretePartitionOfUnity_invMultiplicityWeight {K : Type*} [Field K] [CharZero K]
    [DecidableEq N] [∀ s, Fintype (Ns s)] [∀ s, DecidableEq (Ns s)] {ι : ∀ s, Ns s → N}
    (hinj : ∀ s, Function.Injective (ι s))
    (hcover : ∀ j : N, ∃ s : S, ∃ i : Ns s, ι s i = j) :
    IsDiscretePartitionOfUnity (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N K))
      (fun s ↦ Matrix.diagonal (invMultiplicityWeight ι s)) := by
  classical
  rw [isDiscretePartitionOfUnity_boolRestriction_iff]
  intro j
  have hinner : ∀ s : S,
      (∑ i ∈ Finset.univ.filter (fun i ↦ ι s i = j), (invMultiplicityWeight ι s i : K)) =
        if ∃ i : Ns s, ι s i = j then ((subdomainMultiplicity ι j : K))⁻¹ else 0 := by
    intro s
    by_cases hex : ∃ i : Ns s, ι s i = j
    · rcases hex with ⟨i₀, hi₀⟩
      simp only [show ∃ i : Ns s, ι s i = j from ⟨i₀, hi₀⟩, ↓reduceIte]
      rw [Finset.sum_eq_single i₀]
      · rw [invMultiplicityWeight_def, hi₀]
      · intro i hi hne
        have heq : ι s i = j := (Finset.mem_filter.mp hi).2
        exact absurd (hinj s (heq.trans hi₀.symm)) hne
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩) hnot
    · simp only [hex, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact absurd ⟨i, (Finset.mem_filter.mp hi).2⟩ hex
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : (Finset.univ.filter (fun s : S ↦ ∃ i : Ns s, ι s i = j)).card =
      subdomainMultiplicity ι j := by
    rw [subdomainMultiplicity_def]
    congr 1
    ext s
    simp
  rw [hcard_eq]
  have hpos : 0 < subdomainMultiplicity ι j := subdomainMultiplicity_pos_of_cover hcover j
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')

end Multiplicity

/-! ### 3. ORAS Preconditioner Definition and Exactness Theorems -/

section ORASPreconditioner

variable {S N R : Type*} [Fintype S] [CommRing R]
  {Ns : S → Type*} [∀ s, Fintype (Ns s)] [∀ s, DecidableEq (Ns s)]

/-- The **Optimized Restricted Additive Schwarz (ORAS) preconditioner inverse**
$M_{\mathrm{ORAS}}^{-1} = \sum_{s \in S} R_s^{\mathrm{T}} D_s A_s^{-1} R_s$, where `R_mat s` is the
restriction matrix from global unknowns `N` to subdomain unknowns `Ns s`, `D s` is the local
partition-of-unity weighting matrix (typically diagonal), and `A_loc s` is the local subdomain
matrix (e.g. with Robin or PML transmission conditions). -/
@[expose]
noncomputable def orasPrecondInv (R_mat : ∀ s, Matrix (Ns s) N R)
    (D : ∀ s, Matrix (Ns s) (Ns s) R)
    (A_loc : ∀ s, Matrix (Ns s) (Ns s) R) : Matrix N N R :=
  ∑ s : S, (R_mat s)ᵀ * D s * (A_loc s)⁻¹ * R_mat s

/-- Definitional expansion of `Matrix.orasPrecondInv`. -/
theorem orasPrecondInv_def (R_mat : ∀ s, Matrix (Ns s) N R) (D : ∀ s, Matrix (Ns s) (Ns s) R)
    (A_loc : ∀ s, Matrix (Ns s) (Ns s) R) :
    orasPrecondInv R_mat D A_loc = ∑ s : S, (R_mat s)ᵀ * D s * (A_loc s)⁻¹ * R_mat s := rfl

/-- Action of `orasPrecondInv` on a global vector `v : N → R`. -/
@[simp, grind =]
theorem orasPrecondInv_mulVec [Fintype N] (R_mat : ∀ s, Matrix (Ns s) N R)
    (D : ∀ s, Matrix (Ns s) (Ns s) R)
    (A_loc : ∀ s, Matrix (Ns s) (Ns s) R) (v : N → R) :
    orasPrecondInv R_mat D A_loc *ᵥ v =
      ∑ s : S, (R_mat s)ᵀ *ᵥ (D s *ᵥ ((A_loc s)⁻¹ *ᵥ (R_mat s *ᵥ v))) := by
  rw [orasPrecondInv_def, sum_mulVec]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- **Identity exactness**: if every local subdomain operator is the identity `1` and `{D s}` is a
discrete partition of unity, then `M_ORAS⁻¹ = 1`. -/
theorem orasPrecondInv_one [DecidableEq N] {R_mat : ∀ s, Matrix (Ns s) N R}
    {D : ∀ s, Matrix (Ns s) (Ns s) R} (hD : IsDiscretePartitionOfUnity R_mat D) :
    orasPrecondInv R_mat D (fun _ ↦ 1) = 1 := by
  rw [orasPrecondInv_def]
  simp only [inv_one, Matrix.mul_one]
  exact hD

/-- **Single-subdomain exactness**: for a single global subdomain (`Unique S`) with `R = 1`,
`D = 1`, and `A_loc = A`, the ORAS preconditioner equals `A⁻¹`. -/
theorem orasPrecondInv_unique [Fintype N] [DecidableEq N] [Unique S] (A : Matrix N N R) :
    orasPrecondInv (S := S) (Ns := fun _ ↦ N) (fun _ ↦ (1 : Matrix N N R))
        (fun _ ↦ (1 : Matrix N N R)) (fun _ ↦ A) = A⁻¹ := by
  simp [orasPrecondInv_def]

/-- **Single-subdomain right-inverse exactness**: for a single global subdomain (`Unique S`) with
`R = 1`, `D = 1`, and an invertible `A_loc = A`, we have `A * M_ORAS⁻¹ = 1`. -/
theorem mul_orasPrecondInv_unique [Fintype N] [DecidableEq N] [Unique S] {A : Matrix N N R}
    (hA : IsUnit A) :
    A * orasPrecondInv (S := S) (Ns := fun _ ↦ N) (fun _ ↦ (1 : Matrix N N R))
        (fun _ ↦ (1 : Matrix N N R)) (fun _ ↦ A) = 1 := by
  rw [orasPrecondInv_unique]
  exact Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)

/-- **Diagonal / decoupled exactness**: for an invertible diagonal global operator `A = diagonal a`
and exact local restrictions `A_s = R_s A R_sᵀ` along injective Boolean restrictions with a discrete
partition of unity, `M_ORAS⁻¹ = A⁻¹`. -/
theorem orasPrecondInv_diagonal [Fintype N] [DecidableEq N] {ι : ∀ s, Ns s → N}
    (hinj : ∀ s, Function.Injective (ι s)) {d : ∀ s, Ns s → R}
    (hD : IsDiscretePartitionOfUnity
      (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R))
      (fun s ↦ Matrix.diagonal (d s)))
    {a : N → R} (ha : ∀ j, IsUnit (a j)) :
    orasPrecondInv (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R))
        (fun s ↦ Matrix.diagonal (d s))
        (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R) * Matrix.diagonal a *
          (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ) =
      (Matrix.diagonal a)⁻¹ := by
  have hpu := (isDiscretePartitionOfUnity_boolRestriction_iff ι d).mp hD
  let aInv : N → R := fun j ↦ ↑(ha j).unit⁻¹
  have ha_mul : ∀ j, a j * aInv j = 1 := fun j ↦ (ha j).mul_val_inv
  have hAinv : (Matrix.diagonal a)⁻¹ = Matrix.diagonal aInv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext j₁ j₂
    by_cases h : j₁ = j₂
    · subst h; simpa [diagonal_apply, Matrix.one_apply] using ha_mul j₁
    · simp [h]
  have hloc : ∀ s : S,
      ((boolRestriction (ι s) : Matrix (Ns s) N R) * Matrix.diagonal a *
        (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ)⁻¹ =
        Matrix.diagonal (fun i ↦ aInv (ι s i)) := by
    intro s
    rw [boolRestriction_mul_diagonal_mul_transpose (hinj s) a]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i₁ i₂
    by_cases h : i₁ = i₂
    · subst h; simpa [diagonal_apply, Matrix.one_apply] using ha_mul (ι s i₁)
    · simp [h]
  rw [orasPrecondInv_def, hAinv]
  have hterm : ∀ s : S,
      (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ * Matrix.diagonal (d s) *
          ((boolRestriction (ι s) : Matrix (Ns s) N R) * Matrix.diagonal a *
            (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ)⁻¹ *
          (boolRestriction (ι s) : Matrix (Ns s) N R) =
        Matrix.diagonal (fun j ↦
          ∑ i ∈ Finset.univ.filter (fun i ↦ ι s i = j), d s i * aInv j) := by
    intro s
    rw [hloc s, Matrix.mul_assoc ((boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ),
      Matrix.diagonal_mul_diagonal, boolRestriction_transpose_mul_diagonal_mul (ι s)]
    congr 1
    funext j
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hterm]
  ext j₁ j₂
  simp only [Matrix.sum_apply, diagonal_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte]
    have hfac :
        (∑ s : S, ∑ i ∈ Finset.univ.filter (fun i ↦ ι s i = j₁), d s i * aInv j₁) =
          (∑ s : S, ∑ i ∈ Finset.univ.filter (fun i ↦ ι s i = j₁), d s i) * aInv j₁ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul ..).symm
    rw [hfac, hpu j₁, one_mul]
  · simp [hj]

/-- **Right-preconditioned diagonal identity**: under the hypotheses of `orasPrecondInv_diagonal`,
`diagonal a * M_ORAS⁻¹ = 1`. -/
theorem mul_orasPrecondInv_diagonal [Fintype N] [DecidableEq N] {ι : ∀ s, Ns s → N}
    (hinj : ∀ s, Function.Injective (ι s)) {d : ∀ s, Ns s → R}
    (hD : IsDiscretePartitionOfUnity
      (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R))
      (fun s ↦ Matrix.diagonal (d s)))
    {a : N → R} (ha : ∀ j, IsUnit (a j)) :
    Matrix.diagonal a *
        orasPrecondInv (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R))
          (fun s ↦ Matrix.diagonal (d s))
          (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R) * Matrix.diagonal a *
            (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ) = 1 := by
  rw [orasPrecondInv_diagonal hinj hD ha]
  refine Matrix.mul_nonsing_inv (Matrix.diagonal a) ?_
  rw [Matrix.det_diagonal]
  exact isUnit_iff_exists_inv.mpr ⟨∏ j : N, (↑(ha j).unit⁻¹ : R), by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ (ha j).mul_val_inv⟩

/-- **Non-overlapping block-diagonal exactness (right)**: if subdomains partition `N` pairwise
disjointly with injective inclusions `ι s`, `D s = 1`, `A` has zero cross-subdomain coupling, and
every local block `A_s = R_s A R_sᵀ` is invertible, then `A * M_ORAS⁻¹ = 1`. -/
theorem mul_orasPrecondInv_of_pairwiseDisjoint [Fintype N] [DecidableEq N] {ι : ∀ s, Ns s → N}
    (hinj : ∀ s, Function.Injective (ι s))
    (hdisj : ∀ s t, s ≠ t → ∀ (i : Ns s) (k : Ns t), ι s i ≠ ι t k)
    (hcover : ∀ j : N, ∃ s : S, ∃ i : Ns s, ι s i = j)
    {A : Matrix N N R}
    (hdecoupled : ∀ s t, s ≠ t → ∀ (i : Ns s) (k : Ns t), A (ι s i) (ι t k) = 0)
    (hloc_unit : ∀ s, IsUnit
      ((boolRestriction (ι s) : Matrix (Ns s) N R) * A *
        (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ)) :
    A * orasPrecondInv (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R))
        (fun _ ↦ 1)
        (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R) * A *
          (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ) = 1 := by
  classical
  let Rm : ∀ s, Matrix (Ns s) N R := fun s ↦ boolRestriction (ι s)
  let Aloc : ∀ s, Matrix (Ns s) (Ns s) R := fun s ↦ Rm s * A * (Rm s)ᵀ
  have hsum_proj : ∑ s : S, (Rm s)ᵀ * Rm s = 1 := by
    have hpu : IsDiscretePartitionOfUnity Rm (fun _ ↦ (1 : Matrix _ _ R)) := by
      have hdiag : (fun s ↦ (1 : Matrix (Ns s) (Ns s) R)) =
          (fun s ↦ Matrix.diagonal (fun _ : Ns s ↦ (1 : R))) := by
        funext s; simp
      rw [hdiag, isDiscretePartitionOfUnity_boolRestriction_iff]
      intro j
      rcases hcover j with ⟨s₀, i₀, hi₀⟩
      rw [Finset.sum_eq_single s₀]
      · rw [Finset.sum_eq_single i₀]
        · intro i hi hne
          exact absurd (hinj s₀ ((Finset.mem_filter.mp hi).2.trans hi₀.symm)) hne
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩) hnot
      · intro s _ hne
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        exact absurd ((Finset.mem_filter.mp hi).2.trans hi₀.symm) (hdisj s s₀ hne i i₀)
      · intro hnot
        exact absurd (Finset.mem_univ s₀) hnot
    simpa [isDiscretePartitionOfUnity_def] using hpu
  have hcross : ∀ s t, s ≠ t → Rm t * A * (Rm s)ᵀ = 0 := by
    intro s t hst
    ext k i
    change ((Rm t * A) * (Rm s)ᵀ) k i = 0
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (ι s i)]
    · rw [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single (ι t k)]
      · simp only [Rm, boolRestriction_apply, ↓reduceIte, one_mul, mul_one]
        exact hdecoupled t s (Ne.symm hst) k i
      · intro j _ hj; simp [Rm, boolRestriction_apply, Ne.symm hj]
      · intro hnot; exact absurd (Finset.mem_univ (ι t k)) hnot
    · intro j _ hj; simp [Rm, Matrix.transpose_apply, boolRestriction_apply, Ne.symm hj]
    · intro hnot; exact absurd (Finset.mem_univ (ι s i)) hnot
  have hAR : ∀ s : S, A * (Rm s)ᵀ = (Rm s)ᵀ * Aloc s := by
    intro s
    calc
      A * (Rm s)ᵀ = (1 : Matrix N N R) * A * (Rm s)ᵀ := by simp
      _ = (∑ t : S, (Rm t)ᵀ * Rm t) * A * (Rm s)ᵀ := by rw [← hsum_proj]
      _ = ∑ t : S, (Rm t)ᵀ * (Rm t * A * (Rm s)ᵀ) := by
          rw [Matrix.sum_mul, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [Matrix.mul_assoc]
      _ = (Rm s)ᵀ * Aloc s := by
          rw [Finset.sum_eq_single s]
          · intro t _ hts
            rw [hcross s t (Ne.symm hts), Matrix.mul_zero]
          · intro hnot
            exact absurd (Finset.mem_univ s) hnot
  change A * orasPrecondInv Rm (fun _ ↦ 1) Aloc = 1
  rw [orasPrecondInv_def, Matrix.mul_sum]
  calc
    ∑ s : S, A * ((Rm s)ᵀ * (1 : Matrix (Ns s) (Ns s) R) * (Aloc s)⁻¹ * Rm s)
        = ∑ s : S, (A * (Rm s)ᵀ) * (Aloc s)⁻¹ * Rm s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = ∑ s : S, (Rm s)ᵀ * (Aloc s * (Aloc s)⁻¹) * Rm s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hAR s]
          simp only [Matrix.mul_assoc]
    _ = ∑ s : S, (Rm s)ᵀ * Rm s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hdet : IsUnit (Aloc s).det := (Aloc s).isUnit_iff_isUnit_det.mp (hloc_unit s)
          rw [Matrix.mul_nonsing_inv (Aloc s) hdet, Matrix.mul_one]
    _ = 1 := hsum_proj

/-- **Non-overlapping block-diagonal exactness (left)**: under the same hypotheses as
`mul_orasPrecondInv_of_pairwiseDisjoint`, `M_ORAS⁻¹ * A = 1`. -/
theorem orasPrecondInv_mul_of_pairwiseDisjoint [Fintype N] [DecidableEq N] {ι : ∀ s, Ns s → N}
    (hinj : ∀ s, Function.Injective (ι s))
    (hdisj : ∀ s t, s ≠ t → ∀ (i : Ns s) (k : Ns t), ι s i ≠ ι t k)
    (hcover : ∀ j : N, ∃ s : S, ∃ i : Ns s, ι s i = j)
    {A : Matrix N N R}
    (hdecoupled : ∀ s t, s ≠ t → ∀ (i : Ns s) (k : Ns t), A (ι s i) (ι t k) = 0)
    (hloc_unit : ∀ s, IsUnit
      ((boolRestriction (ι s) : Matrix (Ns s) N R) * A *
        (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ)) :
    orasPrecondInv (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R))
        (fun _ ↦ 1)
        (fun s ↦ (boolRestriction (ι s) : Matrix (Ns s) N R) * A *
          (boolRestriction (ι s) : Matrix (Ns s) N R)ᵀ) * A = 1 :=
  mul_eq_one_comm.mp
    (mul_orasPrecondInv_of_pairwiseDisjoint hinj hdisj hcover hdecoupled hloc_unit)

end ORASPreconditioner

/-! ### 4. Right Preconditioning and GMRES Residual Invariance -/

section RightPrecondGMRES

variable {N 𝕜 : Type*} [Fintype N] [RCLike 𝕜]

/-- Algebraic solution equivalence for a general right preconditioner operator `P` (such as
`P = M_ORAS⁻¹`): `(A * P) *ᵥ y = f ↔ A *ᵥ (P *ᵥ y) = f`. -/
theorem rightPrecondOp_mulVec_eq_iff (A P : Matrix N N 𝕜) (f y : N → 𝕜) :
    (A * P) *ᵥ y = f ↔ A *ᵥ (P *ᵥ y) = f := by
  rw [mulVec_mulVec]

/-- Exact Euclidean residual identity for a general right preconditioner operator `P` (without
requiring `P` to be represented as `M⁻¹`): `(A * P).linearResidual f y = A.linearResidual f (P y)`.
-/
theorem linearResidual_rightPrecondOp [DecidableEq N] (A P : Matrix N N 𝕜)
    (f y : EuclideanSpace 𝕜 N) :
    (A * P).linearResidual f y = A.linearResidual f (P.toEuclideanLin y) := by
  rw [linearResidual_def, linearResidual_def]
  congr 1
  exact WithLp.ofLp_injective 2 (by
    change (A * P) *ᵥ y.ofLp = A *ᵥ (P *ᵥ y.ofLp)
    rw [mulVec_mulVec])

/-- Exact Euclidean residual norm invariance for a general right preconditioner operator `P`:
the residual minimized by right-preconditioned GMRES equals the true unpreconditioned residual
`‖f - A u‖₂` at `u = P y`, independent of `P`. -/
theorem norm_linearResidual_rightPrecondOp [DecidableEq N] (A P : Matrix N N 𝕜)
    (f y : EuclideanSpace 𝕜 N) :
    ‖(A * P).linearResidual f y‖ = ‖A.linearResidual f (P.toEuclideanLin y)‖ := by
  rw [linearResidual_rightPrecondOp]

/-- **Right-preconditioned GMRES true-residual optimality**: when `A * P` is invertible, the `k`-th
GMRES iterate `y_k = (A * P).gmresIterate f y₀ k` produces `u_k = P y_k` minimizing the true
unpreconditioned residual `‖f - A u‖₂` over all `y ∈ y₀ + K_k(A P, f - A (P y₀))`. -/
theorem isLeast_norm_linearResidual_rightPrecondOp_gmresIterate [DecidableEq N]
    {A P : Matrix N N 𝕜} (hAP : IsUnit (A * P)) (f y₀ : EuclideanSpace 𝕜 N) (k : ℕ) :
    let r₀ := f - A.toEuclideanLin (P.toEuclideanLin y₀)
    IsLeast {t : ℝ | ∃ y : EuclideanSpace 𝕜 N,
      y - y₀ ∈ Module.End.krylovSubspace (A * P).toEuclideanLin r₀ k ∧
      t = ‖A.linearResidual f (P.toEuclideanLin y)‖}
      ‖A.linearResidual f (P.toEuclideanLin ((A * P).gmresIterate f y₀ k))‖ := by
  have hmul : ∀ v : EuclideanSpace 𝕜 N, (A * P).toEuclideanLin v =
      A.toEuclideanLin (P.toEuclideanLin v) := fun v ↦
    WithLp.ofLp_injective 2 (by
      change (A * P) *ᵥ v.ofLp = A *ᵥ (P *ᵥ v.ofLp)
      rw [mulVec_mulVec])
  have hleast := isLeast_norm_sub_gmresIterate hAP f y₀ k
  have hres : ∀ v : EuclideanSpace 𝕜 N,
      ‖A.linearResidual f (P.toEuclideanLin v)‖ = ‖f - (A * P).toEuclideanLin v‖ := fun v ↦ by
    rw [linearResidual_def, hmul v]
  dsimp only at hleast ⊢
  rw [hres, ← hmul y₀]
  convert hleast using 1
  ext t
  simp only [Set.mem_ofPred_eq, hres]

/-- **One-step termination for an exact right preconditioner**: if `A * P = 1`, then right-
preconditioned GMRES reaches zero true residual in at most `1` iteration. -/
theorem norm_linearResidual_rightPrecondOp_gmresIterate_one_eq_zero [DecidableEq N]
    {A P : Matrix N N 𝕜} (hAP : A * P = 1) (f y₀ : EuclideanSpace 𝕜 N) :
    ‖A.linearResidual f (P.toEuclideanLin ((A * P).gmresIterate f y₀ 1))‖ = 0 := by
  have hunit : IsUnit (A * P) := by rw [hAP]; exact isUnit_one
  have hleast := isLeast_norm_linearResidual_rightPrecondOp_gmresIterate hunit f y₀ 1
  have hle : ‖A.linearResidual f (P.toEuclideanLin ((A * P).gmresIterate f y₀ 1))‖ ≤
      ‖A.linearResidual f (P.toEuclideanLin f)‖ := by
    apply hleast.2
    refine ⟨f, ?_, rfl⟩
    have hr0 : f - A.toEuclideanLin (P.toEuclideanLin y₀) = f - y₀ := by
      have hmul : A.toEuclideanLin (P.toEuclideanLin y₀) = (A * P).toEuclideanLin y₀ :=
        WithLp.ofLp_injective 2 (by
          change A *ᵥ (P *ᵥ y₀.ofLp) = (A * P) *ᵥ y₀.ofLp
          rw [mulVec_mulVec])
      rw [hmul, hAP]
      congr 1
      exact WithLp.ofLp_injective 2 (one_mulVec y₀.ofLp)
    rw [hr0, Module.End.krylovSubspace_def]
    refine Submodule.subset_span ⟨0, by simp, ?_⟩
    simp
  have hzero : A.linearResidual f (P.toEuclideanLin f) = 0 := by
    rw [← linearResidual_rightPrecondOp, hAP, linearResidual_def]
    have h1 : (1 : Matrix N N 𝕜).toEuclideanLin f = f :=
      WithLp.ofLp_injective 2 (one_mulVec f.ofLp)
    rw [h1, sub_self]
  rw [hzero, norm_zero] at hle
  exact le_antisymm hle (norm_nonneg _)

end RightPrecondGMRES

/-! ### 5. Sharpness of the Partition-of-Unity Condition -/

section Sharpness

/-- **Sharpness of the discrete partition-of-unity condition**: on two identical overlapping
subdomains covering `Fin 2`, unscaled `D_s = 1` (standard additive Schwarz without partition of
unity) gives `M_AS⁻¹ = 2 • 1 ≠ 1` even for `A_s = 1`, whereas scaled `D_s = (1/2) • 1` gives
`M_ORAS⁻¹ = 1`. -/
theorem exists_unscaled_additiveSchwarz_ne_one_fin_two :
    let R_mat : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    orasPrecondInv R_mat (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ ↦ 1) ≠ 1 ∧
      orasPrecondInv R_mat (fun _ ↦ Matrix.diagonal (fun _ ↦ ((2 : ℂ)⁻¹))) (fun _ ↦ 1) = 1 := by
  dsimp only
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num [orasPrecondInv_def, Fin.sum_univ_two] at h00
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [orasPrecondInv_def, Fin.sum_univ_two, diagonal_apply]

end Sharpness

end Matrix
