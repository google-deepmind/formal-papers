module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Kasteleyn Dimer Signings and Boolean Crossing-Lift Matrices

This module develops Cohen--Dasbach--Russell Kasteleyn dimer signings converting matrix permanents
to determinants on relation-supported state matrices over canonical `Mathlib` `Matrix` carriers,
together with multilinear permanent, determinant, and scaled Kasteleyn row-summation identities
over boolean crossing-lift states.

## Main declarations

- `Matrix.permanent_eq_sum_perm_row`, `Matrix.det_eq_sum_perm_row`, `Matrix.hadamardKasteleyn`,
  `Matrix.IsSupportedOn`, `Matrix.IsKasteleynDimerSigning`, `Matrix.kasteleynHopfSign`,
  `Matrix.crossingLiftMatrix`, `Matrix.sum_permanent_crossingLiftMatrix`,
  `Matrix.sum_det_crossingLiftMatrix`,
  `Matrix.pow_mul_sum_permanent_crossingLiftMatrix_eq_mul_det`.

## References

* Alexander I. Bobenko, Nikolai Bobenko, *Dimers and M-Curves: Limit Shapes from Riemann
  Surfaces*, arXiv:2407.19462 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-- Row-indexed permutation expansion of `Matrix.permanent`: $\mathrm{perm}(A) = \sum_{\sigma \in
\mathfrak{S}_\iota} \prod_{i \in \iota} A_{i, \sigma(i)}$. -/
theorem permanent_eq_sum_perm_row {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) : A.permanent = ∑ σ : Equiv.Perm ι, ∏ i : ι, A i (σ i) := by
  rw [← A.permanent_transpose]; rfl

/-- Row-indexed Leibniz permutation expansion of `Matrix.det`: $\det(A) = \sum_{\sigma \in
\mathfrak{S}_\iota} \mathrm{sign}(\sigma) \prod_{i \in \iota} A_{i, \sigma(i)}$. -/
theorem det_eq_sum_perm_row {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    A.det = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : R) * ∏ i : ι, A i (σ i) := by
  rw [← A.det_transpose, Matrix.det_apply']; rfl

/-- Hadamard--Kasteleyn matrix $K_\Sigma(G) \in M_\iota(R)$ with entries $(K_\Sigma(G))_{i,j} =
\Sigma_{i,j} G_{i,j}$. -/
def hadamardKasteleyn {ι R : Type*} [Mul R] (S G : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ S i j * G i j

/-- Definitional unfolding of `Matrix.hadamardKasteleyn`. -/
theorem hadamardKasteleyn_def {ι R : Type*} [Mul R] (S G : Matrix ι ι R) :
    hadamardKasteleyn S G = Matrix.of fun i j ↦ S i j * G i j := rfl

/-- Entrywise evaluation of `Matrix.hadamardKasteleyn`. -/
@[simp, grind =] theorem hadamardKasteleyn_apply {ι R : Type*} [Mul R] (S G : Matrix ι ι R)
    (i j : ι) : hadamardKasteleyn S G i j = S i j * G i j := rfl

/-- Additivity of `Matrix.hadamardKasteleyn` in the state matrix $G$. -/
theorem hadamardKasteleyn_add {ι R : Type*} [NonUnitalNonAssocSemiring R]
    (S G₁ G₂ : Matrix ι ι R) :
    hadamardKasteleyn S (G₁ + G₂) = hadamardKasteleyn S G₁ + hadamardKasteleyn S G₂ := by
  ext i j; simp [mul_add]

/-- A square matrix $G \in M_\iota(R)$ is supported on $s \subseteq \iota \times \iota$ if $G_{i,j}
= 0$ whenever $(i, j) \notin s$. -/
def IsSupportedOn {ι R : Type*} [Zero R] (s : Set (ι × ι)) (G : Matrix ι ι R) : Prop :=
  ∀ i j : ι, (i, j) ∉ s → G i j = 0

/-- Definitional unfolding of `Matrix.IsSupportedOn`. -/
theorem isSupportedOn_def {ι R : Type*} [Zero R] (s : Set (ι × ι)) (G : Matrix ι ι R) :
    IsSupportedOn s G = ∀ i j : ι, (i, j) ∉ s → G i j = 0 := rfl

/-- Characterization of `Matrix.IsSupportedOn` by off-relation vanishing. -/
@[simp, grind =] theorem isSupportedOn_iff {ι R : Type*} [Zero R] {s : Set (ι × ι)}
    {G : Matrix ι ι R} : IsSupportedOn s G ↔ ∀ i j : ι, (i, j) ∉ s → G i j = 0 := Iff.rfl

/-- Sum of two matrices supported on $s$ is supported on $s$. -/
theorem IsSupportedOn.add {ι R : Type*} [AddZeroClass R] {s : Set (ι × ι)}
    {G₁ G₂ : Matrix ι ι R} (h₁ : IsSupportedOn s G₁) (h₂ : IsSupportedOn s G₂) :
    IsSupportedOn s (G₁ + G₂) := fun i j hij ↦ by simp [h₁ i j hij, h₂ i j hij]

/-- Positive and negative witnesses for `Matrix.IsSupportedOn` on `Fin 2` over $\mathbb{Z}$. -/
theorem exists_fin2_isSupportedOn_and_not :
    let s : Set (Fin 2 × Fin 2) := {p | p.1 ≤ p.2}
    (∃ G : Matrix (Fin 2) (Fin 2) ℤ, G ≠ 0 ∧ IsSupportedOn s G) ∧
      ∃ G : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsSupportedOn s G :=
  ⟨⟨1, one_ne_zero, fun _ _ hij ↦ Matrix.one_apply_ne fun heq ↦ hij (by simp [heq])⟩,
    ⟨Matrix.of fun _ _ ↦ 1, fun h ↦ one_ne_zero (h 1 0 (by simp))⟩⟩

/-- A pair $(S, \varepsilon) \in M_\iota(R) \times R$ is a Kasteleyn dimer signing on $s \subseteq
\iota \times \iota$ if $\varepsilon^2 = 1$ and $\mathrm{sign}(\sigma) \prod_{i \in \iota} S_{i,
\sigma(i)} = \varepsilon$ for every permutation $\sigma \in \mathfrak{S}_\iota$ satisfying $(i,
\sigma(i)) \in s$ for all $i$. -/
def IsKasteleynDimerSigning {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (s : Set (ι × ι)) (S : Matrix ι ι R) (ε : R) : Prop :=
  ε ^ 2 = 1 ∧ ∀ σ : Equiv.Perm ι, (∀ i : ι, (i, σ i) ∈ s) →
    (Equiv.Perm.sign σ : R) * (∏ i : ι, S i (σ i)) = ε

/-- Definitional unfolding of `Matrix.IsKasteleynDimerSigning`. -/
theorem isKasteleynDimerSigning_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (s : Set (ι × ι)) (S : Matrix ι ι R) (ε : R) :
    IsKasteleynDimerSigning s S ε = (ε ^ 2 = 1 ∧ ∀ σ : Equiv.Perm ι, (∀ i : ι, (i, σ i) ∈ s) →
      (Equiv.Perm.sign σ : R) * (∏ i : ι, S i (σ i)) = ε) := rfl

/-- Characterization of `Matrix.IsKasteleynDimerSigning` by $\varepsilon^2 = 1$ and uniform signed
permutation products on $s$. -/
@[simp, grind =] theorem isKasteleynDimerSigning_iff {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {s : Set (ι × ι)} {S : Matrix ι ι R} {ε : R} :
    IsKasteleynDimerSigning s S ε ↔ ε ^ 2 = 1 ∧ ∀ σ : Equiv.Perm ι, (∀ i : ι, (i, σ i) ∈ s) →
      (Equiv.Perm.sign σ : R) * (∏ i : ι, S i (σ i)) = ε := Iff.rfl

/-- Restricting to a subset $s \subseteq t$ preserves `Matrix.IsKasteleynDimerSigning`. -/
theorem IsKasteleynDimerSigning.anti_mono {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {s t : Set (ι × ι)} (hst : s ⊆ t) {S : Matrix ι ι R} {ε : R}
    (h : IsKasteleynDimerSigning t S ε) : IsKasteleynDimerSigning s S ε :=
  ⟨h.1, fun σ hσ ↦ h.2 σ fun i ↦ hst (hσ i)⟩

/-- Canonical $2 \times 2$ Kasteleyn sign matrix $\begin{psmallmatrix} 1 & -1 \\ 1 & 1
\end{psmallmatrix}$ over $\mathbb{Z}$. -/
def kasteleynHopfSign : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else 1

/-- Entrywise evaluation of `Matrix.kasteleynHopfSign`. -/
@[simp, grind =] theorem kasteleynHopfSign_apply (i j : Fin 2) :
    kasteleynHopfSign i j = if i = 0 ∧ j = 1 then -1 else 1 := rfl

/-- Positive witness on `Fin 2`: `(kasteleynHopfSign, 1)` is a Kasteleyn dimer signing on
`Set.univ`. -/
theorem isKasteleynDimerSigning_kasteleynHopfSign :
    IsKasteleynDimerSigning Set.univ kasteleynHopfSign (1 : ℤ) := ⟨one_pow 2, by decide⟩

/-- Negative witness on `Fin 2`: the all-ones $2 \times 2$ integer matrix is not a Kasteleyn dimer
signing on `Set.univ` for any $\varepsilon \in \mathbb{Z}$. -/
theorem not_isKasteleynDimerSigning_allOnes_fin2 (ε : ℤ) :
    ¬ IsKasteleynDimerSigning Set.univ (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℤ)) ε := by
  rintro ⟨-, hσ⟩
  have hid := hσ 1 (fun _ ↦ Set.mem_univ _)
  have hsw := hσ (Equiv.swap 0 1) (fun _ ↦ Set.mem_univ _)
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, Matrix.of_apply,
    Finset.prod_const_one, mul_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    Units.val_neg, Int.cast_neg] at hid hsw
  omega

section PermDet
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

/-- Termwise Kasteleyn sign identity for any permutation $\sigma \in \mathfrak{S}_\iota$. -/
theorem IsKasteleynDimerSigning.sign_mul_prod_hadamardKasteleyn [CommRing R] {s : Set (ι × ι)}
    {S G : Matrix ι ι R} {ε : R} (hS : IsKasteleynDimerSigning s S ε) (hG : IsSupportedOn s G)
    (σ : Equiv.Perm ι) :
    (Equiv.Perm.sign σ : R) * (∏ i : ι, hadamardKasteleyn S G i (σ i)) =
      ε * (∏ i : ι, G i (σ i)) := by
  simp only [hadamardKasteleyn_apply, Finset.prod_mul_distrib, ← mul_assoc]
  by_cases hσ : ∀ i : ι, (i, σ i) ∈ s
  · rw [hS.2 σ hσ]
  · push Not at hσ; obtain ⟨i₀, hi₀⟩ := hσ
    have hG0 : (∏ i : ι, G i (σ i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (hG i₀ (σ i₀) hi₀)
    rw [hG0, mul_zero, mul_zero]

/-- Cohen--Dasbach--Russell permanent-to-determinant identity: $\det(K_\Sigma(G)) = \varepsilon
\cdot \mathrm{perm}(G)$. -/
theorem IsKasteleynDimerSigning.det_hadamardKasteleyn [CommRing R] {s : Set (ι × ι)}
    {S G : Matrix ι ι R} {ε : R} (hS : IsKasteleynDimerSigning s S ε) (hG : IsSupportedOn s G) :
    (hadamardKasteleyn S G).det = ε * G.permanent := by
  rw [det_eq_sum_perm_row, permanent_eq_sum_perm_row, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ hS.sign_mul_prod_hadamardKasteleyn hG σ

/-- Inverse Cohen--Dasbach--Russell identity: $\mathrm{perm}(G) = \varepsilon \cdot
\det(K_\Sigma(G))$. -/
theorem IsKasteleynDimerSigning.permanent_eq_mul_det_hadamardKasteleyn [CommRing R]
    {s : Set (ι × ι)} {S G : Matrix ι ι R} {ε : R} (hS : IsKasteleynDimerSigning s S ε)
    (hG : IsSupportedOn s G) : G.permanent = ε * (hadamardKasteleyn S G).det := by
  rw [hS.det_hadamardKasteleyn hG, ← mul_assoc, ← sq, hS.1, one_mul]
end PermDet

/-- Boolean crossing-lift matrix $M_\epsilon \in M_\iota(R)$ with $i$-th row from $M^+$ when
$\epsilon(i) = \mathrm{true}$ and from $M^-$ when $\epsilon(i) = \mathrm{false}$. -/
def crossingLiftMatrix {ι R : Type*} (Mpos Mneg : Matrix ι ι R) (ϵ : ι → Bool) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if ϵ i then Mpos i j else Mneg i j

/-- Definitional unfolding of `Matrix.crossingLiftMatrix`. -/
theorem crossingLiftMatrix_def {ι R : Type*} (Mpos Mneg : Matrix ι ι R) (ϵ : ι → Bool) :
    crossingLiftMatrix Mpos Mneg ϵ = Matrix.of fun i j ↦ if ϵ i then Mpos i j else Mneg i j := rfl

/-- Entrywise evaluation of `Matrix.crossingLiftMatrix`. -/
@[simp, grind =] theorem crossingLiftMatrix_apply {ι R : Type*} (Mpos Mneg : Matrix ι ι R)
    (ϵ : ι → Bool) (i j : ι) :
    crossingLiftMatrix Mpos Mneg ϵ i j = if ϵ i then Mpos i j else Mneg i j := rfl

private lemma sum_prod_bool_ite {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (f g : ι → R) :
    (∑ ϵ : ι → Bool, ∏ i : ι, if ϵ i then f i else g i) = ∏ i : ι, (f i + g i) := by
  simpa [Fintype.sum_bool] using
    (Fintype.prod_sum fun i (b : Bool) ↦ if b then f i else g i).symm

/-- Multilinear permanent row-summation over all $2^{|\iota|}$ boolean states: $\sum_{\epsilon :
\iota \to \mathrm{Bool}} \mathrm{perm}(M_\epsilon) = \mathrm{perm}(M^+ + M^-)$. -/
theorem sum_permanent_crossingLiftMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (Mpos Mneg : Matrix ι ι R) :
    ∑ ϵ : ι → Bool, (crossingLiftMatrix Mpos Mneg ϵ).permanent = (Mpos + Mneg).permanent := by
  simp_rw [permanent_eq_sum_perm_row, crossingLiftMatrix_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simpa [Matrix.add_apply] using sum_prod_bool_ite (fun i ↦ Mpos i (σ i)) (fun i ↦ Mneg i (σ i))

/-- Multilinear determinant row-summation over all $2^{|\iota|}$ boolean states: $\sum_{\epsilon :
\iota \to \mathrm{Bool}} \det(M_\epsilon) = \det(M^+ + M^-)$. -/
theorem sum_det_crossingLiftMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (Mpos Mneg : Matrix ι ι R) :
    ∑ ϵ : ι → Bool, (crossingLiftMatrix Mpos Mneg ϵ).det = (Mpos + Mneg).det := by
  simp_rw [det_eq_sum_perm_row, crossingLiftMatrix_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  simpa [Matrix.add_apply] using sum_prod_bool_ite (fun i ↦ Mpos i (σ i)) (fun i ↦ Mneg i (σ i))

/-- Scaled Kasteleyn row-average permanent-to-determinant identity: $c^{|\iota|} \sum_{\epsilon}
\mathrm{perm}(G_\epsilon) = \varepsilon \cdot \det(c \cdot (K_\Sigma(G^+) + K_\Sigma(G^-)))$. -/
theorem pow_mul_sum_permanent_crossingLiftMatrix_eq_mul_det {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] {s : Set (ι × ι)} {S Gpos Gneg : Matrix ι ι R} {ε : R}
    (hS : IsKasteleynDimerSigning s S ε) (hpos : IsSupportedOn s Gpos)
    (hneg : IsSupportedOn s Gneg) (c : R) :
    c ^ Fintype.card ι * ∑ ϵ : ι → Bool, (crossingLiftMatrix Gpos Gneg ϵ).permanent =
      ε * (c • (hadamardKasteleyn S Gpos + hadamardKasteleyn S Gneg)).det := by
  rw [sum_permanent_crossingLiftMatrix,
    hS.permanent_eq_mul_det_hadamardKasteleyn (hpos.add hneg),
    hadamardKasteleyn_add, Matrix.det_smul]; ring

end Matrix

end
