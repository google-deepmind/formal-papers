module

public import PaperLib.Algebra.QuantumGroup.XXXSpinChain
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Data.Finset.NoncommProd

/-!
# XXX Algebraic Bethe Ansatz: Lax Matrices, RTT Relation, and Bethe Equations

Quantum inverse scattering method and algebraic Bethe ansatz (ABA) for the inhomogeneous rational
isotropic spin-$1/2$ Heisenberg (XXX) chain on `QuantumInformation.QubitSpace N`: Lax/monodromy
operators (`laxPolyMatrix`, `laxMatrix`, `monodromyMatrix`, `abaA`..`abaD`, `transferOp`),
$4 \times 4$ $R$-matrix and RTT relations (`auxSwap`, `auxRPoly`, `auxRMatrix`, `kronLeft`,
`kronRight`, `rtt_lax*`, `rtt_monodromy*`), ABA commutation relations (`abaB_comm`,
`aba{A,D,C}_mul_abaB`), vacuum action and decay (`refVacuum`, `aba*_apply_refVacuum`,
`exists_norm_abaB_le`), and on-shell Bethe ansatz (`abaBProd`,
`transferOp_apply_betheVector_of_betheEq`, `betheVector_singlet_fin_two`).

## Formalization notes

None.

## References

* Parameshwar R. Pasnoori, *Quantum Knizhnik-Zamolodchikov Equations and Integrability of
  Quantum Field Theories with Time-dependent Interaction Strength*, arXiv:2510.14764 (2025)
  (source licensed under CC BY 4.0).
-/

public section
namespace XXXSpinChain
open QuantumInformation
open scoped BigOperators Kronecker Topology

section LaxAndMonodromy

/-- Polynomial rational XXX Lax matrix
$\widetilde{L}_k(w, u, c) \in \mathrm{Mat}_2(\mathrm{End}_{\mathbb{C}}(\mathcal{H}_N))$. -/
noncomputable def laxPolyMatrix {N : ℕ} (w u c : ℂ) (k : Fin N) :
    Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N)) := Matrix.of fun
  | 0, 0 => (w - u) • 1 - c • spinProjUpOp k | 0, 1 => (-c) • spinLoweringOp k
  | 1, 0 => (-c) • spinRaisingOp k | 1, 1 => (w - u) • 1 - c • spinProjDownOp k

lemma laxPolyMatrix_def {N : ℕ} (w u c : ℂ) (k : Fin N) : laxPolyMatrix w u c k = Matrix.of fun
    | 0, 0 => (w - u) • 1 - c • spinProjUpOp k | 0, 1 => (-c) • spinLoweringOp k
    | 1, 0 => (-c) • spinRaisingOp k | 1, 1 => (w - u) • 1 - c • spinProjDownOp k := by rfl

@[simp, grind =] lemma laxPolyMatrix_apply_zero_zero {N : ℕ} (w u c : ℂ) (k : Fin N) :
    laxPolyMatrix w u c k 0 0 = (w - u) • 1 - c • spinProjUpOp k := by rfl

@[simp, grind =] lemma laxPolyMatrix_apply_zero_one {N : ℕ} (w u c : ℂ) (k : Fin N) :
    laxPolyMatrix w u c k 0 1 = (-c) • spinLoweringOp k := by rfl

@[simp, grind =] lemma laxPolyMatrix_apply_one_zero {N : ℕ} (w u c : ℂ) (k : Fin N) :
    laxPolyMatrix w u c k 1 0 = (-c) • spinRaisingOp k := by rfl

@[simp, grind =] lemma laxPolyMatrix_apply_one_one {N : ℕ} (w u c : ℂ) (k : Fin N) :
    laxPolyMatrix w u c k 1 1 = (w - u) • 1 - c • spinProjDownOp k := by rfl

/-- Normalized rational XXX Lax matrix
$L_k(w, u, c) = (w - u - c)^{-1} \widetilde{L}_k(w, u, c)$. -/
noncomputable def laxMatrix {N : ℕ} (w u c : ℂ) (k : Fin N) :
    Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N)) := (w - u - c)⁻¹ • laxPolyMatrix w u c k

lemma laxMatrix_def {N : ℕ} (w u c : ℂ) (k : Fin N) :
    laxMatrix w u c k = (w - u - c)⁻¹ • laxPolyMatrix w u c k := by rfl

@[simp, grind =] lemma laxMatrix_apply {N : ℕ} (w u c : ℂ) (k : Fin N) (i j : Fin 2) :
    laxMatrix w u c k i j = (w - u - c)⁻¹ • laxPolyMatrix w u c k i j := by rfl

private lemma laxPoly_comm_site {N : ℕ} (w u c : ℂ) (j : Fin N) (a b : Fin 2)
    {T : Module.End ℂ (QubitSpace N)} (h1 : Commute (spinProjUpOp j) T)
    (h2 : Commute (spinProjDownOp j) T) (h3 : Commute (spinLoweringOp j) T)
    (h4 : Commute (spinRaisingOp j) T) : Commute (laxPolyMatrix w u c j a b) T := by
  fin_cases a <;> fin_cases b <;>
    [exact ((Commute.one_left T).smul_left (w - u)).sub_left (h1.smul_left c);
     exact h3.smul_left (-c); exact h4.smul_left (-c);
     exact ((Commute.one_left T).smul_left (w - u)).sub_left (h2.smul_left c)]

/-- Entries of `laxPolyMatrix` at distinct sites `j ≠ k` commute. -/
theorem laxPolyMatrix_entry_comm_of_ne {N : ℕ} (w₁ w₂ u₁ u₂ c₁ c₂ : ℂ) {j k : Fin N}
    (hjk : j ≠ k) (a₁ b₁ a₂ b₂ : Fin 2) :
    laxPolyMatrix w₁ u₁ c₁ j a₁ b₁ * laxPolyMatrix w₂ u₂ c₂ k a₂ b₂ =
      laxPolyMatrix w₂ u₂ c₂ k a₂ b₂ * laxPolyMatrix w₁ u₁ c₁ j a₁ b₁ :=
  laxPoly_comm_site w₁ u₁ c₁ j a₁ b₁
    (laxPoly_comm_site w₂ u₂ c₂ k a₂ b₂ (spinProjUpOp_comm k j)
      (spinProjUpOp_spinProjDownOp_comm j k).symm (spinLoweringOp_spinProjUpOp_comm_of_ne hjk.symm)
      (spinRaisingOp_spinProjUpOp_comm_of_ne hjk.symm)).symm
    (laxPoly_comm_site w₂ u₂ c₂ k a₂ b₂ (spinProjUpOp_spinProjDownOp_comm k j)
      (spinProjDownOp_comm k j) (spinLoweringOp_spinProjDownOp_comm_of_ne hjk.symm)
      (spinRaisingOp_spinProjDownOp_comm_of_ne hjk.symm)).symm
    (laxPoly_comm_site w₂ u₂ c₂ k a₂ b₂ (spinLoweringOp_spinProjUpOp_comm_of_ne hjk).symm
      (spinLoweringOp_spinProjDownOp_comm_of_ne hjk).symm (spinLoweringOp_comm_of_ne hjk).symm
      (spinLoweringOp_spinRaisingOp_comm_of_ne hjk).symm).symm
    (laxPoly_comm_site w₂ u₂ c₂ k a₂ b₂ (spinRaisingOp_spinProjUpOp_comm_of_ne hjk).symm
      (spinRaisingOp_spinProjDownOp_comm_of_ne hjk).symm
      (spinLoweringOp_spinRaisingOp_comm_of_ne hjk.symm) (spinRaisingOp_comm_of_ne hjk).symm).symm

/-- Entries of `laxMatrix` at distinct sites `j ≠ k` commute. -/
theorem laxMatrix_entry_comm_of_ne {N : ℕ} (w₁ w₂ u₁ u₂ c₁ c₂ : ℂ) {j k : Fin N}
    (hjk : j ≠ k) (a₁ b₁ a₂ b₂ : Fin 2) :
    laxMatrix w₁ u₁ c₁ j a₁ b₁ * laxMatrix w₂ u₂ c₂ k a₂ b₂ =
      laxMatrix w₂ u₂ c₂ k a₂ b₂ * laxMatrix w₁ u₁ c₁ j a₁ b₁ := by
  rw [laxMatrix_apply, laxMatrix_apply, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, laxPolyMatrix_entry_comm_of_ne w₁ w₂ u₁ u₂ c₁ c₂ hjk a₁ b₁ a₂ b₂, smul_comm]

/-- Ordered auxiliary-space monodromy matrix
$T(w; u, c) = L_0(w_0, u, c) L_1(w_1, u, c) \cdots L_{N-1}(w_{N-1}, u, c)$. -/
noncomputable def monodromyMatrix {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) :
    Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N)) :=
  (List.finRange N).foldl (fun T k ↦ T * laxMatrix (w k) u c k) 1

lemma monodromyMatrix_def {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : monodromyMatrix w u c =
    (List.finRange N).foldl (fun T k ↦ T * laxMatrix (w k) u c k) 1 := by rfl

@[simp] theorem monodromyMatrix_zero (w : Fin 0 → ℂ) (u c : ℂ) : monodromyMatrix w u c = 1 := by
  rw [monodromyMatrix_def, List.finRange_zero, List.foldl_nil]

private lemma list_foldl_mul {α R : Type*} [Monoid R] (f : α → R) (l : List α) (T : R) :
    l.foldl (fun A x ↦ A * f x) T = T * l.foldl (fun A x ↦ A * f x) 1 := by
  induction l generalizing T with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, one_mul]; rw [ih (T * f a), ih (f a), mul_assoc]

/-- Right site-splitting recurrence for `monodromyMatrix` splitting off site `Fin.last N`. -/
theorem monodromyMatrix_succ_last {N : ℕ} (w : Fin (N + 1) → ℂ) (u c : ℂ) :
    monodromyMatrix w u c =
      ((List.finRange N).foldl (fun T k ↦ T * laxMatrix (w k.castSucc) u c k.castSucc) 1) *
        laxMatrix (w (Fin.last N)) u c (Fin.last N) := by
  rw [monodromyMatrix_def, List.finRange_succ_last, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.foldl_map]

/-- Left site-splitting recurrence for `monodromyMatrix` splitting off site `0`. -/
theorem monodromyMatrix_succ_zero {N : ℕ} (w : Fin (N + 1) → ℂ) (u c : ℂ) :
    monodromyMatrix w u c = laxMatrix (w 0) u c 0 *
      (List.finRange N).foldl (fun T k ↦ T * laxMatrix (w k.succ) u c k.succ) 1 := by
  rw [monodromyMatrix_def, List.finRange_succ, List.foldl_cons, one_mul, List.foldl_map,
    list_foldl_mul]

/-- The `(0, 0)` monodromy entry $A(u)$. -/
noncomputable def abaA {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : Module.End ℂ (QubitSpace N) :=
  monodromyMatrix w u c 0 0

lemma abaA_def {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : abaA w u c = monodromyMatrix w u c 0 0 := by rfl

/-- The `(0, 1)` monodromy entry (magnon creation operator) $B(u)$. -/
noncomputable def abaB {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : Module.End ℂ (QubitSpace N) :=
  monodromyMatrix w u c 0 1

lemma abaB_def {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : abaB w u c = monodromyMatrix w u c 0 1 := by rfl

/-- The `(1, 0)` monodromy entry (magnon annihilation operator) $C(u)$. -/
noncomputable def abaC {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : Module.End ℂ (QubitSpace N) :=
  monodromyMatrix w u c 1 0

lemma abaC_def {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : abaC w u c = monodromyMatrix w u c 1 0 := by rfl

/-- The `(1, 1)` monodromy entry $D(u)$. -/
noncomputable def abaD {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : Module.End ℂ (QubitSpace N) :=
  monodromyMatrix w u c 1 1

lemma abaD_def {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : abaD w u c = monodromyMatrix w u c 1 1 := by rfl

/-- Auxiliary-space trace transfer operator $\mathcal{T}(u) = A(u) + D(u)$. -/
noncomputable def transferOp {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : Module.End ℂ (QubitSpace N) :=
  abaA w u c + abaD w u c

lemma transferOp_def {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) :
    transferOp w u c = abaA w u c + abaD w u c := by rfl

@[simp, grind =] lemma transferOp_apply {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ψ : QubitSpace N) :
    transferOp w u c ψ = abaA w u c ψ + abaD w u c ψ := by rfl

/-- The transfer operator equals the matrix trace of `monodromyMatrix`. -/
theorem transferOp_eq_trace {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) :
    transferOp w u c = (monodromyMatrix w u c).trace := by
  simp [transferOp_def, abaA_def, abaD_def, Matrix.trace, Fin.sum_univ_two]

end LaxAndMonodromy

section AuxiliaryRTT

/-- Auxiliary $4 \times 4$ permutation (swap) matrix $P_{\mathrm{aux}}$ on `Fin 2 × Fin 2`. -/
def auxSwap {R : Type*} [Zero R] [One R] : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) ↦ if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0

lemma auxSwap_def {R : Type*} [Zero R] [One R] :
    (auxSwap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) =
      Matrix.of fun (i₁, i₂) (j₁, j₂) ↦ if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0 := by rfl

@[simp, grind =] lemma auxSwap_apply {R : Type*} [Zero R] [One R] (i₁ i₂ j₁ j₂ : Fin 2) :
    (auxSwap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (i₁, i₂) (j₁, j₂) =
      if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0 := by rfl

/-- Polynomial auxiliary $4 \times 4$ $R$-matrix $\widetilde{R}(\lambda, c) = \lambda I - c P$. -/
noncomputable def auxRPoly {R : Type*} [Ring R] [Module ℂ R] (lam c : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  lam • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) - c • auxSwap

lemma auxRPoly_def {R : Type*} [Ring R] [Module ℂ R] (lam c : ℂ) :
    (auxRPoly lam c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) =
      lam • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) - c • auxSwap := by rfl

@[simp, grind =] lemma auxRPoly_apply {R : Type*} [Ring R] [Module ℂ R] (lam c : ℂ)
    (i₁ i₂ j₁ j₂ : Fin 2) : (auxRPoly lam c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
      (i₁, i₂) (j₁, j₂) = lam • (if (i₁, i₂) = (j₁, j₂) then (1 : R) else 0) -
        c • (if i₁ = j₂ ∧ i₂ = j₁ then (1 : R) else 0) := by simp [auxRPoly_def, Matrix.one_apply]

/-- Normalized auxiliary $4 \times 4$ $R$-matrix
$R(\lambda, c) = (\lambda - c)^{-1} \widetilde{R}$. -/
noncomputable def auxRMatrix {R : Type*} [Ring R] [Module ℂ R] (lam c : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R := (lam - c)⁻¹ • auxRPoly lam c

lemma auxRMatrix_def {R : Type*} [Ring R] [Module ℂ R] (lam c : ℂ) :
    (auxRMatrix lam c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) =
      (lam - c)⁻¹ • auxRPoly lam c := by rfl

@[simp, grind =] lemma auxRMatrix_apply {R : Type*} [Ring R] [Module ℂ R] (lam c : ℂ)
    (i₁ i₂ j₁ j₂ : Fin 2) : (auxRMatrix lam c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
      (i₁, i₂) (j₁, j₂) = (lam - c)⁻¹ •
        (auxRPoly lam c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (i₁, i₂) (j₁, j₂) := by rfl

/-- Left auxiliary Kronecker embedding $M \otimes I_2$. -/
def kronLeft {R : Type*} [MulZeroOneClass R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R := M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)

lemma kronLeft_def {R : Type*} [MulZeroOneClass R] (M : Matrix (Fin 2) (Fin 2) R) :
    kronLeft M = M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R) := by rfl

@[simp, grind =] lemma kronLeft_apply {R : Type*} [MulZeroOneClass R]
    (M : Matrix (Fin 2) (Fin 2) R) (i₁ i₂ j₁ j₂ : Fin 2) :
    kronLeft M (i₁, i₂) (j₁, j₂) = if i₂ = j₂ then M i₁ j₁ else 0 := by
  rw [kronLeft_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Right auxiliary Kronecker embedding $I_2 \otimes M$. -/
def kronRight {R : Type*} [MulZeroOneClass R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R := (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ M

lemma kronRight_def {R : Type*} [MulZeroOneClass R] (M : Matrix (Fin 2) (Fin 2) R) :
    kronRight M = (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ M := by rfl

@[simp, grind =] lemma kronRight_apply {R : Type*} [MulZeroOneClass R]
    (M : Matrix (Fin 2) (Fin 2) R) (i₁ i₂ j₁ j₂ : Fin 2) :
    kronRight M (i₁, i₂) (j₁, j₂) = if i₁ = j₁ then M i₂ j₂ else 0 := by
  rw [kronRight_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

lemma kronLeft_smul {R : Type*} [MulZeroOneClass R] [SMulZeroClass ℂ R]
    (s : ℂ) (M : Matrix (Fin 2) (Fin 2) R) : kronLeft (s • M) = s • kronLeft M := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.smul_apply, kronLeft_apply]; split_ifs <;> simp

lemma kronRight_smul {R : Type*} [MulZeroOneClass R] [SMulZeroClass ℂ R]
    (s : ℂ) (M : Matrix (Fin 2) (Fin 2) R) : kronRight (s • M) = s • kronRight M := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.smul_apply, kronRight_apply]; split_ifs <;> simp

lemma kronLeft_mul {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    kronLeft (A * B) = kronLeft A * kronLeft B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [kronLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]; fin_cases i₂ <;> fin_cases j₂ <;> simp

lemma kronRight_mul {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    kronRight (A * B) = kronRight A * kronRight B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [kronRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]; fin_cases i₁ <;> fin_cases j₁ <;> simp

private lemma kronLeft_mul_kronRight_apply {R : Type*} [Semiring R]
    (A B : Matrix (Fin 2) (Fin 2) R) (i₁ i₂ j₁ j₂ : Fin 2) :
    (kronLeft A * kronRight B) (i₁, i₂) (j₁, j₂) = A i₁ j₁ * B i₂ j₂ := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kronLeft_apply,
    kronRight_apply]; fin_cases i₂ <;> fin_cases j₁ <;> simp

private lemma kronRight_mul_kronLeft_apply {R : Type*} [Semiring R]
    (A B : Matrix (Fin 2) (Fin 2) R) (i₁ i₂ j₁ j₂ : Fin 2) :
    (kronRight B * kronLeft A) (i₁, i₂) (j₁, j₂) = B i₂ j₂ * A i₁ j₁ := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kronLeft_apply,
    kronRight_apply]; fin_cases i₁ <;> fin_cases j₂ <;> simp

private lemma kronLeft_mul_kronRight_comm {R : Type*} [Semiring R]
    {A B : Matrix (Fin 2) (Fin 2) R} (hcomm : ∀ a₁ b₁ a₂ b₂, Commute (A a₁ b₁) (B a₂ b₂)) :
    kronLeft A * kronRight B = kronRight B * kronLeft A := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [kronLeft_mul_kronRight_apply, kronRight_mul_kronLeft_apply, (hcomm i₁ j₁ i₂ j₂).eq]

private lemma auxRPoly_mul_apply {R : Type*} [Ring R] [Algebra ℂ R] (lam c : ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (a₁ a₂ b₁ b₂ : Fin 2) :
    ((auxRPoly (R := R) lam c) * M) (a₁, a₂) (b₁, b₂) =
      lam • M (a₁, a₂) (b₁, b₂) - c • M (a₂, a₁) (b₁, b₂) := by
  rw [auxRPoly_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, auxSwap_apply]; fin_cases a₁ <;> fin_cases a₂ <;> simp

private lemma mul_auxRPoly_apply {R : Type*} [Ring R] [Algebra ℂ R] (lam c : ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) (a₁ a₂ b₁ b₂ : Fin 2) :
    (M * (auxRPoly (R := R) lam c)) (a₁, a₂) (b₁, b₂) =
      lam • M (a₁, a₂) (b₁, b₂) - c • M (a₁, a₂) (b₂, b₁) := by
  rw [auxRPoly_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, auxSwap_apply]; fin_cases b₁ <;> fin_cases b₂ <;> simp

private lemma laxPolyMatrix_entry_eval {N : ℕ} (w u c : ℂ) (k : Fin N) (a b : Fin 2)
    (ψ : QubitSpace N) (x : Fin N → Bool) : (laxPolyMatrix w u c k a b ψ).ofLp x = match a, b with
      | 0, 0 => ((w - u) - if x k then 0 else c) * ψ.ofLp x
      | 0, 1 => if x k then (-c) * ψ.ofLp (bitFlip k x) else 0
      | 1, 0 => if x k then 0 else (-c) * ψ.ofLp (bitFlip k x)
      | 1, 1 => ((w - u) - if x k then c else 0) * ψ.ofLp x := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · cases hx : x k <;> simp [laxPolyMatrix_apply_zero_zero, hx, sub_mul]
  · cases hx : x k <;> simp [laxPolyMatrix_apply_zero_one, hx]
  · cases hx : x k <;> simp [laxPolyMatrix_apply_one_zero, hx]
  · cases hx : x k <;> simp [laxPolyMatrix_apply_one_one, hx, sub_mul]

/-- Single-site polynomial RTT relation for `laxPolyMatrix`. -/
theorem rtt_lax_poly {N : ℕ} (w u v c : ℂ) (k : Fin N) :
    auxRPoly (v - u) c * (kronLeft (laxPolyMatrix w u c k) * kronRight (laxPolyMatrix w v c k)) =
      (kronRight (laxPolyMatrix w v c k) * kronLeft (laxPolyMatrix w u c k)) *
        auxRPoly (v - u) c := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ψ x
  rw [auxRPoly_mul_apply, mul_auxRPoly_apply, kronLeft_mul_kronRight_apply,
    kronLeft_mul_kronRight_apply, kronRight_mul_kronLeft_apply, kronRight_mul_kronLeft_apply]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_eq_comp,
    LinearMap.comp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, laxPolyMatrix_entry_eval]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> cases hx : x k <;>
    simp only [hx, Bool.false_eq_true, ↓reduceIte, bitFlip_same, Bool.not_true, Bool.not_false,
      bitFlip_bitFlip] <;> ring

/-- Single-site normalized RTT relation for `laxMatrix`. -/
theorem rtt_lax {N : ℕ} (w u v c : ℂ) (k : Fin N) :
    auxRMatrix (v - u) c * (kronLeft (laxMatrix w u c k) * kronRight (laxMatrix w v c k)) =
      (kronRight (laxMatrix w v c k) * kronLeft (laxMatrix w u c k)) * auxRMatrix (v - u) c := by
  simp only [auxRMatrix_def, laxMatrix_def, kronLeft_smul, kronRight_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]; rw [rtt_lax_poly w u v c k]; ring_nf

private noncomputable def foldlLax {N : ℕ} (w : Fin N → ℂ) (c : ℂ) (ks : List (Fin N)) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N)) :=
  ks.foldl (fun T k ↦ T * laxMatrix (w k) z c k) 1

private lemma foldlLax_snoc {N : ℕ} (w : Fin N → ℂ) (c u : ℂ) (ks : List (Fin N)) (k : Fin N) :
    foldlLax w c (ks ++ [k]) u = foldlLax w c ks u * laxMatrix (w k) u c k := by simp [foldlLax]

private lemma foldlLax_comm_laxMatrix_of_notMem {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ)
    (ks : List (Fin N)) {k : Fin N} (hk : k ∉ ks) (a₁ b₁ a₂ b₂ : Fin 2) :
    Commute (foldlLax w c ks u a₁ b₁) (laxMatrix (w k) v c k a₂ b₂) := by
  induction ks using List.reverseRecOn generalizing a₁ b₁ with
  | nil => simp only [foldlLax, List.foldl_nil, Matrix.one_apply]; split_ifs <;> simp
  | append_singleton ks j ih =>
    have hjk : j ≠ k := fun h ↦ hk (h ▸ List.mem_append_right ks List.mem_cons_self)
    rw [foldlLax_snoc, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ih (fun h ↦ hk (List.mem_append_left [j] h)) a₁ 0).mul_left
      (laxMatrix_entry_comm_of_ne (w j) (w k) u v c c hjk 0 b₁ a₂ b₂)).add_left
      ((ih (fun h ↦ hk (List.mem_append_left [j] h)) a₁ 1).mul_left
        (laxMatrix_entry_comm_of_ne (w j) (w k) u v c c hjk 1 b₁ a₂ b₂))

private lemma rtt_foldlLax {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) (ks : List (Fin N))
    (hnodup : ks.Nodup) :
    auxRPoly (v - u) c * (kronLeft (foldlLax w c ks u) * kronRight (foldlLax w c ks v)) =
      (kronRight (foldlLax w c ks v) * kronLeft (foldlLax w c ks u)) * auxRPoly (v - u) c := by
  induction ks using List.reverseRecOn with
  | nil => simp [foldlLax, kronLeft_def, kronRight_def]
  | append_singleton ks k ih =>
    rw [List.nodup_append] at hnodup
    have hk : k ∉ ks := fun h ↦ hnodup.2.2 k h k List.mem_cons_self rfl
    have hc₁ := kronLeft_mul_kronRight_comm fun a₁ b₁ a₂ b₂ ↦
      (foldlLax_comm_laxMatrix_of_notMem w v u c ks hk a₂ b₂ a₁ b₁).symm
    have hc₂ := kronLeft_mul_kronRight_comm fun a₁ b₁ a₂ b₂ ↦
      foldlLax_comm_laxMatrix_of_notMem w u v c ks hk a₁ b₁ a₂ b₂
    have hrk : auxRPoly (v - u) c * (kronLeft (laxMatrix (w k) u c k) *
          kronRight (laxMatrix (w k) v c k)) =
        (kronRight (laxMatrix (w k) v c k) * kronLeft (laxMatrix (w k) u c k)) *
          auxRPoly (v - u) c := by
      simp only [laxMatrix_def, kronLeft_smul, kronRight_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]; rw [rtt_lax_poly (w k) u v c k]; ring_nf
    simp only [foldlLax_snoc, kronLeft_mul, kronRight_mul]
    calc _ = (auxRPoly (v - u) c * (kronLeft (foldlLax w c ks u) *
            kronRight (foldlLax w c ks v))) *
          (kronLeft (laxMatrix (w k) u c k) * kronRight (laxMatrix (w k) v c k)) := by
          simp only [mul_assoc]; rw [← mul_assoc (kronLeft (laxMatrix (w k) u c k)), hc₁,
            mul_assoc, ← mul_assoc (kronLeft _)]
      _ = kronRight (foldlLax w c ks v) * (kronLeft (foldlLax w c ks u) *
            kronRight (laxMatrix (w k) v c k)) *
          kronLeft (laxMatrix (w k) u c k) * auxRPoly (v - u) c := by
          rw [ih hnodup.1]; simp only [mul_assoc]; rw [hrk]; simp only [mul_assoc]
      _ = _ := by rw [hc₂]; simp only [mul_assoc]

/-- Polynomial RTT relation for the full monodromy matrix `monodromyMatrix`. -/
theorem rtt_monodromy_poly {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) :
    auxRPoly (v - u) c * (kronLeft (monodromyMatrix w u c) * kronRight (monodromyMatrix w v c)) =
      (kronRight (monodromyMatrix w v c) * kronLeft (monodromyMatrix w u c)) *
        auxRPoly (v - u) c :=
  rtt_foldlLax w u v c (List.finRange N) (List.nodup_finRange N)

/-- Normalized RTT relation for the full monodromy matrix `monodromyMatrix`. -/
theorem rtt_monodromy {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) :
    auxRMatrix (v - u) c * (kronLeft (monodromyMatrix w u c) * kronRight (monodromyMatrix w v c)) =
      (kronRight (monodromyMatrix w v c) * kronLeft (monodromyMatrix w u c)) *
        auxRMatrix (v - u) c := by
  simp only [auxRMatrix_def, Matrix.smul_mul, Matrix.mul_smul, rtt_monodromy_poly]

end AuxiliaryRTT

section ABACommRelations

private lemma rtt_monodromy_entry {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) (a₁ a₂ b₁ b₂ : Fin 2) :
    (v - u) • (monodromyMatrix w u c a₁ b₁ * monodromyMatrix w v c a₂ b₂) -
      c • (monodromyMatrix w u c a₂ b₁ * monodromyMatrix w v c a₁ b₂) =
    (v - u) • (monodromyMatrix w v c a₂ b₂ * monodromyMatrix w u c a₁ b₁) -
      c • (monodromyMatrix w v c a₂ b₁ * monodromyMatrix w u c a₁ b₂) := by
  have h := congrArg (fun M ↦ M (a₁, a₂) (b₁, b₂)) (rtt_monodromy_poly w u v c)
  rwa [auxRPoly_mul_apply, mul_auxRPoly_apply, kronLeft_mul_kronRight_apply,
    kronLeft_mul_kronRight_apply, kronRight_mul_kronLeft_apply, kronRight_mul_kronLeft_apply] at h

private lemma end_apply_ofLp {N : ℕ} (A : Module.End ℂ (QubitSpace N)) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (A ψ).ofLp x = ∑ y : Fin N → Bool, ψ.ofLp y * (A (ket y)).ofLp x := by
  have hψ : ψ = ∑ y : Fin N → Bool, ψ.ofLp y • ket y := by
    ext y; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [ket_apply]
  conv_lhs => rw [hψ]; rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]; simp [smul_eq_mul]

private lemma continuousAt_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (v : ℂ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) v) : ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf _ (by simp)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma laxMatrix_eval_continuousAt {N : ℕ} (w c v : ℂ) (k : Fin N) (hv : w - v - c ≠ 0)
    (a b : Fin 2) (ψ : QubitSpace N) (x : Fin N → Bool) :
    ContinuousAt (fun z ↦ (laxMatrix w z c k a b ψ).ofLp x) v := by
  have hinv := ((continuousAt_const.sub continuousAt_id).sub continuousAt_const).inv₀ hv
  simp only [laxMatrix_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    laxPolyMatrix_entry_eval]
  fin_cases a <;> fin_cases b <;> first
    | exact hinv.mul (((continuousAt_const.sub continuousAt_id).sub continuousAt_const).mul
        continuousAt_const)
    | exact hinv.mul continuousAt_const

private lemma foldlLax_eval_continuousAt {N : ℕ} (w : Fin N → ℂ) (c v : ℂ)
    (hv : ∀ k : Fin N, w k - v - c ≠ 0) (ks : List (Fin N)) (a b : Fin 2)
    (ψ : QubitSpace N) (x : Fin N → Bool) :
    ContinuousAt (fun z ↦ (foldlLax w c ks z a b ψ).ofLp x) v := by
  induction ks using List.reverseRecOn generalizing a b ψ x with
  | nil => simp only [foldlLax, List.foldl_nil]; exact continuousAt_const
  | append_singleton ks k ih =>
    simp only [foldlLax_snoc, Matrix.mul_apply, Fin.sum_univ_two, LinearMap.add_apply,
      PiLp.add_apply, Module.End.mul_eq_comp, LinearMap.comp_apply]
    have ht : ∀ m : Fin 2, ContinuousAt (fun z ↦
        ((foldlLax w c ks z a m) (laxMatrix (w k) z c k m b ψ)).ofLp x) v := fun m ↦ by
      have heq : (fun z ↦ ((foldlLax w c ks z a m) (laxMatrix (w k) z c k m b ψ)).ofLp x) =
          fun z ↦ ∑ y : Fin N → Bool, (laxMatrix (w k) z c k m b ψ).ofLp y *
            (foldlLax w c ks z a m (ket y)).ofLp x := by ext1 z; exact end_apply_ofLp _ _ x
      rw [heq]; exact continuousAt_sum Finset.univ _ v fun y _ ↦
        (laxMatrix_eval_continuousAt (w k) c v k (hv k) m b ψ y).mul (ih a m (ket y) x)
    exact (ht 0).add (ht 1)

private lemma foldlLax_eq_zero_of_mem {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) {k : Fin N}
    (hk : w k - u - c = 0) (ks : List (Fin N)) (hmem : k ∈ ks) : foldlLax w c ks u = 0 := by
  induction ks using List.reverseRecOn with
  | nil => simp at hmem
  | append_singleton ks j ih =>
    rw [foldlLax_snoc]; rcases List.mem_append.mp hmem with h | h
    · rw [ih h, zero_mul]
    · obtain rfl := List.mem_singleton.mp h
      rw [laxMatrix_def, hk, inv_zero, zero_smul, mul_zero]

/-- Magnon creation operators commute at all spectral parameters: $B(u) B(v) = B(v) B(u)$. -/
theorem abaB_comm {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) :
    abaB w u c * abaB w v c = abaB w v c * abaB w u c := by
  have hne_fn : ∀ z, z - u - c ≠ 0 → abaB w u c * abaB w z c = abaB w z c * abaB w u c :=
    fun z hz ↦ by
      have h := rtt_monodromy_entry w u z c 0 0 1 1; rw [← abaB_def, ← abaB_def] at h
      have hd : (z - u - c) • (abaB w u c * abaB w z c - abaB w z c * abaB w u c) = 0 := by
        rw [smul_sub, sub_smul, sub_smul, sub_eq_zero]; simpa [sub_smul] using h
      exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left hz)
  by_cases hne : v - u - c ≠ 0; · exact hne_fn v hne
  by_cases hpole : ∃ k : Fin N, w k - v - c = 0
  · obtain ⟨k, hk⟩ := hpole
    have hv0 : abaB w v c = 0 := congrArg (fun M ↦ M 0 1)
      (foldlLax_eq_zero_of_mem w v c hk (List.finRange N) (List.mem_finRange k))
    simp [hv0]
  push Not at hpole hne; ext ψ x
  have heq1 : (fun z ↦ (abaB w u c (abaB w z c ψ)).ofLp x) =
      fun z ↦ ∑ y : Fin N → Bool, (abaB w z c ψ).ofLp y * (abaB w u c (ket y)).ofLp x := by
    ext1 z; exact end_apply_ofLp _ _ x
  have hc1 : ContinuousAt (fun z ↦ (abaB w u c (abaB w z c ψ)).ofLp x) v :=
    heq1 ▸ continuousAt_sum Finset.univ _ v fun y _ ↦
      (foldlLax_eval_continuousAt w c v hpole (List.finRange N) 0 1 ψ y).mul continuousAt_const
  have hc2 : ContinuousAt (fun z ↦ (abaB w z c (abaB w u c ψ)).ofLp x) v :=
    foldlLax_eval_continuousAt w c v hpole (List.finRange N) 0 1 (abaB w u c ψ) x
  have hev : ∀ᶠ z in 𝓝[≠] v,
      (abaB w u c (abaB w z c ψ)).ofLp x - (abaB w z c (abaB w u c ψ)).ofLp x = 0 :=
    eventually_nhdsWithin_of_forall fun z (hz : z ≠ v) ↦ by
      simpa [Module.End.mul_eq_comp, sub_eq_zero] using congrArg
        (fun T : Module.End ℂ (QubitSpace N) ↦ (T ψ).ofLp x)
        (hne_fn z fun hz0 ↦ hz (by linear_combination hz0 - hne))
  simpa [Module.End.mul_eq_comp, sub_eq_zero] using tendsto_nhds_unique
    (hc1.sub hc2).continuousWithinAt (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

private lemma smul_inv_solve {M : Type*} [AddCommGroup M] [Module ℂ M] {d a b : ℂ} (hd : d ≠ 0)
    {X Y Z : M} (h : d • X = a • Y + b • Z) : X = (a / d) • Y + (b / d) • Z := by
  simpa [smul_smul, inv_mul_cancel₀ hd, smul_add, div_eq_inv_mul] using congrArg (d⁻¹ • ·) h

/-- Fundamental ABA commutation relation between $A(u)$ and $B(v)$ for $v - u \neq 0$. -/
theorem abaA_mul_abaB {N : ℕ} (w : Fin N → ℂ) {u v : ℂ} (c : ℂ) (hvu : v - u ≠ 0) :
    abaA w u c * abaB w v c = ((v - u + c) / (v - u)) • (abaB w v c * abaA w u c) -
      (c / (v - u)) • (abaB w u c * abaA w v c) := by
  have h := rtt_monodromy_entry w v u c 0 0 1 0
  simp only [← abaA_def, ← abaB_def] at h; rw [← sub_eq_zero] at h
  have hmul : (v - u) • (abaA w u c * abaB w v c) =
      (v - u + c) • (abaB w v c * abaA w u c) + (-c) • (abaB w u c * abaA w v c) := by
    rw [add_smul, neg_smul, ← sub_eq_zero, ← h, show u - v = -(v - u) by ring]; module
  rw [smul_inv_solve hvu hmul, neg_div, neg_smul, ← sub_eq_add_neg]

/-- Fundamental ABA commutation relation between $D(u)$ and $B(v)$ for $v - u \neq 0$. -/
theorem abaD_mul_abaB {N : ℕ} (w : Fin N → ℂ) {u v : ℂ} (c : ℂ) (hvu : v - u ≠ 0) :
    abaD w u c * abaB w v c = ((v - u - c) / (v - u)) • (abaB w v c * abaD w u c) +
      (c / (v - u)) • (abaB w u c * abaD w v c) := by
  have h := rtt_monodromy_entry w u v c 1 0 1 1
  simp only [← abaD_def, ← abaB_def] at h; rw [← sub_eq_zero] at h
  refine smul_inv_solve hvu ?_; rw [sub_smul (v - u) c, ← sub_eq_zero, ← h]; module

/-- Fundamental ABA commutation relation between $C(u)$ and $B(v)$ for $v - u \neq 0$. -/
theorem abaC_mul_abaB {N : ℕ} (w : Fin N → ℂ) {u v : ℂ} (c : ℂ) (hvu : v - u ≠ 0) :
    abaC w u c * abaB w v c - abaB w v c * abaC w u c =
      (c / (v - u)) • (abaA w u c * abaD w v c - abaA w v c * abaD w u c) := by
  have h := rtt_monodromy_entry w u v c 1 0 0 1
  simp only [← abaC_def, ← abaB_def, ← abaA_def, ← abaD_def] at h; rw [← sub_eq_zero] at h
  have hmul : (v - u) • (abaC w u c * abaB w v c - abaB w v c * abaC w u c) =
      c • (abaA w u c * abaD w v c - abaA w v c * abaD w u c) := by
    rw [← sub_eq_zero, ← h]; module
  simpa [smul_smul, inv_mul_cancel₀ hvu, div_eq_inv_mul] using congrArg ((v - u)⁻¹ • ·) hmul

end ABACommRelations

section BetheAnsatz

/-- Ferromagnetic all-spins-up reference vacuum
$|\Omega\rangle = |\mathrm{false}\dots\mathrm{false}\rangle$. -/
noncomputable def refVacuum {N : ℕ} : QubitSpace N := ket (fun _ ↦ false)

lemma refVacuum_def {N : ℕ} : (refVacuum : QubitSpace N) = ket (fun _ ↦ false) := by rfl

@[simp, grind =] lemma refVacuum_apply {N : ℕ} (x : Fin N → Bool) :
    (refVacuum : QubitSpace N).ofLp x = if x = fun _ ↦ false then 1 else 0 := by
  simp [refVacuum_def]

/-- The reference vacuum vector $|\Omega\rangle$ is nonzero. -/
@[simp] theorem refVacuum_ne_zero {N : ℕ} : (refVacuum : QubitSpace N) ≠ 0 := by
  intro h; simpa using congrArg (fun ψ : QubitSpace N ↦ ψ.ofLp (fun _ ↦ false)) h

private lemma lax_refVacuum_10 {N : ℕ} (w u c : ℂ) (k : Fin N) :
    laxMatrix w u c k 1 0 refVacuum = 0 := by simp [laxMatrix_apply, refVacuum_def]

private lemma lax_refVacuum_11 {N : ℕ} (w u c : ℂ) (k : Fin N) :
    laxMatrix w u c k 1 1 refVacuum = ((w - u) / (w - u - c)) • refVacuum := by
  simp [laxMatrix_apply, refVacuum_def, smul_smul, div_eq_inv_mul]

private lemma lax_refVacuum_01 {N : ℕ} (w u c : ℂ) (k : Fin N) :
    laxMatrix w u c k 0 1 refVacuum = ((-c) / (w - u - c)) • spinLoweringOp k refVacuum := by
  simp [laxMatrix_apply, smul_smul, div_eq_inv_mul]

private lemma foldlLax_comm_spinLoweringOp {N : ℕ} (w : Fin N → ℂ) (u c : ℂ)
    (ks : List (Fin N)) {k : Fin N} (hk : k ∉ ks) (a b : Fin 2) :
    Commute (foldlLax w c ks u a b) (spinLoweringOp k) := by
  induction ks using List.reverseRecOn generalizing a b with
  | nil => simp only [foldlLax, List.foldl_nil, Matrix.one_apply]; split_ifs <;> simp
  | append_singleton ks j ih =>
    have hjk : j ≠ k := fun h ↦ hk (h ▸ List.mem_append_right ks List.mem_cons_self)
    have hL : ∀ m, Commute (laxMatrix (w j) u c j m b) (spinLoweringOp k) := fun m ↦ by
      rw [laxMatrix_apply]
      exact (laxPoly_comm_site (w j) u c j m b
        (spinLoweringOp_spinProjUpOp_comm_of_ne hjk.symm).symm
        (spinLoweringOp_spinProjDownOp_comm_of_ne hjk.symm).symm (spinLoweringOp_comm_of_ne hjk)
        (spinLoweringOp_spinRaisingOp_comm_of_ne hjk.symm).symm).smul_left _
    rw [foldlLax_snoc, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ih (fun h ↦ hk (List.mem_append_left [j] h)) a 0).mul_left (hL 0)).add_left
      ((ih (fun h ↦ hk (List.mem_append_left [j] h)) a 1).mul_left (hL 1))

private lemma foldlLax_apply_refVacuum {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N))
    (hnodup : ks.Nodup) : foldlLax w c ks u 1 0 refVacuum = 0 ∧ foldlLax w c ks u 1 1 refVacuum =
      (∏ j ∈ ks.toFinset, (w j - u) / (w j - u - c)) • refVacuum := by
  induction ks using List.reverseRecOn with
  | nil => simp [foldlLax]
  | append_singleton ks k ih =>
    rw [List.nodup_append] at hnodup
    have hk : k ∉ ks := fun h ↦ hnodup.2.2 k h k List.mem_cons_self rfl
    obtain ⟨ihC, ihD⟩ := ih hnodup.1
    rw [foldlLax_snoc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [LinearMap.add_apply, Module.End.mul_eq_comp, LinearMap.comp_apply]; constructor
    · have h00 : laxMatrix (w k) u c k 0 0 refVacuum =
          ((w k - u - c)⁻¹ * (w k - u - c)) • refVacuum := by
        simp [laxMatrix_apply, refVacuum_def, ← sub_smul, smul_smul]
      rw [lax_refVacuum_10, map_zero, add_zero, h00, map_smul, ihC, smul_zero]
    · have h10k : (foldlLax w c ks u 1 0) (spinLoweringOp k refVacuum) = 0 := by
        simpa [Module.End.mul_eq_comp, ihC] using congrArg
          (fun T : Module.End ℂ (QubitSpace N) ↦ T refVacuum)
          (foldlLax_comm_spinLoweringOp w u c ks hk 1 0)
      rw [lax_refVacuum_01, map_smul, h10k, smul_zero, zero_add, lax_refVacuum_11, map_smul, ihD,
        smul_smul, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.union_singleton, Finset.prod_insert (List.mem_toFinset.not.mpr hk)]

private lemma foldlLax_A_B_refVacuum {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N))
    (hsort : ks.Pairwise (· < ·)) (hw : ∀ k ∈ ks, w k - u ≠ c) :
    foldlLax w c ks u 0 0 refVacuum = refVacuum ∧ foldlLax w c ks u 0 1 refVacuum =
      ∑ i ∈ ks.toFinset, (((-c) / (w i - u - c)) *
        ∏ j ∈ ks.toFinset.filter (i < ·), (w j - u) / (w j - u - c)) •
          spinLoweringOp i refVacuum := by
  induction ks using List.reverseRecOn with
  | nil => simp [foldlLax]
  | append_singleton ks k ih =>
    rw [List.pairwise_append] at hsort
    have hlt : ∀ i ∈ ks, i < k := fun i hi ↦ hsort.2.2 i hi k List.mem_cons_self
    have hk : k ∉ ks := fun h ↦ lt_irrefl k (hlt k h)
    obtain ⟨ihA, ihB⟩ := ih hsort.1 fun j hj ↦ hw j (List.mem_append_left [k] hj)
    rw [foldlLax_snoc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [LinearMap.add_apply, Module.End.mul_eq_comp, LinearMap.comp_apply]; constructor
    · have h00 : laxMatrix (w k) u c k 0 0 refVacuum = refVacuum := by
        simp [laxMatrix_apply, refVacuum_def, ← sub_smul, smul_smul, inv_mul_cancel₀
          (sub_ne_zero.mpr (hw k (List.mem_append_right ks List.mem_cons_self)))]
      rw [h00, lax_refVacuum_10, map_zero, add_zero, ihA]
    · have h01 : (foldlLax w c ks u 0 0) (spinLoweringOp k refVacuum) =
          spinLoweringOp k refVacuum := by
        simpa [Module.End.mul_eq_comp, ihA] using congrArg
          (fun T : Module.End ℂ (QubitSpace N) ↦ T refVacuum)
          (foldlLax_comm_spinLoweringOp w u c ks hk 0 0)
      have hflt0 : (insert k ks.toFinset).filter (k < ·) = ∅ := Finset.filter_eq_empty_iff.mpr
        fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ lt_irrefl _)
          fun hj' ↦ not_lt.mpr (hlt j (List.mem_toFinset.mp hj')).le
      rw [lax_refVacuum_01, map_smul, h01, lax_refVacuum_11, map_smul, ihB, Finset.smul_sum,
        List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.union_singleton, Finset.sum_insert (List.mem_toFinset.not.mpr hk), hflt0,
        Finset.prod_empty, mul_one]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [smul_smul, Finset.filter_insert, hlt i (List.mem_toFinset.mp hi), ↓reduceIte,
        Finset.prod_insert fun h ↦ hk (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)]
      congr 1; ring

/-- Vacuum eigenvalue of $A(u)$: $A(u)|\Omega\rangle = |\Omega\rangle$ away from poles. -/
theorem abaA_apply_refVacuum {N : ℕ} (w : Fin N → ℂ) {u c : ℂ} (hw : ∀ k : Fin N, w k - u ≠ c) :
    abaA w u c refVacuum = refVacuum :=
  (foldlLax_A_B_refVacuum w u c (List.finRange N)
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by simpa using hij) fun k _ ↦ hw k).1

/-- Vacuum eigenvalue of $D(u)$:
$D(u)|\Omega\rangle = \left(\prod_k \frac{w_k - u}{w_k - u - c}\right)|\Omega\rangle$. -/
theorem abaD_apply_refVacuum {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) :
    abaD w u c refVacuum = (∏ k : Fin N, (w k - u) / (w k - u - c)) • refVacuum := by
  simpa [abaD_def, monodromyMatrix_def, foldlLax, List.toFinset_finRange] using
    (foldlLax_apply_refVacuum w u c (List.finRange N) (List.nodup_finRange N)).2

/-- Vacuum annihilation by $C(u)$: $C(u)|\Omega\rangle = 0$. -/
theorem abaC_apply_refVacuum {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : abaC w u c refVacuum = 0 :=
  (foldlLax_apply_refVacuum w u c (List.finRange N) (List.nodup_finRange N)).1

/-- Single-magnon expansion of $B(u)|\Omega\rangle$ away from poles. -/
theorem abaB_apply_refVacuum {N : ℕ} (w : Fin N → ℂ) {u c : ℂ} (hw : ∀ k : Fin N, w k - u ≠ c) :
    abaB w u c refVacuum = ∑ i : Fin N,
      (((-c) / (w i - u - c)) * ∏ j ∈ Finset.Ioi i, (w j - u) / (w j - u - c)) •
        spinLoweringOp i refVacuum := by
  have h := (foldlLax_A_B_refVacuum w u c (List.finRange N)
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by simpa using hij) fun k _ ↦ hw k).2
  rw [abaB_def, monodromyMatrix_def]; change foldlLax w c (List.finRange N) u 0 1 refVacuum = _
  rw [h, List.toFinset_finRange]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hflt : Finset.univ.filter (i < ·) = Finset.Ioi i := by ext j; simp
  rw [hflt]

private noncomputable def opNrm {N : ℕ} (T : Module.End ℂ (QubitSpace N)) : ℝ :=
  ‖LinearMap.toContinuousLinearMap T‖

private lemma opNrm_add_le {N : ℕ} (A B : Module.End ℂ (QubitSpace N)) :
    opNrm (A + B) ≤ opNrm A + opNrm B := by rw [opNrm, map_add]; exact norm_add_le _ _

private lemma opNrm_mul_le {N : ℕ} (A B : Module.End ℂ (QubitSpace N)) :
    opNrm (A * B) ≤ opNrm A * opNrm B := by
  have heq : LinearMap.toContinuousLinearMap (A * B) =
      (LinearMap.toContinuousLinearMap A).comp (LinearMap.toContinuousLinearMap B) := by
    ext ψ; simp [Module.End.mul_eq_comp]
  exact (congrArg norm heq).le.trans (ContinuousLinearMap.opNorm_comp_le _ _)

private lemma opNrm_one_le {N : ℕ} : opNrm (1 : Module.End ℂ (QubitSpace N)) ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by simp

private lemma exists_bound_one_add_abs_div_norm (z : ℂ) (hz : ∀ n : ℤ, z + n ≠ 0) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ n : ℤ, (1 + |(n : ℝ)|) / ‖z + n‖ ≤ B := by
  let K : ℤ := Int.ceil (2 * ‖z‖ + 1); let s : Finset ℤ := Finset.Icc (-K) K
  have hK0 : 0 ≤ K := Int.ceil_nonneg (by positivity)
  refine ⟨max 2 (s.sup' ⟨0, Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hK0, hK0⟩⟩
    fun m ↦ (1 + |(m : ℝ)|) / ‖z + m‖), le_max_left _ _, fun n ↦ ?_⟩
  by_cases hn : n ∈ s
  · exact le_trans (Finset.le_sup' (fun m : ℤ ↦ (1 + |(m : ℝ)|) / ‖z + m‖) hn) (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _); simp only [s, Finset.mem_Icc, not_and, not_le] at hn
    have hK : 2 * ‖z‖ + 1 ≤ |(n : ℝ)| := (Int.le_ceil _).trans <| by
      by_cases hn0 : -K ≤ n
      · exact le_trans (by exact_mod_cast (hn hn0).le) (le_abs_self _)
      · exact le_trans (by exact_mod_cast (show K < -n by omega).le) (neg_le_abs _)
    have htri : ‖(n : ℂ)‖ - ‖z‖ ≤ ‖z + n‖ := by simpa using norm_sub_le (z + n) z
    rw [Complex.norm_intCast] at htri; rw [div_le_iff₀ (norm_pos_iff.mpr (hz n))]; linarith

private lemma norm_laxMatrix_bound {N : ℕ} (w u c : ℂ) (k : Fin N) {r B : ℝ} (hr : 1 ≤ r)
    (hn0 : w - u - c ≠ 0) (hinv : r / ‖w - u - c‖ ≤ B) (a b : Fin 2) :
    (a ≠ b → opNrm (laxMatrix w u c k a b) ≤ (‖c‖ * B) / r) ∧
      opNrm (laxMatrix w u c k a b) ≤ 1 + 2 * (‖c‖ * B) := by
  set A : ℝ := ‖c‖ * B
  have hB0 : 0 ≤ B := le_trans (div_nonneg (by linarith) (norm_nonneg _)) hinv
  have hA0 : 0 ≤ A := mul_nonneg (norm_nonneg _) hB0
  have hA_le : A / r ≤ 1 + 2 * A := (div_le_self hA0 hr).trans (by linarith)
  have hS : ∀ S : Module.End ℂ (QubitSpace N), opNrm S ≤ 1 →
      opNrm ((w - u - c)⁻¹ • (-c) • S) ≤ A / r := fun S hS ↦ by
    rw [opNrm, map_smul, map_smul, norm_smul, norm_smul, norm_inv, norm_neg]
    have hd : ‖w - u - c‖⁻¹ ≤ B / r := by
      rw [le_div_iff₀ (by linarith), mul_comm]; simpa [div_eq_mul_inv] using hinv
    have hS0 : 0 ≤ opNrm S := norm_nonneg _
    calc ‖w - u - c‖⁻¹ * (‖c‖ * opNrm S) ≤ (B / r) * (‖c‖ * 1) := by gcongr
      _ = A / r := by rw [mul_one, div_mul_eq_mul_div, mul_comm B]
  have hdiag : ∀ P : Module.End ℂ (QubitSpace N), opNrm P ≤ 1 →
      opNrm ((w - u - c)⁻¹ • ((w - u) • 1 - c • P)) ≤ 1 + 2 * A := fun P hP ↦ by
    have hid : (w - u - c)⁻¹ • ((w - u) • (1 : Module.End ℂ (QubitSpace N)) - c • P) =
        1 + ((w - u - c)⁻¹ * c) • (1 - P) := by
      rw [smul_sub, smul_smul, smul_smul,
        show (w - u - c)⁻¹ * (w - u) = 1 + (w - u - c)⁻¹ * c by field_simp [hn0]; ring,
        add_smul, one_smul, smul_sub]; abel
    have h1P : opNrm (1 - P) ≤ 2 := by
      rw [opNrm, map_sub]; refine (norm_sub_le _ _).trans ?_
      change opNrm (1 : Module.End ℂ (QubitSpace N)) + opNrm P ≤ 2; linarith [opNrm_one_le (N := N)]
    have hinv_c : ‖(w - u - c)⁻¹ * c‖ ≤ A := by
      rw [norm_mul, norm_inv, mul_comm]
      calc ‖c‖ * ‖w - u - c‖⁻¹ ≤ ‖c‖ * (r * ‖w - u - c‖⁻¹) := mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (inv_nonneg.mpr (norm_nonneg _)) hr) (norm_nonneg c)
        _ ≤ A := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (norm_nonneg c)
    rw [hid]; refine (opNrm_add_le _ _).trans ?_
    have hsm : opNrm (((w - u - c)⁻¹ * c) • (1 - P)) = ‖(w - u - c)⁻¹ * c‖ * opNrm (1 - P) := by
      rw [opNrm, map_smul, norm_smul]; rfl
    rw [hsm]; have := mul_le_mul hinv_c h1P (norm_nonneg _) (by positivity)
    linarith [opNrm_one_le (N := N)]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · exact ⟨fun h ↦ (h rfl).elim,
      by simpa [laxMatrix_apply] using hdiag _ (norm_spinProjUpOp_le_one k)⟩
  · have h : opNrm (laxMatrix w u c k 0 1) ≤ A / r := by
      simpa [laxMatrix_apply] using hS _ (norm_spinLoweringOp_le_one k)
    exact ⟨fun _ ↦ h, h.trans hA_le⟩
  · have h : opNrm (laxMatrix w u c k 1 0) ≤ A / r := by
      simpa [laxMatrix_apply] using hS _ (norm_spinRaisingOp_le_one k)
    exact ⟨fun _ ↦ h, h.trans hA_le⟩
  · exact ⟨fun h ↦ (h rfl).elim,
      by simpa [laxMatrix_apply] using hdiag _ (norm_spinProjDownOp_le_one k)⟩

private lemma norm_foldlLax_le {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N))
    {r A M : ℝ} (hr : 0 < r) (hA0 : 0 ≤ A) (hM1 : 1 ≤ M)
    (hoff : ∀ k ∈ ks, ∀ a b, a ≠ b → opNrm (laxMatrix (w k) u c k a b) ≤ A / r)
    (hall : ∀ k ∈ ks, ∀ a b, opNrm (laxMatrix (w k) u c k a b) ≤ M) :
    (∀ a b, opNrm (foldlLax w c ks u a b) ≤ (2 * M) ^ ks.length) ∧
      opNrm (foldlLax w c ks u 0 1) ≤ (ks.length * (2 * M) ^ ks.length * A) / r := by
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨fun a b ↦ ?_, by simp [opNrm, foldlLax]⟩
    simp only [foldlLax, List.foldl_nil, List.length_nil, pow_zero, Matrix.one_apply]
    split_ifs; exacts [opNrm_one_le, by simp [opNrm]]
  | append_singleton ks k ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj ↦ hoff j (List.mem_append_left [k] hj))
      (fun j hj ↦ hall j (List.mem_append_left [k] hj))
    have hkoff := hoff k (List.mem_append_right ks List.mem_cons_self)
    have hkall := hall k (List.mem_append_right ks List.mem_cons_self)
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add, Nat.cast_add,
      Nat.cast_one]; constructor
    · intro a b; rw [foldlLax_snoc, Matrix.mul_apply, Fin.sum_univ_two]
      have hmul : ∀ m, opNrm (foldlLax w c ks u a m * laxMatrix (w k) u c k m b) ≤
          (2 * M) ^ ks.length * M := fun m ↦ (opNrm_mul_le _ _).trans
        (mul_le_mul (ih1 a m) (hkall m b) (norm_nonneg _) (by positivity))
      exact (opNrm_add_le _ _).trans ((add_le_add (hmul 0) (hmul 1)).trans_eq
        (by rw [pow_succ]; ring))
    · rw [foldlLax_snoc, Matrix.mul_apply, Fin.sum_univ_two]
      have hs1 : opNrm (foldlLax w c ks u 0 0 * laxMatrix (w k) u c k 0 1) ≤
          ((2 * M) ^ ks.length * A) / r := ((opNrm_mul_le _ _).trans (mul_le_mul (ih1 0 0)
            (hkoff 0 1 (by decide)) (norm_nonneg _) (by positivity))).trans_eq (by ring)
      have hs2 : opNrm (foldlLax w c ks u 0 1 * laxMatrix (w k) u c k 1 1) ≤
          ((ks.length : ℝ) * (2 * M) ^ ks.length * A * M) / r := ((opNrm_mul_le _ _).trans
            (mul_le_mul ih2 (hkall 1 1) (norm_nonneg _) (by positivity))).trans_eq (by ring)
      refine (opNrm_add_le _ _).trans ((add_le_add hs1 hs2).trans ?_)
      rw [← add_div, div_le_div_iff_of_pos_right hr]
      have hM_le : M ≤ 2 * M := by linarith
      calc _ ≤ (2 * M) ^ ks.length * (2 * M) * A +
              (ks.length : ℝ) * (2 * M) ^ ks.length * A * (2 * M) := by
            gcongr; exact le_mul_of_one_le_right (by positivity) (by linarith)
        _ = ((ks.length : ℝ) + 1) * (2 * M) ^ (ks.length + 1) * A := by rw [pow_succ]; ring

/-- Operator-norm decay bound along negative integer shifts $u_n = \tilde{u} - n$:
$\|B(w; \tilde{u} - n, c)\| \le C / (1 + |n|)$. -/
theorem exists_norm_abaB_le {N : ℕ} (w : Fin N → ℂ) (c uTilde : ℂ)
    (hw : ∀ (k : Fin N) (n : ℤ), w k - (uTilde - n) - c ≠ 0) :
    ∃ C > 0, ∀ n : ℤ,
      ‖LinearMap.toContinuousLinearMap (abaB w (uTilde - n) c)‖ ≤ C / (1 + |(n : ℝ)|) := by
  choose Bs hBs using fun k : Fin N ↦ exists_bound_one_add_abs_div_norm (w k - uTilde - c)
    fun n ↦ by simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hw k n
  let B : ℝ := 2 + ∑ k : Fin N, Bs k
  have hBs0 : ∀ j : Fin N, 0 ≤ Bs j := fun j ↦ by linarith [(hBs j).1]
  have hB : 0 < B := add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun k _ ↦ hBs0 k)
  have hinv : ∀ (k : Fin N) (n : ℤ), (1 + |(n : ℝ)|) / ‖w k - (uTilde - n) - c‖ ≤ B := fun k n ↦
    le_trans (by simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using (hBs k).2 n)
      (by linarith [Finset.single_le_sum (fun j _ ↦ hBs0 j) (Finset.mem_univ k)])
  let A : ℝ := ‖c‖ * B; let M : ℝ := 1 + 2 * A; have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) hB.le
  refine ⟨max 1 (N * (2 * M) ^ N * A), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  have hr1 : 1 ≤ 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hN := (norm_foldlLax_le w (uTilde - n) c (List.finRange N) (by positivity) hA (by linarith)
    (fun k _ a b ↦ (norm_laxMatrix_bound _ _ _ k hr1 (hw k n) (hinv k n) a b).1)
    (fun k _ a b ↦ (norm_laxMatrix_bound _ _ _ k hr1 (hw k n) (hinv k n) a b).2)).2
  simp only [List.length_finRange] at hN
  exact hN.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Ordered product $\prod_{\beta=0}^{M-1} B(u_\beta)$ of commuting creation operators. -/
noncomputable def abaBProd {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ) :
    Module.End ℂ (QubitSpace N) := (List.finRange M).foldl (fun T β ↦ T * abaB w (u β) c) 1

lemma abaBProd_def {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ) :
    abaBProd w u c = (List.finRange M).foldl (fun T β ↦ T * abaB w (u β) c) 1 := by rfl

@[simp] theorem abaBProd_zero {N : ℕ} (w : Fin N → ℂ) (u : Fin 0 → ℂ) (c : ℂ) :
    abaBProd w u c = 1 := by rw [abaBProd_def, List.finRange_zero, List.foldl_nil]

private noncomputable def bProd {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (s : Finset (Fin M)) : Module.End ℂ (QubitSpace N) :=
  s.noncommProd (fun β ↦ abaB w (u β) c) fun β _ γ _ _ ↦ abaB_comm w (u β) (u γ) c

private lemma bProd_empty {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ) :
    bProd w u c ∅ = 1 := Finset.noncommProd_empty _ _

private lemma bProd_insert {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    {α : Fin M} {s : Finset (Fin M)} (ha : α ∉ s) :
    bProd w u c (insert α s) = abaB w (u α) c * bProd w u c s :=
  Finset.noncommProd_insert_of_notMem s α _ _ ha

private lemma abaBProd_eq_bProd_univ {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ) :
    abaBProd w u c = bProd w u c Finset.univ := by
  have hgen : ∀ (l : List (Fin M)), l.Nodup →
      l.foldl (fun T β ↦ T * abaB w (u β) c) 1 = bProd w u c l.toFinset := fun l hl ↦ by
    induction l with
    | nil => simp [bProd_empty]
    | cons β l ih =>
      rw [List.nodup_cons] at hl; rw [List.foldl_cons, one_mul, list_foldl_mul, ih hl.2,
        List.toFinset_cons, bProd_insert w u c (List.mem_toFinset.not.mpr hl.1)]
  simpa [abaBProd_def, List.toFinset_finRange] using hgen (List.finRange M) (List.nodup_finRange M)

private lemma aba_cancel_sgn (a b c' d sgn : ℂ) (hba : b - a ≠ 0) (hca : c' - a ≠ 0)
    (hcb : c' - b ≠ 0) : ((c' - a - sgn * d) / (c' - a)) * (sgn * d / (b - a)) +
      (sgn * d / (c' - a)) * (sgn * d / (b - c')) =
      (sgn * d / (b - a)) * ((c' - b - sgn * d) / (c' - b)) := by
  have hbc : b - c' ≠ 0 := fun h ↦ hcb (by linear_combination -h)
  field_simp [hba, hca, hcb, hbc]; ring

private lemma abaAD_mul_bProd_refVacuum {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (hu_inj : Function.Injective u) (Op : ℂ → Module.End ℂ (QubitSpace N))
    (lam : ℂ → ℂ) (sgn : ℂ) (P : ℂ → Prop)
    (hvac : ∀ z, P z → Op z refVacuum = lam z • refVacuum)
    (hcomm : ∀ z v, v - z ≠ 0 → Op z * abaB w v c =
      ((v - z - sgn * c) / (v - z)) • (abaB w v c * Op z) +
        (sgn * c / (v - z)) • (abaB w z c * Op v)) (s : Finset (Fin M)) :
    ∀ z, P z → (∀ β ∈ s, u β ≠ z) → (∀ β ∈ s, P (u β)) → Op z (bProd w u c s refVacuum) =
      (lam z * ∏ γ ∈ s, (u γ - z - sgn * c) / (u γ - z)) • bProd w u c s refVacuum +
      ∑ β ∈ s, ((sgn * c / (u β - z)) * lam (u β) *
          ∏ γ ∈ s.erase β, (u γ - u β - sgn * c) / (u γ - u β)) •
        abaB w z c (bProd w u c (s.erase β) refVacuum) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro z hPz _ _; simp [bProd_empty, hvac z hPz]
  | insert α s ha ih =>
    intro z hPz hsz hPs
    have haz : u α - z ≠ 0 := sub_ne_zero.mpr (hsz α (Finset.mem_insert_self α s))
    rw [bProd_insert w u c ha, mul_apply_eq_comp, ← mul_apply_eq_comp (Op z), hcomm z (u α) haz,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, ih z hPz (fun β hβ ↦ hsz β (Finset.mem_insert_of_mem hβ))
        (fun β hβ ↦ hPs β (Finset.mem_insert_of_mem hβ)),
      ih (u α) (hPs α (Finset.mem_insert_self α s)) (fun β hβ h ↦ ha (hu_inj h ▸ hβ))
        (fun β hβ ↦ hPs β (Finset.mem_insert_of_mem hβ)),
      map_add, map_smul, map_sum, map_add, map_smul, map_sum, smul_add, smul_add, smul_smul,
      smul_smul, Finset.smul_sum, Finset.smul_sum, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    simp only [map_smul, smul_smul]; rw [add_add_add_comm, ← Finset.sum_add_distrib, ← add_assoc]
    congr 1; · congr 1 <;> congr 1 <;> ring
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hne : α ≠ β := fun h ↦ ha (h ▸ hβ)
    have ha_er : α ∉ s.erase β := fun h ↦ ha (Finset.mem_of_mem_erase h)
    have hsame : abaB w z c (abaB w (u α) c (bProd w u c (s.erase β) refVacuum)) =
        abaB w z c (bProd w u c ((insert α s).erase β) refVacuum) := by
      rw [Finset.erase_insert_of_ne hne, bProd_insert w u c ha_er, mul_apply_eq_comp]
    rw [← mul_apply_eq_comp, abaB_comm w (u α) z c, mul_apply_eq_comp, hsame, ← add_smul,
      Finset.erase_insert_of_ne hne, Finset.prod_insert ha_er]
    congr 1; have hid := aba_cancel_sgn z (u β) (u α) c sgn
      (sub_ne_zero.mpr (hsz β (Finset.mem_insert_of_mem hβ))) haz
      (sub_ne_zero.mpr fun h ↦ hne (hu_inj h))
    calc _ = (((u α - z - sgn * c) / (u α - z)) * (sgn * c / (u β - z)) +
            (sgn * c / (u α - z)) * (sgn * c / (u β - u α))) *
          (lam (u β) * ∏ γ ∈ s.erase β, (u γ - u β - sgn * c) / (u γ - u β)) := by ring
      _ = _ := by rw [hid]; ring

/-- **On-shell Algebraic Bethe Ansatz Theorem**: if rapidities `u : Fin M → ℂ` are pairwise
distinct, avoid poles, and satisfy the Bethe equations, then `abaBProd w u c refVacuum` is an
eigenvector of `transferOp w v c`. -/
theorem transferOp_apply_betheVector_of_betheEq {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ)
    (v c : ℂ) (hu_inj : Function.Injective u) (huv : ∀ β : Fin M, u β ≠ v)
    (huc : ∀ β γ : Fin M, β ≠ γ → u γ - u β - c ≠ 0)
    (hwu : ∀ (k : Fin N) (β : Fin M), w k - u β ≠ c) (hwv : ∀ k : Fin N, w k - v ≠ c)
    (hbethe : ∀ β : Fin M, (∏ k : Fin N, (w k - u β) / (w k - u β - c)) =
      ∏ γ ∈ Finset.univ.erase β, (u γ - u β + c) / (u γ - u β - c)) :
    transferOp w v c (abaBProd w u c refVacuum) =
      ((∏ β : Fin M, (u β - v + c) / (u β - v)) +
        (∏ k : Fin N, (w k - v) / (w k - v - c)) * ∏ β : Fin M, (u β - v - c) / (u β - v)) •
        abaBProd w u c refVacuum := by
  have hA := abaAD_mul_bProd_refVacuum w u c hu_inj (fun z ↦ abaA w z c) (fun _ ↦ 1) (-1)
    (fun z ↦ ∀ k : Fin N, w k - z ≠ c) (fun z hz ↦ by simp [abaA_apply_refVacuum w hz])
    (fun z v hzv ↦ by
      rw [abaA_mul_abaB w c hzv, sub_eq_add_neg, ← neg_smul, ← neg_div]; simp [sub_neg_eq_add])
    Finset.univ v hwv (fun β _ ↦ huv β) fun β _ k ↦ hwu k β
  have hD := abaAD_mul_bProd_refVacuum w u c hu_inj (fun z ↦ abaD w z c)
    (fun z ↦ ∏ k : Fin N, (w k - z) / (w k - z - c)) 1 (fun _ ↦ True)
    (fun z _ ↦ abaD_apply_refVacuum w z c) (fun z v hzv ↦ by simpa using abaD_mul_abaB w c hzv)
    Finset.univ v trivial (fun β _ ↦ huv β) fun _ _ ↦ trivial
  simp only [one_mul, mul_one, neg_mul, sub_neg_eq_add, neg_div, neg_smul, Finset.sum_neg_distrib]
    at hA
  simp only [one_mul] at hD
  have hsum0 : (∑ β : Fin M, ((c / (u β - v)) * (∏ k : Fin N, (w k - u β) / (w k - u β - c)) *
          ∏ γ ∈ Finset.univ.erase β, (u γ - u β - c) / (u γ - u β)) •
        abaB w v c (bProd w u c (Finset.univ.erase β) refVacuum)) -
      ∑ β : Fin M, ((c / (u β - v)) * ∏ γ ∈ Finset.univ.erase β, (u γ - u β + c) / (u γ - u β)) •
        abaB w v c (bProd w u c (Finset.univ.erase β) refVacuum) = 0 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [← sub_smul, hbethe β, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl
      fun γ hγ ↦ div_mul_div_cancel₀ (huc β γ (Finset.ne_of_mem_erase hγ).symm), sub_self,
      zero_smul]
  rw [transferOp_apply, abaBProd_eq_bProd_univ, hA, hD, show ∀ (a b d e : QubitSpace N),
    (a + (-e)) + (b + d) = (a + b) + (d - e) from fun _ _ _ _ ↦ by abel, hsum0, add_zero,
    ← add_smul]

/-- Non-vacuity witness: on the homogeneous $2$-site chain (`w = 0`, `c = 1`), `u 0 = -1 / 2`
solves the Bethe equation and yields a nonzero singlet eigenvector of `transferOp 0 0 1` with
eigenvalue `-1`. -/
theorem betheVector_singlet_fin_two :
    let w : Fin 2 → ℂ := 0
    let u : Fin 1 → ℂ := fun _ ↦ -1 / 2
    abaBProd w u 1 refVacuum ≠ 0 ∧
      transferOp w 0 1 (abaBProd w u 1 refVacuum) = -abaBProd w u 1 refVacuum := by
  intro w u
  have hwu : ∀ (k : Fin 2) (β : Fin 1), w k - u β ≠ 1 := fun _ _ h ↦ by norm_num [w, u] at h
  have hB : abaBProd w u 1 refVacuum = abaB w (-1 / 2) 1 refVacuum := by
    simp [abaBProd_def, List.finRange_succ, List.finRange_zero, u]
  refine ⟨?_, ?_⟩
  · rw [hB, abaB_apply_refVacuum w fun k ↦ hwu k 0]; intro h0
    have hx : bitFlip 1 (fun k : Fin 2 ↦ decide (k = 1)) = fun _ ↦ false := by decide
    have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    have hpt := congrArg (fun ψ : QubitSpace 2 ↦ ψ.ofLp (fun k ↦ decide (k = 1))) h0
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two] at hpt
    simp only [PiLp.smul_apply, smul_eq_mul, spinLoweringOp_apply, hx, refVacuum_apply, hIoi1,
      Finset.prod_empty, PiLp.zero_apply] at hpt
    norm_num [w, u] at hpt
  · have hthm := transferOp_apply_betheVector_of_betheEq w u 0 1
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ h ↦ by norm_num [u] at h)
      (fun β γ hne ↦ (hne (Subsingleton.elim β γ)).elim) hwu (fun _ h ↦ by norm_num [w] at h)
      fun β ↦ by
        have he : Finset.univ.erase β = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ ↦
          (Finset.ne_of_mem_erase hγ) (Subsingleton.elim γ β)
        rw [he, Finset.prod_empty, Fin.prod_univ_two]; norm_num [w, u]
    have heig : (∏ β : Fin 1, (u β - 0 + 1) / (u β - 0)) +
        (∏ k : Fin 2, (w k - 0) / (w k - 0 - 1)) * ∏ β : Fin 1, (u β - 0 - 1) / (u β - 0) = -1 := by
      simp only [Fin.prod_univ_one, Fin.prod_univ_two, w, u, Pi.zero_apply]; norm_num
    rwa [heig, neg_one_smul] at hthm

end BetheAnsatz
end XXXSpinChain
end
