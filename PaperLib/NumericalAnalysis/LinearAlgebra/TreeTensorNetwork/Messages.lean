module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.BranchContraction
public import Mathlib.Analysis.Matrix.Order

/-!
# Mode Matricization, Branch Gram Messages, and Kronecker Inner-Product Reductions

Mode-$k_0$ matricization (`Matrix.modeMatricize`), general Kronecker (`Matrix.multilinearContract`)
positivity and Loewner coercivity lemmas, recursive $O(d)$ self/cross Gram messages on canonical
`Basic.sideExt` and `TreeTensor.subtreeEval` (`TreeTensor.selfMsg`, `TreeTensor.crossMsg`,
`TreeTensor.incidentSelfMsgs`, `TreeTensor.incidentCrossMsgs`), single-core replacement invariance
(`TreeTensor.replaceCore`, `TreeTensor.subtreeEval_replaceCore_eq`), global Frobenius inner-product
reductions (`TreeTensor.frobeniusInner_eval_eq`, `TreeTensor.frobeniusInner_eval_self_eq`), and
concrete `pathGraph 2` message witnesses for `TreeTensorNetwork.TreeTensor`.

## Main declarations

- `Matrix.modeMatricize`, `Matrix.modeMatricize_def`, `Matrix.modeMatricize_apply`,
  `Matrix.modeMatricize_sub`, `Matrix.frobeniusInner_multilinearContract_self_symm`,
  `Matrix.frobeniusInner_multilinearContract_nonneg`, `Matrix.exists_pos_smul_one_le_of_posDef`,
  `Matrix.frobeniusInner_multilinearContract_le_of_posSemidef`,
  `Matrix.exists_pos_mul_frobeniusInner_le_multilinearContract`,
  `Matrix.frobeniusInner_multilinearContract_pos`.
- `TreeTensorNetwork.TreeTensor.crossMsg`, `TreeTensorNetwork.TreeTensor.selfMsg`,
  `TreeTensorNetwork.TreeTensor.selfMsg_posSemidef`,
  `TreeTensorNetwork.TreeTensor.selfMsg_isSymm`, `TreeTensorNetwork.TreeTensor.crossMsg_eq_sum`,
  `TreeTensorNetwork.TreeTensor.crossMsg_of_degree_eq_one`,
  `TreeTensorNetwork.TreeTensor.selfMsg_eq_sum`,
  `TreeTensorNetwork.TreeTensor.selfMsg_of_degree_eq_one`,
  `TreeTensorNetwork.TreeTensor.incidentCrossMsgs`,
  `TreeTensorNetwork.TreeTensor.incidentSelfMsgs`,
  `TreeTensorNetwork.TreeTensor.incidentSelfMsgs_posSemidef`,
  `TreeTensorNetwork.TreeTensor.incidentSelfMsgs_isSymm`.
- `TreeTensorNetwork.TreeTensor.replaceCore`,
  `TreeTensorNetwork.TreeTensor.frobeniusInner_eval_eq`,
  `TreeTensorNetwork.TreeTensor.frobeniusInner_eval_self_eq`,
  `TreeTensorNetwork.TreeTensor.subtreeEval_replaceCore_eq`,
  `TreeTensorNetwork.TreeTensor.incidentCrossMsgs_replaceCore_eq`,
  `TreeTensorNetwork.TreeTensor.incidentSelfMsgs_replaceCore_eq`.
- `TreeTensorNetwork.localIdTTN`, `TreeTensorNetwork.selfMsg_localIdTTN_zero_one`,
  `TreeTensorNetwork.frobeniusInner_eval_pathTwoIdTTN`.

## References

* Xun Tang, Haoxuan Chen, Lexing Ying, *Variational inference and density estimation with
  non-negative tensor of hierarchical tucker format*, arXiv:2606.23949 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix MatrixOrder

/-! ### 1. Mode Matricization and Kronecker Spectral & Inner-Product Lemmas -/

namespace Matrix

/-- Matricization of `T : ((k : ι) → Θ k) → R` along mode `k₀`, with rows indexed by `Θ k₀`
and columns indexed by `(k : {k : ι // k ≠ k₀}) → Θ k.1`. -/
def modeMatricize {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} {R : Type*} (k₀ : ι)
    (T : ((k : ι) → Θ k) → R) : Matrix (Θ k₀) ((k : {k : ι // k ≠ k₀}) → Θ k.val) R :=
  Matrix.of fun γ κ ↦ T ((Equiv.piSplitAt k₀ Θ).symm (γ, κ))

/-- Definitional expansion of `Matrix.modeMatricize`. -/
theorem modeMatricize_def {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} {R : Type*} (k₀ : ι)
    (T : ((k : ι) → Θ k) → R) :
    modeMatricize k₀ T = Matrix.of fun γ κ ↦ T ((Equiv.piSplitAt k₀ Θ).symm (γ, κ)) := rfl

/-- Entrywise evaluation of `Matrix.modeMatricize`. -/
@[simp, grind =] theorem modeMatricize_apply {ι : Type*} [DecidableEq ι] {Θ : ι → Type*}
    {R : Type*} (k₀ : ι) (T : ((k : ι) → Θ k) → R) (γ : Θ k₀)
    (κ : (k : {k : ι // k ≠ k₀}) → Θ k.val) :
    modeMatricize k₀ T γ κ = T ((Equiv.piSplitAt k₀ Θ).symm (γ, κ)) := rfl

/-- `Matrix.modeMatricize` commutes with subtraction. -/
theorem modeMatricize_sub {ι : Type*} [DecidableEq ι] {Θ : ι → Type*} {R : Type*} [Sub R]
    (k₀ : ι) (T₁ T₂ : ((k : ι) → Θ k) → R) :
    modeMatricize k₀ (T₁ - T₂) = modeMatricize k₀ T₁ - modeMatricize k₀ T₂ := by
  ext γ κ; simp [modeMatricize_apply]

private lemma multilinearContract_update_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] {R : Type*} [CommSemiring R]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (k₀ : ι) (P Q : Matrix (Ω k₀) (Θ k₀) R)
    (G : ((k : ι) → Θ k) → R) :
    multilinearContract (Function.update U k₀ (P + Q)) G =
      multilinearContract (Function.update U k₀ P) G +
        multilinearContract (Function.update U k₀ Q) G := by
  ext ω; simp only [multilinearContract_apply, Pi.add_apply]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  simp only [Function.update_self]
  have hrest : ∀ M : Matrix (Ω k₀) (Θ k₀) R,
      (∏ k ∈ Finset.univ.erase k₀, Function.update U k₀ M k (ω k) (θ k)) =
        ∏ k ∈ Finset.univ.erase k₀, U k (ω k) (θ k) := fun M ↦
    Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest P, hrest Q, hrest (P + Q)]; dsimp only [Matrix.add_apply]; ring

private lemma multilinearContract_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)]
    (c : ι → ℝ) (A : ((k : ι) → Θ k) → ℝ) :
    multilinearContract (fun k ↦ c k • (1 : Matrix (Θ k) (Θ k) ℝ)) A = (∏ k : ι, c k) • A := by
  ext ω; simp only [multilinearContract_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  have hprod : ∀ θ : (k : ι) → Θ k, (∏ k : ι, c k * (1 : Matrix (Θ k) (Θ k) ℝ) (ω k) (θ k)) =
      (∏ k : ι, c k) * ∏ k : ι, (1 : Matrix (Θ k) (Θ k) ℝ) (ω k) (θ k) :=
    fun θ ↦ Finset.prod_mul_distrib
  simp_rw [hprod, mul_assoc, ← Finset.mul_sum]
  exact congrArg ((∏ k : ι, c k) * ·)
    (by simpa only [multilinearContract_apply] using
      congr_fun (multilinearContract_one (R := ℝ) A) ω)

/-- Symmetry of `frobeniusInner · (multilinearContract M ·)` when every factor `M k` is symmetric.
-/
theorem frobeniusInner_multilinearContract_self_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] {M : (k : ι) → Matrix (Θ k) (Θ k) ℝ}
    (hM : ∀ k, (M k).IsSymm) (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A (multilinearContract M B) = frobeniusInner (multilinearContract M A) B := by
  rw [frobeniusInner_comm A, frobeniusInner_multilinearContract_left,
    show (fun k ↦ (M k)ᵀ) = M from funext fun k ↦ (hM k).eq, frobeniusInner_comm]

/-- Nonnegativity of `frobeniusInner A (multilinearContract M A)` when every `M k` is positive
semidefinite. -/
theorem frobeniusInner_multilinearContract_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] {M : (k : ι) → Matrix (Θ k) (Θ k) ℝ}
    (hM : ∀ k, (M k).PosSemidef) (A : ((k : ι) → Θ k) → ℝ) :
    0 ≤ frobeniusInner A (multilinearContract M A) := by
  classical
  let S : (k : ι) → Matrix (Θ k) (Θ k) ℝ := fun k ↦ CFC.sqrt (M k)
  have hS_sq : ∀ k, (S k)ᵀ * S k = M k := fun k ↦ by
    have hSA : IsSelfAdjoint (S k) := (CFC.sqrt_nonneg (M k)).isSelfAdjoint
    have hsymm : (S k)ᵀ = S k := by
      simpa only [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
        using hSA.star_eq
    rw [hsymm]; exact CFC.sqrt_mul_sqrt_self (M k) (hM k).nonneg
  rw [← show (fun k ↦ (S k)ᵀ * S k) = M from funext hS_sq,
    ← multilinearContract_multilinearContract, ← frobeniusInner_multilinearContract_left]
  exact frobeniusInner_self_nonneg _

/-- Any positive definite real matrix `B` dominates a positive scalar multiple `c • 1` in the
Loewner order. -/
theorem exists_pos_smul_one_le_of_posDef {n : Type*} [Finite n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (B - c • (1 : Matrix n n ℝ)).PosSemidef := by
  have _ := Fintype.ofFinite n
  by_cases hn : IsEmpty n
  · refine ⟨1, zero_lt_one, PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x ↦ ?_)⟩
    · ext i; exact (hn.false i).elim
    · simp [Finset.univ_eq_empty, dotProduct]
  · rw [not_isEmpty_iff] at hn
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hB.isHermitian.eigenvalues
    refine ⟨c, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hB.eigenvalues_pos i, ?_⟩
    let U : Matrix n n ℝ := hB.isHermitian.eigenvectorUnitary
    let D : Matrix n n ℝ := diagonal (fun i ↦ hB.isHermitian.eigenvalues i - c)
    have hD_psd : D.PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
    have hB_eq : B = U * diagonal hB.isHermitian.eigenvalues * star U :=
      hB.isHermitian.spectral_theorem.trans (by simp [Unitary.conjStarAlgAut_apply, U])
    have hUU : U * star U = 1 := by simp [U]
    have hI_eq : c • (1 : Matrix n n ℝ) = U * diagonal (fun _ ↦ c) * star U := by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hdiff : B - c • (1 : Matrix n n ℝ) = U * D * Uᴴ := by
      conv_lhs => rw [hB_eq, hI_eq]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    rw [hdiff]; exact hD_psd.mul_mul_conjTranspose_same U

/-- Monotonicity of `frobeniusInner X (multilinearContract · X)` in positive semidefinite mode
matrices. -/
theorem frobeniusInner_multilinearContract_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] {A B : (k : ι) → Matrix (Θ k) (Θ k) ℝ}
    (hA : ∀ k, (A k).PosSemidef) (hB : ∀ k, (B k).PosSemidef) (hBA : ∀ k, (B k - A k).PosSemidef)
    (X : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner X (multilinearContract A X) ≤ frobeniusInner X (multilinearContract B X) := by
  classical
  have hstep : ∀ s : Finset ι, frobeniusInner X (multilinearContract A X) ≤
      frobeniusInner X (multilinearContract (fun k ↦ if k ∈ s then B k else A k) X) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert k₀ s hk₀ ih =>
      let mix : (k : ι) → Matrix (Θ k) (Θ k) ℝ := fun k ↦ if k ∈ s then B k else A k
      have hmix_psd : ∀ k, (Function.update mix k₀ (B k₀ - A k₀) k).PosSemidef := fun k ↦ by
        by_cases hk : k = k₀
        · subst hk; simpa using hBA k
        · rw [Function.update_of_ne hk]; by_cases hks : k ∈ s <;> simp [mix, hks, hA k, hB k]
      have hupd1 : (fun k ↦ if k ∈ insert k₀ s then B k else A k) =
          Function.update mix k₀ (A k₀ + (B k₀ - A k₀)) := by
        ext k i j; by_cases hk : k = k₀
        · subst hk; simp [add_sub_cancel]
        · simp [mix, hk, Finset.mem_insert]
      have hupd0 : mix = Function.update mix k₀ (A k₀) := by
        ext k i j; by_cases hk : k = k₀
        · subst hk; simp [mix, hk₀]
        · simp [Function.update_of_ne hk]
      have hnn := frobeniusInner_multilinearContract_nonneg hmix_psd X
      rw [hupd1, multilinearContract_update_add, frobeniusInner_add_right, ← hupd0]; linarith
  simpa using hstep Finset.univ

/-- Quantitative coercivity of `multilinearContract M` when every factor `M k` is positive
definite. -/
theorem exists_pos_mul_frobeniusInner_le_multilinearContract {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] {M : (k : ι) → Matrix (Θ k) (Θ k) ℝ}
    (hM : ∀ k, (M k).PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ X : ((k : ι) → Θ k) → ℝ,
      c * frobeniusInner X X ≤ frobeniusInner X (multilinearContract M X) := by
  classical
  choose lam hlam_pos hlam_le using fun k ↦ exists_pos_smul_one_le_of_posDef (hM k)
  refine ⟨∏ k : ι, lam k, Finset.prod_pos fun k _ ↦ hlam_pos k, fun X ↦ ?_⟩
  have hle := frobeniusInner_multilinearContract_le_of_posSemidef
    (fun k ↦ PosSemidef.one.smul (hlam_pos k).le) (fun k ↦ (hM k).posSemidef) hlam_le X
  rwa [multilinearContract_smul_one, frobeniusInner_smul_right] at hle

/-- Strict positivity of `frobeniusInner A (multilinearContract M A)` when every `M k` is
`PosDef` and `A ≠ 0`. -/
theorem frobeniusInner_multilinearContract_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ k, Fintype (Θ k)] {M : (k : ι) → Matrix (Θ k) (Θ k) ℝ}
    (hM : ∀ k, (M k).PosDef) {A : ((k : ι) → Θ k) → ℝ} (hA : A ≠ 0) :
    0 < frobeniusInner A (multilinearContract M A) := by
  obtain ⟨c, hc_pos, hle⟩ := exists_pos_mul_frobeniusInner_le_multilinearContract hM
  have hAA : 0 < frobeniusInner A A := lt_of_le_of_ne (frobeniusInner_self_nonneg A)
    (Ne.symm (mt (frobeniusInner_self_eq_zero A).mp hA))
  exact (mul_pos hc_pos hAA).trans_le (hle A)

end Matrix

/-! ### 2. Self and Cross Branch Gram Messages (`TreeTensor.subtreeEval`) -/

namespace TreeTensorNetwork

section BranchMessages

private lemma pi_val_congr {α : Type*} {r : α → ℕ} (f : (a : α) → Fin (r a))
    {a₁ a₂ : α} (h : a₁ = a₂) : (f a₁).val = (f a₂).val := by subst h; rfl

private lemma pi_sigma_val_congr {α : Type*} {B : α → Type*} {r : (a : α) → B a → ℕ}
    (f : (a : α) → (b : B a) → Fin (r a b)) {a₁ a₂ : α} (ha : a₁ = a₂)
    {b₁ : B a₁} {b₂ : B a₂} (hb : ha ▸ b₁ = b₂) : (f a₁ b₁).val = (f a₂ b₂).val := by
  subst ha; subst hb; rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  {ext : Finset V} {n : ext → ℕ} {rank rank₁ rank₂ : T.edgeSet → ℕ}

/-- Cross-network branch Gram matrix `N₁.crossMsg N₂ hadj` along directed edge `v → q`
(`hadj : T.Adj q v`), summing `N₁.subtreeEval v q * N₂.subtreeEval v q` over `sideExt T ext v q`. -/
noncomputable def TreeTensor.crossMsg (N₁ : TreeTensor T ext n rank₁ ℝ)
    (N₂ : TreeTensor T ext n rank₂ ℝ) {q v : V} (hadj : T.Adj q v) :
    Matrix (Fin (rank₁ ⟨s(q, v), hadj⟩)) (Fin (rank₂ ⟨s(q, v), hadj⟩)) ℝ :=
  Matrix.of fun α α' ↦ ∑ iB : (w : sideExt T ext v q) → Fin (n w.val),
    N₁.subtreeEval v q hadj.symm (adjEdgeCast rank₁ hadj α) iB *
      N₂.subtreeEval v q hadj.symm (adjEdgeCast rank₂ hadj α') iB

theorem TreeTensor.crossMsg_def (N₁ : TreeTensor T ext n rank₁ ℝ)
    (N₂ : TreeTensor T ext n rank₂ ℝ) {q v : V} (hadj : T.Adj q v) :
    N₁.crossMsg N₂ hadj = Matrix.of fun α α' ↦ ∑ iB : (w : sideExt T ext v q) → Fin (n w.val),
      N₁.subtreeEval v q hadj.symm (adjEdgeCast rank₁ hadj α) iB *
        N₂.subtreeEval v q hadj.symm (adjEdgeCast rank₂ hadj α') iB := rfl

@[simp, grind =] theorem TreeTensor.crossMsg_apply (N₁ : TreeTensor T ext n rank₁ ℝ)
    (N₂ : TreeTensor T ext n rank₂ ℝ) {q v : V} (hadj : T.Adj q v)
    (α : Fin (rank₁ ⟨s(q, v), hadj⟩)) (α' : Fin (rank₂ ⟨s(q, v), hadj⟩)) :
    N₁.crossMsg N₂ hadj α α' = ∑ iB : (w : sideExt T ext v q) → Fin (n w.val),
      N₁.subtreeEval v q hadj.symm (adjEdgeCast rank₁ hadj α) iB *
        N₂.subtreeEval v q hadj.symm (adjEdgeCast rank₂ hadj α') iB := rfl

/-- Self branch Gram matrix `N.selfMsg hadj` along directed edge `v → q` (`hadj : T.Adj q v`). -/
noncomputable def TreeTensor.selfMsg (N : TreeTensor T ext n rank ℝ) {q v : V} (hadj : T.Adj q v) :
    Matrix (Fin (rank ⟨s(q, v), hadj⟩)) (Fin (rank ⟨s(q, v), hadj⟩)) ℝ :=
  Matrix.of fun α α' ↦ ∑ iB : (w : sideExt T ext v q) → Fin (n w.val),
    N.subtreeEval v q hadj.symm (adjEdgeCast rank hadj α) iB *
      N.subtreeEval v q hadj.symm (adjEdgeCast rank hadj α') iB

theorem TreeTensor.selfMsg_def (N : TreeTensor T ext n rank ℝ) {q v : V} (hadj : T.Adj q v) :
    N.selfMsg hadj = Matrix.of fun α α' ↦ ∑ iB : (w : sideExt T ext v q) → Fin (n w.val),
      N.subtreeEval v q hadj.symm (adjEdgeCast rank hadj α) iB *
        N.subtreeEval v q hadj.symm (adjEdgeCast rank hadj α') iB := rfl

@[simp, grind =] theorem TreeTensor.selfMsg_apply (N : TreeTensor T ext n rank ℝ) {q v : V}
    (hadj : T.Adj q v) (α α' : Fin (rank ⟨s(q, v), hadj⟩)) :
    N.selfMsg hadj α α' = ∑ iB : (w : sideExt T ext v q) → Fin (n w.val),
      N.subtreeEval v q hadj.symm (adjEdgeCast rank hadj α) iB *
        N.subtreeEval v q hadj.symm (adjEdgeCast rank hadj α') iB := rfl

/-- `TreeTensor.selfMsg` is positive semidefinite as the Gram matrix `Uᴴ * U` of the branch
contraction `subtreeEval`. -/
theorem TreeTensor.selfMsg_posSemidef (N : TreeTensor T ext n rank ℝ) {q v : V}
    (hadj : T.Adj q v) : (N.selfMsg hadj).PosSemidef := by
  let U : Matrix ((w : sideExt T ext v q) → Fin (n w.val)) (Fin (rank ⟨s(q, v), hadj⟩)) ℝ :=
    Matrix.of fun iB α ↦ N.subtreeEval v q hadj.symm (adjEdgeCast rank hadj α) iB
  have hgram : N.selfMsg hadj = Uᴴ * U := by
    ext α α'; simp [TreeTensor.selfMsg_apply, Matrix.mul_apply, U]
  rw [hgram]; exact Matrix.posSemidef_conjTranspose_mul_self U

/-- `TreeTensor.selfMsg` is symmetric. -/
theorem TreeTensor.selfMsg_isSymm (N : TreeTensor T ext n rank ℝ) {q v : V} (hadj : T.Adj q v) :
    (N.selfMsg hadj).IsSymm := (N.selfMsg_posSemidef hadj).isHermitian

private noncomputable def sideExtEquivNodePhysAndChildren (hT : T.IsTree)
    (ext : Finset V) (n : ext → ℕ) {q v : V} (hadj : T.Adj q v) :
    ((w : sideExt T ext v q) → Fin (n w.val)) ≃
      NodePhys ext n v ×
        ((u : {u : V // u ∈ T.neighborSet v \ {q}}) →
          ((w : sideExt T ext u.val v) → Fin (n w.val))) where
  toFun iB := (restrictSideNodePhys ext n v (T.self_mem_edgeSide v q) iB,
    fun u w ↦ iB ⟨w.val, edgeSide_subset_of_adj hT hadj u.property.1 u.property.2 w.property⟩)
  invFun p w := if hwv : w.val.val = v then
      Fin.cast (congrArg n (Subtype.ext hwv.symm))
        (nodePhysEquivOfMem (by rw [← hwv]; exact w.val.property) p.1)
    else let h := existsUnique_child_edgeSide_of_ne hT hadj w.property hwv
      p.2 (Classical.choose h) ⟨w.val, (Classical.choose_spec h).1⟩
  left_inv iB := by
    funext w; refine Fin.ext ?_; by_cases hwv : w.val.val = v
    · simp only [dite_eq_left hwv, Fin.val_cast]
      rw [restrictSideNodePhys_of_mem ext n (T.self_mem_edgeSide v q)
        (by rw [← hwv]; exact w.val.property), Equiv.apply_symm_apply]
      exact pi_val_congr iB (Subtype.ext (Subtype.ext hwv.symm))
    · simp only [dite_eq_right (fun h ↦ (hwv h).elim)]
  right_inv p := by
    refine Prod.ext ?_ (funext fun u ↦ funext fun w ↦ ?_)
    · by_cases hve : v ∈ ext
      · apply (nodePhysEquivOfMem hve).injective; dsimp only
        rw [restrictSideNodePhys_of_mem ext n (T.self_mem_edgeSide v q) hve,
          Equiv.apply_symm_apply]; simp
      · exact (nodePhys_subsingleton_of_notMem hve).elim _ _
    · have hwv : w.val.val ≠ v :=
        fun h ↦ notMem_edgeSide_of_adj hT u.property.1.symm ((congrArg
            (· ∈ T.edgeSide u.val v) h).mp w.property)
      have huniq : Classical.choose (existsUnique_child_edgeSide_of_ne hT hadj
          (edgeSide_subset_of_adj hT hadj u.property.1 u.property.2 w.property) hwv) = u :=
        ((Classical.choose_spec (existsUnique_child_edgeSide_of_ne hT hadj
          (edgeSide_subset_of_adj hT hadj u.property.1 u.property.2 w.property) hwv)).2 u
              w.property).symm
      dsimp only; rw [dite_eq_right (fun h ↦ (hwv h).elim)]
      refine Fin.ext (pi_sigma_val_congr p.2 huniq (Subtype.ext ?_))
      have hsub : ∀ {u₁ u₂ : {u : V // u ∈ T.neighborSet v \ {q}}} (hu : u₁ = u₂)
          (x : sideExt T ext u₁.val v), (hu ▸ x).val = x.val := by rintro _ _ rfl _; rfl
      exact hsub huniq _

/-- Recursive $O(d)$ message-passing identity for `TreeTensor.crossMsg` along `hadj : T.Adj q v`.
-/
theorem TreeTensor.crossMsg_eq_sum [DecidableRel T.Adj] (N₁ : TreeTensor T ext n rank₁ ℝ)
    (N₂ : TreeTensor T ext n rank₂ ℝ) (hT : T.IsTree) {q v : V} (hadj : T.Adj q v)
    (α : Fin (rank₁ ⟨s(q, v), hadj⟩)) (α' : Fin (rank₂ ⟨s(q, v), hadj⟩)) :
    N₁.crossMsg N₂ hadj α α' = ∑ p : NodePhys ext n v,
      ∑ δ₁ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
          Fin (rank₁ (incidentEdge v ⟨u.val, u.property.1⟩)),
        ∑ δ₂ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
            Fin (rank₂ (incidentEdge v ⟨u.val, u.property.1⟩)),
          N₁.core v p (glueIncidenceBond hadj.symm (adjEdgeCast rank₁ hadj α)
              (fun u ↦ adjEdgeCast rank₁ u.property.1 (δ₁ u))) *
            N₂.core v p (glueIncidenceBond hadj.symm (adjEdgeCast rank₂ hadj α')
              (fun u ↦ adjEdgeCast rank₂ u.property.1 (δ₂ u))) *
            ∏ u : {u : V // u ∈ T.neighborSet v \ {q}},
              N₁.crossMsg N₂ u.property.1 (δ₁ u) (δ₂ u) := by
  classical
  let Child := {u : V // u ∈ T.neighborSet v \ {q}}
  let eqv := sideExtEquivNodePhysAndChildren hT ext n hadj
  let e₁ : ((u : Child) → Fin (rank₁ (incidentEdge v ⟨u.val, u.property.1⟩))) ≃
      ((u : Child) →
          Fin (rank₁ ⟨s(u.val, v), ((T.mem_neighborSet v u.val).mp u.property.1).symm⟩)) :=
    Equiv.piCongrRight fun u ↦ adjEdgeCast rank₁ u.property.1
  let e₂ : ((u : Child) → Fin (rank₂ (incidentEdge v ⟨u.val, u.property.1⟩))) ≃
      ((u : Child) →
          Fin (rank₂ ⟨s(u.val, v), ((T.mem_neighborSet v u.val).mp u.property.1).symm⟩)) :=
    Equiv.piCongrRight fun u ↦ adjEdgeCast rank₂ u.property.1
  rw [TreeTensor.crossMsg_apply, ← eqv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp_eq : ∀ iCh, restrictSideNodePhys ext n v (T.self_mem_edgeSide v q)
      (eqv.symm (p, iCh)) = p := fun iCh ↦ by
    change (eqv (eqv.symm (p, iCh))).1 = p; rw [eqv.apply_symm_apply]
  have hiCh_eq : ∀ iCh u, (fun w : sideExt T ext u.val v ↦
      (eqv.symm (p, iCh)) ⟨w.val, edgeSide_subset_of_adj hT hadj u.property.1 u.property.2
          w.property⟩) = iCh u :=
    fun iCh u ↦ by change (eqv (eqv.symm (p, iCh))).2 u = iCh u; rw [eqv.apply_symm_apply]
  have hterm : ∀ iCh, N₁.subtreeEval v q hadj.symm (adjEdgeCast rank₁ hadj α)
        (eqv.symm (p, iCh)) *
      N₂.subtreeEval v q hadj.symm (adjEdgeCast rank₂ hadj α') (eqv.symm (p, iCh)) =
      ∑ δ₁ : (u : Child) → Fin (rank₁ (incidentEdge v ⟨u.val, u.property.1⟩)),
        ∑ δ₂ : (u : Child) → Fin (rank₂ (incidentEdge v ⟨u.val, u.property.1⟩)),
          N₁.core v p (glueIncidenceBond hadj.symm (adjEdgeCast rank₁ hadj α)
              (fun u ↦ adjEdgeCast rank₁ u.property.1 (δ₁ u))) *
            N₂.core v p (glueIncidenceBond hadj.symm (adjEdgeCast rank₂ hadj α')
              (fun u ↦ adjEdgeCast rank₂ u.property.1 (δ₂ u))) *
            ∏ u : Child,
              (N₁.subtreeEval u.val v u.property.1.symm (adjEdgeCast rank₁ u.property.1 (δ₁ u))
                  (iCh u) *
                N₂.subtreeEval u.val v u.property.1.symm (adjEdgeCast rank₂ u.property.1 (δ₂ u))
                    (iCh u)) := by
    intro iCh
    rw [N₁.subtreeEval_eq_sum_prod hT hadj.symm, N₂.subtreeEval_eq_sum_prod hT hadj.symm,
      ← e₁.sum_comp, ← e₂.sum_comp]
    simp_rw [hp_eq, hiCh_eq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ₁ _ ↦ Finset.sum_congr rfl fun δ₂ _ ↦ ?_
    have he₁ : e₁ δ₁ = fun u ↦ adjEdgeCast rank₁ u.property.1 (δ₁ u) := rfl
    have he₂ : e₂ δ₂ = fun u ↦ adjEdgeCast rank₂ u.property.1 (δ₂ u) := rfl
    rw [he₁, he₂, Finset.prod_mul_distrib]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ₁ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ₂ _ ↦ ?_; rw [← Finset.mul_sum]
  exact congrArg (_ * ·) (Fintype.prod_sum fun (u : Child) iB_u ↦
    N₁.subtreeEval u.val v u.property.1.symm (adjEdgeCast rank₁ u.property.1 (δ₁ u)) iB_u *
      N₂.subtreeEval u.val v u.property.1.symm (adjEdgeCast rank₂ u.property.1 (δ₂ u)) iB_u).symm

/-- Leaf base case of `TreeTensor.crossMsg` when `T.degree v = 1`. -/
theorem TreeTensor.crossMsg_of_degree_eq_one [DecidableRel T.Adj] (N₁ : TreeTensor T ext n rank₁ ℝ)
    (N₂ : TreeTensor T ext n rank₂ ℝ) (hT : T.IsTree) {q v : V} (hadj : T.Adj q v)
    (hdeg : T.degree v = 1) (α : Fin (rank₁ ⟨s(q, v), hadj⟩))
    (α' : Fin (rank₂ ⟨s(q, v), hadj⟩)) :
    N₁.crossMsg N₂ hadj α α' = ∑ p : NodePhys ext n v,
      N₁.core v p (leafIncidenceBond hadj.symm hdeg (adjEdgeCast rank₁ hadj α)) *
        N₂.core v p (leafIncidenceBond hadj.symm hdeg (adjEdgeCast rank₂ hadj α')) := by
  classical
  have hempty : IsEmpty {u : V // u ∈ T.neighborSet v \ {q}} := ⟨fun ⟨u, hvu, huq⟩ ↦
    huq ((SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg).unique hvu hadj.symm)⟩
  let eqv := sideExtEquivNodePhysAndChildren hT ext n hadj
  rw [TreeTensor.crossMsg_apply, ← eqv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsub : Subsingleton ((u : {u : V // u ∈ T.neighborSet v \ {q}}) →
      ((w : sideExt T ext u.val v) → Fin (n w.val))) :=
    ⟨fun _ _ ↦ funext fun u ↦ (hempty.false u).elim⟩
  let i₀ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
      ((w : sideExt T ext u.val v) → Fin (n w.val)) := fun u ↦ (hempty.false u).elim
  rw [Fintype.sum_subsingleton _ i₀]
  have hp_eq : restrictSideNodePhys ext n v (T.self_mem_edgeSide v q)
      (eqv.symm (p, i₀)) = p := by
    change (eqv (eqv.symm (p, i₀))).1 = p; rw [eqv.apply_symm_apply]
  rw [N₁.subtreeEval_of_degree_eq_one hT hadj.symm hdeg,
    N₂.subtreeEval_of_degree_eq_one hT hadj.symm hdeg, hp_eq]

/-- Recursive $O(d)$ message-passing identity for `TreeTensor.selfMsg` along `hadj : T.Adj q v`. -/
theorem TreeTensor.selfMsg_eq_sum [DecidableRel T.Adj] (N : TreeTensor T ext n rank ℝ)
    (hT : T.IsTree) {q v : V} (hadj : T.Adj q v) (α α' : Fin (rank ⟨s(q, v), hadj⟩)) :
    N.selfMsg hadj α α' = ∑ p : NodePhys ext n v,
      ∑ δ₁ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
          Fin (rank (incidentEdge v ⟨u.val, u.property.1⟩)),
        ∑ δ₂ : (u : {u : V // u ∈ T.neighborSet v \ {q}}) →
            Fin (rank (incidentEdge v ⟨u.val, u.property.1⟩)),
          N.core v p (glueIncidenceBond hadj.symm (adjEdgeCast rank hadj α)
              (fun u ↦ adjEdgeCast rank u.property.1 (δ₁ u))) *
            N.core v p (glueIncidenceBond hadj.symm (adjEdgeCast rank hadj α')
              (fun u ↦ adjEdgeCast rank u.property.1 (δ₂ u))) *
            ∏ u : {u : V // u ∈ T.neighborSet v \ {q}}, N.selfMsg u.property.1 (δ₁ u) (δ₂ u) :=
  TreeTensor.crossMsg_eq_sum N N hT hadj α α'

/-- Leaf base case of `TreeTensor.selfMsg` when `T.degree v = 1`. -/
theorem TreeTensor.selfMsg_of_degree_eq_one [DecidableRel T.Adj] (N : TreeTensor T ext n rank ℝ)
    (hT : T.IsTree) {q v : V} (hadj : T.Adj q v) (hdeg : T.degree v = 1)
    (α α' : Fin (rank ⟨s(q, v), hadj⟩)) :
    N.selfMsg hadj α α' = ∑ p : NodePhys ext n v,
      N.core v p (leafIncidenceBond hadj.symm hdeg (adjEdgeCast rank hadj α)) *
        N.core v p (leafIncidenceBond hadj.symm hdeg (adjEdgeCast rank hadj α')) :=
  TreeTensor.crossMsg_of_degree_eq_one N N hT hadj hdeg α α'

/-- Incident cross-message matrix family at vertex `q`, indexed by `e : T.incidenceSet q`. -/
noncomputable def TreeTensor.incidentCrossMsgs (N₁ : TreeTensor T ext n rank₁ ℝ)
    (N₂ : TreeTensor T ext n rank₂ ℝ) (q : V) (e : T.incidenceSet q) :
    Matrix (Fin (rank₁ ⟨e.val, e.property.1⟩)) (Fin (rank₂ ⟨e.val, e.property.1⟩)) ℝ :=
  let h := Subtype.ext (incidentEdge_otherVertex q e).symm
  (N₁.crossMsg N₂ (otherVertex q e).property).submatrix
    (Fin.cast (congrArg rank₁ h)) (Fin.cast (congrArg rank₂ h))

theorem TreeTensor.incidentCrossMsgs_def (N₁ : TreeTensor T ext n rank₁ ℝ)
    (N₂ : TreeTensor T ext n rank₂ ℝ) (q : V) (e : T.incidenceSet q) :
    N₁.incidentCrossMsgs N₂ q e = (N₁.crossMsg N₂ (otherVertex q e).property).submatrix
      (Fin.cast (congrArg rank₁ (Subtype.ext (incidentEdge_otherVertex q e).symm)))
      (Fin.cast (congrArg rank₂ (Subtype.ext (incidentEdge_otherVertex q e).symm))) := rfl

@[simp, grind =] theorem TreeTensor.incidentCrossMsgs_apply (N₁ : TreeTensor T ext n rank₁ ℝ)
    (N₂ : TreeTensor T ext n rank₂ ℝ) (q : V)
    (e : T.incidenceSet q) (α : Fin (rank₁ ⟨e.val, e.property.1⟩)) (α' : Fin
        (rank₂ ⟨e.val, e.property.1⟩)) :
    N₁.incidentCrossMsgs N₂ q e α α' = N₁.crossMsg N₂ (otherVertex q e).property
      (Fin.cast (congrArg rank₁ (Subtype.ext (incidentEdge_otherVertex q e).symm)) α)
      (Fin.cast (congrArg rank₂ (Subtype.ext (incidentEdge_otherVertex q e).symm)) α') := rfl

/-- Incident self-message matrix family at vertex `q`, indexed by `e : T.incidenceSet q`. -/
noncomputable def TreeTensor.incidentSelfMsgs (N : TreeTensor T ext n rank ℝ) (q : V)
    (e : T.incidenceSet q) :
    Matrix (Fin (rank ⟨e.val, e.property.1⟩)) (Fin (rank ⟨e.val, e.property.1⟩)) ℝ :=
  let h := Subtype.ext (incidentEdge_otherVertex q e).symm
  (N.selfMsg (otherVertex q e).property).submatrix
    (Fin.cast (congrArg rank h)) (Fin.cast (congrArg rank h))

theorem TreeTensor.incidentSelfMsgs_def (N : TreeTensor T ext n rank ℝ) (q : V)
    (e : T.incidenceSet q) :
    N.incidentSelfMsgs q e = (N.selfMsg (otherVertex q e).property).submatrix
      (Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q e).symm)))
      (Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q e).symm))) := rfl

@[simp, grind =] theorem TreeTensor.incidentSelfMsgs_apply (N : TreeTensor T ext n rank ℝ)
    (q : V) (e : T.incidenceSet q) (α α' : Fin (rank ⟨e.val, e.property.1⟩)) :
    N.incidentSelfMsgs q e α α' = N.selfMsg (otherVertex q e).property
      (Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q e).symm)) α)
      (Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q e).symm)) α') := rfl

/-- Every matrix in `N.incidentSelfMsgs q` is positive semidefinite. -/
theorem TreeTensor.incidentSelfMsgs_posSemidef (N : TreeTensor T ext n rank ℝ) (q : V)
    (e : T.incidenceSet q) : (N.incidentSelfMsgs q e).PosSemidef :=
  (N.selfMsg_posSemidef (otherVertex q e).property).submatrix _

/-- Every matrix in `N.incidentSelfMsgs q` is symmetric. -/
theorem TreeTensor.incidentSelfMsgs_isSymm (N : TreeTensor T ext n rank ℝ) (q : V)
    (e : T.incidenceSet q) : (N.incidentSelfMsgs q e).IsSymm :=
  (N.incidentSelfMsgs_posSemidef q e).isHermitian

end BranchMessages

/-! ### 3. Global Inner-Product Reductions and Single-Core Replacement -/

section InnerProductReductions

variable {V : Type*} {T : SimpleGraph V} [DecidableEq V] {ext : Finset V} {n : ext → ℕ}
  {rank rank₁ rank₂ : T.edgeSet → ℕ}

/-- Replace the local core of `N` at vertex `q₀` with `Gq`, keeping all other cores unchanged. -/
def TreeTensor.replaceCore {R : Type*} (N : TreeTensor T ext n rank R) (q₀ : V)
    (Gq : NodePhys ext n q₀ → ((e : T.incidenceSet q₀) → Fin (rank ⟨e.val, e.property.1⟩)) → R) :
    TreeTensor T ext n rank R :=
  TreeTensor.ofCore fun q ↦ if h : q = q₀ then h.symm ▸ Gq else N.core q

theorem TreeTensor.replaceCore_def {R : Type*} (N : TreeTensor T ext n rank R) (q₀ : V)
    (Gq : NodePhys ext n q₀ → ((e : T.incidenceSet q₀) → Fin (rank ⟨e.val, e.property.1⟩)) → R) :
    N.replaceCore q₀ Gq =
      TreeTensor.ofCore fun q ↦ if h : q = q₀ then h.symm ▸ Gq else N.core q := rfl

@[simp, grind =] theorem TreeTensor.replaceCore_core_same {R : Type*}
    (N : TreeTensor T ext n rank R) (q₀ : V)
    (Gq : NodePhys ext n q₀ → ((e : T.incidenceSet q₀) → Fin (rank ⟨e.val, e.property.1⟩)) → R) :
    (N.replaceCore q₀ Gq).core q₀ = Gq := by
  ext p β; simp [TreeTensor.replaceCore_def]

@[simp, grind =] theorem TreeTensor.replaceCore_core_ne {R : Type*}
    (N : TreeTensor T ext n rank R) {q₀ q : V} (hq : q ≠ q₀)
    (Gq : NodePhys ext n q₀ → ((e : T.incidenceSet q₀) → Fin (rank ⟨e.val, e.property.1⟩)) → R) :
    (N.replaceCore q₀ Gq).core q = N.core q := by
  ext p β; simp [TreeTensor.replaceCore_def, hq]

variable [Fintype V]

/-- **Bilinear Global Inner-Product Reduction** around any vertex `q` via
`TreeTensor.incidentCrossMsgs`. -/
theorem TreeTensor.frobeniusInner_eval_eq [DecidableRel T.Adj] (N₁ : TreeTensor T ext n rank₁ ℝ)
    (N₂ : TreeTensor T ext n rank₂ ℝ) (hT : T.IsTree) (q : V) :
    Matrix.frobeniusInner N₁.eval N₂.eval = ∑ p : NodePhys ext n q, Matrix.frobeniusInner
      (N₁.core q p) (Matrix.multilinearContract (N₁.incidentCrossMsgs N₂ q) (N₂.core q p)) := by
  classical
  let eqv : ((w : ext) → Fin (n w)) ≃ NodePhys ext n q ×
      ((v : T.neighborSet q) → ((w : sideExt T ext v.val q) → Fin (n w.val))) :=
    starPiEquiv hT ext (fun w ↦ Fin (n w)) q
  let hadj : ∀ v : T.neighborSet q, T.Adj q v.val :=
    fun v ↦ (SimpleGraph.mem_neighborSet _ _ _).mp v.property
  rw [Matrix.frobeniusInner_def, ← eqv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp_eq : ∀ iB, restrictNodePhys ext n q (eqv.symm (p, iB)) = p := fun iB ↦ by
    by_cases hq : q ∈ ext
    · apply (nodePhysEquivOfMem hq).injective
      rw [restrictNodePhys_of_mem hq, Equiv.apply_symm_apply]
      have hdite : ∀ (f : q ∈ ext → ((u : ext) → Fin (n u)))
          (g : q ∉ ext → ((u : ext) → Fin (n u))),
          (if hk : q ∈ ext then f hk else g hk) = f hq := fun _ _ ↦ dite_eq_left hq
      change (if hk : q ∈ ext then
          spliceStarExt hT (Y := fun w ↦ Fin (n w)) ⟨q, hk⟩ (cast (dite_eq_left hk) p) iB
        else spliceStarInt hT (Y := fun w ↦ Fin (n w)) ⟨q, hk⟩ iB) ⟨q, hq⟩ =
        cast (dite_eq_left hq) p
      rw [hdite]; exact spliceStarExt_self hT ⟨q, hq⟩ _ _
    · exact (nodePhys_subsingleton_of_notMem hq).elim _ _
  have hiB_eq : ∀ iB v, restrictSide (T := T) (Vext := ext) v.val q (eqv.symm (p, iB)) = iB v :=
    fun iB v ↦ congrFun (congrArg Prod.snd (eqv.apply_symm_apply (p, iB))) v
  have hterm : ∀ iB, N₁.eval (eqv.symm (p, iB)) * N₂.eval (eqv.symm (p, iB)) =
      ∑ β₁ : (e : T.incidenceSet q) → Fin (rank₁ ⟨e.val, e.property.1⟩),
        ∑ β₂ : (e : T.incidenceSet q) → Fin (rank₂ ⟨e.val, e.property.1⟩),
          N₁.core q p β₁ * N₂.core q p β₂ * ∏ v : T.neighborSet q,
            (N₁.subtreeEval v.val q (hadj v).symm (Fin.cast (congrArg rank₁
                (Subtype.ext Sym2.eq_swap)) (β₁ ((incidenceEquivNeighbor q).symm v))) (iB v) *
              N₂.subtreeEval v.val q (hadj v).symm (Fin.cast (congrArg rank₂
                (Subtype.ext Sym2.eq_swap)) (β₂ ((incidenceEquivNeighbor q).symm v))) (iB v)) := by
    intro iB; rw [N₁.eval_eq_sum_node_prod_subtreeEval_neighbor hT q,
      N₂.eval_eq_sum_node_prod_subtreeEval_neighbor hT q]
    simp_rw [TreeTensor.nodeCoreEval_apply, hp_eq, hiB_eq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ ?_
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  simp_rw [Matrix.frobeniusInner_def, Matrix.multilinearContract_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β₁ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
  let f₁ (v : T.neighborSet q) : Fin (rank₁ ⟨s(v.val, q), (hadj v).symm⟩) := Fin.cast
    (congrArg rank₁ (Subtype.ext Sym2.eq_swap)) (β₁ ((incidenceEquivNeighbor q).symm v))
  let f₂ (v : T.neighborSet q) : Fin (rank₂ ⟨s(v.val, q), (hadj v).symm⟩) := Fin.cast
    (congrArg rank₂ (Subtype.ext Sym2.eq_swap)) (β₂ ((incidenceEquivNeighbor q).symm v))
  have hprod_eq : (∑ iB : (v : T.neighborSet q) → ((w : sideExt T ext v.val q) → Fin (n w.val)),
        ∏ v : T.neighborSet q, N₁.subtreeEval v.val q (hadj v).symm (f₁ v) (iB v) *
          N₂.subtreeEval v.val q (hadj v).symm (f₂ v) (iB v)) =
      ∏ e : T.incidenceSet q, N₁.incidentCrossMsgs N₂ q e (β₁ e) (β₂ e) := by
    rw [(Fintype.prod_sum fun (v : T.neighborSet q) iB_v ↦
      N₁.subtreeEval v.val q (hadj v).symm (f₁ v) iB_v *
        N₂.subtreeEval v.val q (hadj v).symm (f₂ v) iB_v).symm,
      ← (incidenceEquivNeighbor q).prod_comp]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [TreeTensor.incidentCrossMsgs_apply]; erw [TreeTensor.crossMsg_apply]
    refine Finset.sum_congr rfl fun iB_e _ ↦ ?_
    congr 1
    · congr 1; exact Fin.ext (congrArg (fun x : T.incidenceSet q ↦ (β₁ x).val)
        ((incidenceEquivNeighbor q).symm_apply_apply e))
    · congr 1; exact Fin.ext (congrArg (fun x : T.incidenceSet q ↦ (β₂ x).val)
        ((incidenceEquivNeighbor q).symm_apply_apply e))
  rw [← Finset.mul_sum]; change N₁.core q p β₁ * N₂.core q p β₂ * ∑ iB, _ = _; rw [hprod_eq]; ring

/-- **Quadratic Self Inner-Product Reduction** around any vertex `q`. -/
theorem TreeTensor.frobeniusInner_eval_self_eq [DecidableRel T.Adj] (N : TreeTensor T ext n rank ℝ)
    (hT : T.IsTree) (q : V) :
    Matrix.frobeniusInner N.eval N.eval = ∑ p : NodePhys ext n q,
      Matrix.frobeniusInner (N.core q p)
        (Matrix.multilinearContract (N.incidentSelfMsgs q) (N.core q p)) :=
  N.frobeniusInner_eval_eq N hT q

/-- Replacing the core at `q` leaves `TreeTensor.subtreeEval` toward `q` unchanged. -/
theorem TreeTensor.subtreeEval_replaceCore_eq {R : Type*} [CommSemiring R]
    (N : TreeTensor T ext n rank R) (hT : T.IsTree) {q v : V} (hvq : T.Adj v q)
    (Gq : NodePhys ext n q → ((e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) → R)
    (γ : Fin (rank ⟨s(v, q), hvq⟩)) (i_sub : (w : sideExt T ext v q) → Fin (n w.val)) :
    (N.replaceCore q Gq).subtreeEval v q hvq γ i_sub = N.subtreeEval v q hvq γ i_sub :=
  TreeTensor.subtreeEval_eq_of_core_eqOn hvq
    (fun _ hw ↦ TreeTensor.replaceCore_core_ne N
      (fun heq ↦ notMem_edgeSide_of_adj hT hvq ((congrArg (· ∈ T.edgeSide v q) heq).mp hw)) Gq)
    γ i_sub

/-- Replacing the core at `q` leaves `TreeTensor.incidentCrossMsgs` at `q` unchanged. -/
theorem TreeTensor.incidentCrossMsgs_replaceCore_eq (N₁ : TreeTensor T ext n rank₁ ℝ)
    (N₂ : TreeTensor T ext n rank₂ ℝ) (hT : T.IsTree) (q : V)
    (Gq : NodePhys ext n q → ((e : T.incidenceSet q) → Fin (rank₁ ⟨e.val, e.property.1⟩)) → ℝ) :
    (N₁.replaceCore q Gq).incidentCrossMsgs N₂ q = N₁.incidentCrossMsgs N₂ q := by
  ext e α α'; simp only [TreeTensor.incidentCrossMsgs_apply]
  exact Finset.sum_congr rfl fun iB _ ↦ by
    rw [N₁.subtreeEval_replaceCore_eq hT (otherVertex q e).property.symm Gq]

/-- Replacing the core at `q` leaves `TreeTensor.incidentSelfMsgs` at `q` unchanged. -/
theorem TreeTensor.incidentSelfMsgs_replaceCore_eq (N : TreeTensor T ext n rank ℝ) (hT : T.IsTree)
    (q : V) (Gq : NodePhys ext n q → ((e : T.incidenceSet q) →
        Fin (rank ⟨e.val, e.property.1⟩)) → ℝ) :
    (N.replaceCore q Gq).incidentSelfMsgs q = N.incidentSelfMsgs q := by
  ext e α α'; simp only [TreeTensor.incidentSelfMsgs_apply]
  exact Finset.sum_congr rfl fun iB _ ↦ by
    simp_rw [N.subtreeEval_replaceCore_eq hT (otherVertex q e).property.symm Gq]

end InnerProductReductions

/-! ### 4. Concrete `pathGraph 2` Message Witnesses -/

section Witnesses

private lemma finTwo_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-- Explicit identity TTN witness on `SimpleGraph.pathGraph 2` for branch message computations. -/
noncomputable def localIdTTN :
    TreeTensor (SimpleGraph.pathGraph 2) Finset.univ (fun _ ↦ 2) (fun _ ↦ 2) ℝ :=
  TreeTensor.ofCore fun q p β ↦ if p = (nodePhysEquivOfMem (Finset.mem_univ q)).symm
      (β ⟨s(0, 1), by simp [SimpleGraph.pathGraph_adj], by fin_cases q <;> decide⟩) then 1 else 0

/-- For `localIdTTN` on `SimpleGraph.pathGraph 2`, `selfMsg` along `0 ~ 1` is `1` and `PosDef`. -/
theorem selfMsg_localIdTTN_zero_one :
    let hadj : (SimpleGraph.pathGraph 2).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
    localIdTTN.selfMsg hadj = 1 ∧ (localIdTTN.selfMsg hadj).PosDef := by
  intro hadj
  have htree : (SimpleGraph.pathGraph 2).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hdeg : (SimpleGraph.pathGraph 2).degree 1 = 1 := by decide
  let eqv : ((w : sideExt (SimpleGraph.pathGraph 2) Finset.univ 1 0) → Fin 2) ≃ Fin 2 :=
    ⟨fun iB ↦ iB ⟨⟨1, Finset.mem_univ 1⟩, SimpleGraph.self_mem_edgeSide _ 1 0⟩, fun a _ ↦ a,
     fun iB ↦ funext fun ⟨⟨w, _⟩, hws⟩ ↦ by
       have hw1 : w = 1 := (finTwo_cases w).resolve_left
         (fun h ↦ notMem_edgeSide_of_adj htree hadj.symm
           ((congrArg (· ∈ (SimpleGraph.pathGraph 2).edgeSide 1 0) h).mp hws))
       subst hw1; rfl,
     fun _ ↦ rfl⟩
  have hself : localIdTTN.selfMsg hadj = 1 := by
    ext α α'; rw [TreeTensor.selfMsg_apply, ← eqv.symm.sum_comp]
    have hterm : ∀ a : Fin 2, localIdTTN.subtreeEval 1 0 hadj.symm
          (adjEdgeCast (fun _ ↦ 2) hadj α) (eqv.symm a) *
          localIdTTN.subtreeEval 1 0 hadj.symm
            (adjEdgeCast (fun _ ↦ 2) hadj α') (eqv.symm a) =
        (if a = α then (1 : ℝ) else 0) * (if a = α' then 1 else 0) := fun a ↦ by
      rw [localIdTTN.subtreeEval_of_degree_eq_one htree hadj.symm hdeg,
        localIdTTN.subtreeEval_of_degree_eq_one htree hadj.symm hdeg]
      have ha : restrictSideNodePhys Finset.univ (fun _ ↦ 2) 1
          (SimpleGraph.self_mem_edgeSide _ 1 0) (eqv.symm a) =
          (nodePhysEquivOfMem (Finset.mem_univ 1)).symm a := by
        rw [restrictSideNodePhys_of_mem Finset.univ (fun _ ↦ 2)
          (SimpleGraph.self_mem_edgeSide _ 1 0) (Finset.mem_univ 1)]; rfl
      rw [ha]; simp [localIdTTN, eq_comm, Fin.ext_iff]
    simp_rw [hterm, Fin.sum_univ_two]; fin_cases α <;> fin_cases α' <;> simp
  exact ⟨hself, hself ▸ Matrix.PosDef.one⟩

/-- Global inner-product reduction of `pathTwoIdTTN` around vertex `0` yields value `2`. -/
theorem frobeniusInner_eval_pathTwoIdTTN :
    ∑ p : NodePhys (Finset.univ : Finset (Fin 2)) (fun _ ↦ 2) (0 : Fin 2),
      Matrix.frobeniusInner (pathTwoIdTTN.core 0 p)
        (Matrix.multilinearContract (pathTwoIdTTN.incidentSelfMsgs 0)
          (pathTwoIdTTN.core 0 p)) = 2 := by
  have htree : (SimpleGraph.pathGraph 2).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  rw [← pathTwoIdTTN.frobeniusInner_eval_self_eq htree 0, Matrix.frobeniusInner_def]
  simp_rw [eval_pathTwoIdTTN]
  let eqv : ((q : (Finset.univ : Finset (Fin 2))) → Fin 2) ≃ Fin 2 × Fin 2 :=
    ⟨fun i ↦ (i ⟨0, Finset.mem_univ 0⟩, i ⟨1, Finset.mem_univ 1⟩),
     fun p q ↦ if q.val = 0 then p.1 else p.2,
     fun i ↦ funext fun ⟨q, _⟩ ↦ by fin_cases q <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  have heqv0 : ∀ p : Fin 2 × Fin 2, eqv.symm p ⟨0, Finset.mem_univ 0⟩ = p.1 := fun _ ↦ rfl
  have heqv1 : ∀ p : Fin 2 × Fin 2, eqv.symm p ⟨1, Finset.mem_univ 1⟩ = p.2 := fun _ ↦ rfl
  simp only [heqv0, heqv1, Fin.sum_univ_two]; norm_num

end Witnesses

end TreeTensorNetwork
