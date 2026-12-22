module

public import PaperLib.Analysis.OperatorAlgebraClassification.BottIdempotent
public import PaperLib.Analysis.OperatorAlgebraClassification.OrderedK0

/-!
# Unital Bott Loop Homomorphism and Surjectivity onto $\ker(K_1(\mathrm{ev}_0))$

Constructs the Bott unitary and Bott loop homomorphism for any unital $C^*$-algebra $R$:
1. `bottUnitary p hp`: the unitary loop $t \mapsto (1 - p) + e^{2\pi i t} p$ in
   $\mathcal{U}(\mathrm{M}_n(\mathrm{UnitalLoop}\, R))$.
2. Algebraic stability under block sums, padding, and Murray–von Neumann / `StablyEquiv`
   equivalence via the explicit $2N \times 2N$ intertwining unitary
   $W = \begin{pmatrix} w & 1 - q \\ 1 - p & w^* \end{pmatrix}$.
3. `unitalBottLoop : StarProjection.OrderedK0 R →+ K1Group (UnitalLoop R)`, naturality
   (`unitalBottLoop_natural`), vanishing under `evalZero` (`map_evalZero_comp_unitalBottLoop`),
   and surjectivity onto $\ker(K_1(\mathrm{ev}_0))$ (`unitalBottLoop_surjective_ker_evalZero`).

## Main declarations

* Bott unitaries and algebraic invariance: `bottUnitary`, `bottUnitary_apply`,
  `bottUnitary_one_eq_circlePhaseUnitary`, `bottUnitary_zero_eq_one`, `bottUnitary_finBlockDiag`,
  `k1OfUnitary_bottUnitary_pad`, `k1OfUnitary_bottUnitary_castSize`,
  `k1OfUnitary_bottUnitary_eq_of_murrayVonNeumannEquiv`,
  `k1OfUnitary_bottUnitary_eq_of_stablyEquiv`.
* Unital Bott loop homomorphism: `unitalBottLoopMonoidHom`, `unitalBottLoop`,
  `unitalBottLoop_k0OfProj`, `unitalBottLoop_natural`, `map_evalZero_comp_unitalBottLoop`,
  `unitalBottLoop_surjective_ker_evalZero`.
-/

@[expose] public section

open scoped CStarAlgebra Topology Matrix

namespace CStarAlgebra

section UnitalBottLoop

/-- The Bott unitary loop associated with a matrix $*$-projection $p \in \mathrm{M}_n(R)$:
$t \mapsto (1 - p) + e^{2\pi i t} p$. -/
noncomputable def bottUnitary {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {n : ℕ} (p : Matrix (Fin n) (Fin n) R) (hp : IsStarProjection p) :
    unitary (CStarMatrix (Fin n) (Fin n) (UnitalLoop R)) :=
  ⟨(UnitalLoop.matrixEquiv n R).symm (linearLoop (CStarMatrix.ofMatrix p)), by
    let P : CStarMatrix (Fin n) (Fin n) R := CStarMatrix.ofMatrix p
    have hP : IsStarProjection P :=
      ⟨by
          change CStarMatrix.ofMatrix (p * p) = CStarMatrix.ofMatrix p
          rw [hp.isIdempotentElem.eq],
       by
          change CStarMatrix.ofMatrix (star p) = CStarMatrix.ofMatrix p
          rw [hp.isSelfAdjoint.star_eq]⟩
    have hst : star (linearLoop P) =
        UnitalLoop.mk ⟨fun t ↦ (1 - P) + (circlePhase (t : ℝ))⁻¹ • P,
          continuous_const.add
            (((continuous_circlePhase.inv₀ circlePhase_ne_zero).comp
              continuous_subtypeVal).smul continuous_const)⟩
          (by
            change (1 - P) + (circlePhase (0 : ℝ))⁻¹ • P =
              (1 - P) + (circlePhase (1 : ℝ))⁻¹ • P
            simp) := by
      refine UnitalLoop.ext fun t ↦ ?_
      change star ((1 - P) + circlePhase (t : ℝ) • P) =
        (1 - P) + (circlePhase (t : ℝ))⁻¹ • P
      rw [star_add, star_sub, star_one, star_smul, hP.isSelfAdjoint.star_eq, star_circlePhase,
        circlePhase_neg]
    have h1 : star (linearLoop P) * linearLoop P = 1 := by
      refine UnitalLoop.ext fun t ↦ ?_
      rw [UnitalLoop.toContinuousMap_mul, mul_apply, hst,
        UnitalLoop.toContinuousMap_mk, ContinuousMap.coe_mk, linearLoop_apply,
        UnitalLoop.toContinuousMap_one, one_apply]
      have hz := circlePhase_ne_zero (t : ℝ)
      calc ((1 - P) + (circlePhase (t : ℝ))⁻¹ • P) * ((1 - P) + circlePhase (t : ℝ) • P)
          = (1 - P) * (1 - P) + circlePhase (t : ℝ) • ((1 - P) * P) +
              (circlePhase (t : ℝ))⁻¹ • (P * (1 - P)) +
              ((circlePhase (t : ℝ))⁻¹ * circlePhase (t : ℝ)) • (P * P) := by
            rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm]
            abel
        _ = (1 - P) + 0 + 0 + (1 : ℂ) • P := by
            rw [hP.one_sub.isIdempotentElem.eq, hP.one_sub_mul_self, hP.mul_one_sub_self,
              hP.isIdempotentElem.eq, inv_mul_cancel₀ hz, smul_zero, smul_zero]
        _ = 1 := by rw [add_zero, add_zero, one_smul]; abel
    have h2 : linearLoop P * star (linearLoop P) = 1 := by
      refine UnitalLoop.ext fun t ↦ ?_
      simp only [UnitalLoop.toContinuousMap_mul, mul_apply, hst,
        UnitalLoop.toContinuousMap_mk, ContinuousMap.coe_mk, linearLoop_apply,
        UnitalLoop.toContinuousMap_one, one_apply]
      have hz := circlePhase_ne_zero (t : ℝ)
      calc ((1 - P) + circlePhase (t : ℝ) • P) * ((1 - P) + (circlePhase (t : ℝ))⁻¹ • P)
          = (1 - P) * (1 - P) + (circlePhase (t : ℝ))⁻¹ • ((1 - P) * P) +
              circlePhase (t : ℝ) • (P * (1 - P)) +
              (circlePhase (t : ℝ) * (circlePhase (t : ℝ))⁻¹) • (P * P) := by
            rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm]
            abel
        _ = (1 - P) + 0 + 0 + (1 : ℂ) • P := by
            rw [hP.one_sub.isIdempotentElem.eq, hP.one_sub_mul_self, hP.mul_one_sub_self,
              hP.isIdempotentElem.eq, mul_inv_cancel₀ hz, smul_zero, smul_zero]
        _ = 1 := by rw [add_zero, add_zero, one_smul]; abel
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · rw [← map_star, ← map_mul, h1, map_one]
    · rw [← map_star, ← map_mul, h2, map_one]⟩

/-- Entrywise evaluation of `bottUnitary p hp` at $t \in [0, 1]$. -/
theorem bottUnitary_apply {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {n : ℕ} (p : Matrix (Fin n) (Fin n) R) (hp : IsStarProjection p) (i j : Fin n)
    (t : unitInterval) :
    ((bottUnitary p hp : CStarMatrix (Fin n) (Fin n) (UnitalLoop R)) i j).toContinuousMap t =
      (if i = j then (1 : R) else 0) - p i j + circlePhase (t : ℝ) • p i j := by
  change (linearLoop (CStarMatrix.ofMatrix p)).toContinuousMap t i j = _
  rw [linearLoop_apply]
  change ((1 : CStarMatrix (Fin n) (Fin n) R) - CStarMatrix.ofMatrix p +
    circlePhase (t : ℝ) • CStarMatrix.ofMatrix p) i j = _
  simp [CStarMatrix.one_apply]

/-- The Bott unitary of the identity projection $I_n$ equals `circlePhaseUnitary n R`. -/
theorem bottUnitary_one_eq_circlePhaseUnitary (n : ℕ) (R : Type*) [CStarAlgebra R]
    [PartialOrder R] [StarOrderedRing R] :
    bottUnitary (1 : Matrix (Fin n) (Fin n) R) (.one _) = circlePhaseUnitary n R := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ UnitalLoop.ext fun t ↦ ?_)
  rw [bottUnitary_apply]
  change (if i = j then (1 : R) else 0) - (1 : Matrix (Fin n) (Fin n) R) i j +
      circlePhase (t : ℝ) • (1 : Matrix (Fin n) (Fin n) R) i j =
    (Matrix.diagonal (fun _ : Fin n ↦ circlePhaseLoop R) i j).toContinuousMap t
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    simp only [↓reduceIte, Matrix.one_apply_eq, sub_self, zero_add]
    rfl
  · simp [hij]

/-- The Bott unitary of the zero projection $0 \in \mathrm{M}_n(R)$ is the identity unitary. -/
theorem bottUnitary_zero_eq_one (n : ℕ) (R : Type*) [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] :
    bottUnitary (0 : Matrix (Fin n) (Fin n) R) (.zero _) = 1 := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ UnitalLoop.ext fun t ↦ ?_)
  rw [bottUnitary_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The Bott unitary sends block-diagonal sums of projections to block-diagonal unitaries. -/
theorem bottUnitary_finBlockDiag {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {m n : ℕ} {p : Matrix (Fin m) (Fin m) R} {q : Matrix (Fin n) (Fin n) R}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    bottUnitary (Matrix.finBlockDiag p q)
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp hq) =
      blockDiagUnitary (bottUnitary p hp) (bottUnitary q hq) := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ UnitalLoop.ext fun t ↦ ?_)
  rw [bottUnitary_apply]
  change (if i = j then (1 : R) else 0) - Matrix.finBlockDiag p q i j +
      circlePhase (t : ℝ) • Matrix.finBlockDiag p q i j =
    (Matrix.finBlockDiag
      (CStarMatrix.ofMatrix.symm
        (bottUnitary p hp : CStarMatrix (Fin m) (Fin m) (UnitalLoop R)))
      (CStarMatrix.ofMatrix.symm
        (bottUnitary q hq : CStarMatrix (Fin n) (Fin n) (UnitalLoop R)))
      i j).toContinuousMap t
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd]
    have heq : (Fin.castAdd n i₁ = Fin.castAdd n j₁) ↔ (i₁ = j₁) :=
      ⟨fun h ↦ Fin.castAdd_injective m n h, fun h ↦ congrArg _ h⟩
    simp only [heq]
    exact (bottUnitary_apply p hp i₁ j₁ t).symm
  · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_castAdd_natAdd]
    have hne : Fin.castAdd n i₁ ≠ Fin.natAdd m j₂ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.finBlockDiag_natAdd_castAdd]
    have hne : Fin.natAdd m i₂ ≠ Fin.castAdd n j₁ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.finBlockDiag_natAdd_natAdd]
    have heq : (Fin.natAdd m i₂ = Fin.natAdd m j₂) ↔ (i₂ = j₂) :=
      ⟨fun h ↦ Fin.natAdd_injective n m h, fun h ↦ congrArg _ h⟩
    simp only [heq]
    exact (bottUnitary_apply q hq i₂ j₂ t).symm

/-- Padding a matrix projection by zeros preserves the `K1Group` class of its Bott unitary. -/
theorem k1OfUnitary_bottUnitary_pad {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] (P : StarProjection.MatrixProjection R) (k : ℕ) :
    k1OfUnitary (bottUnitary (P.pad k).proj (P.pad k).isStarProjection) =
      k1OfUnitary (bottUnitary P.proj P.isStarProjection) := by
  change k1OfUnitary (bottUnitary (Matrix.finBlockDiag P.proj (0 : Matrix (Fin k) (Fin k) R))
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag P.isStarProjection
        (.zero _))) =
    k1OfUnitary (bottUnitary P.proj P.isStarProjection)
  rw [bottUnitary_finBlockDiag P.isStarProjection (.zero _),
    k1OfUnitary_blockDiag, bottUnitary_zero_eq_one,
    k1OfUnitary_eq_zero_of_mem_pathComponentOne (Subgroup.one_mem _), add_zero]

/-- Reindexing the size of a matrix projection preserves the `K1Group` class of its Bott
unitary. -/
theorem k1OfUnitary_bottUnitary_castSize {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] (P : StarProjection.MatrixProjection R) {N : ℕ} (h : P.size = N) :
    k1OfUnitary (bottUnitary (P.castSize h).proj (P.castSize h).isStarProjection) =
      k1OfUnitary (bottUnitary P.proj P.isStarProjection) := by
  cases h
  rfl

private lemma reindex_mul_mat {B : Type*} [Semiring B] {n : ℕ}
    (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) B) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv M *
      Matrix.reindex finSumFinEquiv finSumFinEquiv N =
    Matrix.reindex finSumFinEquiv finSumFinEquiv (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact finSumFinEquiv.symm.sum_comp
    (fun k ↦ M (finSumFinEquiv.symm i) k * N k (finSumFinEquiv.symm j))

private lemma reindex_one_mat {B : Type*} [Semiring B] {n : ℕ} :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) B) =
      (1 : Matrix (Fin (n + n)) (Fin (n + n)) B) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma reindex_finBlockDiag_eq {B : Type*} [Zero B] {n : ℕ}
    (p q : Matrix (Fin n) (Fin n) B) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p 0 0 q) =
      Matrix.finBlockDiag p q := by
  ext i j
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  cases a with
  | inl i₁ =>
    cases b with
    | inl j₁ =>
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₁₁, Matrix.finBlockDiag_castAdd_castAdd]
    | inr j₂ =>
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₁₂, Matrix.finBlockDiag_castAdd_natAdd, Matrix.zero_apply]
  | inr i₂ =>
    cases b with
    | inl j₁ =>
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₂₁, Matrix.finBlockDiag_natAdd_castAdd, Matrix.zero_apply]
    | inr j₂ =>
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₂₂, Matrix.finBlockDiag_natAdd_natAdd]

/-- Algebraic unitary conjugation invariance: Murray–von Neumann equivalent projections in
$\mathrm{M}_N(R)$ have the same `K1Group` class under `bottUnitary`. -/
theorem k1OfUnitary_bottUnitary_eq_of_murrayVonNeumannEquiv {R : Type*} [CStarAlgebra R]
    [PartialOrder R] [StarOrderedRing R] {N : ℕ} {p q : Matrix (Fin N) (Fin N) R}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hmvn : StarProjection.MurrayVonNeumannEquiv p q) :
    k1OfUnitary (bottUnitary p hp) = k1OfUnitary (bottUnitary q hq) := by
  rcases hmvn with ⟨v, hvp, hvq⟩
  have hnorm := StarProjection.normalized_rect_witness
    (P := StarProjection.MatrixProjection.mk p hp)
    (Q := StarProjection.MatrixProjection.mk q hq) hvp hvq
  set w : Matrix (Fin N) (Fin N) R := q * v * p
  have hw_p : wᴴ * w = p := hnorm.1
  have hw_q : w * wᴴ = q := hnorm.2.1
  have hqw : q * w = w := hnorm.2.2.1
  have hwp : w * p = w := hnorm.2.2.2
  have h1p_star : (1 - p)ᴴ = 1 - p := hp.one_sub.isSelfAdjoint.star_eq
  have h1q_star : (1 - q)ᴴ = 1 - q := hq.one_sub.isSelfAdjoint.star_eq
  have h1q_w : (1 - q) * w = 0 := by
    rw [sub_mul, one_mul, hqw, sub_self]
  have hw_1p : w * (1 - p) = 0 := by
    rw [mul_sub, mul_one, hwp, sub_self]
  have hwH_1q : wᴴ * (1 - q) = 0 := by
    have h := congrArg Matrix.conjTranspose h1q_w
    simpa [Matrix.conjTranspose_mul, h1q_star] using h
  have h1p_wH : (1 - p) * wᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hw_1p
    simpa [Matrix.conjTranspose_mul, h1p_star] using h
  let Wblk : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R :=
    Matrix.fromBlocks w (1 - q) (1 - p) wᴴ
  let Wmat : Matrix (Fin (N + N)) (Fin (N + N)) R :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv Wblk
  have hWblk_H : Wblkᴴ = Matrix.fromBlocks wᴴ (1 - p) (1 - q) w := by
    simp [Wblk, Matrix.fromBlocks_conjTranspose, h1p_star, h1q_star]
  have hW_u1 : Wmatᴴ * Wmat = 1 := by
    change Matrix.reindex finSumFinEquiv finSumFinEquiv Wblkᴴ *
        Matrix.reindex finSumFinEquiv finSumFinEquiv Wblk = 1
    rw [reindex_mul_mat, hWblk_H, Matrix.fromBlocks_multiply]
    simp only [hw_p, hw_q, hwH_1q, h1p_wH, h1q_w, hw_1p, hp.one_sub.isIdempotentElem.eq,
      hq.one_sub.isIdempotentElem.eq, add_zero, add_sub_cancel, sub_add_cancel,
      Matrix.fromBlocks_one]
    exact reindex_one_mat (B := R)
  have hW_u2 : Wmat * Wmatᴴ = 1 := by
    change Matrix.reindex finSumFinEquiv finSumFinEquiv Wblk *
        Matrix.reindex finSumFinEquiv finSumFinEquiv Wblkᴴ = 1
    rw [reindex_mul_mat, hWblk_H, Matrix.fromBlocks_multiply]
    simp only [hw_p, hw_q, hwH_1q, h1p_wH, h1q_w, hw_1p, hp.one_sub.isIdempotentElem.eq,
      hq.one_sub.isIdempotentElem.eq, add_zero, add_sub_cancel, sub_add_cancel,
      Matrix.fromBlocks_one]
    exact reindex_one_mat (B := R)
  let p2 : Matrix (Fin (N + N)) (Fin (N + N)) R := Matrix.finBlockDiag p 0
  let q2 : Matrix (Fin (N + N)) (Fin (N + N)) R := Matrix.finBlockDiag q 0
  have hp2 : IsStarProjection p2 :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.zero _)
  have hq2 : IsStarProjection q2 :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag hq (.zero _)
  have hconj : Wmat * p2 * Wmatᴴ = q2 := by
    dsimp only [p2, q2]
    rw [← reindex_finBlockDiag_eq p 0, ← reindex_finBlockDiag_eq q 0]
    change Matrix.reindex finSumFinEquiv finSumFinEquiv Wblk *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p 0 0 0) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv Wblkᴴ = _
    rw [reindex_mul_mat, reindex_mul_mat, hWblk_H, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [hwp, hw_q, hw_1p, mul_zero, zero_mul, add_zero, hp.one_sub_mul_self]
  let W : unitary (CStarMatrix (Fin (N + N)) (Fin (N + N)) (UnitalLoop R)) :=
    ⟨matrixMapStarAlgHom (N + N) (UnitalLoop.const R) (CStarMatrix.ofMatrix Wmat), by
      have hWu1 : star (CStarMatrix.ofMatrix Wmat) * CStarMatrix.ofMatrix Wmat = 1 := by
        change CStarMatrix.ofMatrix (Wmatᴴ * Wmat) = CStarMatrix.ofMatrix 1
        rw [hW_u1]
      have hWu2 : CStarMatrix.ofMatrix Wmat * star (CStarMatrix.ofMatrix Wmat) = 1 := by
        change CStarMatrix.ofMatrix (Wmat * Wmatᴴ) = CStarMatrix.ofMatrix 1
        rw [hW_u2]
      refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
      · rw [← map_star, ← map_mul, hWu1, map_one]
      · rw [← map_star, ← map_mul, hWu2, map_one]⟩
  have hW_conj_bott : W * bottUnitary p2 hp2 * W⁻¹ = bottUnitary q2 hq2 := by
    refine Subtype.ext ?_
    apply (UnitalLoop.matrixEquiv (N + N) R).injective
    refine UnitalLoop.ext fun t ↦ ?_
    let Ψ := UnitalLoop.matrixEquiv (N + N) R
    change (Ψ ((W : CStarMatrix (Fin (N + N)) (Fin (N + N)) (UnitalLoop R)) *
        (bottUnitary p2 hp2 : CStarMatrix (Fin (N + N)) (Fin (N + N)) (UnitalLoop R)) *
        star (W : CStarMatrix (Fin (N + N)) (Fin (N + N)) (UnitalLoop R)))).toContinuousMap t =
      (Ψ (bottUnitary q2 hq2 :
        CStarMatrix (Fin (N + N)) (Fin (N + N)) (UnitalLoop R))).toContinuousMap t
    rw [map_mul, map_mul, map_star]
    have hWev : (Ψ (W : CStarMatrix (Fin (N + N)) (Fin (N + N))
        (UnitalLoop R))).toContinuousMap t = CStarMatrix.ofMatrix Wmat :=
      CStarMatrix.ext fun _ _ ↦ rfl
    have hPev : (Ψ (bottUnitary p2 hp2 :
        CStarMatrix (Fin (N + N)) (Fin (N + N)) (UnitalLoop R))).toContinuousMap t =
        (1 - CStarMatrix.ofMatrix p2) + circlePhase (t : ℝ) • CStarMatrix.ofMatrix p2 := by
      change (Ψ (Ψ.symm (linearLoop (CStarMatrix.ofMatrix p2)))).toContinuousMap t = _
      rw [StarAlgEquiv.apply_symm_apply, linearLoop_apply]
    have hQev : (Ψ (bottUnitary q2 hq2 :
        CStarMatrix (Fin (N + N)) (Fin (N + N)) (UnitalLoop R))).toContinuousMap t =
        (1 - CStarMatrix.ofMatrix q2) + circlePhase (t : ℝ) • CStarMatrix.ofMatrix q2 := by
      change (Ψ (Ψ.symm (linearLoop (CStarMatrix.ofMatrix q2)))).toContinuousMap t = _
      rw [StarAlgEquiv.apply_symm_apply, linearLoop_apply]
    change (Ψ _).toContinuousMap t * (Ψ _).toContinuousMap t *
        star ((Ψ _).toContinuousMap t) = _
    rw [hWev, hPev, hQev]
    have hW1 : CStarMatrix.ofMatrix Wmat * star (CStarMatrix.ofMatrix Wmat) = 1 := by
      change CStarMatrix.ofMatrix (Wmat * Wmatᴴ) = CStarMatrix.ofMatrix 1
      rw [hW_u2]
    have hWpW : CStarMatrix.ofMatrix Wmat * CStarMatrix.ofMatrix p2 *
        star (CStarMatrix.ofMatrix Wmat) = CStarMatrix.ofMatrix q2 := by
      change CStarMatrix.ofMatrix (Wmat * p2 * Wmatᴴ) = CStarMatrix.ofMatrix q2
      rw [hconj]
    rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, hW1, hWpW, mul_smul_comm, smul_mul_assoc,
      hWpW]
  have hpad_p : k1OfUnitary (bottUnitary p2 hp2) = k1OfUnitary (bottUnitary p hp) :=
    k1OfUnitary_bottUnitary_pad (StarProjection.MatrixProjection.mk p hp) N
  have hpad_q : k1OfUnitary (bottUnitary q2 hq2) = k1OfUnitary (bottUnitary q hq) :=
    k1OfUnitary_bottUnitary_pad (StarProjection.MatrixProjection.mk q hq) N
  calc k1OfUnitary (bottUnitary p hp)
      = k1OfUnitary (bottUnitary p2 hp2) := hpad_p.symm
    _ = k1OfUnitary W + k1OfUnitary (bottUnitary p2 hp2) + k1OfUnitary W⁻¹ := by
        rw [add_right_comm, ← k1OfUnitary_mul, mul_inv_cancel,
          k1OfUnitary_eq_zero_of_mem_pathComponentOne (Subgroup.one_mem _), zero_add]
    _ = k1OfUnitary (W * bottUnitary p2 hp2 * W⁻¹) := by
        rw [k1OfUnitary_mul, k1OfUnitary_mul]
    _ = k1OfUnitary (bottUnitary q2 hq2) := by rw [hW_conj_bott]
    _ = k1OfUnitary (bottUnitary q hq) := hpad_q

/-- Stably equivalent matrix projections have the same `K1Group` class under `bottUnitary`. -/
theorem k1OfUnitary_bottUnitary_eq_of_stablyEquiv {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {P Q : StarProjection.MatrixProjection R}
    (h : StarProjection.StablyEquiv P Q) :
    k1OfUnitary (bottUnitary P.proj P.isStarProjection) =
      k1OfUnitary (bottUnitary Q.proj Q.isStarProjection) := by
  obtain ⟨N, hm, hn, hmvn⟩ :=
    StarProjection.stablyEquiv_iff_exists_murrayVonNeumannEquiv_padTo.mp h
  have hp : k1OfUnitary (bottUnitary (P.padTo N hm).proj (P.padTo N hm).isStarProjection) =
      k1OfUnitary (bottUnitary P.proj P.isStarProjection) := by
    have hcast : (P.pad (N - P.size)).size = N := Nat.add_sub_of_le hm
    change k1OfUnitary (bottUnitary ((P.pad (N - P.size)).castSize hcast).proj
        ((P.pad (N - P.size)).castSize hcast).isStarProjection) = _
    rw [k1OfUnitary_bottUnitary_castSize, k1OfUnitary_bottUnitary_pad]
  have hq : k1OfUnitary (bottUnitary (Q.padTo N hn).proj (Q.padTo N hn).isStarProjection) =
      k1OfUnitary (bottUnitary Q.proj Q.isStarProjection) := by
    have hcast : (Q.pad (N - Q.size)).size = N := Nat.add_sub_of_le hn
    change k1OfUnitary (bottUnitary ((Q.pad (N - Q.size)).castSize hcast).proj
        ((Q.pad (N - Q.size)).castSize hcast).isStarProjection) = _
    rw [k1OfUnitary_bottUnitary_castSize, k1OfUnitary_bottUnitary_pad]
  rw [← hp, ← hq]
  exact k1OfUnitary_bottUnitary_eq_of_murrayVonNeumannEquiv _ _ hmvn

/-- Additive monoid homomorphism $\mathcal{V}(R) \to K_1(\mathrm{UnitalLoop}\, R)$ sending
$[n, p]$ to $[(1 - p) + z p]_1$. -/
noncomputable def unitalBottLoopMonoidHom (R : Type*) [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] : StarProjection.ProjectionMonoid R →+ K1Group (UnitalLoop R) where
  toFun := Quotient.lift (fun P : StarProjection.MatrixProjection R ↦
      k1OfUnitary (bottUnitary P.proj P.isStarProjection))
    (fun _ _ h ↦ k1OfUnitary_bottUnitary_eq_of_stablyEquiv h)
  map_zero' := by
    change k1OfUnitary (bottUnitary (0 : Matrix (Fin 0) (Fin 0) R) (.zero _)) = 0
    rw [bottUnitary_zero_eq_one]
    exact k1OfUnitary_eq_zero_of_mem_pathComponentOne (Subgroup.one_mem _)
  map_add' x y := by
    refine StarProjection.ProjectionMonoid.ind (fun P ↦
      StarProjection.ProjectionMonoid.ind (fun Q ↦ ?_) y) x
    change k1OfUnitary (bottUnitary (Matrix.finBlockDiag P.proj Q.proj)
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          P.isStarProjection Q.isStarProjection)) =
      k1OfUnitary (bottUnitary P.proj P.isStarProjection) +
        k1OfUnitary (bottUnitary Q.proj Q.isStarProjection)
    rw [bottUnitary_finBlockDiag, k1OfUnitary_blockDiag]

/-- The unital Bott loop homomorphism $\beta_R : K_0(R) \to K_1(\mathrm{UnitalLoop}\, R)$. -/
noncomputable def unitalBottLoop (R : Type*) [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] : StarProjection.OrderedK0 R →+ K1Group (UnitalLoop R) :=
  StarProjection.OrderedK0.lift (unitalBottLoopMonoidHom R)

/-- On the $K_0$-class of a matrix $*$-projection $p$, `unitalBottLoop R` evaluates to the
$K_1$-class of `bottUnitary p hp`. -/
@[simp] theorem unitalBottLoop_k0OfProj {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {n : ℕ} (p : Matrix (Fin n) (Fin n) R) (hp : IsStarProjection p) :
    unitalBottLoop R (StarProjection.k0OfProj p hp) = k1OfUnitary (bottUnitary p hp) := by
  rw [unitalBottLoop, StarProjection.k0OfProj_def, StarProjection.OrderedK0.lift_toOrderedK0]
  rfl

/-- Naturality of `unitalBottLoop` with respect to unital $*$-algebra homomorphisms. -/
theorem unitalBottLoop_natural {R S : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S] (φ : R →⋆ₐ[ℂ] S) :
    (K1Group.map (UnitalLoop.map φ)).comp (unitalBottLoop R) =
      (unitalBottLoop S).comp (StarProjection.OrderedK0.map φ) := by
  refine StarProjection.OrderedK0.hom_ext fun x ↦
    StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) x
  change K1Group.map (UnitalLoop.map φ)
      (unitalBottLoop R (StarProjection.k0OfProj P.proj P.isStarProjection)) =
    unitalBottLoop S
      (StarProjection.OrderedK0.map φ (StarProjection.k0OfProj P.proj P.isStarProjection))
  rw [unitalBottLoop_k0OfProj, StarProjection.OrderedK0.map_k0OfProj, unitalBottLoop_k0OfProj,
    K1Group.map_k1OfUnitary]
  congr 1
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ UnitalLoop.ext fun t ↦ ?_)
  change φ (((bottUnitary P.proj P.isStarProjection :
      CStarMatrix (Fin P.size) (Fin P.size) (UnitalLoop R)) i j).toContinuousMap t) = _
  rw [bottUnitary_apply, bottUnitary_apply, map_add, map_sub, map_smul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Every Bott loop evaluates to $1$ at $t = 0$, hence lands in $\ker(K_1(\mathrm{ev}_0))$. -/
theorem map_evalZero_comp_unitalBottLoop (R : Type*) [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] :
    (K1Group.map (UnitalLoop.evalZero R)).comp (unitalBottLoop R) = 0 := by
  refine StarProjection.OrderedK0.hom_ext fun x ↦
    StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) x
  change K1Group.map (UnitalLoop.evalZero R)
      (unitalBottLoop R (StarProjection.k0OfProj P.proj P.isStarProjection)) = 0
  rw [unitalBottLoop_k0OfProj, K1Group.map_k1OfUnitary]
  have hone : mapMatrixUnitary P.size (UnitalLoop.evalZero R)
      (bottUnitary P.proj P.isStarProjection) = 1 := by
    refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_)
    change ((bottUnitary P.proj P.isStarProjection :
      CStarMatrix (Fin P.size) (Fin P.size) (UnitalLoop R)) i j).toContinuousMap 0 =
      (1 : CStarMatrix (Fin P.size) (Fin P.size) R) i j
    rw [bottUnitary_apply]
    change (if i = j then 1 else 0) - P.proj i j + circlePhase (0 : ℝ) • P.proj i j =
      (if i = j then 1 else 0)
    rw [circlePhase_zero, one_smul, sub_add_cancel]
  rw [hone]
  exact k1OfUnitary_eq_zero_of_mem_pathComponentOne (Subgroup.one_mem _)

private lemma polarUnitaryOfUnit_congr_b {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {g h : A} (hg : IsUnit g) (hh : IsUnit h) (heq : g = h) :
    polarUnitaryOfUnit hg = polarUnitaryOfUnit hh := by
  subst heq; rfl

/-- **Surjectivity of the unital Bott map onto $\ker(K_1(\mathrm{ev}_0))$**: every loop class
$y \in K_1(\mathrm{UnitalLoop}\, R)$ with $K_1(\mathrm{ev}_0)(y) = 0$ lies in the image of
`unitalBottLoop R`. -/
theorem unitalBottLoop_surjective_ker_evalZero {R : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] (y : K1Group (UnitalLoop R))
    (hy : K1Group.map (UnitalLoop.evalZero R) y = 0) :
    ∃ x : StarProjection.OrderedK0 R, unitalBottLoop R x = y := by
  refine K1Group.ind (fun {n} u hy ↦ ?_) y hy
  obtain ⟨N, M, g₀, x, hx_unit, hlin_eq⟩ := exists_standardLinearLoop_of_unitary u
  obtain ⟨P, hP, γ, hγ_cont, hγ_unit, hγ0, hγ1⟩ :=
    exists_starProjection_unitPath_linearLoop hx_unit
  let p : Matrix (Fin M) (Fin M) R := CStarMatrix.ofMatrix.symm P
  have hp : IsStarProjection p :=
    ⟨by
        have h := congrArg CStarMatrix.ofMatrix.symm hP.isIdempotentElem.eq
        rwa [CStarMatrix.ofMatrix_symm_mul] at h,
     by
        have h := congrArg CStarMatrix.ofMatrix.symm hP.isSelfAdjoint.star_eq
        rwa [CStarMatrix.ofMatrix_symm_star] at h⟩
  have hlin_k1 : k1OfUnitary (polarUnitaryOfUnit
        ((UnitalLoop.matrixEquiv M R).symm.toRingHom.isUnit_map hx_unit)) =
      k1OfUnitary (bottUnitary p hp) := by
    let Φ := (UnitalLoop.matrixEquiv M R).symm
    have hγ1_mat : Φ (γ 1) =
        (bottUnitary p hp : CStarMatrix (Fin M) (Fin M) (UnitalLoop R)) := by
      rw [hγ1]
      change Φ (linearLoop P) =
        Φ (linearLoop (CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm P)))
      simp
    have hpol1 : polarUnitaryOfUnit (Φ.toRingHom.isUnit_map (hγ_unit 1)) = bottUnitary p hp := by
      rw [polarUnitaryOfUnit_congr_b (Φ.toRingHom.isUnit_map (hγ_unit 1))
        (Unitary.isUnit_coe (U := bottUnitary p hp)) hγ1_mat,
        polarUnitaryOfUnit_of_unitary]
    have hpol0 : polarUnitaryOfUnit (Φ.toRingHom.isUnit_map (hγ_unit 0)) =
        polarUnitaryOfUnit (Φ.toRingHom.isUnit_map hx_unit) :=
      polarUnitaryOfUnit_congr_b _ _ (congrArg Φ hγ0)
    rw [← hpol0, ← hpol1]
    exact k1OfUnitary_eq_of_unitPath
      (fun s ↦ (polarUnitaryOfUnit (Φ.toRingHom.isUnit_map (hγ_unit s)) :
        CStarMatrix (Fin M) (Fin M) (UnitalLoop R)))
      (continuous_subtypeVal.comp
        (continuous_polarUnitaryOfUnit ((map_continuous Φ).comp hγ_cont)
          (fun s ↦ Φ.toRingHom.isUnit_map (hγ_unit s))))
      (fun s ↦ Unitary.isUnit_coe) rfl rfl
  have hev0_eq := congrArg (K1Group.map (UnitalLoop.evalZero R)) hlin_eq
  rw [map_add, map_add, map_zsmul, hy, zero_add, hlin_k1,
    ← unitalBottLoop_k0OfProj p hp, ← bottUnitary_one_eq_circlePhaseUnitary,
    ← unitalBottLoop_k0OfProj (1 : Matrix (Fin n) (Fin n) R) (.one _)] at hev0_eq
  have hkill : ∀ z : StarProjection.OrderedK0 R,
      K1Group.map (UnitalLoop.evalZero R) (unitalBottLoop R z) = 0 := fun z ↦
    congrArg (fun f : StarProjection.OrderedK0 R →+ K1Group R ↦ f z)
      (map_evalZero_comp_unitalBottLoop R)
  rw [hkill, hkill, smul_zero, add_zero] at hev0_eq
  have hcomp_id : K1Group.map (UnitalLoop.evalZero R)
      (K1Group.map (UnitalLoop.const R) (k1OfUnitary g₀)) = k1OfUnitary g₀ := by
    change ((K1Group.map (UnitalLoop.evalZero R)).comp (K1Group.map (UnitalLoop.const R)))
        (k1OfUnitary g₀) = k1OfUnitary g₀
    rw [← K1Group.map_comp, UnitalLoop.evalZero_comp_const, K1Group.map_id]
    rfl
  rw [hcomp_id] at hev0_eq
  have hg₀_zero : k1OfUnitary g₀ = 0 := hev0_eq.symm
  rw [hg₀_zero, map_zero, zero_add, hlin_k1, ← unitalBottLoop_k0OfProj p hp,
    ← bottUnitary_one_eq_circlePhaseUnitary,
    ← unitalBottLoop_k0OfProj (1 : Matrix (Fin n) (Fin n) R) (.one _)] at hlin_eq
  refine ⟨StarProjection.k0OfProj p hp -
      (N : ℤ) • StarProjection.k0OfProj (1 : Matrix (Fin n) (Fin n) R) (.one _), ?_⟩
  rw [map_sub, map_zsmul]
  exact (eq_sub_of_add_eq hlin_eq).symm

end UnitalBottLoop

end CStarAlgebra
