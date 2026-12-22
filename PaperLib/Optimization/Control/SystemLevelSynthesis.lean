module

public import PaperLib.Optimization.Control.QParameterization

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Finite-Horizon System Level Synthesis and Causal Closed-Loop Parameterization

This module develops reusable finite-horizon system level synthesis (SLS) infrastructure over
commutative rings, characterizing causal closed-loop state and input responses $(\Phi_x, \Phi_u)$
via the affine achievability constraint $(I - Z \bar{A}) \Phi_x - Z \bar{B} \Phi_u = I$ and
establishing exact closed-loop response formulas under causal controller perturbations:

1. **Block-lower-triangular inversion**:
   `Matrix.IsBlockLowerTriangular.inv_of_isUnit` proves that the matrix inverse $M^{-1}$ of any
   invertible block lower-triangular matrix $M \in R^{(T \times m) \times (T \times m)}$ over a
   commutative ring is again block lower triangular.
2. **Block-downshift and lifted disturbance operators**:
   - `Matrix.blockDownshift` ($Z \in R^{((T+1) \times n_x) \times ((T+1) \times n_x)}$), which is
     strictly block lower triangular (`Matrix.isStrictBlockLowerTriangular_blockDownshift`),
   - `Matrix.disturbanceInputLift` ($\bar{D}_{\mathrm{aug}} \in
     R^{((T+1) \times n_x) \times (n_x \oplus (T \times n_w))}$),
   - `Matrix.slsDynamics_iff_lifted`, proving equivalence between the step-by-step recursion
     $x_{t+1} = A x_t + B u_t + D w_t$ and the lifted block equation
     $(I - Z \bar{A}) \mathbf{x} - Z \bar{B} \mathbf{u} =
     \bar{D}_{\mathrm{aug}} [x_0^{\mathsf{T}}, \mathbf{w}^{\mathsf{T}}]^{\mathsf{T}}$.
3. **System level parameterization of causal state-feedback controllers**:
   - `Matrix.IsSLSAchievable`, `Matrix.slsStateResponse`, `Matrix.slsInputResponse`,
   - `Matrix.sls_achievable_of_feedback` (forward direction: every block lower-triangular feedback
     gain $K$ induces achievable system responses $\Phi_x = (I - Z(\bar{A} + \bar{B}K))^{-1}$ and
     $\Phi_u = K \Phi_x$),
   - `Matrix.sls_feedback_of_achievable` (converse direction: every achievable pair
     $(\Phi_x, \Phi_u)$ has invertible $\Phi_x$, block lower-triangular $K = \Phi_u \Phi_x^{-1}$,
     and realizes $\mathbf{x} = \Phi_x \bar{D}_{\mathrm{aug}} [x_0; \mathbf{w}]$,
     $\mathbf{u} = \Phi_u \bar{D}_{\mathrm{aug}} [x_0; \mathbf{w}]$).
4. **Robust closed-loop perturbation identity**:
   - `Matrix.sls_perturbed_closedLoop`, showing that for any achievable $(\Phi_x, \Phi_u)$ and any
     block lower-triangular perturbation $\Delta$, the operator $N = Z \bar{B} \Delta$ is strictly
     block lower triangular, $I - N$ is invertible with $(I - N)^{-1} = \sum_{k=0}^{T} N^k$,
     $(\Phi_x (I - N)^{-1}, (\Phi_u + \Delta)(I - N)^{-1})$ is SLS-achievable, and the perturbed
     controller $K' = (\Phi_u + \Delta) \Phi_x^{-1}$ achieves those closed-loop responses.

All declarations are proved under standard Lean axioms.

## Main declarations

- `Matrix.IsBlockLowerTriangular.inv_of_isUnit`.
- `Matrix.blockDownshift`, `Matrix.blockDownshift_def`, `Matrix.blockDownshift_apply`,
  `Matrix.isStrictBlockLowerTriangular_blockDownshift`.
- `Matrix.disturbanceInputLift`, `Matrix.disturbanceInputLift_def`,
  `Matrix.disturbanceInputLift_apply_inl`, `Matrix.disturbanceInputLift_apply_inr`,
  `Matrix.slsDynamics_iff_lifted`.
- `Matrix.IsSLSAchievable`, `Matrix.isSLSAchievable_def`, `Matrix.isSLSAchievable_iff`,
  `Matrix.slsStateResponse`, `Matrix.slsStateResponse_def`, `Matrix.slsInputResponse`,
  `Matrix.slsInputResponse_def`, `Matrix.sls_achievable_of_feedback`,
  `Matrix.sls_feedback_of_achievable`.
- `Matrix.sls_perturbed_closedLoop`, `Matrix.exists_sls_fin_two_witness`.

## References

* Antoine Aspeel, Laurent Bako, Necmiye Ozay, *Minimal L2-Consistent Data-Transmission*,
  arXiv:2408.04012 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Inversion of block lower-triangular matrices -/

section BlockLowerInverse

private def diagBlockAt {T : ℕ} {m R : Type*} (M : Matrix (Fin T × m) (Fin T × m) R)
    (t : Fin T) : Matrix m m R :=
  Matrix.of fun i j ↦ M (t, i) (t, j)

private lemma diagBlockAt_apply {T : ℕ} {m R : Type*} (M : Matrix (Fin T × m) (Fin T × m) R)
    (t : Fin T) (i j : m) :
    diagBlockAt M t i j = M (t, i) (t, j) :=
  rfl

private lemma mul_diagBlockAt_eq_of_lt_zero {T : ℕ} {m R : Type*}
    [Semiring R] [Fintype m] [DecidableEq m]
    {M N : Matrix (Fin T × m) (Fin T × m) R}
    (hM : M.IsBlockLowerTriangular) (hMN : M * N = 1) (t : Fin T)
    (hN_prev : ∀ (s : Fin T) (i j : m), s < t → N (s, i) (t, j) = 0) :
    diagBlockAt M t * diagBlockAt N t = 1 := by
  ext i j
  have h1 := congrFun (congrFun hMN (t, i)) (t, j)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
  rw [Finset.sum_eq_single t] at h1
  · rw [Matrix.mul_apply]
    have hone : (1 : Matrix (Fin T × m) (Fin T × m) R) (t, i) (t, j) = (1 : Matrix m m R) i j := by
      simp [Matrix.one_apply]
    simpa [diagBlockAt_apply, hone] using h1
  · intro s _ hst
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · rw [hN_prev s l j hlt, mul_zero]
    · exact False.elim (hst rfl)
    · rw [hM t s i l hgt, zero_mul]
  · intro ht
    exact False.elim (ht (Finset.mem_univ t))

private lemma diagBlockAt_mulVec_eq_zero_of_lt {T : ℕ} {m R : Type*}
    [Semiring R] [Fintype m] [DecidableEq m]
    {M N : Matrix (Fin T × m) (Fin T × m) R}
    (hM : M.IsBlockLowerTriangular) (hMN : M * N = 1) {t τ : Fin T} (htτ : t < τ)
    (hN_prev : ∀ (s : Fin T) (i j : m), s < t → N (s, i) (τ, j) = 0) (j : m) :
    diagBlockAt M t *ᵥ (fun l ↦ N (t, l) (τ, j)) = 0 := by
  ext i
  have h0 := congrFun (congrFun hMN (t, i)) (τ, j)
  have hne : (t, i) ≠ (τ, j) := fun h ↦ htτ.ne (congrArg Prod.fst h)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h0
  rw [Finset.sum_eq_single t] at h0
  · simpa [mulVec, dotProduct, diagBlockAt_apply] using h0
  · intro s _ hst
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · rw [hN_prev s l j hlt, mul_zero]
    · exact False.elim (hst rfl)
    · rw [hM t s i l hgt, zero_mul]
  · intro ht
    exact False.elim (ht (Finset.mem_univ t))

/-- Over a commutative ring `R`, the inverse `M⁻¹` of an invertible block lower-triangular matrix
`M : Matrix (Fin T × m) (Fin T × m) R` is again block lower triangular. -/
theorem IsBlockLowerTriangular.inv_of_isUnit {T : ℕ} {m R : Type*}
    [CommRing R] [Fintype m] [DecidableEq m]
    {M : Matrix (Fin T × m) (Fin T × m) R}
    (hM : M.IsBlockLowerTriangular) (hu : IsUnit M) :
    M⁻¹.IsBlockLowerTriangular := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hu
  have hMM' : M * M⁻¹ = 1 := mul_nonsing_inv M hdet
  have hmain : ∀ k : ℕ, ∀ (hk : k < T) (τ : Fin T) (i j : m),
      (⟨k, hk⟩ : Fin T) < τ → M⁻¹ (⟨k, hk⟩, i) (τ, j) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let t : Fin T := ⟨k, hk⟩
      have hprev : ∀ (s : Fin T) (τ' : Fin T) (i j : m),
          s < t → s < τ' → M⁻¹ (s, i) (τ', j) = 0 := by
        intro s τ' i j hst hsτ'
        exact ih s.val (Fin.lt_def.mp hst) s.isLt τ' i j hsτ'
      have hdiagR : diagBlockAt M t * diagBlockAt M⁻¹ t = 1 :=
        mul_diagBlockAt_eq_of_lt_zero hM hMM' t fun s i j hst ↦ hprev s t i j hst hst
      have hdiagL : diagBlockAt M⁻¹ t * diagBlockAt M t = 1 :=
        mul_eq_one_comm.mp hdiagR
      intro τ i j htτ
      have hvec0 : diagBlockAt M t *ᵥ (fun l ↦ M⁻¹ (t, l) (τ, j)) = 0 :=
        diagBlockAt_mulVec_eq_zero_of_lt hM hMM' htτ
          (fun s i' j' hst ↦ hprev s τ i' j' hst (lt_trans hst htτ)) j
      have hvec : (fun l ↦ M⁻¹ (t, l) (τ, j)) = 0 := by
        calc
          (fun l ↦ M⁻¹ (t, l) (τ, j))
            = (1 : Matrix m m R) *ᵥ (fun l ↦ M⁻¹ (t, l) (τ, j)) := (one_mulVec _).symm
          _ = (diagBlockAt M⁻¹ t * diagBlockAt M t) *ᵥ (fun l ↦ M⁻¹ (t, l) (τ, j)) := by
                rw [hdiagL]
          _ = diagBlockAt M⁻¹ t *ᵥ (diagBlockAt M t *ᵥ (fun l ↦ M⁻¹ (t, l) (τ, j))) :=
                (mulVec_mulVec _ _ _).symm
          _ = diagBlockAt M⁻¹ t *ᵥ 0 := by rw [hvec0]
          _ = 0 := mulVec_zero _
      exact congrFun hvec i
  intro t τ i j htτ
  exact hmain t.val t.isLt τ i j htτ

end BlockLowerInverse

/-! ### 2. Block-downshift and lifted disturbance matrices -/

section LiftedOperators

/-- Finite-horizon block-downshift matrix
$Z \in R^{((T+1) \times n_x) \times ((T+1) \times n_x)}$ whose $(t, \tau)$-block equals
$I_{n_x}$ when $t = \tau + 1$ and $0$ otherwise. -/
@[expose] def blockDownshift (T : ℕ) (n_x R : Type*) [Zero R] [One R] [DecidableEq n_x] :
    Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) R :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if t.val = τ.val + 1 then (1 : Matrix n_x n_x R) i j else 0

/-- Definitional unfolding of `Matrix.blockDownshift`. -/
lemma blockDownshift_def (T : ℕ) (n_x R : Type*) [Zero R] [One R] [DecidableEq n_x] :
    blockDownshift T n_x R =
      Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if t.val = τ.val + 1 then (1 : Matrix n_x n_x R) i j else 0 :=
  rfl

/-- Entry evaluation of `Matrix.blockDownshift`. -/
@[simp, grind =]
lemma blockDownshift_apply (T : ℕ) (n_x R : Type*) [Zero R] [One R] [DecidableEq n_x]
    (p q : Fin (T + 1) × n_x) :
    blockDownshift T n_x R p q =
      if p.1.val = q.1.val + 1 then (1 : Matrix n_x n_x R) p.2 q.2 else 0 :=
  rfl

/-- The block-downshift matrix `Matrix.blockDownshift T n_x R` is strictly block lower
triangular. -/
theorem isStrictBlockLowerTriangular_blockDownshift (T : ℕ) (n_x R : Type*)
    [Zero R] [One R] [DecidableEq n_x] :
    (blockDownshift T n_x R).IsStrictBlockLowerTriangular := by
  intro t τ i j hle
  rw [blockDownshift_apply]
  have hne : t.val ≠ τ.val + 1 := by
    have : t.val ≤ τ.val := Fin.le_def.mp hle
    omega
  simp [hne]

private lemma blockDownshift_mulVec_stackVec_zero {T : ℕ} {n_x R : Type*}
    [Semiring R] [Fintype n_x] [DecidableEq n_x] (x : Fin (T + 1) → n_x → R) (i : n_x) :
    (blockDownshift T n_x R *ᵥ stackVec x) (0, i) = 0 := by
  simp [mulVec, dotProduct]

private lemma blockDownshift_mulVec_stackVec_succ {T : ℕ} {n_x R : Type*}
    [Semiring R] [Fintype n_x] [DecidableEq n_x] (x : Fin (T + 1) → n_x → R)
    (t : Fin T) (i : n_x) :
    (blockDownshift T n_x R *ᵥ stackVec x) (t.succ, i) = x t.castSucc i := by
  simp only [mulVec, dotProduct, blockDownshift_apply, stackVec_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single t.castSucc]
  · simp [Fin.val_succ, Fin.val_castSucc, Matrix.one_apply]
  · intro τ _ hτ
    have hne : t.val ≠ τ.val := fun h ↦ hτ (Fin.ext (by simpa [Fin.val_castSucc] using h.symm))
    simp [Fin.val_succ, hne]
  · intro ht
    exact False.elim (ht (Finset.mem_univ _))

/-- Lifted initial-state and disturbance injection matrix
$\bar{D}_{\mathrm{aug}} \in R^{((T+1) \times n_x) \times (n_x \oplus (T \times n_w))}$ mapping
$(x_0, w_0, \dots, w_{T-1})$ to $(x_0, D w_0, \dots, D w_{T-1})$. -/
@[expose] def disturbanceInputLift (T : ℕ) {n_x n_w R : Type*} [Zero R] [One R] [DecidableEq n_x]
    (D : Matrix n_x n_w R) : Matrix (Fin (T + 1) × n_x) (n_x ⊕ (Fin T × n_w)) R :=
  Matrix.of fun ⟨t, i⟩ q ↦
    match q with
    | Sum.inl j => if t = 0 then (1 : Matrix n_x n_x R) i j else 0
    | Sum.inr ⟨τ, j⟩ => if t.val = τ.val + 1 then D i j else 0

/-- Definitional unfolding of `Matrix.disturbanceInputLift`. -/
lemma disturbanceInputLift_def (T : ℕ) {n_x n_w R : Type*} [Zero R] [One R] [DecidableEq n_x]
    (D : Matrix n_x n_w R) :
    disturbanceInputLift T D =
      Matrix.of fun ⟨t, i⟩ q ↦
        match q with
        | Sum.inl j => if t = 0 then (1 : Matrix n_x n_x R) i j else 0
        | Sum.inr ⟨τ, j⟩ => if t.val = τ.val + 1 then D i j else 0 :=
  rfl

/-- Left-block (`Sum.inl`) entry evaluation of `Matrix.disturbanceInputLift`. -/
@[simp, grind =]
lemma disturbanceInputLift_apply_inl (T : ℕ) {n_x n_w R : Type*} [Zero R] [One R] [DecidableEq n_x]
    (D : Matrix n_x n_w R) (p : Fin (T + 1) × n_x) (j : n_x) :
    disturbanceInputLift T D p (Sum.inl j) =
      if p.1 = 0 then (1 : Matrix n_x n_x R) p.2 j else 0 :=
  rfl

/-- Right-block (`Sum.inr`) entry evaluation of `Matrix.disturbanceInputLift`. -/
@[simp, grind =]
lemma disturbanceInputLift_apply_inr (T : ℕ) {n_x n_w R : Type*} [Zero R] [One R] [DecidableEq n_x]
    (D : Matrix n_x n_w R) (p : Fin (T + 1) × n_x) (q : Fin T × n_w) :
    disturbanceInputLift T D p (Sum.inr q) =
      if p.1.val = q.1.val + 1 then D p.2 q.2 else 0 :=
  rfl

private lemma disturbanceInputLift_mulVec_zero {T : ℕ} {n_x n_w R : Type*}
    [Semiring R] [Fintype n_x] [DecidableEq n_x] [Fintype n_w]
    (D : Matrix n_x n_w R) (x₀ : n_x → R) (w : Fin T → n_w → R) (i : n_x) :
    (disturbanceInputLift T D *ᵥ Sum.elim x₀ (stackVec w)) (0, i) = x₀ i := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

private lemma disturbanceInputLift_mulVec_succ {T : ℕ} {n_x n_w R : Type*}
    [Semiring R] [Fintype n_x] [DecidableEq n_x] [Fintype n_w]
    (D : Matrix n_x n_w R) (x₀ : n_x → R) (w : Fin T → n_w → R) (t : Fin T) (i : n_x) :
    (disturbanceInputLift T D *ᵥ Sum.elim x₀ (stackVec w)) (t.succ, i) = (D *ᵥ w t) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    disturbanceInputLift_apply_inl, disturbanceInputLift_apply_inr, stackVec_apply,
    Fin.succ_ne_zero, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
    Fintype.sum_prod_type, ite_mul]
  rw [Finset.sum_eq_single t]
  · simp [Fin.val_succ]
  · intro τ _ hτ
    have hne : t.val ≠ τ.val := fun h ↦ hτ (Fin.ext h.symm)
    simp [Fin.val_succ, hne]
  · intro ht
    exact False.elim (ht (Finset.mem_univ t))

/-- Equivalence between the step-by-step discrete-time dynamics
$x_{t+1} = A x_t + B u_t + D w_t$ ($t \in \mathrm{Fin}\,T$) and the lifted block equation
$(I - Z \bar{A}) \mathbf{x} - Z \bar{B} \mathbf{u} =
\bar{D}_{\mathrm{aug}} \begin{bmatrix} x_0 \\ \mathbf{w} \end{bmatrix}$. -/
theorem slsDynamics_iff_lifted {T : ℕ} {n_x n_u n_w R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (D : Matrix n_x n_w R)
    (x : Fin (T + 1) → n_x → R) (u : Fin (T + 1) → n_u → R) (w : Fin T → n_w → R) :
    (∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t.castSucc + D *ᵥ w t) ↔
      (1 - blockDownshift T n_x R * perfLiftMatrix T A) *ᵥ stackVec x -
        blockDownshift T n_x R *ᵥ (perfLiftMatrix T B *ᵥ stackVec u) =
        disturbanceInputLift T D *ᵥ Sum.elim (x 0) (stackVec w) := by
  have hlhs :
      (1 - blockDownshift T n_x R * perfLiftMatrix T A) *ᵥ stackVec x -
        blockDownshift T n_x R *ᵥ (perfLiftMatrix T B *ᵥ stackVec u) =
      stackVec x -
        blockDownshift T n_x R *ᵥ stackVec (fun s ↦ A *ᵥ x s) -
        blockDownshift T n_x R *ᵥ stackVec (fun s ↦ B *ᵥ u s) := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, perfLiftMatrix_mulVec_stackVec,
      perfLiftMatrix_mulVec_stackVec]
  rw [hlhs]
  constructor
  · intro hdyn
    ext ⟨s, i⟩
    refine Fin.cases ?_ ?_ s
    · simp [blockDownshift_mulVec_stackVec_zero, disturbanceInputLift_mulVec_zero]
    · intro t
      simp only [Pi.sub_apply, stackVec_apply, blockDownshift_mulVec_stackVec_succ,
        disturbanceInputLift_mulVec_succ]
      have hti := congrFun (hdyn t) i
      simp only [Pi.add_apply] at hti
      rw [hti]
      abel
  · intro heq t
    ext i
    have hti := congrFun heq (t.succ, i)
    simp only [Pi.sub_apply, stackVec_apply, blockDownshift_mulVec_stackVec_succ,
      disturbanceInputLift_mulVec_succ, Pi.add_apply] at hti ⊢
    rw [sub_sub, sub_eq_iff_eq_add] at hti
    rw [hti]
    abel

end LiftedOperators

/-! ### 3. System level synthesis parameterization -/

section SLSParameterization

private lemma isBlockLowerTriangular_perfLiftMatrix {T : ℕ} {n_z n_x R : Type*} [Zero R]
    (D : Matrix n_z n_x R) :
    (perfLiftMatrix T D).IsBlockLowerTriangular := by
  intro t τ i j hlt
  rw [perfLiftMatrix_apply]
  have hne : t ≠ τ := hlt.ne
  simp [hne]

private lemma isStrictBlockLowerTriangular_blockDownshift_mul_cl {T : ℕ} {n_x n_u R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R}
    (hK : K.IsBlockLowerTriangular) :
    (blockDownshift T n_x R *
      (perfLiftMatrix T A + perfLiftMatrix T B * K)).IsStrictBlockLowerTriangular :=
  (isStrictBlockLowerTriangular_blockDownshift T n_x R).mul_left
    ((isBlockLowerTriangular_perfLiftMatrix A).add
      ((isBlockLowerTriangular_perfLiftMatrix B).mul hK))

/-- A pair of system-response matrices $(\Phi_x, \Phi_u)$ is *SLS-achievable* for $(A, B)$ over
horizon $T$ if both $\Phi_x$ and $\Phi_u$ are block lower triangular and satisfy the affine
achievability constraint $(I - Z \bar{A}) \Phi_x - Z \bar{B} \Phi_u = I$. -/
@[expose] def IsSLSAchievable {n_x n_u R : Type*}
    [Ring R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) R)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R) : Prop :=
  Φ_x.IsBlockLowerTriangular ∧
    Φ_u.IsBlockLowerTriangular ∧
    (1 - blockDownshift T n_x R * perfLiftMatrix T A) * Φ_x -
      blockDownshift T n_x R * perfLiftMatrix T B * Φ_u = 1

/-- Definitional unfolding of `Matrix.IsSLSAchievable`. -/
lemma isSLSAchievable_def {n_x n_u R : Type*}
    [Ring R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) R)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R) :
    IsSLSAchievable T A B Φ_x Φ_u =
      (Φ_x.IsBlockLowerTriangular ∧
        Φ_u.IsBlockLowerTriangular ∧
        (1 - blockDownshift T n_x R * perfLiftMatrix T A) * Φ_x -
          blockDownshift T n_x R * perfLiftMatrix T B * Φ_u = 1) :=
  rfl

/-- Characterization of `Matrix.IsSLSAchievable`. -/
@[simp, grind =]
lemma isSLSAchievable_iff {n_x n_u R : Type*}
    [Ring R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) R)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R) :
    IsSLSAchievable T A B Φ_x Φ_u ↔
      Φ_x.IsBlockLowerTriangular ∧
        Φ_u.IsBlockLowerTriangular ∧
        (1 - blockDownshift T n_x R * perfLiftMatrix T A) * Φ_x -
          blockDownshift T n_x R * perfLiftMatrix T B * Φ_u = 1 :=
  Iff.rfl

/-- Closed-loop state system response $\Phi_x(K) = (I - Z(\bar{A} + \bar{B} K))^{-1}$ induced
by a causal state-feedback controller $\mathbf{u} = K \mathbf{x}$. -/
@[expose] noncomputable def slsStateResponse {n_x n_u R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R) :
    Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) R :=
  (1 - blockDownshift T n_x R * (perfLiftMatrix T A + perfLiftMatrix T B * K))⁻¹

/-- Definitional unfolding of `Matrix.slsStateResponse`. -/
lemma slsStateResponse_def {n_x n_u R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R) :
    slsStateResponse T A B K =
      (1 - blockDownshift T n_x R * (perfLiftMatrix T A + perfLiftMatrix T B * K))⁻¹ :=
  rfl

/-- Closed-loop input system response $\Phi_u(K) = K (I - Z(\bar{A} + \bar{B} K))^{-1}$ induced
by a causal state-feedback controller $\mathbf{u} = K \mathbf{x}$. -/
@[expose] noncomputable def slsInputResponse {n_x n_u R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R) :
    Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R :=
  K * slsStateResponse T A B K

/-- Definitional unfolding of `Matrix.slsInputResponse`. -/
lemma slsInputResponse_def {n_x n_u R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    (K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R) :
    slsInputResponse T A B K = K * slsStateResponse T A B K :=
  rfl

private lemma diag_eq_one_of_isSLSAchievable {n_x n_u R : Type*}
    [Ring R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    {T : ℕ} {A : Matrix n_x n_x R} {B : Matrix n_x n_u R}
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) R}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R}
    (hΦ : IsSLSAchievable T A B Φ_x Φ_u) (t : Fin (T + 1)) (i j : n_x) :
    Φ_x (t, i) (t, j) = (1 : Matrix n_x n_x R) i j := by
  rcases hΦ with ⟨hΦx, hΦu, haff⟩
  have hZAb :
      (blockDownshift T n_x R * perfLiftMatrix T A * Φ_x).IsStrictBlockLowerTriangular :=
    ((isStrictBlockLowerTriangular_blockDownshift T n_x R).mul_left
      (isBlockLowerTriangular_perfLiftMatrix A)).mul_left hΦx
  have hZBb :
      (blockDownshift T n_x R * perfLiftMatrix T B * Φ_u).IsStrictBlockLowerTriangular :=
    ((isStrictBlockLowerTriangular_blockDownshift T n_x R).mul_left
      (isBlockLowerTriangular_perfLiftMatrix B)).mul_left hΦu
  have he := congrFun (congrFun haff (t, i)) (t, j)
  have h1 : (1 : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) R) (t, i) (t, j) =
      (1 : Matrix n_x n_x R) i j := by
    simp [Matrix.one_apply]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hZAb t t i j le_rfl,
    hZBb t t i j le_rfl, sub_zero, h1] at he
  exact he

private lemma isUnit_of_isSLSAchievable {n_x n_u R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    {T : ℕ} {A : Matrix n_x n_x R} {B : Matrix n_x n_u R}
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) R}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R}
    (hΦ : IsSLSAchievable T A B Φ_x Φ_u) :
    IsUnit Φ_x := by
  have hfiber : ∀ t : Fin (T + 1), Φ_x.diagFiberBlock Prod.fst Prod.fst t = 1 := by
    intro t
    ext ⟨⟨t₁, i⟩, ht₁⟩ ⟨⟨t₂, j⟩, ht₂⟩
    dsimp at ht₁ ht₂
    subst ht₁
    subst ht₂
    simp [diagFiberBlock_apply, diag_eq_one_of_isSLSAchievable hΦ, Matrix.one_apply]
  rw [(isBlockLowerTriangular_iff_isLowerBlockTriangularBy.mp hΦ.1).isUnit_iff]
  intro t
  rw [hfiber t]
  exact isUnit_one

/-- **Forward SLS parameterization**: for any block lower-triangular state-feedback gain `K`,
the induced closed-loop responses `(slsStateResponse T A B K, slsInputResponse T A B K)` are
SLS-achievable, and every trajectory `(x, u)` satisfying the linear dynamics with
`stackVec u = K *ᵥ stackVec x` obeys `stackVec x = Φ_x *ᵥ (disturbanceInputLift T D *ᵥ Sum.elim
(x 0) (stackVec w))` and `stackVec u = Φ_u *ᵥ (disturbanceInputLift T D *ᵥ Sum.elim (x 0)
(stackVec w))`. -/
theorem sls_achievable_of_feedback {n_x n_u n_w R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [Fintype n_w]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (D : Matrix n_x n_w R)
    {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R}
    (hK : K.IsBlockLowerTriangular) :
    IsSLSAchievable T A B (slsStateResponse T A B K) (slsInputResponse T A B K) ∧
      ∀ (x : Fin (T + 1) → n_x → R) (u : Fin (T + 1) → n_u → R) (w : Fin T → n_w → R),
        (∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t.castSucc + D *ᵥ w t) →
        stackVec u = K *ᵥ stackVec x →
        stackVec x =
          slsStateResponse T A B K *ᵥ
            (disturbanceInputLift T D *ᵥ Sum.elim (x 0) (stackVec w)) ∧
        stackVec u =
          slsInputResponse T A B K *ᵥ
            (disturbanceInputLift T D *ᵥ Sum.elim (x 0) (stackVec w)) := by
  set Z := blockDownshift T n_x R
  set Ab := perfLiftMatrix T A
  set Bb := perfLiftMatrix T B
  set M := Z * (Ab + Bb * K)
  have hM : M.IsStrictBlockLowerTriangular :=
    isStrictBlockLowerTriangular_blockDownshift_mul_cl A B hK
  have hdet : IsUnit (1 - M).det := (isUnit_iff_isUnit_det _).mp hM.isUnit_one_sub
  have hΦx : (slsStateResponse T A B K).IsBlockLowerTriangular :=
    hM.isBlockLowerTriangular_one_sub_inv
  have hΦu : (slsInputResponse T A B K).IsBlockLowerTriangular :=
    hK.mul hΦx
  have haff : (1 - Z * Ab) * slsStateResponse T A B K - Z * Bb * slsInputResponse T A B K = 1 := by
    rw [slsInputResponse_def, slsStateResponse_def]
    have hfac :
        (1 - Z * Ab) * (1 - M)⁻¹ - Z * Bb * (K * (1 - M)⁻¹) = (1 - M) * (1 - M)⁻¹ := by
      calc
        (1 - Z * Ab) * (1 - M)⁻¹ - Z * Bb * (K * (1 - M)⁻¹)
          = (1 - Z * Ab - Z * Bb * K) * (1 - M)⁻¹ := by
              simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = (1 - M) * (1 - M)⁻¹ := by
              rw [show 1 - Z * Ab - Z * Bb * K = 1 - M by
                simp only [M, Matrix.mul_add, Matrix.mul_assoc, sub_sub]]
    rw [hfac, mul_nonsing_inv _ hdet]
  refine ⟨⟨hΦx, hΦu, haff⟩, fun x u w hdyn huK ↦ ?_⟩
  have hlift := (slsDynamics_iff_lifted A B D x u w).mp hdyn
  have hcl : (1 - M) *ᵥ stackVec x = disturbanceInputLift T D *ᵥ Sum.elim (x 0) (stackVec w) := by
    rw [← hlift, huK]
    simp only [M, Z, Ab, Bb, Matrix.mul_add, add_mulVec, sub_mulVec, mulVec_mulVec, sub_sub]
  have hx :
      stackVec x =
        slsStateResponse T A B K *ᵥ (disturbanceInputLift T D *ᵥ Sum.elim (x 0) (stackVec w)) := by
    rw [slsStateResponse_def, ← hcl, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  refine ⟨hx, ?_⟩
  rw [huK, hx, slsInputResponse_def, mulVec_mulVec]

/-- **Converse SLS parameterization**: for any SLS-achievable pair `(Φ_x, Φ_u)`, the matrix
`Φ_x` is a unit, the state-feedback gain `K := Φ_u * Φ_x⁻¹` is block lower triangular, and for
any initial state `x₀` and disturbance `w`, the trajectories
`xVec := Φ_x *ᵥ (disturbanceInputLift T D *ᵥ Sum.elim x₀ (stackVec w))` and
`uVec := Φ_u *ᵥ (disturbanceInputLift T D *ᵥ Sum.elim x₀ (stackVec w))` satisfy
`uVec = (Φ_u * Φ_x⁻¹) *ᵥ xVec`, initial state `x₀`, and the discrete-time dynamics at every
`t : Fin T`. -/
theorem sls_feedback_of_achievable {n_x n_u n_w R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [Fintype n_w]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (D : Matrix n_x n_w R)
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) R}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R}
    (hΦ : IsSLSAchievable T A B Φ_x Φ_u) :
    IsUnit Φ_x ∧
      (Φ_u * Φ_x⁻¹).IsBlockLowerTriangular ∧
      ∀ (x₀ : n_x → R) (w : Fin T → n_w → R),
        let d := disturbanceInputLift T D *ᵥ Sum.elim x₀ (stackVec w)
        let xVec := Φ_x *ᵥ d
        let uVec := Φ_u *ᵥ d
        uVec = (Φ_u * Φ_x⁻¹) *ᵥ xVec ∧
          (fun i ↦ xVec (0, i)) = x₀ ∧
          ∀ t : Fin T,
            (fun i ↦ xVec (t.succ, i)) =
              A *ᵥ (fun i ↦ xVec (t.castSucc, i)) +
                B *ᵥ (fun i ↦ uVec (t.castSucc, i)) + D *ᵥ w t := by
  have huΦx : IsUnit Φ_x := isUnit_of_isSLSAchievable hΦ
  have hdiag := diag_eq_one_of_isSLSAchievable hΦ
  rcases hΦ with ⟨hΦx, hΦu, haff⟩
  set Z := blockDownshift T n_x R
  set Ab := perfLiftMatrix T A
  set Bb := perfLiftMatrix T B
  have hdetΦx : IsUnit Φ_x.det := (isUnit_iff_isUnit_det Φ_x).mp huΦx
  refine ⟨huΦx, hΦu.mul (hΦx.inv_of_isUnit huΦx), fun x₀ w ↦ ?_⟩
  dsimp only
  set d := disturbanceInputLift T D *ᵥ Sum.elim x₀ (stackVec w)
  set xVec := Φ_x *ᵥ d
  set uVec := Φ_u *ᵥ d
  have hu_eq : uVec = (Φ_u * Φ_x⁻¹) *ᵥ xVec := by
    simp only [uVec, xVec, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul Φ_x hdetΦx,
      Matrix.mul_one]
  have hx0 : (fun i ↦ xVec (0, i)) = x₀ := by
    ext i
    simp only [xVec, mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single 0]
    · simp only [hdiag 0, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      exact disturbanceInputLift_mulVec_zero D x₀ w i
    · intro s _ hs0
      have hpos : (0 : Fin (T + 1)) < s := Fin.pos_iff_ne_zero.mpr hs0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hΦx 0 s i j hpos, zero_mul]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  refine ⟨hu_eq, hx0, ?_⟩
  let x : Fin (T + 1) → n_x → R := fun s i ↦ xVec (s, i)
  let u : Fin (T + 1) → n_u → R := fun s i ↦ uVec (s, i)
  have hstack_x : stackVec x = xVec := rfl
  have hstack_u : stackVec u = uVec := rfl
  have hlift :
      (1 - Z * Ab) *ᵥ stackVec x - Z *ᵥ (Bb *ᵥ stackVec u) =
        disturbanceInputLift T D *ᵥ Sum.elim (x 0) (stackVec w) := by
    rw [hstack_x, hstack_u, show x 0 = x₀ from hx0]
    simp only [xVec, uVec, mulVec_mulVec, ← sub_mulVec, ← Matrix.mul_assoc, haff, one_mulVec]
    rfl
  exact (slsDynamics_iff_lifted A B D x u w).mpr hlift

end SLSParameterization

/-! ### 4. Perturbed closed-loop SLS response and concrete witness -/

section SLSPerturbation

/-- **Perturbed closed-loop SLS response**: if `(Φ_x, Φ_u)` is SLS-achievable and `Δ` is block
lower triangular, then `N := blockDownshift T n_x R * perfLiftMatrix T B * Δ` is strictly block
lower triangular, `1 - N` is a unit with inverse `neumannSum N`, the perturbed pair
`(Φ_x * (1 - N)⁻¹, (Φ_u + Δ) * (1 - N)⁻¹)` is SLS-achievable, and the feedback controller
`K' := (Φ_u + Δ) * Φ_x⁻¹` is block lower triangular, equals
`((Φ_u + Δ) * (1 - N)⁻¹) * (Φ_x * (1 - N)⁻¹)⁻¹`, and achieves the closed-loop state and input
responses `Φ_x * (1 - N)⁻¹ * disturbanceInputLift T D` and
`(Φ_u + Δ) * (1 - N)⁻¹ * disturbanceInputLift T D`. -/
theorem sls_perturbed_closedLoop {n_x n_u n_w R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R) (D : Matrix n_x n_w R)
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) R}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R}
    (hΦ : IsSLSAchievable T A B Φ_x Φ_u)
    {Δ : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R}
    (hΔ : Δ.IsBlockLowerTriangular) :
    let N := blockDownshift T n_x R * perfLiftMatrix T B * Δ
    N.IsStrictBlockLowerTriangular ∧
      IsUnit (1 - N) ∧
      (1 - N)⁻¹ = neumannSum N ∧
      IsSLSAchievable T A B (Φ_x * (1 - N)⁻¹) ((Φ_u + Δ) * (1 - N)⁻¹) ∧
      ((Φ_u + Δ) * Φ_x⁻¹).IsBlockLowerTriangular ∧
      (Φ_u + Δ) * Φ_x⁻¹ = ((Φ_u + Δ) * (1 - N)⁻¹) * (Φ_x * (1 - N)⁻¹)⁻¹ ∧
      slsStateResponse T A B ((Φ_u + Δ) * Φ_x⁻¹) * disturbanceInputLift T D =
        Φ_x * (1 - N)⁻¹ * disturbanceInputLift T D ∧
      slsInputResponse T A B ((Φ_u + Δ) * Φ_x⁻¹) * disturbanceInputLift T D =
        (Φ_u + Δ) * (1 - N)⁻¹ * disturbanceInputLift T D := by
  dsimp only
  set Z := blockDownshift T n_x R
  set Ab := perfLiftMatrix T A
  set Bb := perfLiftMatrix T B
  set N := Z * Bb * Δ
  have huΦx : IsUnit Φ_x := isUnit_of_isSLSAchievable hΦ
  rcases hΦ with ⟨hΦx, hΦu, haff⟩
  have hN : N.IsStrictBlockLowerTriangular :=
    ((isStrictBlockLowerTriangular_blockDownshift T n_x R).mul_left
      (isBlockLowerTriangular_perfLiftMatrix B)).mul_left hΔ
  have huN : IsUnit (1 - N) := hN.isUnit_one_sub
  have hdetN : IsUnit (1 - N).det := (isUnit_iff_isUnit_det _).mp huN
  have hinvN : (1 - N)⁻¹ = neumannSum N := hN.one_sub_inv_eq_neumannSum
  have hinvBLT : ((1 - N)⁻¹).IsBlockLowerTriangular := hN.isBlockLowerTriangular_one_sub_inv
  have hΦx' : (Φ_x * (1 - N)⁻¹).IsBlockLowerTriangular := hΦx.mul hinvBLT
  have hΦu' : ((Φ_u + Δ) * (1 - N)⁻¹).IsBlockLowerTriangular := (hΦu.add hΔ).mul hinvBLT
  have haff' :
      (1 - Z * Ab) * (Φ_x * (1 - N)⁻¹) - Z * Bb * ((Φ_u + Δ) * (1 - N)⁻¹) = 1 := by
    calc
      (1 - Z * Ab) * (Φ_x * (1 - N)⁻¹) - Z * Bb * ((Φ_u + Δ) * (1 - N)⁻¹)
        = ((1 - Z * Ab) * Φ_x - Z * Bb * (Φ_u + Δ)) * (1 - N)⁻¹ := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (((1 - Z * Ab) * Φ_x - Z * Bb * Φ_u) - N) * (1 - N)⁻¹ := by
            rw [Matrix.mul_add, Matrix.mul_assoc, ← sub_sub]
      _ = (1 - N) * (1 - N)⁻¹ := by rw [haff]
      _ = 1 := mul_nonsing_inv _ hdetN
  have hach' : IsSLSAchievable T A B (Φ_x * (1 - N)⁻¹) ((Φ_u + Δ) * (1 - N)⁻¹) :=
    ⟨hΦx', hΦu', haff'⟩
  have huΦx' : IsUnit (Φ_x * (1 - N)⁻¹) := isUnit_of_isSLSAchievable hach'
  have hdetΦx : IsUnit Φ_x.det := (isUnit_iff_isUnit_det _).mp huΦx
  have hdetΦx' : IsUnit (Φ_x * (1 - N)⁻¹).det := (isUnit_iff_isUnit_det _).mp huΦx'
  have hK'BLT : ((Φ_u + Δ) * Φ_x⁻¹).IsBlockLowerTriangular :=
    (hΦu.add hΔ).mul (hΦx.inv_of_isUnit huΦx)
  have hK'_eq :
      (Φ_u + Δ) * Φ_x⁻¹ = ((Φ_u + Δ) * (1 - N)⁻¹) * (Φ_x * (1 - N)⁻¹)⁻¹ := by
    have hmul :
        ((Φ_u + Δ) * Φ_x⁻¹) * (Φ_x * (1 - N)⁻¹) = (Φ_u + Δ) * (1 - N)⁻¹ := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Φ_x⁻¹ Φ_x,
        nonsing_inv_mul Φ_x hdetΦx, Matrix.one_mul]
    calc
      (Φ_u + Δ) * Φ_x⁻¹
        = ((Φ_u + Δ) * Φ_x⁻¹) * 1 := (Matrix.mul_one _).symm
      _ = ((Φ_u + Δ) * Φ_x⁻¹) * ((Φ_x * (1 - N)⁻¹) * (Φ_x * (1 - N)⁻¹)⁻¹) := by
            rw [mul_nonsing_inv _ hdetΦx']
      _ = (((Φ_u + Δ) * Φ_x⁻¹) * (Φ_x * (1 - N)⁻¹)) * (Φ_x * (1 - N)⁻¹)⁻¹ :=
            (Matrix.mul_assoc _ _ _).symm
      _ = ((Φ_u + Δ) * (1 - N)⁻¹) * (Φ_x * (1 - N)⁻¹)⁻¹ := by rw [hmul]
  set K' := (Φ_u + Δ) * Φ_x⁻¹
  have hcl_x : slsStateResponse T A B K' = Φ_x * (1 - N)⁻¹ := by
    have hM' : (Z * (Ab + Bb * K')).IsStrictBlockLowerTriangular :=
      isStrictBlockLowerTriangular_blockDownshift_mul_cl A B hK'BLT
    have hdetM' : IsUnit (1 - Z * (Ab + Bb * K')).det :=
      (isUnit_iff_isUnit_det _).mp hM'.isUnit_one_sub
    have hprod : (1 - Z * (Ab + Bb * K')) * (Φ_x * (1 - N)⁻¹) = 1 := by
      have hBbK : Z * Bb * K' * (Φ_x * (1 - N)⁻¹) = Z * Bb * ((Φ_u + Δ) * (1 - N)⁻¹) := by
        simp only [K', Matrix.mul_assoc, ← Matrix.mul_assoc Φ_x⁻¹ Φ_x,
          nonsing_inv_mul Φ_x hdetΦx, Matrix.one_mul]
      calc
        (1 - Z * (Ab + Bb * K')) * (Φ_x * (1 - N)⁻¹)
          = (1 - Z * Ab - Z * Bb * K') * (Φ_x * (1 - N)⁻¹) := by
              rw [Matrix.mul_add, Matrix.mul_assoc, ← sub_sub]
        _ = (1 - Z * Ab) * (Φ_x * (1 - N)⁻¹) - Z * Bb * K' * (Φ_x * (1 - N)⁻¹) := by
              rw [Matrix.sub_mul, Matrix.mul_assoc]
        _ = (1 - Z * Ab) * (Φ_x * (1 - N)⁻¹) - Z * Bb * ((Φ_u + Δ) * (1 - N)⁻¹) := by
              rw [hBbK]
        _ = 1 := haff'
    rw [slsStateResponse_def]
    calc
      (1 - Z * (Ab + Bb * K'))⁻¹
        = (1 - Z * (Ab + Bb * K'))⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 - Z * (Ab + Bb * K'))⁻¹ * ((1 - Z * (Ab + Bb * K')) * (Φ_x * (1 - N)⁻¹)) := by
            rw [hprod]
      _ = ((1 - Z * (Ab + Bb * K'))⁻¹ * (1 - Z * (Ab + Bb * K'))) * (Φ_x * (1 - N)⁻¹) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (Φ_x * (1 - N)⁻¹) := by rw [nonsing_inv_mul _ hdetM']
      _ = Φ_x * (1 - N)⁻¹ := Matrix.one_mul _
  have hcl_u : slsInputResponse T A B K' = (Φ_u + Δ) * (1 - N)⁻¹ := by
    rw [slsInputResponse_def, hcl_x]
    simp only [K', Matrix.mul_assoc, ← Matrix.mul_assoc Φ_x⁻¹ Φ_x,
      nonsing_inv_mul Φ_x hdetΦx, Matrix.one_mul]
  exact ⟨hN, huN, hinvN, hach', hK'BLT, hK'_eq,
    congrArg (· * disturbanceInputLift T D) hcl_x,
    congrArg (· * disturbanceInputLift T D) hcl_u⟩

/-- Concrete horizon-`1` (`Fin 2`) witness over `ℚ`: for $A = 1$, $B = 1$, $D = 1$ in scalar
dimension `Fin 1`, with lower-triangular feedback gain $K = \begin{pmatrix} 1 & 0 \\ 1 & 1
\end{pmatrix}$ and perturbation $\Delta = I$, the induced responses $(\Phi_x, \Phi_u)$ are
SLS-achievable with $\Phi_x \ne 1$, and the perturbed closed-loop operator
$N = Z \bar{B} \Delta \ne 0$ satisfies $(I - N)^{-1} = \sum_{k=0}^{1} N^k$ and realizes the
perturbed disturbance-to-state response. -/
theorem exists_sls_fin_two_witness :
    ∃ (A B D : Matrix (Fin 1) (Fin 1) ℚ)
      (K Δ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℚ),
      IsSLSAchievable 1 A B (slsStateResponse 1 A B K) (slsInputResponse 1 A B K) ∧
      slsStateResponse 1 A B K ≠ 1 ∧
      let N := blockDownshift 1 (Fin 1) ℚ * perfLiftMatrix 1 B * Δ
      N ≠ 0 ∧
      (1 - N)⁻¹ = neumannSum N ∧
      slsStateResponse 1 A B ((slsInputResponse 1 A B K + Δ) * (slsStateResponse 1 A B K)⁻¹) *
        disturbanceInputLift 1 D =
        slsStateResponse 1 A B K * (1 - N)⁻¹ * disturbanceInputLift 1 D := by
  let A : Matrix (Fin 1) (Fin 1) ℚ := 1
  let B : Matrix (Fin 1) (Fin 1) ℚ := 1
  let D : Matrix (Fin 1) (Fin 1) ℚ := 1
  let K : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℚ :=
    Matrix.of fun p q ↦ if q.1 ≤ p.1 then 1 else 0
  let Δ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℚ := 1
  have hK : K.IsBlockLowerTriangular := by
    intro t τ i j hlt
    simp [K, not_le.mpr hlt]
  have hΔ : Δ.IsBlockLowerTriangular := isBlockLowerTriangular_one
  have hach := (sls_achievable_of_feedback 1 A B D hK).1
  have hpert := sls_perturbed_closedLoop 1 A B D hach hΔ
  have hΦx_ne : slsStateResponse 1 A B K ≠ 1 := by
    intro heq
    have haff := hach.2.2
    rw [heq, Matrix.mul_one, slsInputResponse_def, heq, Matrix.mul_one] at haff
    have h10 := congrFun (congrFun haff (1, 0)) (0, 0)
    simp [blockDownshift_apply, perfLiftMatrix_apply, A, B, K, Matrix.mul_apply,
      Fintype.sum_prod_type] at h10
    norm_num at h10
  have hN_ne : blockDownshift 1 (Fin 1) ℚ * perfLiftMatrix 1 B * Δ ≠ 0 := by
    intro heq
    have h10 := congrFun (congrFun heq (1, 0)) (0, 0)
    simp [blockDownshift_apply, perfLiftMatrix_apply, B, Δ, Matrix.mul_apply,
      Fintype.sum_prod_type] at h10
  exact ⟨A, B, D, K, Δ, hach, hΦx_ne, hN_ne, hpert.2.2.1, hpert.2.2.2.2.2.2.1⟩

end SLSPerturbation

end Matrix
