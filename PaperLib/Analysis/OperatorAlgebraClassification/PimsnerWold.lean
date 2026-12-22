module

public import PaperLib.Analysis.OperatorAlgebraClassification.PimsnerToeplitz

/-!
# Elementary Wold Decomposition and Matrix Compression Bound for `PVToeplitz`

Proves the universal norm estimate `norm_toeplitzElem_le` for covariant isometric
representations $(\rho, W)$ of $(A, \alpha)$ on a Hilbert space $K$ via an elementary
telescoping Wold decomposition $K = K_s \oplus K_u$ and finite matrix compression.

## Main declarations

- `isoPow`: signed powers $W^{[k]}$ of an element in a $*$-ring ($W^n$ for $k = n \ge 0$,
  $(W^*)^{n+1}$ for $k = -(n+1) < 0$), together with its operator/symbol evaluations on
  `PVToeplitz` (`op_isoPow_pv`, `sym_isoPow_pv`).
- `toeplitzPoly`, `toeplitzCompact`: polynomial part $\sum_k W^{[k]} \rho(c_k)$ and finite-rank
  compact part $\sum_{i,j < N} W^i \rho(M_{ij})(1 - W W^*)(W^*)^j$ of a Toeplitz normal form.
- `woldKernel`, `woldUnitarySpace`: wandering subspace $K_0 = \ker(W^*)$ and unitary subspace
  $K_u = \bigcap_{n \ge 0} \mathrm{ran}(W^n)$ of an isometry $W \in \mathcal{B}(K)$, with
  completeness instances `instCompleteSpaceWoldKernel`, `instCompleteSpaceWoldUnitarySpace`.
- `covariant_star_iso`, `covariant_proj_comm`, `covariant_isoPow_mul`: algebraic covariance
  identities for $(A, \alpha)$ and an isometry $W$.
- `norm_toeplitzElem_le`: universal norm bound for normal-form elements in any isometric
  covariant representation $(\rho, W)$ on a Hilbert space $K$.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace CStarAlgebra

/-! ### Section 3: Elementary Wold Decomposition and Matrix Compression Bound -/

section WoldDecomposition

/-- Signed powers of an isometry $W$ in a $*$-ring:
$W^{[n]} = W^n$ and $W^{[-(n+1)]} = (W^*)^{n+1}$. -/
def isoPow {R : Type*} [Ring R] [Star R] (W : R) : ℤ → R
  | Int.ofNat n => W ^ n
  | Int.negSucc n => star W ^ (n + 1)

/-- The zeroth signed power `isoPow W 0` is `1`. -/
@[simp] lemma isoPow_zero {R : Type*} [Ring R] [Star R] (W : R) : isoPow W 0 = 1 := pow_zero W

/-- The first signed power `isoPow W 1` is `W`. -/
@[simp] lemma isoPow_one {R : Type*} [Ring R] [Star R] (W : R) : isoPow W 1 = W := pow_one W

/-- On nonnegative integers `(n : ℤ)`, `isoPow W` equals `W ^ n`. -/
@[simp] lemma isoPow_ofNat {R : Type*} [Ring R] [Star R] (W : R) (n : ℕ) :
    isoPow W (n : ℤ) = W ^ n := rfl

/-- On negated natural numbers `-(n : ℤ)`, `isoPow W` equals `star W ^ n`. -/
lemma isoPow_neg_ofNat {R : Type*} [Ring R] [Star R] (W : R) (n : ℕ) :
    isoPow W (-(n : ℤ)) = star W ^ n := by
  cases n with
  | zero => simp
  | succ m => rfl

/-- Signed powers of the unilateral shift `hilbertShift H` coincide with `shiftPow H`. -/
lemma isoPow_hilbertShift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : ℤ) :
    isoPow (hilbertShift H) k = shiftPow H k := by
  cases k <;> rfl

/-- Signed powers of a unitary element `W : unitary B` agree with its integer power `W ^ k`. -/
lemma isoPow_unitary {B : Type*} [CStarAlgebra B] (W : unitary B) (k : ℤ) :
    isoPow (W : B) k = ((W ^ k : unitary B) : B) := by
  cases k with
  | ofNat n => simp [isoPow]
  | negSucc n =>
    change star (W : B) ^ (n + 1) = ((W ^ (-((n + 1 : ℕ) : ℤ)) : unitary B) : B)
    rw [zpow_neg, zpow_natCast]
    change star (W : B) ^ (n + 1) = star ((W ^ (n + 1) : unitary B) : B)
    rw [SubmonoidClass.coe_pow, star_pow]

/-- The operator component of `isoPow (PVToeplitz.iso π α) k` is `shiftPow H k`. -/
lemma op_isoPow_pv {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) :
    PVToeplitz.op π α (isoPow (PVToeplitz.iso π α) k) = shiftPow H k := by
  cases k with
  | ofNat n =>
    change (PVToeplitz.opHom π α) (PVToeplitz.iso π α ^ n) = hilbertShift H ^ n
    rw [map_pow]; rfl
  | negSucc n =>
    change (PVToeplitz.opHom π α) (star (PVToeplitz.iso π α) ^ (n + 1)) =
      star (hilbertShift H) ^ (n + 1)
    rw [map_pow, map_star]; rfl

/-- The symbol component of `isoPow (PVToeplitz.iso π α) k` is the $k$-th unitary shift power in
`CrossedProductZ π α`. -/
lemma sym_isoPow_pv {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) :
    PVToeplitz.sym π α (isoPow (PVToeplitz.iso π α) k) =
      ((CrossedProductZ.shift π α ^ k : unitary (CrossedProductZ π α)) :
        CrossedProductZ π α) := by
  rw [← isoPow_unitary]
  cases k with
  | ofNat n =>
    change (PVToeplitz.symHom π α) (PVToeplitz.iso π α ^ n) = _
    rw [map_pow]; rfl
  | negSucc n =>
    change (PVToeplitz.symHom π α) (star (PVToeplitz.iso π α) ^ (n + 1)) = _
    rw [map_pow, map_star]; rfl

/-- Polynomial part $\sum_k W^{[k]} \rho(c_k)$ of a Toeplitz normal form in a $*$-algebra. -/
noncomputable def toeplitzPoly {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (c : ℤ →₀ A) : B :=
  c.sum fun k a ↦ isoPow W k * ρ a

/-- Definitional unfolding lemma for `toeplitzPoly`. -/
lemma toeplitzPoly_def {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (c : ℤ →₀ A) :
    toeplitzPoly ρ W c = c.sum fun k a ↦ isoPow W k * ρ a := rfl

/-- Finite-rank compact part $\sum_{i,j < N} W^i \rho(M_{ij}) (1 - W W^*) (W^*)^j$. -/
def toeplitzCompact {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (N : ℕ) (M : Fin N → Fin N → A) : B :=
  ∑ i : Fin N, ∑ j : Fin N, W ^ i.val * ρ (M i j) * (1 - W * star W) * star W ^ j.val

/-- Definitional unfolding lemma for `toeplitzCompact`. -/
lemma toeplitzCompact_def {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : B) (N : ℕ) (M : Fin N → Fin N → A) :
    toeplitzCompact ρ W N M =
      ∑ i : Fin N, ∑ j : Fin N, W ^ i.val * ρ (M i j) * (1 - W * star W) * star W ^ j.val := rfl

/-- The operator component of a polynomial Toeplitz element in `PVToeplitz π α` is the
positive-half compression of `CrossedProductZ.poly π α c`. -/
lemma op_toeplitzPoly_pv {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CStarAlgebra A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (c : ℤ →₀ A) :
    PVToeplitz.op π α (toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c) =
      pvToeplitzSection π α (CrossedProductZ.poly π α c) := by
  rw [pvToeplitzSection_poly, toeplitzPoly, Finsupp.sum, Finsupp.sum]
  change (PVToeplitz.opHom π α) (∑ k ∈ c.support, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, PVToeplitz.opHom_apply, PVToeplitz.opHom_apply, op_isoPow_pv, PVToeplitz.op_baseIncl]

/-- The symbol component of a polynomial Toeplitz element in `PVToeplitz π α` is
`CrossedProductZ.poly π α c`. -/
lemma sym_toeplitzPoly_pv {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CStarAlgebra A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (c : ℤ →₀ A) :
    PVToeplitz.sym π α (toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c) =
      CrossedProductZ.poly π α c := by
  rw [CrossedProductZ.poly_eq_sum, toeplitzPoly, Finsupp.sum, Finsupp.sum]
  change (PVToeplitz.symHom π α) (∑ k ∈ c.support, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, PVToeplitz.symHom_apply, PVToeplitz.symHom_apply, sym_isoPow_pv,
    PVToeplitz.sym_baseIncl]

private lemma hilbertShift_pow_comp_coordIncl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (i : ℕ) :
    (hilbertShift H ^ i).comp (coordIncl H 0) = coordIncl H i := by
  induction i with
  | zero => ext; rfl
  | succ i ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, ih,
      hilbertShift_comp_coordIncl]

private lemma coordEval_comp_star_hilbertShift_pow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (j : ℕ) :
    (coordEval H 0).comp (star (hilbertShift H) ^ j) = coordEval H j := by
  induction j with
  | zero => ext; rfl
  | succ j ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ih,
      coordEval_comp_star_hilbertShift]

/-- The operator component of a finite-rank compact Toeplitz element in `PVToeplitz π α` is the
matrix representation `cstarMatrixRep π N` of `M`. -/
lemma op_toeplitzCompact_pv {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CStarAlgebra A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (N : ℕ) (M : Fin N → Fin N → A) :
    PVToeplitz.op π α (toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M) =
      cstarMatrixRep π N (CStarMatrix.ofMatrix (Matrix.of M)) := by
  rw [toeplitzCompact]
  change (PVToeplitz.opHom π α) (∑ i : Fin N, ∑ j : Fin N, _) =
    ∑ i : Fin N, ∑ j : Fin N, (coordIncl H i.val).comp ((π (M i j)).comp (coordEval H j.val))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : PVToeplitz.op π α (PVToeplitz.baseIncl π α (M i j) *
      (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α))) =
      (coordIncl H 0).comp ((π (M i j)).comp (coordEval H 0)) := by
    rw [PVToeplitz.baseIncl_mul_proj_eq_compactTopLeft, PVToeplitz.op_incl,
      compactVal_compactTopLeft]
    rfl
  change ((hilbertShift H ^ i.val).comp
      ((PVToeplitz.op π α (PVToeplitz.baseIncl π α (M i j) *
        (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α)))).comp
        (star (hilbertShift H) ^ j.val))) = _
  rw [hterm, ← ContinuousLinearMap.comp_assoc (hilbertShift H ^ i.val),
    ← ContinuousLinearMap.comp_assoc (hilbertShift H ^ i.val),
    hilbertShift_pow_comp_coordIncl, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, coordEval_comp_star_hilbertShift_pow]

/-- The symbol component of a finite-rank compact Toeplitz element in `PVToeplitz π α` is `0`. -/
lemma sym_toeplitzCompact_pv {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CStarAlgebra A] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (N : ℕ) (M : Fin N → Fin N → A) :
    PVToeplitz.sym π α (toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M) =
      0 := by
  rw [toeplitzCompact]
  change (PVToeplitz.symHom π α) (∑ i : Fin N, ∑ j : Fin N, _) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : PVToeplitz.sym π α (PVToeplitz.baseIncl π α (M i j) *
      (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α))) = 0 := by
    rw [PVToeplitz.baseIncl_mul_proj_eq_compactTopLeft, PVToeplitz.sym_incl]
  change PVToeplitz.sym π α (PVToeplitz.iso π α ^ i.val) *
      PVToeplitz.sym π α (PVToeplitz.baseIncl π α (M i j) *
        (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α))) *
      PVToeplitz.sym π α (star (PVToeplitz.iso π α) ^ j.val) = 0
  rw [h0, mul_zero, zero_mul]

/-- Wandering subspace $K_0 = \ker(W^*)$ for an isometry $W \in \mathcal{B}(K)$. -/
noncomputable def woldKernel {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (W : K →L[ℂ] K) : Submodule ℂ K :=
  LinearMap.ker (star W).toLinearMap

/-- The wandering subspace `woldKernel W` is a closed, hence complete, subspace of `K`. -/
instance instCompleteSpaceWoldKernel {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (W : K →L[ℂ] K) : CompleteSpace (woldKernel W) :=
  (isClosed_singleton.preimage (star W).continuous).completeSpace_coe

/-- Unitary subspace $K_u = \bigcap_{n \ge 0} \mathrm{ran}(W^n) = \{v \mid \forall n,\;
W^n (W^*)^n v = v\}$ for an isometry $W \in \mathcal{B}(K)$. -/
noncomputable def woldUnitarySpace {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (W : K →L[ℂ] K) : Submodule ℂ K where
  carrier := {v : K | ∀ n : ℕ, (W ^ n * star W ^ n) v = v}
  add_mem' {u v} hu hv n := by rw [map_add, hu n, hv n]
  zero_mem' n := map_zero _
  smul_mem' c {v} hv n := by rw [map_smul, hv n]

/-- The unitary subspace `woldUnitarySpace W` is a closed, hence complete, subspace of `K`. -/
instance instCompleteSpaceWoldUnitarySpace {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (W : K →L[ℂ] K) :
    CompleteSpace (woldUnitarySpace W) := by
  have hcl : IsClosed (woldUnitarySpace W : Set K) := by
    have heq : (woldUnitarySpace W : Set K) =
        ⋂ n : ℕ, {v : K | (W ^ n * star W ^ n) v = v} := by
      ext v; simp [woldUnitarySpace]
    rw [heq]
    exact isClosed_iInter fun n ↦ isClosed_eq (W ^ n * star W ^ n).continuous continuous_id
  exact hcl.completeSpace_coe

/-- Restriction of a bounded operator to an invariant submodule. -/
private noncomputable def restrictCLM {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (S : Submodule ℂ K) (T : K →L[ℂ] K) (hT : ∀ v ∈ S, T v ∈ S) : S →L[ℂ] S :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨T v.val, hT v.val v.property⟩
      map_add' := fun u v ↦ Subtype.ext (map_add T u.val v.val)
      map_smul' := fun c v ↦ Subtype.ext (map_smul T c v.val) }
    ‖T‖ fun v ↦ ContinuousLinearMap.le_opNorm T v.val

private lemma restrictCLM_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (S : Submodule ℂ K) (T : K →L[ℂ] K) (hT : ∀ v ∈ S, T v ∈ S) (v : S) :
    (restrictCLM S T hT v : K) = T v.val := rfl

private lemma restrictCLM_star {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : Submodule ℂ K) [CompleteSpace S]
    (T : K →L[ℂ] K) (hT : ∀ v ∈ S, T v ∈ S) (hTs : ∀ v ∈ S, star T v ∈ S) :
    star (restrictCLM S T hT) = restrictCLM S (star T) hTs := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint (restrictCLM S T hT), ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  change ⟪(star T) u.val, v.val⟫_ℂ = ⟪u.val, T v.val⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Restriction of a $*$-representation to a reducing closed submodule. -/
private noncomputable def restrictRep {K A : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [CStarAlgebra A] (S : Submodule ℂ K) [CompleteSpace S]
    (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (hρ : ∀ a v, v ∈ S → ρ a v ∈ S) :
    A →⋆ₐ[ℂ] (S →L[ℂ] S) where
  toFun a := restrictCLM S (ρ a) (hρ a)
  map_one' := by ext v; simp [restrictCLM_apply]
  map_mul' a b := by ext v; simp [restrictCLM_apply]
  map_zero' := by ext v; simp [restrictCLM_apply]
  map_add' a b := by ext v; simp [restrictCLM_apply]
  commutes' c := by
    ext v
    change ρ (algebraMap ℂ A c) v.val = (c • v).val
    have hc : ρ (algebraMap ℂ A c) = algebraMap ℂ (K →L[ℂ] K) c := ρ.commutes c
    rw [hc]; rfl
  map_star' a := by
    rw [restrictCLM_star S (ρ a) (hρ a) (fun v hv ↦ by rw [← map_star]; exact hρ (star a) v hv)]
    ext v; simp [restrictCLM_apply, map_star]

private lemma star_pow_mul_pow_eq_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {W : K →L[ℂ] K} (hW : star W * W = 1) (n : ℕ) :
    star W ^ n * W ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (star W) W, hW, one_mul, ih]

private lemma inner_iso_pow_woldKernel {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {W : K →L[ℂ] K} (hW : star W * W = 1)
    {m n : ℕ} (x y : woldKernel W) :
    ⟪(W ^ m) x.val, (W ^ n) y.val⟫_ℂ = if m = n then ⟪x.val, y.val⟫_ℂ else 0 := by
  have hst : ∀ r : ℕ, (W ^ r).adjoint = star W ^ r := fun r ↦ by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow]
  have hker : ∀ z : woldKernel W, (star W) z.val = 0 := fun z ↦ z.property
  have hmul : ∀ (a b : ℕ) (z : woldKernel W), a < b →
      ⟪(W ^ a) z.val, (W ^ b) y.val⟫_ℂ = 0 := by
    intro a b z hab
    rw [← ContinuousLinearMap.adjoint_inner_right, hst]
    have hsub : b = a + ((b - a - 1) + 1) := by omega
    rw [hsub, pow_add]
    change ⟪z.val, ((star W ^ a * W ^ a) * W ^ (b - a - 1 + 1)) y.val⟫_ℂ = 0
    rw [star_pow_mul_pow_eq_one hW a, one_mul, pow_succ']
    change ⟪z.val, W ((W ^ (b - a - 1)) y.val)⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hker z,
      inner_zero_left]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte]
    exact hmul m n x hlt
  · simp only [↓reduceIte]
    rw [← ContinuousLinearMap.adjoint_inner_right, hst]
    change ⟪x.val, (star W ^ m * W ^ m) y.val⟫_ℂ = ⟪x.val, y.val⟫_ℂ
    rw [star_pow_mul_pow_eq_one hW m]; rfl
  · simp only [hgt.ne', ↓reduceIte]
    rw [← inner_conj_symm]
    have h0 : ⟪(W ^ n) y.val, (W ^ m) x.val⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hst]
      have hsub : m = n + ((m - n - 1) + 1) := by omega
      rw [hsub, pow_add]
      change ⟪y.val, ((star W ^ n * W ^ n) * W ^ (m - n - 1 + 1)) x.val⟫_ℂ = 0
      rw [star_pow_mul_pow_eq_one hW n, one_mul, pow_succ']
      change ⟪y.val, W ((W ^ (m - n - 1)) x.val)⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hker y,
        inner_zero_left]
    rw [h0, map_zero]

private lemma norm_sq_sum_iso_pow {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {W : K →L[ℂ] K} (hW : star W * W = 1)
    (s : Finset ℕ) (f : ℕ → woldKernel W) :
    ‖∑ n ∈ s, (W ^ n) (f n).val‖ ^ 2 = ∑ n ∈ s, ‖(f n).val‖ ^ 2 := by
  have hin : ⟪∑ m ∈ s, (W ^ m) (f m).val, ∑ n ∈ s, (W ^ n) (f n).val⟫_ℂ =
      ∑ n ∈ s, ⟪(f n).val, (f n).val⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [inner_sum]
    simp_rw [inner_iso_pow_woldKernel hW]
    rw [Finset.sum_ite_eq s m (fun x ↦ ⟪(f m).val, (f x).val⟫_ℂ)]
    simp [hm]
  have hre := congrArg Complex.re hin
  simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    Complex.re_sum, Complex.ofReal_re] using hre

private lemma cauchySeq_woldSum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {W : K →L[ℂ] K} (hW : star W * W = 1)
    (ζ : HilbertSeq (woldKernel W)) :
    CauchySeq fun N : ℕ ↦ ∑ n ∈ Finset.range N, (W ^ n) (ζ n).val := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsum : Summable (fun n : ℕ ↦ ‖(ζ n).val‖ ^ 2) := (hasSum_norm_sq_hilbertSeq ζ).summable
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖(ζ n).val‖ ^ 2)
      Filter.atTop (nhds (∑' n, ‖(ζ n).val‖ ^ 2)) := hsum.hasSum.tendsto_sum_nat
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  wlog hle : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hle)
  rw [dist_eq_norm]
  have hdiff : ∑ k ∈ Finset.range m, (W ^ k) (ζ k).val - ∑ k ∈ Finset.range n, (W ^ k) (ζ k).val =
      -(∑ k ∈ Finset.Ico m n, (W ^ k) (ζ k).val) := by
    rw [← Finset.sum_range_add_sum_Ico _ hle]; abel
  rw [hdiff, norm_neg]
  have hsq : ‖∑ k ∈ Finset.Ico m n, (W ^ k) (ζ k).val‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_sum_iso_pow hW]
    have hdist := hN₀ n hn m hm
    rw [Real.dist_eq] at hdist
    have hge : 0 ≤ ∑ k ∈ Finset.Ico m n, ‖(ζ k).val‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsub : ∑ k ∈ Finset.range n, ‖(ζ k).val‖ ^ 2 - ∑ k ∈ Finset.range m, ‖(ζ k).val‖ ^ 2 =
        ∑ k ∈ Finset.Ico m n, ‖(ζ k).val‖ ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico _ hle]; ring
    rw [hsub, abs_of_nonneg hge] at hdist
    exact hdist
  nlinarith [norm_nonneg (∑ k ∈ Finset.Ico m n, (W ^ k) (ζ k).val)]

/-- Wold shift isometry $U_s : \ell^2(\mathbb{N}, \ker W^*) \to K$,
$U_s(\zeta) = \sum_{n=0}^\infty W^n \zeta_n$. -/
private noncomputable def woldShiftIso {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {W : K →L[ℂ] K} (hW : star W * W = 1) :
    HilbertSeq (woldKernel W) →L[ℂ] K :=
  let toFun (ζ : HilbertSeq (woldKernel W)) : K :=
    (cauchySeq_tendsto_of_complete (cauchySeq_woldSum hW ζ)).choose
  have hlim : ∀ ζ, Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (W ^ n) (ζ n).val)
      Filter.atTop (nhds (toFun ζ)) := fun ζ ↦
    (cauchySeq_tendsto_of_complete (cauchySeq_woldSum hW ζ)).choose_spec
  LinearIsometry.toContinuousLinearMap
    { toFun := toFun
      map_add' := fun ξ η ↦ tendsto_nhds_unique (hlim (ξ + η)) (by
        have h := (hlim ξ).add (hlim η)
        simpa only [← Finset.sum_add_distrib, ← map_add, FunLike.coe_add, Pi.add_apply,
          Submodule.coe_add] using h)
      map_smul' := fun c ξ ↦ tendsto_nhds_unique (hlim (c • ξ)) (by
        have h := (hlim ξ).const_smul c
        simpa only [Finset.smul_sum, ← map_smul, FunLike.coe_smul, Pi.smul_apply,
          Submodule.coe_smul, RingHom.id_apply] using h)
      norm_map' := fun ζ ↦ by
        have h1 : Filter.Tendsto (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, (W ^ n) (ζ n).val‖ ^ 2)
            Filter.atTop (nhds (‖toFun ζ‖ ^ 2)) :=
          ((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp (hlim ζ)
        have h2 : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖(ζ n).val‖ ^ 2)
            Filter.atTop (nhds (‖ζ‖ ^ 2)) :=
          (hasSum_norm_sq_hilbertSeq ζ).tendsto_sum_nat
        have heq : (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, (W ^ n) (ζ n).val‖ ^ 2) =
            fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖(ζ n).val‖ ^ 2 :=
          funext fun N ↦ norm_sq_sum_iso_pow hW (Finset.range N) (fun n ↦ ζ n)
        rw [heq] at h1
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (tendsto_nhds_unique h1 h2) }

private lemma tendsto_woldShiftIso {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {W : K →L[ℂ] K} (hW : star W * W = 1)
    (ζ : HilbertSeq (woldKernel W)) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (W ^ n) (ζ n).val)
      Filter.atTop (nhds (woldShiftIso hW ζ)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_woldSum hW ζ)).choose_spec

private lemma norm_woldShiftIso_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {W : K →L[ℂ] K} (hW : star W * W = 1)
    (ζ : HilbertSeq (woldKernel W)) :
    ‖woldShiftIso hW ζ‖ = ‖ζ‖ := by
  have h1 : Filter.Tendsto (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, (W ^ n) (ζ n).val‖ ^ 2)
      Filter.atTop (nhds (‖woldShiftIso hW ζ‖ ^ 2)) :=
    ((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp (tendsto_woldShiftIso hW ζ)
  have h2 : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖(ζ n).val‖ ^ 2)
      Filter.atTop (nhds (‖ζ‖ ^ 2)) :=
    (hasSum_norm_sq_hilbertSeq ζ).tendsto_sum_nat
  have heq : (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, (W ^ n) (ζ n).val‖ ^ 2) =
      fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖(ζ n).val‖ ^ 2 :=
    funext fun N ↦ norm_sq_sum_iso_pow hW (Finset.range N) (fun n ↦ ζ n)
  rw [heq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (tendsto_nhds_unique h1 h2)

private lemma woldShiftIso_coordIncl {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {W : K →L[ℂ] K} (hW : star W * W = 1)
    (n : ℕ) (x : woldKernel W) :
    woldShiftIso hW (coordIncl (woldKernel W) n x) = (W ^ n) x.val := by
  refine tendsto_nhds_unique (tendsto_woldShiftIso hW _) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop n] with N hN
  symm
  rw [Finset.sum_eq_single n]
  · simp [coordIncl_apply, lp.single_apply]
  · intro k _ hkn; simp [coordIncl_apply, lp.single_apply, hkn]
  · intro hn; exact absurd (Finset.mem_range.mpr hN) hn

private lemma woldShiftIso_comp_eq_of_coordIncl {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {W : K →L[ℂ] K}
    {T₁ T₂ : HilbertSeq (woldKernel W) →L[ℂ] K}
    (h : ∀ (n : ℕ) (x : woldKernel W),
      T₁ (coordIncl (woldKernel W) n x) = T₂ (coordIncl (woldKernel W) n x)) :
    T₁ = T₂ := by
  ext ζ
  have htrunc : ∀ N : ℕ, T₁ (truncSeq (woldKernel W) N ζ) = T₂ (truncSeq (woldKernel W) N ζ) := by
    intro N
    have hsum : truncSeq (woldKernel W) N ζ =
        ∑ n ∈ Finset.range N, coordIncl (woldKernel W) n (ζ n) := by
      apply lp.ext; funext k
      rw [truncSeq_apply, FunLike.coe_sum, Finset.sum_apply]
      by_cases hk : k < N
      · rw [Finset.sum_eq_single k]
        · simp [hk, coordIncl_apply, lp.single_apply]
        · intro m _ hmk; simp [coordIncl_apply, lp.single_apply, Ne.symm hmk]
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      · simp only [hk, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hne : k ≠ m := by have := Finset.mem_range.mp hm; omega
        simp [coordIncl_apply, lp.single_apply, hne]
    rw [hsum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ h n (ζ n)
  exact tendsto_nhds_unique ((T₁.continuous.tendsto ζ).comp (tendsto_truncSeq ζ))
    (by simpa only [Function.comp_def, htrunc] using
      (T₂.continuous.tendsto ζ).comp (tendsto_truncSeq ζ))

/-- Adjoint covariance relation $W^* \rho(a) = \rho(\alpha^{-1}(a)) W^*$ deduced from
$W \rho(a) = \rho(\alpha(a)) W$. -/
lemma covariant_star_iso {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : B)
    (hcov : ∀ a, W * ρ a = ρ (α a) * W) (a : A) :
    star W * ρ a = ρ (α.symm a) * star W := by
  have h := congrArg star (hcov (α.symm (star a)))
  simp only [star_mul, ← map_star, α.apply_symm_apply, star_star] at h
  exact h.symm

/-- Each range projection $W^n (W^*)^n$ commutes with the image of $\rho$. -/
lemma covariant_proj_comm {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : B)
    (hcov : ∀ a, W * ρ a = ρ (α a) * W) (n : ℕ) (a : A) :
    (W ^ n * star W ^ n) * ρ a = ρ a * (W ^ n * star W ^ n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ]
    have h1 : star W * ρ a = ρ (α.symm a) * star W := covariant_star_iso α ρ W hcov a
    calc W * W ^ n * (star W ^ n * star W) * ρ a
        = W * ((W ^ n * star W ^ n) * (star W * ρ a)) := by noncomm_ring
      _ = W * ((W ^ n * star W ^ n) * ρ (α.symm a)) * star W := by rw [h1]; noncomm_ring
      _ = W * (ρ (α.symm a) * (W ^ n * star W ^ n)) * star W := by rw [ih]
      _ = (W * ρ (α.symm a)) * (W ^ n * star W ^ n) * star W := by noncomm_ring
      _ = ρ a * (W * (W ^ n * star W ^ n) * star W) := by
          rw [hcov, α.apply_symm_apply]; noncomm_ring
      _ = ρ a * (W * W ^ n * (star W ^ n * star W)) := by noncomm_ring

/-- Signed-power covariance $W^{[k]} \rho(a) = \rho(\alpha^k(a)) W^{[k]}$ for all
$k \in \mathbb{Z}$. -/
lemma covariant_isoPow_mul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : B)
    (hcov : ∀ a, W * ρ a = ρ (α a) * W) (k : ℤ) (a : A) :
    isoPow W k * ρ a = ρ (autZp α k a) * isoPow W k := by
  cases k with
  | ofNat m =>
    change W ^ m * ρ a = ρ (autZp α (m : ℤ) a) * W ^ m
    induction m generalizing a with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih a, ← mul_assoc, hcov, mul_assoc]
      congr 2
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, isoPow_neg_ofNat]
    have hstar : ∀ r : ℕ, ∀ b : A,
        star W ^ r * ρ b = ρ (autZp α (-(r : ℤ)) b) * star W ^ r := by
      intro r
      induction r with
      | zero => intro b; simp
      | succ r ih =>
        intro b
        rw [pow_succ', mul_assoc, ih b, ← mul_assoc, covariant_star_iso α ρ W hcov, mul_assoc]
        congr 2
        rw [← autZp_neg_one α, ← autZp_add]
        congr 2; push_cast; ring
    exact hstar (m + 1) a

private lemma norm_truncSeq_le {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (Q : ℕ) (η : HilbertSeq L) : ‖truncSeq L Q η‖ ≤ ‖η‖ := by
  have hsq : ‖truncSeq L Q η‖ ^ 2 ≤ ‖η‖ ^ 2 := by
    have hhas : HasSum (fun n : ℕ ↦ ‖truncSeq L Q η n‖ ^ 2)
        (∑ n ∈ Finset.range Q, ‖truncSeq L Q η n‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        have hlt : ¬ n < Q := by simpa [Finset.mem_range] using hn
        simp [truncSeq_apply, hlt]
    have hsum_eq : ∑ n ∈ Finset.range Q, ‖truncSeq L Q η n‖ ^ 2 =
        ∑ n ∈ Finset.range Q, ‖η n‖ ^ 2 :=
      Finset.sum_congr rfl fun n hn ↦ by
        simp [truncSeq_apply, Finset.mem_range.mp hn]
    rw [hsum_eq] at hhas
    rw [(hasSum_norm_sq_hilbertSeq (truncSeq L Q η)).unique hhas]
    exact sum_norm_sq_le_norm_sq Q η
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private lemma shiftPow_coordIncl_apply {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (k : ℤ) (j i : ℕ) (w : L) :
    shiftPow L k (coordIncl L j w) i = if (i : ℤ) - (j : ℤ) = k then w else 0 := by
  rw [← posProjZ_comp_bilatShiftPow_comp_posInclZ L k]
  simp only [ContinuousLinearMap.comp_apply, posProjZ_apply, bilatShiftPow_apply]
  rw [show posInclZ L (coordIncl L j w) = coordInclZ L (j : ℤ) w from
    DFunLike.congr_fun (posInclZ_comp_coordIncl L j) w, coordInclZ_apply, lp.single_apply]
  by_cases h : (i : ℤ) - (j : ℤ) = k
  · have h' : (i : ℤ) - k = (j : ℤ) := by omega
    simp only [h, h', ↓reduceIte, Pi.single_eq_same]
  · have h' : (i : ℤ) - k ≠ (j : ℤ) := by omega
    simp only [h, ↓reduceIte, Pi.single_eq_of_ne h']

private lemma truncSeq_toeplitzOp_eq {L A : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) (σ : A →⋆ₐ[ℂ] (L →L[ℂ] L))
    (c : ℤ →₀ A) (N : ℕ) (M : Fin N → Fin N → A) (P : ℕ) (hNP : N ≤ P) (η : HilbertSeq L) :
    truncSeq L P
      (((c.sum fun k a ↦ shiftPow L k * twistDiagRep σ α a) +
          cstarMatrixRep σ N (CStarMatrix.ofMatrix (Matrix.of M))) (truncSeq L P η)) =
      cstarMatrixRep σ P (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin P ↦
        autZp α (-(j.val : ℤ)) (c ((i.val : ℤ) - (j.val : ℤ))) +
          if hi : i.val < N then if hj : j.val < N then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0))
              η := by
  apply lp.ext; funext n
  rw [cstarMatrixRep_apply_coord, truncSeq_apply]
  split_ifs with hn
  · have htr : truncSeq L P η = ∑ j : Fin P, coordIncl L j.val (η j.val) := by
      apply lp.ext; funext m
      rw [truncSeq_apply, FunLike.coe_sum, Finset.sum_apply]
      by_cases hm : m < P
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp [hm, coordIncl_apply, lp.single_apply]
        · intro j _ hjm
          have hne : m ≠ j.val := fun h ↦ hjm (Fin.ext h.symm)
          simp [coordIncl_apply, lp.single_apply, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hm, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : m ≠ j.val := fun h ↦ hm (h ▸ j.isLt)
        simp [coordIncl_apply, lp.single_apply, hne]
    rw [add_apply, FunLike.coe_add, Pi.add_apply]
    have hpoly_pt : (c.sum fun k a ↦ shiftPow L k * twistDiagRep σ α a) (truncSeq L P η) n =
        ∑ j : Fin P, σ (autZp α (-(j.val : ℤ)) (c ((n : ℤ) - (j.val : ℤ)))) (η j.val) := by
      rw [htr, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.sum, sum_apply, FunLike.coe_sum, Finset.sum_apply]
      have hterm : ∀ k : ℤ,
          (shiftPow L k * twistDiagRep σ α (c k)) (coordIncl L j.val (η j.val)) n =
          if (n : ℤ) - (j.val : ℤ) = k then σ (autZp α (-(j.val : ℤ)) (c k)) (η j.val) else 0 := by
        intro k
        change shiftPow L k (twistDiagRep σ α (c k) (coordIncl L j.val (η j.val))) n = _
        rw [show twistDiagRep σ α (c k) (coordIncl L j.val (η j.val)) =
            coordIncl L j.val (σ (autZp α (-(j.val : ℤ)) (c k)) (η j.val)) from
            DFunLike.congr_fun (twistDiagRep_comp_coordIncl σ α (c k) j.val) (η j.val)]
        exact shiftPow_coordIncl_apply k j.val n _
      simp_rw [hterm]
      by_cases hmem : (n : ℤ) - (j.val : ℤ) ∈ c.support
      · rw [Finset.sum_eq_single ((n : ℤ) - (j.val : ℤ))]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hnot; exact absurd hmem hnot
      · have hc0 : c ((n : ℤ) - (j.val : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [hc0, map_zero, map_zero, zero_apply]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : (n : ℤ) - (j.val : ℤ) ≠ k := fun heq ↦ hmem (heq ▸ hk)
        simp [hne]
    have hcomp_pt : cstarMatrixRep σ N (CStarMatrix.ofMatrix (Matrix.of M)) (truncSeq L P η) n =
        ∑ j : Fin P,
          σ (if hi : n < N then if hj : j.val < N then M ⟨n, hi⟩ ⟨j.val, hj⟩ else 0 else 0)
            (η j.val) := by
      rw [cstarMatrixRep_apply_coord]
      by_cases hi : n < N
      · simp only [hi, ↓reduceDIte]
        have htr_eq : ∀ j : Fin N, truncSeq L P η j.val = η j.val := fun j ↦ by
          rw [truncSeq_apply]; have hjP : j.val < P := lt_of_lt_of_le j.isLt hNP; simp [hjP]
        simp_rw [htr_eq]
        symm
        have hfilt : ∑ j : Fin P,
            σ (if hj : j.val < N then M ⟨n, hi⟩ ⟨j.val, hj⟩ else 0) (η j.val) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin P ↦ j.val < N),
              σ (if hj : j.val < N then M ⟨n, hi⟩ ⟨j.val, hj⟩ else 0) (η j.val) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjnot ↦ ?_
          have hnot : ¬ j.val < N := fun h ↦ hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp [hnot]
        rw [hfilt]
        refine Finset.sum_nbij'
          (fun j : Fin P ↦ if hj : j.val < N then ⟨j.val, hj⟩ else ⟨0, by omega⟩)
          (fun j : Fin N ↦ ⟨j.val, lt_of_lt_of_le j.isLt hNP⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro j hj
          have hjN : j.val < N := (Finset.mem_filter.mp hj).2
          ext; simp [hjN]
        · intro j _; ext; simp [j.isLt]
        · intro j hj
          have hjN : j.val < N := (Finset.mem_filter.mp hj).2
          simp [hjN]
      · simp only [hi, ↓reduceDIte, map_zero, zero_apply, Finset.sum_const_zero]
    rw [hpoly_pt, hcomp_pt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [CStarMatrix.ofMatrix_apply, Matrix.of_apply, map_add, add_apply]
  · rfl

private lemma norm_woldShiftOp_le {H L A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ₀ : A →⋆ₐ[ℂ] (L →L[ℂ] L))
    (c : ℤ →₀ A) (N : ℕ) (M : Fin N → Fin N → A) (ζ : HilbertSeq L) :
    ‖((c.sum fun k a ↦ shiftPow L k * twistDiagRep ρ₀ α a) +
        cstarMatrixRep ρ₀ N (CStarMatrix.ofMatrix (Matrix.of M))) ζ‖ ≤
      ‖PVToeplitz.op π α (toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
        toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M)‖ * ‖ζ‖ := by
  let x : PVToeplitz π α :=
    toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
      toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M
  let S₀ : HilbertSeq L →L[ℂ] HilbertSeq L :=
    (c.sum fun k a ↦ shiftPow L k * twistDiagRep ρ₀ α a) +
      cstarMatrixRep ρ₀ N (CStarMatrix.ofMatrix (Matrix.of M))
  have hop_eq : PVToeplitz.op π α x =
      (c.sum fun k a ↦ shiftPow H k * twistDiagRep π α a) +
        cstarMatrixRep π N (CStarMatrix.ofMatrix (Matrix.of M)) := by
    change PVToeplitz.op π α (toeplitzPoly _ _ c) +
        PVToeplitz.op π α (toeplitzCompact _ _ N M) = _
    rw [op_toeplitzPoly_pv, pvToeplitzSection_poly, op_toeplitzCompact_pv]
  have hP_le : ∀ P : ℕ, N ≤ P →
      ‖truncSeq L P (S₀ (truncSeq L P ζ))‖ ≤ ‖PVToeplitz.op π α x‖ * ‖ζ‖ := fun P hNP ↦ by
    let B : CStarMatrix (Fin P) (Fin P) A := CStarMatrix.ofMatrix (Matrix.of fun i j : Fin P ↦
      autZp α (-(j.val : ℤ)) (c ((i.val : ℤ) - (j.val : ℤ))) +
        if hi : i.val < N then if hj : j.val < N then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0)
    have h1 : truncSeq L P (S₀ (truncSeq L P ζ)) = cstarMatrixRep ρ₀ P B ζ :=
      truncSeq_toeplitzOp_eq α ρ₀ c N M P hNP ζ
    have h2 : ∀ η : HilbertSeq H,
        truncSeq H P (PVToeplitz.op π α x (truncSeq H P η)) = cstarMatrixRep π P B η := fun η ↦ by
      rw [hop_eq]; exact truncSeq_toeplitzOp_eq α π c N M P hNP η
    have hB_le : ‖cstarMatrixRep π P B‖ ≤ ‖PVToeplitz.op π α x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ by
        rw [← h2 η]
        calc ‖truncSeq H P (PVToeplitz.op π α x (truncSeq H P η))‖
            ≤ ‖PVToeplitz.op π α x (truncSeq H P η)‖ := norm_truncSeq_le P _
          _ ≤ ‖PVToeplitz.op π α x‖ * ‖truncSeq H P η‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖PVToeplitz.op π α x‖ * ‖η‖ :=
              mul_le_mul_of_nonneg_left (norm_truncSeq_le P η) (norm_nonneg _)
    calc ‖truncSeq L P (S₀ (truncSeq L P ζ))‖
        = ‖cstarMatrixRep ρ₀ P B ζ‖ := by rw [h1]
      _ ≤ ‖cstarMatrixRep ρ₀ P B‖ * ‖ζ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖cstarMatrixRep π P B‖ * ‖ζ‖ :=
          mul_le_mul_of_nonneg_right (norm_cstarMatrixRep_le_of_injective hπ ρ₀ P B)
            (norm_nonneg _)
      _ ≤ ‖PVToeplitz.op π α x‖ * ‖ζ‖ :=
          mul_le_mul_of_nonneg_right hB_le (norm_nonneg _)
  have htend : Filter.Tendsto (fun P : ℕ ↦ ‖truncSeq L P (S₀ (truncSeq L P ζ))‖)
      Filter.atTop (nhds ‖S₀ ζ‖) := by
    have hvec : Filter.Tendsto (fun P : ℕ ↦ truncSeq L P (S₀ (truncSeq L P ζ)))
        Filter.atTop (nhds (S₀ ζ)) := by
      have hdiff : Filter.Tendsto (fun P : ℕ ↦ truncSeq L P (S₀ (truncSeq L P ζ) - S₀ ζ))
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hsub : Filter.Tendsto (fun P : ℕ ↦ ‖S₀ (truncSeq L P ζ) - S₀ ζ‖)
            Filter.atTop (nhds 0) := by
          have h0 := Filter.Tendsto.sub
            ((S₀.continuous.tendsto ζ).comp (tendsto_truncSeq ζ)) (tendsto_const_nhds (x := S₀ ζ))
          rw [sub_self] at h0
          simpa only [norm_zero, Function.comp_def] using (continuous_norm.tendsto 0).comp h0
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun P ↦ norm_truncSeq_le P _) hsub
      have hadd := hdiff.add (tendsto_truncSeq (S₀ ζ))
      have htr_add : ∀ P : ℕ,
          truncSeq L P (S₀ (truncSeq L P ζ) - S₀ ζ) + truncSeq L P (S₀ ζ) =
            truncSeq L P (S₀ (truncSeq L P ζ)) := fun P ↦ by
        apply lp.ext; funext n
        rw [FunLike.coe_add, Pi.add_apply, truncSeq_apply, truncSeq_apply, truncSeq_apply]
        split_ifs
        · rw [FunLike.coe_sub, Pi.sub_apply, sub_add_cancel]
        · simp
      simpa only [zero_add, htr_add] using hadd
    exact (continuous_norm.tendsto _).comp hvec
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, hP_le⟩)

private lemma woldShiftIso_intertwines {K A : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : K →L[ℂ] K)
    (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W)
    (hρ_ker : ∀ a v, v ∈ woldKernel W → ρ a v ∈ woldKernel W)
    (c : ℤ →₀ A) (N : ℕ) (M : Fin N → Fin N → A) :
    (toeplitzPoly ρ W c + toeplitzCompact ρ W N M).comp (woldShiftIso hW) =
      (woldShiftIso hW).comp
        ((c.sum fun k a ↦ shiftPow (woldKernel W) k *
            twistDiagRep (restrictRep (woldKernel W) ρ hρ_ker) α a) +
          cstarMatrixRep (restrictRep (woldKernel W) ρ hρ_ker) N
            (CStarMatrix.ofMatrix (Matrix.of M))) := by
  let ρ₀ := restrictRep (woldKernel W) ρ hρ_ker
  let U := woldShiftIso hW
  let P : K →L[ℂ] K := 1 - W * star W
  have hU_W : W.comp U = U.comp (hilbertShift (woldKernel W)) := by
    refine woldShiftIso_comp_eq_of_coordIncl fun n z ↦ ?_
    change W (U (coordIncl (woldKernel W) n z)) =
      U (hilbertShift (woldKernel W) (coordIncl (woldKernel W) n z))
    rw [woldShiftIso_coordIncl,
      show hilbertShift (woldKernel W) (coordIncl (woldKernel W) n z) =
        coordIncl (woldKernel W) (n + 1) z from
        DFunLike.congr_fun (hilbertShift_comp_coordIncl (woldKernel W) n) z,
      woldShiftIso_coordIncl, pow_succ']
    rfl
  have hU_Ws : (star W).comp U = U.comp (star (hilbertShift (woldKernel W))) := by
    refine woldShiftIso_comp_eq_of_coordIncl fun n z ↦ ?_
    cases n with
    | zero =>
      change (star W) (U (coordIncl (woldKernel W) 0 z)) =
        U (star (hilbertShift (woldKernel W)) (coordIncl (woldKernel W) 0 z))
      rw [woldShiftIso_coordIncl, pow_zero, one_apply_eq_self,
        show star (hilbertShift (woldKernel W)) (coordIncl (woldKernel W) 0 z) = 0 from by
          have := DFunLike.congr_fun (star_hilbertShift_comp_coordIncl_zero (woldKernel W)) z
          simpa using this, map_zero]
      exact z.property
    | succ m =>
      change (star W) (U (coordIncl (woldKernel W) (m + 1) z)) =
        U (star (hilbertShift (woldKernel W)) (coordIncl (woldKernel W) (m + 1) z))
      rw [woldShiftIso_coordIncl,
        show star (hilbertShift (woldKernel W)) (coordIncl (woldKernel W) (m + 1) z) =
          coordIncl (woldKernel W) m z from
          DFunLike.congr_fun (star_hilbertShift_comp_coordIncl_succ (woldKernel W) m) z,
        woldShiftIso_coordIncl, pow_succ']
      change ((star W * W) * W ^ m) z.val = (W ^ m) z.val
      rw [hW, one_mul]
  have hU_Wpow : ∀ k : ℤ, (isoPow W k).comp U = U.comp (shiftPow (woldKernel W) k) := fun k ↦ by
    cases k with
    | ofNat m =>
      change (W ^ m).comp U = U.comp (hilbertShift (woldKernel W) ^ m)
      induction m with
      | zero => ext ζ; rfl
      | succ m ih =>
        rw [pow_succ', pow_succ']
        change (W.comp (W ^ m)).comp U = U.comp ((hilbertShift (woldKernel W)).comp _)
        rw [ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc, hU_W,
          ContinuousLinearMap.comp_assoc]
    | negSucc m =>
      have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      rw [hneg, isoPow_neg_ofNat, shiftPow_neg_ofNat]
      induction (m + 1) with
      | zero => ext ζ; rfl
      | succ r ih =>
        rw [pow_succ', pow_succ']
        change ((star W).comp (star W ^ r)).comp U =
          U.comp ((star (hilbertShift (woldKernel W))).comp _)
        rw [ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc, hU_Ws,
          ContinuousLinearMap.comp_assoc]
  have hU_ρ : ∀ a, (ρ a).comp U = U.comp (twistDiagRep ρ₀ α a) := fun a ↦ by
    refine woldShiftIso_comp_eq_of_coordIncl fun n z ↦ ?_
    change ρ a (U (coordIncl (woldKernel W) n z)) =
      U (twistDiagRep ρ₀ α a (coordIncl (woldKernel W) n z))
    rw [woldShiftIso_coordIncl,
      show twistDiagRep ρ₀ α a (coordIncl (woldKernel W) n z) =
        coordIncl (woldKernel W) n (ρ₀ (autZp α (-(n : ℤ)) a) z) from
        DFunLike.congr_fun (twistDiagRep_comp_coordIncl ρ₀ α a n) z,
      woldShiftIso_coordIncl]
    change (ρ a * W ^ n) z.val = (W ^ n * ρ (autZp α (-(n : ℤ)) a)) z.val
    have hc := covariant_isoPow_mul α ρ W hcov (n : ℤ) (autZp α (-(n : ℤ)) a)
    simp only [isoPow_ofNat, ← autZp_add, add_neg_cancel, autPow_zero_apply] at hc
    rw [hc]
  have h1 : (toeplitzPoly ρ W c).comp U =
      U.comp (c.sum fun k a ↦ shiftPow (woldKernel W) k * twistDiagRep ρ₀ α a) := by
    rw [toeplitzPoly, Finsupp.sum, Finsupp.sum]
    ext ζ
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change isoPow W k ((ρ (c k)).comp U ζ) =
      U (shiftPow (woldKernel W) k (twistDiagRep ρ₀ α (c k) ζ))
    rw [hU_ρ, ContinuousLinearMap.comp_apply]
    exact DFunLike.congr_fun (hU_Wpow k) _
  have h2 : (toeplitzCompact ρ W N M).comp U =
      U.comp (cstarMatrixRep ρ₀ N (CStarMatrix.ofMatrix (Matrix.of M))) := by
    have hU_P : P.comp U = U.comp ((coordIncl (woldKernel W) 0).comp
        (coordEval (woldKernel W) 0)) := by
      have hPeq : (coordIncl (woldKernel W) 0).comp (coordEval (woldKernel W) 0) =
          1 - hilbertShift (woldKernel W) * star (hilbertShift (woldKernel W)) := by
        rw [hilbertShift_mul_star, sub_sub_cancel]
      rw [hPeq]
      ext ζ
      change U ζ - W (star W (U ζ)) =
        U (ζ - hilbertShift (woldKernel W) (star (hilbertShift (woldKernel W)) ζ))
      have h1' : star W (U ζ) = U (star (hilbertShift (woldKernel W)) ζ) :=
        DFunLike.congr_fun hU_Ws ζ
      have h2' : W (U (star (hilbertShift (woldKernel W)) ζ)) =
          U (hilbertShift (woldKernel W) (star (hilbertShift (woldKernel W)) ζ)) :=
        DFunLike.congr_fun hU_W _
      rw [map_sub, h1', h2']
    rw [toeplitzCompact]
    ext ζ
    change (∑ i : Fin N, ∑ j : Fin N,
        W ^ i.val * ρ (M i j) * P * star W ^ j.val) (U ζ) =
      U ((∑ i : Fin N, ∑ j : Fin N,
        (coordIncl (woldKernel W) i.val).comp
          ((ρ₀ (M i j)).comp (coordEval (woldKernel W) j.val))) ζ)
    simp only [sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hstep : ((W ^ i.val * ρ (M i j) * P * star W ^ j.val).comp U) ζ =
        (U.comp (hilbertShift (woldKernel W) ^ i.val * twistDiagRep ρ₀ α (M i j) *
          ((coordIncl (woldKernel W) 0).comp (coordEval (woldKernel W) 0)) *
          star (hilbertShift (woldKernel W)) ^ j.val)) ζ := by
      have hWj : (star W ^ j.val).comp U = U.comp (star (hilbertShift (woldKernel W)) ^ j.val) := by
        simpa [isoPow_neg_ofNat, shiftPow_neg_ofNat] using hU_Wpow (-(j.val : ℤ))
      have hWi : (W ^ i.val).comp U = U.comp (hilbertShift (woldKernel W) ^ i.val) := by
        simpa using hU_Wpow (i.val : ℤ)
      have hcomp : (W ^ i.val * ρ (M i j) * P * star W ^ j.val).comp U =
          U.comp (hilbertShift (woldKernel W) ^ i.val * twistDiagRep ρ₀ α (M i j) *
            ((coordIncl (woldKernel W) 0).comp (coordEval (woldKernel W) 0)) *
            star (hilbertShift (woldKernel W)) ^ j.val) := by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
        rw [hWj, ← ContinuousLinearMap.comp_assoc P, hU_P,
          ContinuousLinearMap.comp_assoc U, ← ContinuousLinearMap.comp_assoc (ρ (M i j)), hU_ρ,
          ContinuousLinearMap.comp_assoc U, ← ContinuousLinearMap.comp_assoc (W ^ i.val), hWi,
          ContinuousLinearMap.comp_assoc U]
        simp only [ContinuousLinearMap.comp_assoc]
      exact DFunLike.congr_fun hcomp ζ
    rw [← ContinuousLinearMap.comp_apply, hstep]
    apply congrArg U
    have hmid : twistDiagRep ρ₀ α (M i j) *
        ((coordIncl (woldKernel W) 0).comp (coordEval (woldKernel W) 0)) =
        (coordIncl (woldKernel W) 0).comp ((ρ₀ (M i j)).comp (coordEval (woldKernel W) 0)) := by
      change (twistDiagRep ρ₀ α (M i j)).comp ((coordIncl (woldKernel W) 0).comp _) = _
      rw [← ContinuousLinearMap.comp_assoc, twistDiagRep_comp_coordIncl,
        ContinuousLinearMap.comp_assoc]; simp
    change (hilbertShift (woldKernel W) ^ i.val *
        (twistDiagRep ρ₀ α (M i j) * ((coordIncl (woldKernel W) 0).comp
          (coordEval (woldKernel W) 0))) * star (hilbertShift (woldKernel W)) ^ j.val) ζ = _
    rw [hmid]
    change ((hilbertShift (woldKernel W) ^ i.val).comp
        (((coordIncl (woldKernel W) 0).comp ((ρ₀ (M i j)).comp (coordEval (woldKernel W) 0))).comp
          (star (hilbertShift (woldKernel W)) ^ j.val))) ζ = _
    rw [← ContinuousLinearMap.comp_assoc (hilbertShift (woldKernel W) ^ i.val),
      ← ContinuousLinearMap.comp_assoc (hilbertShift (woldKernel W) ^ i.val),
      hilbertShift_pow_comp_coordIncl, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, coordEval_comp_star_hilbertShift_pow]
  ext ζ
  change toeplitzPoly ρ W c (U ζ) + toeplitzCompact ρ W N M (U ζ) = _
  rw [← ContinuousLinearMap.comp_apply, h1, ← ContinuousLinearMap.comp_apply, h2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]; rfl

/-- Telescoping Wold decomposition bound: for any isometric covariant representation $(\rho, W)$
on a Hilbert space $K$, the normal-form operator norm is bounded by the `PVToeplitz` norm. -/
theorem norm_toeplitzElem_le {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : K →L[ℂ] K)
    (hW : star W * W = 1) (hcov : ∀ a, W * ρ a = ρ (α a) * W)
    (c : ℤ →₀ A) (N : ℕ) (M : Fin N → Fin N → A) :
    ‖toeplitzPoly ρ W c + toeplitzCompact ρ W N M‖ ≤
      ‖toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
        toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M‖ := by
  let x : PVToeplitz π α :=
    toeplitzPoly (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) c +
      toeplitzCompact (PVToeplitz.baseIncl π α) (PVToeplitz.iso π α) N M
  let T : K →L[ℂ] K := toeplitzPoly ρ W c + toeplitzCompact ρ W N M
  let P : K →L[ℂ] K := 1 - W * star W
  have hstarWP : star W * P = 0 := by
    change star W * (1 - W * star W) = 0
    rw [mul_sub, mul_one, ← mul_assoc, hW, one_mul, sub_self]
  have hQ_proj : ∀ n : ℕ, star (W ^ n * star W ^ n) = W ^ n * star W ^ n ∧
      (W ^ n * star W ^ n) * (W ^ n * star W ^ n) = W ^ n * star W ^ n := fun n ↦ by
    refine ⟨by rw [star_mul, star_pow, star_pow, star_star], ?_⟩
    rw [mul_assoc (W ^ n), ← mul_assoc (star W ^ n), star_pow_mul_pow_eq_one hW n, one_mul]
  have htele : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, W ^ k * P * star W ^ k = 1 - W ^ n * star W ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change (1 - W ^ n * star W ^ n) + W ^ n * (1 - W * star W) * star W ^ n =
        1 - W ^ (n + 1) * star W ^ (n + 1)
      rw [pow_succ, pow_succ']
      noncomm_ring
  -- Restrict ρ to K₀ = woldKernel W and K_u = woldUnitarySpace W
  have hρ_ker : ∀ a v, v ∈ woldKernel W → ρ a v ∈ woldKernel W := fun a v hv ↦ by
    change (star W * ρ a) v = 0
    rw [covariant_star_iso α ρ W hcov a]
    change ρ (α.symm a) ((star W) v) = 0
    have hv0 : (star W) v = 0 := hv
    rw [hv0, map_zero]
  let ρ₀ : A →⋆ₐ[ℂ] (woldKernel W →L[ℂ] woldKernel W) := restrictRep (woldKernel W) ρ hρ_ker
  have hρ_u : ∀ a v, v ∈ woldUnitarySpace W → ρ a v ∈ woldUnitarySpace W := fun a v hv n ↦ by
    change ((W ^ n * star W ^ n) * ρ a) v = ρ a v
    rw [covariant_proj_comm α ρ W hcov n a]
    change ρ a ((W ^ n * star W ^ n) v) = ρ a v
    rw [hv n]
  let ρ_u : A →⋆ₐ[ℂ] (woldUnitarySpace W →L[ℂ] woldUnitarySpace W) :=
    restrictRep (woldUnitarySpace W) ρ hρ_u
  have hW_u : ∀ v, v ∈ woldUnitarySpace W → W v ∈ woldUnitarySpace W := fun v hv n ↦ by
    cases n with
    | zero => simp
    | succ n =>
      change ((W ^ (n + 1) * star W ^ (n + 1)) * W) v = W v
      have heq : (W ^ (n + 1) * star W ^ (n + 1)) * W = W * (W ^ n * star W ^ n) := by
        rw [pow_succ' W n, pow_succ (star W) n]
        calc W * W ^ n * (star W ^ n * star W) * W
            = W * W ^ n * star W ^ n * (star W * W) := by noncomm_ring
          _ = W * (W ^ n * star W ^ n) := by rw [hW, mul_one]; noncomm_ring
      rw [heq]
      change W ((W ^ n * star W ^ n) v) = W v
      rw [hv n]
  have hWs_u : ∀ v, v ∈ woldUnitarySpace W → star W v ∈ woldUnitarySpace W := fun v hv n ↦ by
    change ((W ^ n * star W ^ n) * star W) v = star W v
    have heq : (W ^ n * star W ^ n) * star W = star W * (W ^ (n + 1) * star W ^ (n + 1)) := by
      rw [pow_succ' W n, pow_succ (star W) n]
      calc (W ^ n * star W ^ n) * star W
          = (star W * W) * (W ^ n * star W ^ n) * star W := by rw [hW, one_mul]
        _ = star W * (W * W ^ n * (star W ^ n * star W)) := by noncomm_ring
    rw [heq]
    change star W ((W ^ (n + 1) * star W ^ (n + 1)) v) = star W v
    rw [hv (n + 1)]
  let W_u_clm : woldUnitarySpace W →L[ℂ] woldUnitarySpace W :=
    restrictCLM (woldUnitarySpace W) W hW_u
  have hW_u_unitary : W_u_clm ∈ unitary (woldUnitarySpace W →L[ℂ] woldUnitarySpace W) := by
    rw [Unitary.mem_iff, restrictCLM_star (woldUnitarySpace W) W hW_u hWs_u]
    constructor
    · ext v
      change (star W * W) v.val = v.val
      rw [hW]; rfl
    · ext v
      change (W * star W) v.val = v.val
      simpa only [pow_one] using v.property 1
  let W_u : unitary (woldUnitarySpace W →L[ℂ] woldUnitarySpace W) := ⟨W_u_clm, hW_u_unitary⟩
  have hcov_u : ∀ a, (W_u : _ →L[ℂ] _) * ρ_u a = ρ_u (α a) * (W_u : _ →L[ℂ] _) := fun a ↦ by
    ext v
    change (W * ρ a) v.val = (ρ (α a) * W) v.val
    rw [hcov a]
  let U := woldShiftIso hW
  let S₀ : HilbertSeq (woldKernel W) →L[ℂ] HilbertSeq (woldKernel W) :=
    (c.sum fun k a ↦ shiftPow (woldKernel W) k * twistDiagRep ρ₀ α a) +
      cstarMatrixRep ρ₀ N (CStarMatrix.ofMatrix (Matrix.of M))
  have hU_T : T.comp U = U.comp S₀ :=
    woldShiftIso_intertwines α ρ W hW hcov hρ_ker c N M
  have hS₀_bound : ∀ ζ : HilbertSeq (woldKernel W), ‖S₀ ζ‖ ≤ ‖PVToeplitz.op π α x‖ * ‖ζ‖ :=
    norm_woldShiftOp_le hπ α ρ₀ c N M
  -- Final orthogonal Wold decomposition v = v_s + v_u
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
  let coeff (n : ℕ) : woldKernel W := ⟨P ((star W ^ n) v), by
    change (star W * P) ((star W ^ n) v) = 0; rw [hstarWP]; rfl⟩
  have hsum_coeff : ∀ n : ℕ, ∑ k ∈ Finset.range n, (W ^ k) (coeff k).val =
      (1 - W ^ n * star W ^ n) v := fun n ↦ by
    have h := DFunLike.congr_fun (htele n) v
    simpa [coeff, sum_apply, ContinuousLinearMap.mul_def] using h
  have hmem_coeff : Memℓp coeff 2 := by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff hpos]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ‖v‖ ^ 2) fun n ↦ ?_
    have hnorm_eq : ∑ k ∈ Finset.range n, ‖coeff k‖ ^ 2 =
        ‖(1 - W ^ n * star W ^ n) v‖ ^ 2 := by
      exact (norm_sq_sum_iso_pow hW (Finset.range n) coeff).symm.trans (by rw [hsum_coeff n])
    rw [hnorm_eq]
    have horth : ⟪(1 - W ^ n * star W ^ n) v, (W ^ n * star W ^ n) v⟫_ℂ = 0 := by
      have ⟨hsa, hid⟩ := hQ_proj n
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        star_sub, star_one, hsa]
      change ⟪v, ((1 - W ^ n * star W ^ n) * (W ^ n * star W ^ n)) v⟫_ℂ = 0
      rw [sub_mul, one_mul, hid, sub_self, zero_apply, inner_zero_right]
    have hpyth : ‖(1 - W ^ n * star W ^ n) v + (W ^ n * star W ^ n) v‖ ^ 2 =
        ‖(1 - W ^ n * star W ^ n) v‖ ^ 2 + ‖(W ^ n * star W ^ n) v‖ ^ 2 := by
      have hre := congrArg Complex.re
        (inner_add_add_self ((1 - W ^ n * star W ^ n) v) ((W ^ n * star W ^ n) v))
      have h0 : (⟪(1 - W ^ n * star W ^ n) v, (W ^ n * star W ^ n) v⟫_ℂ).re = 0 := by
        rw [horth]; rfl
      have h0' : (⟪(W ^ n * star W ^ n) v, (1 - W ^ n * star W ^ n) v⟫_ℂ).re = 0 := by
        rw [← inner_conj_symm, horth, map_zero]; rfl
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.add_re, Complex.ofReal_re, h0, h0', add_zero] at hre
      exact hre
    have hadd_v : (1 - W ^ n * star W ^ n) v + (W ^ n * star W ^ n) v = v := by
      change (v - (W ^ n * star W ^ n) v) + (W ^ n * star W ^ n) v = v; abel
    rw [hadd_v] at hpyth
    nlinarith [sq_nonneg ‖(W ^ n * star W ^ n) v‖]
  let ζ : HilbertSeq (woldKernel W) := ⟨coeff, hmem_coeff⟩
  let v_s : K := U ζ
  let v_u : K := v - v_s
  have htend_Q : Filter.Tendsto (fun n : ℕ ↦ (W ^ n * star W ^ n) v) Filter.atTop (nhds v_u) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 - W ^ n * star W ^ n) v) Filter.atTop (nhds v_s) := by
      have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (W ^ k) (ζ k).val) =
          fun n : ℕ ↦ (1 - W ^ n * star W ^ n) v := funext hsum_coeff
      rw [← heq]
      exact tendsto_woldShiftIso hW ζ
    have h2 := tendsto_const_nhds (x := v).sub h1
    simpa only [sub_apply, one_apply_eq_self, sub_sub_cancel] using h2
  have hv_u_mem : v_u ∈ woldUnitarySpace W := fun n ↦ by
    have hQ_eq : ∀ m : ℕ, n ≤ m →
        (W ^ n * star W ^ n) ((W ^ m * star W ^ m) v) = (W ^ m * star W ^ m) v := fun m hnm ↦ by
      change ((W ^ n * star W ^ n) * (W ^ m * star W ^ m)) v = _
      have hm : m = n + (m - n) := by omega
      have hop : (W ^ n * star W ^ n) * (W ^ m * star W ^ m) = W ^ m * star W ^ m := by
        rw [hm, pow_add W n (m - n)]
        calc (W ^ n * star W ^ n) * (W ^ n * W ^ (m - n) * star W ^ (n + (m - n)))
            = W ^ n * (star W ^ n * W ^ n) * W ^ (m - n) * star W ^ (n + (m - n)) := by
              noncomm_ring
          _ = W ^ n * W ^ (m - n) * star W ^ (n + (m - n)) := by
              rw [star_pow_mul_pow_eq_one hW n, mul_one]
      rw [hop]
    have h1 := ((W ^ n * star W ^ n).continuous.tendsto v_u).comp htend_Q
    have h2 : Filter.Tendsto (fun m : ℕ ↦ (W ^ n * star W ^ n) ((W ^ m * star W ^ m) v))
        Filter.atTop (nhds v_u) :=
      htend_Q.congr' (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ (hQ_eq m hm).symm⟩)
    exact tendsto_nhds_unique h1 h2
  have horth_u_U : ∀ (z : K), z ∈ woldUnitarySpace W →
      ∀ (ξ : HilbertSeq (woldKernel W)), ⟪z, U ξ⟫_ℂ = 0 := fun z hz ξ ↦ by
    have hterm : ∀ (n : ℕ) (y : woldKernel W), ⟪z, (W ^ n) y.val⟫_ℂ = 0 := fun n y ↦ by
      rw [← hz (n + 1)]
      have ⟨hsa, _⟩ := hQ_proj (n + 1)
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hsa]
      change ⟪z, ((W ^ (n + 1) * star W ^ (n + 1)) * W ^ n) y.val⟫_ℂ = 0
      have hop : (W ^ (n + 1) * star W ^ (n + 1)) * W ^ n = W ^ (n + 1) * star W := by
        rw [pow_succ' (star W) n]
        calc (W ^ (n + 1) * (star W * star W ^ n)) * W ^ n
            = W ^ (n + 1) * star W * (star W ^ n * W ^ n) := by noncomm_ring
          _ = W ^ (n + 1) * star W := by rw [star_pow_mul_pow_eq_one hW n, mul_one]
      rw [hop]
      change ⟪z, (W ^ (n + 1)) ((star W) y.val)⟫_ℂ = 0
      have hy0 : (star W) y.val = 0 := y.property
      rw [hy0, map_zero, inner_zero_right]
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ ⟪z, ∑ n ∈ Finset.range N, (W ^ n) (ξ n).val⟫_ℂ)
        Filter.atTop (nhds ⟪z, U ξ⟫_ℂ) :=
      ((continuous_const.inner continuous_id).tendsto (U ξ)).comp (tendsto_woldShiftIso hW ξ)
    have hzero : (fun N : ℕ ↦ ⟪z, ∑ n ∈ Finset.range N, (W ^ n) (ξ n).val⟫_ℂ) = fun _ ↦ 0 := by
      funext N
      rw [inner_sum]
      exact Finset.sum_eq_zero fun n _ ↦ hterm n (ξ n)
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Action of T on v_u ∈ woldUnitarySpace W
  have hT_u_eq : T v_u = (covariantPoly ρ_u W_u c ⟨v_u, hv_u_mem⟩).val := by
    have hcomp0 : toeplitzCompact ρ W N M v_u = 0 := by
      rw [toeplitzCompact, sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_u : (star W ^ j.val) v_u ∈ woldUnitarySpace W := by
        induction j.val with
        | zero => simpa using hv_u_mem
        | succ m ih =>
          rw [pow_succ']
          exact hWs_u _ ih
      have hP0 : P ((star W ^ j.val) v_u) = 0 := by
        change (star W ^ j.val) v_u - (W * star W) ((star W ^ j.val) v_u) = 0
        have h1 : (W * star W) ((star W ^ j.val) v_u) = (star W ^ j.val) v_u := by
          simpa only [pow_one] using hj_u 1
        rw [h1, sub_self]
      change (W ^ i.val) (ρ (M i j) (P ((star W ^ j.val) v_u))) = 0
      rw [hP0, map_zero, map_zero]
    have hiso_u : ∀ (k : ℤ) (u : woldUnitarySpace W),
        isoPow W k u.val =
          (((W_u ^ k : unitary (woldUnitarySpace W →L[ℂ] woldUnitarySpace W)) :
            woldUnitarySpace W →L[ℂ] woldUnitarySpace W) u).val := fun k u ↦ by
      rw [← isoPow_unitary W_u k]
      cases k with
      | ofNat m =>
        change (W ^ m) u.val = ((W_u_clm ^ m) u).val
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', pow_succ']
          change W ((W ^ m) u.val) = W (((W_u_clm ^ m) u).val)
          rw [ih]
      | negSucc m =>
        change (star W ^ (m + 1)) u.val = ((star W_u_clm ^ (m + 1)) u).val
        have hst_u : star W_u_clm = restrictCLM (woldUnitarySpace W) (star W) hWs_u :=
          restrictCLM_star (woldUnitarySpace W) W hW_u hWs_u
        rw [hst_u]
        have hpow : ∀ r : ℕ, (star W ^ r) u.val =
            (((restrictCLM (woldUnitarySpace W) (star W) hWs_u) ^ r) u).val := by
          intro r
          induction r with
          | zero => rfl
          | succ r ih =>
            rw [pow_succ', pow_succ']
            change (star W) ((star W ^ r) u.val) =
              (star W) ((((restrictCLM (woldUnitarySpace W) (star W) hWs_u) ^ r) u).val)
            rw [ih]
        exact hpow (m + 1)
    have hpoly_u : toeplitzPoly ρ W c v_u = (covariantPoly ρ_u W_u c ⟨v_u, hv_u_mem⟩).val := by
      refine Finsupp.induction c ?_ ?_
      · rw [toeplitzPoly, Finsupp.sum_zero_index, covariantPoly_zero]; rfl
      · intro k a f _ _ ih
        have htp : toeplitzPoly ρ W (Finsupp.single k a + f) =
            isoPow W k * ρ a + toeplitzPoly ρ W f := by
          rw [toeplitzPoly, toeplitzPoly,
            Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, mul_add]),
            Finsupp.sum_single_index (by simp)]
        rw [htp, covariantPoly_add, covariantPoly_single, add_apply, add_apply,
          Submodule.coe_add, ih]
        congr 1
        exact hiso_u k (ρ_u a ⟨v_u, hv_u_mem⟩)
    change toeplitzPoly ρ W c v_u + toeplitzCompact ρ W N M v_u = _
    rw [hcomp0, add_zero, hpoly_u]
  have hTu_mem : T v_u ∈ woldUnitarySpace W := by
    rw [hT_u_eq]; exact (covariantPoly ρ_u W_u c ⟨v_u, hv_u_mem⟩).property
  have hTs_eq : T v_s = U (S₀ ζ) := by
    change (T.comp U) ζ = U (S₀ ζ); rw [hU_T]; rfl
  have hTu_norm : ‖T v_u‖ ≤ ‖x‖ * ‖v_u‖ := by
    have hsym_eq : PVToeplitz.sym π α x = CrossedProductZ.poly π α c := by
      change PVToeplitz.sym π α (toeplitzPoly _ _ c) +
        PVToeplitz.sym π α (toeplitzCompact _ _ N M) = _
      rw [sym_toeplitzPoly_pv, sym_toeplitzCompact_pv, add_zero]
    rw [hT_u_eq]
    calc ‖(covariantPoly ρ_u W_u c ⟨v_u, hv_u_mem⟩).val‖
        ≤ ‖covariantPoly ρ_u W_u c‖ * ‖(⟨v_u, hv_u_mem⟩ : woldUnitarySpace W)‖ :=
          ContinuousLinearMap.le_opNorm (covariantPoly ρ_u W_u c) ⟨v_u, hv_u_mem⟩
      _ ≤ ‖crossedPoly π α c‖ * ‖v_u‖ :=
          mul_le_mul_of_nonneg_right
            (norm_covariantPoly_le_crossedPoly hπ α ρ_u W_u hcov_u c) (norm_nonneg _)
      _ = ‖PVToeplitz.sym π α x‖ * ‖v_u‖ := by
          rw [hsym_eq, ← CrossedProductZ.norm_val]; rfl
      _ ≤ ‖x‖ * ‖v_u‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hTs_norm : ‖T v_s‖ ≤ ‖x‖ * ‖v_s‖ := by
    rw [hTs_eq, norm_woldShiftIso_apply]
    calc ‖S₀ ζ‖ ≤ ‖PVToeplitz.op π α x‖ * ‖ζ‖ := hS₀_bound ζ
      _ = ‖PVToeplitz.op π α x‖ * ‖v_s‖ := by rw [norm_woldShiftIso_apply]
      _ ≤ ‖x‖ * ‖v_s‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hpyth_v : ‖v‖ ^ 2 = ‖v_u‖ ^ 2 + ‖v_s‖ ^ 2 := by
    have hv_eq : v = v_u + v_s := by simp [v_u]
    have horth := horth_u_U v_u hv_u_mem ζ
    have hre := congrArg Complex.re (inner_add_add_self v_u v_s)
    have h0 : (⟪v_u, v_s⟫_ℂ).re = 0 := by rw [horth]; rfl
    have h0' : (⟪v_s, v_u⟫_ℂ).re = 0 := by rw [← inner_conj_symm, horth, map_zero]; rfl
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.add_re, Complex.ofReal_re, h0, h0', add_zero] at hre
    rw [hv_eq, hre]
  have hpyth_Tv : ‖T v‖ ^ 2 = ‖T v_u‖ ^ 2 + ‖T v_s‖ ^ 2 := by
    have hTv_eq : T v = T v_u + T v_s := by
      have hv_eq : v = v_u + v_s := by simp [v_u]
      conv_lhs => rw [hv_eq]
      rw [map_add]
    have horth : ⟪T v_u, T v_s⟫_ℂ = 0 := by
      rw [hTs_eq]; exact horth_u_U (T v_u) hTu_mem (S₀ ζ)
    have hre := congrArg Complex.re (inner_add_add_self (T v_u) (T v_s))
    have h0 : (⟪T v_u, T v_s⟫_ℂ).re = 0 := by rw [horth]; rfl
    have h0' : (⟪T v_s, T v_u⟫_ℂ).re = 0 := by rw [← inner_conj_symm, horth, map_zero]; rfl
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.add_re, Complex.ofReal_re, h0, h0', add_zero] at hre
    rw [hTv_eq, hre]
  have hsq : ‖T v‖ ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 := by
    have h1 : ‖T v_u‖ ^ 2 ≤ (‖x‖ * ‖v_u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hTu_norm 2
    have h2 : ‖T v_s‖ ^ 2 ≤ (‖x‖ * ‖v_s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hTs_norm 2
    rw [hpyth_Tv, mul_pow, hpyth_v]
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq

end WoldDecomposition

end CStarAlgebra
