module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.TrivSqZeroExt
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.LinearAlgebra.Trace.Idempotent
public import TauCeti.Topology.Instances.Matrix

import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# Algebraic Loci, Nilpotent Cones, Generic Invertibility, and Infinitesimal Extensions

This module extends `Mathlib.Topology.Instances.Matrix`,
`Mathlib.Topology.Instances.TrivSqZeroExt`, and `TauCeti.Topology.Instances.Matrix` with four
structural results in entrywise matrix topology and infinitesimal ring extensions:

1. **Closedness of classical algebraic loci in `Matrix n n R`**:
   - The diagonal map `Matrix.diagonal : (n → R) → Matrix n n R` is a topological embedding over
     any topological space `R` with zero (`Matrix.isEmbedding_diagonal`), and a closed embedding
     with image `{A | ∀ i j, i ≠ j → A i j = 0}` when `R` is Hausdorff
     (`Matrix.range_diagonal_eq`, `Matrix.isClosed_offDiag_zero`,
     `Matrix.isClosedEmbedding_diagonal`).
   - Over Hausdorff spaces, the symmetric (`Matrix.isClosed_isSymm`), skew-symmetric
     (`Matrix.isClosed_transpose_eq_neg`), Hermitian (`Matrix.isClosed_isHermitian`), and
     skew-Hermitian (`Matrix.isClosed_conjTranspose_eq_neg`) loci are closed.
   - For finite `n` and Hausdorff topological semiring `R`, centralizers
     (`Matrix.isClosed_centralizer`), idempotents (`Matrix.isClosed_isIdempotentElem`), involutions
     (`Matrix.isClosed_sq_eq_one`), and `k`-nilpotent loci (`Matrix.isClosed_pow_eq_zero`) are
     closed.
2. **Nilpotent cone and idempotent trace/rank rigidity**:
   - Over a reduced commutative ring (in particular any integral domain), `IsNilpotent A`,
     `A ^ Fintype.card n = 0`, `A.charpoly = X ^ Fintype.card n`, and vanishing of lower
     characteristic coefficients are equivalent (`Matrix.isNilpotent_tfae`), making the nilpotent
     cone closed over Hausdorff topological semirings (`Matrix.isClosed_isNilpotent`).
   - Using `Matrix.IsIdempotentElem.trace_eq_rank` (from `TauCeti.LinearAlgebra.Trace.Idempotent`),
     when `K` is a `T₁` topological field with continuous addition, `P ↦ P.val.trace` is locally
     constant on `{P // IsIdempotentElem P}` (`Matrix.isLocallyConstant_idempotent_trace`), and
     when `[CharZero K]` also holds, `P ↦ P.val.rank` is locally constant
     (`Matrix.isLocallyConstant_idempotent_rank`), hence constant on connected components and along
     continuous paths, illustrated on `Matrix (Fin 2) (Fin 2) ℝ` (`Matrix.shearIdempotent`,
     `Matrix.exists_idempotent_fin_two_real_ranks_zero_one_two`).
3. **Generic scalar-shift invertibility, density of `GL_n(K)`, and `T₁` sharpness**:
   - Over an integral domain, `{t | (A + t • 1).det = 0}` is finite of cardinality at most
     `Fintype.card n` (`Matrix.finite_det_add_smul_one_eq_zero`,
     `Matrix.ncard_det_add_smul_one_eq_zero_le`).
   - Over a `T₁` topological field, `A + t • 1` is eventually invertible on `𝓝[≠] 0`
     (`Matrix.eventually_nhdsWithin_isUnit_add_smul_one`), and when `0` is non-isolated in a `T₁`
     topological ring field (`Matrix.nhdsWithin_zero_neBot_iff`), invertible matrices are dense
     (`Matrix.dense_isUnit`, `Matrix.dense_det_ne_zero`) and open-and-dense when `[IsOpenUnits K]`
     (`Matrix.isOpen_and_dense_isUnit`, `Matrix.isOpen_and_dense_det_ne_zero`).
   - On `ZMod 2` equipped with the indiscrete topology `⊤`, ring operations are continuous and `0`
     is non-isolated, yet `det (diagonal ![0, 1] + t • 1) = 0` for every `t : ZMod 2`
     (`Matrix.not_eventually_nhdsWithin_top_isUnit_zmod_two`).
4. **Product homeomorphism and open units on `TrivSqZeroExt R M`**:
   - Coordinate homeomorphism `TrivSqZeroExt.homeomorphProd : TrivSqZeroExt R M ≃ₜ R × M`.
   - Explicit unit-group inverse formulas `TrivSqZeroExt.fst_coe_units_inv` and
     `TrivSqZeroExt.snd_coe_units_inv`.
   - Open-units permanence instance `TrivSqZeroExt.instIsOpenUnits`.

## Main declarations

- `Matrix.isEmbedding_diagonal`, `Matrix.range_diagonal_eq`, `Matrix.isClosed_offDiag_zero`,
  `Matrix.isClosedEmbedding_diagonal`
- `Matrix.isClosed_isSymm`, `Matrix.isClosed_transpose_eq_neg`, `Matrix.isClosed_isHermitian`,
  `Matrix.isClosed_conjTranspose_eq_neg`
- `Matrix.isClosed_centralizer`, `Matrix.isClosed_isIdempotentElem`, `Matrix.isClosed_sq_eq_one`,
  `Matrix.isClosed_pow_eq_zero`
- `Matrix.charpoly_eq_X_pow_iff_coeff_eq_zero`, `Matrix.isClosed_charpoly_eq_X_pow`,
  `Matrix.isNilpotent_tfae`, `Matrix.isNilpotent_iff_pow_card_eq_zero`,
  `Matrix.isNilpotent_iff_charpoly_eq_X_pow`, `Matrix.isNilpotent_iff_charpoly_coeff_eq_zero`,
  `Matrix.isClosed_isNilpotent`
- `Matrix.IsIdempotentElem.exists_le_card_trace_eq_natCast`,
  `Matrix.isLocallyConstant_idempotent_trace`, `Matrix.isLocallyConstant_idempotent_rank`,
  `Matrix.idempotent_trace_eq_of_connectedComponent_eq`,
  `Matrix.idempotent_rank_eq_of_connectedComponent_eq`,
  `Matrix.idempotent_trace_eq_of_joinedIn`, `Matrix.idempotent_rank_eq_of_joinedIn`
- `Matrix.shearIdempotent`, `Matrix.shearIdempotent_def`, `Matrix.shearIdempotent_apply`,
  `Matrix.continuous_shearIdempotent`, `Matrix.isIdempotentElem_shearIdempotent`,
  `Matrix.shearIdempotent_injective`, `Matrix.joinedIn_isIdempotentElem_shearIdempotent`,
  `Matrix.trace_shearIdempotent`, `Matrix.rank_shearIdempotent`,
  `Matrix.exists_idempotent_fin_two_real_ranks_zero_one_two`
- `Matrix.det_add_smul_one`, `Matrix.finite_det_add_smul_one_eq_zero`,
  `Matrix.ncard_det_add_smul_one_eq_zero_le`,
  `Matrix.eventually_nhdsWithin_det_add_smul_one_ne_zero`,
  `Matrix.setOf_det_ne_zero_eq_setOf_isUnit`,
  `Matrix.eventually_nhdsWithin_isUnit_add_smul_one`, `Matrix.nhdsWithin_zero_neBot_iff`,
  `Matrix.dense_det_ne_zero`, `Matrix.dense_isUnit`,
  `Matrix.isOpen_and_dense_isUnit`, `Matrix.isOpen_and_dense_det_ne_zero`
- `Matrix.isTopologicalRing_top_zmod_two`,
  `Matrix.nhdsWithin_neBot_top_zmod_two`, `Matrix.not_t1Space_top_zmod_two`,
  `Matrix.det_diagonal_zero_one_add_smul_one_zmod_two`,
  `Matrix.not_eventually_nhdsWithin_top_isUnit_zmod_two`
- `TrivSqZeroExt.homeomorphProd`, `TrivSqZeroExt.homeomorphProd_apply`,
  `TrivSqZeroExt.homeomorphProd_symm_apply`, `TrivSqZeroExt.fst_coe_units_inv`,
  `TrivSqZeroExt.snd_coe_units_inv`, `TrivSqZeroExt.fst_coe_units_inv_eq_ringInverse`,
  `TrivSqZeroExt.snd_coe_units_inv_eq_ringInverse`, `TrivSqZeroExt.instIsOpenUnits`,
  `TrivSqZeroExt.isOpen_isUnit_and_witness_real`

## References

* Jun Lu, *Revisit the Fundamental Theorem of Linear Algebra*, arXiv:2108.04432 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial Topology

namespace Matrix

/-! ### 1. Classical algebraic loci in `Matrix n n R` -/

section DiagonalLocus

/-- Over any topological space `R` with a zero element and decidable index equality, the diagonal
map `(n → R) → Matrix n n R` is a topological embedding via the continuous left inverse
`Matrix.diag`. -/
theorem isEmbedding_diagonal {n R : Type*} [TopologicalSpace R] [Zero R] [DecidableEq n] :
    Topology.IsEmbedding (Matrix.diagonal : (n → R) → Matrix n n R) :=
  Function.LeftInverse.isEmbedding diag_diagonal continuous_matrix_diag
    continuous_id.matrix_diagonal

/-- The range of `Matrix.diagonal : (n → R) → Matrix n n R` is the set of matrices whose
off-diagonal entries vanish. -/
theorem range_diagonal_eq {n R : Type*} [Zero R] [DecidableEq n] :
    Set.range (Matrix.diagonal : (n → R) → Matrix n n R) =
      {A : Matrix n n R | ∀ i j, i ≠ j → A i j = 0} := by
  ext A
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, rfl⟩ i j hij
    exact diagonal_apply_ne d hij
  · intro hA
    refine ⟨A.diag, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      exact diagonal_apply_eq A.diag i
    · rw [diagonal_apply_ne A.diag hij, hA i j hij]

/-- Over a Hausdorff space `R` with zero, the off-diagonal vanishing locus
`{A : Matrix n n R | ∀ i j, i ≠ j → A i j = 0}` is closed in `Matrix n n R`. -/
theorem isClosed_offDiag_zero {n R : Type*} [TopologicalSpace R] [T2Space R] [Zero R] :
    IsClosed {A : Matrix n n R | ∀ i j, i ≠ j → A i j = 0} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq (continuous_id.matrix_elem i j) continuous_const

/-- Over a Hausdorff space `R` with zero and decidable index equality, `Matrix.diagonal` is a
closed topological embedding into `Matrix n n R`. -/
theorem isClosedEmbedding_diagonal {n R : Type*} [TopologicalSpace R] [T2Space R] [Zero R]
    [DecidableEq n] :
    Topology.IsClosedEmbedding (Matrix.diagonal : (n → R) → Matrix n n R) :=
  ⟨isEmbedding_diagonal, (range_diagonal_eq (n := n) (R := R)).symm ▸ isClosed_offDiag_zero⟩

end DiagonalLocus

section SymmetryLoci

variable {n R : Type*} [TopologicalSpace R] [T2Space R]

/-- Over a Hausdorff topological space `R`, the symmetric matrix locus `{A | A.IsSymm}` is closed
in `Matrix n n R`. -/
theorem isClosed_isSymm : IsClosed {A : Matrix n n R | A.IsSymm} :=
  isClosed_eq continuous_id.matrix_transpose continuous_id

/-- Over a Hausdorff topological space `R` with continuous negation, the skew-symmetric matrix
locus `{A | Aᵀ = -A}` is closed in `Matrix n n R`. -/
theorem isClosed_transpose_eq_neg [Neg R] [ContinuousNeg R] :
    IsClosed {A : Matrix n n R | Aᵀ = -A} :=
  isClosed_eq continuous_id.matrix_transpose continuous_neg

/-- Over a Hausdorff topological space `R` with continuous `star`, the Hermitian matrix locus
`{A | A.IsHermitian}` is closed in `Matrix n n R` without additive monoid hypotheses. -/
theorem isClosed_isHermitian [Star R] [ContinuousStar R] :
    IsClosed {A : Matrix n n R | A.IsHermitian} :=
  isClosed_eq continuous_id.matrix_conjTranspose continuous_id

/-- Over a Hausdorff topological space `R` with continuous negation and continuous `star`, the
skew-Hermitian matrix locus `{A | Aᴴ = -A}` is closed in `Matrix n n R`. -/
theorem isClosed_conjTranspose_eq_neg [Neg R] [ContinuousNeg R] [Star R] [ContinuousStar R] :
    IsClosed {A : Matrix n n R | Aᴴ = -A} :=
  isClosed_eq continuous_id.matrix_conjTranspose continuous_neg

end SymmetryLoci

section MultiplicativeLoci

variable {n R : Type*} [Fintype n] [TopologicalSpace R] [T2Space R] [Semiring R]
  [IsTopologicalSemiring R]

/-- Over a Hausdorff topological semiring `R` and finite `n`, the centralizer
`{B : Matrix n n R | A * B = B * A}` of any `A : Matrix n n R` is closed in `Matrix n n R`. -/
theorem isClosed_centralizer (A : Matrix n n R) :
    IsClosed {B : Matrix n n R | A * B = B * A} := by
  simpa only [Set.centralizer, Set.mem_singleton_iff, forall_eq] using
    Set.isClosed_centralizer ({A} : Set (Matrix n n R))

/-- Over a Hausdorff topological semiring `R` and finite `n`, the idempotent locus
`{P : Matrix n n R | IsIdempotentElem P}` is closed in `Matrix n n R`. -/
theorem isClosed_isIdempotentElem :
    IsClosed {P : Matrix n n R | IsIdempotentElem P} :=
  isClosed_eq (continuous_id.mul continuous_id) continuous_id

/-- Over a Hausdorff topological semiring `R` and finite `n` with decidable equality, the
involution locus `{J : Matrix n n R | J ^ 2 = 1}` is closed in `Matrix n n R`. -/
theorem isClosed_sq_eq_one [DecidableEq n] :
    IsClosed {J : Matrix n n R | J ^ 2 = 1} :=
  isClosed_eq (continuous_pow 2) continuous_const

/-- Over a Hausdorff topological semiring `R` and finite `n` with decidable equality, the
`k`-nilpotent locus `{N : Matrix n n R | N ^ k = 0}` is closed in `Matrix n n R` for every
`k : ℕ`. -/
theorem isClosed_pow_eq_zero [DecidableEq n] (k : ℕ) :
    IsClosed {N : Matrix n n R | N ^ k = 0} :=
  isClosed_eq (continuous_pow k) continuous_const

end MultiplicativeLoci

/-! ### 2. Nilpotent cone and idempotent trace and rank rigidity -/

section NilpotentCone

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Over any commutative ring, the characteristic polynomial of `A : Matrix n n R` equals
`X ^ Fintype.card n` if and only if every coefficient of degree strictly below `Fintype.card n`
vanishes. -/
theorem charpoly_eq_X_pow_iff_coeff_eq_zero (A : Matrix n n R) :
    A.charpoly = X ^ Fintype.card n ↔ ∀ k < Fintype.card n, A.charpoly.coeff k = 0 := by
  constructor
  · intro h k hk
    simp [h, hk.ne]
  · intro h
    nontriviality R
    ext k
    rw [coeff_X_pow]
    rcases lt_trichotomy k (Fintype.card n) with hk | rfl | hk
    · simp [hk.ne, h k hk]
    · simp only [↓reduceIte]
      rw [← charpoly_natDegree_eq_dim A, coeff_natDegree, (charpoly_monic A).leadingCoeff]
    · simp [hk.ne', coeff_eq_zero_of_natDegree_lt ((charpoly_natDegree_eq_dim A).trans_lt hk)]

/-- Over a Hausdorff commutative topological ring, the unipotent-eigenvalue zero locus
`{A : Matrix n n R | A.charpoly = X ^ Fintype.card n}` is closed in `Matrix n n R`. -/
theorem isClosed_charpoly_eq_X_pow [TopologicalSpace R] [T2Space R] [IsTopologicalRing R] :
    IsClosed {A : Matrix n n R | A.charpoly = X ^ Fintype.card n} := by
  have heq : {A : Matrix n n R | A.charpoly = X ^ Fintype.card n} =
      {A : Matrix n n R | ∀ k < Fintype.card n, A.charpoly.coeff k = 0} := by
    ext A
    exact charpoly_eq_X_pow_iff_coeff_eq_zero A
  rw [heq]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq (continuous_charpoly_coeff k) continuous_const

section Reduced

variable [IsReduced R]

/-- Over a reduced commutative ring (in particular any commutative integral domain), four
conditions on `A : Matrix n n R` are equivalent: nilpotency, vanishing of `A ^ Fintype.card n`,
`A.charpoly = X ^ Fintype.card n`, and vanishing of all characteristic coefficients below degree
`Fintype.card n`. -/
theorem isNilpotent_tfae (A : Matrix n n R) :
    List.TFAE [
      IsNilpotent A,
      A ^ Fintype.card n = 0,
      A.charpoly = X ^ Fintype.card n,
      ∀ k < Fintype.card n, A.charpoly.coeff k = 0] := by
  tfae_have 1 → 3 := fun hA ↦ by
    nontriviality R
    have hlin : IsNilpotent A.toLin' := hA.map Matrix.toLinAlgEquiv'
    simpa [← LinearMap.charpoly_toMatrix A.toLin' (Pi.basisFun R n),
      Module.finrank_pi] using
      LinearMap.charpoly_eq_X_pow_finrank_of_isNilpotent hlin
  tfae_have 3 → 2 := fun hchar ↦ by
    have hch := aeval_self_charpoly A
    rwa [hchar, map_pow, aeval_X] at hch
  tfae_have 2 → 1 := fun hpow ↦ ⟨Fintype.card n, hpow⟩
  tfae_have 3 ↔ 4 := charpoly_eq_X_pow_iff_coeff_eq_zero A
  tfae_finish

/-- Over a reduced commutative ring, `A : Matrix n n R` is nilpotent if and only if
`A ^ Fintype.card n = 0`. -/
theorem isNilpotent_iff_pow_card_eq_zero {A : Matrix n n R} :
    IsNilpotent A ↔ A ^ Fintype.card n = 0 :=
  (isNilpotent_tfae A).out 1 2

/-- Over a reduced commutative ring, `A : Matrix n n R` is nilpotent if and only if
`A.charpoly = X ^ Fintype.card n`. -/
theorem isNilpotent_iff_charpoly_eq_X_pow {A : Matrix n n R} :
    IsNilpotent A ↔ A.charpoly = X ^ Fintype.card n :=
  (isNilpotent_tfae A).out 1 3

/-- Over a reduced commutative ring, `A : Matrix n n R` is nilpotent if and only if every
characteristic coefficient of degree strictly below `Fintype.card n` vanishes. -/
theorem isNilpotent_iff_charpoly_coeff_eq_zero {A : Matrix n n R} :
    IsNilpotent A ↔ ∀ k < Fintype.card n, A.charpoly.coeff k = 0 :=
  (isNilpotent_tfae A).out 1 4

/-- Over a reduced commutative Hausdorff topological semiring (in particular any Hausdorff
topological integral domain), the nilpotent cone `{A : Matrix n n R | IsNilpotent A}` is closed in
`Matrix n n R`. -/
theorem isClosed_isNilpotent [TopologicalSpace R] [T2Space R] [IsTopologicalSemiring R] :
    IsClosed {A : Matrix n n R | IsNilpotent A} := by
  have heq : {A : Matrix n n R | IsNilpotent A} = {A : Matrix n n R | A ^ Fintype.card n = 0} := by
    ext A
    exact isNilpotent_iff_pow_card_eq_zero
  rw [heq]
  exact isClosed_pow_eq_zero (Fintype.card n)

end Reduced

end NilpotentCone

section IdempotentTraceRank

variable {n K : Type*} [Fintype n] [Field K]

/-- Every idempotent matrix `P : Matrix n n K` over a field has trace `(m : K)` for a natural
number `m ≤ Fintype.card n` (namely `m = P.rank`). -/
theorem IsIdempotentElem.exists_le_card_trace_eq_natCast {P : Matrix n n K}
    (hP : IsIdempotentElem P) :
    ∃ m ≤ Fintype.card n, P.trace = (m : K) :=
  ⟨P.rank, P.rank_le_card_width, IsIdempotentElem.trace_eq_rank hP⟩

section TopologicalField

variable [TopologicalSpace K] [T1Space K] [ContinuousAdd K]

/-- Over a `T₁` topological field `K` with continuous addition, `P ↦ P.val.trace` is locally
constant on the subspace `{P : Matrix n n K // IsIdempotentElem P}`. -/
theorem isLocallyConstant_idempotent_trace :
    IsLocallyConstant (fun P : {P : Matrix n n K // IsIdempotentElem P} ↦ P.val.trace) := by
  let F : Set K := (Nat.cast : ℕ → K) '' Set.Iic (Fintype.card n)
  have hF : F.Finite := (Set.finite_Iic (Fintype.card n)).image Nat.cast
  have : Finite ↥F := hF.to_subtype
  let g : {P : Matrix n n K // IsIdempotentElem P} → ↥F := fun P ↦
    ⟨P.val.trace, P.val.rank, P.val.rank_le_card_width,
      (IsIdempotentElem.trace_eq_rank P.prop).symm⟩
  have hg : Continuous g := (continuous_subtypeVal.matrix_trace).subtype_mk _
  exact ((IsLocallyConstant.iff_continuous g).mpr hg).comp Subtype.val

/-- Over a `T₁` topological field `K` with continuous addition, idempotent matrices in the same
connected component of `{P : Matrix n n K // IsIdempotentElem P}` have equal traces. -/
theorem idempotent_trace_eq_of_connectedComponent_eq
    {P Q : {P : Matrix n n K // IsIdempotentElem P}}
    (hPQ : connectedComponent P = connectedComponent Q) :
    P.val.trace = Q.val.trace :=
  isLocallyConstant_idempotent_trace.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    mem_connectedComponent (hPQ.symm ▸ mem_connectedComponent)

/-- Over a `T₁` topological field `K` with continuous addition, two matrices joined by a
continuous path inside `{A : Matrix n n K | IsIdempotentElem A}` have equal traces. -/
theorem idempotent_trace_eq_of_joinedIn {P Q : Matrix n n K}
    (hPQ : JoinedIn {A : Matrix n n K | IsIdempotentElem A} P Q) :
    P.trace = Q.trace := by
  obtain ⟨γ, hγ⟩ := hPQ
  let g : unitInterval → {A : Matrix n n K // IsIdempotentElem A} := fun t ↦ ⟨γ t, hγ t⟩
  have hg : Continuous g := γ.continuous.subtype_mk hγ
  have hpre : IsPreconnected (Set.range g) := isPreconnected_range hg
  have h0 : g 0 ∈ Set.range g := ⟨0, rfl⟩
  have h1 : g 1 ∈ Set.range g := ⟨1, rfl⟩
  simpa only [g, Path.source, Path.target] using
    isLocallyConstant_idempotent_trace.apply_eq_of_isPreconnected hpre h0 h1

section CharZero

variable [CharZero K]

/-- Over a `T₁` characteristic-zero topological field `K` with continuous addition,
`P ↦ P.val.rank` is locally constant on `{P : Matrix n n K // IsIdempotentElem P}`. -/
theorem isLocallyConstant_idempotent_rank :
    IsLocallyConstant (fun P : {P : Matrix n n K // IsIdempotentElem P} ↦ P.val.rank) := by
  intro s
  have hpre : (fun P : {P : Matrix n n K // IsIdempotentElem P} ↦ P.val.rank) ⁻¹' s =
      (fun P : {P : Matrix n n K // IsIdempotentElem P} ↦ P.val.trace) ⁻¹'
        ((Nat.cast : ℕ → K) '' s) := by
    ext P
    simp only [Set.mem_preimage, Set.mem_image, IsIdempotentElem.trace_eq_rank P.prop,
      Nat.cast_inj, exists_eq_right]
  rw [hpre]
  exact isLocallyConstant_idempotent_trace ((Nat.cast : ℕ → K) '' s)

/-- Over a `T₁` characteristic-zero topological field `K` with continuous addition, idempotent
matrices in the same connected component of `{P : Matrix n n K // IsIdempotentElem P}` have equal
ranks. -/
theorem idempotent_rank_eq_of_connectedComponent_eq
    {P Q : {P : Matrix n n K // IsIdempotentElem P}}
    (hPQ : connectedComponent P = connectedComponent Q) :
    P.val.rank = Q.val.rank := by
  exact_mod_cast (IsIdempotentElem.trace_eq_rank P.prop).symm.trans
    ((idempotent_trace_eq_of_connectedComponent_eq hPQ).trans
      (IsIdempotentElem.trace_eq_rank Q.prop))

/-- Over a `T₁` characteristic-zero topological field `K` with continuous addition, two matrices
joined by a continuous path inside `{A : Matrix n n K | IsIdempotentElem A}` have equal ranks. -/
theorem idempotent_rank_eq_of_joinedIn {P Q : Matrix n n K}
    (hPQ : JoinedIn {A : Matrix n n K | IsIdempotentElem A} P Q) :
    P.rank = Q.rank := by
  have ⟨γ, hγ⟩ := hPQ
  have hP : IsIdempotentElem P := γ.source ▸ hγ 0
  have hQ : IsIdempotentElem Q := γ.target ▸ hγ 1
  exact_mod_cast (IsIdempotentElem.trace_eq_rank hP).symm.trans
    ((idempotent_trace_eq_of_joinedIn hPQ).trans (IsIdempotentElem.trace_eq_rank hQ))

end CharZero

end TopologicalField

end IdempotentTraceRank

section RealIdempotentWitnesses

/-- Continuous one-parameter family of rank-one shear idempotent matrices in
`Matrix (Fin 2) (Fin 2) ℝ` with first row `(1, t)` and second row `(0, 0)`. -/
def shearIdempotent (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else t) else 0

/-- Explicit matrix-entry definition of `Matrix.shearIdempotent`. -/
theorem shearIdempotent_def (t : ℝ) :
    shearIdempotent t =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else t) else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.shearIdempotent`. -/
@[simp, grind =]
theorem shearIdempotent_apply (t : ℝ) (i j : Fin 2) :
    shearIdempotent t i j = if i = 0 then (if j = 0 then 1 else t) else 0 :=
  rfl

/-- The shear idempotent family `t ↦ shearIdempotent t` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_shearIdempotent : Continuous shearIdempotent := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [shearIdempotent_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

/-- Every matrix `shearIdempotent t` is idempotent in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isIdempotentElem_shearIdempotent (t : ℝ) : IsIdempotentElem (shearIdempotent t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The parameterization `shearIdempotent : ℝ → Matrix (Fin 2) (Fin 2) ℝ` is injective. -/
theorem shearIdempotent_injective : Function.Injective shearIdempotent := by
  intro s t hst
  have h01 := congr_fun (congr_fun hst 0) 1
  simpa using h01

/-- Any two matrices `shearIdempotent s` and `shearIdempotent t` are joined by a continuous path
inside the idempotent locus `{P : Matrix (Fin 2) (Fin 2) ℝ | IsIdempotentElem P}`. -/
theorem joinedIn_isIdempotentElem_shearIdempotent (s t : ℝ) :
    JoinedIn {P : Matrix (Fin 2) (Fin 2) ℝ | IsIdempotentElem P}
      (shearIdempotent s) (shearIdempotent t) := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined s t
  exact ⟨γ.map continuous_shearIdempotent, fun u ↦ isIdempotentElem_shearIdempotent (γ u)⟩

/-- Every matrix `shearIdempotent t` has trace `1`. -/
@[simp]
theorem trace_shearIdempotent (t : ℝ) : (shearIdempotent t).trace = 1 := by
  simp [Matrix.trace]

/-- Every matrix `shearIdempotent t` has rank `1`. -/
@[simp]
theorem rank_shearIdempotent (t : ℝ) : (shearIdempotent t).rank = 1 := by
  have htr := IsIdempotentElem.trace_eq_rank (isIdempotentElem_shearIdempotent t)
  rw [trace_shearIdempotent] at htr
  exact_mod_cast htr.symm

/-- Non-vacuity and component-separation witness on `Matrix (Fin 2) (Fin 2) ℝ`: `0`,
`shearIdempotent 1`, and `1` are idempotents of respective ranks `0`, `1`, and `2`, and no two of
them can be joined inside `{P | IsIdempotentElem P}`, while `shearIdempotent 0` and
`shearIdempotent 1` are distinct rank-`1` idempotents joined inside `{P | IsIdempotentElem P}`. -/
theorem exists_idempotent_fin_two_real_ranks_zero_one_two :
    ∃ P₀ P₁ Q₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsIdempotentElem P₀ ∧ IsIdempotentElem P₁ ∧ IsIdempotentElem Q₁ ∧ IsIdempotentElem P₂ ∧
      P₀.rank = 0 ∧ P₁.rank = 1 ∧ Q₁.rank = 1 ∧ P₂.rank = 2 ∧
      P₁ ≠ Q₁ ∧ JoinedIn {P | IsIdempotentElem P} P₁ Q₁ ∧
      ¬ JoinedIn {P | IsIdempotentElem P} P₀ P₁ ∧
      ¬ JoinedIn {P | IsIdempotentElem P} P₁ P₂ ∧
      ¬ JoinedIn {P | IsIdempotentElem P} P₀ P₂ := by
  refine ⟨0, shearIdempotent 0, shearIdempotent 1, 1,
    IsIdempotentElem.zero, isIdempotentElem_shearIdempotent 0,
    isIdempotentElem_shearIdempotent 1, IsIdempotentElem.one,
    rank_zero, rank_shearIdempotent 0, rank_shearIdempotent 1, by simp,
    shearIdempotent_injective.ne zero_ne_one,
    joinedIn_isIdempotentElem_shearIdempotent 0 1, ?_, ?_, ?_⟩
  · intro h01
    have h := idempotent_rank_eq_of_joinedIn h01
    rw [rank_zero, rank_shearIdempotent] at h
    exact zero_ne_one h
  · intro h12
    have h := idempotent_rank_eq_of_joinedIn h12
    rw [rank_shearIdempotent, rank_one, Fintype.card_fin] at h
    omega
  · intro h02
    have h := idempotent_rank_eq_of_joinedIn h02
    rw [rank_zero, rank_one, Fintype.card_fin] at h
    omega

end RealIdempotentWitnesses

/-! ### 3. Generic scalar-shift invertibility, density of invertible matrices, and `T₁` sharpness -/

section ScalarShiftInvertibility

/-- Over any commutative ring `R`, `det (A + t • 1) = (-A).charpoly.eval t` for all `A` and `t`. -/
theorem det_add_smul_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (t : R) :
    (A + t • (1 : Matrix n n R)).det = (-A).charpoly.eval t := by
  rw [eval_charpoly, sub_neg_eq_add, add_comm]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Over a commutative integral domain, the singular scalar-shift locus
`{t : R | (A + t • 1).det = 0}` is finite for every `A : Matrix n n R`. -/
theorem finite_det_add_smul_one_eq_zero {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] (A : Matrix n n R) :
    {t : R | (A + t • (1 : Matrix n n R)).det = 0}.Finite := by
  classical
  have hne : (-A).charpoly ≠ 0 := (charpoly_monic (-A)).ne_zero
  have hsub : {t : R | (A + t • (1 : Matrix n n R)).det = 0} =
      ↑((-A).charpoly.roots.toFinset) := by
    ext t
    simp [det_add_smul_one, hne]
  rw [hsub]
  exact (-A).charpoly.roots.toFinset.finite_toSet

/-- Over a commutative integral domain, the singular scalar-shift locus
`{t : R | (A + t • 1).det = 0}` has cardinality at most `Fintype.card n`. -/
theorem ncard_det_add_smul_one_eq_zero_le {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] (A : Matrix n n R) :
    Set.ncard {t : R | (A + t • (1 : Matrix n n R)).det = 0} ≤ Fintype.card n := by
  classical
  have hne : (-A).charpoly ≠ 0 := (charpoly_monic (-A)).ne_zero
  have hsub : {t : R | (A + t • (1 : Matrix n n R)).det = 0} =
      ↑((-A).charpoly.roots.toFinset) := by
    ext t
    simp [det_add_smul_one, hne]
  rw [hsub, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans
    ((card_roots' (-A).charpoly).trans_eq (charpoly_natDegree_eq_dim (-A)))

/-- Over a commutative integral domain equipped with a `T₁` topology, `(A + t • 1).det ≠ 0` holds
eventually along the punctured neighborhood filter `𝓝[≠] (0 : R)`. -/
theorem eventually_nhdsWithin_det_add_smul_one_ne_zero {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] [TopologicalSpace R] [T1Space R] (A : Matrix n n R) :
    ∀ᶠ t in 𝓝[≠] (0 : R), (A + t • (1 : Matrix n n R)).det ≠ 0 := by
  let S : Set R := {t : R | (A + t • (1 : Matrix n n R)).det = 0} \ {0}
  have hS_closed : IsClosed S := ((finite_det_add_smul_one_eq_zero A).sdiff).isClosed
  have h0_mem : Sᶜ ∈ 𝓝 (0 : R) := hS_closed.isOpen_compl.mem_nhds (by simp [S])
  filter_upwards [nhdsWithin_le_nhds h0_mem, self_mem_nhdsWithin] with t ht ht0
  intro hdet
  exact ht ⟨hdet, ht0⟩

/-- Over a field `K`, a square matrix `B : Matrix n n K` has nonzero determinant if and only if it
is a unit in `Matrix n n K`. -/
theorem setOf_det_ne_zero_eq_setOf_isUnit {n K : Type*} [Fintype n] [DecidableEq n] [Field K] :
    {B : Matrix n n K | B.det ≠ 0} = {B : Matrix n n K | IsUnit B} := by
  ext B
  simp [isUnit_iff_isUnit_det]

/-- Over a field `K` equipped with a `T₁` topology, `A + t • 1` is a unit in `Matrix n n K` for
all sufficiently small nonzero scalars `t` (`∀ᶠ t in 𝓝[≠] 0`). -/
theorem eventually_nhdsWithin_isUnit_add_smul_one {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [TopologicalSpace K] [T1Space K] (A : Matrix n n K) :
    ∀ᶠ t in 𝓝[≠] (0 : K), IsUnit (A + t • (1 : Matrix n n K)) := by
  filter_upwards [eventually_nhdsWithin_det_add_smul_one_ne_zero A] with t ht
  exact (isUnit_iff_isUnit_det _).mpr ht.isUnit

/-- The punctured neighborhood filter `𝓝[≠] (0 : K)` is nontrivial if and only if every
neighborhood of `0` contains a nonzero element of `K`. -/
theorem nhdsWithin_zero_neBot_iff {K : Type*} [Zero K] [TopologicalSpace K] :
    (𝓝[≠] (0 : K)).NeBot ↔ ∀ U ∈ 𝓝 (0 : K), ∃ t ∈ U, t ≠ 0 := by
  simp only [nhdsWithin_neBot, Set.Nonempty, Set.mem_inter_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff]

/-- Over a `T₁` topological ring field `K` in which `0` is not isolated, the unit group locus
`{B : Matrix n n K | IsUnit B}` is dense in `Matrix n n K`. -/
theorem dense_isUnit {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [TopologicalSpace K] [T1Space K] [IsTopologicalRing K] (h0 : (𝓝[≠] (0 : K)).NeBot) :
    Dense {B : Matrix n n K | IsUnit B} := by
  intro A
  have := h0
  have hcont : Continuous (fun t : K ↦ A + t • (1 : Matrix n n K)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto (fun t : K ↦ A + t • (1 : Matrix n n K)) (𝓝[≠] (0 : K)) (𝓝 A) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto' 0 A (by simp))
  exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_isUnit_add_smul_one A)

/-- Over a `T₁` topological ring field `K` in which `0` is not isolated, the nonsingular locus
`{B : Matrix n n K | B.det ≠ 0}` is dense in `Matrix n n K`. -/
theorem dense_det_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [TopologicalSpace K] [T1Space K] [IsTopologicalRing K] (h0 : (𝓝[≠] (0 : K)).NeBot) :
    Dense {B : Matrix n n K | B.det ≠ 0} := by
  rw [setOf_det_ne_zero_eq_setOf_isUnit]
  exact dense_isUnit h0

/-- Over a `T₁` topological ring field `K` with open units and non-isolated `0`, the invertible
matrix locus `{B : Matrix n n K | IsUnit B}` is both open and dense in `Matrix n n K`. -/
theorem isOpen_and_dense_isUnit {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [TopologicalSpace K] [T1Space K] [IsTopologicalRing K] [IsOpenUnits K]
    (h0 : (𝓝[≠] (0 : K)).NeBot) :
    IsOpen {B : Matrix n n K | IsUnit B} ∧ Dense {B : Matrix n n K | IsUnit B} := by
  refine ⟨?_, dense_isUnit h0⟩
  have hrange : {B : Matrix n n K | IsUnit B} =
      Set.range (Units.val : (Matrix n n K)ˣ → Matrix n n K) := by
    ext B
    exact Iff.symm Iff.rfl
  rw [hrange]
  exact IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range

/-- Over a `T₁` topological ring field `K` with open units and non-isolated `0`, the nonsingular
matrix locus `{B : Matrix n n K | B.det ≠ 0}` is both open and dense in `Matrix n n K`. -/
theorem isOpen_and_dense_det_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [TopologicalSpace K] [T1Space K] [IsTopologicalRing K] [IsOpenUnits K]
    (h0 : (𝓝[≠] (0 : K)).NeBot) :
    IsOpen {B : Matrix n n K | B.det ≠ 0} ∧ Dense {B : Matrix n n K | B.det ≠ 0} := by
  rw [setOf_det_ne_zero_eq_setOf_isUnit]
  exact isOpen_and_dense_isUnit h0

end ScalarShiftInvertibility

end Matrix

/-! ### Indiscrete-topology sharpness for punctured-neighborhood perturbations -/

section IndiscreteSharpness

namespace Matrix

/-- `ZMod 2` equipped with the indiscrete topology `⊤` is a topological ring. -/
theorem isTopologicalRing_top_zmod_two : @IsTopologicalRing (ZMod 2) ⊤ _ :=
  let _ : TopologicalSpace (ZMod 2) := ⊤
  have : IndiscreteTopology (ZMod 2) := ⟨rfl⟩
  { toIsTopologicalSemiring := ⟨⟩ }

/-- Under the indiscrete topology `⊤` on `ZMod 2`, `0` is not isolated: the punctured neighborhood
filter `@nhdsWithin (ZMod 2) ⊤ 0 {0}ᶜ` is `NeBot`. -/
theorem nhdsWithin_neBot_top_zmod_two :
    (@nhdsWithin (ZMod 2) ⊤ (0 : ZMod 2) {(0 : ZMod 2)}ᶜ).NeBot := by
  let _ : TopologicalSpace (ZMod 2) := ⊤
  have : IndiscreteTopology (ZMod 2) := ⟨rfl⟩
  rw [nhdsWithin, IndiscreteTopology.nhds_eq, top_inf_eq, Filter.principal_neBot_iff]
  exact ⟨1, one_ne_zero⟩

/-- `ZMod 2` equipped with the indiscrete topology `⊤` is not a `T₁` space. -/
theorem not_t1Space_top_zmod_two : ¬ @T1Space (ZMod 2) ⊤ :=
  let _ : TopologicalSpace (ZMod 2) := ⊤
  fun _ ↦ not_subsingleton (ZMod 2) (subsingleton_iff_indiscreteTopology.mpr ⟨rfl⟩)

/-- On `Matrix (Fin 2) (Fin 2) (ZMod 2)`, every scalar shift `diagonal ![0, 1] + t • 1` has
determinant `0`. -/
theorem det_diagonal_zero_one_add_smul_one_zmod_two (t : ZMod 2) :
    (Matrix.diagonal ![0, 1] + t • (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))).det = 0 := by
  fin_cases t <;> decide

/-- Sharpness of `T1Space` in `Matrix.eventually_nhdsWithin_isUnit_add_smul_one`: on the field
`ZMod 2` with indiscrete topology `⊤` (a topological ring in which `0` is not isolated),
`diagonal ![0, 1] + t • 1` is never a unit along `@nhdsWithin (ZMod 2) ⊤ 0 {0}ᶜ`. -/
theorem not_eventually_nhdsWithin_top_isUnit_zmod_two :
    ¬ ∀ᶠ t in @nhdsWithin (ZMod 2) ⊤ (0 : ZMod 2) {(0 : ZMod 2)}ᶜ,
      IsUnit (Matrix.diagonal ![0, 1] + t • (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  intro hev
  have hfalse : ∀ᶠ _ : ZMod 2 in @nhdsWithin (ZMod 2) ⊤ (0 : ZMod 2) {(0 : ZMod 2)}ᶜ, False := by
    filter_upwards [hev] with t ht
    exact ((isUnit_iff_isUnit_det _).mp ht).ne_zero
      (det_diagonal_zero_one_add_smul_one_zmod_two t)
  exact nhdsWithin_neBot_top_zmod_two.ne (Filter.eventually_false_iff_eq_bot.mp hfalse)

end Matrix

end IndiscreteSharpness

/-! ### 4. Product homeomorphism and open units on `TrivSqZeroExt R M` -/

namespace TrivSqZeroExt

section HomeomorphProd

/-- Canonical coordinate homeomorphism `TrivSqZeroExt R M ≃ₜ R × M` sending `x ↦ (x.fst, x.snd)`. -/
def homeomorphProd (R M : Type*) [TopologicalSpace R] [TopologicalSpace M] :
    TrivSqZeroExt R M ≃ₜ R × M where
  toFun x := (x.fst, x.snd)
  invFun p := p
  left_inv _ := ext rfl rfl
  right_inv _ := Prod.ext rfl rfl
  continuous_toFun := continuous_fst.prodMk continuous_snd
  continuous_invFun := continuous_inf_rng.2
    ⟨continuous_induced_rng.2 _root_.continuous_fst,
      continuous_induced_rng.2 _root_.continuous_snd⟩

/-- Forward coordinate formula for `TrivSqZeroExt.homeomorphProd`. -/
@[simp, grind =]
theorem homeomorphProd_apply {R M : Type*} [TopologicalSpace R] [TopologicalSpace M]
    (x : TrivSqZeroExt R M) :
    homeomorphProd R M x = (x.fst, x.snd) :=
  rfl

/-- Inverse coordinate formula for `TrivSqZeroExt.homeomorphProd`. -/
@[simp, grind =]
theorem homeomorphProd_symm_apply {R M : Type*} [TopologicalSpace R] [TopologicalSpace M]
    (p : R × M) :
    (homeomorphProd R M).symm p = (p.1, p.2) :=
  rfl

end HomeomorphProd

section UnitsAndOpenUnits

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [IsCentralScalar R M]

/-- First coordinate of `u⁻¹` for a unit `u : (TrivSqZeroExt R M)ˣ` in terms of the projected unit
`Units.map (fstHom R R M) u : Rˣ`. -/
theorem fst_coe_units_inv (u : (TrivSqZeroExt R M)ˣ) :
    (↑u⁻¹ : TrivSqZeroExt R M).fst =
      ↑(Units.map (fstHom R R M : TrivSqZeroExt R M →* R) u)⁻¹ :=
  rfl

/-- Second coordinate of `u⁻¹` for a unit `u : (TrivSqZeroExt R M)ˣ`:
`(↑u⁻¹).snd = -(((↑u₀⁻¹) ^ 2) • u.snd)` where `u₀ = Units.map (fstHom R R M) u`. -/
theorem snd_coe_units_inv (u : (TrivSqZeroExt R M)ˣ) :
    (↑u⁻¹ : TrivSqZeroExt R M).snd =
      -(((↑(Units.map (fstHom R R M : TrivSqZeroExt R M →* R) u)⁻¹ : R) ^ 2) •
        (u : TrivSqZeroExt R M).snd) := by
  set u₀ : Rˣ := Units.map (fstHom R R M : TrivSqZeroExt R M →* R) u
  have hmul : (u : TrivSqZeroExt R M) *
      (inl (↑u₀⁻¹ : R) + inr (-(((↑u₀⁻¹ : R) ^ 2) • (u : TrivSqZeroExt R M).snd))) = 1 := by
    ext
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, add_zero, fst_one]
      exact u₀.mul_inv
    · simp only [snd_mul, snd_add, snd_inl, snd_inr, zero_add, snd_one, op_smul_eq_smul,
        smul_neg, sq, mul_smul, fst_add, fst_inl, fst_inr, add_zero]
      rw [← mul_smul (u : TrivSqZeroExt R M).fst,
        show (u : TrivSqZeroExt R M).fst = (u₀ : R) from rfl, u₀.mul_inv, one_smul, neg_add_cancel]
  have hinv : (↑u⁻¹ : TrivSqZeroExt R M) =
      inl (↑u₀⁻¹ : R) + inr (-(((↑u₀⁻¹ : R) ^ 2) • (u : TrivSqZeroExt R M).snd)) :=
    Units.inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
  simp

/-- First coordinate of `u⁻¹` for `u : (TrivSqZeroExt R M)ˣ` written via `Ring.inverse`. -/
theorem fst_coe_units_inv_eq_ringInverse (u : (TrivSqZeroExt R M)ˣ) :
    (↑u⁻¹ : TrivSqZeroExt R M).fst = Ring.inverse (u : TrivSqZeroExt R M).fst := by
  set u₀ : Rˣ := Units.map (fstHom R R M : TrivSqZeroExt R M →* R) u
  change (↑u⁻¹ : TrivSqZeroExt R M).fst = Ring.inverse (u₀ : R)
  rw [Ring.inverse_unit u₀]
  exact fst_coe_units_inv u

/-- Second coordinate of `u⁻¹` for `u : (TrivSqZeroExt R M)ˣ` written via `Ring.inverse`. -/
theorem snd_coe_units_inv_eq_ringInverse (u : (TrivSqZeroExt R M)ˣ) :
    (↑u⁻¹ : TrivSqZeroExt R M).snd =
      -((Ring.inverse (u : TrivSqZeroExt R M).fst ^ 2) • (u : TrivSqZeroExt R M).snd) := by
  set u₀ : Rˣ := Units.map (fstHom R R M : TrivSqZeroExt R M →* R) u
  change (↑u⁻¹ : TrivSqZeroExt R M).snd =
    -((Ring.inverse (u₀ : R) ^ 2) • (u : TrivSqZeroExt R M).snd)
  rw [Ring.inverse_unit u₀]
  exact snd_coe_units_inv u

/-- Open-units permanence for trivial square-zero extensions: when `R` is a commutative ring with
open units and `M` has continuous negation and joint scalar multiplication by `R`,
`TrivSqZeroExt R M` has open units. -/
instance instIsOpenUnits [TopologicalSpace R] [TopologicalSpace M] [IsOpenUnits R]
    [ContinuousNeg M] [ContinuousSMul R M] :
    IsOpenUnits (TrivSqZeroExt R M) where
  isOpenEmbedding_unitsVal := by
    let invMap : TrivSqZeroExt R M → TrivSqZeroExt R M := fun x ↦
      (homeomorphProd R M).symm (Ring.inverse x.fst,
        -(Ring.inverse x.fst • (Ring.inverse x.fst • x.snd)))
    refine ⟨Units.isEmbedding_val_mk' (f := invMap) (fun x hx ↦ ?_) (fun u ↦ ?_), ?_⟩
    · obtain ⟨u₀, hu₀⟩ := isUnit_iff_isUnit_fst.mp hx
      have hinv : ContinuousAt (fun y : TrivSqZeroExt R M ↦ Ring.inverse y.fst) x :=
        (hu₀ ▸ IsOpenUnits.continuousAt_ringInverse u₀).comp continuous_fst.continuousAt
      have hsnd : ContinuousAt
          (fun y : TrivSqZeroExt R M ↦ -(Ring.inverse y.fst • (Ring.inverse y.fst • y.snd))) x :=
        (hinv.smul (hinv.smul continuous_snd.continuousAt)).neg
      exact ((homeomorphProd R M).symm.continuous.continuousAt.comp
        (hinv.prodMk hsnd)).continuousWithinAt
    · ext
      · exact (fst_coe_units_inv_eq_ringInverse u).symm
      · dsimp only [invMap]
        simpa only [homeomorphProd_symm_apply, snd_mk, sq, mul_smul] using
          (snd_coe_units_inv_eq_ringInverse u).symm
    · have hrange : Set.range (Units.val : (TrivSqZeroExt R M)ˣ → TrivSqZeroExt R M) =
          fst ⁻¹' Set.range (Units.val : Rˣ → R) := by
        ext x
        exact isUnit_iff_isUnit_fst
      rw [hrange]
      exact IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage continuous_fst

/-- Concrete non-vacuity witness on `TrivSqZeroExt ℝ ℝ`: the unit locus is open, contains the
nontrivial infinitesimal perturbation `inl 1 + inr 1`, and excludes the square-zero element
`inr 1`. -/
theorem isOpen_isUnit_and_witness_real :
    IsOpen {x : TrivSqZeroExt ℝ ℝ | IsUnit x} ∧
      IsUnit (inl (1 : ℝ) + inr (1 : ℝ)) ∧
      ¬ IsUnit (inr (1 : ℝ) : TrivSqZeroExt ℝ ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hrange : {x : TrivSqZeroExt ℝ ℝ | IsUnit x} =
        Set.range (Units.val : (TrivSqZeroExt ℝ ℝ)ˣ → TrivSqZeroExt ℝ ℝ) := by
      ext x
      exact Iff.symm Iff.rfl
    rw [hrange]
    exact IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range
  · rw [isUnit_iff_isUnit_fst]
    simp
  · rw [isUnit_inr_iff]
    exact not_subsingleton ℝ

end UnitsAndOpenUnits

end TrivSqZeroExt
