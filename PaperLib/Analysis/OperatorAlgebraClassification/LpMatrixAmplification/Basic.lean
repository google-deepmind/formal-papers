module

public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.VonNeumannAlgebra.Lattice

/-!
# Countably Infinite Matrix and Diagonal Amplifications on $\ell^2(\mathbb{N}, K)$

This module develops the foundational operator algebra API on the countable Hilbert space direct
sum `Hlp K = lp (fun _ : ℕ ↦ K) 2` for a complex inner product space (and Hilbert space) `K`:
coordinate inclusions `lpIncl`, coordinate projections `lpCoord`, infinite matrix entries
`lpEntry`, `lpEntry` bridge lemmas for `TauCeti`'s diagonal amplification `lp.ampliation ℕ 2`,
scalar matrix units `lpMatrixUnit`, the infinite matrix von Neumann algebra `lpMatrixVNA N`
($M_\infty(N)$), the diagonal amplification von Neumann algebra `diagLpVNA N`
($N \otimes 1_{\ell^2(\mathbb{N})}$), their mutual commutant duality, and the canonical
`⋆`-isomorphism `diagLpVNAEquiv`.

## Main declarations

- `VonNeumannAlgebra.Hlp`: countable Hilbert sum $\ell^2(\mathbb{N}, K)$.
- `VonNeumannAlgebra.lpIncl`, `VonNeumannAlgebra.lpCoord`: isometric coordinate inclusions and
  coordinate projections, with adjoint duality under `[CompleteSpace K]`.
- `VonNeumannAlgebra.lpEntry`: infinite matrix entries $T_{i,j} = P_i T \iota_j$ of bounded
  operators on `Hlp K`, extensionality `ext_lpEntry`, adjoint transposition `lpEntry_star`, and
  series expansions for products `hasSum_inner_lpEntry_mul` and
  `hasSum_inner_lpEntry_star_mul_self`.
- `VonNeumannAlgebra.lpEntry_ampliation`, `VonNeumannAlgebra.commute_ampliation_iff`: matrix-entry
  and commutation characterizations of `lp.ampliation ℕ 2` on `Hlp K`.
- `VonNeumannAlgebra.lpMatrixUnit`: scalar matrix units $e_{i,j} = \iota_i \circ P_j$ and their
  multiplication, adjoint, and entry-extraction laws.
- `VonNeumannAlgebra.lpMatrixVNA`, `VonNeumannAlgebra.diagLpVNA`: the infinite matrix von Neumann
  algebra $M_\infty(N)$ and diagonal amplification $N \otimes 1$ on `Hlp K`, commutant duality
  `commutant_diagLpVNA` and `commutant_lpMatrixVNA`, `diagLpVNAEquiv`, and the non-vacuity and
  non-tautology witness `exists_mem_and_notMem_lpMatrixVNA_bot`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace VonNeumannAlgebra

/-- The countable Hilbert space direct sum $\ell^2(\mathbb{N}, K)$. -/
abbrev Hlp (K : Type*) [NormedAddCommGroup K] := lp (fun _ : ℕ ↦ K) 2

section Coordinates

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The $i$-th isometric coordinate inclusion $K \hookrightarrow \ell^2(\mathbb{N}, K)$. -/
noncomputable def lpIncl (i : ℕ) : K →L[ℂ] Hlp K :=
  lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ K) 2 i

/-- Definitional unfolding of `lpIncl`. -/
theorem lpIncl_def (i : ℕ) :
    lpIncl (K := K) i = lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ K) 2 i := rfl

@[simp, grind =] theorem lpIncl_apply (i : ℕ) (x : K) : lpIncl i x = lp.single 2 i x := rfl

/-- Each coordinate inclusion `lpIncl i` is an isometry. -/
theorem isometry_lpIncl (i : ℕ) : Isometry (lpIncl (K := K) i) :=
  lp.isometry_single (E := fun _ : ℕ ↦ K) (p := 2) i

/-- Each coordinate inclusion preserves vector norms. -/
theorem norm_lpIncl_apply (i : ℕ) (x : K) : ‖lpIncl i x‖ = ‖x‖ :=
  lp.norm_single (E := fun _ : ℕ ↦ K) (p := 2) (by norm_num) i x

/-- Each coordinate inclusion has operator norm at most `1`. -/
theorem norm_lpIncl_le (i : ℕ) : ‖lpIncl (K := K) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, norm_lpIncl_apply]

/-- Inner product of a coordinate-included vector with an arbitrary vector in `Hlp K`. -/
theorem inner_lpIncl_left (i : ℕ) (x : K) (ξ : Hlp K) :
    ⟪lpIncl i x, ξ⟫_ℂ = ⟪x, ξ i⟫_ℂ :=
  lp.inner_single_left i x ξ

/-- Inner product of an arbitrary vector in `Hlp K` with a coordinate-included vector. -/
theorem inner_lpIncl_right (i : ℕ) (x : K) (ξ : Hlp K) :
    ⟪ξ, lpIncl i x⟫_ℂ = ⟪ξ i, x⟫_ℂ :=
  lp.inner_single_right i x ξ

/-- Every vector in `Hlp K` is the unconditionally convergent sum of its coordinate embeddings. -/
theorem hasSum_lpIncl (ξ : Hlp K) : HasSum (fun i : ℕ ↦ lpIncl i (ξ i)) ξ :=
  lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ

/-- The $i$-th coordinate projection $\ell^2(\mathbb{N}, K) \to K$. -/
noncomputable def lpCoord (i : ℕ) : Hlp K →L[ℂ] K := lp.evalCLM ℂ (fun _ : ℕ ↦ K) 2 i

/-- Definitional unfolding of `lpCoord`. -/
theorem lpCoord_def (i : ℕ) : lpCoord (K := K) i = lp.evalCLM ℂ (fun _ : ℕ ↦ K) 2 i := rfl

@[simp, grind =] theorem lpCoord_apply (i : ℕ) (ξ : Hlp K) : lpCoord i ξ = ξ i := rfl

/-- Each coordinate projection has operator norm at most `1`. -/
theorem norm_lpCoord_le (i : ℕ) : ‖lpCoord (K := K) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    simpa only [lpCoord_apply, one_mul] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ξ i

/-- Coordinate evaluation of a coordinate-included vector gives Kronecker delta. -/
theorem lpCoord_lpIncl_apply (i j : ℕ) (x : K) :
    lpCoord i (lpIncl j x) = if i = j then x else 0 := by
  simp only [lpCoord_apply, lpIncl_apply, lp.single_apply, Pi.single_apply]

/-- Composition of a coordinate projection with a coordinate inclusion. -/
theorem lpCoord_comp_lpIncl (i j : ℕ) :
    lpCoord (K := K) i ∘L lpIncl j = if i = j then 1 else 0 := by
  ext x; by_cases h : i = j <;> simp [h]

section Complete

variable [CompleteSpace K]

@[simp] theorem adjoint_lpIncl (i : ℕ) : (lpIncl (K := K) i).adjoint = lpCoord i := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ξ x; rw [lpCoord_apply, inner_lpIncl_right]

@[simp] theorem adjoint_lpCoord (i : ℕ) : (lpCoord (K := K) i).adjoint = lpIncl i := by
  rw [← adjoint_lpIncl, ContinuousLinearMap.adjoint_adjoint]

end Complete

end Coordinates

section MatrixEntries

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The `(i, j)` infinite matrix entry $P_i T \iota_j \in \mathcal{B}(K)$ of `T`. -/
noncomputable def lpEntry (T : Hlp K →L[ℂ] Hlp K) (i j : ℕ) : K →L[ℂ] K :=
  lpCoord i ∘L T ∘L lpIncl j

/-- Definitional unfolding of `lpEntry`. -/
theorem lpEntry_def (T : Hlp K →L[ℂ] Hlp K) (i j : ℕ) :
    lpEntry T i j = lpCoord i ∘L T ∘L lpIncl j := rfl

@[simp, grind =] theorem lpEntry_apply (T : Hlp K →L[ℂ] Hlp K) (i j : ℕ) (x : K) :
    lpEntry T i j x = T (lpIncl j x) i := rfl

@[simp] theorem lpEntry_zero (i j : ℕ) :
    lpEntry (0 : Hlp K →L[ℂ] Hlp K) i j = 0 := by
  ext x; simp

/-- The infinite matrix entries of the identity operator form the Kronecker delta. -/
theorem lpEntry_one (i j : ℕ) :
    lpEntry (1 : Hlp K →L[ℂ] Hlp K) i j = if i = j then 1 else 0 := by
  ext x; by_cases h : i = j <;> simp [h]

@[simp] theorem lpEntry_add (A B : Hlp K →L[ℂ] Hlp K) (i j : ℕ) :
    lpEntry (A + B) i j = lpEntry A i j + lpEntry B i j := by ext x; simp

@[simp] theorem lpEntry_sub (A B : Hlp K →L[ℂ] Hlp K) (i j : ℕ) :
    lpEntry (A - B) i j = lpEntry A i j - lpEntry B i j := by ext x; simp

@[simp] theorem lpEntry_smul (c : ℂ) (A : Hlp K →L[ℂ] Hlp K) (i j : ℕ) :
    lpEntry (c • A) i j = c • lpEntry A i j := by ext x; simp

/-- Every matrix entry has operator norm bounded by the operator norm of `T`. -/
theorem norm_lpEntry_le (T : Hlp K →L[ℂ] Hlp K) (i j : ℕ) :
    ‖lpEntry T i j‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
  calc ‖lpEntry T i j x‖ = ‖T (lpIncl j x) i‖ := rfl
    _ ≤ ‖T (lpIncl j x)‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ i
    _ ≤ ‖T‖ * ‖lpIncl j x‖ := T.le_opNorm _
    _ = ‖T‖ * ‖x‖ := by rw [norm_lpIncl_apply]

/-- Two bounded operators on `Hlp K` with the same infinite matrix entries are equal. -/
theorem ext_lpEntry {A B : Hlp K →L[ℂ] Hlp K}
    (h : ∀ i j : ℕ, lpEntry A i j = lpEntry B i j) :
    A = B := by
  refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun j ↦ ?_
  ext x i; exact DFunLike.congr_fun (h i j) x

section Complete

variable [CompleteSpace K]

@[simp] theorem lpEntry_star (T : Hlp K →L[ℂ] Hlp K) (i j : ℕ) :
    lpEntry (star T) i j = star (lpEntry T j i) := by
  simp only [lpEntry_def, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    adjoint_lpIncl, adjoint_lpCoord, ContinuousLinearMap.comp_assoc]

/-- Weak matrix multiplication series for bounded operators on `Hlp K`. -/
theorem hasSum_inner_lpEntry_mul (S T : Hlp K →L[ℂ] Hlp K) (i j : ℕ) (x y : K) :
    HasSum (fun k : ℕ ↦ ⟪y, (lpEntry S i k * lpEntry T k j) x⟫_ℂ)
      ⟪y, lpEntry (S * T) i j x⟫_ℂ := by
  have hinner := lp.hasSum_inner (𝕜 := ℂ) ((star S) (lpIncl i y)) (T (lpIncl j x))
  have hEq : ⟪(star S) (lpIncl i y), T (lpIncl j x)⟫_ℂ =
      ⟪y, lpEntry (S * T) i j x⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      inner_lpIncl_left]; rfl
  rw [hEq] at hinner
  refine hinner.congr_fun fun k ↦ ?_
  symm; change ⟪lpEntry (star S) k i y, lpEntry T k j x⟫_ℂ = _
  rw [lpEntry_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- Diagonal weak series expansion for `star C * C` in terms of the column entries of `C`. -/
theorem hasSum_inner_lpEntry_star_mul_self (C : Hlp K →L[ℂ] Hlp K) (j : ℕ) (x : K) :
    HasSum (fun k : ℕ ↦ ⟪x, (star (lpEntry C k j) * lpEntry C k j) x⟫_ℂ)
      ⟪x, lpEntry (star C * C) j j x⟫_ℂ := by
  simpa only [lpEntry_star] using hasSum_inner_lpEntry_mul (star C) C j j x x

end Complete

end MatrixEntries

section DiagonalOps

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The matrix entries of `lp.ampliation ℕ 2 S` are `S` on the diagonal and `0` off the
diagonal. -/
theorem lpEntry_ampliation (S : K →L[ℂ] K) (i j : ℕ) :
    lpEntry (lp.ampliation ℕ 2 S) i j = if i = j then S else 0 := by
  ext x; by_cases h : i = j <;> simp [lpIncl_apply, lp.single_apply, h]

/-- `T` commutes with `lp.ampliation ℕ 2 B` iff every matrix entry of `T` commutes with `B`. -/
theorem commute_ampliation_iff (T : Hlp K →L[ℂ] Hlp K) (B : K →L[ℂ] K) :
    T * lp.ampliation ℕ 2 B = lp.ampliation ℕ 2 B * T ↔
      ∀ i j : ℕ, lpEntry T i j * B = B * lpEntry T i j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ext_lpEntry fun i j ↦ ?_⟩
  · ext x
    have h1 := congrArg (fun A : Hlp K →L[ℂ] Hlp K ↦ lpEntry A i j x) h
    simpa only [lpEntry_apply, mul_apply_eq_comp, lpIncl_apply, lp.ampliation_single,
      lp.ampliation_apply_apply] using h1
  · ext x
    simp only [lpEntry_apply, mul_apply_eq_comp, lpIncl_apply, lp.ampliation_single,
      lp.ampliation_apply_apply]
    exact DFunLike.congr_fun (h i j) x

end DiagonalOps

section MatrixUnits

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The scalar matrix unit $e_{i,j} = \iota_i \circ P_j$ on `Hlp K`. -/
noncomputable def lpMatrixUnit (i j : ℕ) : Hlp K →L[ℂ] Hlp K := lpIncl i ∘L lpCoord j

/-- Definitional unfolding of `lpMatrixUnit`. -/
theorem lpMatrixUnit_def (i j : ℕ) : lpMatrixUnit (K := K) i j = lpIncl i ∘L lpCoord j := rfl

@[simp, grind =] theorem lpMatrixUnit_apply (i j : ℕ) (ξ : Hlp K) :
    lpMatrixUnit i j ξ = lpIncl i (ξ j) := rfl

/-- The `(i, j)` matrix entry of `lpMatrixUnit p q` is `1` when `(i, j) = (p, q)` and `0`
otherwise. -/
theorem lpEntry_lpMatrixUnit (p q i j : ℕ) :
    lpEntry (lpMatrixUnit (K := K) p q) i j = if i = p ∧ j = q then 1 else 0 := by
  ext x
  by_cases hj : j = q
  · subst hj; by_cases hi : i = p <;> simp [lpIncl_apply, lp.single_apply, hi]
  · simp [lpIncl_apply, lp.single_apply, hj, eq_comm]

/-- Multiplication rule for scalar matrix units on `Hlp K`. -/
theorem lpMatrixUnit_mul (i j p q : ℕ) :
    lpMatrixUnit (K := K) i j * lpMatrixUnit p q = if j = p then lpMatrixUnit i q else 0 := by
  ext ξ r; by_cases hjp : j = p <;> simp [lpIncl_apply, lp.single_apply, hjp]

/-- Matrix entries of right multiplication by a scalar matrix unit. -/
theorem lpEntry_mul_lpMatrixUnit (T : Hlp K →L[ℂ] Hlp K) (p q i j : ℕ) :
    lpEntry (T * lpMatrixUnit p q) i j = if j = q then lpEntry T i p else 0 := by
  ext x; by_cases hj : j = q <;> simp [lpIncl_apply, lp.single_apply, hj]

/-- Matrix entries of left multiplication by a scalar matrix unit. -/
theorem lpEntry_lpMatrixUnit_mul (p q : ℕ) (T : Hlp K →L[ℂ] Hlp K) (i j : ℕ) :
    lpEntry (lpMatrixUnit p q * T) i j = if i = p then lpEntry T q j else 0 := by
  ext x; by_cases hi : i = p <;> simp [lpIncl_apply, lp.single_apply, hi]

section Complete

variable [CompleteSpace K]

@[simp] theorem lpMatrixUnit_star (i j : ℕ) :
    star (lpMatrixUnit (K := K) i j) = lpMatrixUnit j i := by
  simp only [lpMatrixUnit_def, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, adjoint_lpIncl, adjoint_lpCoord]

end Complete

end MatrixUnits

section VonNeumannAlgebras

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma centralizer_diagLp_set (N : VonNeumannAlgebra K) :
    ({T : Hlp K →L[ℂ] Hlp K | ∃ a ∈ N, T = lp.ampliation ℕ 2 a}).centralizer =
      {T : Hlp K →L[ℂ] Hlp K | ∀ i j : ℕ, lpEntry T i j ∈ N.commutant} := by
  ext T; simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq]
  refine ⟨fun h i j ↦ mem_commutant_iff.mpr fun a ha ↦ ?_, ?_⟩
  · exact ((commute_ampliation_iff T a).mp
      (h (lp.ampliation ℕ 2 a) ⟨a, ha, rfl⟩).symm i j).symm
  · rintro h _ ⟨a, ha, rfl⟩
    exact ((commute_ampliation_iff T a).mpr fun i j ↦
      (mem_commutant_iff.mp (h i j) a ha).symm).symm

private lemma centralizer_lpMatrix_set (N : VonNeumannAlgebra K) :
    ({T : Hlp K →L[ℂ] Hlp K | ∀ i j : ℕ, lpEntry T i j ∈ N}).centralizer =
      {T : Hlp K →L[ℂ] Hlp K | ∃ a ∈ N.commutant, T = lp.ampliation ℕ 2 a} := by
  ext T; simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hE_mem (p q i j : ℕ) : lpEntry (lpMatrixUnit (K := K) p q) i j ∈ N := by
      rw [lpEntry_lpMatrixUnit]; split_ifs <;> [exact N.one_mem; exact N.zero_mem]
    have hcommE (p q i j : ℕ) :
        (if i = p then lpEntry T q j else 0) = if j = q then lpEntry T i p else 0 := by
      have h1 := congrArg (fun A ↦ lpEntry A i j) (h (lpMatrixUnit p q) (hE_mem p q))
      rwa [lpEntry_lpMatrixUnit_mul, lpEntry_mul_lpMatrixUnit] at h1
    let a : K →L[ℂ] K := lpEntry T 0 0
    have hT_eq : T = lp.ampliation ℕ 2 a := ext_lpEntry fun i j ↦ by
      rw [lpEntry_ampliation]
      by_cases hij : i = j
      · subst hij; simpa [a] using (hcommE i 0 i 0).symm
      · simpa [hij, eq_comm] using hcommE i i i j
    refine ⟨a, mem_commutant_iff.mpr fun b hb ↦ ?_, hT_eq⟩
    have hdiag (i j : ℕ) : lpEntry (lp.ampliation ℕ 2 b) i j ∈ N := by
      rw [lpEntry_ampliation]; split_ifs <;> [exact hb; exact N.zero_mem]
    have hc := h (lp.ampliation ℕ 2 b) hdiag
    rw [hT_eq] at hc
    simpa [lpEntry_ampliation] using
      (commute_ampliation_iff (lp.ampliation ℕ 2 a) b).mp hc.symm 0 0 |>.symm
  · rintro ⟨a, ha, rfl⟩ S hS
    exact (commute_ampliation_iff S a).mpr fun i j ↦ mem_commutant_iff.mp ha _ (hS i j)

/-- The countably infinite matrix von Neumann algebra $M_\infty(N)$ on `Hlp K`, consisting of
bounded operators whose infinite matrix entries all lie in `N`. -/
noncomputable def lpMatrixVNA (N : VonNeumannAlgebra K) : VonNeumannAlgebra (Hlp K) where
  toStarSubalgebra :=
    { carrier := {T : Hlp K →L[ℂ] Hlp K | ∀ i j : ℕ, lpEntry T i j ∈ N}
      mul_mem' := fun {S T} hS hT i j ↦ by
        rw [← N.commutant_commutant, mem_commutant_iff]
        intro B hB; ext x; apply ext_inner_left ℂ; intro y
        have h1' : HasSum (fun k : ℕ ↦ ⟪(star B) y, (lpEntry S i k * lpEntry T k j) x⟫_ℂ)
            ⟪y, (B * lpEntry (S * T) i j) x⟫_ℂ := by
          simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
            mul_apply_eq_comp] using hasSum_inner_lpEntry_mul S T i j x ((star B) y)
        have h2' : HasSum (fun k : ℕ ↦ ⟪(star B) y, (lpEntry S i k * lpEntry T k j) x⟫_ℂ)
            ⟪y, (lpEntry (S * T) i j * B) x⟫_ℂ := by
          refine (hasSum_inner_lpEntry_mul S T i j (B x) y).congr_fun fun k ↦ ?_
          have hcomm := (mem_commutant_iff.mp hB _ (mul_mem (hS i k) (hT k j))).symm
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          simpa [mul_apply_eq_comp] using
            congrArg (fun A : K →L[ℂ] K ↦ ⟪y, A x⟫_ℂ) hcomm
        exact h1'.unique h2'
      one_mem' := fun i j ↦ by rw [lpEntry_one]; split_ifs <;> [exact N.one_mem; exact N.zero_mem]
      add_mem' := fun {S T} hS hT i j ↦ by rw [lpEntry_add]; exact add_mem (hS i j) (hT i j)
      zero_mem' := fun i j ↦ by rw [lpEntry_zero]; exact N.zero_mem
      algebraMap_mem' := fun c i j ↦ by
        rw [Algebra.algebraMap_eq_smul_one, lpEntry_smul, lpEntry_one]
        split_ifs
        · simpa [Algebra.algebraMap_eq_smul_one] using N.algebraMap_mem c
        · simp
      star_mem' := fun {T} hT i j ↦ by rw [lpEntry_star]; exact star_mem (hT j i) }
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      {T : Hlp K →L[ℂ] Hlp K | ∀ i j : ℕ, lpEntry T i j ∈ N}) = _
    rw [centralizer_lpMatrix_set N, centralizer_diagLp_set N.commutant, N.commutant_commutant]

/-- The countably infinite diagonal amplification von Neumann algebra
$N \otimes 1_{\ell^2(\mathbb{N})}$ on `Hlp K`. -/
noncomputable def diagLpVNA (N : VonNeumannAlgebra K) : VonNeumannAlgebra (Hlp K) where
  toStarSubalgebra :=
    { carrier := {T : Hlp K →L[ℂ] Hlp K | ∃ a ∈ N, T = lp.ampliation ℕ 2 a}
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, (lp.ampliation_mul a b).symm⟩
      one_mem' := ⟨1, N.one_mem, lp.ampliation_one.symm⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_mem ha hb, (map_add (lp.ampliation ℕ 2) a b).symm⟩
      zero_mem' := ⟨0, N.zero_mem, (map_zero (lp.ampliation ℕ 2)).symm⟩
      algebraMap_mem' := fun c ↦
        ⟨algebraMap ℂ (K →L[ℂ] K) c, N.algebraMap_mem c, by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            map_smul, lp.ampliation_one]⟩
      star_mem' := by
        rintro _ ⟨a, ha, rfl⟩; exact ⟨star a, star_mem ha, lp.star_ampliation a⟩ }
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      {T : Hlp K →L[ℂ] Hlp K | ∃ a ∈ N, T = lp.ampliation ℕ 2 a}) = _
    rw [centralizer_diagLp_set N, centralizer_lpMatrix_set N.commutant, N.commutant_commutant]

@[simp, grind =] theorem mem_lpMatrixVNA_iff {N : VonNeumannAlgebra K} {T : Hlp K →L[ℂ] Hlp K} :
    T ∈ lpMatrixVNA N ↔ ∀ i j : ℕ, lpEntry T i j ∈ N := Iff.rfl

@[simp, grind =] theorem mem_diagLpVNA_iff {N : VonNeumannAlgebra K} {T : Hlp K →L[ℂ] Hlp K} :
    T ∈ diagLpVNA N ↔ ∃ a ∈ N, T = lp.ampliation ℕ 2 a := Iff.rfl

/-- The commutant of the diagonal amplification $N \otimes 1$ is $M_\infty(N')$. -/
theorem commutant_diagLpVNA (N : VonNeumannAlgebra K) :
    (diagLpVNA N).commutant = lpMatrixVNA N.commutant := by
  rw [← SetLike.coe_set_eq, VonNeumannAlgebra.coe_commutant]; exact centralizer_diagLp_set N

/-- The commutant of the infinite matrix algebra $M_\infty(N)$ is $N' \otimes 1$. -/
theorem commutant_lpMatrixVNA (N : VonNeumannAlgebra K) :
    (lpMatrixVNA N).commutant = diagLpVNA N.commutant := by
  rw [← SetLike.coe_set_eq, VonNeumannAlgebra.coe_commutant]; exact centralizer_lpMatrix_set N

/-- Every scalar matrix unit belongs to `lpMatrixVNA N`. -/
theorem lpMatrixUnit_mem_lpMatrixVNA (N : VonNeumannAlgebra K) (p q : ℕ) :
    lpMatrixUnit (K := K) p q ∈ lpMatrixVNA N := fun i j ↦ by
  rw [lpEntry_lpMatrixUnit]; split_ifs <;> [exact N.one_mem; exact N.zero_mem]

/-- Every diagonal ampliation with entry in `N` belongs to `lpMatrixVNA N`. -/
theorem ampliation_mem_lpMatrixVNA {N : VonNeumannAlgebra K} {a : K →L[ℂ] K} (ha : a ∈ N) :
    lp.ampliation ℕ 2 a ∈ lpMatrixVNA N := fun i j ↦ by
  rw [lpEntry_ampliation]; split_ifs <;> [exact ha; exact N.zero_mem]

/-- Every diagonal ampliation with entry in `N` belongs to `diagLpVNA N`. -/
theorem ampliation_mem_diagLpVNA {N : VonNeumannAlgebra K} {a : K →L[ℂ] K} (ha : a ∈ N) :
    lp.ampliation ℕ 2 a ∈ diagLpVNA N := ⟨a, ha, rfl⟩

/-- Canonical `⋆`-isomorphism $N \simeq⋆ₐ[ℂ] N \otimes 1_{\ell^2(\mathbb{N})}$. -/
noncomputable def diagLpVNAEquiv (N : VonNeumannAlgebra K) : N ≃⋆ₐ[ℂ] diagLpVNA N where
  toFun a := ⟨lp.ampliation ℕ 2 a.val, ampliation_mem_diagLpVNA a.property⟩
  invFun T := ⟨lpEntry T.val 0 0, by
    obtain ⟨a, ha, hEq⟩ := T.property; simpa [hEq, lpEntry_ampliation] using ha⟩
  left_inv a := Subtype.ext <| by simp [lpEntry_ampliation]
  right_inv T := Subtype.ext <| by obtain ⟨a, _, hEq⟩ := T.property; simp [hEq, lpEntry_ampliation]
  map_mul' a b := Subtype.ext (lp.ampliation_mul a.val b.val)
  map_add' a b := Subtype.ext (map_add (lp.ampliation ℕ 2) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (lp.ampliation ℕ 2) c a.val)
  map_star' a := Subtype.ext (lp.star_ampliation a.val).symm

@[simp] theorem diagLpVNAEquiv_apply (N : VonNeumannAlgebra K) (a : N) :
    (diagLpVNAEquiv N a : Hlp K →L[ℂ] Hlp K) = lp.ampliation ℕ 2 a.val := rfl

@[simp] theorem diagLpVNAEquiv_symm_apply (N : VonNeumannAlgebra K) (T : diagLpVNA N) :
    ((diagLpVNAEquiv N).symm T : K →L[ℂ] K) = lpEntry T.val 0 0 := rfl

/-- Non-vacuity and non-tautology witness on the nontrivial Hilbert space $\mathbb{C}^2$:
`lpMatrixVNA ⊥` contains `1` while excluding the diagonal lift of the coordinate-$0$
projection. -/
theorem exists_mem_and_notMem_lpMatrixVNA_bot :
    ∃ T₁ T₂ : Hlp (EuclideanSpace ℂ (Fin 2)) →L[ℂ] Hlp (EuclideanSpace ℂ (Fin 2)),
      T₁ ∈ lpMatrixVNA (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ∧
        T₂ ∉ lpMatrixVNA (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) ∘L
      PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 0
  refine ⟨1, lp.ampliation ℕ 2 P₀, (lpMatrixVNA (⊥ : VonNeumannAlgebra _)).one_mem,
    fun hmem ↦ ?_⟩
  have hP₀ : P₀ ∈ (⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
    simpa [lpEntry_ampliation] using hmem 0 0
  obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp hP₀
  have h0 := congrArg (fun A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    A (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0) hc
  have h1 := congrArg (fun A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    A (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1) hc
  have hc0 : c = 1 := by
    simpa [P₀, Algebra.algebraMap_eq_smul_one, PiLp.proj_apply, EuclideanSpace.single] using h0
  have hc1 : c = 0 := by
    simpa [P₀, Algebra.algebraMap_eq_smul_one, PiLp.proj_apply, EuclideanSpace.single] using h1
  exact one_ne_zero (hc0.symm.trans hc1)

end VonNeumannAlgebras

end VonNeumannAlgebra
