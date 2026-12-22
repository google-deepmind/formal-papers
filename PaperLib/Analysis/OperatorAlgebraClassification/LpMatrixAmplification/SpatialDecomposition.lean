module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.Basic

/-!
# Spatial Matrix Decomposition of Concrete Von Neumann Algebras

Given a concrete von Neumann algebra `M : VonNeumannAlgebra H` on a Hilbert space `H`, a countable
family of pairwise orthogonal `*`-projections `e : ℕ → M` summing strongly to `1`, and partial
isometries `v : ℕ → M` with common initial projection `e 0` and final projections `e n`, this
module constructs the spatial unitary equivalence $H \simeq_{\mathrm{li}} \ell^2(\mathbb{N}, e_0 H)$
and the induced spatial `*`-algebra isomorphism $M \simeq_{\star\mathrm{a}} M_\infty(e_0 M e_0)$.

## Main declarations

- `VonNeumannAlgebra.columnIsometry`, `VonNeumannAlgebra.isHilbertSum_columnIsometry`: isometric
  column embeddings $v_n|_{e_0 H} : e_0 H \to H$ and their Hilbert-sum decomposition of `H`.
- `VonNeumannAlgebra.columnSystemUnitary`: spatial unitary equivalence
  `H ≃ₗᵢ[ℂ] Hlp (cornerSubspace (e 0 : H →L[ℂ] H))` induced by `(e, v)`, together with
  coordinate evaluation, inverse action on `lpIncl`, and series formula
  `hasSum_columnSystemUnitary_symm`.
- `VonNeumannAlgebra.columnSystemStarAlgEquiv`: explicit spatial `*`-algebra isomorphism between
  `M` and `lpMatrixVNA (cornerVonNeumannAlgebra M (e 0).2 (isStarProjection_coe (he_proj 0)))`
  induced by conjugation by `columnSystemUnitary`, together with matrix-entry formulas
  `lpEntry_columnSystemStarAlgEquiv_apply` and `lpEntry_columnSystemStarAlgEquiv_zero_zero`.
- `VonNeumannAlgebra.starAlgEquiv_lpMatrixVNA_corner`: existence of a `*`-algebra isomorphism
  between `M` and `lpMatrixVNA (cornerVonNeumannAlgebra M (e 0).2 ...)`.
- `VonNeumannAlgebra.starAlgEquiv_lpMatrixVNA_corner_top_hlp`: concrete `[Nontrivial]` non-vacuity
  application on `H = Hlp ℂ` with `M = ⊤` via standard coordinate projections and matrix units.
-/

@[expose] public section

open scoped InnerProductSpace

namespace VonNeumannAlgebra

section SpatialDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma partialIsometry_of_star_mul_eq {M : VonNeumannAlgebra H} {p v : M}
    (hp : IsStarProjection p) (hv : star v * v = p) :
    (v : H →L[ℂ] H).IsPartialIsometry := by
  rw [ContinuousLinearMap.isPartialIsometry_iff_isStarProjection_adjoint_comp_self,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
  change IsStarProjection (star v * v : M).val
  rw [hv]
  exact isStarProjection_coe hp

private lemma mul_init_eq {M : VonNeumannAlgebra H} {p v : M}
    (hp : IsStarProjection p) (hv : star v * v = p) :
    v * p = v := by
  have hpi : (v : H →L[ℂ] H).IsPartialIsometry := partialIsometry_of_star_mul_eq hp hv
  apply Subtype.ext
  have hmul : (v : H →L[ℂ] H) *
      (star (v : H →L[ℂ] H) * (v : H →L[ℂ] H)) = (v : H →L[ℂ] H) := by
    simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
      hpi.comp_adjoint_comp
  simpa [← hv] using hmul

private lemma fin_mul_eq {M : VonNeumannAlgebra H} {p q v : M}
    (hp : IsStarProjection p) (hv_init : star v * v = p) (hv_fin : v * star v = q) :
    q * v = v := by
  have hmul : v * (star v * v) = v := by simpa [hv_init] using mul_init_eq hp hv_init
  rw [← mul_assoc, hv_fin] at hmul
  exact hmul

private lemma init_mul_star_eq {M : VonNeumannAlgebra H} {p v : M}
    (hp : IsStarProjection p) (hv : star v * v = p) :
    p * star v = star v := by
  have h := congrArg star (mul_init_eq hp hv)
  simpa [hp.isSelfAdjoint.star_eq] using h

private lemma star_mul_fin_eq {M : VonNeumannAlgebra H} {p q v : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hv_init : star v * v = p) (hv_fin : v * star v = q) :
    star v * q = star v := by
  have h := congrArg star (fin_mul_eq hp hv_init hv_fin)
  simpa [hq.isSelfAdjoint.star_eq] using h

private lemma star_mul_eq_zero_of_ne {M : VonNeumannAlgebra H} {e v : ℕ → M}
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n) {m n : ℕ} (hmn : m ≠ n) :
    star (v m) * v n = 0 := by
  calc
    star (v m) * v n = (star (v m) * e m) * (e n * v n) := by
      rw [star_mul_fin_eq (he_proj 0) (he_proj m) (hv_init m) (hv_fin m),
        fin_mul_eq (he_proj 0) (hv_init n) (hv_fin n)]
    _ = star (v m) * (e m * e n) * v n := by simp only [mul_assoc]
    _ = 0 := by rw [he_orth m n hmn, mul_zero, zero_mul]

/-- The $n$-th column isometry $v_n|_{e_0 H} : e_0 H \to H$ induced by `v n` with initial
projection `e 0`. -/
noncomputable def columnIsometry {M : VonNeumannAlgebra H} (e v : ℕ → M)
    (hv_init : ∀ n, star (v n) * v n = e 0) (n : ℕ) :
    cornerSubspace (e 0 : H →L[ℂ] H) →ₗᵢ[ℂ] H :=
  ((v n : H →L[ℂ] H).toLinearMap.comp
      (cornerSubspace (e 0 : H →L[ℂ] H)).subtype).isometryOfInner
    fun x y ↦ by
      change ⟪(v n : H →L[ℂ] H) x.val, (v n : H →L[ℂ] H) y.val⟫_ℂ = ⟪x.val, y.val⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← mul_apply_eq_comp]
      have hvn : (star (v n) * v n : M).val = (e 0 : H →L[ℂ] H) :=
        congrArg Subtype.val (hv_init n)
      change ⟪x.val, (star (v n) * v n : M).val y.val⟫_ℂ = ⟪x.val, y.val⟫_ℂ
      rw [hvn, mem_cornerSubspace_iff.mp y.property]

@[simp, grind =] theorem columnIsometry_apply {M : VonNeumannAlgebra H} (e v : ℕ → M)
    (hv_init : ∀ n, star (v n) * v n = e 0) (n : ℕ) (x : cornerSubspace (e 0 : H →L[ℂ] H)) :
    columnIsometry e v hv_init n x = (v n : H →L[ℂ] H) x.val := rfl

/-- The family of column isometries `columnIsometry e v hv_init` decomposes `H` as a Hilbert
sum of countably many copies of `cornerSubspace (e 0 : H →L[ℂ] H)`. -/
theorem isHilbertSum_columnIsometry {M : VonNeumannAlgebra H} (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n) :
    IsHilbertSum ℂ (fun _ : ℕ ↦ cornerSubspace (e 0 : H →L[ℂ] H))
      (columnIsometry e v hv_init) := by
  refine IsHilbertSum.mk (fun m n hmn x y ↦ ?_) (fun x _ ↦ ?_)
  · simp only [columnIsometry_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp]
    have h0 : (star (v m) * v n : M).val = 0 :=
      congrArg Subtype.val (star_mul_eq_zero_of_ne he_proj he_orth hv_init hv_fin hmn)
    change ⟪x.val, (star (v m) * v n : M).val y.val⟫_ℂ = 0
    rw [h0, zero_apply, inner_zero_right]
  · let S : Submodule ℂ H :=
      ⨆ n : ℕ, LinearMap.range (columnIsometry e v hv_init n).toLinearMap
    change x ∈ S.topologicalClosure
    have hterm (n : ℕ) : (e n : H →L[ℂ] H) x ∈ S := by
      refine Submodule.mem_iSup_of_mem n ?_
      have hmem : (star (v n) : M).val x ∈ cornerSubspace (e 0 : H →L[ℂ] H) := by
        rw [mem_cornerSubspace_iff]
        have h := congrArg Subtype.val (init_mul_star_eq (he_proj 0) (hv_init n))
        exact DFunLike.congr_fun h x
      refine ⟨⟨(star (v n) : M).val x, hmem⟩, ?_⟩
      change (v n : H →L[ℂ] H) ((star (v n) : M).val x) = (e n : H →L[ℂ] H) x
      exact DFunLike.congr_fun (congrArg Subtype.val (hv_fin n)) x
    have hfin (s : Finset ℕ) : ∑ n ∈ s, (e n : H →L[ℂ] H) x ∈ S :=
      S.sum_mem fun n _ ↦ hterm n
    exact mem_closure_of_tendsto (he_sum x) (Filter.Eventually.of_forall hfin)

/-- Spatial unitary equivalence $H \simeq_{\mathrm{li}} \ell^2(\mathbb{N}, e_0 H)$ induced by a
countable orthogonal family of projections `e : ℕ → M` summing strongly to `1` and partial
isometries `v : ℕ → M` with initial projection `e 0` and final projections `e n`. -/
noncomputable def columnSystemUnitary (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n) :
    H ≃ₗᵢ[ℂ] Hlp (cornerSubspace (e 0 : H →L[ℂ] H)) :=
  (isHilbertSum_columnIsometry e v he_proj he_orth he_sum hv_init hv_fin).linearIsometryEquiv

/-- Action of the inverse spatial unitary on a single-coordinate vector `lp.single 2 n y`. -/
@[simp] theorem columnSystemUnitary_symm_single (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n)
    (n : ℕ) (y : cornerSubspace (e 0 : H →L[ℂ] H)) :
    (columnSystemUnitary M e v he_proj he_orth he_sum hv_init hv_fin).symm (lp.single 2 n y) =
      (v n : H →L[ℂ] H) y.val :=
  (isHilbertSum_columnIsometry e v he_proj he_orth he_sum hv_init
    hv_fin).linearIsometryEquiv_symm_apply_single (i := n) y

/-- Action of the inverse spatial unitary on a coordinate-included vector `lpIncl n y`. -/
theorem columnSystemUnitary_symm_lpIncl (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n)
    (n : ℕ) (y : cornerSubspace (e 0 : H →L[ℂ] H)) :
    (columnSystemUnitary M e v he_proj he_orth he_sum hv_init hv_fin).symm (lpIncl n y) =
      (v n : H →L[ℂ] H) y.val := by
  rw [lpIncl_apply, columnSystemUnitary_symm_single]

/-- Series expansion for the inverse spatial unitary `columnSystemUnitary.symm` on an arbitrary
vector `ξ ∈ Hlp (cornerSubspace (e 0))`. -/
theorem hasSum_columnSystemUnitary_symm (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n)
    (ξ : Hlp (cornerSubspace (e 0 : H →L[ℂ] H))) :
    HasSum (fun n ↦ (v n : H →L[ℂ] H) (ξ n).val)
      ((columnSystemUnitary M e v he_proj he_orth he_sum hv_init hv_fin).symm ξ) := by
  let U := columnSystemUnitary M e v he_proj he_orth he_sum hv_init hv_fin
  have hcont : Continuous U.symm := U.symm.continuous
  have h := (hasSum_lpIncl ξ).map U.symm.toLinearEquiv.toAddMonoidHom hcont
  exact h.congr_fun fun n ↦
    (columnSystemUnitary_symm_lpIncl M e v he_proj he_orth he_sum hv_init hv_fin n (ξ n)).symm

/-- The `n`-th coordinate of `columnSystemUnitary ... x` equals `(star (v n)).1 x` in `e 0 H`. -/
@[simp] theorem columnSystemUnitary_apply_val (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n)
    (x : H) (n : ℕ) :
    ((columnSystemUnitary M e v he_proj he_orth he_sum hv_init hv_fin x n :
      cornerSubspace (e 0 : H →L[ℂ] H)) : H) = (star (v n) : M).val x := by
  let U := columnSystemUnitary M e v he_proj he_orth he_sum hv_init hv_fin
  have hmem : (star (v n) : M).val x ∈ cornerSubspace (e 0 : H →L[ℂ] H) := by
    rw [mem_cornerSubspace_iff]
    exact DFunLike.congr_fun (congrArg Subtype.val (init_mul_star_eq (he_proj 0) (hv_init n))) x
  have hEq : U x n = ⟨(star (v n) : M).val x, hmem⟩ := by
    refine ext_inner_right ℂ fun y ↦ ?_
    calc
      ⟪U x n, y⟫_ℂ = ⟪U x, lpIncl n y⟫_ℂ := (inner_lpIncl_right n y (U x)).symm
      _ = ⟪U.symm (U x), U.symm (lpIncl n y)⟫_ℂ :=
          (U.symm.inner_map_map (U x) (lpIncl n y)).symm
      _ = ⟪x, (v n : H →L[ℂ] H) y.val⟫_ℂ := by
        rw [U.symm_apply_apply, columnSystemUnitary_symm_lpIncl]
      _ = ⟪(star (v n) : M).val x, y.val⟫_ℂ := by
        change ⟪x, (v n : H →L[ℂ] H) y.val⟫_ℂ =
          ⟪(star (v n : H →L[ℂ] H)) x, y.val⟫_ℂ
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪(⟨(star (v n) : M).val x, hmem⟩ :
          cornerSubspace (e 0 : H →L[ℂ] H)), y⟫_ℂ := rfl
  exact congrArg Subtype.val hEq

private lemma lpEntry_conjStarAlgEquiv_columnSystem (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n)
    (T : H →L[ℂ] H) (i j : ℕ) :
    lpEntry ((columnSystemUnitary M e v he_proj he_orth he_sum hv_init
        hv_fin).conjStarAlgEquiv T) i j =
      compressOp (e 0 : H →L[ℂ] H) ((star (v i) : M).val * T * (v j : H →L[ℂ] H)) := by
  ext y
  rw [lpEntry_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    columnSystemUnitary_symm_lpIncl, columnSystemUnitary_apply_val, compressOp_apply]
  have hmem : ((star (v i) : M).val * T * (v j : H →L[ℂ] H)) y.val ∈
      cornerSubspace (e 0 : H →L[ℂ] H) := by
    rw [mem_cornerSubspace_iff]
    have h := congrArg Subtype.val (init_mul_star_eq (he_proj 0) (hv_init i))
    exact DFunLike.congr_fun h (T ((v j : H →L[ℂ] H) y.val))
  exact (congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨((star (v i) : M).val * T * (v j : H →L[ℂ] H)) y.val, hmem⟩ :
        cornerSubspace (e 0 : H →L[ℂ] H)))).symm

/-- Conjugation by `columnSystemUnitary` maps every operator in `M` into
`lpMatrixVNA (cornerVonNeumannAlgebra M ...)`. -/
theorem conjStarAlgEquiv_columnSystemUnitary_mem_lpMatrixVNA
    (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n)
    {T : H →L[ℂ] H} (hT : T ∈ M) :
    (columnSystemUnitary M e v he_proj he_orth he_sum hv_init hv_fin).conjStarAlgEquiv T ∈
      lpMatrixVNA (cornerVonNeumannAlgebra M (e 0).property (isStarProjection_coe
          (he_proj 0))) := by
  rw [mem_lpMatrixVNA_iff]
  intro i j
  rw [lpEntry_conjStarAlgEquiv_columnSystem]
  exact compressOp_mem_cornerVonNeumannAlgebra (e 0).property (isStarProjection_coe (he_proj 0))
    (mul_mem (mul_mem (star (v i)).property hT) (v j).property)

private lemma conjStarAlgEquiv_commutant_eq_ampliation (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n)
    {B : H →L[ℂ] H} (hB : B ∈ M.commutant) :
    (columnSystemUnitary M e v he_proj he_orth he_sum hv_init hv_fin).conjStarAlgEquiv B =
      lp.ampliation ℕ 2 (compressOp (e 0 : H →L[ℂ] H) B) := by
  refine ext_lpEntry fun i j ↦ ?_
  rw [lpEntry_conjStarAlgEquiv_columnSystem, lpEntry_ampliation]
  have hcomm : (star (v i) : M).val * B = B * (star (v i) : M).val :=
    mem_commutant_iff.mp hB (star (v i) : M).val (star (v i)).property
  rw [hcomm, mul_assoc]
  by_cases hij : i = j
  · subst hij
    have hvv : (star (v i) : M).val * (v i : H →L[ℂ] H) = (e 0 : H →L[ℂ] H) :=
      congrArg Subtype.val (hv_init i)
    rw [ite_eq_left rfl, hvv]
    ext y
    simp only [compressOp_apply, mul_apply_eq_comp, mem_cornerSubspace_iff.mp y.property]
  · have hvv : (star (v i) : M).val * (v j : H →L[ℂ] H) = 0 :=
      congrArg Subtype.val (star_mul_eq_zero_of_ne he_proj he_orth hv_init hv_fin hij)
    rw [ite_eq_right hij, hvv, mul_zero]
    ext y
    simp [compressOp_apply]

private lemma compressOp_mem_commutant_corner {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) {B : H →L[ℂ] H} (hB : B ∈ M.commutant) :
    compressOp p B ∈ (cornerVonNeumannAlgebra M hpM hp).commutant := by
  rw [mem_commutant_iff]
  intro A hA
  ext x
  refine Eq.trans (congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (A ((cornerSubspace p).orthogonalProjectionOnto (B x.val)))).symm) ?_
  change ((cornerSubspace p).orthogonalProjectionOnto ((liftCornerOp p A * B) x.val) : H) = _
  rw [mem_commutant_iff.mp hB (liftCornerOp p A) hA]
  exact congrArg (fun y ↦ ((cornerSubspace p).orthogonalProjectionOnto (B (A y : H)) : H))
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x)

/-- Inverse conjugation by `columnSystemUnitary` maps every operator in
`lpMatrixVNA (cornerVonNeumannAlgebra M ...)` back into `M`. -/
theorem conjStarAlgEquiv_columnSystemUnitary_symm_mem
    (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n)
    {S : Hlp (cornerSubspace (e 0 : H →L[ℂ] H)) →L[ℂ]
      Hlp (cornerSubspace (e 0 : H →L[ℂ] H))}
    (hS : S ∈ lpMatrixVNA (cornerVonNeumannAlgebra M (e 0).property
      (isStarProjection_coe (he_proj 0)))) :
    (columnSystemUnitary M e v he_proj he_orth he_sum hv_init hv_fin).conjStarAlgEquiv.symm S ∈
      M := by
  let U := columnSystemUnitary M e v he_proj he_orth he_sum hv_init hv_fin
  suffices U.conjStarAlgEquiv.symm S ∈ M.commutant.commutant by
    rwa [M.commutant_commutant] at this
  rw [mem_commutant_iff]
  intro B hB
  have hdiag_mem : U.conjStarAlgEquiv B ∈
      (lpMatrixVNA (cornerVonNeumannAlgebra M (e 0).property
        (isStarProjection_coe (he_proj 0)))).commutant := by
    rw [commutant_lpMatrixVNA, mem_diagLpVNA_iff]
    exact ⟨compressOp (e 0 : H →L[ℂ] H) B,
      compressOp_mem_commutant_corner (e 0).property (isStarProjection_coe (he_proj 0)) hB,
      conjStarAlgEquiv_commutant_eq_ampliation M e v he_proj he_orth he_sum hv_init hv_fin hB⟩
  have hcomm := mem_commutant_iff.mp hdiag_mem S hS
  have hback := congrArg U.conjStarAlgEquiv.symm hcomm
  simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using hback.symm

/-- Spatial `*`-algebra isomorphism $M \simeq_{\star\mathrm{a}} M_\infty(e_0 M e_0)$ induced by a
countable orthogonal family of projections `e : ℕ → M` summing strongly to `1` and partial
isometries `v : ℕ → M` with initial projection `e 0` and final projections `e n`. -/
noncomputable def columnSystemStarAlgEquiv (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n) :
    M ≃⋆ₐ[ℂ]
      lpMatrixVNA (cornerVonNeumannAlgebra M (e 0).property (isStarProjection_coe
          (he_proj 0))) where
  toFun T := ⟨(columnSystemUnitary M e v he_proj he_orth he_sum hv_init
      hv_fin).conjStarAlgEquiv T.val,
    conjStarAlgEquiv_columnSystemUnitary_mem_lpMatrixVNA
      M e v he_proj he_orth he_sum hv_init hv_fin T.property⟩
  invFun S := ⟨(columnSystemUnitary M e v he_proj he_orth he_sum hv_init
      hv_fin).conjStarAlgEquiv.symm S.val,
    conjStarAlgEquiv_columnSystemUnitary_symm_mem
      M e v he_proj he_orth he_sum hv_init hv_fin S.property⟩
  left_inv T := Subtype.ext (StarAlgEquiv.symm_apply_apply _ T.val)
  right_inv S := Subtype.ext (StarAlgEquiv.apply_symm_apply _ S.val)
  map_mul' S T := Subtype.ext (map_mul _ S.val T.val)
  map_add' S T := Subtype.ext (map_add _ S.val T.val)
  map_smul' c T := Subtype.ext (map_smul _ c T.val)
  map_star' T := Subtype.ext (map_star _ T.val)

/-- Pointwise evaluation of `columnSystemStarAlgEquiv` as unitary conjugation.
(Left untagged so `@[simp] lpEntry_columnSystemStarAlgEquiv_apply` remains in `simp` normal
form.) -/
theorem columnSystemStarAlgEquiv_apply (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n) (T : M) :
    (columnSystemStarAlgEquiv M e v he_proj he_orth he_sum hv_init hv_fin T :
      Hlp (cornerSubspace (e 0 : H →L[ℂ] H)) →L[ℂ]
        Hlp (cornerSubspace (e 0 : H →L[ℂ] H))) =
      (columnSystemUnitary M e v he_proj he_orth he_sum hv_init
        hv_fin).conjStarAlgEquiv T.val := rfl

/-- Pointwise evaluation of `columnSystemStarAlgEquiv.symm` as inverse unitary conjugation. -/
@[simp] theorem columnSystemStarAlgEquiv_symm_apply (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n)
    (S : lpMatrixVNA (cornerVonNeumannAlgebra M (e 0).property (isStarProjection_coe
        (he_proj 0)))) :
    ((columnSystemStarAlgEquiv M e v he_proj he_orth he_sum hv_init hv_fin).symm S :
      H →L[ℂ] H) =
      (columnSystemUnitary M e v he_proj he_orth he_sum hv_init
        hv_fin).conjStarAlgEquiv.symm S.val := rfl

/-- Matrix entries of `columnSystemStarAlgEquiv M e v ... T` are the corner compressions
`compressOp (e 0) ((star (v i)).1 * T.1 * (v j).1)`. -/
@[simp] theorem lpEntry_columnSystemStarAlgEquiv_apply (M : VonNeumannAlgebra H)
    (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n) (T : M) (i j : ℕ) :
    lpEntry (columnSystemStarAlgEquiv M e v he_proj he_orth he_sum hv_init hv_fin T).val i j =
      compressOp (e 0 : H →L[ℂ] H) ((star (v i) : M).val * T.val * (v j : H →L[ℂ] H)) :=
  lpEntry_conjStarAlgEquiv_columnSystem M e v he_proj he_orth he_sum hv_init hv_fin T.val i j

/-- When `v 0 = e 0`, the `(0, 0)` matrix entry of `columnSystemStarAlgEquiv M e v ... T` is
precisely the corner compression `compressOp (e 0) T.1`. -/
theorem lpEntry_columnSystemStarAlgEquiv_zero_zero (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv0 : v 0 = e 0)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n) (T : M) :
    lpEntry (columnSystemStarAlgEquiv M e v he_proj he_orth he_sum hv_init hv_fin T).val 0 0 =
      compressOp (e 0 : H →L[ℂ] H) T.val := by
  rw [lpEntry_columnSystemStarAlgEquiv_apply, hv0, (he_proj 0).isSelfAdjoint.star_eq]
  ext y
  have hT : ((e 0 : H →L[ℂ] H) * T.val * (e 0 : H →L[ℂ] H)) y.val =
      (e 0 : H →L[ℂ] H) (T.val y.val) := by
    simp only [mul_apply_eq_comp, mem_cornerSubspace_iff.mp y.property]
  simp only [compressOp_apply, hT]
  have hproj := starProjection_cornerSubspace_eq (isStarProjection_coe (he_proj 0))
  have hval : ((cornerSubspace (e 0 : H →L[ℂ] H)).orthogonalProjectionOnto
      ((e 0 : H →L[ℂ] H) (T.val y.val)) : H) = (e 0 : H →L[ℂ] H) (T.val y.val) := by
    have hmem : (e 0 : H →L[ℂ] H) (T.val y.val) ∈ cornerSubspace (e 0 : H →L[ℂ] H) := by
      rw [mem_cornerSubspace_iff]
      exact DFunLike.congr_fun (isStarProjection_coe (he_proj 0)).isIdempotentElem.eq (T.val y.val)
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨(e 0 : H →L[ℂ] H) (T.val y.val), hmem⟩ : cornerSubspace (e 0 : H →L[ℂ] H)))
  rw [hval]
  change (e 0 : H →L[ℂ] H) (T.val y.val) =
    (cornerSubspace (e 0 : H →L[ℂ] H)).starProjection (T.val y.val)
  rw [hproj]

/-- Any concrete von Neumann algebra admitting a countable orthogonal family of projections
`e : ℕ → M` summing strongly to `1` and partial isometries `v : ℕ → M` with initial
projection `e 0` and final projections `e n` is `*`-isomorphic to `lpMatrixVNA (e 0 M e 0)`. -/
theorem starAlgEquiv_lpMatrixVNA_corner (M : VonNeumannAlgebra H) (e v : ℕ → M)
    (he_proj : ∀ n, IsStarProjection (e n))
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∀ x : H, HasSum (fun n ↦ (e n : H →L[ℂ] H) x) x)
    (hv_init : ∀ n, star (v n) * v n = e 0)
    (hv_fin : ∀ n, v n * star (v n) = e n) :
    Nonempty (M ≃⋆ₐ[ℂ]
      lpMatrixVNA (cornerVonNeumannAlgebra M (e 0).property (isStarProjection_coe (he_proj 0)))) :=
  ⟨columnSystemStarAlgEquiv M e v he_proj he_orth he_sum hv_init hv_fin⟩

end SpatialDecomposition

section NonVacuity

/-- Concrete `[Nontrivial]` non-vacuity application on `H = Hlp ℂ` with `M = ⊤`: the standard
coordinate projections `lpMatrixUnit n n` and matrix units `lpMatrixUnit n 0` satisfy all
hypotheses of `starAlgEquiv_lpMatrixVNA_corner`, yielding
`⊤ ≃⋆ₐ[ℂ] lpMatrixVNA (cornerVonNeumannAlgebra ⊤ ...)`. -/
theorem starAlgEquiv_lpMatrixVNA_corner_top_hlp :
    let e : ℕ → (⊤ : VonNeumannAlgebra (Hlp ℂ)) :=
      fun n ↦ ⟨lpMatrixUnit n n, VonNeumannAlgebra.mem_top⟩
    have he_proj : ∀ n, IsStarProjection (e n) := fun n ↦
      ⟨Subtype.ext (by simp [e, lpMatrixUnit_mul]), Subtype.ext (by simp [e])⟩
    Nonempty ((⊤ : VonNeumannAlgebra (Hlp ℂ)) ≃⋆ₐ[ℂ]
      lpMatrixVNA (cornerVonNeumannAlgebra (⊤ : VonNeumannAlgebra (Hlp ℂ))
        (e 0).property (isStarProjection_coe (he_proj 0)))) := by
  let e : ℕ → (⊤ : VonNeumannAlgebra (Hlp ℂ)) :=
    fun n ↦ ⟨lpMatrixUnit n n, VonNeumannAlgebra.mem_top⟩
  let v : ℕ → (⊤ : VonNeumannAlgebra (Hlp ℂ)) :=
    fun n ↦ ⟨lpMatrixUnit n 0, VonNeumannAlgebra.mem_top⟩
  have he_proj : ∀ n, IsStarProjection (e n) := fun n ↦
    ⟨Subtype.ext (by simp [e, lpMatrixUnit_mul]), Subtype.ext (by simp [e])⟩
  refine starAlgEquiv_lpMatrixVNA_corner (⊤ : VonNeumannAlgebra (Hlp ℂ)) e v he_proj
    (fun i j hij ↦ Subtype.ext (by simp [e, lpMatrixUnit_mul, hij]))
    (fun ξ ↦ by simpa only [e, lpMatrixUnit_apply] using hasSum_lpIncl ξ)
    (fun n ↦ Subtype.ext (by simp [e, v, lpMatrixUnit_mul]))
    (fun n ↦ Subtype.ext (by simp [e, v, lpMatrixUnit_mul]))

end NonVacuity

end VonNeumannAlgebra
