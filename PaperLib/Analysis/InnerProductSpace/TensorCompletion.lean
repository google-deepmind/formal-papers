module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Completeness of Inner-Product Tensor Products with One Finite-Dimensional Factor

Isometric identification of `EuclideanSpace 𝕜 ι ⊗[𝕜] F` and `E ⊗[𝕜] F` (for a finite orthonormal
basis of `E`) with the Hilbert `L²` direct sum `PiLp 2 (fun _ : ι ↦ F)`, completeness of
`E ⊗[𝕜] F` whenever one factor is finite-dimensional and the other is a Hilbert space, an
infinite-dimensional completeness witness on `EuclideanSpace ℝ (Fin 8) ⊗[ℝ] ℓ²(ℕ, ℝ)`, and a
sharpness counterexample showing `ℓ²(ℕ, ℝ) ⊗[ℝ] ℓ²(ℕ, ℝ)` is incomplete.

## Main declarations

* `TensorProduct.piLpTensorEquiv`: linear isometric equivalence
  `EuclideanSpace 𝕜 ι ⊗[𝕜] F ≃ₗᵢ[𝕜] PiLp 2 (fun _ : ι ↦ F)`, with
  `TensorProduct.piLpTensorEquiv_def`, `TensorProduct.piLpTensorEquiv_tmul`,
  `TensorProduct.piLpTensorEquiv_apply_ofLp`, `TensorProduct.piLpTensorEquiv_symm_apply`,
  `TensorProduct.piLpTensorEquiv_symm_single`, and `TensorProduct.inner_piLpTensorEquiv`.
* `TensorProduct.linearIsometryEquivPiLpOfBasis`: linear isometric equivalence
  `E ⊗[𝕜] F ≃ₗᵢ[𝕜] PiLp 2 (fun _ : ι ↦ F)` induced by `b : OrthonormalBasis ι 𝕜 E`, with
  `TensorProduct.linearIsometryEquivPiLpOfBasis_def`,
  `TensorProduct.linearIsometryEquivPiLpOfBasis_tmul`,
  `TensorProduct.linearIsometryEquivPiLpOfBasis_tmul_basis`,
  `TensorProduct.linearIsometryEquivPiLpOfBasis_symm_apply`,
  `TensorProduct.linearIsometryEquivPiLpOfBasis_symm_single`, and
  `TensorProduct.inner_linearIsometryEquivPiLpOfBasis`.
* `TensorProduct.completeSpace_of_finiteDimensional_left`,
  `TensorProduct.completeSpace_of_finiteDimensional_right`: completeness of `E ⊗[𝕜] F` when
  one factor is finite-dimensional and the other is complete.
* `TensorProduct.completeSpace_euclideanFinEight_tensor_l2`: positive infinite-dimensional
  completeness witness `CompleteSpace (EuclideanSpace ℝ (Fin 8) ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)`.
* `TensorProduct.not_completeSpace_lp_tensorProduct`: hypothesis-sharpness counterexample
  `¬ CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2 ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)`.

## References

* Qinghai Huo, Guangbin Ren, *Structure of octonionic Hilbert spaces with applications in the
  Parseval equality and Cayley-Dickson algebras*, arXiv:2112.13493 (2021) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace TensorProduct Topology

namespace TensorProduct

section PiLpEquiv

/-- Canonical linear isometric equivalence between `EuclideanSpace 𝕜 ι ⊗[𝕜] F` and the `L²`
direct sum `PiLp 2 (fun _ : ι ↦ F)`, sending `x ⊗ₜ[𝕜] y` to `WithLp.toLp 2 (fun i ↦ x i • y)`. -/
def piLpTensorEquiv (𝕜 ι F : Type*) [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] :
    EuclideanSpace 𝕜 ι ⊗[𝕜] F ≃ₗᵢ[𝕜] PiLp 2 (fun _ : ι ↦ F) :=
  let fwd : EuclideanSpace 𝕜 ι ⊗[𝕜] F →ₗ[𝕜] PiLp 2 (fun _ : ι ↦ F) :=
    TensorProduct.lift
      { toFun := fun x ↦
          { toFun := fun y ↦ WithLp.toLp 2 (fun i ↦ x i • y)
            map_add' := fun y₁ y₂ ↦ by
              ext i
              simp only [PiLp.add_apply, smul_add]
            map_smul' := fun c y ↦ by
              ext i
              exact smul_comm (x i) c y }
        map_add' := fun x₁ x₂ ↦ by
          ext y i
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PiLp.add_apply,
            WithLp.ofLp_toLp, add_smul]
        map_smul' := fun c x ↦ by
          ext y i
          simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, WithLp.ofLp_toLp,
            RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, mul_smul] }
  let inv : PiLp 2 (fun _ : ι ↦ F) →ₗ[𝕜] EuclideanSpace 𝕜 ι ⊗[𝕜] F := by
    classical
    exact
      { toFun := fun g ↦ ∑ i : ι, (EuclideanSpace.single i (1 : 𝕜)) ⊗ₜ[𝕜] (g i)
        map_add' := fun g₁ g₂ ↦ by
          simp only [PiLp.add_apply, tmul_add, Finset.sum_add_distrib]
        map_smul' := fun c g ↦ by
          simp only [PiLp.smul_apply, tmul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hinner : ∀ a b : EuclideanSpace 𝕜 ι ⊗[𝕜] F, ⟪fwd a, fwd b⟫_𝕜 = ⟪a, b⟫_𝕜 := by
    intro a b
    induction a with
    | tmul x₁ y₁ =>
      induction b with
      | tmul x₂ y₂ =>
        simp only [fwd, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.inner_apply, inner_smul_left, inner_smul_right,
          TensorProduct.inner_tmul, RCLike.inner_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      | add b₁ b₂ hb₁ hb₂ =>
        simp only [map_add, inner_add_right, hb₁, hb₂]
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [map_add, inner_add_left, ha₁, ha₂]
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap fwd inv
        (by
          classical
          ext g i
          simp [inv, fwd])
        (by
          classical
          apply TensorProduct.ext'
          intro x y
          simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, inv,
            TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
          have hsum : (∑ i : ι, x i • EuclideanSpace.single i (1 : 𝕜)) = x := by
            ext j
            simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.ofLp_single,
              smul_eq_mul]
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij
              simp [hij.symm]
            · intro hj
              exact absurd (Finset.mem_univ j) hj
          calc
            ∑ i : ι, EuclideanSpace.single i (1 : 𝕜) ⊗ₜ[𝕜] (x i • y)
              = ∑ i : ι, (x i • EuclideanSpace.single i (1 : 𝕜)) ⊗ₜ[𝕜] y := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [tmul_smul, smul_tmul']
            _ = (∑ i : ι, x i • EuclideanSpace.single i (1 : 𝕜)) ⊗ₜ[𝕜] y :=
                  (TensorProduct.sum_tmul _ _ _).symm
            _ = x ⊗ₜ[𝕜] y := by rw [hsum])
    norm_map' := fun a ↦ by
      simp only [@norm_eq_sqrt_re_inner 𝕜, LinearEquiv.coe_ofLinearMap, hinner] }

/-- Explicit coordinatewise formula for `TensorProduct.piLpTensorEquiv`. -/
theorem piLpTensorEquiv_def {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (a : EuclideanSpace 𝕜 ι ⊗[𝕜] F) :
    piLpTensorEquiv 𝕜 ι F a =
      WithLp.toLp 2 (fun i ↦ TensorProduct.lid 𝕜 F ((EuclideanSpace.projₗ i).rTensor F a)) := by
  induction a with
  | tmul x y =>
    ext i
    simp [piLpTensorEquiv]
  | add a₁ a₂ ha₁ ha₂ =>
    ext i
    simp [map_add, ha₁, ha₂]

/-- Action of `TensorProduct.piLpTensorEquiv` on elementary tensors. -/
@[simp, grind =]
theorem piLpTensorEquiv_tmul {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (x : EuclideanSpace 𝕜 ι) (y : F) :
    piLpTensorEquiv 𝕜 ι F (x ⊗ₜ[𝕜] y) = WithLp.toLp 2 (fun i ↦ x i • y) := by rfl

/-- Coordinate evaluation of `TensorProduct.piLpTensorEquiv` on an arbitrary tensor. -/
@[simp, grind =]
theorem piLpTensorEquiv_apply_ofLp {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (a : EuclideanSpace 𝕜 ι ⊗[𝕜] F) (i : ι) :
    piLpTensorEquiv 𝕜 ι F a i =
      TensorProduct.lid 𝕜 F ((EuclideanSpace.projₗ i).rTensor F a) := by
  rw [piLpTensorEquiv_def, WithLp.ofLp_toLp]

/-- Explicit inverse formula for `TensorProduct.piLpTensorEquiv`. -/
@[simp, grind =]
theorem piLpTensorEquiv_symm_apply {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [DecidableEq ι]
    (g : PiLp 2 (fun _ : ι ↦ F)) :
    (piLpTensorEquiv 𝕜 ι F).symm g =
      ∑ i : ι, (EuclideanSpace.single i (1 : 𝕜)) ⊗ₜ[𝕜] (g i) := by
  rw [LinearIsometryEquiv.symm_apply_eq, map_sum]
  ext j
  simp [WithLp.ofLp_sum]

/-- Inverse of `TensorProduct.piLpTensorEquiv` on a single-coordinate `PiLp.single` vector. -/
theorem piLpTensorEquiv_symm_single {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [DecidableEq ι]
    (i : ι) (v : F) :
    (piLpTensorEquiv 𝕜 ι F).symm (PiLp.single 2 i v) =
      EuclideanSpace.single i (1 : 𝕜) ⊗ₜ[𝕜] v := by
  rw [piLpTensorEquiv_symm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `TensorProduct.piLpTensorEquiv` preserves inner products. -/
theorem inner_piLpTensorEquiv {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (a b : EuclideanSpace 𝕜 ι ⊗[𝕜] F) :
    ⟪piLpTensorEquiv 𝕜 ι F a, piLpTensorEquiv 𝕜 ι F b⟫_𝕜 = ⟪a, b⟫_𝕜 :=
  (piLpTensorEquiv 𝕜 ι F).inner_map_map a b

/-- Canonical linear isometric equivalence `E ⊗[𝕜] F ≃ₗᵢ[𝕜] PiLp 2 (fun _ : ι ↦ F)` induced by a
finite orthonormal basis `b : OrthonormalBasis ι 𝕜 E`. -/
def linearIsometryEquivPiLpOfBasis {𝕜 ι E F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (b : OrthonormalBasis ι 𝕜 E) :
    E ⊗[𝕜] F ≃ₗᵢ[𝕜] PiLp 2 (fun _ : ι ↦ F) :=
  (TensorProduct.congrIsometry b.repr (LinearIsometryEquiv.refl 𝕜 F)).trans
    (piLpTensorEquiv 𝕜 ι F)

/-- Definitional unfolding of `TensorProduct.linearIsometryEquivPiLpOfBasis`. -/
theorem linearIsometryEquivPiLpOfBasis_def {𝕜 ι E F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (b : OrthonormalBasis ι 𝕜 E) :
    linearIsometryEquivPiLpOfBasis (F := F) b =
      (TensorProduct.congrIsometry b.repr (LinearIsometryEquiv.refl 𝕜 F)).trans
        (piLpTensorEquiv 𝕜 ι F) := by rfl

/-- Action of `TensorProduct.linearIsometryEquivPiLpOfBasis` on an elementary tensor. -/
theorem linearIsometryEquivPiLpOfBasis_tmul {𝕜 ι E F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (b : OrthonormalBasis ι 𝕜 E) (x : E) (v : F) :
    linearIsometryEquivPiLpOfBasis b (x ⊗ₜ[𝕜] v) =
      WithLp.toLp 2 (fun i ↦ b.repr x i • v) := by
  simp [linearIsometryEquivPiLpOfBasis]

/-- Action of `TensorProduct.linearIsometryEquivPiLpOfBasis` on a basis elementary tensor
`b i ⊗ₜ[𝕜] v`. -/
@[simp, grind =]
theorem linearIsometryEquivPiLpOfBasis_tmul_basis {𝕜 ι E F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 E) (i : ι) (v : F) :
    linearIsometryEquivPiLpOfBasis b (b i ⊗ₜ[𝕜] v) = PiLp.single 2 i v := by
  rw [linearIsometryEquivPiLpOfBasis_tmul]
  ext j
  simp [b.repr_self i, PiLp.single_apply]

/-- Explicit inverse formula for `TensorProduct.linearIsometryEquivPiLpOfBasis`. -/
@[simp, grind =]
theorem linearIsometryEquivPiLpOfBasis_symm_apply {𝕜 ι E F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (b : OrthonormalBasis ι 𝕜 E) (g : PiLp 2 (fun _ : ι ↦ F)) :
    (linearIsometryEquivPiLpOfBasis b).symm g = ∑ i : ι, b i ⊗ₜ[𝕜] g i := by
  classical
  rw [LinearIsometryEquiv.symm_apply_eq, map_sum]
  ext j
  simp only [linearIsometryEquivPiLpOfBasis_tmul_basis, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Inverse of `TensorProduct.linearIsometryEquivPiLpOfBasis` on a single-coordinate `PiLp.single`
vector. -/
theorem linearIsometryEquivPiLpOfBasis_symm_single {𝕜 ι E F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 E) (i : ι) (v : F) :
    (linearIsometryEquivPiLpOfBasis b).symm (PiLp.single 2 i v) = b i ⊗ₜ[𝕜] v := by
  rw [linearIsometryEquivPiLpOfBasis_symm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `TensorProduct.linearIsometryEquivPiLpOfBasis` preserves inner products. -/
theorem inner_linearIsometryEquivPiLpOfBasis {𝕜 ι E F : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (b : OrthonormalBasis ι 𝕜 E) (a c : E ⊗[𝕜] F) :
    ⟪linearIsometryEquivPiLpOfBasis b a, linearIsometryEquivPiLpOfBasis b c⟫_𝕜 = ⟪a, c⟫_𝕜 :=
  (linearIsometryEquivPiLpOfBasis b).inner_map_map a c

end PiLpEquiv

section Completeness

/-- The algebraic tensor product `E ⊗[𝕜] F` of a finite-dimensional inner product space `E` and
a Hilbert space `F` is complete. -/
theorem completeSpace_of_finiteDimensional_left
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] :
    CompleteSpace (E ⊗[𝕜] F) :=
  (linearIsometryEquivPiLpOfBasis (F := F) (stdOrthonormalBasis 𝕜 E)).toIsometryEquiv.completeSpace

/-- The algebraic tensor product `E ⊗[𝕜] F` of a Hilbert space `E` and a finite-dimensional
inner product space `F` is complete. -/
theorem completeSpace_of_finiteDimensional_right
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] :
    CompleteSpace (E ⊗[𝕜] F) :=
  (TensorProduct.commIsometry 𝕜 E F).toIsometryEquiv.completeSpace_iff.mpr
    (completeSpace_of_finiteDimensional_left (𝕜 := 𝕜) (E := F) (F := E))

end Completeness

section Witnesses

/-- Positive infinite-dimensional Hilbert witness: `EuclideanSpace ℝ (Fin 8) ⊗[ℝ] ℓ²(ℕ, ℝ)` is
complete. -/
theorem completeSpace_euclideanFinEight_tensor_l2 :
    CompleteSpace (EuclideanSpace ℝ (Fin 8) ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
  completeSpace_of_finiteDimensional_left

/-- Hypothesis-sharpness counterexample: the algebraic tensor product `ℓ²(ℕ, ℝ) ⊗[ℝ] ℓ²(ℕ, ℝ)`
of two infinite-dimensional Hilbert spaces is not complete. -/
theorem not_completeSpace_lp_tensorProduct :
    ¬ CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2 ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hcomp
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k (1 : ℝ)
  have he_inner : ∀ j k : ℕ, ⟪e j, e k⟫_ℝ = if j = k then 1 else 0 := by
    intro j k
    simp only [e, lp.inner_single_left, lp.single_apply, Pi.single_apply,
      RCLike.inner_apply, map_one, mul_one]
  have he_norm : ∀ k : ℕ, ‖e k‖ = 1 := fun k ↦ by
    simp [e, lp.norm_single]
  let f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun k ↦ ((1 / 2 : ℝ) ^ k) • (e k ⊗ₜ[ℝ] e k)
  let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun N ↦ ∑ k ∈ Finset.range N, f k
  have hcauchy : CauchySeq x := by
    refine cauchySeq_range_of_norm_bounded (g := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) ?_ ?_
    · exact summable_geometric_two.hasSum.tendsto_sum_nat.cauchySeq
    · intro k
      simp [f, norm_smul, TensorProduct.norm_tmul, he_norm k]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨m, u, v, hzv⟩ := TensorProduct.exists_sum_tmul_eq z
  let Φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun c r ↦ ∑ k : Fin (m + 1), c k * ⟪e k, u r⟫_ℝ
      map_add' := fun c₁ c₂ ↦ by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by ext r; simp [mul_assoc, Finset.mul_sum] }
  have hlt : Module.finrank ℝ (Fin m → ℝ) < Module.finrank ℝ (Fin (m + 1) → ℝ) := by
    simp
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ k : Fin (m + 1), c k • e k
  have hwu : ∀ r : Fin m, ⟪w, u r⟫_ℝ = 0 := by
    intro r
    have hr := congr_fun (LinearMap.mem_ker.mp hc_ker) r
    simpa [w, Φ, sum_inner, inner_smul_left] using hr
  have hwz : ∀ k : Fin (m + 1), ⟪w ⊗ₜ[ℝ] e k, z⟫_ℝ = 0 := by
    intro k
    rw [hzv, inner_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [TensorProduct.inner_tmul, hwu r]
  have hwe : ∀ k : Fin (m + 1), ⟪w, e k⟫_ℝ = c k := by
    intro k
    simp [w, sum_inner, inner_smul_left, he_inner, Fin.val_inj]
  have hlim_zero : ∀ k : Fin (m + 1), (1 / 2 : ℝ) ^ (k : ℕ) * c k = 0 := by
    intro k
    have hcont : Filter.Tendsto (fun N ↦ ⟪w ⊗ₜ[ℝ] e k, x N⟫_ℝ) Filter.atTop
        (𝓝 ⟪w ⊗ₜ[ℝ] e k, z⟫_ℝ) :=
      (innerSL ℝ (w ⊗ₜ[ℝ] e k)).continuous.continuousAt.tendsto.comp hz
    rw [hwz k] at hcont
    have hev : ∀ᶠ N in Filter.atTop,
        ⟪w ⊗ₜ[ℝ] e k, x N⟫_ℝ = (1 / 2 : ℝ) ^ (k : ℕ) * c k := by
      refine Filter.eventually_atTop.mpr ⟨m + 1, fun N hN ↦ ?_⟩
      have hkN : (k : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le k.isLt hN)
      simp only [x, f, inner_sum, inner_smul_right, TensorProduct.inner_tmul, he_inner]
      rw [Finset.sum_eq_single (k : ℕ)]
      · simp [hwe k]
      · intro j _ hjk
        have hkjne : (k : ℕ) ≠ j := hjk.symm
        simp [hkjne]
      · intro hkmem
        exact absurd hkN hkmem
    have hconst : Filter.Tendsto (fun N ↦ ⟪w ⊗ₜ[ℝ] e k, x N⟫_ℝ) Filter.atTop
        (𝓝 ((1 / 2 : ℝ) ^ (k : ℕ) * c k)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique hconst hcont
  apply hc_ne
  ext k
  have hpow : (1 / 2 : ℝ) ^ (k : ℕ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp (hlim_zero k)).resolve_left hpow

end Witnesses

end TensorProduct

end
