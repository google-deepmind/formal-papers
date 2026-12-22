module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Completed Tensor Products of Bessel Families, Hilbert Frames, and Riesz Sequences

Over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`) and arbitrary index types `ι₁, ι₂` without
countability, decidability, or finite-dimensionality assumptions, this module develops completed
Hilbert tensor products of Hilbert bases, Bessel families, Hilbert frames, tight and Parseval
frames, Riesz sequences, and Riesz bases, together with Bourouihiya's converse theorems and
explicit finite- and infinite-dimensional non-vacuity and sharpness witnesses.

## Main declarations

- Tensor Hilbert bases & canonical `ℓ²` unitary (`HilbertBasis`, `HilbertTensor`):
  `HilbertBasis.tmul`, `HilbertBasis.tmul_apply`, `HilbertBasis.tmul_repr_tmul`,
  `HilbertTensor.dense_span_tmul_of_dense`, `HilbertTensor.lpTwoEquiv`,
  `HilbertTensor.lpTwoEquiv_tmul`, `HilbertTensor.lpTwoEquiv_symm_single`,
  `HilbertTensor.eq_lpTwoEquiv_of_tmul`, `HilbertTensor.subsingleton_of_subsingleton_left`,
  `HilbertTensor.subsingleton_of_subsingleton_right`.
- Tensor Bessel families & operator factorizations (`InnerProductSpace`):
  `IsBesselFamily.tmul`, `IsBesselFamily.analysisCLM_tmul`, `IsBesselFamily.synthesisCLM_tmul`,
  `IsBesselFamily.frameCLM_tmul`, `IsBesselFamily.of_tmul_left`, `IsBesselFamily.of_tmul_right`,
  `exists_isBesselFamily_tmul_iff`.
- Tensor Hilbert frames & Bourouihiya's converse (`InnerProductSpace`):
  `IsHilbertFrame.tmul`, `IsHilbertFrame.frameEquiv_symm_tmul`, `IsHilbertFrame.dualFamily_tmul`,
  `IsTightFrame.tmul`, `IsParsevalFrame.tmul`, `IsHilbertFrame.of_tmul_left`,
  `IsHilbertFrame.of_tmul_right`, `IsHilbertFrame.exists_of_tmul_left`,
  `IsHilbertFrame.exists_of_tmul_right`, `IsTightFrame.exists_of_tmul_left`,
  `IsTightFrame.exists_of_tmul_right`, `exists_isHilbertFrame_tmul_iff`,
  `exists_isTightFrame_tmul_iff`.
- Tensor Riesz sequences & Riesz bases (`InnerProductSpace`):
  `IsRieszSequence.tmul`, `IsRieszSequence.of_tmul_left`, `IsRieszSequence.of_tmul_right`,
  `exists_isRieszSequence_tmul_iff_of_exists_ne_zero`, `exists_isRieszSequence_tmul_iff`,
  `IsRieszBasis.tmul`, `IsRieszBasis.exists_of_tmul_left`, `IsRieszBasis.exists_of_tmul_right`,
  `exists_isRieszBasis_tmul_iff`.
- Non-vacuity & hypothesis-sharpness witnesses (`InnerProductSpace`):
  `mercedesBenzTensorFrame`, `isTightFrame_mercedesBenzTensorFrame`,
  `not_isParsevalFrame_mercedesBenzTensorFrame`, `not_isRieszSequence_mercedesBenzTensorFrame`,
  `isParsevalFrame_tmul_zero_bot_and_not_exists_isHilbertFrame`,
  `exists_redundant_hilbertFrame_tmul_lp_nat`.

## References

* Nabin Kumar Sahu, Vishesh Kumar, *Dynamical Representation of Frames in Tensor Product of
  Hardy Spaces*, arXiv:2308.11330 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap UniformSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

/-! ### Dense pure-tensor spans, trivial-factor collapse, and tensor `HilbertBasis` -/

namespace HilbertTensor

section SpanAndSubsingleton

variable {𝕜 H₁ H₂ ι₁ ι₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- If `u : ι₁ → H₁` and `v : ι₂ → H₂` have dense `𝕜`-linear spans, then the `𝕜`-linear span of
`p ↦ tmul 𝕜 (u p.1) (v p.2)` is norm-dense in `HilbertTensor 𝕜 H₁ H₂`. -/
theorem dense_span_tmul_of_dense {u : ι₁ → H₁} {v : ι₂ → H₂}
    (hu : Dense (Submodule.span 𝕜 (Set.range u) : Set H₁))
    (hv : Dense (Submodule.span 𝕜 (Set.range v) : Set H₂)) :
    Dense (Submodule.span 𝕜
      (Set.range fun p : ι₁ × ι₂ ↦ tmul 𝕜 (u p.1) (v p.2)) : Set (HilbertTensor 𝕜 H₁ H₂)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top] at hu hv ⊢
  set K : Submodule 𝕜 (HilbertTensor 𝕜 H₁ H₂) :=
    (Submodule.span 𝕜 (Set.range fun p : ι₁ × ι₂ ↦ tmul 𝕜 (u p.1) (v p.2))).topologicalClosure
  have hmem₁ : ∀ (i : ι₁) (y : H₂), tmul 𝕜 (u i) y ∈ K := fun i y ↦ by
    let K₂ : Submodule 𝕜 H₂ := K.comap (tmulRight 𝕜 (u i)).toLinearMap
    have hclosed₂ : IsClosed (K₂ : Set H₂) :=
      (Submodule.isClosed_topologicalClosure _).preimage (tmulRight 𝕜 (u i)).continuous
    have hle₂ : Submodule.span 𝕜 (Set.range v) ≤ K₂ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, tmulRight_apply]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    have htop₂ : K₂ = ⊤ :=
      top_unique (hv ▸ (Submodule.span 𝕜 (Set.range v)).topologicalClosure_minimal hle₂ hclosed₂)
    simpa [tmulRight_apply] using Submodule.mem_comap.mp (htop₂.symm ▸ Submodule.mem_top : y ∈ K₂)
  have hmem₂ : ∀ (x : H₁) (y : H₂), tmul 𝕜 x y ∈ K := fun x y ↦ by
    let K₁ : Submodule 𝕜 H₁ := K.comap (tmulLeft 𝕜 y).toLinearMap
    have hclosed₁ : IsClosed (K₁ : Set H₁) :=
      (Submodule.isClosed_topologicalClosure _).preimage (tmulLeft 𝕜 y).continuous
    have hle₁ : Submodule.span 𝕜 (Set.range u) ≤ K₁ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, tmulLeft_apply]
      exact hmem₁ i y
    have htop₁ : K₁ = ⊤ :=
      top_unique (hu ▸ (Submodule.span 𝕜 (Set.range u)).topologicalClosure_minimal hle₁ hclosed₁)
    simpa [tmulLeft_apply] using Submodule.mem_comap.mp (htop₁.symm ▸ Submodule.mem_top : x ∈ K₁)
  have hspan : Submodule.span 𝕜 {z | ∃ (x : H₁) (y : H₂), tmul 𝕜 x y = z} ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    exact hmem₂ x y
  have hclos := (Submodule.span 𝕜
    {z | ∃ (x : H₁) (y : H₂), tmul 𝕜 x y = z}).topologicalClosure_minimal
      hspan (Submodule.isClosed_topologicalClosure _)
  rw [topologicalClosure_span_tmul] at hclos
  exact top_unique hclos

/-- If `H₁` is a `Subsingleton`, then `HilbertTensor 𝕜 H₁ H₂` is a `Subsingleton`. -/
theorem subsingleton_of_subsingleton_left [Subsingleton H₁] :
    Subsingleton (HilbertTensor 𝕜 H₁ H₂) := by
  have hid : ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 H₁ H₂) = 0 :=
    hom_ext fun x y ↦ by rw [Subsingleton.elim x 0]; simp
  exact ⟨fun a b ↦ by
    calc a = ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 H₁ H₂) a := rfl
      _ = 0 := by rw [hid]; rfl
      _ = ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 H₁ H₂) b := by rw [hid]; rfl
      _ = b := rfl⟩

/-- If `H₂` is a `Subsingleton`, then `HilbertTensor 𝕜 H₁ H₂` is a `Subsingleton`. -/
theorem subsingleton_of_subsingleton_right [Subsingleton H₂] :
    Subsingleton (HilbertTensor 𝕜 H₁ H₂) := by
  have hid : ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 H₁ H₂) = 0 :=
    hom_ext fun x y ↦ by rw [Subsingleton.elim y 0]; simp
  exact ⟨fun a b ↦ by
    calc a = ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 H₁ H₂) a := rfl
      _ = 0 := by rw [hid]; rfl
      _ = ContinuousLinearMap.id 𝕜 (HilbertTensor 𝕜 H₁ H₂) b := by rw [hid]; rfl
      _ = b := rfl⟩

end SpanAndSubsingleton

end HilbertTensor

namespace HilbertBasis

section Tensor

variable {𝕜 H₁ H₂ ι₁ ι₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

private lemma orthonormal_tmul (b₁ : HilbertBasis ι₁ 𝕜 H₁) (b₂ : HilbertBasis ι₂ 𝕜 H₂) :
    Orthonormal 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (b₁ p.1) (b₂ p.2)) := by
  refine ⟨fun p ↦ by simp [b₁.orthonormal.1 p.1, b₂.orthonormal.1 p.2], fun p q hpq ↦ ?_⟩
  dsimp only
  rw [HilbertTensor.inner_tmul]
  rcases not_and_or.mp (mt Prod.ext_iff.mpr hpq) with h1 | h2
  · simp [b₁.orthonormal.2 h1]
  · simp [b₂.orthonormal.2 h2]

private lemma orthogonal_span_tmul_eq_bot (b₁ : HilbertBasis ι₁ 𝕜 H₁)
    (b₂ : HilbertBasis ι₂ 𝕜 H₂) :
    (Submodule.span 𝕜
      (Set.range fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (b₁ p.1) (b₂ p.2)))ᗮ = ⊥ := by
  have hdense := HilbertTensor.dense_span_tmul_of_dense
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b₁.dense_span)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b₂.dense_span)
  rwa [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    at hdense

/-- Completed tensor product `b₁.tmul b₂` of two Hilbert bases `b₁ : HilbertBasis ι₁ 𝕜 H₁` and
`b₂ : HilbertBasis ι₂ 𝕜 H₂`, forming a `HilbertBasis (ι₁ × ι₂) 𝕜 (HilbertTensor 𝕜 H₁ H₂)`. -/
def tmul (b₁ : HilbertBasis ι₁ 𝕜 H₁) (b₂ : HilbertBasis ι₂ 𝕜 H₂) :
    HilbertBasis (ι₁ × ι₂) 𝕜 (HilbertTensor 𝕜 H₁ H₂) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_tmul b₁ b₂) (orthogonal_span_tmul_eq_bot b₁ b₂)

@[simp, grind =] theorem tmul_apply (b₁ : HilbertBasis ι₁ 𝕜 H₁) (b₂ : HilbertBasis ι₂ 𝕜 H₂)
    (p : ι₁ × ι₂) : b₁.tmul b₂ p = HilbertTensor.tmul 𝕜 (b₁ p.1) (b₂ p.2) := by
  rw [tmul, HilbertBasis.coe_mkOfOrthogonalEqBot]

@[simp, grind =] theorem tmul_repr_tmul (b₁ : HilbertBasis ι₁ 𝕜 H₁) (b₂ : HilbertBasis ι₂ 𝕜 H₂)
    (x : H₁) (y : H₂) (p : ι₁ × ι₂) :
    (b₁.tmul b₂).repr (HilbertTensor.tmul 𝕜 x y) p = b₁.repr x p.1 * b₂.repr y p.2 := by
  rw [(b₁.tmul b₂).repr_apply_apply, tmul_apply, HilbertTensor.inner_tmul,
    ← b₁.repr_apply_apply, ← b₂.repr_apply_apply]

end Tensor

end HilbertBasis

namespace HilbertTensor

section LpTwoEquiv

variable {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜]

/-- Canonical unitary equivalence identifying the completed Hilbert tensor product
`HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2)` with
`lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2`. -/
def lpTwoEquiv :
    HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2) ≃ₗᵢ[𝕜]
      lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2 :=
  ((HilbertBasis.ofRepr (.refl 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2))).tmul
    (HilbertBasis.ofRepr (.refl 𝕜 (lp (fun _ : ι₂ ↦ 𝕜) 2)))).repr

/-- Definitional equation for `HilbertTensor.lpTwoEquiv`. -/
theorem lpTwoEquiv_def :
    (lpTwoEquiv (𝕜 := 𝕜) (ι₁ := ι₁) (ι₂ := ι₂)) =
      ((HilbertBasis.ofRepr (.refl 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2))).tmul
        (HilbertBasis.ofRepr (.refl 𝕜 (lp (fun _ : ι₂ ↦ 𝕜) 2)))).repr := by rfl

@[simp, grind =] theorem lpTwoEquiv_tmul (c : lp (fun _ : ι₁ ↦ 𝕜) 2)
    (d : lp (fun _ : ι₂ ↦ 𝕜) 2) (p : ι₁ × ι₂) :
    lpTwoEquiv (tmul 𝕜 c d) p = c p.1 * d p.2 := by
  rw [lpTwoEquiv_def, HilbertBasis.tmul_repr_tmul]; rfl

@[simp, grind =] theorem lpTwoEquiv_symm_single [DecidableEq ι₁] [DecidableEq ι₂]
    (p : ι₁ × ι₂) (a : 𝕜) :
    lpTwoEquiv.symm (lp.single 2 p a) =
      a • tmul 𝕜 (lp.single 2 p.1 (1 : 𝕜)) (lp.single 2 p.2 (1 : 𝕜)) := by
  let b₁ : HilbertBasis ι₁ 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) :=
    HilbertBasis.ofRepr (.refl 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2))
  let b₂ : HilbertBasis ι₂ 𝕜 (lp (fun _ : ι₂ ↦ 𝕜) 2) :=
    HilbertBasis.ofRepr (.refl 𝕜 (lp (fun _ : ι₂ ↦ 𝕜) 2))
  have ha : lp.single (E := fun _ : ι₁ × ι₂ ↦ 𝕜) 2 p a =
      a • lp.single (E := fun _ : ι₁ × ι₂ ↦ 𝕜) 2 p (1 : 𝕜) := by
    simpa using (lp.single_smul (E := fun _ : ι₁ × ι₂ ↦ 𝕜) 2 p a (1 : 𝕜))
  have hb₁ : b₁ p.1 = lp.single 2 p.1 (1 : 𝕜) := (b₁.repr_symm_single p.1).symm
  have hb₂ : b₂ p.2 = lp.single 2 p.2 (1 : 𝕜) := (b₂.repr_symm_single p.2).symm
  rw [ha, map_smul, lpTwoEquiv_def, HilbertBasis.repr_symm_single, HilbertBasis.tmul_apply]
  change a • tmul 𝕜 (b₁ p.1) (b₂ p.2) = _
  rw [hb₁, hb₂]

/-- Uniqueness of `HilbertTensor.lpTwoEquiv`: any linear isometric equivalence acting on pure
tensors by `(c, d) ↦ (p ↦ c p.1 * d p.2)` equals `lpTwoEquiv`. -/
theorem eq_lpTwoEquiv_of_tmul
    (e : HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2) ≃ₗᵢ[𝕜]
      lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2)
    (h : ∀ (c : lp (fun _ : ι₁ ↦ 𝕜) 2) (d : lp (fun _ : ι₂ ↦ 𝕜) 2) (p : ι₁ × ι₂),
      e (tmul 𝕜 c d) p = c p.1 * d p.2) :
    e = lpTwoEquiv :=
  isometryEquiv_ext fun c d ↦ by ext p; rw [h c d p, lpTwoEquiv_tmul]

end LpTwoEquiv

end HilbertTensor

/-! ### Completed tensor products of Bessel families, Hilbert frames, and Riesz sequences -/

namespace InnerProductSpace

section BesselTensor

variable {𝕜 H₁ H₂ ι₁ ι₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
  {u : ι₁ → H₁} {v : ι₂ → H₂} {B B₁ B₂ : ℝ}

private lemma norm_lp_sq_eq_tsum {ι : Type*} (f : lp (fun _ : ι ↦ 𝕜) 2) :
    ‖f‖ ^ 2 = ∑' i : ι, ‖(f : ι → 𝕜) i‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f
  rw [h2] at h; simpa [Real.rpow_two] using h

/-- Completed tensor product of a `B₁`-Bessel family `u` and a `B₂`-Bessel family `v` is a
`(B₁ * B₂)`-Bessel family in `HilbertTensor 𝕜 H₁ H₂`. -/
theorem IsBesselFamily.tmul (hu : IsBesselFamily 𝕜 u B₁) (hv : IsBesselFamily 𝕜 v B₂) :
    IsBesselFamily 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) (B₁ * B₂) := by
  let U : HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2) →L[𝕜]
      lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2 := HilbertTensor.lpTwoEquiv (𝕜 := 𝕜) (ι₁ := ι₁) (ι₂ := ι₂)
  let T : HilbertTensor 𝕜 H₁ H₂ →L[𝕜] lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2 :=
    U ∘L HilbertTensor.mapL hu.analysisCLM hv.analysisCLM
  have hT_coord : ∀ (z : HilbertTensor 𝕜 H₁ H₂) (p : ι₁ × ι₂),
      (T z : ι₁ × ι₂ → 𝕜) p = ⟪HilbertTensor.tmul 𝕜 (u p.1) (v p.2), z⟫_𝕜 := fun z p ↦ by
    have hext : (lp.evalCLM 𝕜 (fun _ : ι₁ × ι₂ ↦ 𝕜) 2 p).comp T =
        innerSL 𝕜 (HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) :=
      HilbertTensor.hom_ext fun x y ↦ by
        change (HilbertTensor.lpTwoEquiv (HilbertTensor.mapL hu.analysisCLM hv.analysisCLM
          (HilbertTensor.tmul 𝕜 x y))) p = _
        simp
    exact DFunLike.congr_fun hext z
  refine isBesselFamily_iff.mpr ⟨mul_nonneg hu.nonneg hv.nonneg, fun z ↦ ?_⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun p : ι₁ × ι₂ ↦ ‖(T z : ι₁ × ι₂ → 𝕜) p‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp (T z)).summable (by rw [h2]; positivity)
  have htsum : (∑' p : ι₁ × ι₂, ‖(T z : ι₁ × ι₂ → 𝕜) p‖ ^ 2) = ‖T z‖ ^ 2 :=
    (norm_lp_sq_eq_tsum (T z)).symm
  simp_rw [hT_coord z] at hsum htsum
  refine ⟨hsum, htsum.trans_le ?_⟩
  have hTz : ‖T z‖ ≤ (√B₁ * √B₂) * ‖z‖ := by
    calc ‖T z‖ = ‖HilbertTensor.mapL hu.analysisCLM hv.analysisCLM z‖ :=
          HilbertTensor.lpTwoEquiv.norm_map _
      _ ≤ ‖HilbertTensor.mapL hu.analysisCLM hv.analysisCLM‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ z
      _ ≤ (‖hu.analysisCLM‖ * ‖hv.analysisCLM‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (HilbertTensor.norm_mapL_le _ _) (norm_nonneg z)
      _ ≤ (√B₁ * √B₂) * ‖z‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hu.norm_analysisCLM_le hv.norm_analysisCLM_le
              (norm_nonneg _) (Real.sqrt_nonneg B₁))
            (norm_nonneg z)
  calc ‖T z‖ ^ 2 ≤ ((√B₁ * √B₂) * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTz 2
    _ = (√B₁ ^ 2 * √B₂ ^ 2) * ‖z‖ ^ 2 := by ring
    _ = (B₁ * B₂) * ‖z‖ ^ 2 := by rw [Real.sq_sqrt hu.nonneg, Real.sq_sqrt hv.nonneg]

/-- Factorization of the Bessel analysis operator of `u ⊗ v` as
`lpTwoEquiv ∘L HilbertTensor.mapL hu.analysisCLM hv.analysisCLM`. -/
theorem IsBesselFamily.analysisCLM_tmul (hu : IsBesselFamily 𝕜 u B₁)
    (hv : IsBesselFamily 𝕜 v B₂) :
    (hu.tmul hv).analysisCLM =
      (HilbertTensor.lpTwoEquiv (𝕜 := 𝕜) (ι₁ := ι₁) (ι₂ := ι₂) :
        HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2) →L[𝕜]
          lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2) ∘L
        HilbertTensor.mapL hu.analysisCLM hv.analysisCLM :=
  HilbertTensor.hom_ext fun x y ↦ by ext p; simp

section CompleteBesselOps

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- Factorization of the Bessel synthesis operator of `u ⊗ v` on complete Hilbert spaces as
`HilbertTensor.mapL hu.synthesisCLM hv.synthesisCLM ∘L lpTwoEquiv.symm`. -/
theorem IsBesselFamily.synthesisCLM_tmul (hu : IsBesselFamily 𝕜 u B₁)
    (hv : IsBesselFamily 𝕜 v B₂) :
    (hu.tmul hv).synthesisCLM =
      HilbertTensor.mapL hu.synthesisCLM hv.synthesisCLM ∘L
        ((HilbertTensor.lpTwoEquiv (𝕜 := 𝕜) (ι₁ := ι₁) (ι₂ := ι₂)).symm :
          lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2 →L[𝕜]
            HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2)) := by
  rw [IsBesselFamily.synthesisCLM_def, hu.analysisCLM_tmul hv, ContinuousLinearMap.adjoint_comp,
    HilbertTensor.adjoint_mapL, LinearIsometryEquiv.adjoint_eq_symm,
    ← IsBesselFamily.synthesisCLM_def, ← IsBesselFamily.synthesisCLM_def]

/-- Factorization of the frame operator of a tensor Bessel family:
`S_{u ⊗ v} = HilbertTensor.mapL S_u S_v`. -/
theorem IsBesselFamily.frameCLM_tmul (hu : IsBesselFamily 𝕜 u B₁)
    (hv : IsBesselFamily 𝕜 v B₂) :
    (hu.tmul hv).frameCLM = HilbertTensor.mapL hu.frameCLM hv.frameCLM := by
  let U : HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2) →L[𝕜]
      lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2 := HilbertTensor.lpTwoEquiv (𝕜 := 𝕜) (ι₁ := ι₁) (ι₂ := ι₂)
  let Uinv : lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2 →L[𝕜]
      HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2) :=
    (HilbertTensor.lpTwoEquiv (𝕜 := 𝕜) (ι₁ := ι₁) (ι₂ := ι₂)).symm
  have hiso : Uinv.comp U = .id 𝕜 _ := by
    ext z; exact HilbertTensor.lpTwoEquiv.symm_apply_apply z
  rw [IsBesselFamily.frameCLM_def, hu.synthesisCLM_tmul hv, hu.analysisCLM_tmul hv,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc Uinv,
    hiso, ContinuousLinearMap.id_comp, ← HilbertTensor.mapL_comp,
    ← IsBesselFamily.frameCLM_def, ← IsBesselFamily.frameCLM_def]

end CompleteBesselOps

/-- Left converse for Bessel tensor products: if `p ↦ tmul 𝕜 (u p.1) (v p.2)` is `B`-Bessel and
`v j₀ ≠ 0`, then `u` is `(B / ‖v j₀‖ ^ 2)`-Bessel. -/
theorem IsBesselFamily.of_tmul_left
    (huv : IsBesselFamily 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) B)
    {j₀ : ι₂} (hv₀ : v j₀ ≠ 0) :
    IsBesselFamily 𝕜 u (B / ‖v j₀‖ ^ 2) := by
  have hvn : 0 < ‖v j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  refine isBesselFamily_iff.mpr ⟨div_nonneg huv.nonneg hvn.le, fun x ↦ ?_⟩
  let z := HilbertTensor.tmul 𝕜 x (v j₀)
  let emb : ι₁ ↪ ι₁ × ι₂ := ⟨fun i ↦ (i, j₀), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hemb : ∀ i : ι₁, emb i = (i, j₀) := fun _ ↦ rfl
  have hfin : ∀ s : Finset ι₁, ∑ i ∈ s, ‖⟪u i, x⟫_𝕜‖ ^ 2 ≤ (B / ‖v j₀‖ ^ 2) * ‖x‖ ^ 2 :=
    fun s ↦ by
      have hmap : (∑ i ∈ s, ‖⟪u i, x⟫_𝕜‖ ^ 2) * (‖v j₀‖ ^ 2) ^ 2 =
          ∑ p ∈ s.map emb, ‖⟪HilbertTensor.tmul 𝕜 (u p.1) (v p.2), z⟫_𝕜‖ ^ 2 := by
        rw [Finset.sum_map, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hemb i]
        simp [z, HilbertTensor.inner_tmul, norm_mul, mul_pow, inner_self_eq_norm_sq_to_K]
      have hle : (∑ i ∈ s, ‖⟪u i, x⟫_𝕜‖ ^ 2) * (‖v j₀‖ ^ 2) ^ 2 ≤
          ((B / ‖v j₀‖ ^ 2) * ‖x‖ ^ 2) * (‖v j₀‖ ^ 2) ^ 2 := by
        calc (∑ i ∈ s, ‖⟪u i, x⟫_𝕜‖ ^ 2) * (‖v j₀‖ ^ 2) ^ 2
            = ∑ p ∈ s.map emb, ‖⟪HilbertTensor.tmul 𝕜 (u p.1) (v p.2), z⟫_𝕜‖ ^ 2 := hmap
          _ ≤ ∑' p : ι₁ × ι₂, ‖⟪HilbertTensor.tmul 𝕜 (u p.1) (v p.2), z⟫_𝕜‖ ^ 2 :=
              (huv.summable z).sum_le_tsum (s.map emb) fun _ _ ↦ sq_nonneg _
          _ ≤ B * ‖z‖ ^ 2 := huv.tsum_le z
          _ = B * (‖x‖ ^ 2 * ‖v j₀‖ ^ 2) := by simp [z, mul_pow]
          _ = ((B / ‖v j₀‖ ^ 2) * ‖x‖ ^ 2) * (‖v j₀‖ ^ 2) ^ 2 := by field_simp [hvn.ne']
      exact le_of_mul_le_mul_right hle (pow_pos hvn 2)
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Right converse for Bessel tensor products: if `p ↦ tmul 𝕜 (u p.1) (v p.2)` is `B`-Bessel and
`u i₀ ≠ 0`, then `v` is `(B / ‖u i₀‖ ^ 2)`-Bessel. -/
theorem IsBesselFamily.of_tmul_right
    (huv : IsBesselFamily 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) B)
    {i₀ : ι₁} (hu₀ : u i₀ ≠ 0) :
    IsBesselFamily 𝕜 v (B / ‖u i₀‖ ^ 2) := by
  have hflip : IsBesselFamily 𝕜 (fun q : ι₂ × ι₁ ↦ HilbertTensor.tmul 𝕜 (v q.1) (u q.2)) B := by
    have hmap : IsBesselFamily 𝕜
        (fun p : ι₁ × ι₂ ↦ HilbertTensor.commIsometry 𝕜 H₁ H₂
          (HilbertTensor.tmul 𝕜 (u p.1) (v p.2))) B :=
      (isBesselFamily_map_linearIsometryEquiv_iff (HilbertTensor.commIsometry 𝕜 H₁ H₂)).mpr huv
    simpa [Function.comp_def] using
      (isBesselFamily_comp_equiv_iff (Equiv.prodComm ι₂ ι₁)).mpr hmap
  exact hflip.of_tmul_left hu₀

/-- When both `u` and `v` are nonvanishing at some index, `p ↦ tmul 𝕜 (u p.1) (v p.2)` is a Bessel
family (for some bound) iff both `u` and `v` are Bessel families. -/
theorem exists_isBesselFamily_tmul_iff (hu₀ : ∃ i : ι₁, u i ≠ 0) (hv₀ : ∃ j : ι₂, v j ≠ 0) :
    (∃ B : ℝ, IsBesselFamily 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) B) ↔
      (∃ B₁ : ℝ, IsBesselFamily 𝕜 u B₁) ∧ (∃ B₂ : ℝ, IsBesselFamily 𝕜 v B₂) := by
  obtain ⟨i₀, hi₀⟩ := hu₀
  obtain ⟨j₀, hj₀⟩ := hv₀
  exact ⟨fun ⟨B, hB⟩ ↦ ⟨⟨B / ‖v j₀‖ ^ 2, hB.of_tmul_left hj₀⟩,
      ⟨B / ‖u i₀‖ ^ 2, hB.of_tmul_right hi₀⟩⟩,
    fun ⟨⟨B₁, h₁⟩, ⟨B₂, h₂⟩⟩ ↦ ⟨B₁ * B₂, h₁.tmul h₂⟩⟩

end BesselTensor

/-! ### Completed tensor products of Hilbert frames and Bourouihiya's converse -/

section FrameTensorForward

variable {𝕜 H₁ H₂ ι₁ ι₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  {u : ι₁ → H₁} {v : ι₂ → H₂} {A₁ B₁ A₂ B₂ : ℝ}

/-- Completed tensor product of an `(A₁, B₁)`-Hilbert frame `u` on `H₁` and an `(A₂, B₂)`-Hilbert
frame `v` on `H₂` is an `(A₁ * A₂, B₁ * B₂)`-Hilbert frame on `HilbertTensor 𝕜 H₁ H₂`. -/
theorem IsHilbertFrame.tmul (hf₁ : IsHilbertFrame 𝕜 u A₁ B₁) (hf₂ : IsHilbertFrame 𝕜 v A₂ B₂) :
    IsHilbertFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2))
      (A₁ * A₂) (B₁ * B₂) := by
  obtain ⟨hA₁, hAB₁, _⟩ := isHilbertFrame_iff.mp hf₁
  obtain ⟨hA₂, hAB₂, _⟩ := isHilbertFrame_iff.mp hf₂
  have hB := hf₁.isBesselFamily.tmul hf₂.isBesselFamily
  have hA_pos : 0 < A₁ * A₂ := mul_pos hA₁ hA₂
  have hAB : A₁ * A₂ ≤ B₁ * B₂ :=
    mul_le_mul hAB₁ hAB₂ hA₂.le (hA₁.trans_le hAB₁).le
  let S₁ := hf₁.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
  let S₂ := hf₂.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM
  let Uinv : lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2 →L[𝕜]
      HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2) :=
    (HilbertTensor.lpTwoEquiv (𝕜 := 𝕜) (ι₁ := ι₁) (ι₂ := ι₂)).symm
  let R : lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2 →L[𝕜] HilbertTensor 𝕜 H₁ H₂ :=
    HilbertTensor.mapL S₁ S₂ ∘L Uinv
  have hRT : R.comp hB.analysisCLM = .id 𝕜 (HilbertTensor 𝕜 H₁ H₂) := by
    rw [hf₁.isBesselFamily.analysisCLM_tmul hf₂.isBesselFamily]
    refine HilbertTensor.hom_ext fun x y ↦ ?_
    simp [R, Uinv, S₁, S₂]
  refine isHilbertFrame_iff.mpr ⟨hA_pos, hAB, fun z ↦ ⟨hB.summable z, ?_, hB.tsum_le z⟩⟩
  rw [← hB.norm_analysisCLM_apply_sq]
  have hz_eq : z = R (hB.analysisCLM z) := (DFunLike.congr_fun hRT z).symm
  have hRz : ‖z‖ ≤ (√A₁⁻¹ * √A₂⁻¹) * ‖hB.analysisCLM z‖ := by
    calc ‖z‖ = ‖HilbertTensor.mapL S₁ S₂ (HilbertTensor.lpTwoEquiv.symm (hB.analysisCLM z))‖ :=
          congrArg norm hz_eq
      _ ≤ ‖HilbertTensor.mapL S₁ S₂‖ *
            ‖HilbertTensor.lpTwoEquiv.symm (hB.analysisCLM z)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖HilbertTensor.mapL S₁ S₂‖ * ‖hB.analysisCLM z‖ := by
          rw [HilbertTensor.lpTwoEquiv.symm.norm_map]
      _ ≤ (‖S₁‖ * ‖S₂‖) * ‖hB.analysisCLM z‖ :=
          mul_le_mul_of_nonneg_right (HilbertTensor.norm_mapL_le _ _) (norm_nonneg _)
      _ ≤ (√A₁⁻¹ * √A₂⁻¹) * ‖hB.analysisCLM z‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hf₁.isHilbertFrame_dualFamily.isBesselFamily.norm_synthesisCLM_le
              hf₂.isHilbertFrame_dualFamily.isBesselFamily.norm_synthesisCLM_le
              (norm_nonneg _) (Real.sqrt_nonneg _))
            (norm_nonneg _)
  have hsq : ‖z‖ ^ 2 ≤ (A₁ * A₂)⁻¹ * ‖hB.analysisCLM z‖ ^ 2 := by
    calc ‖z‖ ^ 2 ≤ ((√A₁⁻¹ * √A₂⁻¹) * ‖hB.analysisCLM z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg z) hRz 2
      _ = (√A₁⁻¹ ^ 2 * √A₂⁻¹ ^ 2) * ‖hB.analysisCLM z‖ ^ 2 := by ring
      _ = (A₁⁻¹ * A₂⁻¹) * ‖hB.analysisCLM z‖ ^ 2 := by
          rw [Real.sq_sqrt (inv_nonneg.mpr hA₁.le), Real.sq_sqrt (inv_nonneg.mpr hA₂.le)]
      _ = (A₁ * A₂)⁻¹ * ‖hB.analysisCLM z‖ ^ 2 := by rw [mul_inv]
  exact (le_inv_mul_iff₀ hA_pos).mp hsq

/-- Action of the inverse frame operator `S_{u ⊗ v}⁻¹` on pure tensors:
`(hf₁.tmul hf₂).frameEquiv.symm (tmul 𝕜 x y) =`
`tmul 𝕜 (hf₁.frameEquiv.symm x) (hf₂.frameEquiv.symm y)`. -/
theorem IsHilbertFrame.frameEquiv_symm_tmul (hf₁ : IsHilbertFrame 𝕜 u A₁ B₁)
    (hf₂ : IsHilbertFrame 𝕜 v A₂ B₂) (x : H₁) (y : H₂) :
    (hf₁.tmul hf₂).frameEquiv.symm (HilbertTensor.tmul 𝕜 x y) =
      HilbertTensor.tmul 𝕜 (hf₁.frameEquiv.symm x) (hf₂.frameEquiv.symm y) := by
  apply (hf₁.tmul hf₂).frameEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, IsHilbertFrame.frameEquiv_apply,
    hf₁.isBesselFamily.frameCLM_tmul hf₂.isBesselFamily, HilbertTensor.mapL_tmul,
    hf₁.frameCLM_frameEquiv_symm, hf₂.frameCLM_frameEquiv_symm]

/-- Canonical dual family of a completed tensor Hilbert frame factors pure-tensorwise as
`p ↦ tmul 𝕜 (hf₁.dualFamily p.1) (hf₂.dualFamily p.2)`. -/
theorem IsHilbertFrame.dualFamily_tmul (hf₁ : IsHilbertFrame 𝕜 u A₁ B₁)
    (hf₂ : IsHilbertFrame 𝕜 v A₂ B₂) (p : ι₁ × ι₂) :
    (hf₁.tmul hf₂).dualFamily p =
      HilbertTensor.tmul 𝕜 (hf₁.dualFamily p.1) (hf₂.dualFamily p.2) := by
  rw [IsHilbertFrame.dualFamily_apply, hf₁.frameEquiv_symm_tmul hf₂,
    ← IsHilbertFrame.dualFamily_apply, ← IsHilbertFrame.dualFamily_apply]

/-- Completed tensor product of an `A₁`-tight frame and an `A₂`-tight frame is an
`(A₁ * A₂)`-tight frame. -/
theorem IsTightFrame.tmul {A₁ A₂ : ℝ} (ht₁ : IsTightFrame 𝕜 u A₁) (ht₂ : IsTightFrame 𝕜 v A₂) :
    IsTightFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) (A₁ * A₂) := by
  rw [isTightFrame_iff] at ht₁ ht₂ ⊢
  exact ht₁.tmul ht₂

/-- Completed tensor product of two Parseval frames is a Parseval frame. -/
theorem IsParsevalFrame.tmul (hp₁ : IsParsevalFrame 𝕜 u) (hp₂ : IsParsevalFrame 𝕜 v) :
    IsParsevalFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) := by
  rw [isParsevalFrame_iff] at hp₁ hp₂ ⊢
  have h1 : (1 : ℝ) * 1 = 1 := mul_one 1
  rw [← h1]
  exact hp₁.tmul hp₂

end FrameTensorForward

section FrameTensorConverse

variable {𝕜 H₁ H₂ ι₁ ι₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
  {u : ι₁ → H₁} {v : ι₂ → H₂} {A B : ℝ}

/-- Explicit left converse for tensor Hilbert frames (without completeness of `H₁` or `H₂`):
if `[Nontrivial H₁]`, `p ↦ tmul 𝕜 (u p.1) (v p.2)` is an `(A, B)`-Hilbert frame, and `y₀ ≠ 0` in
`H₂`, then `u` is a Hilbert frame with lower and upper bounds
`A * ‖y₀‖ ^ 2 / ∑' j, ‖⟪v j, y₀⟫_𝕜‖ ^ 2` and `B * ‖y₀‖ ^ 2 / ∑' j, ‖⟪v j, y₀⟫_𝕜‖ ^ 2`. -/
theorem IsHilbertFrame.of_tmul_left [Nontrivial H₁]
    (hf : IsHilbertFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B)
    {y₀ : H₂} (hy₀ : y₀ ≠ 0) :
    IsHilbertFrame 𝕜 u (A * ‖y₀‖ ^ 2 / ∑' j : ι₂, ‖⟪v j, y₀⟫_𝕜‖ ^ 2)
      (B * ‖y₀‖ ^ 2 / ∑' j : ι₂, ‖⟪v j, y₀⟫_𝕜‖ ^ 2) := by
  obtain ⟨hA, hAB, hfx⟩ := isHilbertFrame_iff.mp hf
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H₁)
  have hx₀_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hy₀_pos : 0 < ‖y₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy₀)
  have hlow₀ := (hfx (HilbertTensor.tmul 𝕜 x₀ y₀)).2.1
  rw [HilbertTensor.norm_tmul, mul_pow] at hlow₀
  have hpos₀ : 0 < ∑' p : ι₁ × ι₂,
      ‖⟪HilbertTensor.tmul 𝕜 (u p.1) (v p.2), HilbertTensor.tmul 𝕜 x₀ y₀⟫_𝕜‖ ^ 2 :=
    (mul_pos hA (mul_pos hx₀_pos hy₀_pos)).trans_le hlow₀
  have hex_ne : ∃ p : ι₁ × ι₂,
      ‖⟪HilbertTensor.tmul 𝕜 (u p.1) (v p.2), HilbertTensor.tmul 𝕜 x₀ y₀⟫_𝕜‖ ^ 2 ≠ 0 := by
    by_contra h
    push Not at h
    simp_rw [h, tsum_zero] at hpos₀
    exact lt_irrefl 0 hpos₀
  obtain ⟨⟨i₀, j₀⟩, hp₀⟩ := hex_ne
  have hu₀ : u i₀ ≠ 0 := fun h0 ↦ hp₀ (by simp [h0])
  have hv₀ : v j₀ ≠ 0 := fun h0 ↦ hp₀ (by simp [h0])
  have huB := hf.isBesselFamily.of_tmul_left hv₀
  have hvB := hf.isBesselFamily.of_tmul_right hu₀
  set S₂ : ℝ := ∑' j : ι₂, ‖⟪v j, y₀⟫_𝕜‖ ^ 2
  have hprod : ∀ x : H₁, (∑' p : ι₁ × ι₂,
      ‖⟪HilbertTensor.tmul 𝕜 (u p.1) (v p.2), HilbertTensor.tmul 𝕜 x y₀⟫_𝕜‖ ^ 2) =
      (∑' i : ι₁, ‖⟪u i, x⟫_𝕜‖ ^ 2) * S₂ := fun x ↦ by
    have hterm : (fun p : ι₁ × ι₂ ↦
        ‖⟪HilbertTensor.tmul 𝕜 (u p.1) (v p.2), HilbertTensor.tmul 𝕜 x y₀⟫_𝕜‖ ^ 2) =
        fun p : ι₁ × ι₂ ↦ ‖⟪u p.1, x⟫_𝕜‖ ^ 2 * ‖⟪v p.2, y₀⟫_𝕜‖ ^ 2 := by
      ext p; simp [HilbertTensor.inner_tmul, norm_mul, mul_pow]
    have hfg : Summable (fun p : ι₁ × ι₂ ↦ ‖⟪u p.1, x⟫_𝕜‖ ^ 2 * ‖⟪v p.2, y₀⟫_𝕜‖ ^ 2) := by
      rw [← hterm]; exact (hfx (HilbertTensor.tmul 𝕜 x y₀)).1
    rw [hterm, ← (huB.summable x).tsum_mul_tsum (hvB.summable y₀) hfg]
  have hS₂_nonneg : 0 ≤ S₂ := tsum_nonneg fun _ ↦ sq_nonneg _
  have hS₂_ne : S₂ ≠ 0 := fun h0 ↦ by rw [hprod x₀, h0, mul_zero] at hpos₀; exact lt_irrefl 0 hpos₀
  have hS₂_pos : 0 < S₂ := lt_of_le_of_ne hS₂_nonneg (Ne.symm hS₂_ne)
  refine isHilbertFrame_iff.mpr ⟨div_pos (mul_pos hA hy₀_pos) hS₂_pos,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hy₀_pos.le) hS₂_pos.le,
    fun x ↦ ⟨huB.summable x, ?_, ?_⟩⟩
  · have h1 := (hfx (HilbertTensor.tmul 𝕜 x y₀)).2.1
    rw [HilbertTensor.norm_tmul, mul_pow, hprod x] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hS₂_pos]
    linarith
  · have h2 := (hfx (HilbertTensor.tmul 𝕜 x y₀)).2.2
    rw [HilbertTensor.norm_tmul, mul_pow, hprod x] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hS₂_pos]
    linarith

/-- Explicit right converse for tensor Hilbert frames (without completeness of `H₁` or `H₂`):
if `[Nontrivial H₂]`, `p ↦ tmul 𝕜 (u p.1) (v p.2)` is an `(A, B)`-Hilbert frame, and `x₀ ≠ 0` in
`H₁`, then `v` is a Hilbert frame with lower and upper bounds
`A * ‖x₀‖ ^ 2 / ∑' i, ‖⟪u i, x₀⟫_𝕜‖ ^ 2` and `B * ‖x₀‖ ^ 2 / ∑' i, ‖⟪u i, x₀⟫_𝕜‖ ^ 2`. -/
theorem IsHilbertFrame.of_tmul_right [Nontrivial H₂]
    (hf : IsHilbertFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B)
    {x₀ : H₁} (hx₀ : x₀ ≠ 0) :
    IsHilbertFrame 𝕜 v (A * ‖x₀‖ ^ 2 / ∑' i : ι₁, ‖⟪u i, x₀⟫_𝕜‖ ^ 2)
      (B * ‖x₀‖ ^ 2 / ∑' i : ι₁, ‖⟪u i, x₀⟫_𝕜‖ ^ 2) := by
  have hflip : IsHilbertFrame 𝕜
      (fun q : ι₂ × ι₁ ↦ HilbertTensor.tmul 𝕜 (v q.1) (u q.2)) A B := by
    have hmap : IsHilbertFrame 𝕜
        (fun p : ι₁ × ι₂ ↦ HilbertTensor.commIsometry 𝕜 H₁ H₂
          (HilbertTensor.tmul 𝕜 (u p.1) (v p.2))) A B :=
      (isHilbertFrame_map_linearIsometryEquiv_iff (HilbertTensor.commIsometry 𝕜 H₁ H₂)).mpr hf
    simpa [Function.comp_def] using
      (isHilbertFrame_comp_equiv_iff (Equiv.prodComm ι₂ ι₁)).mpr hmap
  exact hflip.of_tmul_left hx₀

/-- Converse existence of left factor frame bounds on nontrivial inner product spaces (without
completeness). -/
theorem IsHilbertFrame.exists_of_tmul_left [Nontrivial H₁] [Nontrivial H₂]
    (hf : IsHilbertFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B) :
    ∃ A₁ B₁ : ℝ, IsHilbertFrame 𝕜 u A₁ B₁ := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H₂)
  exact ⟨_, _, hf.of_tmul_left hy₀⟩

/-- Converse existence of right factor frame bounds on nontrivial inner product spaces (without
completeness). -/
theorem IsHilbertFrame.exists_of_tmul_right [Nontrivial H₁] [Nontrivial H₂]
    (hf : IsHilbertFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B) :
    ∃ A₂ B₂ : ℝ, IsHilbertFrame 𝕜 v A₂ B₂ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H₁)
  exact ⟨_, _, hf.of_tmul_right hx₀⟩

/-- Converse existence of left tight-frame bound on nontrivial inner product spaces (without
completeness). -/
theorem IsTightFrame.exists_of_tmul_left [Nontrivial H₁] [Nontrivial H₂]
    (ht : IsTightFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A) :
    ∃ A₁ : ℝ, IsTightFrame 𝕜 u A₁ := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H₂)
  exact ⟨_, isTightFrame_iff.mpr ((isTightFrame_iff.mp ht).of_tmul_left hy₀)⟩

/-- Converse existence of right tight-frame bound on nontrivial inner product spaces (without
completeness). -/
theorem IsTightFrame.exists_of_tmul_right [Nontrivial H₁] [Nontrivial H₂]
    (ht : IsTightFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A) :
    ∃ A₂ : ℝ, IsTightFrame 𝕜 v A₂ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H₁)
  exact ⟨_, isTightFrame_iff.mpr ((isTightFrame_iff.mp ht).of_tmul_right hx₀)⟩

/-- **Bourouihiya's tensor frame theorem**: on nontrivial complete Hilbert spaces `H₁` and `H₂`,
`p ↦ tmul 𝕜 (u p.1) (v p.2)` is a Hilbert frame for `HilbertTensor 𝕜 H₁ H₂` iff `u` is a Hilbert
frame for `H₁` and `v` is a Hilbert frame for `H₂`. -/
theorem exists_isHilbertFrame_tmul_iff [CompleteSpace H₁] [CompleteSpace H₂]
    [Nontrivial H₁] [Nontrivial H₂] :
    (∃ A B : ℝ, IsHilbertFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B) ↔
      (∃ A₁ B₁ : ℝ, IsHilbertFrame 𝕜 u A₁ B₁) ∧ (∃ A₂ B₂ : ℝ, IsHilbertFrame 𝕜 v A₂ B₂) :=
  ⟨fun ⟨_, _, hf⟩ ↦ ⟨hf.exists_of_tmul_left, hf.exists_of_tmul_right⟩,
    fun ⟨⟨A₁, B₁, hf₁⟩, ⟨A₂, B₂, hf₂⟩⟩ ↦ ⟨A₁ * A₂, B₁ * B₂, hf₁.tmul hf₂⟩⟩

/-- **Bourouihiya's tight tensor frame theorem**: on nontrivial complete Hilbert spaces `H₁` and
`H₂`, `p ↦ tmul 𝕜 (u p.1) (v p.2)` is a tight frame for `HilbertTensor 𝕜 H₁ H₂` iff `u` is a tight
frame for `H₁` and `v` is a tight frame for `H₂`. -/
theorem exists_isTightFrame_tmul_iff [CompleteSpace H₁] [CompleteSpace H₂]
    [Nontrivial H₁] [Nontrivial H₂] :
    (∃ A : ℝ, IsTightFrame 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A) ↔
      (∃ A₁ : ℝ, IsTightFrame 𝕜 u A₁) ∧ (∃ A₂ : ℝ, IsTightFrame 𝕜 v A₂) :=
  ⟨fun ⟨_, ht⟩ ↦ ⟨ht.exists_of_tmul_left, ht.exists_of_tmul_right⟩,
    fun ⟨⟨A₁, ht₁⟩, ⟨A₂, ht₂⟩⟩ ↦ ⟨A₁ * A₂, ht₁.tmul ht₂⟩⟩

end FrameTensorConverse

/-! ### Completed tensor products of Riesz sequences and Riesz bases -/

section RieszTensor

variable {𝕜 H₁ H₂ ι₁ ι₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
  {u : ι₁ → H₁} {v : ι₂ → H₂} {A B A₁ B₁ A₂ B₂ : ℝ}

variable (𝕜) in
private lemma norm_sum_sq_of_pairwise_orthogonal {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (s : Finset κ) (f : κ → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_𝕜 = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha_orth : ⟪f a, ∑ j ∈ t, f j⟫_𝕜 = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj ↦ horth a (Finset.mem_insert_self a t) j
        (Finset.mem_insert_of_mem hj) (fun h ↦ hat (h ▸ hj))
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ j ∈ t, f j) ha_orth
    simp only [sq] at ih ⊢
    rw [hpyth, ih fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]

/-- Completed tensor product of an `(A₁, B₁)`-Riesz sequence `u` in `H₁` and an `(A₂, B₂)`-Riesz
sequence `v` in `H₂` is an `(A₁ * A₂, B₁ * B₂)`-Riesz sequence in `HilbertTensor 𝕜 H₁ H₂` (without
completeness of `H₁` or `H₂`). -/
theorem IsRieszSequence.tmul (hr₁ : IsRieszSequence 𝕜 u A₁ B₁) (hr₂ : IsRieszSequence 𝕜 v A₂ B₂) :
    IsRieszSequence 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2))
      (A₁ * A₂) (B₁ * B₂) := by
  classical
  obtain ⟨hA₁, hAB₁, _⟩ := isRieszSequence_iff.mp hr₁
  obtain ⟨hA₂, hAB₂, _⟩ := isRieszSequence_iff.mp hr₂
  have hA : 0 < A₁ * A₂ := mul_pos hA₁ hA₂
  have hAB : A₁ * A₂ ≤ B₁ * B₂ :=
    mul_le_mul hAB₁ hAB₂ hA₂.le (hA₁.trans_le hAB₁).le
  refine isRieszSequence_iff_finset.mpr ⟨hA, hAB, fun s c ↦ ?_⟩
  let c' : ι₁ × ι₂ → 𝕜 := fun p ↦ if p ∈ s then c p else 0
  let s₁ : Finset ι₁ := s.image Prod.fst
  let s₂ : Finset ι₂ := s.image Prod.snd
  have hsub : s ⊆ s₁ ×ˢ s₂ := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hnorm_sum : ∑ p ∈ s, ‖c p‖ ^ 2 = ∑ i ∈ s₁, ∑ j ∈ s₂, ‖c' (i, j)‖ ^ 2 := by
    calc ∑ p ∈ s, ‖c p‖ ^ 2 = ∑ p ∈ s, ‖c' p‖ ^ 2 :=
          Finset.sum_congr rfl fun p hp ↦ by simp [c', hp]
      _ = ∑ p ∈ s₁ ×ˢ s₂, ‖c' p‖ ^ 2 :=
          Finset.sum_subset hsub fun p _ hp ↦ by simp [c', hp]
      _ = ∑ i ∈ s₁, ∑ j ∈ s₂, ‖c' (i, j)‖ ^ 2 := Finset.sum_product s₁ s₂ _
  let w : ι₁ → H₂ := fun i ↦ ∑ j ∈ s₂, c' (i, j) • v j
  have hvec_sum : (∑ p ∈ s, c p • HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) =
      ∑ i ∈ s₁, HilbertTensor.tmul 𝕜 (u i) (w i) := by
    calc (∑ p ∈ s, c p • HilbertTensor.tmul 𝕜 (u p.1) (v p.2))
        = ∑ p ∈ s, c' p • HilbertTensor.tmul 𝕜 (u p.1) (v p.2) :=
          Finset.sum_congr rfl fun p hp ↦ by simp [c', hp]
      _ = ∑ p ∈ s₁ ×ˢ s₂, c' p • HilbertTensor.tmul 𝕜 (u p.1) (v p.2) :=
          Finset.sum_subset hsub fun p _ hp ↦ by simp [c', hp]
      _ = ∑ i ∈ s₁, ∑ j ∈ s₂, c' (i, j) • HilbertTensor.tmul 𝕜 (u i) (v j) :=
          Finset.sum_product s₁ s₂ _
      _ = ∑ i ∈ s₁, HilbertTensor.tmul 𝕜 (u i) (w i) := Finset.sum_congr rfl fun i _ ↦ by
          simp_rw [← HilbertTensor.tmul_smul, ← HilbertTensor.tmulRight_apply]
          rw [← map_sum]
  let W : Submodule 𝕜 H₂ := Submodule.span 𝕜 (w '' (s₁ : Set ι₁))
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (s₁.finite_toSet.image w)
  let bW := stdOrthonormalBasis 𝕜 W
  have hw_exp : ∀ i ∈ s₁, w i = ∑ r, ⟪(bW r : H₂), w i⟫_𝕜 • (bW r : H₂) := fun i hi ↦ by
    let wi : W := ⟨w i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
    have hrepr := congrArg Subtype.val (bW.sum_repr' wi)
    simpa [wi] using hrepr.symm
  have hw_parseval : ∀ i ∈ s₁, ∑ r, ‖⟪(bW r : H₂), w i⟫_𝕜‖ ^ 2 = ‖w i‖ ^ 2 := fun i hi ↦ by
    let wi : W := ⟨w i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
    have hn : ‖bW.repr wi‖ ^ 2 = ‖wi‖ ^ 2 := by rw [bW.repr.norm_map]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [wi, bW.repr_apply_apply] using hn
  have hz_orth_sum : (∑ i ∈ s₁, HilbertTensor.tmul 𝕜 (u i) (w i)) =
      ∑ r, HilbertTensor.tmul 𝕜 (∑ i ∈ s₁, ⟪(bW r : H₂), w i⟫_𝕜 • u i) (bW r : H₂) := by
    calc (∑ i ∈ s₁, HilbertTensor.tmul 𝕜 (u i) (w i))
        = ∑ i ∈ s₁, HilbertTensor.tmulRight 𝕜 (u i) (∑ r, ⟪(bW r : H₂), w i⟫_𝕜 • (bW r : H₂)) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [← hw_exp i hi, HilbertTensor.tmulRight_apply]
      _ = ∑ i ∈ s₁, ∑ r, HilbertTensor.tmul 𝕜 (⟪(bW r : H₂), w i⟫_𝕜 • u i) (bW r : H₂) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by simp
      _ = ∑ r, ∑ i ∈ s₁, HilbertTensor.tmulLeft 𝕜 (bW r : H₂) (⟪(bW r : H₂), w i⟫_𝕜 • u i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp
      _ = ∑ r, HilbertTensor.tmul 𝕜 (∑ i ∈ s₁, ⟪(bW r : H₂), w i⟫_𝕜 • u i) (bW r : H₂) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [← map_sum, HilbertTensor.tmulLeft_apply]
  have hnorm_Z : ‖∑ i ∈ s₁, HilbertTensor.tmul 𝕜 (u i) (w i)‖ ^ 2 =
      ∑ r, ‖∑ i ∈ s₁, ⟪(bW r : H₂), w i⟫_𝕜 • u i‖ ^ 2 := by
    rw [hz_orth_sum, norm_sum_sq_of_pairwise_orthogonal 𝕜 Finset.univ _ fun r₁ _ r₂ _ hr ↦ ?_]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hbr : ‖(bW r : H₂)‖ = 1 := by rw [Submodule.norm_coe, bW.orthonormal.1 r]
      simp [HilbertTensor.norm_tmul, hbr]
    · have hor : ⟪(bW r₁ : H₂), (bW r₂ : H₂)⟫_𝕜 = 0 := by
        rw [← Submodule.coe_inner, bW.orthonormal.2 hr]
      simp [HilbertTensor.inner_tmul, hor]
  have hswap_parseval : (∑ r, ∑ i ∈ s₁, ‖⟪(bW r : H₂), w i⟫_𝕜‖ ^ 2) = ∑ i ∈ s₁, ‖w i‖ ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i hi ↦ hw_parseval i hi
  rw [hnorm_sum, hvec_sum, hnorm_Z]
  refine ⟨?_, ?_⟩
  · calc (A₁ * A₂) * ∑ i ∈ s₁, ∑ j ∈ s₂, ‖c' (i, j)‖ ^ 2
        = A₁ * ∑ i ∈ s₁, (A₂ * ∑ j ∈ s₂, ‖c' (i, j)‖ ^ 2) := by
            rw [mul_assoc, Finset.mul_sum]
      _ ≤ A₁ * ∑ i ∈ s₁, ‖w i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ hr₂.le_norm_sum_sq s₂ fun j ↦ c' (i, j)) hA₁.le
      _ = ∑ r, (A₁ * ∑ i ∈ s₁, ‖⟪(bW r : H₂), w i⟫_𝕜‖ ^ 2) := by
          rw [← hswap_parseval, Finset.mul_sum]
      _ ≤ ∑ r, ‖∑ i ∈ s₁, ⟪(bW r : H₂), w i⟫_𝕜 • u i‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hr₁.le_norm_sum_sq s₁ fun i ↦ ⟪(bW r : H₂), w i⟫_𝕜
  · calc (∑ r, ‖∑ i ∈ s₁, ⟪(bW r : H₂), w i⟫_𝕜 • u i‖ ^ 2)
        ≤ ∑ r, (B₁ * ∑ i ∈ s₁, ‖⟪(bW r : H₂), w i⟫_𝕜‖ ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ hr₁.norm_sum_sq_le s₁ fun i ↦ ⟪(bW r : H₂), w i⟫_𝕜
      _ = B₁ * ∑ i ∈ s₁, ‖w i‖ ^ 2 := by rw [← Finset.mul_sum, hswap_parseval]
      _ ≤ B₁ * ∑ i ∈ s₁, (B₂ * ∑ j ∈ s₂, ‖c' (i, j)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ hr₂.norm_sum_sq_le s₂ fun j ↦ c' (i, j))
            (hA₁.trans_le hAB₁).le
      _ = (B₁ * B₂) * ∑ i ∈ s₁, ∑ j ∈ s₂, ‖c' (i, j)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]

/-- Left converse for Riesz tensor products: if `p ↦ tmul 𝕜 (u p.1) (v p.2)` is an `(A, B)`-Riesz
sequence and `v j₀ ≠ 0`, then `u` is an `(A / ‖v j₀‖ ^ 2, B / ‖v j₀‖ ^ 2)`-Riesz sequence. -/
theorem IsRieszSequence.of_tmul_left
    (hr : IsRieszSequence 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B)
    {j₀ : ι₂} (hv₀ : v j₀ ≠ 0) :
    IsRieszSequence 𝕜 u (A / ‖v j₀‖ ^ 2) (B / ‖v j₀‖ ^ 2) := by
  obtain ⟨hA, hAB, _⟩ := isRieszSequence_iff.mp hr
  have hvn : 0 < ‖v j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  refine isRieszSequence_iff_finset.mpr
    ⟨div_pos hA hvn, div_le_div_of_nonneg_right hAB hvn.le, fun s c ↦ ?_⟩
  let emb : ι₁ ↪ ι₁ × ι₂ := ⟨fun i ↦ (i, j₀), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hemb : ∀ i : ι₁, emb i = (i, j₀) := fun _ ↦ rfl
  have hcoeff : ∑ p ∈ s.map emb, ‖c p.1‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [Finset.sum_map]; rfl
  have hvec : (∑ p ∈ s.map emb, c p.1 • HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) =
      HilbertTensor.tmul 𝕜 (∑ i ∈ s, c i • u i) (v j₀) := by
    rw [Finset.sum_map, ← HilbertTensor.tmulLeft_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hemb i]
    simp
  have h1 := hr.le_norm_sum_sq (s.map emb) (fun p ↦ c p.1)
  have h2 := hr.norm_sum_sq_le (s.map emb) (fun p ↦ c p.1)
  rw [hcoeff, hvec, HilbertTensor.norm_tmul, mul_pow] at h1 h2
  exact ⟨((div_le_iff₀ hvn).mpr h1).trans_eq' (div_mul_eq_mul_div _ _ _).symm,
    ((le_div_iff₀ hvn).mpr h2).trans_eq (div_mul_eq_mul_div _ _ _).symm⟩

/-- Right converse for Riesz tensor products: if `p ↦ tmul 𝕜 (u p.1) (v p.2)` is an `(A, B)`-Riesz
sequence and `u i₀ ≠ 0`, then `v` is an `(A / ‖u i₀‖ ^ 2, B / ‖u i₀‖ ^ 2)`-Riesz sequence. -/
theorem IsRieszSequence.of_tmul_right
    (hr : IsRieszSequence 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B)
    {i₀ : ι₁} (hu₀ : u i₀ ≠ 0) :
    IsRieszSequence 𝕜 v (A / ‖u i₀‖ ^ 2) (B / ‖u i₀‖ ^ 2) := by
  have hflip : IsRieszSequence 𝕜
      (fun q : ι₂ × ι₁ ↦ HilbertTensor.tmul 𝕜 (v q.1) (u q.2)) A B := by
    have hmap : IsRieszSequence 𝕜
        (fun p : ι₁ × ι₂ ↦ HilbertTensor.commIsometry 𝕜 H₁ H₂
          (HilbertTensor.tmul 𝕜 (u p.1) (v p.2))) A B :=
      (isRieszSequence_map_linearIsometryEquiv_iff (HilbertTensor.commIsometry 𝕜 H₁ H₂)).mpr hr
    simpa [Function.comp_def] using
      (isRieszSequence_comp_equiv_iff (Equiv.prodComm ι₂ ι₁)).mpr hmap
  exact hflip.of_tmul_left hu₀

/-- When both `u` and `v` are nonvanishing at some index, `p ↦ tmul 𝕜 (u p.1) (v p.2)` is a Riesz
sequence iff both `u` and `v` are Riesz sequences. -/
theorem exists_isRieszSequence_tmul_iff_of_exists_ne_zero (hu₀ : ∃ i : ι₁, u i ≠ 0)
    (hv₀ : ∃ j : ι₂, v j ≠ 0) :
    (∃ A B : ℝ, IsRieszSequence 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B) ↔
      (∃ A₁ B₁ : ℝ, IsRieszSequence 𝕜 u A₁ B₁) ∧ (∃ A₂ B₂ : ℝ, IsRieszSequence 𝕜 v A₂ B₂) := by
  obtain ⟨i₀, hi₀⟩ := hu₀
  obtain ⟨j₀, hj₀⟩ := hv₀
  exact ⟨fun ⟨_, _, hr⟩ ↦ ⟨⟨_, _, hr.of_tmul_left hj₀⟩, ⟨_, _, hr.of_tmul_right hi₀⟩⟩,
    fun ⟨⟨A₁, B₁, hr₁⟩, ⟨A₂, B₂, hr₂⟩⟩ ↦ ⟨A₁ * A₂, B₁ * B₂, hr₁.tmul hr₂⟩⟩

/-- On nonempty index types `ι₁` and `ι₂`, `p ↦ tmul 𝕜 (u p.1) (v p.2)` is a Riesz sequence iff
both `u` and `v` are Riesz sequences. -/
theorem exists_isRieszSequence_tmul_iff [Nonempty ι₁] [Nonempty ι₂] :
    (∃ A B : ℝ, IsRieszSequence 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B) ↔
      (∃ A₁ B₁ : ℝ, IsRieszSequence 𝕜 u A₁ B₁) ∧ (∃ A₂ B₂ : ℝ, IsRieszSequence 𝕜 v A₂ B₂) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι₁›
  obtain ⟨j₀⟩ := ‹Nonempty ι₂›
  refine ⟨fun ⟨A, B, hr⟩ ↦ ?_,
    fun ⟨⟨A₁, B₁, hr₁⟩, ⟨A₂, B₂, hr₂⟩⟩ ↦ ⟨A₁ * A₂, B₁ * B₂, hr₁.tmul hr₂⟩⟩
  have hne : HilbertTensor.tmul 𝕜 (u i₀) (v j₀) ≠ 0 := hr.linearIndependent.ne_zero (i₀, j₀)
  have hu₀ : u i₀ ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hv₀ : v j₀ ≠ 0 := fun h0 ↦ hne (by simp [h0])
  exact ⟨⟨_, _, hr.of_tmul_left hv₀⟩, ⟨_, _, hr.of_tmul_right hu₀⟩⟩

/-- Completed tensor product of an `(A₁, B₁)`-Riesz basis `u` of `H₁` and an `(A₂, B₂)`-Riesz
basis `v` of `H₂` is an `(A₁ * A₂, B₁ * B₂)`-Riesz basis of `HilbertTensor 𝕜 H₁ H₂` (without
completeness of `H₁` or `H₂`). -/
theorem IsRieszBasis.tmul (hb₁ : IsRieszBasis 𝕜 u A₁ B₁) (hb₂ : IsRieszBasis 𝕜 v A₂ B₂) :
    IsRieszBasis 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2))
      (A₁ * A₂) (B₁ * B₂) := by
  obtain ⟨hr₁, hd₁⟩ := isRieszBasis_iff.mp hb₁
  obtain ⟨hr₂, hd₂⟩ := isRieszBasis_iff.mp hb₂
  exact isRieszBasis_iff.mpr ⟨hr₁.tmul hr₂, HilbertTensor.dense_span_tmul_of_dense hd₁ hd₂⟩

section RieszBasisConverse

variable [Nontrivial H₁] [Nontrivial H₂]

/-- Left converse for Riesz bases when `H₁` is complete and `H₁, H₂` are nontrivial. -/
theorem IsRieszBasis.exists_of_tmul_left [CompleteSpace H₁]
    (hb : IsRieszBasis 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B) :
    ∃ A₁ B₁ : ℝ, IsRieszBasis 𝕜 u A₁ B₁ := by
  obtain ⟨hr, hd⟩ := isRieszBasis_iff.mp hb
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H₁)
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H₂)
  have hz₀ : HilbertTensor.tmul 𝕜 x₀ y₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, HilbertTensor.norm_tmul]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hx₀) (norm_ne_zero_iff.mpr hy₀)
  have hne_range : (Set.range fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl := hd.closure_eq
    rw [hemp, Submodule.span_empty, Submodule.bot_coe, closure_singleton] at hcl
    exact hz₀ (Set.mem_singleton_iff.mp (hcl.symm ▸ Set.mem_univ _))
  obtain ⟨_, ⟨⟨i₀, j₀⟩, rfl⟩⟩ := hne_range
  have : Nonempty ι₁ := ⟨i₀⟩
  have : Nonempty ι₂ := ⟨j₀⟩
  obtain ⟨⟨A₁, B₁, hr₁⟩, _⟩ := exists_isRieszSequence_tmul_iff.mp ⟨A, B, hr⟩
  refine ⟨A₁, B₁, isRieszBasis_iff.mpr ⟨hr₁, ?_⟩⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro x hx
  have horth_tensor : HilbertTensor.tmul 𝕜 x y₀ ∈
      (Submodule.span 𝕜 (Set.range fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    refine fun z hz ↦ Submodule.span_induction (fun _ hp ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hz
    rcases hp with ⟨p, rfl⟩
    have hux : ⟪u p.1, x⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal (Submodule.span 𝕜 (Set.range u)) x).mp hx (u p.1)
        (Submodule.subset_span ⟨p.1, rfl⟩)
    simp [HilbertTensor.inner_tmul, hux]
  have hbot : (Submodule.span 𝕜
      (Set.range fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)))ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp
      (Submodule.dense_iff_topologicalClosure_eq_top.mp hd)
  rw [hbot, Submodule.mem_bot] at horth_tensor
  have hnorm : ‖x‖ * ‖y₀‖ = 0 := by simpa using congrArg norm horth_tensor
  exact norm_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_right (norm_ne_zero_iff.mpr hy₀))

/-- Right converse for Riesz bases when `H₂` is complete and `H₁, H₂` are nontrivial. -/
theorem IsRieszBasis.exists_of_tmul_right [CompleteSpace H₂]
    (hb : IsRieszBasis 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B) :
    ∃ A₂ B₂ : ℝ, IsRieszBasis 𝕜 v A₂ B₂ := by
  have hflip : IsRieszBasis 𝕜
      (fun q : ι₂ × ι₁ ↦ HilbertTensor.tmul 𝕜 (v q.1) (u q.2)) A B := by
    have hmap : IsRieszBasis 𝕜
        (fun p : ι₁ × ι₂ ↦ HilbertTensor.commIsometry 𝕜 H₁ H₂
          (HilbertTensor.tmul 𝕜 (u p.1) (v p.2))) A B :=
      (isRieszBasis_map_linearIsometryEquiv_iff (HilbertTensor.commIsometry 𝕜 H₁ H₂)).mpr hb
    simpa [Function.comp_def] using
      (isRieszBasis_comp_equiv_iff (Equiv.prodComm ι₂ ι₁)).mpr hmap
  exact hflip.exists_of_tmul_left

/-- On nontrivial complete Hilbert spaces `H₁` and `H₂`, `p ↦ tmul 𝕜 (u p.1) (v p.2)` is a Riesz
basis of `HilbertTensor 𝕜 H₁ H₂` iff `u` is a Riesz basis of `H₁` and `v` is a Riesz basis of
`H₂`. -/
theorem exists_isRieszBasis_tmul_iff [CompleteSpace H₁] [CompleteSpace H₂] :
    (∃ A B : ℝ, IsRieszBasis 𝕜 (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (u p.1) (v p.2)) A B) ↔
      (∃ A₁ B₁ : ℝ, IsRieszBasis 𝕜 u A₁ B₁) ∧ (∃ A₂ B₂ : ℝ, IsRieszBasis 𝕜 v A₂ B₂) :=
  ⟨fun ⟨_, _, hb⟩ ↦ ⟨hb.exists_of_tmul_left, hb.exists_of_tmul_right⟩,
    fun ⟨⟨A₁, B₁, hb₁⟩, ⟨A₂, B₂, hb₂⟩⟩ ↦ ⟨A₁ * A₂, B₁ * B₂, hb₁.tmul hb₂⟩⟩

end RieszBasisConverse

end RieszTensor

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Redundant `9`-vector `(9 / 4)`-tight tensor frame on
`HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))`, defined as the completed
tensor square of `mercedesBenzFrame`. -/
def mercedesBenzTensorFrame (p : Fin 3 × Fin 3) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
  HilbertTensor.tmul ℂ (mercedesBenzFrame p.1) (mercedesBenzFrame p.2)

/-- Definitional equation for `mercedesBenzTensorFrame`. -/
theorem mercedesBenzTensorFrame_def :
    mercedesBenzTensorFrame = fun p : Fin 3 × Fin 3 ↦
      HilbertTensor.tmul ℂ (mercedesBenzFrame p.1) (mercedesBenzFrame p.2) := by rfl

@[simp, grind =] theorem mercedesBenzTensorFrame_apply (p : Fin 3 × Fin 3) :
    mercedesBenzTensorFrame p =
      HilbertTensor.tmul ℂ (mercedesBenzFrame p.1) (mercedesBenzFrame p.2) := by rfl

/-- The completed tensor square `mercedesBenzTensorFrame` is a `(9 / 4)`-tight frame on
`HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))`. -/
theorem isTightFrame_mercedesBenzTensorFrame :
    IsTightFrame ℂ mercedesBenzTensorFrame (9 / 4) := by
  have h94 : (3 / 2 : ℝ) * (3 / 2) = 9 / 4 := by norm_num
  rw [mercedesBenzTensorFrame_def, ← h94]
  exact isTightFrame_mercedesBenzFrame.tmul isTightFrame_mercedesBenzFrame

/-- The `(9 / 4)`-tight frame `mercedesBenzTensorFrame` is not a Parseval frame. -/
theorem not_isParsevalFrame_mercedesBenzTensorFrame :
    ¬ IsParsevalFrame ℂ mercedesBenzTensorFrame := by
  intro hp
  obtain ⟨_, _, hpx⟩ := isHilbertFrame_iff.mp (isParsevalFrame_iff.mp hp)
  obtain ⟨_, _, htx⟩ :=
    isHilbertFrame_iff.mp (isTightFrame_iff.mp isTightFrame_mercedesBenzTensorFrame)
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z₀ := HilbertTensor.tmul ℂ e₀ e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hz₀ : ‖z₀‖ = 1 := by simp [z₀, he₀]
  have h1 : (∑' p : Fin 3 × Fin 3, ‖⟪mercedesBenzTensorFrame p, z₀⟫_ℂ‖ ^ 2) ≤ 1 := by
    simpa [hz₀] using (hpx z₀).2.2
  have h94 : (9 / 4 : ℝ) ≤ ∑' p : Fin 3 × Fin 3, ‖⟪mercedesBenzTensorFrame p, z₀⟫_ℂ‖ ^ 2 := by
    simpa [hz₀] using (htx z₀).2.1
  linarith

/-- The redundant `(9 / 4)`-tight frame `mercedesBenzTensorFrame` is not a Riesz sequence for any
bounds `A, B : ℝ`. -/
theorem not_isRieszSequence_mercedesBenzTensorFrame (A B : ℝ) :
    ¬ IsRieszSequence ℂ mercedesBenzTensorFrame A B := by
  intro hr
  rw [mercedesBenzTensorFrame_def] at hr
  obtain ⟨⟨A₁, B₁, hr₁⟩, _⟩ := exists_isRieszSequence_tmul_iff.mp ⟨A, B, hr⟩
  exact not_isRieszSequence_mercedesBenzFrame A₁ B₁ hr₁

/-- Sharpness of `[Nontrivial H₂]` in `exists_isHilbertFrame_tmul_iff`: for `H₁ = ℂ` (nontrivial,
complete) and `H₂ = (⊥ : Submodule ℂ ℂ)` (complete `Subsingleton`), the zero families
`u : Unit → ℂ := 0` and `v : Unit → (⊥ : Submodule ℂ ℂ) := 0` give a Parseval (`(1, 1)`-Hilbert)
frame on `HilbertTensor ℂ ℂ (⊥ : Submodule ℂ ℂ)`, even though `u` is not an `(A₁, B₁)`-Hilbert
frame on `ℂ` for any `A₁, B₁ : ℝ`. -/
theorem isParsevalFrame_tmul_zero_bot_and_not_exists_isHilbertFrame :
    IsParsevalFrame ℂ
      (fun p : Unit × Unit ↦
        HilbertTensor.tmul ℂ ((fun _ : Unit ↦ (0 : ℂ)) p.1)
          ((fun _ : Unit ↦ (0 : (⊥ : Submodule ℂ ℂ))) p.2)) ∧
      ¬ ∃ A₁ B₁ : ℝ, IsHilbertFrame ℂ (fun _ : Unit ↦ (0 : ℂ)) A₁ B₁ := by
  have : Subsingleton (HilbertTensor ℂ ℂ (⊥ : Submodule ℂ ℂ)) :=
    HilbertTensor.subsingleton_of_subsingleton_right
  refine ⟨isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun z ↦ ?_⟩), ?_⟩
  · rw [Subsingleton.elim z 0]; simp
  · rintro ⟨A₁, B₁, hf₁⟩
    exact one_ne_zero (hf₁.eq_zero_of_forall_inner_eq_zero (x := (1 : ℂ)) fun _ ↦ by simp)

/-- Infinite-dimensional redundant non-tight tensor frame witness on
`HilbertTensor 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2)`: augmenting the standard Hilbert
basis of `ℓ²(ℕ, 𝕜)` by duplicating the `0`-th basis vector yields a `(1, 4)`-Hilbert frame on the
completed tensor square that is neither tight nor a Riesz sequence. -/
theorem exists_redundant_hilbertFrame_tmul_lp_nat (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (u : Unit ⊕ ℕ → lp (fun _ : ℕ ↦ 𝕜) 2),
      IsHilbertFrame 𝕜 u 1 2 ∧
      IsHilbertFrame 𝕜
        (fun p : (Unit ⊕ ℕ) × (Unit ⊕ ℕ) ↦ HilbertTensor.tmul 𝕜 (u p.1) (u p.2)) 1 4 ∧
      (∀ A : ℝ, ¬ IsTightFrame 𝕜
        (fun p : (Unit ⊕ ℕ) × (Unit ⊕ ℕ) ↦ HilbertTensor.tmul 𝕜 (u p.1) (u p.2)) A) ∧
      (∀ A B : ℝ, ¬ IsRieszSequence 𝕜
        (fun p : (Unit ⊕ ℕ) × (Unit ⊕ ℕ) ↦ HilbertTensor.tmul 𝕜 (u p.1) (u p.2)) A B) := by
  let b : HilbertBasis ℕ 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := HilbertBasis.ofRepr (.refl 𝕜 _)
  have : Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    ⟨⟨b 0, 0, fun h ↦ by simpa [h] using b.orthonormal.1 0⟩⟩
  let u : Unit ⊕ ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := Sum.elim (fun _ ↦ b 0) b
  obtain ⟨_, _, hbx⟩ := isHilbertFrame_iff.mp (isParsevalFrame_iff.mp b.isParsevalFrame)
  have hhasSum_u : ∀ x : lp (fun _ : ℕ ↦ 𝕜) 2,
      HasSum (fun o : Unit ⊕ ℕ ↦ ‖⟪u o, x⟫_𝕜‖ ^ 2) (‖⟪b 0, x⟫_𝕜‖ ^ 2 + ‖x‖ ^ 2) := fun x ↦ by
    have hs_nat := (hbx x).1
    have htsum_nat : (∑' n : ℕ, ‖⟪b n, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 :=
      le_antisymm (by simpa using (hbx x).2.2) (by simpa using (hbx x).2.1)
    have h_inl : HasSum ((fun o : Unit ⊕ ℕ ↦ ‖⟪u o, x⟫_𝕜‖ ^ 2) ∘ Sum.inl) (‖⟪b 0, x⟫_𝕜‖ ^ 2) := by
      simp [Function.comp_def, u]
    have h_inr : HasSum ((fun o : Unit ⊕ ℕ ↦ ‖⟪u o, x⟫_𝕜‖ ^ 2) ∘ Sum.inr) (‖x‖ ^ 2) := by
      simpa [Function.comp_def, u, htsum_nat] using hs_nat.hasSum
    exact h_inl.sum h_inr
  have hu_frame : IsHilbertFrame 𝕜 u 1 2 := by
    refine isHilbertFrame_iff.mpr ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩
    have hs_nat := (hbx x).1
    have htsum_nat : (∑' n : ℕ, ‖⟪b n, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 :=
      le_antisymm (by simpa using (hbx x).2.2) (by simpa using (hbx x).2.1)
    have hb0_le : ‖⟪b 0, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← htsum_nat]
      exact hs_nat.le_tsum 0 fun _ _ ↦ sq_nonneg _
    have htsum_opt := (hhasSum_u x).tsum_eq
    exact ⟨(hhasSum_u x).summable, by rw [htsum_opt]; linarith [sq_nonneg ‖⟪b 0, x⟫_𝕜‖],
      by rw [htsum_opt]; linarith⟩
  have htu_frame : IsHilbertFrame 𝕜
      (fun p : (Unit ⊕ ℕ) × (Unit ⊕ ℕ) ↦ HilbertTensor.tmul 𝕜 (u p.1) (u p.2)) 1 4 := by
    have h1 : (1 : ℝ) * 1 = 1 := mul_one 1
    have h4 : (2 : ℝ) * 2 = 4 := by norm_num
    rw [← h1, ← h4]
    exact hu_frame.tmul hu_frame
  refine ⟨u, hu_frame, htu_frame, fun A ht ↦ ?_, fun A B hr ↦ ?_⟩
  · obtain ⟨A₁, ht₁⟩ := ht.exists_of_tmul_left
    obtain ⟨_, _, ht₁x⟩ := isHilbertFrame_iff.mp (isTightFrame_iff.mp ht₁)
    have h0_norm : ‖b 0‖ = 1 := b.orthonormal.1 0
    have h1_norm : ‖b 1‖ = 1 := b.orthonormal.1 1
    have hval0 : (∑' o : Unit ⊕ ℕ, ‖⟪u o, b 0⟫_𝕜‖ ^ 2) = 2 := by
      rw [(hhasSum_u (b 0)).tsum_eq, inner_self_eq_norm_sq_to_K, h0_norm]; simp; norm_num
    have hval1 : (∑' o : Unit ⊕ ℕ, ‖⟪u o, b 1⟫_𝕜‖ ^ 2) = 1 := by
      rw [(hhasSum_u (b 1)).tsum_eq, b.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), h1_norm]; simp
    have hle := (ht₁x (b 0)).2.2
    have hge := (ht₁x (b 1)).2.1
    rw [hval0, h0_norm] at hle
    rw [hval1, h1_norm] at hge
    linarith
  · obtain ⟨⟨A₁, B₁, hr₁⟩, _⟩ := exists_isRieszSequence_tmul_iff.mp ⟨A, B, hr⟩
    have heq : u (Sum.inl ()) = u (Sum.inr 0) := rfl
    exact absurd (hr₁.linearIndependent.injective heq) (by simp)
end Witnesses

end InnerProductSpace
