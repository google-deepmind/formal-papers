module

public import PaperLib.Analysis.InnerProductSpace.KreinSpace

/-!
# Weaving Frames in Hilbert and Krein Spaces

Theory of weaving frames in Hilbert spaces (Bemrose, Casazza, Gröchenig, Lammers, and Lynch, 2016)
and in Krein spaces induced by a fundamental symmetry `J : K →L[𝕜] K` (Bhardwaj and Bhandari, 2026),
including woven Bessel families, weaving Krein frame operators, operator-perturbation stability,
`$J$-weaving frames`, and signature-`(1, 1)` separation witnesses.

## Main declarations

- Woven families & Hilbert weaving frames (`InnerProductSpace`): `weaveFamily`,
  `AreHilbertWeavingFrames`, `AreHilbertWeavingFrames.symm`,
  `AreHilbertWeavingFrames.left_isHilbertFrame`, `AreHilbertWeavingFrames.right_isHilbertFrame`,
  `AreHilbertWeavingFrames.isHilbertFrame_weaveFamily`,
  `IsHilbertFrame.areHilbertWeavingFrames_self`.
- Krein weaving frames & fundamental symmetry characterization (`InnerProductSpace`):
  `AreKreinWeavingFrames`, `AreKreinWeavingFrames.symm`,
  `AreKreinWeavingFrames.left_isKreinFrame`, `AreKreinWeavingFrames.right_isKreinFrame`,
  `AreKreinWeavingFrames.isKreinFrame_weaveFamily`, `IsKreinFrame.areKreinWeavingFrames_self`,
  `IsFundamentalSymmetry.areKreinWeavingFrames_iff_areHilbertWeavingFrames`,
  `IsFundamentalSymmetry.areKreinWeavingFrames_iff_map_J`,
  `IsFundamentalSymmetry.areKreinWeavingFrames_iff_areHilbertWeavingFrames_map_J`.
- Woven Bessel families, frame operators, and perturbation stability (`InnerProductSpace`):
  `IsBesselFamily.weaveFamily`, `kreinWeavingFrameCLM`,
  `IsFundamentalSymmetry.hasSum_kreinWeavingFrameCLM`,
  `IsFundamentalSymmetry.kreinAdjoint_kreinWeavingFrameCLM`,
  `IsHilbertFrame.areHilbertWeavingFrames_map_of_opNorm_sub_lt`,
  `IsFundamentalSymmetry.areKreinWeavingFrames_map_of_opNorm_sub_lt`.
- `$J$-weaving frames` (`InnerProductSpace`): `AreJWeavingFrames`, `AreJWeavingFrames.symm`,
  `AreJWeavingFrames.left_isJFrame`, `AreJWeavingFrames.right_isJFrame`,
  `AreJWeavingFrames.isJFrame_weaveFamily`,
  `IsFundamentalSymmetry.exists_uniform_upper_isKreinFrame_of_areJWeavingFrames`,
  `IsFundamentalSymmetry.areKreinWeavingFrames_of_areJWeavingFrames`.
- Non-vacuity and separation witnesses (`InnerProductSpace`): `kreinDiagFinTwoReal`,
  `isFundamentalSymmetry_kreinDiagFinTwoReal`, `kreinStdBasisFinTwoReal`,
  `kreinFlippedBasisFinTwoReal`, `kreinSwappedBasisFinTwoReal`, `kreinNeutralFrameFinTwoReal`,
  `areKreinWeavingFrames_kreinStdBasis_kreinFlippedBasisFinTwoReal`,
  `areJWeavingFrames_kreinStdBasis_kreinFlippedBasisFinTwoReal`,
  `not_areKreinWeavingFrames_kreinStdBasis_kreinSwappedBasisFinTwoReal`,
  `areKreinWeavingFrames_kreinNeutralFrameFinTwoReal`,
  `not_areJWeavingFrames_kreinNeutralFrameFinTwoReal`.

## References

* Avinash Bhardwaj, Animesh Bhandari, *Study of weaving frames in Krein spaces*,
  arXiv:2502.20716 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Woven families -/

section WeaveFamily

variable {α β ι : Type*}

/-- The woven family `(weaveFamily σ z z')_i` equal to `z i` for `i ∈ σ` and `z' i` for `i ∉ σ`. -/
@[expose] def weaveFamily (σ : Set ι) (z z' : ι → α) (i : ι) : α :=
  @ite _ (i ∈ σ) (Classical.propDecidable _) (z i) (z' i)

theorem weaveFamily_def (σ : Set ι) (z z' : ι → α) :
    weaveFamily σ z z' = fun i ↦ @ite _ (i ∈ σ) (Classical.propDecidable _) (z i) (z' i) := rfl

@[simp] theorem weaveFamily_apply_of_mem {σ : Set ι} (z z' : ι → α) {i : ι} (hi : i ∈ σ) :
    weaveFamily σ z z' i = z i :=
  (@ite_eq_left_iff _ (i ∈ σ) (Classical.propDecidable _) (z i) (z' i)).mpr fun h ↦ absurd hi h

@[simp] theorem weaveFamily_apply_of_notMem {σ : Set ι} (z z' : ι → α) {i : ι} (hi : i ∉ σ) :
    weaveFamily σ z z' i = z' i :=
  (@ite_eq_right_iff _ (i ∈ σ) (Classical.propDecidable _) (z i) (z' i)).mpr fun h ↦ absurd h hi

@[simp] theorem weaveFamily_univ (z z' : ι → α) : weaveFamily Set.univ z z' = z := by
  ext i; exact weaveFamily_apply_of_mem z z' (Set.mem_univ i)

@[simp] theorem weaveFamily_empty (z z' : ι → α) : weaveFamily ∅ z z' = z' := by
  ext i; exact weaveFamily_apply_of_notMem z z' (Set.notMem_empty i)

@[simp] theorem weaveFamily_self (σ : Set ι) (z : ι → α) : weaveFamily σ z z = z := by
  ext i; by_cases hi : i ∈ σ
  · exact weaveFamily_apply_of_mem z z hi
  · exact weaveFamily_apply_of_notMem z z hi

theorem weaveFamily_compl (σ : Set ι) (z z' : ι → α) :
    weaveFamily σᶜ z z' = weaveFamily σ z' z := by
  ext i; by_cases hi : i ∈ σ
  · rw [weaveFamily_apply_of_notMem z z' (Set.notMem_compl_iff.mpr hi),
      weaveFamily_apply_of_mem z' z hi]
  · rw [weaveFamily_apply_of_mem z z' (Set.mem_compl hi),
      weaveFamily_apply_of_notMem z' z hi]

theorem weaveFamily_comp_left (f : α → β) (σ : Set ι) (z z' : ι → α) :
    weaveFamily σ (fun i ↦ f (z i)) (fun i ↦ f (z' i)) = fun i ↦ f (weaveFamily σ z z' i) := by
  ext i; by_cases hi : i ∈ σ
  · rw [weaveFamily_apply_of_mem _ _ hi, weaveFamily_apply_of_mem _ _ hi]
  · rw [weaveFamily_apply_of_notMem _ _ hi, weaveFamily_apply_of_notMem _ _ hi]

end WeaveFamily

/-! ### Hilbert and Krein weaving frames -/

section WeavingDefs

variable {𝕜 H K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

variable (𝕜) in
/-- Two families `z, z' : ι → H` are *Hilbert weaving frames* over `𝕜` if there exist uniform
bounds `0 < α ≤ β` such that every woven family `weaveFamily σ z z'` is an `(α, β)`-Hilbert
frame. -/
@[expose] def AreHilbertWeavingFrames (z z' : ι → H) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ σ : Set ι, IsHilbertFrame 𝕜 (weaveFamily σ z z') α β

variable (𝕜) in
theorem areHilbertWeavingFrames_def (z z' : ι → H) :
    AreHilbertWeavingFrames 𝕜 z z' =
      (∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ σ : Set ι, IsHilbertFrame 𝕜 (weaveFamily σ z z') α β) := rfl

@[simp, grind =] theorem areHilbertWeavingFrames_iff {z z' : ι → H} :
    AreHilbertWeavingFrames 𝕜 z z' ↔
      ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ σ : Set ι, IsHilbertFrame 𝕜 (weaveFamily σ z z') α β := Iff.rfl

/-- Symmetry of `AreHilbertWeavingFrames` via complementation `σ ↦ σᶜ`. -/
theorem AreHilbertWeavingFrames.symm {z z' : ι → H} (hw : AreHilbertWeavingFrames 𝕜 z z') :
    AreHilbertWeavingFrames 𝕜 z' z := by
  obtain ⟨α, β, hα, hαβ, hσ⟩ := hw; exact ⟨α, β, hα, hαβ, fun σ ↦ weaveFamily_compl σ z z' ▸ hσ σᶜ⟩

/-- The left family of a Hilbert weaving pair is a Hilbert frame (taking `σ = Set.univ`). -/
theorem AreHilbertWeavingFrames.left_isHilbertFrame {z z' : ι → H}
    (hw : AreHilbertWeavingFrames 𝕜 z z') : ∃ α β : ℝ, IsHilbertFrame 𝕜 z α β := by
  obtain ⟨α, β, _, _, hσ⟩ := hw; exact ⟨α, β, weaveFamily_univ z z' ▸ hσ Set.univ⟩

/-- The right family of a Hilbert weaving pair is a Hilbert frame (taking `σ = ∅`). -/
theorem AreHilbertWeavingFrames.right_isHilbertFrame {z z' : ι → H}
    (hw : AreHilbertWeavingFrames 𝕜 z z') : ∃ α β : ℝ, IsHilbertFrame 𝕜 z' α β := by
  obtain ⟨α, β, _, _, hσ⟩ := hw; exact ⟨α, β, weaveFamily_empty z z' ▸ hσ ∅⟩

/-- Every woven family of a Hilbert weaving pair is a Hilbert frame with uniform bounds. -/
theorem AreHilbertWeavingFrames.isHilbertFrame_weaveFamily {z z' : ι → H}
    (hw : AreHilbertWeavingFrames 𝕜 z z') :
    ∃ α β : ℝ, ∀ σ : Set ι, IsHilbertFrame 𝕜 (weaveFamily σ z z') α β := by
  obtain ⟨α, β, _, _, hσ⟩ := hw; exact ⟨α, β, hσ⟩

/-- Any `(α, β)`-Hilbert frame weaves with itself. -/
theorem IsHilbertFrame.areHilbertWeavingFrames_self {z : ι → H} {α β : ℝ}
    (hf : IsHilbertFrame 𝕜 z α β) : AreHilbertWeavingFrames 𝕜 z z := by
  obtain ⟨hα, hαβ, _⟩ := isHilbertFrame_iff.mp hf
  exact ⟨α, β, hα, hαβ, fun σ ↦ (weaveFamily_self σ z).symm ▸ hf⟩

/-- Two families `z, z' : ι → K` are *Krein weaving frames* for `(K, J)` if there exist uniform
bounds `0 < α ≤ β` such that every woven family `weaveFamily σ z z'` is an `(α, β)`-Krein
frame. -/
@[expose] def AreKreinWeavingFrames (J : K →L[𝕜] K) (z z' : ι → K) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ σ : Set ι, IsKreinFrame J (weaveFamily σ z z') α β

theorem areKreinWeavingFrames_def (J : K →L[𝕜] K) (z z' : ι → K) :
    AreKreinWeavingFrames J z z' =
      (∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ σ : Set ι, IsKreinFrame J (weaveFamily σ z z') α β) := rfl

@[simp, grind =] theorem areKreinWeavingFrames_iff {J : K →L[𝕜] K} {z z' : ι → K} :
    AreKreinWeavingFrames J z z' ↔
      ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ σ : Set ι, IsKreinFrame J (weaveFamily σ z z') α β := Iff.rfl

/-- Symmetry of `AreKreinWeavingFrames` via complementation `σ ↦ σᶜ`. -/
theorem AreKreinWeavingFrames.symm {J : K →L[𝕜] K} {z z' : ι → K}
    (hw : AreKreinWeavingFrames J z z') : AreKreinWeavingFrames J z' z := by
  obtain ⟨α, β, hα, hαβ, hσ⟩ := hw; exact ⟨α, β, hα, hαβ, fun σ ↦ weaveFamily_compl σ z z' ▸ hσ σᶜ⟩

/-- The left family of a Krein weaving pair is a Krein frame (taking `σ = Set.univ`). -/
theorem AreKreinWeavingFrames.left_isKreinFrame {J : K →L[𝕜] K} {z z' : ι → K}
    (hw : AreKreinWeavingFrames J z z') : ∃ α β : ℝ, IsKreinFrame J z α β := by
  obtain ⟨α, β, _, _, hσ⟩ := hw; exact ⟨α, β, weaveFamily_univ z z' ▸ hσ Set.univ⟩

/-- The right family of a Krein weaving pair is a Krein frame (taking `σ = ∅`). -/
theorem AreKreinWeavingFrames.right_isKreinFrame {J : K →L[𝕜] K} {z z' : ι → K}
    (hw : AreKreinWeavingFrames J z z') : ∃ α β : ℝ, IsKreinFrame J z' α β := by
  obtain ⟨α, β, _, _, hσ⟩ := hw; exact ⟨α, β, weaveFamily_empty z z' ▸ hσ ∅⟩

/-- Every woven family of a Krein weaving pair is a Krein frame with uniform bounds. -/
theorem AreKreinWeavingFrames.isKreinFrame_weaveFamily {J : K →L[𝕜] K} {z z' : ι → K}
    (hw : AreKreinWeavingFrames J z z') :
    ∃ α β : ℝ, ∀ σ : Set ι, IsKreinFrame J (weaveFamily σ z z') α β := by
  obtain ⟨α, β, _, _, hσ⟩ := hw; exact ⟨α, β, hσ⟩

/-- Any `(α, β)`-Krein frame weaves with itself. -/
theorem IsKreinFrame.areKreinWeavingFrames_self {J : K →L[𝕜] K} {z : ι → K} {α β : ℝ}
    (hf : IsKreinFrame J z α β) : AreKreinWeavingFrames J z z := by
  obtain ⟨hα, hαβ, _⟩ := isKreinFrame_iff.mp hf
  exact ⟨α, β, hα, hαβ, fun σ ↦ (weaveFamily_self σ z).symm ▸ hf⟩

end WeavingDefs

/-! ### Fundamental symmetry characterization and woven Krein frame operators -/

section FundamentalSymmetryWeaving

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Two families are Krein weaving frames for `(K, J)` if and only if they are Hilbert weaving
frames on `K`. -/
theorem IsFundamentalSymmetry.areKreinWeavingFrames_iff_areHilbertWeavingFrames
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) {z z' : ι → K} :
    AreKreinWeavingFrames J z z' ↔ AreHilbertWeavingFrames 𝕜 z z' := by
  simp only [areKreinWeavingFrames_iff, areHilbertWeavingFrames_iff,
    hJ.isKreinFrame_iff_isHilbertFrame]

/-- Krein weaving is invariant under applying the fundamental symmetry `J` termwise. -/
theorem IsFundamentalSymmetry.areKreinWeavingFrames_iff_map_J
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) {z z' : ι → K} :
    AreKreinWeavingFrames J z z' ↔
      AreKreinWeavingFrames J (fun i ↦ J (z i)) (fun i ↦ J (z' i)) := by
  simp only [areKreinWeavingFrames_iff, weaveFamily_comp_left]
  refine exists_congr fun α ↦ exists_congr fun β ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun σ ↦ ?_
  exact hJ.isKreinFrame_iff_isKreinFrame_map_J

/-- Two families are Krein weaving frames for `(K, J)` if and only if `(J z_i)` and `(J z'_i)`
are Hilbert weaving frames on `K`. -/
theorem IsFundamentalSymmetry.areKreinWeavingFrames_iff_areHilbertWeavingFrames_map_J
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) {z z' : ι → K} :
    AreKreinWeavingFrames J z z' ↔
      AreHilbertWeavingFrames 𝕜 (fun i ↦ J (z i)) (fun i ↦ J (z' i)) :=
  hJ.areKreinWeavingFrames_iff_map_J.trans hJ.areKreinWeavingFrames_iff_areHilbertWeavingFrames

omit [CompleteSpace K] in
/-- Pointwise bound on squared Krein inner products for a woven family. -/
theorem norm_kreinInner_weaveFamily_sq_le (J : K →L[𝕜] K) (σ : Set ι) (z z' : ι → K)
    (x : K) (i : ι) :
    ‖kreinInner J x (weaveFamily σ z z' i)‖ ^ 2 ≤
      ‖kreinInner J x (z i)‖ ^ 2 + ‖kreinInner J x (z' i)‖ ^ 2 := by
  by_cases hi : i ∈ σ
  · rw [weaveFamily_apply_of_mem z z' hi]; exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [weaveFamily_apply_of_notMem z z' hi]; exact le_add_of_nonneg_left (sq_nonneg _)

omit [CompleteSpace K] in
/-- Every woven family `weaveFamily σ z z'` of a `B₁`-Bessel family `z` and a `B₂`-Bessel family
`z'` is a `(B₁ + B₂)`-Bessel family. -/
theorem IsBesselFamily.weaveFamily {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz : IsBesselFamily 𝕜 z B₁) (hz' : IsBesselFamily 𝕜 z' B₂) (σ : Set ι) :
    IsBesselFamily 𝕜 (weaveFamily σ z z') (B₁ + B₂) := by
  rw [isBesselFamily_iff]
  refine ⟨add_nonneg hz.nonneg hz'.nonneg, fun x ↦ ?_⟩
  have hpt : ∀ i : ι,
      ‖⟪InnerProductSpace.weaveFamily σ z z' i, x⟫_𝕜‖ ^ 2 ≤
        ‖⟪z i, x⟫_𝕜‖ ^ 2 + ‖⟪z' i, x⟫_𝕜‖ ^ 2 := fun i ↦ by
    by_cases hi : i ∈ σ
    · rw [weaveFamily_apply_of_mem z z' hi]; exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [weaveFamily_apply_of_notMem z z' hi]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hsum_add : Summable (fun i : ι ↦ ‖⟪z i, x⟫_𝕜‖ ^ 2 + ‖⟪z' i, x⟫_𝕜‖ ^ 2) :=
    (hz.summable x).add (hz'.summable x)
  have hsum : Summable (fun i : ι ↦ ‖⟪InnerProductSpace.weaveFamily σ z z' i, x⟫_𝕜‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hsum_add
  refine ⟨hsum, ?_⟩
  calc (∑' i, ‖⟪InnerProductSpace.weaveFamily σ z z' i, x⟫_𝕜‖ ^ 2)
      ≤ ∑' i, (‖⟪z i, x⟫_𝕜‖ ^ 2 + ‖⟪z' i, x⟫_𝕜‖ ^ 2) :=
        Summable.tsum_le_tsum hpt hsum hsum_add
    _ = (∑' i, ‖⟪z i, x⟫_𝕜‖ ^ 2) + (∑' i, ‖⟪z' i, x⟫_𝕜‖ ^ 2) :=
        (hz.summable x).tsum_add (hz'.summable x)
    _ ≤ B₁ * ‖x‖ ^ 2 + B₂ * ‖x‖ ^ 2 := add_le_add (hz.tsum_le x) (hz'.tsum_le x)
    _ = (B₁ + B₂) * ‖x‖ ^ 2 := by ring

/-- Bounded linear Krein frame operator `S_{J, W_σ(z, z')} : K →L[𝕜] K` of a woven pair of
Bessel families `z` and `z'`. -/
@[expose] def kreinWeavingFrameCLM (J : K →L[𝕜] K) {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz : IsBesselFamily 𝕜 z B₁) (hz' : IsBesselFamily 𝕜 z' B₂) (σ : Set ι) : K →L[𝕜] K :=
  (hz.weaveFamily hz' σ).kreinFrameCLM J

theorem kreinWeavingFrameCLM_def (J : K →L[𝕜] K) {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz : IsBesselFamily 𝕜 z B₁) (hz' : IsBesselFamily 𝕜 z' B₂) (σ : Set ι) :
    kreinWeavingFrameCLM J hz hz' σ = (hz.weaveFamily hz' σ).kreinFrameCLM J := rfl

@[simp, grind =] theorem kreinWeavingFrameCLM_apply (J : K →L[𝕜] K) {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz : IsBesselFamily 𝕜 z B₁) (hz' : IsBesselFamily 𝕜 z' B₂) (σ : Set ι) (x : K) :
    kreinWeavingFrameCLM J hz hz' σ x = (hz.weaveFamily hz' σ).kreinFrameCLM J x := rfl

/-- Unconditional series expansion of the weaving Krein frame operator `kreinWeavingFrameCLM`. -/
theorem IsFundamentalSymmetry.hasSum_kreinWeavingFrameCLM {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz : IsBesselFamily 𝕜 z B₁) (hz' : IsBesselFamily 𝕜 z' B₂) (σ : Set ι) (x : K) :
    HasSum (fun i ↦ kreinInner J x (weaveFamily σ z z' i) • weaveFamily σ z z' i)
      (kreinWeavingFrameCLM J hz hz' σ x) :=
  hJ.hasSum_kreinFrameCLM (hz.weaveFamily hz' σ) x

/-- Krein self-adjointness of the weaving Krein frame operator `kreinWeavingFrameCLM`. -/
theorem IsFundamentalSymmetry.kreinAdjoint_kreinWeavingFrameCLM {J : K →L[𝕜] K}
    (hJ : IsFundamentalSymmetry J) {z z' : ι → K} {B₁ B₂ : ℝ}
    (hz : IsBesselFamily 𝕜 z B₁) (hz' : IsBesselFamily 𝕜 z' B₂) (σ : Set ι) :
    kreinAdjoint J (kreinWeavingFrameCLM J hz hz' σ) = kreinWeavingFrameCLM J hz hz' σ :=
  hJ.kreinAdjoint_kreinFrameCLM (hz.weaveFamily hz' σ)

end FundamentalSymmetryWeaving

/-! ### Operator perturbation stability for Hilbert and Krein weaving frames -/

section PerturbationStability

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Operator-perturbation stability of Hilbert weaving frames: if `z` is an `(α, β)`-Hilbert
frame and `U : K →L[𝕜] K` satisfies `‖id - U‖ ^ 2 < α / β`, then `z` and `(U (z i))` form
Hilbert weaving frames. -/
theorem IsHilbertFrame.areHilbertWeavingFrames_map_of_opNorm_sub_lt
    {z : ι → K} {α β : ℝ} (hf : IsHilbertFrame 𝕜 z α β) (U : K →L[𝕜] K)
    (hU : ‖ContinuousLinearMap.id 𝕜 K - U‖ ^ 2 < α / β) :
    AreHilbertWeavingFrames 𝕜 z (fun i ↦ U (z i)) := by
  obtain ⟨hα, hαβ, hfx⟩ := isHilbertFrame_iff.mp hf
  have hβ : 0 < β := hα.trans_le hαβ
  let δ : ℝ := ‖ContinuousLinearMap.id 𝕜 K - U‖ ^ 2
  have hβδ : β * δ < α := (mul_comm β δ).trans_lt ((lt_div_iff₀ hβ).mp hU)
  let α' : ℝ := (√α - √(β * δ)) ^ 2
  let β' : ℝ := β * (1 + ‖U‖ ^ 2)
  have hdiff_pos : 0 < √α - √(β * δ) :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (mul_nonneg hβ.le (sq_nonneg _)) hβδ)
  have hα'_pos : 0 < α' := sq_pos_of_pos hdiff_pos
  have hα'β' : α' ≤ β' := by
    have h1 : α' ≤ α := by
      have hle : √α - √(β * δ) ≤ √α := sub_le_self _ (Real.sqrt_nonneg _)
      exact (pow_le_pow_left₀ hdiff_pos.le hle 2).trans_eq (Real.sq_sqrt hα.le)
    exact h1.trans (hαβ.trans (le_mul_of_one_le_right hβ.le (le_add_of_nonneg_right (sq_nonneg _))))
  refine ⟨α', β', hα'_pos, hα'β', fun σ ↦ ?_⟩
  let w : ι → K := weaveFamily σ z (fun i ↦ U (z i))
  have hw_upper : ∀ x : K, Summable (fun i ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2) ∧
      (∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2) ≤ β' * ‖x‖ ^ 2 := fun x ↦ by
    have hpt : ∀ i : ι, ‖⟪w i, x⟫_𝕜‖ ^ 2 ≤ ‖⟪z i, x⟫_𝕜‖ ^ 2 + ‖⟪z i, U.adjoint x⟫_𝕜‖ ^ 2 :=
      fun i ↦ by
        by_cases hi : i ∈ σ
        · simp only [w, weaveFamily_apply_of_mem _ _ hi]; exact le_add_of_nonneg_right (sq_nonneg _)
        · simp only [w, weaveFamily_apply_of_notMem _ _ hi, U.adjoint_inner_right]
          exact le_add_of_nonneg_left (sq_nonneg _)
    have hsum1 := hf.isBesselFamily.summable x
    have hsum2 := hf.isBesselFamily.summable (U.adjoint x)
    have hsum : Summable (fun i ↦ ‖⟪w i, x⟫_𝕜‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hsum1.add hsum2)
    have hUadj : ‖U.adjoint x‖ ^ 2 ≤ (‖U‖ * ‖x‖) ^ 2 := by
      have hn : ‖U.adjoint x‖ ≤ ‖U‖ * ‖x‖ := by
        simpa [LinearIsometryEquiv.norm_map] using U.adjoint.le_opNorm x
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    refine ⟨hsum, ?_⟩
    calc (∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2)
        ≤ ∑' i, (‖⟪z i, x⟫_𝕜‖ ^ 2 + ‖⟪z i, U.adjoint x⟫_𝕜‖ ^ 2) :=
          Summable.tsum_le_tsum hpt hsum (hsum1.add hsum2)
      _ = (∑' i, ‖⟪z i, x⟫_𝕜‖ ^ 2) + (∑' i, ‖⟪z i, U.adjoint x⟫_𝕜‖ ^ 2) := hsum1.tsum_add hsum2
      _ ≤ β * ‖x‖ ^ 2 + β * ‖U.adjoint x‖ ^ 2 :=
          add_le_add (hf.isBesselFamily.tsum_le x) (hf.isBesselFamily.tsum_le (U.adjoint x))
      _ ≤ β * ‖x‖ ^ 2 + β * (‖U‖ * ‖x‖) ^ 2 := by gcongr
      _ = β' * ‖x‖ ^ 2 := by simp only [β']; ring
  rw [isHilbertFrame_iff]
  refine ⟨hα'_pos, hα'β', fun x ↦ ⟨(hw_upper x).1, ?_, (hw_upper x).2⟩⟩
  let T : K →L[𝕜] K := (ContinuousLinearMap.id 𝕜 K - U).adjoint
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  let cw : lp (fun _ : ι ↦ 𝕜) 2 :=
    ⟨fun i ↦ ⟪w i, x⟫_𝕜, memℓp_gen (by simpa [h2, Real.rpow_two] using (hw_upper x).1)⟩
  let cz : lp (fun _ : ι ↦ 𝕜) 2 := hf.isBesselFamily.analysisCLM x
  have hcw_sq : ‖cw‖ ^ 2 = ∑' i, ‖⟪w i, x⟫_𝕜‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) cw
    rw [h2] at hn; simpa [Real.rpow_two, cw] using hn
  have hdiff_sq : ‖cz - cw‖ ^ 2 ≤ β * δ * ‖x‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (cz - cw)
    rw [h2] at hn; simp only [Real.rpow_two, FunLike.coe_sub, Pi.sub_apply] at hn
    have hpt : ∀ i : ι, ‖(cz : ι → 𝕜) i - (cw : ι → 𝕜) i‖ ^ 2 ≤ ‖⟪z i, T x⟫_𝕜‖ ^ 2 := fun i ↦ by
      by_cases hi : i ∈ σ
      · simp [cz, cw, w, weaveFamily_apply_of_mem _ _ hi]
      · have hsub : ⟪z i, x⟫_𝕜 - ⟪U (z i), x⟫_𝕜 = ⟪z i, T x⟫_𝕜 := by
          simp only [T, map_sub, ContinuousLinearMap.adjoint_id, sub_apply, id_apply,
            inner_sub_right, U.adjoint_inner_right]
        simp [cz, cw, w, weaveFamily_apply_of_notMem _ _ hi, hsub]
    have hsum_d : Summable (fun i : ι ↦ ‖(cz : ι → 𝕜) i - (cw : ι → 𝕜) i‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hf.isBesselFamily.summable (T x))
    have hTx : ‖T x‖ ^ 2 ≤ δ * ‖x‖ ^ 2 := by
      have hnT : ‖T x‖ ≤ ‖ContinuousLinearMap.id 𝕜 K - U‖ * ‖x‖ :=
        (T.le_opNorm x).trans_eq (by rw [LinearIsometryEquiv.norm_map])
      exact (pow_le_pow_left₀ (norm_nonneg _) hnT 2).trans_eq (mul_pow _ _ 2)
    calc ‖cz - cw‖ ^ 2
        = ∑' i, ‖(cz : ι → 𝕜) i - (cw : ι → 𝕜) i‖ ^ 2 := hn
      _ ≤ ∑' i, ‖⟪z i, T x⟫_𝕜‖ ^ 2 :=
          Summable.tsum_le_tsum hpt hsum_d (hf.isBesselFamily.summable (T x))
      _ ≤ β * ‖T x‖ ^ 2 := hf.isBesselFamily.tsum_le (T x)
      _ ≤ β * (δ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hTx hβ.le
      _ = β * δ * ‖x‖ ^ 2 := by ring
  have hcz_low : √α * ‖x‖ ≤ ‖cz‖ := by
    have hsq : (√α * ‖x‖) ^ 2 ≤ ‖cz‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα.le, hf.isBesselFamily.norm_analysisCLM_apply_sq]
      exact (hfx x).2.1
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hdiff_up : ‖cz - cw‖ ≤ √(β * δ) * ‖x‖ := by
    have hsq : ‖cz - cw‖ ^ 2 ≤ (√(β * δ) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hβ.le (sq_nonneg _))]; exact hdiff_sq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hcw_low : (√α - √(β * δ)) * ‖x‖ ≤ ‖cw‖ := by
    have htri : ‖cz‖ ≤ ‖cw‖ + ‖cz - cw‖ := by simpa using norm_add_le cw (cz - cw)
    nlinarith
  rw [← hcw_sq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hcw_low 2

/-- Operator-perturbation stability of Krein weaving frames: if `z` is an `(α, β)`-Krein frame
and `U : K →L[𝕜] K` satisfies `‖id - U‖ ^ 2 < α / β`, then `z` and `(U (z i))` form Krein
weaving frames. -/
theorem IsFundamentalSymmetry.areKreinWeavingFrames_map_of_opNorm_sub_lt
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) {z : ι → K} {α β : ℝ}
    (hf : IsKreinFrame J z α β) (U : K →L[𝕜] K)
    (hU : ‖ContinuousLinearMap.id 𝕜 K - U‖ ^ 2 < α / β) :
    AreKreinWeavingFrames J z (fun i ↦ U (z i)) :=
  hJ.areKreinWeavingFrames_iff_areHilbertWeavingFrames.mpr
    ((hJ.isKreinFrame_iff_isHilbertFrame.mp hf).areHilbertWeavingFrames_map_of_opNorm_sub_lt U hU)

end PerturbationStability

/-! ### `$J$-weaving frames` -/

section JWeavingFrames

variable {𝕜 K ι : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Two families `z, z' : ι → K` are *`$J$-weaving frames`* for `(K, J)` if every woven family
`weaveFamily σ z z'` (`σ : Set ι`) is a `$J$-frame` for `(K, J)`. -/
@[expose] def AreJWeavingFrames (J : K →L[𝕜] K) (z z' : ι → K) : Prop :=
  ∀ σ : Set ι, IsJFrame J (weaveFamily σ z z')

theorem areJWeavingFrames_def (J : K →L[𝕜] K) (z z' : ι → K) :
    AreJWeavingFrames J z z' = (∀ σ : Set ι, IsJFrame J (weaveFamily σ z z')) := rfl

@[simp, grind =] theorem areJWeavingFrames_iff {J : K →L[𝕜] K} {z z' : ι → K} :
    AreJWeavingFrames J z z' ↔ ∀ σ : Set ι, IsJFrame J (weaveFamily σ z z') := Iff.rfl

/-- Symmetry of `AreJWeavingFrames` via complementation `σ ↦ σᶜ`. -/
theorem AreJWeavingFrames.symm {J : K →L[𝕜] K} {z z' : ι → K} (hw : AreJWeavingFrames J z z') :
    AreJWeavingFrames J z' z := fun σ ↦ weaveFamily_compl σ z z' ▸ hw σᶜ

/-- The left family of a `$J$-weaving` pair is a `$J$-frame` (taking `σ = Set.univ`). -/
theorem AreJWeavingFrames.left_isJFrame {J : K →L[𝕜] K} {z z' : ι → K}
    (hw : AreJWeavingFrames J z z') : IsJFrame J z := weaveFamily_univ z z' ▸ hw Set.univ

/-- The right family of a `$J$-weaving` pair is a `$J$-frame` (taking `σ = ∅`). -/
theorem AreJWeavingFrames.right_isJFrame {J : K →L[𝕜] K} {z z' : ι → K}
    (hw : AreJWeavingFrames J z z') : IsJFrame J z' := weaveFamily_empty z z' ▸ hw ∅

/-- Every woven family of a `$J$-weaving` pair is a `$J$-frame`. -/
theorem AreJWeavingFrames.isJFrame_weaveFamily {J : K →L[𝕜] K} {z z' : ι → K}
    (hw : AreJWeavingFrames J z z') (σ : Set ι) : IsJFrame J (weaveFamily σ z z') := hw σ

/-- Every `$J$-weaving` pair admits a uniform upper frame bound `B > 0` across all subsets
`σ : Set ι`, with each woven family `weaveFamily σ z z'` an `(α, B)`-Krein frame for some
`α > 0`. -/
theorem IsFundamentalSymmetry.exists_uniform_upper_isKreinFrame_of_areJWeavingFrames
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) {z z' : ι → K}
    (hw : AreJWeavingFrames J z z') :
    ∃ B : ℝ, ∀ σ : Set ι, ∃ α : ℝ, IsKreinFrame J (weaveFamily σ z z') α B := by
  obtain ⟨B₁, hz₁⟩ := hw.left_isJFrame.isBesselFamily
  obtain ⟨B₂, hz₂⟩ := hw.right_isJFrame.isBesselFamily
  let B : ℝ := max (B₁ + B₂) 1
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨B, fun σ ↦ ?_⟩
  obtain ⟨α₀, β₀, hf₀⟩ := hJ.exists_isKreinFrame_of_isJFrame (hw σ)
  obtain ⟨hα₀, _, hf₀x⟩ := isKreinFrame_iff.mp hf₀
  let α : ℝ := min α₀ B
  have hα_pos : 0 < α := lt_min hα₀ hB_pos
  have hBσ := (hz₁.weaveFamily hz₂ σ).mono (le_max_left (B₁ + B₂) 1)
  refine ⟨α, ?_⟩
  rw [isKreinFrame_iff]
  refine ⟨hα_pos, min_le_right α₀ B, fun x ↦ ⟨(hf₀x x).1, ?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left α₀ B) (sq_nonneg _)).trans (hf₀x x).2.1
  · have hnorm : ∀ i : ι,
        ‖kreinInner J x (weaveFamily σ z z' i)‖ ^ 2 = ‖⟪weaveFamily σ z z' i, J x⟫_𝕜‖ ^ 2 :=
      fun i ↦ by rw [kreinInner_apply, hJ.inner_left]
    simp_rw [hnorm]
    exact (hBσ.tsum_le (J x)).trans_eq (by rw [hJ.norm_map])

/-- On a finite index set, every `$J$-weaving` pair is a Krein weaving pair with uniform lower
and upper bounds across all subsets `σ : Set ι`. -/
theorem IsFundamentalSymmetry.areKreinWeavingFrames_of_areJWeavingFrames [Finite ι]
    {J : K →L[𝕜] K} (hJ : IsFundamentalSymmetry J) {z z' : ι → K}
    (hw : AreJWeavingFrames J z z') : AreKreinWeavingFrames J z z' := by
  obtain ⟨B, hB⟩ := hJ.exists_uniform_upper_isKreinFrame_of_areJWeavingFrames hw
  let s : Finset (Set ι) := (Set.finite_univ : (Set.univ : Set (Set ι)).Finite).toFinset
  have hs : s.Nonempty := ⟨∅, by simp [s]⟩
  let α : ℝ := s.inf' hs fun σ ↦ Classical.choose (hB σ)
  have hα_pos : 0 < α := (Finset.lt_inf'_iff hs).mpr fun σ _ ↦
    (isKreinFrame_iff.mp (Classical.choose_spec (hB σ))).1
  have hα_le : ∀ σ : Set ι, α ≤ Classical.choose (hB σ) :=
    fun σ ↦ Finset.inf'_le (fun τ ↦ Classical.choose (hB τ)) (by simp [s])
  have hempty_frame := isKreinFrame_iff.mp (Classical.choose_spec (hB ∅))
  refine ⟨α, B, hα_pos, (hα_le ∅).trans hempty_frame.2.1, fun σ ↦ ?_⟩
  obtain ⟨_, hαβσ, hfσx⟩ := isKreinFrame_iff.mp (Classical.choose_spec (hB σ))
  rw [isKreinFrame_iff]
  exact ⟨hα_pos, (hα_le σ).trans hαβσ, fun x ↦ ⟨(hfσx x).1,
    (mul_le_mul_of_nonneg_right (hα_le σ) (sq_nonneg _)).trans (hfσx x).2.1,
    (hfσx x).2.2⟩⟩

end JWeavingFrames

/-! ### Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Signature-`(1, 1)` diagonal fundamental symmetry `diag(1, -1)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def kreinDiagFinTwoReal : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun x ↦ WithLp.toLp 2 ![x 0, -x 1]
     map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
     map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp } :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).mkContinuous 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

@[simp] theorem kreinDiagFinTwoReal_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    kreinDiagFinTwoReal x i = if i = 0 then x 0 else -x 1 := by
  change (WithLp.toLp 2 ![x 0, -x 1] : EuclideanSpace ℝ (Fin 2)) i = _; fin_cases i <;> rfl

/-- `kreinDiagFinTwoReal` is a fundamental symmetry on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFundamentalSymmetry_kreinDiagFinTwoReal : IsFundamentalSymmetry kreinDiagFinTwoReal := by
  refine ⟨?_, by ext x i; fin_cases i <;> simp⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
  change y.ofLp 0 * (kreinDiagFinTwoReal x).ofLp 0 + y.ofLp 1 * (kreinDiagFinTwoReal x).ofLp 1 =
    (kreinDiagFinTwoReal y).ofLp 0 * x.ofLp 0 + (kreinDiagFinTwoReal y).ofLp 1 * x.ofLp 1
  have h : (kreinDiagFinTwoReal x).ofLp 0 = x.ofLp 0 ∧ (kreinDiagFinTwoReal x).ofLp 1 = -x.ofLp 1 ∧
      (kreinDiagFinTwoReal y).ofLp 0 = y.ofLp 0 ∧ (kreinDiagFinTwoReal y).ofLp 1 = -y.ofLp 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; ring

/-- Standard basis `(e₀, e₁)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def kreinStdBasisFinTwoReal : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]

/-- Sign-flipped basis `(e₀, -e₁)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def kreinFlippedBasisFinTwoReal : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, -1]

/-- Swapped basis `(e₁, e₀)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def kreinSwappedBasisFinTwoReal : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 1]
  | 1 => WithLp.toLp 2 ![1, 0]

/-- Neutral frame `((1, 1), (1, -1))` in `(EuclideanSpace ℝ (Fin 2), kreinDiagFinTwoReal)`. -/
@[expose] def kreinNeutralFrameFinTwoReal : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1]
  | 1 => WithLp.toLp 2 ![1, -1]

private lemma isHilbertFrame_weave_std_flipped (σ : Set (Fin 2)) :
    IsHilbertFrame ℝ (weaveFamily σ kreinStdBasisFinTwoReal kreinFlippedBasisFinTwoReal) 1 1 := by
  rw [isHilbertFrame_iff]
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  have hsum :
      (∑' i : Fin 2,
        ‖⟪weaveFamily σ kreinStdBasisFinTwoReal kreinFlippedBasisFinTwoReal i, x⟫_ℝ‖ ^ 2) =
        1 * ‖x‖ ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_mul]
    have h0 : ⟪weaveFamily σ kreinStdBasisFinTwoReal kreinFlippedBasisFinTwoReal 0, x⟫_ℝ = x 0 := by
      by_cases h : (0 : Fin 2) ∈ σ <;>
        simp [h, kreinStdBasisFinTwoReal, kreinFlippedBasisFinTwoReal, PiLp.inner_apply]
    have h1 : ‖⟪weaveFamily σ kreinStdBasisFinTwoReal kreinFlippedBasisFinTwoReal 1, x⟫_ℝ‖ ^ 2 =
        ‖x 1‖ ^ 2 := by
      by_cases h : (1 : Fin 2) ∈ σ <;>
        simp [h, kreinStdBasisFinTwoReal, kreinFlippedBasisFinTwoReal, PiLp.inner_apply]
    rw [h0, h1]
  exact ⟨hsum.ge, hsum.le⟩

/-- `(e₀, e₁)` and `(e₀, -e₁)` form a `(1, 1)`-Krein weaving pair in
`(EuclideanSpace ℝ (Fin 2), kreinDiagFinTwoReal)`. -/
theorem areKreinWeavingFrames_kreinStdBasis_kreinFlippedBasisFinTwoReal :
    AreKreinWeavingFrames kreinDiagFinTwoReal
      kreinStdBasisFinTwoReal kreinFlippedBasisFinTwoReal :=
  isFundamentalSymmetry_kreinDiagFinTwoReal.areKreinWeavingFrames_iff_areHilbertWeavingFrames.mpr
    ⟨1, 1, zero_lt_one, le_rfl, isHilbertFrame_weave_std_flipped⟩

/-- `(e₀, e₁)` and `(e₀, -e₁)` form a `$J$-weaving` pair in
`(EuclideanSpace ℝ (Fin 2), kreinDiagFinTwoReal)`. -/
theorem areJWeavingFrames_kreinStdBasis_kreinFlippedBasisFinTwoReal :
    AreJWeavingFrames kreinDiagFinTwoReal
      kreinStdBasisFinTwoReal kreinFlippedBasisFinTwoReal := by
  intro σ
  have hf := isFundamentalSymmetry_kreinDiagFinTwoReal.isKreinFrame_iff_isHilbertFrame.mpr
    (isHilbertFrame_weave_std_flipped σ)
  refine isFundamentalSymmetry_kreinDiagFinTwoReal.isJFrame_of_isKreinFrame_of_mem_range_proj
    hf (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · refine ⟨weaveFamily σ kreinStdBasisFinTwoReal kreinFlippedBasisFinTwoReal i, ?_⟩
    change kreinPosProj kreinDiagFinTwoReal _ = _
    fin_cases i
    · by_cases h : (0 : Fin 2) ∈ σ <;>
        · ext j; fin_cases j <;>
            simp [kreinPosProj_apply, h, kreinStdBasisFinTwoReal, kreinFlippedBasisFinTwoReal];
            norm_num
    · exfalso; rw [mem_kreinPosSet_iff, kreinInner_apply] at hi
      by_cases h : (1 : Fin 2) ∈ σ <;>
        · simp [h, kreinStdBasisFinTwoReal, kreinFlippedBasisFinTwoReal, PiLp.inner_apply] at hi
          norm_num at hi
  · refine ⟨weaveFamily σ kreinStdBasisFinTwoReal kreinFlippedBasisFinTwoReal i, ?_⟩
    change kreinNegProj kreinDiagFinTwoReal _ = _
    fin_cases i
    · exfalso; rw [mem_kreinNegSet_iff, kreinInner_apply] at hi
      by_cases h : (0 : Fin 2) ∈ σ <;>
        · simp [h, kreinStdBasisFinTwoReal, kreinFlippedBasisFinTwoReal, PiLp.inner_apply] at hi
          norm_num at hi
    · by_cases h : (1 : Fin 2) ∈ σ <;>
        · ext j; fin_cases j <;>
            simp [kreinNegProj_apply, h, kreinStdBasisFinTwoReal, kreinFlippedBasisFinTwoReal];
            norm_num

/-- `(e₀, e₁)` and `(e₁, e₀)` are each Krein (and `$J$-) frames in
`(EuclideanSpace ℝ (Fin 2), kreinDiagFinTwoReal)`, yet fail to weave at `σ = {0}`. -/
theorem not_areKreinWeavingFrames_kreinStdBasis_kreinSwappedBasisFinTwoReal :
    (∃ α β : ℝ, IsKreinFrame kreinDiagFinTwoReal kreinStdBasisFinTwoReal α β) ∧
      (∃ α β : ℝ, IsKreinFrame kreinDiagFinTwoReal kreinSwappedBasisFinTwoReal α β) ∧
      ¬ AreKreinWeavingFrames kreinDiagFinTwoReal
        kreinStdBasisFinTwoReal kreinSwappedBasisFinTwoReal := by
  refine ⟨⟨1, 1, ?_⟩, ⟨1, 1, ?_⟩, fun hw ↦ ?_⟩
  · simpa using isFundamentalSymmetry_kreinDiagFinTwoReal.isKreinFrame_iff_isHilbertFrame.mpr
      (isHilbertFrame_weave_std_flipped Set.univ)
  · rw [isFundamentalSymmetry_kreinDiagFinTwoReal.isKreinFrame_iff_isHilbertFrame,
      isHilbertFrame_iff]
    refine ⟨zero_lt_one, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    have hsum : (∑' i : Fin 2, ‖⟪kreinSwappedBasisFinTwoReal i, x⟫_ℝ‖ ^ 2) = 1 * ‖x‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_mul]
      simp [kreinSwappedBasisFinTwoReal, PiLp.inner_apply, Fin.sum_univ_two, add_comm]
    exact ⟨hsum.ge, hsum.le⟩
  · obtain ⟨α, β, hα, _, hσ⟩ := hw
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hlow := ((isKreinFrame_iff.mp (hσ ({0} : Set (Fin 2)))).2.2 e₁).2.1
    rw [he₁, one_pow, mul_one, tsum_fintype, Fin.sum_univ_two] at hlow
    have h0 : kreinInner kreinDiagFinTwoReal e₁
        (weaveFamily ({0} : Set (Fin 2)) kreinStdBasisFinTwoReal kreinSwappedBasisFinTwoReal 0) =
          0 := by
      rw [kreinInner_apply]; simp [e₁, kreinStdBasisFinTwoReal, PiLp.inner_apply]
    have h1 : kreinInner kreinDiagFinTwoReal e₁
        (weaveFamily ({0} : Set (Fin 2)) kreinStdBasisFinTwoReal kreinSwappedBasisFinTwoReal 1) =
          0 := by
      rw [kreinInner_apply]; simp [e₁, kreinSwappedBasisFinTwoReal, PiLp.inner_apply]
    rw [h0, h1] at hlow; norm_num at hlow; linarith

/-- The neutral frame `((1, 1), (1, -1))` in `(EuclideanSpace ℝ (Fin 2), kreinDiagFinTwoReal)` is a
`(2, 2)`-Krein frame (and thus weaves with itself as a Krein weaving pair). -/
theorem areKreinWeavingFrames_kreinNeutralFrameFinTwoReal :
    IsKreinFrame kreinDiagFinTwoReal kreinNeutralFrameFinTwoReal 2 2 ∧
      AreKreinWeavingFrames kreinDiagFinTwoReal
        kreinNeutralFrameFinTwoReal kreinNeutralFrameFinTwoReal := by
  have hf : IsKreinFrame kreinDiagFinTwoReal kreinNeutralFrameFinTwoReal 2 2 := by
    rw [isFundamentalSymmetry_kreinDiagFinTwoReal.isKreinFrame_iff_isHilbertFrame,
      isHilbertFrame_iff]
    refine ⟨by norm_num, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    have hsum : (∑' i : Fin 2, ‖⟪kreinNeutralFrameFinTwoReal i, x⟫_ℝ‖ ^ 2) = 2 * ‖x‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [kreinNeutralFrameFinTwoReal, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
        conj_trivial, mul_one, mul_neg, Real.norm_eq_abs, sq_abs]; ring
    exact ⟨hsum.ge, hsum.le⟩
  exact ⟨hf, hf.areKreinWeavingFrames_self⟩

/-- The neutral frame `((1, 1), (1, -1))` has empty negative index set `kreinNegSet` and is
therefore neither a `$J$-frame` nor a `$J$-weaving` frame. -/
theorem not_areJWeavingFrames_kreinNeutralFrameFinTwoReal :
    ¬ IsJFrame kreinDiagFinTwoReal kreinNeutralFrameFinTwoReal ∧
      ¬ AreJWeavingFrames kreinDiagFinTwoReal
        kreinNeutralFrameFinTwoReal kreinNeutralFrameFinTwoReal := by
  have hnotJ : ¬ IsJFrame kreinDiagFinTwoReal kreinNeutralFrameFinTwoReal := by
    rintro ⟨B, hz, _, hneg⟩
    have hempty : kreinNegSet kreinDiagFinTwoReal kreinNeutralFrameFinTwoReal = ∅ := by
      ext i; rw [mem_kreinNegSet_iff, kreinInner_apply]
      fin_cases i <;> simp [kreinNeutralFrameFinTwoReal, PiLp.inner_apply, Fin.sum_univ_two]
    have hbot :
        LinearMap.range ((hz.synthesisCLM.comp
          (lpIndicatorProj ℝ (kreinNegSet kreinDiagFinTwoReal kreinNeutralFrameFinTwoReal))) :
          lp (fun _ : Fin 2 ↦ ℝ) 2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ⊥ := by
      rw [hempty, eq_bot_iff]; rintro _ ⟨c, rfl⟩; rw [Submodule.mem_bot]
      have h0 : lpIndicatorProj ℝ (∅ : Set (Fin 2)) c = 0 := by
        ext i; exact lpIndicatorProj_apply_of_notMem ℝ c (Set.notMem_empty i)
      simp [h0]
    rw [hbot] at hneg
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have heq := hneg.2 (Submodule.span ℝ {e₁}) bot_le ?_
    · have hmem : e₁ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
        heq ▸ Submodule.mem_span_singleton_self e₁
      rw [Submodule.mem_bot] at hmem
      have h1 : e₁ 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hmem
      simp [e₁] at h1
    · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hnorm : ‖a • e₁‖ ^ 2 = a ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
      have hkrein : RCLike.re (kreinInner kreinDiagFinTwoReal (a • e₁) (a • e₁)) = -a ^ 2 := by
        rw [kreinInner_apply]; simp [e₁, PiLp.inner_apply, Fin.sum_univ_two, sq]
      rw [hnorm, hkrein, one_mul, neg_neg]
  exact ⟨hnotJ, fun hw ↦ hnotJ hw.left_isJFrame⟩

end Witnesses

end InnerProductSpace
