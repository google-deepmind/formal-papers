module

public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Harmonic
public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Welch

/-!
# Grassmannian Frames, Automatic Spanning, and Planar Line Packing

Unconstrained Grassmannian frames minimizing pairwise coherence among unit-norm frames, the
Grassmannian angle `grassmannianAngle`, compactness attainment and automatic spanning via
sequential orthogonal perturbation, structural Welch/tight-frame bounds and injectivity in dimension
`≥ 2`, the Benedetto--Kolesar planar line-packing theorem in `EuclideanSpace ℝ (Fin 2)`, and
optimal codimension-two real tight-frame coherence via Naimark duality.

## Main declarations

* Grassmannian frames and Grassmannian angle (`PaperLib.FiniteFrame`): `IsGrassmannian`,
  `isGrassmannian_def`, `isGrassmannian_iff`, `IsGrassmannian.isUnitNormFrame`,
  `IsGrassmannian.coherence_le`, `isGrassmannian_comp_linearIsometryEquiv_iff`,
  `isGrassmannian_comp_equiv_iff`, `grassmannianAngle`, `grassmannianAngle_def`,
  `grassmannianAngle_nonneg`, `grassmannianAngle_le_coherence`, `le_grassmannianAngle`,
  `isGrassmannian_iff_coherence_eq_grassmannianAngle`.
* Compactness and automatic spanning (`PaperLib.FiniteFrame`):
  `span_eq_top_of_isMin_coherence_isUnitNorm`, `isUnitNormFrame_of_isMin_coherence_isUnitNorm`,
  `isGrassmannian_iff_isUnitNorm_min`, `exists_isGrassmannian_euclideanSpace`,
  `exists_isGrassmannian`, `grassmannianAngle_mem_image`, `grassmannianAngle_eq_sInf_isUnitNorm`.
* Structural bounds and injectivity (`PaperLib.FiniteFrame`): `welchBound_le_grassmannianAngle`,
  `grassmannianAngle_le_oneGrassmannianCoherence`, `grassmannianAngle_self`,
  `isGrassmannian_iff_orthonormal_of_card_eq_finrank`, `grassmannianAngle_pos_iff`,
  `grassmannianAngle_le_cos_pi_div`, `grassmannianAngle_lt_one`, `IsGrassmannian.norm_inner_lt_one`,
  `IsGrassmannian.injective`, `IsETF.isGrassmannian`, `IsETF.isOneGrassmannian`.
* Planar line packing and codimension-two optimality (`PaperLib.FiniteFrame`):
  `planarHarmonicFrame`, `planarHarmonicFrame_def`, `planarHarmonicFrame_apply_zero`,
  `planarHarmonicFrame_apply_one`, `isUnitNorm_planarHarmonicFrame`, `isTight_planarHarmonicFrame`,
  `isUnitNormTight_planarHarmonicFrame`, `coherence_planarHarmonicFrame`,
  `cos_pi_div_le_coherence_of_finTwo`, `grassmannianAngle_real_two`,
  `oneGrassmannianCoherence_real_two`, `isGrassmannian_planarHarmonicFrame`,
  `isOneGrassmannian_planarHarmonicFrame`, `oneGrassmannianCoherence_real_sub_two`,
  `isOneGrassmannian_naimarkComplement_planarHarmonicFrame`.

## References

* O. Christensen, *An Introduction to Frames and Riesz Bases*, Applied and Numerical Harmonic
  Analysis, Birkhäuser, 2003, doi:10.1007/978-0-8176-8224-8.
* T. Strohmer, R. W. Heath Jr., *Grassmannian frames with applications to coding and communication*,
  Appl. Comput. Harmon. Anal. 14 (2003), no. 3, 257–275,
  doi:10.1016/s1063-5203(03)00023-x.
* P. Xia, S. Zhou, G. B. Giannakis, *Achieving the Welch Bound With Difference Sets*,
  IEEE Trans. Inform. Theory 51 (2005), no. 5, 1900–1907, doi:10.1109/tit.2005.846411.
* M. A. Sustik, J. A. Tropp, I. S. Dhillon, R. W. Heath Jr., *On the existence of equiangular tight
  frames*, Linear Algebra Appl. 426 (2007), no. 2–3, 619–635,
  doi:10.1016/j.laa.2007.05.043.
* S. F. D. Waldron, *An Introduction to Finite Tight Frames*, Applied and Numerical Harmonic
  Analysis, Birkhäuser/Springer, 2018, doi:10.1007/978-0-8176-4815-2.
* Peter G. Casazza, Ian Campbell, Tin T. Tran, *The core of a Grassmannian frame*,
  arXiv:2202.07062 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace PaperLib.FiniteFrame

open _root_.FiniteFrame

/-! ### Grassmannian Frames and the Grassmannian Angle -/

section Grassmannian

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A unit-norm frame `Φ : ι → E` over `𝕜` is Grassmannian if it minimizes `coherence 𝕜` among all
unit-norm frames in `ι → E`. -/
def IsGrassmannian (Φ : ι → E) : Prop :=
  IsUnitNormFrame 𝕜 Φ ∧ ∀ Ψ : ι → E, IsUnitNormFrame 𝕜 Ψ → coherence 𝕜 Φ ≤ coherence 𝕜 Ψ

variable (𝕜) in
/-- Definitional equation for `PaperLib.FiniteFrame.IsGrassmannian`. -/
theorem isGrassmannian_def (Φ : ι → E) :
    IsGrassmannian 𝕜 Φ =
      (IsUnitNormFrame 𝕜 Φ ∧ ∀ Ψ : ι → E, IsUnitNormFrame 𝕜 Ψ → coherence 𝕜 Φ ≤ coherence 𝕜 Ψ) :=
  by rfl

/-- Characterization of `PaperLib.FiniteFrame.IsGrassmannian`. -/
@[grind =]
theorem isGrassmannian_iff {Φ : ι → E} :
    IsGrassmannian 𝕜 Φ ↔
      IsUnitNormFrame 𝕜 Φ ∧ ∀ Ψ : ι → E, IsUnitNormFrame 𝕜 Ψ → coherence 𝕜 Φ ≤ coherence 𝕜 Ψ :=
  Iff.rfl

/-- Every Grassmannian frame is a unit-norm frame. -/
theorem IsGrassmannian.isUnitNormFrame {Φ : ι → E} (h : IsGrassmannian 𝕜 Φ) :
    IsUnitNormFrame 𝕜 Φ := h.1

/-- Every Grassmannian frame has coherence at most that of any unit-norm frame on the same carrier.
-/
theorem IsGrassmannian.coherence_le {Φ : ι → E} (h : IsGrassmannian 𝕜 Φ)
    {Ψ : ι → E} (hΨ : IsUnitNormFrame 𝕜 Ψ) :
    coherence 𝕜 Φ ≤ coherence 𝕜 Ψ := h.2 Ψ hΨ

/-- Being Grassmannian is invariant under composition with any `𝕜`-linear isometric equivalence. -/
theorem isGrassmannian_comp_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsGrassmannian 𝕜 (fun i ↦ U (Φ i)) ↔ IsGrassmannian 𝕜 Φ := by
  simp only [isGrassmannian_iff, isUnitNormFrame_comp_linearIsometryEquiv_iff,
    coherence_comp_linearIsometryEquiv]
  refine and_congr_right fun _ ↦ ⟨fun h Ψ hΨ ↦ ?_, fun h Θ hΘ ↦ ?_⟩
  · have hU := h (fun i ↦ U (Ψ i)) ((isUnitNormFrame_comp_linearIsometryEquiv_iff U Ψ).mpr hΨ)
    rwa [coherence_comp_linearIsometryEquiv] at hU
  · have hU := h (fun i ↦ U.symm (Θ i))
      ((isUnitNormFrame_comp_linearIsometryEquiv_iff U.symm Θ).mpr hΘ)
    rwa [coherence_comp_linearIsometryEquiv] at hU

/-- Being Grassmannian is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isGrassmannian_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) (Φ : ι → E) :
    IsGrassmannian 𝕜 (Φ ∘ σ) ↔ IsGrassmannian 𝕜 Φ := by
  simp only [isGrassmannian_iff, isUnitNormFrame_comp_equiv_iff, coherence_comp_equiv]
  refine and_congr_right fun _ ↦ ⟨fun h Ψ hΨ ↦ ?_, fun h Θ hΘ ↦ ?_⟩
  · have hσ := h (Ψ ∘ σ) ((isUnitNormFrame_comp_equiv_iff σ Ψ).mpr hΨ)
    rwa [coherence_comp_equiv] at hσ
  · have hσ := h (Θ ∘ σ.symm) ((isUnitNormFrame_comp_equiv_iff σ.symm Θ).mpr hΘ)
    rwa [coherence_comp_equiv] at hσ

end Grassmannian

section GrassmannianAngle

/-- Grassmannian coherence `α_{m, d}(𝕜) = sInf (coherence 𝕜 '' unitNormFrameSet 𝕜 (Fin m)
(EuclideanSpace 𝕜 (Fin d)))`. -/
def grassmannianAngle (𝕜 : Type*) (m d : ℕ) [RCLike 𝕜] : ℝ :=
  sInf (coherence 𝕜 '' unitNormFrameSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d)))

/-- Definitional equation for `PaperLib.FiniteFrame.grassmannianAngle`. -/
theorem grassmannianAngle_def (𝕜 : Type*) (m d : ℕ) [RCLike 𝕜] :
    grassmannianAngle 𝕜 m d =
      sInf (coherence 𝕜 '' unitNormFrameSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d))) := by rfl

/-- The Grassmannian coherence `grassmannianAngle 𝕜 m d` is nonnegative. -/
theorem grassmannianAngle_nonneg (𝕜 : Type*) (m d : ℕ) [RCLike 𝕜] :
    0 ≤ grassmannianAngle 𝕜 m d :=
  Real.sInf_nonneg fun _ ⟨Φ, _, hΦ⟩ ↦ hΦ ▸ coherence_nonneg Φ

private lemma bddBelow_image_coherence_unitNormFrameSet (𝕜 : Type*) (m d : ℕ) [RCLike 𝕜] :
    BddBelow (coherence 𝕜 '' unitNormFrameSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d))) :=
  ⟨0, fun _ ⟨Φ, _, hΦ⟩ ↦ hΦ ▸ coherence_nonneg Φ⟩

private lemma exists_unitNormFrame_eq_coherence {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    {Φ : Fin (Fintype.card ι) → EuclideanSpace 𝕜 (Fin (finrank 𝕜 E))}
    (hΦ : IsUnitNormFrame 𝕜 Φ) :
    ∃ Ψ : ι → E, IsUnitNormFrame 𝕜 Ψ ∧ coherence 𝕜 Ψ = coherence 𝕜 Φ := by
  let U : EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)) ≃ₗᵢ[𝕜] E := (stdOrthonormalBasis 𝕜 E).repr.symm
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨(fun k ↦ U (Φ k)) ∘ e, ?_, ?_⟩
  · rwa [isUnitNormFrame_comp_equiv_iff e, isUnitNormFrame_comp_linearIsometryEquiv_iff U]
  · rw [coherence_comp_equiv e, coherence_comp_linearIsometryEquiv U]

private lemma exists_unitNormFrame_euclideanSpace_eq_coherence {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    {Φ : ι → E} (hΦ : IsUnitNormFrame 𝕜 Φ) :
    ∃ Ψ : Fin (Fintype.card ι) → EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)),
      IsUnitNormFrame 𝕜 Ψ ∧ coherence 𝕜 Ψ = coherence 𝕜 Φ := by
  let U : E ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 E)) := (stdOrthonormalBasis 𝕜 E).repr
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨(fun i ↦ U (Φ i)) ∘ e, ?_, ?_⟩
  · rwa [isUnitNormFrame_comp_equiv_iff e, isUnitNormFrame_comp_linearIsometryEquiv_iff U]
  · rw [coherence_comp_equiv e, coherence_comp_linearIsometryEquiv U]

private lemma nonempty_unitNormFrameSet_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ}
    (hd : 1 ≤ d) (hdm : d ≤ m) :
    (unitNormFrameSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d))).Nonempty := by
  obtain ⟨Φ, hΦ⟩ := nonempty_funtfSet_euclideanSpace 𝕜 hd hdm
  exact ⟨Φ, funtfSet_subset_unitNormFrameSet hΦ⟩

/-- Every unit-norm frame `Φ : ι → E` in a finite-dimensional space has coherence at least
`grassmannianAngle 𝕜 (Fintype.card ι) (finrank 𝕜 E)`. -/
theorem grassmannianAngle_le_coherence {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    {Φ : ι → E} (hΦ : IsUnitNormFrame 𝕜 Φ) :
    grassmannianAngle 𝕜 (Fintype.card ι) (finrank 𝕜 E) ≤ coherence 𝕜 Φ := by
  obtain ⟨Ψ, hΨ, hcoh⟩ := exists_unitNormFrame_euclideanSpace_eq_coherence hΦ
  rw [grassmannianAngle_def]
  exact csInf_le (bddBelow_image_coherence_unitNormFrameSet 𝕜 _ _)
    ⟨Ψ, mem_unitNormFrameSet_iff.mpr hΨ, hcoh⟩

/-- When `1 ≤ d ≤ m`, any lower bound `c ≤ coherence 𝕜 Φ` valid for all unit-norm frames
`Φ : Fin m → EuclideanSpace 𝕜 (Fin d)` passes to `c ≤ grassmannianAngle 𝕜 m d`. -/
theorem le_grassmannianAngle {𝕜 : Type*} [RCLike 𝕜] {m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) {c : ℝ}
    (hc : ∀ Φ : Fin m → EuclideanSpace 𝕜 (Fin d), IsUnitNormFrame 𝕜 Φ → c ≤ coherence 𝕜 Φ) :
    c ≤ grassmannianAngle 𝕜 m d := by
  rw [grassmannianAngle_def]
  refine le_csInf ((nonempty_unitNormFrameSet_euclideanSpace 𝕜 hd hdm).image _) ?_
  rintro _ ⟨Φ, hΦ, rfl⟩
  exact hc Φ (mem_unitNormFrameSet_iff.mp hΦ)

/-- Whenever `1 ≤ finrank 𝕜 E ≤ Fintype.card ι`, a family `Φ : ι → E` is Grassmannian if and only
if it is a unit-norm frame attaining `grassmannianAngle 𝕜 (Fintype.card ι) (finrank 𝕜 E)`. -/
theorem isGrassmannian_iff_coherence_eq_grassmannianAngle {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 1 ≤ finrank 𝕜 E) (hdm : finrank 𝕜 E ≤ Fintype.card ι) (Φ : ι → E) :
    IsGrassmannian 𝕜 Φ ↔
      IsUnitNormFrame 𝕜 Φ ∧
        coherence 𝕜 Φ = grassmannianAngle 𝕜 (Fintype.card ι) (finrank 𝕜 E) := by
  rw [isGrassmannian_iff]
  refine and_congr_right fun hΦ ↦ ⟨fun hmin ↦ ?_, fun heq Ψ hΨ ↦ ?_⟩
  · refine le_antisymm ?_ (grassmannianAngle_le_coherence hΦ)
    refine le_grassmannianAngle hd hdm fun Ψ hΨ ↦ ?_
    obtain ⟨Ψ', hΨ', hcoh⟩ := exists_unitNormFrame_eq_coherence (E := E) (ι := ι) hΨ
    exact (hmin Ψ' hΨ').trans_eq hcoh
  · exact heq.symm ▸ grassmannianAngle_le_coherence hΨ

end GrassmannianAngle

/-! ### Compactness Attainment and Automatic Spanning -/

section PackingSpanning

private lemma isCompact_isUnitNorm {E ι : Type*} [NormedAddCommGroup E] [ProperSpace E] :
    IsCompact {Φ : ι → E | IsUnitNorm Φ} := by
  have heq : {Φ : ι → E | IsUnitNorm Φ} = Set.univ.pi fun _ : ι ↦ Metric.sphere (0 : E) 1 := by
    ext Φ
    simp only [Set.mem_ofPred_eq, isUnitNorm_iff, Set.mem_pi, Set.mem_univ,
      Metric.mem_sphere, dist_zero_right, forall_true_left]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : E) 1

private lemma nonempty_isUnitNorm {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (hd : 0 < finrank 𝕜 E) :
    ({Φ : ι → E | IsUnitNorm Φ}).Nonempty := by
  let u : E := stdOrthonormalBasis 𝕜 E ⟨0, hd⟩
  have hu : ‖u‖ = 1 := (stdOrthonormalBasis 𝕜 E).orthonormal.norm_eq_one ⟨0, hd⟩
  exact ⟨fun _ ↦ u, isUnitNorm_iff.mpr fun _ ↦ hu⟩

private lemma isFrame_of_span_range_eq_top {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι] {Φ : ι → E}
    (hspan : Submodule.span 𝕜 (Set.range Φ) = ⊤) :
    IsFrame 𝕜 Φ := by
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  by_cases hd0 : finrank 𝕜 E = 0
  · have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hd0
    refine isFrame_iff.mpr ⟨1, 1, hasBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    simp
  · have hd : 0 < finrank 𝕜 E := Nat.pos_of_ne_zero hd0
    let S : Set E := Metric.sphere (0 : E) 1
    have hS_comp : IsCompact S := isCompact_sphere (0 : E) 1
    have hS_ne : S.Nonempty := by
      let u : E := stdOrthonormalBasis 𝕜 E ⟨0, hd⟩
      have hu : ‖u‖ = 1 := (stdOrthonormalBasis 𝕜 E).orthonormal.norm_eq_one ⟨0, hd⟩
      exact ⟨u, by simpa [S] using hu⟩
    let q : E → ℝ := fun x ↦ ∑ i : ι, ‖⟪Φ i, x⟫_𝕜‖ ^ 2
    have hq_cont : Continuous q := by fun_prop
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
    obtain ⟨x₁, hx₁S, hx₁_max⟩ := hS_comp.exists_isMaxOn hS_ne hq_cont.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [S] using hx₀S
    have hA_pos : 0 < q x₀ := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hzero ↦ ?_
      have hzero' : ∑ i : ι, ‖⟪Φ i, x₀⟫_𝕜‖ ^ 2 = 0 := hzero.symm
      have horth : ∀ i : ι, ⟪Φ i, x₀⟫_𝕜 = 0 := fun i ↦ by
        have hi : ‖⟪Φ i, x₀⟫_𝕜‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero' i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      have hmem : x₀ ∈ Submodule.span 𝕜 (Set.range Φ) := by rw [hspan]; trivial
      have hxx : ⟪x₀, x₀⟫_𝕜 = 0 := by
        refine Submodule.span_induction (p := fun w _ ↦ ⟪w, x₀⟫_𝕜 = 0) ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hmem
        rintro z ⟨i, rfl⟩
        exact horth i
      have hx₀0 : x₀ = 0 := inner_self_eq_zero.mp hxx
      rw [hx₀0, norm_zero] at hx₀_norm
      exact zero_ne_one hx₀_norm
    refine isFrame_iff.mpr ⟨q x₀, q x₁, hasBounds_iff.mpr ⟨hA_pos, hx₀_min hx₁S, fun x ↦ ?_⟩⟩
    by_cases hx0 : x = 0
    · subst hx0
      simp [q]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have huS : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hq_scale : q u = (‖x‖ ^ 2)⁻¹ * q x := by
        dsimp [q, u]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos),
          mul_pow, inv_pow]
      have hlo' : q x₀ ≤ (‖x‖ ^ 2)⁻¹ * q x := hq_scale ▸ (hx₀_min huS)
      have hhi' : (‖x‖ ^ 2)⁻¹ * q x ≤ q x₁ := hq_scale ▸ (hx₁_max huS)
      have hlo := (le_inv_mul_iff₀ (sq_pos_of_pos hx_pos)).mp hlo'
      have hhi := (inv_mul_le_iff₀ (sq_pos_of_pos hx_pos)).mp hhi'
      exact ⟨by linarith, by linarith⟩

private lemma exists_unit_mem_orthogonal_of_ne_top {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {V : Submodule 𝕜 E} (hV : V ≠ ⊤) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ v ∈ V, ⟪u, v⟫_𝕜 = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have horth : Vᗮ ≠ ⊥ := by
    intro hbot
    apply hV
    have htop : V ⊔ Vᗮ = ⊤ := V.sup_orthogonal_of_hasOrthogonalProjection
    rwa [hbot, sup_bot_eq] at htop
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  refine ⟨((‖u₀‖⁻¹ : ℝ) : 𝕜) • u₀, ?_, fun v hv ↦ ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hu₀_pos),
      inv_mul_cancel₀ hu₀_pos.ne']
  · rw [inner_smul_left, ← inner_conj_symm u₀ v, (V.mem_orthogonal u₀).mp hu₀_mem v hv,
      map_zero, mul_zero]

private lemma exists_strict_coherence_prefix {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {m : ℕ} {φ : Fin m → E} (hφ : IsUnitNorm φ)
    {u : E} (hu : ‖u‖ = 1) (horth : ∀ j : Fin m, ⟪u, φ j⟫_𝕜 = 0)
    (hc_pos : 0 < coherence 𝕜 φ) :
    ∀ r : ℕ, r ≤ m →
      ∃ Ψ : Fin m → E,
        IsUnitNorm Ψ ∧
        (∀ j : Fin m, r ≤ j.val → Ψ j = φ j) ∧
        (∀ i j : Fin m, i ≠ j → (i.val < r ∨ j.val < r) →
          ‖⟪Ψ i, Ψ j⟫_𝕜‖ < coherence 𝕜 φ) := by
  classical
  intro r
  induction r with
  | zero =>
      intro _
      exact ⟨φ, hφ, fun _ _ ↦ rfl, fun _ _ _ h ↦ by omega⟩
  | succ r ih =>
      intro hr_le
      obtain ⟨Ψ, hΨ_unit, hΨ_tail, hΨ_lt⟩ := ih (Nat.le_of_succ_le hr_le)
      have hr_lt : r < m := hr_le
      let k : Fin m := ⟨r, hr_lt⟩
      have hΨk : Ψ k = φ k := hΨ_tail k le_rfl
      let c : ℝ := coherence 𝕜 φ
      have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin m, i.val < r → ‖⟪Ψ i, φ k⟫_𝕜‖ ≤ c - δ := by
        by_cases hr0 : r = 0
        · exact ⟨c, hc_pos, fun i hi ↦ by omega⟩
        · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
          let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < r
          have hS : S.Nonempty := ⟨⟨0, lt_trans hr_pos hr_lt⟩, by simp [S, hr_pos]⟩
          let M : ℝ := S.sup' hS fun i ↦ ‖⟪Ψ i, φ k⟫_𝕜‖
          have hM_lt : M < c := (Finset.sup'_lt_iff hS).mpr fun i hi ↦ by
            have hi_lt : i.val < r := (Finset.mem_filter.mp hi).2
            have hik : i ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl r hi_lt
            rw [← hΨk]
            exact hΨ_lt i k hik (Or.inl hi_lt)
          refine ⟨c - M, sub_pos.mpr hM_lt, fun i hi ↦ ?_⟩
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have hle : ‖⟪Ψ i, φ k⟫_𝕜‖ ≤ M := Finset.le_sup' (fun j ↦ ‖⟪Ψ j, φ k⟫_𝕜‖) hiS
          linarith
      obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ
      let ε : ℝ := min (1 / 2 : ℝ) (δ / 4)
      have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε_half : ε ≤ 1 / 2 := min_le_left _ _
      have hε_δ : ε ≤ δ / 4 := min_le_right _ _
      have h1ε_pos : 0 < 1 - ε ^ 2 := by nlinarith
      let s : ℝ := Real.sqrt (1 - ε ^ 2)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt h1ε_pos.le
      have hs_lt_one : s < 1 := by
        rw [show s = Real.sqrt (1 - ε ^ 2) from rfl, Real.sqrt_lt' (by norm_num)]
        nlinarith
      have hs_ge : 1 - ε ^ 2 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
      let ψ : E := (s : 𝕜) • φ k + (ε : 𝕜) • u
      have hnorm_lin : ∀ a b : ℝ, ‖(a : 𝕜) • φ k + (b : 𝕜) • u‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
        have hku : ⟪(a : 𝕜) • φ k, (b : 𝕜) • u⟫_𝕜 = 0 := by
          rw [inner_smul_left, inner_smul_right, ← inner_conj_symm (φ k) u, horth k, map_zero,
            mul_zero, mul_zero]
        rw [norm_add_sq (𝕜 := 𝕜), hku, map_zero, mul_zero, add_zero, norm_smul, norm_smul,
          RCLike.norm_ofReal, RCLike.norm_ofReal, hφ.norm_eq k, hu, mul_one, mul_one,
          sq_abs, sq_abs]
      have hψ_unit : ‖ψ‖ = 1 := by
        have hsq : ‖ψ‖ ^ 2 = 1 := by
          rw [hnorm_lin s ε, hs_sq]
          ring
        nlinarith [norm_nonneg ψ]
      have hψ_diff : ‖ψ - φ k‖ < δ := by
        have hsub : ψ - φ k = ((s - 1 : ℝ) : 𝕜) • φ k + (ε : 𝕜) • u := by
          rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
          dsimp [ψ]
          abel
        have hsq : ‖ψ - φ k‖ ^ 2 < δ ^ 2 := by
          rw [hsub, hnorm_lin (s - 1) ε]
          nlinarith [hs_sq, hs_ge]
        nlinarith [norm_nonneg (ψ - φ k)]
      let Ψ' : Fin m → E := fun i ↦ if i = k then ψ else Ψ i
      have hΨ'_unit : IsUnitNorm Ψ' := isUnitNorm_iff.mpr fun i ↦ by
        dsimp [Ψ']
        split_ifs
        · exact hψ_unit
        · exact hΨ_unit.norm_eq i
      have hΨ'_tail : ∀ j : Fin m, r + 1 ≤ j.val → Ψ' j = φ j := fun j hj ↦ by
        have hjk : j ≠ k := fun h ↦ by subst h; exact Nat.not_succ_le_self r hj
        dsimp [Ψ']
        rw [ite_eq_right (fun h ↦ absurd h hjk)]
        exact hΨ_tail j (Nat.le_of_succ_le hj)
      have hleft_lt : ∀ i : Fin m, i.val < r → ‖⟪Ψ i, ψ⟫_𝕜‖ < c := fun i hi ↦ by
        have hadd : ⟪Ψ i, ψ⟫_𝕜 = ⟪Ψ i, φ k⟫_𝕜 + ⟪Ψ i, ψ - φ k⟫_𝕜 := by
          rw [← inner_add_right, add_sub_cancel]
        have htri : ‖⟪Ψ i, ψ⟫_𝕜‖ ≤ ‖⟪Ψ i, φ k⟫_𝕜‖ + ‖⟪Ψ i, ψ - φ k⟫_𝕜‖ := by
          rw [hadd]
          exact norm_add_le _ _
        have hcs : ‖⟪Ψ i, ψ - φ k⟫_𝕜‖ ≤ ‖ψ - φ k‖ := by
          simpa only [hΨ_unit.norm_eq i, one_mul] using norm_inner_le_norm (Ψ i) (ψ - φ k)
        linarith [hδ_le i hi]
      have hright_lt : ∀ j : Fin m, r < j.val → ‖⟪ψ, φ j⟫_𝕜‖ < c := fun j hj ↦ by
        have hkj : k ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl r hj
        have hinner : ⟪ψ, φ j⟫_𝕜 = (s : 𝕜) * ⟪φ k, φ j⟫_𝕜 := by
          dsimp [ψ]
          rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_ofReal,
            RCLike.conj_ofReal, horth j, mul_zero, add_zero]
        rw [hinner, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hs_nn]
        have hle : ‖⟪φ k, φ j⟫_𝕜‖ ≤ c := norm_inner_le_coherence φ hkj
        exact ((mul_le_mul_of_nonneg_left hle hs_nn).trans_lt
          (mul_lt_mul_of_pos_right hs_lt_one hc_pos)).trans_eq (one_mul c)
      have hlt_fst : ∀ i j : Fin m, i ≠ j → i.val < r + 1 → ‖⟪Ψ' i, Ψ' j⟫_𝕜‖ < c := by
        intro i j hij hi
        by_cases hik : i = k
        · subst hik
          by_cases hjr : j.val < r
          · dsimp [Ψ']
            rw [ite_eq_left rfl, ite_eq_right (fun h ↦ absurd h hij.symm), norm_inner_symm]
            exact hleft_lt j hjr
          · have hjgt : r < j.val := by
              have hne_val : j.val ≠ r := fun h ↦ hij.symm (Fin.ext h)
              omega
            dsimp [Ψ']
            rw [ite_eq_left rfl, ite_eq_right (fun h ↦ absurd h hij.symm), hΨ_tail j hjgt.le]
            exact hright_lt j hjgt
        · have hir : i.val < r := by
            have hne_val : i.val ≠ r := fun h ↦ hik (Fin.ext h)
            omega
          by_cases hjk : j = k
          · subst hjk
            dsimp [Ψ']
            rw [ite_eq_right (fun h ↦ absurd h hik), ite_eq_left rfl]
            exact hleft_lt i hir
          · dsimp [Ψ']
            rw [ite_eq_right (fun h ↦ absurd h hik), ite_eq_right (fun h ↦ absurd h hjk)]
            exact hΨ_lt i j hij (Or.inl hir)
      refine ⟨Ψ', hΨ'_unit, hΨ'_tail, fun i j hij hord ↦ ?_⟩
      rcases hord with hi | hj
      · exact hlt_fst i j hij hi
      · rw [norm_inner_symm]
        exact hlt_fst j i hij.symm hj

/-- **Automatic spanning of minimal-coherence unit-norm packings.** Every global coherence
minimizer `Φ : ι → E` on the unit-sphere product `S(E)^ι` with `0 < finrank 𝕜 E ≤ Fintype.card ι`
necessarily spans `E`. -/
theorem span_eq_top_of_isMin_coherence_isUnitNorm {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 0 < finrank 𝕜 E) (hdm : finrank 𝕜 E ≤ Fintype.card ι) {Φ : ι → E} (hu : IsUnitNorm Φ)
    (hmin : ∀ Ψ : ι → E, IsUnitNorm Ψ → coherence 𝕜 Φ ≤ coherence 𝕜 Ψ) :
    Submodule.span 𝕜 (Set.range Φ) = ⊤ := by
  by_cases hm1 : Fintype.card ι = 1
  · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hd hdm)
    have hfin1 : finrank 𝕜 E = 1 := by omega
    have hspan1 : Submodule.span 𝕜 {Φ i₀} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton (hu.ne_zero i₀), hfin1])
    have hsub : Submodule.span 𝕜 {Φ i₀} ≤ Submodule.span 𝕜 (Set.range Φ) :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i₀, rfl⟩)
    exact top_unique (hspan1.symm.trans_le hsub)
  · have hm2 : 2 ≤ Fintype.card ι := by omega
    by_contra hne
    let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range Φ)
    change V ≠ ⊤ at hne
    rcases eq_or_lt_of_le (coherence_nonneg (𝕜 := 𝕜) Φ) with hc0 | hc_pos
    · have horth : Orthonormal 𝕜 Φ := ⟨hu.norm_eq, fun {i j} hij ↦ by
        have h0 : ‖⟪Φ i, Φ j⟫_𝕜‖ ≤ 0 := hc0 ▸ norm_inner_le_coherence Φ hij
        exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))⟩
      have hfinV : finrank 𝕜 V = Fintype.card ι := finrank_span_eq_card horth.linearIndependent
      have hlt_top : V < ⊤ := lt_top_iff_ne_top.mpr hne
      have hlt_fin : finrank 𝕜 V < finrank 𝕜 (⊤ : Submodule 𝕜 E) :=
        Submodule.finrank_lt_finrank_of_lt hlt_top
      rw [finrank_top, hfinV] at hlt_fin
      omega
    · obtain ⟨u, hu_norm, horth⟩ := exists_unit_mem_orthogonal_of_ne_top hne
      let m : ℕ := Fintype.card ι
      let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
      let φ : Fin m → E := Φ ∘ e
      have hφ_unit : IsUnitNorm φ := (isUnitNorm_comp_equiv_iff e Φ).mpr hu
      have hφ_coh : coherence 𝕜 φ = coherence 𝕜 Φ := coherence_comp_equiv e Φ
      have hφ_orth : ∀ j : Fin m, ⟪u, φ j⟫_𝕜 = 0 := fun j ↦
        horth (φ j) (Submodule.subset_span ⟨e j, rfl⟩)
      obtain ⟨Ψm, hΨm_unit, _, hΨm_lt⟩ := exists_strict_coherence_prefix hφ_unit hu_norm hφ_orth
        (hφ_coh.symm ▸ hc_pos) m le_rfl
      have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm2
      obtain ⟨i, j, hij, hmax⟩ := exists_norm_inner_eq_coherence (𝕜 := 𝕜) Ψm
      have hΨm_coh_lt : coherence 𝕜 Ψm < coherence 𝕜 Φ := by
        rw [← hmax, ← hφ_coh]
        exact hΨm_lt i j hij (Or.inl i.isLt)
      let Ψ : ι → E := Ψm ∘ e.symm
      have hΨ_unit : IsUnitNorm Ψ := (isUnitNorm_comp_equiv_iff e.symm Ψm).mpr hΨm_unit
      have hΨ_coh_lt : coherence 𝕜 Ψ < coherence 𝕜 Φ := by
        rwa [coherence_comp_equiv e.symm Ψm]
      exact absurd (hmin Ψ hΨ_unit) (not_le_of_gt hΨ_coh_lt)

/-- Every global coherence minimizer `Φ : ι → E` on unit-norm families with
`0 < finrank 𝕜 E ≤ Fintype.card ι` is automatically a unit-norm frame. -/
theorem isUnitNormFrame_of_isMin_coherence_isUnitNorm {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 0 < finrank 𝕜 E) (hdm : finrank 𝕜 E ≤ Fintype.card ι) {Φ : ι → E} (hu : IsUnitNorm Φ)
    (hmin : ∀ Ψ : ι → E, IsUnitNorm Ψ → coherence 𝕜 Φ ≤ coherence 𝕜 Ψ) :
    IsUnitNormFrame 𝕜 Φ :=
  isUnitNormFrame_iff.mpr
    ⟨isFrame_of_span_range_eq_top (span_eq_top_of_isMin_coherence_isUnitNorm hd hdm hu hmin), hu⟩

/-- Whenever `1 ≤ finrank 𝕜 E ≤ Fintype.card ι`, Grassmannian frames coincide with unconstrained
coherence minimizers among unit-norm families. -/
theorem isGrassmannian_iff_isUnitNorm_min {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 1 ≤ finrank 𝕜 E) (hdm : finrank 𝕜 E ≤ Fintype.card ι) (Φ : ι → E) :
    IsGrassmannian 𝕜 Φ ↔
      IsUnitNorm Φ ∧ ∀ Ψ : ι → E, IsUnitNorm Ψ → coherence 𝕜 Φ ≤ coherence 𝕜 Ψ := by
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  refine ⟨fun hΦ ↦ ⟨hΦ.isUnitNormFrame.isUnitNorm, fun Ψ hΨ ↦ ?_⟩, fun ⟨hu, hmin⟩ ↦ ?_⟩
  · obtain ⟨Φ₀, hΦ₀_mem, hΦ₀_min⟩ := isCompact_isUnitNorm.exists_isMinOn
      (nonempty_isUnitNorm (ι := ι) hd) (continuous_coherence (𝕜 := 𝕜)).continuousOn
    have hΦ₀_frame : IsUnitNormFrame 𝕜 Φ₀ :=
      isUnitNormFrame_of_isMin_coherence_isUnitNorm hd hdm hΦ₀_mem fun Θ hΘ ↦ hΦ₀_min hΘ
    exact (hΦ.coherence_le hΦ₀_frame).trans (hΦ₀_min hΨ)
  · exact ⟨isUnitNormFrame_of_isMin_coherence_isUnitNorm hd hdm hu hmin,
      fun Ψ hΨ ↦ hmin Ψ hΨ.isUnitNorm⟩

/-- For all `1 ≤ d ≤ m`, there exists a Grassmannian frame in `Fin m → EuclideanSpace 𝕜 (Fin d)`.
-/
theorem exists_isGrassmannian_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d)
    (hdm : d ≤ m) :
    ∃ Φ : Fin m → EuclideanSpace 𝕜 (Fin d), IsGrassmannian 𝕜 Φ := by
  have hd' : 1 ≤ finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  have hdm' : finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) ≤ Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    exact hdm
  obtain ⟨Φ, hΦ_mem, hΦ_min⟩ := isCompact_isUnitNorm.exists_isMinOn
    (nonempty_isUnitNorm (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 (Fin d)) (ι := Fin m) hd')
    (continuous_coherence (𝕜 := 𝕜)).continuousOn
  exact ⟨Φ, (isGrassmannian_iff_isUnitNorm_min hd' hdm' Φ).mpr ⟨hΦ_mem, fun Ψ hΨ ↦ hΦ_min hΨ⟩⟩

/-- For any finite-dimensional inner product space `E` over `𝕜` and finite index set `ι` with
`1 ≤ finrank 𝕜 E ≤ Fintype.card ι`, there exists a Grassmannian frame `Φ : ι → E`. -/
theorem exists_isGrassmannian {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 1 ≤ finrank 𝕜 E) (hdm : finrank 𝕜 E ≤ Fintype.card ι) :
    ∃ Φ : ι → E, IsGrassmannian 𝕜 Φ := by
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  obtain ⟨Φ, hΦ_mem, hΦ_min⟩ := isCompact_isUnitNorm.exists_isMinOn
    (nonempty_isUnitNorm (E := E) (ι := ι) hd) (continuous_coherence (𝕜 := 𝕜)).continuousOn
  exact ⟨Φ, (isGrassmannian_iff_isUnitNorm_min hd hdm Φ).mpr ⟨hΦ_mem, fun Ψ hΨ ↦ hΦ_min hΨ⟩⟩

/-- For all `1 ≤ d ≤ m`, `grassmannianAngle 𝕜 m d` is attained in
`coherence 𝕜 '' unitNormFrameSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d))`. -/
theorem grassmannianAngle_mem_image (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    grassmannianAngle 𝕜 m d ∈
      coherence 𝕜 '' unitNormFrameSet 𝕜 (Fin m) (EuclideanSpace 𝕜 (Fin d)) := by
  obtain ⟨Φ, hΦ⟩ := exists_isGrassmannian_euclideanSpace 𝕜 hd hdm
  have hiff := (isGrassmannian_iff_coherence_eq_grassmannianAngle
    (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 (Fin d)) (ι := Fin m)
    (by simpa using hd) (by simpa using hdm) Φ).mp hΦ
  refine ⟨Φ, mem_unitNormFrameSet_iff.mpr hiff.1, ?_⟩
  simpa using hiff.2

/-- For `1 ≤ d ≤ m`, `grassmannianAngle 𝕜 m d` equals the unconstrained infimum of `coherence 𝕜`
over all unit-norm families `Fin m → EuclideanSpace 𝕜 (Fin d)`. -/
theorem grassmannianAngle_eq_sInf_isUnitNorm (𝕜 : Type*) [RCLike 𝕜] {d m : ℕ} (hd : 1 ≤ d)
    (hdm : d ≤ m) :
    grassmannianAngle 𝕜 m d =
      sInf (coherence 𝕜 '' {Φ : Fin m → EuclideanSpace 𝕜 (Fin d) | IsUnitNorm Φ}) := by
  have hbdd : BddBelow (coherence 𝕜 '' {Φ : Fin m → EuclideanSpace 𝕜 (Fin d) | IsUnitNorm Φ}) :=
    ⟨0, fun _ ⟨Φ, _, hΦ⟩ ↦ hΦ ▸ coherence_nonneg Φ⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨Φ, hΦ⟩ := exists_isGrassmannian_euclideanSpace 𝕜 hd hdm
    have hiff := (isGrassmannian_iff_coherence_eq_grassmannianAngle
      (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 (Fin d)) (ι := Fin m)
      (by simpa using hd) (by simpa using hdm) Φ).mp hΦ
    have hmin := ((isGrassmannian_iff_isUnitNorm_min
      (by simpa using hd) (by simpa using hdm) Φ).mp hΦ).2
    have hd' : 1 ≤ finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) := by
      rw [finrank_euclideanSpace_fin]
      exact hd
    have hle : coherence 𝕜 Φ ≤
        sInf (coherence 𝕜 '' {Ψ : Fin m → EuclideanSpace 𝕜 (Fin d) | IsUnitNorm Ψ}) := by
      refine le_csInf ((nonempty_isUnitNorm (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 (Fin d))
        (ι := Fin m) hd').image _) ?_
      rintro _ ⟨Ψ, hΨ, rfl⟩
      exact hmin Ψ hΨ
    simpa using hiff.2.symm.trans_le hle
  · rw [grassmannianAngle_def]
    refine csInf_le_csInf hbdd ((nonempty_unitNormFrameSet_euclideanSpace 𝕜 hd hdm).image _) ?_
    rintro _ ⟨Φ, hΦ, rfl⟩
    exact ⟨Φ, (mem_unitNormFrameSet_iff.mp hΦ).isUnitNorm, rfl⟩

end PackingSpanning

/-! ### Structural Bounds and Injectivity of Grassmannian Frames -/

section AngleProperties

/-- For `1 ≤ d ≤ m`, `welchBound m d ≤ grassmannianAngle 𝕜 m d`. -/
theorem welchBound_le_grassmannianAngle (𝕜 : Type*) [RCLike 𝕜] {m d : ℕ} (hd : 1 ≤ d)
    (hdm : d ≤ m) :
    welchBound m d ≤ grassmannianAngle 𝕜 m d := by
  refine le_grassmannianAngle hd hdm fun Φ hΦ ↦ ?_
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using welchBound_le_coherence hΦ

/-- For `1 ≤ d ≤ m`, `grassmannianAngle 𝕜 m d ≤ oneGrassmannianCoherence 𝕜 m d`. -/
theorem grassmannianAngle_le_oneGrassmannianCoherence (𝕜 : Type*) [RCLike 𝕜] {m d : ℕ}
    (hd : 1 ≤ d) (hdm : d ≤ m) :
    grassmannianAngle 𝕜 m d ≤ oneGrassmannianCoherence 𝕜 m d := by
  obtain ⟨Φ, hΦ⟩ := exists_isOneGrassmannian_euclideanSpace 𝕜 hd hdm
  have h1 := grassmannianAngle_le_coherence hΦ.isUnitNormTight.isUnitNormFrame
  have h2 := ((isOneGrassmannian_iff_coherence_eq_oneGrassmannianCoherence
    (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 (Fin d)) (ι := Fin m)
    (by simpa using hd) (by simpa using hdm) Φ).mp hΦ).2
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using h1.trans_eq h2

/-- For every `d : ℕ`, `grassmannianAngle 𝕜 d d = 0`. -/
@[simp]
theorem grassmannianAngle_self (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    grassmannianAngle 𝕜 d d = 0 := by
  let b := EuclideanSpace.basisFun (Fin d) 𝕜
  have hb_frame : IsUnitNormFrame 𝕜 (b : Fin d → EuclideanSpace 𝕜 (Fin d)) :=
    isUnitNormFrame_iff.mpr
      ⟨(isParseval_orthonormalBasis b).isFrame, isUnitNorm_iff.mpr b.orthonormal.norm_eq_one⟩
  have hb_coh : coherence 𝕜 (b : Fin d → EuclideanSpace 𝕜 (Fin d)) = 0 := by
    refine le_antisymm ?_ (coherence_nonneg _)
    refine (coherence_le_iff le_rfl).mpr fun i j hij ↦ ?_
    simp [b.orthonormal.2 hij]
  have hle := grassmannianAngle_le_coherence hb_frame
  simp only [Fintype.card_fin, finrank_euclideanSpace_fin, hb_coh] at hle
  exact le_antisymm hle (grassmannianAngle_nonneg 𝕜 d d)

/-- When `Fintype.card ι = finrank 𝕜 E`, a family `Φ : ι → E` is Grassmannian if and only if
it is orthonormal. -/
theorem isGrassmannian_iff_orthonormal_of_card_eq_finrank {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hcard : Fintype.card ι = finrank 𝕜 E) (Φ : ι → E) :
    IsGrassmannian 𝕜 Φ ↔ Orthonormal 𝕜 Φ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  refine ⟨fun hΦ ↦ ?_, fun horth ↦ ?_⟩
  · let e : ι ≃ Fin (finrank 𝕜 E) := (Fintype.equivFin ι).trans (finCongr hcard)
    let Ψ : ι → E := (stdOrthonormalBasis 𝕜 E) ∘ e
    have hΨ_frame : IsUnitNormFrame 𝕜 Ψ := by
      rw [isUnitNormFrame_comp_equiv_iff e]
      exact isUnitNormFrame_iff.mpr
        ⟨(isParseval_orthonormalBasis (stdOrthonormalBasis 𝕜 E)).isFrame,
          isUnitNorm_iff.mpr (stdOrthonormalBasis 𝕜 E).orthonormal.norm_eq_one⟩
    have hΨ_coh : coherence 𝕜 Ψ = 0 := by
      rw [coherence_comp_equiv e]
      refine le_antisymm ((coherence_le_iff le_rfl).mpr fun i j hij ↦ ?_) (coherence_nonneg _)
      simp [(stdOrthonormalBasis 𝕜 E).orthonormal.2 hij]
    have hΦ_coh : coherence 𝕜 Φ = 0 :=
      le_antisymm ((hΦ.coherence_le hΨ_frame).trans_eq hΨ_coh) (coherence_nonneg Φ)
    refine ⟨hΦ.isUnitNormFrame.isUnitNorm.norm_eq, fun {i j} hij ↦ ?_⟩
    have h0 : ‖⟪Φ i, Φ j⟫_𝕜‖ ≤ 0 := hΦ_coh ▸ norm_inner_le_coherence Φ hij
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  · have hspan : Submodule.span 𝕜 (Set.range Φ) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card horth.linearIndependent, hcard])
    have hframe : IsUnitNormFrame 𝕜 Φ :=
      isUnitNormFrame_iff.mpr ⟨isFrame_of_span_range_eq_top hspan, isUnitNorm_iff.mpr horth.1⟩
    have hcoh : coherence 𝕜 Φ = 0 := by
      refine le_antisymm ((coherence_le_iff le_rfl).mpr fun i j hij ↦ ?_) (coherence_nonneg _)
      simp [horth.2 hij]
    exact ⟨hframe, fun Ψ _ ↦ hcoh.symm ▸ coherence_nonneg Ψ⟩

/-- For `1 ≤ d ≤ m`, `0 < grassmannianAngle 𝕜 m d` if and only if `d < m`. -/
theorem grassmannianAngle_pos_iff (𝕜 : Type*) [RCLike 𝕜] {m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    0 < grassmannianAngle 𝕜 m d ↔ d < m := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · rcases lt_or_eq_of_le hdm with hlt | rfl
    · exact hlt
    · rw [grassmannianAngle_self] at hpos
      exact False.elim (lt_irrefl 0 hpos)
  · exact (welchBound_pos hd hlt).trans_le (welchBound_le_grassmannianAngle 𝕜 hd hlt.le)

private lemma abs_cos_sub_angle_le_cos_pi_div {m : ℕ} (hm : 2 ≤ m) {j k : Fin m} (hjk : j ≠ k) :
    |Real.cos (((k : ℕ) + 1) * Real.pi / m - ((j : ℕ) + 1) * Real.pi / m)| ≤
      Real.cos (Real.pi / m) := by
  wlog hlt : (j : ℕ) < (k : ℕ) generalizing j k
  · have hkj : (k : ℕ) < (j : ℕ) := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hjk).symm
    have h := this hjk.symm hkj
    rwa [← Real.cos_neg, neg_sub]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let n : ℕ := (k : ℕ) - (j : ℕ)
  have hn1 : 1 ≤ n := by omega
  have hnm : n + 1 ≤ m := by omega
  have hdiff : (((k : ℕ) + 1) * Real.pi / m - ((j : ℕ) + 1) * Real.pi / m) =
      (n : ℝ) * Real.pi / m := by
    have hcast : ((n : ℕ) : ℝ) = (k : ℕ) - (j : ℕ) := Nat.cast_sub hlt.le
    rw [hcast]
    ring
  rw [hdiff]
  set φ : ℝ := (n : ℝ) * Real.pi / m
  have hpi_le : Real.pi / m ≤ φ := by
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have := mul_le_mul_of_nonneg_right h1n Real.pi_pos.le
    exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have hφ_le_sub : φ ≤ Real.pi - Real.pi / m := by
    have hnm_r : (n : ℝ) ≤ (m : ℝ) - 1 := by
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      linarith
    have hmul : (n : ℝ) * Real.pi ≤ ((m : ℝ) - 1) * Real.pi :=
      mul_le_mul_of_nonneg_right hnm_r Real.pi_pos.le
    calc φ = (n : ℝ) * Real.pi / m := rfl
      _ ≤ ((m : ℝ) - 1) * Real.pi / m := div_le_div_of_nonneg_right hmul hm_pos.le
      _ = Real.pi - Real.pi / m := by field_simp [hm_pos.ne']
  have hpi_div_nn : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le hm_pos.le
  have hφ_nn : 0 ≤ φ := hpi_div_nn.trans hpi_le
  rcases le_or_gt φ (Real.pi / 2) with hle | hgt
  · have hnn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hφ_nn], hle⟩
    rw [abs_of_nonneg hnn]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hpi_div_nn (by linarith [Real.pi_pos]) hpi_le
  · have hnp : Real.cos φ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le
      (by linarith [Real.pi_pos, hφ_le_sub, hpi_div_nn])
    rw [abs_of_nonpos hnp, ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hpi_div_nn
      (by linarith [Real.pi_pos, hpi_le]) (by linarith)

/-- For `2 ≤ d ≤ m`, `grassmannianAngle 𝕜 m d ≤ Real.cos (Real.pi / m)`. -/
theorem grassmannianAngle_le_cos_pi_div (𝕜 : Type*) [RCLike 𝕜] {m d : ℕ} (hd : 2 ≤ d)
    (hdm : d ≤ m) :
    grassmannianAngle 𝕜 m d ≤ Real.cos (Real.pi / m) := by
  have hm2 : 2 ≤ m := hd.trans hdm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let e₀ : EuclideanSpace 𝕜 (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : 𝕜)
  let e₁ : EuclideanSpace 𝕜 (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : 𝕜)
  have horth : Orthonormal 𝕜 (EuclideanSpace.single · (1 : 𝕜) : Fin d → EuclideanSpace 𝕜 (Fin d)) :=
    EuclideanSpace.orthonormal_single
  have he₀ : ‖e₀‖ = 1 := horth.norm_eq_one _
  have he₁ : ‖e₁‖ = 1 := horth.norm_eq_one _
  have h01 : ⟪e₀, e₁⟫_𝕜 = 0 := horth.2 (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1))
  have h10 : ⟪e₁, e₀⟫_𝕜 = 0 := horth.2 (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0))
  let θ : Fin m → ℝ := fun k ↦ ((k : ℕ) + 1) * Real.pi / m
  let u : Fin m → EuclideanSpace 𝕜 (Fin d) :=
    fun k ↦ ((Real.cos (θ k) : ℝ) : 𝕜) • e₀ + ((Real.sin (θ k) : ℝ) : 𝕜) • e₁
  have hu_unit : IsUnitNorm u := isUnitNorm_iff.mpr fun k ↦ by
    have hsq : ‖u k‖ ^ 2 = 1 := by
      have hk01 : ⟪((Real.cos (θ k) : ℝ) : 𝕜) • e₀, ((Real.sin (θ k) : ℝ) : 𝕜) • e₁⟫_𝕜 = 0 := by
        rw [inner_smul_left, inner_smul_right, h01, mul_zero, mul_zero]
      rw [norm_add_sq (𝕜 := 𝕜), hk01, map_zero, mul_zero, add_zero, norm_smul, norm_smul,
        RCLike.norm_ofReal, RCLike.norm_ofReal, he₀, he₁, mul_one, mul_one, sq_abs, sq_abs,
        Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (u k)]
  have hpi_div_nn : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le hm_pos.le
  have hcos_nn : 0 ≤ Real.cos (Real.pi / m) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hpi_div_nn], ?_⟩
    have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm2_r
  have hu_coh : coherence 𝕜 u ≤ Real.cos (Real.pi / m) := by
    refine (coherence_le_iff hcos_nn).mpr fun j k hjk ↦ ?_
    have hinner : ⟪u j, u k⟫_𝕜 = ((Real.cos (θ k - θ j) : ℝ) : 𝕜) := by
      dsimp [u]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.conj_ofReal,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, he₀, he₁, h01, h10]
      simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero, zero_add,
        ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
      rw [Real.cos_sub, mul_comm (Real.cos (θ k)) (Real.cos (θ j)),
        mul_comm (Real.sin (θ k)) (Real.sin (θ j))]
    rw [hinner, RCLike.norm_ofReal]
    exact abs_cos_sub_angle_le_cos_pi_div hm2 hjk
  have hbdd : BddBelow (coherence 𝕜 '' {Φ : Fin m → EuclideanSpace 𝕜 (Fin d) | IsUnitNorm Φ}) :=
    ⟨0, fun _ ⟨Φ, _, hΦ⟩ ↦ hΦ ▸ coherence_nonneg Φ⟩
  rw [grassmannianAngle_eq_sInf_isUnitNorm 𝕜 (by omega) hdm]
  exact (csInf_le hbdd ⟨u, hu_unit, rfl⟩).trans hu_coh

/-- For `2 ≤ d ≤ m`, `grassmannianAngle 𝕜 m d < 1`. -/
theorem grassmannianAngle_lt_one (𝕜 : Type*) [RCLike 𝕜] {m d : ℕ} (hd : 2 ≤ d) (hdm : d ≤ m) :
    grassmannianAngle 𝕜 m d < 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi / m := div_pos Real.pi_pos hm_pos
  have hpi_le : Real.pi / m ≤ Real.pi := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact div_le_self Real.pi_pos.le hm1
  have hcos_lt : Real.cos (Real.pi / m) < 1 := by
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi_le hpi_pos
  exact (grassmannianAngle_le_cos_pi_div 𝕜 hd hdm).trans_lt hcos_lt

/-- In dimension at least `2`, any two distinct vectors of a Grassmannian frame have inner-product
modulus strictly less than `1`. -/
theorem IsGrassmannian.norm_inner_lt_one {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 2 ≤ finrank 𝕜 E) {Φ : ι → E} (hΦ : IsGrassmannian 𝕜 Φ) {i j : ι} (hij : i ≠ j) :
    ‖⟪Φ i, Φ j⟫_𝕜‖ < 1 := by
  have hdm : finrank 𝕜 E ≤ Fintype.card ι := IsFrame.finrank_le_card hΦ.isUnitNormFrame.isFrame
  have hcoh := ((isGrassmannian_iff_coherence_eq_grassmannianAngle
    (by omega) hdm Φ).mp hΦ).2
  calc ‖⟪Φ i, Φ j⟫_𝕜‖
      ≤ coherence 𝕜 Φ := norm_inner_le_coherence Φ hij
    _ = grassmannianAngle 𝕜 (Fintype.card ι) (finrank 𝕜 E) := hcoh
    _ < 1 := grassmannianAngle_lt_one 𝕜 hd hdm

/-- Every Grassmannian frame in dimension at least `2` is injective. -/
theorem IsGrassmannian.injective {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (hd : 2 ≤ finrank 𝕜 E) {Φ : ι → E} (hΦ : IsGrassmannian 𝕜 Φ) :
    Function.Injective Φ := by
  intro i j hij
  by_contra hne
  have hlt := hΦ.norm_inner_lt_one hd hne
  rw [hij, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), hΦ.isUnitNormFrame.isUnitNorm.norm_eq j, one_pow] at hlt
  exact lt_irrefl 1 hlt

/-- Every equiangular tight frame (ETF) is Grassmannian. -/
theorem IsETF.isGrassmannian {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    {Φ : ι → E} (hΦ : IsETF 𝕜 Φ) :
    IsGrassmannian 𝕜 Φ :=
  ⟨hΦ.isUnitNormFrame, fun _ hΨ ↦
    ((coherence_eq_welchBound_iff_isETF hΦ.isUnitNormFrame).mpr hΦ).trans_le
      (welchBound_le_coherence hΨ)⟩

/-- Every equiangular tight frame (ETF) is `1`-Grassmannian. -/
theorem IsETF.isOneGrassmannian {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    {Φ : ι → E} (hΦ : IsETF 𝕜 Φ) :
    IsOneGrassmannian 𝕜 Φ :=
  isOneGrassmannian_iff.mpr
    ⟨hΦ.isUnitNormTight, fun _ hΨ ↦ hΦ.isGrassmannian.coherence_le hΨ.isUnitNormFrame⟩

end AngleProperties

/-! ### Benedetto--Kolesar Planar Line Packing and Codimension-Two Optimality -/

section BenedettoKolesar

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_finTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

/-- The planar harmonic `m`-frame `((cos((k + 1) π / m), sin((k + 1) π / m)))_{k < m}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarHarmonicFrame (m : ℕ) : Fin m → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ WithLp.toLp 2
    ![Real.cos (((k : ℕ) + 1) * Real.pi / m), Real.sin (((k : ℕ) + 1) * Real.pi / m)]

/-- Definitional equation for `PaperLib.FiniteFrame.planarHarmonicFrame`. -/
theorem planarHarmonicFrame_def (m : ℕ) :
    planarHarmonicFrame m = fun k : Fin m ↦ WithLp.toLp 2
      ![Real.cos (((k : ℕ) + 1) * Real.pi / m), Real.sin (((k : ℕ) + 1) * Real.pi / m)] :=
  by rfl

/-- First coordinate of `PaperLib.FiniteFrame.planarHarmonicFrame`. -/
theorem planarHarmonicFrame_apply_zero (m : ℕ) (k : Fin m) :
    planarHarmonicFrame m k 0 = Real.cos (((k : ℕ) + 1) * Real.pi / m) := by rfl

/-- Second coordinate of `PaperLib.FiniteFrame.planarHarmonicFrame`. -/
theorem planarHarmonicFrame_apply_one (m : ℕ) (k : Fin m) :
    planarHarmonicFrame m k 1 = Real.sin (((k : ℕ) + 1) * Real.pi / m) := by rfl

/-- `planarHarmonicFrame m` is unit-norm for every `m : ℕ`. -/
theorem isUnitNorm_planarHarmonicFrame (m : ℕ) : IsUnitNorm (planarHarmonicFrame m) := by
  refine isUnitNorm_iff.mpr fun k ↦ ?_
  have hsq : ‖planarHarmonicFrame m k‖ ^ 2 = 1 := by
    rw [norm_sq_finTwo, planarHarmonicFrame_apply_zero, planarHarmonicFrame_apply_one,
      Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (planarHarmonicFrame m k)]

private lemma sum_cexp_two_pi_div {m : ℕ} (hm : 2 ≤ m) :
    ∑ k : Fin m, Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) + 1 : ℕ) : ℂ) / m) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) + 1 : ℕ) : ℂ) / m) =
        ζ * ζ ^ (k : ℕ) := fun k ↦ by
    dsimp [ζ]
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : (2 * Real.pi * Complex.I : ℂ) * (1 / m) = (2 * Real.pi * Complex.I : ℂ) * n := by
      calc (2 * Real.pi * Complex.I : ℂ) * (1 / m)
          = 2 * Real.pi * Complex.I / m := by ring
        _ = n * (2 * Real.pi * Complex.I) := hn
        _ = (2 * Real.pi * Complex.I : ℂ) * n := by ring
    have hmn : ((1 : ℤ) : ℂ) = ((m * n : ℤ) : ℂ) := by
      have h' := mul_left_cancel₀ h2pi hdiv
      rw [div_eq_iff hm_ne] at h'
      calc ((1 : ℤ) : ℂ) = 1 := by norm_num
        _ = (n : ℂ) * (m : ℂ) := h'
        _ = ((m * n : ℤ) : ℂ) := by push_cast; ring
    have hmn_z : (1 : ℤ) = (m : ℤ) * n := Int.cast_injective hmn
    rcases le_or_gt n 0 with hn0 | hn_pos
    · have : (m : ℤ) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hn0
      omega
    · have : (2 : ℤ) ≤ (m : ℤ) * n := by nlinarith
      omega
  have hpow : ζ ^ m = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_natCast_mul, show (m : ℂ) * (2 * Real.pi * Complex.I / m) =
        2 * Real.pi * Complex.I by field_simp [hm_ne]]
    exact Complex.exp_two_pi_mul_I
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range, geom_sum_eq hζ_ne m, hpow,
    sub_self, zero_div, mul_zero]

private lemma sum_cos_two_pi_succ {m : ℕ} (hm : 2 ≤ m) :
    ∑ k : Fin m, Real.cos (2 * (((k : ℕ) + 1) * Real.pi / m)) = 0 := by
  have h := congrArg Complex.re (sum_cexp_two_pi_div hm)
  rw [Complex.re_sum, Complex.zero_re] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : 2 * Real.pi * Complex.I * (((k : ℕ) + 1 : ℕ) : ℂ) / m =
      ((2 * (((k : ℕ) + 1) * Real.pi / m) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero]

private lemma sum_sin_two_pi_succ {m : ℕ} (hm : 2 ≤ m) :
    ∑ k : Fin m, Real.sin (2 * (((k : ℕ) + 1) * Real.pi / m)) = 0 := by
  have h := congrArg Complex.im (sum_cexp_two_pi_div hm)
  rw [Complex.im_sum, Complex.zero_im] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : 2 * Real.pi * Complex.I * (((k : ℕ) + 1 : ℕ) : ℂ) / m =
      ((2 * (((k : ℕ) + 1) * Real.pi / m) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero, zero_add]

/-- For `2 ≤ m`, `planarHarmonicFrame m` is an `(m / 2)`-tight frame on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isTight_planarHarmonicFrame {m : ℕ} (hm : 2 ≤ m) :
    IsTight ℝ ((m : ℝ) / 2) (planarHarmonicFrame m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine isTight_iff.mpr ⟨div_pos hm_pos (by norm_num), fun x ↦ ?_⟩
  have hterm : ∀ k : Fin m, ‖⟪planarHarmonicFrame m k, x⟫_ℝ‖ ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2) / 2 +
        (x 0 ^ 2 - x 1 ^ 2) / 2 * Real.cos (2 * (((k : ℕ) + 1) * Real.pi / m)) +
        (x 0 * x 1) * Real.sin (2 * (((k : ℕ) + 1) * Real.pi / m)) := fun k ↦ by
    set θ : ℝ := ((k : ℕ) + 1) * Real.pi / m
    rw [inner_finTwo, planarHarmonicFrame_apply_zero, planarHarmonicFrame_apply_one,
      Real.norm_eq_abs, sq_abs]
    have hc : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
      rw [Real.cos_sq]
      ring
    have hs : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
      rw [Real.sin_sq, hc]
      ring
    have hsc : 2 * Real.cos θ * Real.sin θ = Real.sin (2 * θ) := by
      rw [Real.sin_two_mul]
      ring
    calc (Real.cos θ * x 0 + Real.sin θ * x 1) ^ 2
        = Real.cos θ ^ 2 * x 0 ^ 2 + 2 * Real.cos θ * Real.sin θ * (x 0 * x 1) +
            Real.sin θ ^ 2 * x 1 ^ 2 := by ring
      _ = (1 + Real.cos (2 * θ)) / 2 * x 0 ^ 2 + Real.sin (2 * θ) * (x 0 * x 1) +
            (1 - Real.cos (2 * θ)) / 2 * x 1 ^ 2 := by rw [hc, hs, hsc]
      _ = (x 0 ^ 2 + x 1 ^ 2) / 2 + (x 0 ^ 2 - x 1 ^ 2) / 2 * Real.cos (2 * θ) +
            (x 0 * x 1) * Real.sin (2 * θ) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_cos_two_pi_succ hm, sum_sin_two_pi_succ hm, norm_sq_finTwo]
  ring

/-- For `2 ≤ m`, `planarHarmonicFrame m` is a finite unit-norm tight frame (FUNTF) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnitNormTight_planarHarmonicFrame {m : ℕ} (hm : 2 ≤ m) :
    IsUnitNormTight ℝ (planarHarmonicFrame m) :=
  isUnitNormTight_iff.mpr
    ⟨⟨(m : ℝ) / 2, isTight_planarHarmonicFrame hm⟩, isUnitNorm_planarHarmonicFrame m⟩

/-- For `2 ≤ m`, the pairwise coherence of `planarHarmonicFrame m` equals `Real.cos (Real.pi / m)`.
-/
theorem coherence_planarHarmonicFrame {m : ℕ} (hm : 2 ≤ m) :
    coherence ℝ (planarHarmonicFrame m) = Real.cos (Real.pi / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpi_div_nn : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le hm_pos.le
  have hcos_nn : 0 ≤ Real.cos (Real.pi / m) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hpi_div_nn], ?_⟩
    have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm2_r
  have hinner : ∀ j k : Fin m, ⟪planarHarmonicFrame m j, planarHarmonicFrame m k⟫_ℝ =
      Real.cos (((k : ℕ) + 1) * Real.pi / m - ((j : ℕ) + 1) * Real.pi / m) := fun j k ↦ by
    rw [inner_finTwo, planarHarmonicFrame_apply_zero, planarHarmonicFrame_apply_zero,
      planarHarmonicFrame_apply_one, planarHarmonicFrame_apply_one, Real.cos_sub]
    ring
  refine le_antisymm ?_ ?_
  · refine (coherence_le_iff hcos_nn).mpr fun j k hjk ↦ ?_
    rw [hinner j k, Real.norm_eq_abs]
    exact abs_cos_sub_angle_le_cos_pi_div hm hjk
  · let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have h01_ne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
    have h01 : ‖⟪planarHarmonicFrame m i₀, planarHarmonicFrame m i₁⟫_ℝ‖ =
        Real.cos (Real.pi / m) := by
      rw [hinner i₀ i₁, Real.norm_eq_abs]
      have harg : (((i₁ : ℕ) + 1) * Real.pi / m - ((i₀ : ℕ) + 1) * Real.pi / m) =
          Real.pi / m := by
        simp [i₀, i₁]
        ring
      rw [harg, abs_of_nonneg hcos_nn]
    exact h01.symm.trans_le (norm_inner_le_coherence (planarHarmonicFrame m) h01_ne)

private lemma exists_halfCircle_angle_of_unit {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    ∃ s θ : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ θ ∧ θ < Real.pi ∧
      v 0 = s * Real.cos θ ∧ v 1 = s * Real.sin θ := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_finTwo, hv, one_pow]
  let s : ℝ := if 0 < v 1 ∨ (v 1 = 0 ∧ v 0 = 1) then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  let a : ℝ := s * v 0
  let b : ℝ := s * v 1
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by
    rcases hs with h | h <;> dsimp [a, b] <;> rw [h] <;> nlinarith [hsq]
  have hb_nn : 0 ≤ b := by
    dsimp [b, s]
    split_ifs with h
    · rcases h with hpos | ⟨h0, _⟩
      · linarith
      · linarith
    · push Not at h
      linarith [h.1]
  have ha_gt : -1 < a := by
    dsimp [a, s]
    split_ifs with h
    · rcases h with hpos | ⟨_, h1⟩
      · have : v 0 ^ 2 < 1 := by nlinarith [hsq]
        nlinarith
      · linarith
    · push Not at h
      rcases lt_or_eq_of_le h.1 with hneg | h0
      · have : v 0 ^ 2 < 1 := by nlinarith [hsq]
        nlinarith
      · have hv0_sq : v 0 ^ 2 = 1 := by rw [h0] at hsq; linarith
        have hv0_ne : v 0 ≠ 1 := h.2 h0
        have : v 0 = -1 := by
          rcases sq_eq_one_iff.mp hv0_sq with h1 | h1
          · exact False.elim (hv0_ne h1)
          · exact h1
        linarith
  have ha_le : a ≤ 1 := by nlinarith [sq_nonneg b]
  refine ⟨s, Real.arccos a, hs, Real.arccos_nonneg a, Real.arccos_lt_pi.mpr ha_gt, ?_, ?_⟩
  · rw [Real.cos_arccos ha_gt.le ha_le]
    rcases hs with h | h <;> dsimp [a] <;> rw [h] <;> ring
  · rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith [hab_sq], Real.sqrt_sq hb_nn]
    rcases hs with h | h <;> dsimp [b] <;> rw [h] <;> ring

/-- **Benedetto--Kolesar lower bound.** For `2 ≤ m`, every unit-norm family
`Ψ : Fin m → EuclideanSpace ℝ (Fin 2)` has pairwise coherence at least `Real.cos (Real.pi / m)`. -/
theorem cos_pi_div_le_coherence_of_finTwo {m : ℕ} (hm : 2 ≤ m)
    (Ψ : Fin m → EuclideanSpace ℝ (Fin 2)) (hΨ : IsUnitNorm Ψ) :
    Real.cos (Real.pi / m) ≤ coherence ℝ Ψ := by
  have hex : ∀ k : Fin m, ∃ p : ℝ × ℝ, (p.1 = 1 ∨ p.1 = -1) ∧ 0 ≤ p.2 ∧ p.2 < Real.pi ∧
      Ψ k 0 = p.1 * Real.cos p.2 ∧ Ψ k 1 = p.1 * Real.sin p.2 := fun k ↦ by
    obtain ⟨s, θ, hs, h0, hpi, hv0, hv1⟩ := exists_halfCircle_angle_of_unit (hΨ.norm_eq k)
    exact ⟨(s, θ), hs, h0, hpi, hv0, hv1⟩
  choose p hs hθ0 hθpi hv0 hv1 using hex
  let s : Fin m → ℝ := fun k ↦ (p k).1
  let θ : Fin m → ℝ := fun k ↦ (p k).2
  have hnorm_inner : ∀ j k : Fin m, ‖⟪Ψ j, Ψ k⟫_ℝ‖ = |Real.cos (θ k - θ j)| := fun j k ↦ by
    have hinner : ⟪Ψ j, Ψ k⟫_ℝ = (s j * s k) * Real.cos (θ k - θ j) := by
      rw [inner_finTwo, hv0 j, hv0 k, hv1 j, hv1 k, Real.cos_sub]
      dsimp [s, θ]
      ring
    rw [hinner, Real.norm_eq_abs, abs_mul]
    have hsjk : |s j * s k| = 1 := by
      rcases hs j with hj | hj <;> rcases hs k with hk | hk <;> dsimp [s] <;> rw [hj, hk] <;>
        norm_num
    rw [hsjk, one_mul]
  let σ : Equiv.Perm (Fin m) := Tuple.sort θ
  let α : Fin m → ℝ := θ ∘ σ
  have hα_mono : Monotone α := Tuple.monotone_sort θ
  have hm_pos_nat : 0 < m := by omega
  let Δ : Fin m → ℝ := fun r ↦
    if hr : r.val + 1 < m then α ⟨r.val + 1, hr⟩ - α r
    else α ⟨0, hm_pos_nat⟩ + Real.pi - α r
  have hΔ_nn : ∀ r : Fin m, 0 ≤ Δ r := fun r ↦ by
    dsimp [Δ]
    split_ifs with hr
    · exact sub_nonneg.mpr (hα_mono (Fin.mk_le_mk.mpr (Nat.le_succ _)))
    · have h0 : 0 ≤ α ⟨0, hm_pos_nat⟩ := hθ0 (σ ⟨0, hm_pos_nat⟩)
      have hpi : α r < Real.pi := hθpi (σ r)
      linarith
  have hsum_Δ : ∑ r : Fin m, Δ r = Real.pi := by
    let g : ℕ → ℝ := fun t ↦ if ht : t < m then α ⟨t, ht⟩ else α ⟨0, hm_pos_nat⟩ + Real.pi
    have hΔ_eq : ∀ r : Fin m, Δ r = g (r.val + 1) - g r.val := fun r ↦ by
      dsimp [Δ, g]
      by_cases hr : r.val + 1 < m <;> simp [hr, r.isLt]
    simp_rw [hΔ_eq, Fin.sum_univ_eq_sum_range (fun t ↦ g (t + 1) - g t) m, Finset.sum_range_sub g m]
    dsimp [g]
    rw [dite_eq_right (lt_irrefl m), dite_eq_left hm_pos_nat]
    ring
  have hex_r0 : ∃ r₀ : Fin m, Δ r₀ ≤ Real.pi / m := by
    by_contra hlt
    push Not at hlt
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos_nat⟩, Finset.mem_univ _⟩
    have hsum_gt : ∑ _ : Fin m, (Real.pi / m) < ∑ r : Fin m, Δ r :=
      Finset.sum_lt_sum_of_nonempty hne fun r _ ↦ hlt r
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_ne, hsum_Δ] at hsum_gt
    exact lt_irrefl Real.pi hsum_gt
  obtain ⟨r₀, hr₀⟩ := hex_r0
  have hΔ_le_pi2 : Δ r₀ ≤ Real.pi / 2 := by
    have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact hr₀.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm2_r)
  have hpair : ∃ j k : Fin m, j ≠ k ∧ ‖⟪Ψ j, Ψ k⟫_ℝ‖ = Real.cos (Δ r₀) := by
    have hcos_nn : 0 ≤ Real.cos (Δ r₀) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hΔ_nn r₀, Real.pi_pos], hΔ_le_pi2⟩
    by_cases hr : r₀.val + 1 < m
    · have hr_ne : r₀ ≠ ⟨r₀.val + 1, hr⟩ := Fin.ne_of_val_ne (by simp)
      refine ⟨σ r₀, σ ⟨r₀.val + 1, hr⟩, σ.injective.ne hr_ne, ?_⟩
      rw [hnorm_inner, show θ (σ ⟨r₀.val + 1, hr⟩) - θ (σ r₀) = Δ r₀ by
        dsimp [Δ, α]; rw [dite_eq_left hr]]
      exact abs_of_nonneg hcos_nn
    · have hr_eq : r₀.val + 1 = m := by omega
      have h0_ne : r₀ ≠ ⟨0, hm_pos_nat⟩ := Fin.ne_of_val_ne (by simp; omega)
      refine ⟨σ r₀, σ ⟨0, hm_pos_nat⟩, σ.injective.ne h0_ne, ?_⟩
      have harg : θ (σ ⟨0, hm_pos_nat⟩) - θ (σ r₀) = Δ r₀ - Real.pi := by
        dsimp [Δ, α]
        rw [dite_eq_right hr]
        ring
      rw [hnorm_inner, harg, Real.cos_sub_pi, abs_neg, abs_of_nonneg hcos_nn]
  obtain ⟨j, k, hjk, hcos_eq⟩ := hpair
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpi_le_pi : Real.pi / m ≤ Real.pi := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact div_le_self Real.pi_pos.le hm1
  calc Real.cos (Real.pi / m)
      ≤ Real.cos (Δ r₀) := Real.cos_le_cos_of_nonneg_of_le_pi (hΔ_nn r₀) hpi_le_pi hr₀
    _ = ‖⟪Ψ j, Ψ k⟫_ℝ‖ := hcos_eq.symm
    _ ≤ coherence ℝ Ψ := norm_inner_le_coherence Ψ hjk

/-- **Benedetto--Kolesar Grassmannian angle theorem.** For `2 ≤ m`,
`grassmannianAngle ℝ m 2 = Real.cos (Real.pi / m)`. -/
theorem grassmannianAngle_real_two {m : ℕ} (hm : 2 ≤ m) :
    grassmannianAngle ℝ m 2 = Real.cos (Real.pi / m) := by
  refine le_antisymm ?_ ?_
  · have hle := grassmannianAngle_le_coherence
      (isUnitNormTight_planarHarmonicFrame hm).isUnitNormFrame
    simpa only [Fintype.card_fin, finrank_euclideanSpace_fin, coherence_planarHarmonicFrame hm]
      using hle
  · exact le_grassmannianAngle (by norm_num) hm fun Ψ hΨ ↦
      cos_pi_div_le_coherence_of_finTwo hm Ψ hΨ.isUnitNorm

/-- **Benedetto--Kolesar optimal tight-frame coherence theorem.** For `2 ≤ m`,
`oneGrassmannianCoherence ℝ m 2 = Real.cos (Real.pi / m)`. -/
theorem oneGrassmannianCoherence_real_two {m : ℕ} (hm : 2 ≤ m) :
    oneGrassmannianCoherence ℝ m 2 = Real.cos (Real.pi / m) := by
  refine le_antisymm ?_ ?_
  · have hle := oneGrassmannianCoherence_le_coherence (isUnitNormTight_planarHarmonicFrame hm)
    simpa only [Fintype.card_fin, finrank_euclideanSpace_fin, coherence_planarHarmonicFrame hm]
      using hle
  · rw [← grassmannianAngle_real_two hm]
    exact grassmannianAngle_le_oneGrassmannianCoherence ℝ (by norm_num) hm

/-- For `2 ≤ m`, `planarHarmonicFrame m` is a Grassmannian frame for `EuclideanSpace ℝ (Fin 2)`.
-/
theorem isGrassmannian_planarHarmonicFrame {m : ℕ} (hm : 2 ≤ m) :
    IsGrassmannian ℝ (planarHarmonicFrame m) := by
  refine (isGrassmannian_iff_coherence_eq_grassmannianAngle
    (by simp) (by simpa using hm) (planarHarmonicFrame m)).mpr ?_
  refine ⟨(isUnitNormTight_planarHarmonicFrame hm).isUnitNormFrame, ?_⟩
  simp [coherence_planarHarmonicFrame hm, grassmannianAngle_real_two hm]

/-- For `2 ≤ m`, `planarHarmonicFrame m` is a `1`-Grassmannian frame for
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isOneGrassmannian_planarHarmonicFrame {m : ℕ} (hm : 2 ≤ m) :
    IsOneGrassmannian ℝ (planarHarmonicFrame m) := by
  refine (isOneGrassmannian_iff_coherence_eq_oneGrassmannianCoherence
    (by simp) (by simpa using hm) (planarHarmonicFrame m)).mpr ?_
  refine ⟨isUnitNormTight_planarHarmonicFrame hm, ?_⟩
  simp [coherence_planarHarmonicFrame hm, oneGrassmannianCoherence_real_two hm]

/-- **Optimal real tight-frame coherence in codimension two.** For `3 ≤ m`,
`oneGrassmannianCoherence ℝ m (m - 2) = 2 / ((m : ℝ) - 2) * Real.cos (Real.pi / m)`. -/
theorem oneGrassmannianCoherence_real_sub_two {m : ℕ} (hm : 3 ≤ m) :
    oneGrassmannianCoherence ℝ m (m - 2) = 2 / ((m : ℝ) - 2) * Real.cos (Real.pi / m) := by
  have hsub := oneGrassmannianCoherence_sub ℝ (d := 2) (by norm_num) (by omega : 2 < m)
  rw [oneGrassmannianCoherence_real_two (by omega)] at hsub
  simpa using hsub

/-- For `3 ≤ m`, any Naimark complement `Ψ : Fin m → E` of `planarHarmonicFrame m` (necessarily
in a space `E` of dimension `finrank ℝ E = m - 2`) is `1`-Grassmannian. -/
theorem isOneGrassmannian_naimarkComplement_planarHarmonicFrame {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hm : 3 ≤ m) {Ψ : Fin m → E}
    (hNC : IsNaimarkComplement ℝ (planarHarmonicFrame m) Ψ) :
    IsOneGrassmannian ℝ Ψ := by
  have hdim := hNC.finrank_add
  rw [finrank_euclideanSpace_fin, Fintype.card_fin] at hdim
  have hd2 : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hdE : 0 < finrank ℝ E := by omega
  exact (isOneGrassmannian_iff_of_isNaimarkComplement hd2 hdE hNC).mp
    (isOneGrassmannian_planarHarmonicFrame (by omega))

end BenedettoKolesar

end PaperLib.FiniteFrame
