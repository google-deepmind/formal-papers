module

public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.Defs

/-!
# The Welch Bound, Equiangular Tight Frame Equality, and Planar Witnesses

The Welch lower bound on pairwise coherence of finite unit-norm frames over `𝕜` (`[RCLike 𝕜]`),
equality characterization by equiangular tight frames (ETFs), and planar separating witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* Welch bound (`PaperLib.FiniteFrame`): `welchBound`, `welchBound_def`, `welchBound_eq_sqrt`,
  `welchBound_eq_zero_of_zero`, `welchBound_eq_zero_of_le_one`, `welchBound_self`,
  `welchBound_nonneg`, `welchBound_pos`, `welchBound_le_coherence`,
  `coherence_eq_welchBound_iff_isETF`.
* Planar separation witnesses (`PaperLib.FiniteFrame`): `mercedesBenzFrame`,
  `isTight_mercedesBenzFrame`, `isUnitNormTight_mercedesBenzFrame`, `isETF_mercedesBenzFrame`,
  `coherence_mercedesBenzFrame`, `coherence_mercedesBenzFrame_eq_welchBound`,
  `nonTightUnitNormFrame`, `hasBounds_nonTightUnitNormFrame`,
  `isUnitNormFrame_nonTightUnitNormFrame`, `not_isTight_nonTightUnitNormFrame`,
  `injective_nonTightUnitNormFrame`, `coherence_nonTightUnitNormFrame`,
  `welchBound_lt_coherence_nonTightUnitNormFrame`, `mubUnionFrame`, `isTight_mubUnionFrame`,
  `isUnitNormTight_mubUnionFrame`, `not_isEquiangular_mubUnionFrame`, `not_isETF_mubUnionFrame`,
  `coherence_mubUnionFrame`, `welchBound_lt_coherence_mubUnionFrame`.

## References

* T. Strohmer, R. W. Heath Jr., *Grassmannian frames with applications to coding and
  communication*, Appl. Comput. Harmon. Anal. 14 (2003), no. 3, 257–275,
  doi:10.1016/s1063-5203(03)00023-x.
* P. Xia, S. Zhou, G. B. Giannakis, *Achieving the Welch Bound With Difference Sets*, IEEE Trans.
  Inform. Theory 51 (2005), no. 5, 1900–1907, doi:10.1109/tit.2005.846411.
* M. A. Sustik, J. A. Tropp, I. S. Dhillon, R. W. Heath Jr., *On the existence of equiangular tight
  frames*, Linear Algebra Appl. 426 (2007), no. 2–3, 619–635,
  doi:10.1016/j.laa.2007.05.043.
* S. F. D. Waldron, *An Introduction to Finite Tight Frames*, Applied and Numerical Harmonic
  Analysis, Birkhäuser/Springer, 2018, doi:10.1007/978-0-8176-4815-2.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, Applied and Numerical Harmonic
  Analysis, Birkhäuser, 2003, doi:10.1007/978-0-8176-8224-8.
* Peter G. Casazza, Ian Campbell, Tin T. Tran, *The core of a Grassmannian frame*,
  arXiv:2202.07062 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace PaperLib.FiniteFrame

open _root_.FiniteFrame

/-! ### The Welch Bound Function -/

section WelchBoundFunction

/-- The Welch lower bound `√((m - d) / (d * (m - 1)))` for `0 < d` and `2 ≤ m`, extended by `0`
when `d = 0` or `m ≤ 1`. -/
def welchBound (m d : ℕ) : ℝ :=
  if 0 < d ∧ 2 ≤ m then Real.sqrt (((m : ℝ) - d) / (d * (m - 1))) else 0

/-- Definitional equation for `PaperLib.FiniteFrame.welchBound`. -/
theorem welchBound_def (m d : ℕ) :
    welchBound m d =
      if 0 < d ∧ 2 ≤ m then Real.sqrt (((m : ℝ) - d) / (d * (m - 1))) else 0 := by rfl

/-- Explicit square-root formula for `welchBound m d` when `0 < d` and `2 ≤ m`. -/
theorem welchBound_eq_sqrt {m d : ℕ} (hd : 0 < d) (hm : 2 ≤ m) :
    welchBound m d = Real.sqrt (((m : ℝ) - d) / ((d : ℝ) * ((m : ℝ) - 1))) := by
  rw [welchBound_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hd, hm⟩)

/-- At `d = 0`, `welchBound m 0` is `0`. -/
@[simp]
theorem welchBound_eq_zero_of_zero (m : ℕ) : welchBound m 0 = 0 := by
  rw [welchBound_def]
  split_ifs with h
  · omega
  · rfl

/-- When `m ≤ 1`, `welchBound m d` is `0`. -/
theorem welchBound_eq_zero_of_le_one {m : ℕ} (hm : m ≤ 1) (d : ℕ) : welchBound m d = 0 := by
  rw [welchBound_def]
  split_ifs with h
  · omega
  · rfl

/-- On equal parameters `m = d`, `welchBound d d` is `0`. -/
@[simp]
theorem welchBound_self (d : ℕ) : welchBound d d = 0 := by
  rw [welchBound_def]
  split_ifs with h
  · simp
  · rfl

/-- The Welch bound `welchBound m d` is always nonnegative. -/
theorem welchBound_nonneg (m d : ℕ) : 0 ≤ welchBound m d := by
  rw [welchBound_def]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- When `0 < d < m`, the Welch bound `welchBound m d` is strictly positive. -/
theorem welchBound_pos {m d : ℕ} (hd : 0 < d) (hdm : d < m) : 0 < welchBound m d := by
  have hm : 2 ≤ m := by omega
  rw [welchBound_eq_sqrt hd hm]
  refine Real.sqrt_pos.mpr (div_pos ?_ (mul_pos ?_ ?_))
  · have : (d : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hdm
    linarith
  · exact Nat.cast_pos.mpr hd
  · have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    linarith

end WelchBoundFunction

/-! ### The Welch Bound and ETF Equality Characterization -/

section WelchHelpers

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

private lemma sum_sum_norm_inner_sq_split {Φ : ι → E} (hu : IsUnitNorm Φ) :
    ∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 =
      (Fintype.card ι : ℝ) +
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2 := by
  classical
  have hprod : ∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 =
      ∑ p : ι × ι, ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2 :=
    (Fintype.sum_prod_type fun p : ι × ι ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2).symm
  rw [hprod]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι × ι))
    (fun p : ι × ι ↦ p.1 = p.2) (fun p : ι × ι ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2)).symm
  rw [hsplit]
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 = p.2),
      ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2 = (Fintype.card ι : ℝ) := by
    have hbij : ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 = p.2),
        ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2 = ∑ i : ι, ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2 := by
      refine (Finset.sum_bij (fun i _ ↦ (i, i)) ?_ ?_ ?_ ?_).symm
      · intro i _
        simp
      · intro i₁ _ i₂ _ h
        exact (Prod.mk.inj h).1
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨i, Finset.mem_univ i, Prod.ext rfl hp⟩
      · intro i _
        rfl
    have hunit : ∀ i : ι, ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2 = 1 := fun i ↦ by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
        hu.norm_eq i, one_pow, one_pow]
    rw [hbij]
    simp_rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hoff : Finset.univ.filter (fun p : ι × ι ↦ ¬ p.1 = p.2) =
      (Finset.univ : Finset ι).offDiag := by
    ext ⟨i, j⟩
    simp [Finset.mem_offDiag]
  rw [hdiag, hoff]

private lemma isEquiangular_iff_sum_offDiag_coherence_sq_sub_eq_zero {Φ : ι → E}
    (hu : IsUnitNorm Φ) :
    (∑ p ∈ (Finset.univ : Finset ι).offDiag,
        (coherence 𝕜 Φ ^ 2 - ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2) = 0) ↔
      IsEquiangular 𝕜 Φ := by
  have hnonneg : ∀ p ∈ (Finset.univ : Finset ι).offDiag,
      0 ≤ coherence 𝕜 Φ ^ 2 - ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2 := fun p hp ↦ by
    have hle : ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ≤ coherence 𝕜 Φ :=
      norm_inner_le_coherence Φ (Finset.mem_offDiag.mp hp).2.2
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hle 2)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine isEquiangular_iff_forall_norm_inner_eq_coherence.mpr ⟨hu, fun i j hij ↦ ?_⟩
    have hp := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h (i, j)
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
    have hsq : ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = coherence 𝕜 Φ ^ 2 := (sub_eq_zero.mp hp).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (coherence_nonneg Φ)).mp hsq
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [h.forall_norm_inner_eq_coherence (Finset.mem_offDiag.mp hp).2.2, sub_self]

end WelchHelpers

section WelchTheorem

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
  [FiniteDimensional 𝕜 E]

private lemma sum_norm_frameOp_sub_smul_basis_sq (hd : 0 < finrank 𝕜 E) {Φ : ι → E}
    (hu : IsUnitNorm Φ) :
    ∑ k : Fin (finrank 𝕜 E),
        ‖frameOp 𝕜 Φ (stdOrthonormalBasis 𝕜 E k) -
          (((Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ) : ℝ) : 𝕜) •
            stdOrthonormalBasis 𝕜 E k‖ ^ 2 =
      (∑ i, ∑ j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2) - (Fintype.card ι : ℝ) ^ 2 / (finrank 𝕜 E : ℝ) := by
  let b := stdOrthonormalBasis 𝕜 E
  let A : ℝ := (Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ)
  have hterm : ∀ k : Fin (finrank 𝕜 E),
      ‖frameOp 𝕜 Φ (b k) - (A : 𝕜) • b k‖ ^ 2 =
        ‖frameOp 𝕜 Φ (b k)‖ ^ 2 - 2 * A * RCLike.re ⟪b k, frameOp 𝕜 Φ (b k)⟫_𝕜 + A ^ 2 := by
    intro k
    rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul, inner_re_symm,
      norm_smul, RCLike.norm_ofReal, b.orthonormal.norm_eq_one k, mul_one, sq_abs]
    ring
  have hnorm_sum : ∑ i : ι, ‖Φ i‖ ^ 2 = (Fintype.card ι : ℝ) := by
    simp_rw [hu.norm_sq_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_norm_frameOp_basis_sq b Φ, sum_re_inner_basis_frameOp_basis b Φ, hnorm_sum]
  have hd_ne : (finrank 𝕜 E : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  dsimp only [A]
  field_simp [hd_ne]
  ring

private lemma welch_master_identity (hd : 0 < finrank 𝕜 E) {Φ : ι → E} (hu : IsUnitNorm Φ) :
    (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - finrank 𝕜 E) / (finrank 𝕜 E : ℝ) +
        ∑ k : Fin (finrank 𝕜 E),
          ‖frameOp 𝕜 Φ (stdOrthonormalBasis 𝕜 E k) -
            (((Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ) : ℝ) : 𝕜) •
              stdOrthonormalBasis 𝕜 E k‖ ^ 2 +
        ∑ p ∈ (Finset.univ : Finset ι).offDiag,
          (coherence 𝕜 Φ ^ 2 - ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * coherence 𝕜 Φ ^ 2 := by
  have hhs := sum_norm_frameOp_sub_smul_basis_sq hd hu
  have hsp := sum_sum_norm_inner_sq_split (𝕜 := 𝕜) hu
  have hoff_card : ((Finset.univ : Finset ι).offDiag.card : ℝ) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  have hoff_sum : ∑ p ∈ (Finset.univ : Finset ι).offDiag,
      (coherence 𝕜 Φ ^ 2 - ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * coherence 𝕜 Φ ^ 2 -
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hoff_card]
  have hd_ne : (finrank 𝕜 E : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [hhs, hsp, hoff_sum]
  field_simp [hd_ne]
  ring

private lemma isTight_iff_sum_norm_frameOp_sub_smul_eq_zero (hd : 0 < finrank 𝕜 E)
    (hm : 0 < Fintype.card ι) {Φ : ι → E} :
    (∑ k : Fin (finrank 𝕜 E),
        ‖frameOp 𝕜 Φ (stdOrthonormalBasis 𝕜 E k) -
          (((Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ) : ℝ) : 𝕜) •
            stdOrthonormalBasis 𝕜 E k‖ ^ 2 = 0) ↔
      IsTight 𝕜 ((Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ)) Φ := by
  let b := stdOrthonormalBasis 𝕜 E
  let A : ℝ := (Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ)
  have hApos : 0 < A := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hd)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hbasis : ∀ k : Fin (finrank 𝕜 E), frameOp 𝕜 Φ (b k) = (A : 𝕜) • b k := fun k ↦ by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h k
        (Finset.mem_univ k)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hk))
    have hmap : ∀ x : E, frameOp 𝕜 Φ x = (A : 𝕜) • x := by
      have hlin : (frameOp 𝕜 Φ : E →ₗ[𝕜] E) = (A : 𝕜) • LinearMap.id := by
        refine b.toBasis.ext fun k ↦ ?_
        exact hbasis k
      intro x
      exact LinearMap.congr_fun hlin x
    refine isTight_iff.mpr ⟨hApos, fun x ↦ ?_⟩
    rw [← re_inner_frameOp_self, hmap x, inner_smul_left, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  · let T : E →ₗ[𝕜] E := (frameOp 𝕜 Φ : E →ₗ[𝕜] E) - (A : 𝕜) • LinearMap.id
    have hTsym : T.IsSymmetric :=
      (isSymmetric_frameOp Φ).sub (LinearMap.IsSymmetric.id.smul (RCLike.conj_ofReal A))
    have hTinner : ∀ x : E, ⟪T x, x⟫_𝕜 = 0 := fun x ↦ by
      have hre : ((RCLike.re ⟪frameOp 𝕜 Φ x, x⟫_𝕜 : ℝ) : 𝕜) = ⟪frameOp 𝕜 Φ x, x⟫_𝕜 :=
        (isSymmetric_frameOp Φ).coe_re_inner_apply_self x
      change ⟪frameOp 𝕜 Φ x - (A : 𝕜) • x, x⟫_𝕜 = 0
      rw [inner_sub_left, ← hre, re_inner_frameOp_self, h.sum_norm_inner_sq x,
        inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        ← RCLike.ofReal_mul, sub_self]
    have hT0 : T = 0 := hTsym.inner_map_self_eq_zero.mp hTinner
    have hmap : ∀ x : E, frameOp 𝕜 Φ x = (A : 𝕜) • x := fun x ↦
      sub_eq_zero.mp (LinearMap.congr_fun hT0 x)
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hmap (b k), sub_self, norm_zero, zero_pow two_ne_zero]

private lemma isETF_of_finrank_eq_zero {Φ : ι → E} (hΦ : IsUnitNormFrame 𝕜 Φ)
    (hd0 : finrank 𝕜 E = 0) : IsEmpty ι ∧ IsETF 𝕜 Φ := by
  have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hd0
  have hemp : IsEmpty ι := ⟨fun i ↦ hΦ.isUnitNorm.ne_zero i (Subsingleton.elim (Φ i) 0)⟩
  refine ⟨hemp, ?_⟩
  refine isETF_iff.mpr ⟨isUnitNormTight_iff.mpr ⟨⟨1, ?_⟩, hΦ.isUnitNorm⟩,
    isEquiangular_iff.mpr ⟨hΦ.isUnitNorm, 0, le_rfl, fun i ↦ hemp.elim i⟩⟩
  refine isTight_iff.mpr ⟨zero_lt_one, fun x ↦ ?_⟩
  rw [Subsingleton.elim x 0, norm_zero, zero_pow two_ne_zero, mul_zero,
    Finset.sum_eq_zero fun i _ ↦ hemp.elim i]

private lemma isETF_of_card_le_one {Φ : ι → E} (hΦ : IsUnitNormFrame 𝕜 Φ)
    (hd : 0 < finrank 𝕜 E) (hm : Fintype.card ι ≤ 1) : IsETF 𝕜 Φ := by
  have hle : finrank 𝕜 E ≤ Fintype.card ι := IsFrame.finrank_le_card hΦ.isFrame
  have hd1 : finrank 𝕜 E = 1 := by omega
  have hm1 : Fintype.card ι = 1 := by omega
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hm
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hspan_top : Submodule.span 𝕜 {Φ i₀} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton (hΦ.isUnitNorm.ne_zero i₀), hd1]
  refine isETF_iff.mpr ⟨isUnitNormTight_iff.mpr ⟨⟨1, ?_⟩, hΦ.isUnitNorm⟩,
    isEquiangular_iff.mpr
      ⟨hΦ.isUnitNorm, 0, le_rfl, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩⟩
  refine isTight_iff.mpr ⟨zero_lt_one, fun x ↦ ?_⟩
  have hxmem : x ∈ Submodule.span 𝕜 {Φ i₀} := by rw [hspan_top]; trivial
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxmem
  have hterm : ‖⟪Φ i₀, c • Φ i₀⟫_𝕜‖ ^ 2 = 1 * ‖c • Φ i₀‖ ^ 2 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hΦ.isUnitNorm.norm_eq i₀,
      RCLike.ofReal_one, one_pow, mul_one, norm_smul, hΦ.isUnitNorm.norm_eq i₀, mul_one, one_mul]
  rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ False.elim (hji (Subsingleton.elim j i₀)))
    (fun h ↦ False.elim (h (Finset.mem_univ i₀))), hterm]

/-- **Welch bound.** Every finite unit-norm frame `Φ : ι → E` over `𝕜` in a finite-dimensional
inner product space `E` satisfies `welchBound (Fintype.card ι) (finrank 𝕜 E) ≤ coherence 𝕜 Φ`. -/
theorem welchBound_le_coherence {Φ : ι → E} (hΦ : IsUnitNormFrame 𝕜 Φ) :
    welchBound (Fintype.card ι) (finrank 𝕜 E) ≤ coherence 𝕜 Φ := by
  by_cases hd0 : finrank 𝕜 E = 0
  · obtain ⟨hemp, _⟩ := isETF_of_finrank_eq_zero hΦ hd0
    have hcard0 : Fintype.card ι = 0 := Fintype.card_eq_zero
    rw [hcard0, hd0, welchBound_self 0]
    exact coherence_nonneg Φ
  · have hd : 0 < finrank 𝕜 E := Nat.pos_of_ne_zero hd0
    by_cases hm : Fintype.card ι ≤ 1
    · rw [welchBound_eq_zero_of_le_one hm]
      exact coherence_nonneg Φ
    · have hm2 : 2 ≤ Fintype.card ι := by omega
      have hmaster := welch_master_identity hd hΦ.isUnitNorm (𝕜 := 𝕜)
      have hhs_nn : 0 ≤ ∑ k : Fin (finrank 𝕜 E),
          ‖frameOp 𝕜 Φ (stdOrthonormalBasis 𝕜 E k) -
            (((Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ) : ℝ) : 𝕜) •
              stdOrthonormalBasis 𝕜 E k‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hoff_nn : 0 ≤ ∑ p ∈ (Finset.univ : Finset ι).offDiag,
          (coherence 𝕜 Φ ^ 2 - ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2) :=
        Finset.sum_nonneg fun p hp ↦ sub_nonneg.mpr
          (pow_le_pow_left₀ (norm_nonneg _)
            (norm_inner_le_coherence Φ (Finset.mem_offDiag.mp hp).2.2) 2)
      have hle_mul :
          (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - finrank 𝕜 E) / (finrank 𝕜 E : ℝ) ≤
            (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * coherence 𝕜 Φ ^ 2 := by
        linarith
      have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
        have : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card ι)
        linarith
      have hden_pos : (0 : ℝ) < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) :=
        mul_pos hm_pos hm1_pos
      have hsq :
          ((Fintype.card ι : ℝ) - finrank 𝕜 E) / ((finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1)) ≤
            coherence 𝕜 Φ ^ 2 := by
        rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hd) hm1_pos)]
        have hstep : ((Fintype.card ι : ℝ) - finrank 𝕜 E) ≤
            ((finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1)) * coherence 𝕜 Φ ^ 2 := by
          have hd_pos : (0 : ℝ) < (finrank 𝕜 E : ℝ) := Nat.cast_pos.mpr hd
          have h1 : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - finrank 𝕜 E) ≤
              (Fintype.card ι : ℝ) *
                ((finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1) * coherence 𝕜 Φ ^ 2) := by
            have hmul := (div_le_iff₀ hd_pos).mp hle_mul
            linarith
          exact le_of_mul_le_mul_left h1 hm_pos
        linarith
      rw [welchBound_eq_sqrt hd hm2, ← Real.sqrt_sq (coherence_nonneg Φ)]
      exact Real.sqrt_le_sqrt hsq

/-- **Welch equality characterization.** A finite unit-norm frame `Φ : ι → E` over `𝕜` in a
finite-dimensional inner product space `E` saturates the Welch bound
`coherence 𝕜 Φ = welchBound (Fintype.card ι) (finrank 𝕜 E)` if and only if `Φ` is an
equiangular tight frame (`IsETF 𝕜 Φ`). -/
theorem coherence_eq_welchBound_iff_isETF {Φ : ι → E} (hΦ : IsUnitNormFrame 𝕜 Φ) :
    coherence 𝕜 Φ = welchBound (Fintype.card ι) (finrank 𝕜 E) ↔ IsETF 𝕜 Φ := by
  by_cases hd0 : finrank 𝕜 E = 0
  · obtain ⟨hemp, hetf⟩ := isETF_of_finrank_eq_zero hΦ hd0
    have hcard0 : Fintype.card ι = 0 := Fintype.card_eq_zero
    have hcoh0 : coherence 𝕜 Φ = 0 := coherence_eq_zero_of_card_le_one (by simp) Φ
    rw [hcard0, hd0, welchBound_self 0, hcoh0]
    exact ⟨fun _ ↦ hetf, fun _ ↦ rfl⟩
  · have hd : 0 < finrank 𝕜 E := Nat.pos_of_ne_zero hd0
    by_cases hm : Fintype.card ι ≤ 1
    · have hetf := isETF_of_card_le_one hΦ hd hm
      rw [welchBound_eq_zero_of_le_one hm, coherence_eq_zero_of_card_le_one hm Φ]
      exact ⟨fun _ ↦ hetf, fun _ ↦ rfl⟩
    · have hm2 : 2 ≤ Fintype.card ι := by omega
      have hdm : finrank 𝕜 E ≤ Fintype.card ι := IsFrame.finrank_le_card hΦ.isFrame
      have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
        have : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card ι)
        linarith
      have hd_pos : (0 : ℝ) < (finrank 𝕜 E : ℝ) := Nat.cast_pos.mpr hd
      have hrad_nn : 0 ≤ ((Fintype.card ι : ℝ) - finrank 𝕜 E) /
          ((finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
        refine div_nonneg ?_ (mul_pos hd_pos hm1_pos).le
        have : (finrank 𝕜 E : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hdm
        linarith
      have hmaster := welch_master_identity hd hΦ.isUnitNorm (𝕜 := 𝕜)
      have hhs_nn : 0 ≤ ∑ k : Fin (finrank 𝕜 E),
          ‖frameOp 𝕜 Φ (stdOrthonormalBasis 𝕜 E k) -
            (((Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ) : ℝ) : 𝕜) •
              stdOrthonormalBasis 𝕜 E k‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hoff_nn : 0 ≤ ∑ p ∈ (Finset.univ : Finset ι).offDiag,
          (coherence 𝕜 Φ ^ 2 - ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2) :=
        Finset.sum_nonneg fun p hp ↦ sub_nonneg.mpr
          (pow_le_pow_left₀ (norm_nonneg _)
            (norm_inner_le_coherence Φ (Finset.mem_offDiag.mp hp).2.2) 2)
      have hden_pos : (0 : ℝ) < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) :=
        mul_pos hm_pos hm1_pos
      have hsq_iff :
          coherence 𝕜 Φ = welchBound (Fintype.card ι) (finrank 𝕜 E) ↔
            ∑ k : Fin (finrank 𝕜 E),
                ‖frameOp 𝕜 Φ (stdOrthonormalBasis 𝕜 E k) -
                  (((Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ) : ℝ) : 𝕜) •
                    stdOrthonormalBasis 𝕜 E k‖ ^ 2 +
              ∑ p ∈ (Finset.univ : Finset ι).offDiag,
                (coherence 𝕜 Φ ^ 2 - ‖⟪Φ p.1, Φ p.2⟫_𝕜‖ ^ 2) = 0 := by
        rw [← sq_eq_sq₀ (coherence_nonneg Φ) (welchBound_nonneg _ _), welchBound_eq_sqrt hd hm2,
          Real.sq_sqrt hrad_nn]
        constructor
        · intro hsq
          have hmul : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * coherence 𝕜 Φ ^ 2 =
              (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - finrank 𝕜 E) / (finrank 𝕜 E : ℝ) := by
            rw [hsq]
            field_simp [hd_pos.ne', hm1_pos.ne']
          linarith
        · intro hzero
          have hmul : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * coherence 𝕜 Φ ^ 2 =
              (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - finrank 𝕜 E) / (finrank 𝕜 E : ℝ) := by
            linarith
          have hmul3 : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * coherence 𝕜 Φ ^ 2 *
              (finrank 𝕜 E : ℝ) =
              (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - finrank 𝕜 E) := by
            rw [hmul, div_mul_cancel₀ _ hd_pos.ne']
          have hmul4 : ((Fintype.card ι : ℝ) - 1) * coherence 𝕜 Φ ^ 2 * (finrank 𝕜 E : ℝ) =
              (Fintype.card ι : ℝ) - finrank 𝕜 E := by
            refine mul_left_cancel₀ hm_pos.ne' ?_
            linarith
          rw [eq_div_iff (mul_pos hd_pos hm1_pos).ne']
          linarith
      rw [hsq_iff, add_eq_zero_iff_of_nonneg hhs_nn hoff_nn,
        isTight_iff_sum_norm_frameOp_sub_smul_eq_zero hd (by omega : 0 < Fintype.card ι),
        isEquiangular_iff_sum_offDiag_coherence_sq_sub_eq_zero hΦ.isUnitNorm]
      refine ⟨fun ⟨ht, heq⟩ ↦ isETF_iff.mpr ⟨isUnitNormTight_iff.mpr ⟨⟨_, ht⟩, hΦ.isUnitNorm⟩,
        heq⟩, fun hetf ↦ ?_⟩
      exact ⟨hetf.isUnitNormTight.isTight_card_div_finrank hd, hetf.isEquiangular⟩

end WelchTheorem

/-! ### Planar Separation Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_symm_finTwo (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b], x⟫_ℝ = a * x 0 + b * x 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [EuclideanSpace.equiv, mul_comm]

private lemma inner_symm_symm_finTwo (a b c d : ℝ) :
    ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![c, d]⟫_ℝ = a * c + b * d := by
  rw [inner_symm_finTwo]
  simp [EuclideanSpace.equiv]

private lemma norm_symm_finTwo_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]‖ = 1 := by
  have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]‖ ^ 2 = 1 := by
    rw [norm_sq_finTwo]
    simp [EuclideanSpace.equiv, h]
  nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b])]

/-- The unit-norm Mercedes--Benz `3`-frame `((1, 0), (-1/2, √3/2), (-1/2, -√3/2))` in
`EuclideanSpace ℝ (Fin 2)`. -/
def mercedesBenzFrame : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(1 / 2), Real.sqrt 3 / 2]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(1 / 2), -(Real.sqrt 3 / 2)]

private lemma isUnitNorm_mercedesBenzFrame : IsUnitNorm mercedesBenzFrame := by
  rw [isUnitNorm_iff]
  intro i
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · exact norm_symm_finTwo_eq_one (by norm_num)
  · exact norm_symm_finTwo_eq_one (by nlinarith [hs3])
  · exact norm_symm_finTwo_eq_one (by nlinarith [hs3])

/-- `mercedesBenzFrame` is a `3 / 2`-tight frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isTight_mercedesBenzFrame : IsTight ℝ (3 / 2) mercedesBenzFrame := by
  refine isTight_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_three, norm_sq_finTwo]
  simp only [mercedesBenzFrame, inner_symm_finTwo, Real.norm_eq_abs, sq_abs]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hs3]
  ring

/-- `mercedesBenzFrame` is a finite unit-norm tight frame (FUNTF) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnitNormTight_mercedesBenzFrame : IsUnitNormTight ℝ mercedesBenzFrame :=
  isUnitNormTight_iff.mpr ⟨⟨3 / 2, isTight_mercedesBenzFrame⟩, isUnitNorm_mercedesBenzFrame⟩

private lemma inner_mercedesBenzFrame_offDiag {i j : Fin 3} (hij : i ≠ j) :
    ‖⟪mercedesBenzFrame i, mercedesBenzFrame j⟫_ℝ‖ = 1 / 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : ⟪mercedesBenzFrame i, mercedesBenzFrame j⟫_ℝ = -(1 / 2) := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact False.elim (hij rfl)
      | (simp only [mercedesBenzFrame, inner_symm_symm_finTwo]; nlinarith [hs3])
  rw [hval, Real.norm_eq_abs]
  norm_num

/-- `mercedesBenzFrame` is an equiangular tight frame (ETF) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isETF_mercedesBenzFrame : IsETF ℝ mercedesBenzFrame :=
  isETF_iff.mpr ⟨isUnitNormTight_mercedesBenzFrame,
    isEquiangular_iff.mpr ⟨isUnitNorm_mercedesBenzFrame, 1 / 2, by norm_num, fun _ _ hij ↦
      inner_mercedesBenzFrame_offDiag hij⟩⟩

/-- The pairwise coherence of `mercedesBenzFrame` equals `1 / 2`. -/
theorem coherence_mercedesBenzFrame : coherence ℝ mercedesBenzFrame = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · exact (coherence_le_iff (by norm_num)).mpr fun i j hij ↦
      (inner_mercedesBenzFrame_offDiag hij).le
  · calc (1 / 2 : ℝ) = ‖⟪mercedesBenzFrame 0, mercedesBenzFrame 1⟫_ℝ‖ :=
        (inner_mercedesBenzFrame_offDiag (by decide)).symm
      _ ≤ coherence ℝ mercedesBenzFrame := norm_inner_le_coherence mercedesBenzFrame (by decide)

/-- `mercedesBenzFrame` saturates the Welch bound `welchBound 3 2 = 1 / 2`. -/
theorem coherence_mercedesBenzFrame_eq_welchBound :
    coherence ℝ mercedesBenzFrame = welchBound 3 2 := by
  have h := (coherence_eq_welchBound_iff_isETF
    isUnitNormTight_mercedesBenzFrame.isUnitNormFrame).mpr isETF_mercedesBenzFrame
  simpa using h

/-- The non-tight unit-norm `3`-frame `((1, 0), (0, 1), (1/√2, 1/√2))` in
`EuclideanSpace ℝ (Fin 2)`. -/
def nonTightUnitNormFrame : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / Real.sqrt 2, 1 / Real.sqrt 2]

private lemma isUnitNorm_nonTightUnitNormFrame : IsUnitNorm nonTightUnitNormFrame := by
  rw [isUnitNorm_iff]
  intro i
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases i
  · exact norm_symm_finTwo_eq_one (by norm_num)
  · exact norm_symm_finTwo_eq_one (by norm_num)
  · refine norm_symm_finTwo_eq_one ?_
    field_simp [hs2_ne]
    nlinarith [hs2]

private lemma sum_inner_sq_nonTightUnitNormFrame (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, ‖⟪nonTightUnitNormFrame i, x⟫_ℝ‖ ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 / 2 := by
  rw [Fin.sum_univ_three]
  simp only [nonTightUnitNormFrame, inner_symm_finTwo, Real.norm_eq_abs, sq_abs]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2_ne]
  rw [hs2]
  ring

/-- `nonTightUnitNormFrame` has exact frame bounds `(1, 2)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasBounds_nonTightUnitNormFrame : HasBounds ℝ 1 2 nonTightUnitNormFrame := by
  refine hasBounds_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [sum_inner_sq_nonTightUnitNormFrame, norm_sq_finTwo]
  have hsq_nn : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
  have hsq_le : (x 0 + x 1) ^ 2 ≤ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    nlinarith [sq_nonneg (x 0 - x 1)]
  constructor <;> linarith

/-- `nonTightUnitNormFrame` is a unit-norm frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnitNormFrame_nonTightUnitNormFrame : IsUnitNormFrame ℝ nonTightUnitNormFrame :=
  isUnitNormFrame_iff.mpr
    ⟨hasBounds_nonTightUnitNormFrame.isFrame, isUnitNorm_nonTightUnitNormFrame⟩

/-- `nonTightUnitNormFrame` is not `A`-tight for any `A : ℝ`. -/
theorem not_isTight_nonTightUnitNormFrame (A : ℝ) : ¬ IsTight ℝ A nonTightUnitNormFrame := by
  intro h
  have h1 := h.sum_norm_inner_sq ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1])
  have h2 := h.sum_norm_inner_sq ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1])
  rw [sum_inner_sq_nonTightUnitNormFrame, norm_sq_finTwo] at h1 h2
  simp [EuclideanSpace.equiv] at h1 h2
  linarith

/-- `nonTightUnitNormFrame` is injective. -/
theorem injective_nonTightUnitNormFrame : Function.Injective nonTightUnitNormFrame := by
  intro i j hij
  have hs2_pos : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
  fin_cases i <;> fin_cases j <;>
    simp [nonTightUnitNormFrame, EuclideanSpace.equiv] at h0 h1 <;>
    rfl

private lemma norm_inner_nonTightUnitNormFrame_le {i j : Fin 3} (hij : i ≠ j) :
    ‖⟪nonTightUnitNormFrame i, nonTightUnitNormFrame j⟫_ℝ‖ ≤ 1 / Real.sqrt 2 := by
  have habs : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg 2)
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (hij rfl)
    | (simp only [nonTightUnitNormFrame, inner_symm_symm_finTwo, Real.norm_eq_abs];
        norm_num [habs])

/-- The pairwise coherence of `nonTightUnitNormFrame` equals `1 / √2`. -/
theorem coherence_nonTightUnitNormFrame :
    coherence ℝ nonTightUnitNormFrame = 1 / Real.sqrt 2 := by
  have hs2_pos : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  refine le_antisymm ((coherence_le_iff hs2_pos.le).mpr fun _ _ hij ↦
    norm_inner_nonTightUnitNormFrame_le hij) ?_
  have h02 : ‖⟪nonTightUnitNormFrame 0, nonTightUnitNormFrame 2⟫_ℝ‖ = 1 / Real.sqrt 2 := by
    simp only [nonTightUnitNormFrame, inner_symm_symm_finTwo, Real.norm_eq_abs]
    norm_num [abs_of_pos hs2_pos]
  exact h02.symm.trans_le (norm_inner_le_coherence nonTightUnitNormFrame (by decide))

/-- `nonTightUnitNormFrame` strictly fails Welch saturation:
`welchBound 3 2 < coherence ℝ nonTightUnitNormFrame`. -/
theorem welchBound_lt_coherence_nonTightUnitNormFrame :
    welchBound 3 2 < coherence ℝ nonTightUnitNormFrame := by
  rw [← coherence_mercedesBenzFrame_eq_welchBound, coherence_mercedesBenzFrame,
    coherence_nonTightUnitNormFrame]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact one_div_lt_one_div_of_lt hs2_pos hs2_lt

/-- The `(4, 2)` MUB union unit-norm frame `((1, 0), (0, 1), (1/√2, 1/√2), (1/√2, -1/√2))` in
`EuclideanSpace ℝ (Fin 2)`. -/
def mubUnionFrame : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  | 3 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

private lemma isUnitNorm_mubUnionFrame : IsUnitNorm mubUnionFrame := by
  rw [isUnitNorm_iff]
  intro i
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases i
  · exact norm_symm_finTwo_eq_one (by norm_num)
  · exact norm_symm_finTwo_eq_one (by norm_num)
  · refine norm_symm_finTwo_eq_one ?_
    field_simp [hs2_ne]
    nlinarith [hs2]
  · refine norm_symm_finTwo_eq_one ?_
    field_simp [hs2_ne]
    nlinarith [hs2]

/-- `mubUnionFrame` is a `2`-tight frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isTight_mubUnionFrame : IsTight ℝ 2 mubUnionFrame := by
  refine isTight_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_four, norm_sq_finTwo]
  simp only [mubUnionFrame, inner_symm_finTwo, Real.norm_eq_abs, sq_abs]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2_ne]
  rw [hs2]
  ring

/-- `mubUnionFrame` is a finite unit-norm tight frame (FUNTF) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnitNormTight_mubUnionFrame : IsUnitNormTight ℝ mubUnionFrame :=
  isUnitNormTight_iff.mpr ⟨⟨2, isTight_mubUnionFrame⟩, isUnitNorm_mubUnionFrame⟩

/-- `mubUnionFrame` is not equiangular. -/
theorem not_isEquiangular_mubUnionFrame : ¬ IsEquiangular ℝ mubUnionFrame := by
  intro h
  have h01 : ‖⟪mubUnionFrame 0, mubUnionFrame 1⟫_ℝ‖ = coherence ℝ mubUnionFrame :=
    h.forall_norm_inner_eq_coherence (by decide)
  have h02 : ‖⟪mubUnionFrame 0, mubUnionFrame 2⟫_ℝ‖ = coherence ℝ mubUnionFrame :=
    h.forall_norm_inner_eq_coherence (by decide)
  have hzero : ‖⟪mubUnionFrame 0, mubUnionFrame 1⟫_ℝ‖ = 0 := by
    simp only [mubUnionFrame, inner_symm_symm_finTwo]
    norm_num
  have hpos : 0 < ‖⟪mubUnionFrame 0, mubUnionFrame 2⟫_ℝ‖ := by
    simp only [mubUnionFrame, inner_symm_symm_finTwo, Real.norm_eq_abs]
    simp
  linarith

/-- `mubUnionFrame` is a tight unit-norm frame yet not an ETF. -/
theorem not_isETF_mubUnionFrame : ¬ IsETF ℝ mubUnionFrame :=
  fun h ↦ not_isEquiangular_mubUnionFrame h.isEquiangular

private lemma norm_inner_mubUnionFrame_le {i j : Fin 4} (hij : i ≠ j) :
    ‖⟪mubUnionFrame i, mubUnionFrame j⟫_ℝ‖ ≤ 1 / Real.sqrt 2 := by
  have habs : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg 2)
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (hij rfl)
    | (simp only [mubUnionFrame, inner_symm_symm_finTwo, Real.norm_eq_abs];
        norm_num [habs])

/-- The pairwise coherence of `mubUnionFrame` equals `1 / √2`. -/
theorem coherence_mubUnionFrame : coherence ℝ mubUnionFrame = 1 / Real.sqrt 2 := by
  have hs2_pos : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  refine le_antisymm ((coherence_le_iff hs2_pos.le).mpr fun _ _ hij ↦
    norm_inner_mubUnionFrame_le hij) ?_
  have h02 : ‖⟪mubUnionFrame 0, mubUnionFrame 2⟫_ℝ‖ = 1 / Real.sqrt 2 := by
    simp only [mubUnionFrame, inner_symm_symm_finTwo, Real.norm_eq_abs]
    norm_num [abs_of_pos hs2_pos]
  exact h02.symm.trans_le (norm_inner_le_coherence mubUnionFrame (by decide))

/-- `mubUnionFrame` strictly fails Welch saturation:
`welchBound 4 2 < coherence ℝ mubUnionFrame`. -/
theorem welchBound_lt_coherence_mubUnionFrame :
    welchBound 4 2 < coherence ℝ mubUnionFrame := by
  rw [welchBound_eq_sqrt (by norm_num) (by norm_num), coherence_mubUnionFrame]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : (((4 : ℝ) - 2) / ((2 : ℝ) * ((4 : ℝ) - 1))) < (1 / Real.sqrt 2) ^ 2 := by
    rw [one_div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← Real.sqrt_sq (one_div_pos.mpr hs2_pos).le]
  exact Real.sqrt_lt_sqrt (by norm_num) hsq_lt

end PlanarWitnesses

end PaperLib.FiniteFrame
