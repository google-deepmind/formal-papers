module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.InnerProductSpace.NumericalRangeCompression

/-!
# Width, Indiameter, Inradius, and Elliptical Width of Numerical Ranges

For subsets $\Lambda \subseteq \mathbb{C}$ and complex square matrices
$X \in M_{n \times n}(\mathbb{C})$, this module defines and develops the width $\omega(\Lambda)$,
indiameter $\delta(\Lambda)$, inradius $\varepsilon(\Lambda) = \delta(\Lambda)/2$, the matrix
numerical-range invariants $\omega(X)$, $\delta(X)$, $\varepsilon(X)$, the elliptical width
$\delta_2(X) = \sup_{\dim \mathcal{S} = 2} \delta(X_{\mathcal{S}})$, essentially Hermitian
matrices $X = \alpha H + \beta I$, and the open conjecture and sharpness questions for positive
block matrices.

## Main declarations

- `Set.complexDirectionalWidth`, `Set.complexWidth`, `Set.complexIndiameter`,
  `Set.complexInradius`: directional support width, minimal strip width, inscribed disk diameter,
  and inradius of subsets of $\mathbb{C}$.
- `Matrix.numericalRangeWidth`, `Matrix.numericalRangeIndiameter`,
  `Matrix.numericalRangeInradius`, `Matrix.ellipticalWidth`, `Matrix.IsEssentiallyHermitian`:
  numerical-range width, indiameter, inradius, two-dimensional compression elliptical width, and
  affine-Hermitian classification.
- `Set.complexIndiameter_le_complexWidth`, `Matrix.ellipticalWidth_le_numericalRangeIndiameter`,
  `Matrix.numericalRangeIndiameter_le_numericalRangeWidth`,
  `Matrix.numericalRangeWidth_conjTranspose_mul_mul_unitary`,
  `Matrix.ellipticalWidth_conjTranspose_mul_mul_unitary`: monotonicity, unitary invariance, and
  hierarchy $\delta_2(X) \le \delta(X) \le \omega(X)$.
- `Matrix.BourinLeeEssentialHermitianConjecture`, `Matrix.BourinLeeSharpnessQuestion`,
  `Matrix.BourinLeeSharpnessZeroQuestion`: open conjecture and sharpness questions for positive
  $2 \times 2$ block matrices.

## Source correspondence

- `Set.complexDirectionalWidth`, `Set.complexWidth`,
  `Set.complexIndiameter`, `Set.complexInradius`, `Matrix.numericalRangeWidth`,
  `Matrix.numericalRangeIndiameter`, `Matrix.numericalRangeInradius`, `Matrix.ellipticalWidth`,
  `Matrix.IsEssentiallyHermitian`.
- `Set.complexIndiameter_nonneg`,
  `Set.complexIndiameter_le_complexWidth`, `Set.complexWidth_mono`, `Set.complexIndiameter_mono`,
  `Matrix.numericalRangeWidth_nonneg`, `Matrix.numericalRangeIndiameter_nonneg`,
  `Matrix.ellipticalWidth_nonneg`, `Matrix.ellipticalWidth_le_numericalRangeIndiameter`,
  `Matrix.numericalRangeIndiameter_le_numericalRangeWidth`,
  `Matrix.numericalRangeIndiameter_le_two_mul_l2_opNorm`,
  `Matrix.numericalRangeWidth_conjTranspose_mul_mul_unitary`,
  `Matrix.numericalRangeIndiameter_conjTranspose_mul_mul_unitary`,
  `Matrix.ellipticalWidth_conjTranspose_mul_mul_unitary`,
  `Matrix.numericalRangeWidth_smul_add_smul_one`,
  `Matrix.numericalRangeIndiameter_smul_add_smul_one`,
  `Matrix.ellipticalWidth_smul_add_smul_one`,
  `Matrix.IsEssentiallyHermitian.numericalRangeWidth_eq_zero`,
  `Matrix.IsEssentiallyHermitian.ellipticalWidth_eq_zero`.
-
  `Matrix.BourinLeeEssentialHermitianConjecture`, `Matrix.BourinLeeSharpnessQuestion`,
  `Matrix.BourinLeeSharpnessZeroQuestion`.

## References

* Jean-Christophe Bourin, Eun-Young Lee, *Eigenvalue inequalities for positive block matrices
  with the inradius of the numerical range*, arXiv:2111.15180 (2021) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Pointwise

namespace Set

/-! ### Planar Width, Indiameter, and Inradius -/

private lemma bddAbove_re_star_mul_image {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (u : ℂ) :
    BddAbove ((fun z : ℂ ↦ (star u * z).re) '' Λ) := by
  obtain ⟨R, hR⟩ := hΛ.subset_closedBall (0 : ℂ)
  refine ⟨‖u‖ * max R 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzR : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 0)
  calc
    (star u * z).re ≤ ‖star u * z‖ := Complex.re_le_norm _
    _ = ‖u‖ * ‖z‖ := by rw [norm_mul, norm_star]
    _ ≤ ‖u‖ * max R 0 := mul_le_mul_of_nonneg_left hzR (norm_nonneg u)

private lemma bddBelow_re_star_mul_image {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (u : ℂ) :
    BddBelow ((fun z : ℂ ↦ (star u * z).re) '' Λ) := by
  obtain ⟨R, hR⟩ := hΛ.subset_closedBall (0 : ℂ)
  refine ⟨-(‖u‖ * max R 0), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzR : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left R 0)
  have hnorm : ‖star u * z‖ ≤ ‖u‖ * max R 0 := by
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left hzR (norm_nonneg u)
  exact neg_le_of_abs_le ((Complex.abs_re_le_norm (star u * z)).trans hnorm)

private lemma sSup_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hb : BddAbove S) (c : ℝ) :
    sSup ((fun t : ℝ ↦ t + c) '' S) = sSup S + c := by
  have hb' : BddAbove ((fun t : ℝ ↦ t + c) '' S) := by
    obtain ⟨M, hM⟩ := hb
    exact ⟨M + c, by rintro _ ⟨t, ht, rfl⟩; exact add_le_add_left (hM ht) c⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact add_le_add_left (le_csSup hb ht) c
  · have hle : sSup S ≤ sSup ((fun t : ℝ ↦ t + c) '' S) - c := by
      refine csSup_le hne fun t ht ↦ ?_
      have h1 : t + c ≤ sSup ((fun t : ℝ ↦ t + c) '' S) := le_csSup hb' ⟨t, ht, rfl⟩
      linarith
    linarith

private lemma sInf_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hb : BddBelow S) (c : ℝ) :
    sInf ((fun t : ℝ ↦ t + c) '' S) = sInf S + c := by
  have hb' : BddBelow ((fun t : ℝ ↦ t + c) '' S) := by
    obtain ⟨m, hm⟩ := hb
    exact ⟨m + c, by rintro _ ⟨t, ht, rfl⟩; exact add_le_add_left (hm ht) c⟩
  refine le_antisymm ?_ ?_
  · have hle : sInf ((fun t : ℝ ↦ t + c) '' S) - c ≤ sInf S := by
      refine le_csInf hne fun t ht ↦ ?_
      have h1 : sInf ((fun t : ℝ ↦ t + c) '' S) ≤ t + c := csInf_le hb' ⟨t, ht, rfl⟩
      linarith
    linarith
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hle := csInf_le hb ht
    dsimp only
    linarith

private lemma isBounded_singleton_zero : Bornology.IsBounded ({(0 : ℂ)} : Set ℂ) :=
  isBounded_iff_forall_norm_le.mpr ⟨0, by simp⟩

/-- Directional support width `sup_{z ∈ Λ} Re(u* z) - inf_{z ∈ Λ} Re(u* z)` of a nonempty bounded
subset `Λ ⊆ ℂ` in direction `u`, extended by `0` outside nonempty bounded sets. -/
@[expose] def complexDirectionalWidth (Λ : Set ℂ) (u : ℂ) : ℝ :=
  @ite _ (Λ.Nonempty ∧ Bornology.IsBounded Λ) (Classical.propDecidable _)
    (sSup ((fun z : ℂ ↦ (star u * z).re) '' Λ) - sInf ((fun z : ℂ ↦ (star u * z).re) '' Λ)) 0

/-- Definitional expansion of `Set.complexDirectionalWidth`. -/
theorem complexDirectionalWidth_def (Λ : Set ℂ) (u : ℂ) :
    complexDirectionalWidth Λ u =
      @ite _ (Λ.Nonempty ∧ Bornology.IsBounded Λ) (Classical.propDecidable _)
        (sSup ((fun z : ℂ ↦ (star u * z).re) '' Λ) - sInf ((fun z : ℂ ↦ (star u * z).re) '' Λ))
        0 := rfl

/-- Evaluation formula for `Set.complexDirectionalWidth` on nonempty bounded sets. -/
@[simp]
theorem complexDirectionalWidth_of_nonempty_isBounded {Λ : Set ℂ} (hne : Λ.Nonempty)
    (hb : Bornology.IsBounded Λ) (u : ℂ) :
    complexDirectionalWidth Λ u =
      sSup ((fun z : ℂ ↦ (star u * z).re) '' Λ) - sInf ((fun z : ℂ ↦ (star u * z).re) '' Λ) := by
  rw [complexDirectionalWidth_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hne, hb⟩ h

/-- `Set.complexDirectionalWidth` is always nonnegative. -/
theorem complexDirectionalWidth_nonneg (Λ : Set ℂ) (u : ℂ) : 0 ≤ complexDirectionalWidth Λ u := by
  rw [complexDirectionalWidth_def]
  split_ifs with h
  · obtain ⟨hne, hb⟩ := h
    have hle := csInf_le_csSup (hne.image _)
      (bddBelow_re_star_mul_image hb u) (bddAbove_re_star_mul_image hb u)
    linarith
  · exact le_rfl

/-- Minimal strip width `inf_{|u| = 1} complexDirectionalWidth Λ u` of a nonempty bounded subset
`Λ ⊆ ℂ`, extended by `0` outside nonempty bounded sets. -/
@[expose] def complexWidth (Λ : Set ℂ) : ℝ :=
  @ite _ (Λ.Nonempty ∧ Bornology.IsBounded Λ) (Classical.propDecidable _)
    (sInf {w : ℝ | ∃ u : ℂ, ‖u‖ = 1 ∧ complexDirectionalWidth Λ u = w}) 0

/-- Definitional expansion of `Set.complexWidth`. -/
theorem complexWidth_def (Λ : Set ℂ) :
    complexWidth Λ =
      @ite _ (Λ.Nonempty ∧ Bornology.IsBounded Λ) (Classical.propDecidable _)
        (sInf {w : ℝ | ∃ u : ℂ, ‖u‖ = 1 ∧ complexDirectionalWidth Λ u = w}) 0 := rfl

/-- `Set.complexWidth` is always nonnegative. -/
theorem complexWidth_nonneg (Λ : Set ℂ) : 0 ≤ complexWidth Λ := by
  rw [complexWidth_def]
  split_ifs with h
  · refine Real.sInf_nonneg ?_
    rintro _ ⟨u, -, rfl⟩
    exact complexDirectionalWidth_nonneg Λ u
  · exact le_rfl

/-- `Set.complexWidth Λ` is bounded above by every unit-directional width. -/
theorem complexWidth_le_complexDirectionalWidth {Λ : Set ℂ} (hne : Λ.Nonempty)
    (hb : Bornology.IsBounded Λ) {u : ℂ} (hu : ‖u‖ = 1) :
    complexWidth Λ ≤ complexDirectionalWidth Λ u := by
  rw [complexWidth_def]
  split_ifs with h
  · refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
    rintro _ ⟨v, -, rfl⟩
    exact complexDirectionalWidth_nonneg Λ v
  · exact absurd ⟨hne, hb⟩ h

/-- Indiameter `sup {d ≥ 0 | ∃ c : ℂ, closedBall c (d / 2) ⊆ Λ}` of a nonempty bounded subset
`Λ ⊆ ℂ`, representing the diameter of the largest closed disk contained in `Λ`. -/
@[expose] def complexIndiameter (Λ : Set ℂ) : ℝ :=
  @ite _ (Λ.Nonempty ∧ Bornology.IsBounded Λ) (Classical.propDecidable _)
    (sSup {d : ℝ | 0 ≤ d ∧ ∃ c : ℂ, Metric.closedBall c (d / 2) ⊆ Λ}) 0

/-- Definitional expansion of `Set.complexIndiameter`. -/
theorem complexIndiameter_def (Λ : Set ℂ) :
    complexIndiameter Λ =
      @ite _ (Λ.Nonempty ∧ Bornology.IsBounded Λ) (Classical.propDecidable _)
        (sSup {d : ℝ | 0 ≤ d ∧ ∃ c : ℂ, Metric.closedBall c (d / 2) ⊆ Λ}) 0 := rfl

/-- Inradius `complexIndiameter Λ / 2` of a subset `Λ ⊆ ℂ`. -/
@[expose] def complexInradius (Λ : Set ℂ) : ℝ :=
  complexIndiameter Λ / 2

/-- Definitional expansion of `Set.complexInradius`. -/
theorem complexInradius_def (Λ : Set ℂ) : complexInradius Λ = complexIndiameter Λ / 2 := rfl

private lemma bddAbove_indiameter_set {Λ : Set ℂ} (hb : Bornology.IsBounded Λ) :
    BddAbove {d : ℝ | 0 ≤ d ∧ ∃ c : ℂ, Metric.closedBall c (d / 2) ⊆ Λ} := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
  refine ⟨2 * max R 0, ?_⟩
  rintro d ⟨hd, c, hc⟩
  have h1 : c + ((d / 2 : ℝ) : ℂ) ∈ Metric.closedBall c (d / 2) := by
    rw [Metric.mem_closedBall, dist_self_add_left, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have h2 : c - ((d / 2 : ℝ) : ℂ) ∈ Metric.closedBall c (d / 2) := by
    rw [Metric.mem_closedBall, dist_self_sub_left, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hn1 : ‖c + ((d / 2 : ℝ) : ℂ)‖ ≤ max R 0 :=
    (mem_closedBall_zero_iff.mp (hR (hc h1))).trans (le_max_left R 0)
  have hn2 : ‖c - ((d / 2 : ℝ) : ℂ)‖ ≤ max R 0 :=
    (mem_closedBall_zero_iff.mp (hR (hc h2))).trans (le_max_left R 0)
  have hdiff : (c + ((d / 2 : ℝ) : ℂ)) - (c - ((d / 2 : ℝ) : ℂ)) = (d : ℂ) := by
    push_cast; ring
  have hd_norm : d = ‖(d : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hd]
  rw [hd_norm, ← hdiff]
  exact (norm_sub_le _ _).trans (by linarith)

private lemma zero_mem_indiameter_set {Λ : Set ℂ} (hne : Λ.Nonempty) :
    (0 : ℝ) ∈ {d : ℝ | 0 ≤ d ∧ ∃ c : ℂ, Metric.closedBall c (d / 2) ⊆ Λ} := by
  obtain ⟨c, hc⟩ := hne
  refine ⟨le_rfl, c, ?_⟩
  rw [zero_div, Metric.closedBall_zero, singleton_subset_iff]
  exact hc

/-- `Set.complexIndiameter` is always nonnegative. -/
theorem complexIndiameter_nonneg (Λ : Set ℂ) : 0 ≤ complexIndiameter Λ := by
  rw [complexIndiameter_def]
  split_ifs with h
  · exact le_csSup (bddAbove_indiameter_set h.2) (zero_mem_indiameter_set h.1)
  · exact le_rfl

/-- `Set.complexInradius` is always nonnegative. -/
theorem complexInradius_nonneg (Λ : Set ℂ) : 0 ≤ complexInradius Λ :=
  div_nonneg (complexIndiameter_nonneg Λ) (by norm_num)

/-- Any closed disk of diameter `d ≥ 0` contained in `Λ` bounds `complexIndiameter Λ` from below. -/
theorem le_complexIndiameter_of_closedBall_subset {Λ : Set ℂ} (hb : Bornology.IsBounded Λ)
    {c : ℂ} {d : ℝ} (hd : 0 ≤ d) (hsub : Metric.closedBall c (d / 2) ⊆ Λ) :
    d ≤ complexIndiameter Λ := by
  have hne : Λ.Nonempty := ⟨c, hsub (Metric.mem_closedBall_self (by linarith))⟩
  rw [complexIndiameter_def]
  split_ifs with h
  · exact le_csSup (bddAbove_indiameter_set hb) ⟨hd, c, hsub⟩
  · exact absurd ⟨hne, hb⟩ h

/-- The indiameter of any subset of `ℂ` is at most its strip width. -/
theorem complexIndiameter_le_complexWidth (Λ : Set ℂ) :
    complexIndiameter Λ ≤ complexWidth Λ := by
  rw [complexIndiameter_def, complexWidth_def]
  split_ifs with h
  · obtain ⟨hne, hb⟩ := h
    refine csSup_le ⟨0, zero_mem_indiameter_set hne⟩ ?_
    rintro d ⟨hd, c, hsub⟩
    refine le_csInf ⟨complexDirectionalWidth Λ 1, ⟨1, norm_one, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [complexDirectionalWidth_of_nonempty_isBounded hne hb]
    have hp : c + ((d / 2 : ℝ) : ℂ) * u ∈ Metric.closedBall c (d / 2) := by
      rw [Metric.mem_closedBall, dist_self_add_left, norm_mul, hu, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hm : c - ((d / 2 : ℝ) : ℂ) * u ∈ Metric.closedBall c (d / 2) := by
      rw [Metric.mem_closedBall, dist_self_sub_left, norm_mul, hu, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hsup : (star u * (c + ((d / 2 : ℝ) : ℂ) * u)).re ≤
        sSup ((fun z : ℂ ↦ (star u * z).re) '' Λ) :=
      le_csSup (bddAbove_re_star_mul_image hb u) ⟨_, hsub hp, rfl⟩
    have hinf : sInf ((fun z : ℂ ↦ (star u * z).re) '' Λ) ≤
        (star u * (c - ((d / 2 : ℝ) : ℂ) * u)).re :=
      csInf_le (bddBelow_re_star_mul_image hb u) ⟨_, hsub hm, rfl⟩
    have hu_sq : star u * u = (1 : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', hu, Complex.ofReal_one, one_pow]
    have hcalc1 : (star u * (c + ((d / 2 : ℝ) : ℂ) * u)).re = (star u * c).re + d / 2 := by
      have : star u * (c + ((d / 2 : ℝ) : ℂ) * u) =
          star u * c + ((d / 2 : ℝ) : ℂ) * (star u * u) := by ring
      rw [this, hu_sq, mul_one, Complex.add_re, Complex.ofReal_re]
    have hcalc2 : (star u * (c - ((d / 2 : ℝ) : ℂ) * u)).re = (star u * c).re - d / 2 := by
      have : star u * (c - ((d / 2 : ℝ) : ℂ) * u) =
          star u * c - ((d / 2 : ℝ) : ℂ) * (star u * u) := by ring
      rw [this, hu_sq, mul_one, Complex.sub_re, Complex.ofReal_re]
    linarith
  · exact le_rfl

/-- Monotonicity of `Set.complexIndiameter` under set inclusion. -/
theorem complexIndiameter_mono {Λ₁ Λ₂ : Set ℂ} (hsub : Λ₁ ⊆ Λ₂) (hne : Λ₁.Nonempty)
    (hb : Bornology.IsBounded Λ₂) : complexIndiameter Λ₁ ≤ complexIndiameter Λ₂ := by
  have hb₁ : Bornology.IsBounded Λ₁ := hb.subset hsub
  rw [complexIndiameter_def]
  split_ifs with h
  · refine csSup_le ⟨0, zero_mem_indiameter_set hne⟩ ?_
    rintro d ⟨hd, c, hball⟩
    exact le_complexIndiameter_of_closedBall_subset hb hd (hball.trans hsub)
  · exact absurd ⟨hne, hb₁⟩ h

/-- Monotonicity of `Set.complexWidth` under set inclusion. -/
theorem complexWidth_mono {Λ₁ Λ₂ : Set ℂ} (hsub : Λ₁ ⊆ Λ₂) (hne : Λ₁.Nonempty)
    (hb : Bornology.IsBounded Λ₂) : complexWidth Λ₁ ≤ complexWidth Λ₂ := by
  have hb₁ : Bornology.IsBounded Λ₁ := hb.subset hsub
  have hne₂ : Λ₂.Nonempty := hne.mono hsub
  have h1 : Λ₁.Nonempty ∧ Bornology.IsBounded Λ₁ := ⟨hne, hb₁⟩
  have h2 : Λ₂.Nonempty ∧ Bornology.IsBounded Λ₂ := ⟨hne₂, hb⟩
  rw [complexWidth_def, complexWidth_def, ite_eq_left h1, ite_eq_left h2]
  have hne_set : {w : ℝ | ∃ u : ℂ, ‖u‖ = 1 ∧ complexDirectionalWidth Λ₂ u = w}.Nonempty :=
    ⟨complexDirectionalWidth Λ₂ 1, 1, norm_one, rfl⟩
  refine le_csInf hne_set ?_
  rintro _ ⟨u, hu, rfl⟩
  have hle_u := complexWidth_le_complexDirectionalWidth hne hb₁ hu
  rw [complexWidth_def, ite_eq_left h1] at hle_u
  refine hle_u.trans ?_
  rw [complexDirectionalWidth_of_nonempty_isBounded hne hb₁,
    complexDirectionalWidth_of_nonempty_isBounded hne₂ hb]
  have himg : (fun z : ℂ ↦ (star u * z).re) '' Λ₁ ⊆ (fun z : ℂ ↦ (star u * z).re) '' Λ₂ :=
    image_mono hsub
  have hsup := csSup_le_csSup (bddAbove_re_star_mul_image hb u) (hne.image _) himg
  have hinf := csInf_le_csInf (bddBelow_re_star_mul_image hb u) (hne.image _) himg
  linarith

private lemma isBounded_image_unit_mul_add {Λ : Set ℂ} (hb : Bornology.IsBounded Λ) {α : ℂ}
    (hα : ‖α‖ = 1) (β : ℂ) : Bornology.IsBounded ((fun z : ℂ ↦ α * z + β) '' Λ) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 0 + ‖β‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzR : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left _ _)
  calc
    ‖α * z + β‖ ≤ ‖α * z‖ + ‖β‖ := norm_add_le _ _
    _ = ‖z‖ + ‖β‖ := by rw [norm_mul, hα, one_mul]
    _ ≤ max R 0 + ‖β‖ := by linarith

private lemma isBounded_of_image_unit_mul_add {Λ : Set ℂ} {α : ℂ} (hα : ‖α‖ = 1) (β : ℂ)
    (hb' : Bornology.IsBounded ((fun z : ℂ ↦ α * z + β) '' Λ)) : Bornology.IsBounded Λ := by
  obtain ⟨R, hR⟩ := hb'.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 0 + ‖β‖, fun z hz ↦ ?_⟩
  have hz' : ‖α * z + β‖ ≤ max R 0 :=
    (mem_closedBall_zero_iff.mp (hR ⟨z, hz, rfl⟩)).trans (le_max_left _ _)
  have : ‖z‖ = ‖(α * z + β) - β‖ := by rw [add_sub_cancel_right, norm_mul, hα, one_mul]
  rw [this]
  exact (norm_sub_le _ _).trans (by linarith)

private lemma complexDirectionalWidth_image_affine {Λ : Set ℂ} (hne : Λ.Nonempty)
    (hb : Bornology.IsBounded Λ) {α : ℂ} (hα : ‖α‖ = 1) (β u : ℂ) :
    complexDirectionalWidth ((fun z : ℂ ↦ α * z + β) '' Λ) u =
      complexDirectionalWidth Λ (star α * u) := by
  have hne' : ((fun z : ℂ ↦ α * z + β) '' Λ).Nonempty := hne.image _
  have hb' := isBounded_image_unit_mul_add hb hα β
  rw [complexDirectionalWidth_of_nonempty_isBounded hne' hb',
    complexDirectionalWidth_of_nonempty_isBounded hne hb]
  have himg : (fun w : ℂ ↦ (star u * w).re) '' ((fun z : ℂ ↦ α * z + β) '' Λ) =
      (fun t : ℝ ↦ t + (star u * β).re) '' ((fun z : ℂ ↦ (star (star α * u) * z).re) '' Λ) := by
    ext x
    simp only [mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩⟩ <;>
    · rw [← h]
      have : star u * (α * z + β) = star (star α * u) * z + star u * β := by
        rw [star_mul, star_star]; ring
      rw [this, Complex.add_re]
  rw [himg, sSup_image_add_const (hne.image _) (bddAbove_re_star_mul_image hb (star α * u)),
    sInf_image_add_const (hne.image _) (bddBelow_re_star_mul_image hb (star α * u))]
  ring

/-- Rigid motions `z ↦ α * z + β` (`‖α‖ = 1`) preserve `Set.complexWidth`. -/
theorem complexWidth_image_unit_mul_add (Λ : Set ℂ) {α : ℂ} (hα : ‖α‖ = 1) (β : ℂ) :
    complexWidth ((fun z : ℂ ↦ α * z + β) '' Λ) = complexWidth Λ := by
  by_cases h0 : Λ.Nonempty ∧ Bornology.IsBounded Λ
  · have hne := h0.1
    have hb := h0.2
    have h0' : ((fun z : ℂ ↦ α * z + β) '' Λ).Nonempty ∧
        Bornology.IsBounded ((fun z : ℂ ↦ α * z + β) '' Λ) :=
      ⟨hne.image _, isBounded_image_unit_mul_add hb hα β⟩
    rw [complexWidth_def, complexWidth_def, ite_eq_left h0', ite_eq_left h0]
    congr 1; ext w
    simp only [mem_ofPred_eq]
    refine ⟨fun ⟨u, hu, hw⟩ ↦ ⟨star α * u, by rw [norm_mul, norm_star, hα, hu, one_mul],
      (complexDirectionalWidth_image_affine hne hb hα β u).symm.trans hw⟩,
      fun ⟨v, hv, hw⟩ ↦ ⟨α * v, by rw [norm_mul, hα, hv, one_mul], ?_⟩⟩
    rw [complexDirectionalWidth_image_affine hne hb hα β (α * v)]
    have hmul : star α * (α * v) = v := by
      rw [← mul_assoc, RCLike.star_def, Complex.conj_mul', hα, Complex.ofReal_one, one_pow, one_mul]
    rwa [hmul]
  · have h0' : ¬(((fun z : ℂ ↦ α * z + β) '' Λ).Nonempty ∧
        Bornology.IsBounded ((fun z : ℂ ↦ α * z + β) '' Λ)) :=
      fun h' ↦ h0 ⟨h'.1.of_image, isBounded_of_image_unit_mul_add hα β h'.2⟩
    rw [complexWidth_def, complexWidth_def, ite_eq_right h0', ite_eq_right h0]

/-- Rigid motions `z ↦ α * z + β` (`‖α‖ = 1`) preserve `Set.complexIndiameter`. -/
theorem complexIndiameter_image_unit_mul_add (Λ : Set ℂ) {α : ℂ} (hα : ‖α‖ = 1) (β : ℂ) :
    complexIndiameter ((fun z : ℂ ↦ α * z + β) '' Λ) = complexIndiameter Λ := by
  have hα0 : α ≠ 0 := by intro h0; simp [h0] at hα
  by_cases h0 : Λ.Nonempty ∧ Bornology.IsBounded Λ
  · have hne := h0.1
    have hb := h0.2
    have h0' : ((fun z : ℂ ↦ α * z + β) '' Λ).Nonempty ∧
        Bornology.IsBounded ((fun z : ℂ ↦ α * z + β) '' Λ) :=
      ⟨hne.image _, isBounded_image_unit_mul_add hb hα β⟩
    rw [complexIndiameter_def, complexIndiameter_def, ite_eq_left h0', ite_eq_left h0]
    congr 1; ext d
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro _
    refine ⟨fun ⟨c, hball⟩ ↦ ⟨α⁻¹ * (c - β), ?_⟩, fun ⟨c, hball⟩ ↦ ⟨α * c + β, ?_⟩⟩
    · intro z hz
      have hez : α * z + β ∈ Metric.closedBall c (d / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
        have hdiff : α * z + β - c = α * (z - α⁻¹ * (c - β)) := by
          rw [mul_sub, mul_inv_cancel_left₀ hα0]; ring
        rw [hdiff, norm_mul, hα, one_mul]
        exact hz
      obtain ⟨w, hwΛ, hw⟩ := hball hez
      have hzw : w = z := mul_left_cancel₀ hα0 (add_right_cancel hw)
      rwa [← hzw]
    · intro w hw
      refine ⟨α⁻¹ * (w - β), hball ?_, by simp [mul_inv_cancel_left₀ hα0]⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
      have hdiff : α⁻¹ * (w - β) - c = α⁻¹ * (w - (α * c + β)) := by
        calc
          α⁻¹ * (w - β) - c = α⁻¹ * w - α⁻¹ * β - (α⁻¹ * α) * c := by
            rw [inv_mul_cancel₀ hα0, one_mul]; ring
          _ = α⁻¹ * (w - (α * c + β)) := by ring
      rw [hdiff, norm_mul, norm_inv, hα, inv_one, one_mul]
      exact hw
  · have h0' : ¬(((fun z : ℂ ↦ α * z + β) '' Λ).Nonempty ∧
        Bornology.IsBounded ((fun z : ℂ ↦ α * z + β) '' Λ)) :=
      fun h' ↦ h0 ⟨h'.1.of_image, isBounded_of_image_unit_mul_add hα β h'.2⟩
    rw [complexIndiameter_def, complexIndiameter_def, ite_eq_right h0', ite_eq_right h0]

private lemma image_zero_mul_eq_singleton {Λ : Set ℂ} (hne : Λ.Nonempty) :
    (fun z : ℂ ↦ ((0 : ℝ) : ℂ) * z) '' Λ = {(0 : ℂ)} := by
  obtain ⟨z₀, hz₀⟩ := hne
  ext z
  simp only [mem_image, Complex.ofReal_zero, zero_mul, mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨z₀, hz₀, h.symm⟩⟩

private lemma isBounded_image_ofReal_mul {Λ : Set ℂ} (hb : Bornology.IsBounded Λ) {r : ℝ}
    (hr : 0 < r) : Bornology.IsBounded ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨r * max R 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left
    ((mem_closedBall_zero_iff.mp (hR hz)).trans (le_max_left _ _)) hr.le

private lemma isBounded_of_image_ofReal_mul {Λ : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hb' : Bornology.IsBounded ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ)) : Bornology.IsBounded Λ := by
  obtain ⟨R, hR⟩ := hb'.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 0 / r, fun z hz ↦ ?_⟩
  have hR' : ‖(r : ℂ) * z‖ ≤ max R 0 :=
    (mem_closedBall_zero_iff.mp (hR ⟨z, hz, rfl⟩)).trans (le_max_left R 0)
  have hz' : r * ‖z‖ ≤ max R 0 := by
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hR'
  exact (le_div_iff₀' hr).mpr hz'

/-- Nonnegative scaling `z ↦ r * z` (`0 ≤ r`) scales `Set.complexWidth` by `r`. -/
theorem complexWidth_image_ofReal_mul (Λ : Set ℂ) {r : ℝ} (hr : 0 ≤ r) :
    complexWidth ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ) = r * complexWidth Λ := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · by_cases hne : Λ.Nonempty
    · rw [image_zero_mul_eq_singleton hne, zero_mul]
      refine le_antisymm ?_ (complexWidth_nonneg _)
      have h0 : complexDirectionalWidth {(0 : ℂ)} 1 = 0 := by
        rw [complexDirectionalWidth_of_nonempty_isBounded (singleton_nonempty 0)
          isBounded_singleton_zero]
        simp
      rw [← h0]
      exact complexWidth_le_complexDirectionalWidth (singleton_nonempty 0)
        isBounded_singleton_zero norm_one
    · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, zero_mul, complexWidth_def]
      split_ifs with h
      · exact absurd h.1 (by simp)
      · rfl
  · by_cases h0 : Λ.Nonempty ∧ Bornology.IsBounded Λ
    · have hne := h0.1
      have hb := h0.2
      have hne' : ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ).Nonempty := hne.image _
      have hb' := isBounded_image_ofReal_mul hb hr_pos
      have h0' : ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ).Nonempty ∧
          Bornology.IsBounded ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ) := ⟨hne', hb'⟩
      rw [complexWidth_def, complexWidth_def, ite_eq_left h0', ite_eq_left h0]
      have hdir (u : ℂ) :
          complexDirectionalWidth ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ) u =
            r * complexDirectionalWidth Λ u := by
        rw [complexDirectionalWidth_of_nonempty_isBounded hne' hb',
          complexDirectionalWidth_of_nonempty_isBounded hne hb]
        have himg : (fun w : ℂ ↦ (star u * w).re) '' ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ) =
            (r • ((fun z : ℂ ↦ (star u * z).re) '' Λ)) := by
          ext x
          rw [mem_smul_set]
          simp only [mem_image, exists_exists_and_eq_and, smul_eq_mul]
          refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩⟩ <;>
          · rw [← h]
            have : star u * ((r : ℂ) * z) = (r : ℂ) * (star u * z) := by ring
            rw [this, Complex.re_ofReal_mul]
        rw [himg, Real.sSup_smul_of_nonneg hr_pos.le, Real.sInf_smul_of_nonneg hr_pos.le]
        change r * sSup _ - r * sInf _ = _
        ring
      have hset : {w : ℝ | ∃ u : ℂ, ‖u‖ = 1 ∧
          complexDirectionalWidth ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ) u = w} =
          r • {w : ℝ | ∃ u : ℂ, ‖u‖ = 1 ∧ complexDirectionalWidth Λ u = w} := by
        ext w; simp only [mem_ofPred_eq, mem_smul_set, smul_eq_mul, hdir]
        exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨_, ⟨u, hu, rfl⟩, h⟩, fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, h⟩⟩
      rw [hset, Real.sInf_smul_of_nonneg hr_pos.le]
      rfl
    · have h0' : ¬(((fun z : ℂ ↦ (r : ℂ) * z) '' Λ).Nonempty ∧
          Bornology.IsBounded ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ)) :=
        fun h' ↦ h0 ⟨h'.1.of_image, isBounded_of_image_ofReal_mul hr_pos h'.2⟩
      rw [complexWidth_def, complexWidth_def, ite_eq_right h0', ite_eq_right h0, mul_zero]

/-- Nonnegative scaling `z ↦ r * z` (`0 ≤ r`) scales `Set.complexIndiameter` by `r`. -/
theorem complexIndiameter_image_ofReal_mul (Λ : Set ℂ) {r : ℝ} (hr : 0 ≤ r) :
    complexIndiameter ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ) = r * complexIndiameter Λ := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · by_cases hne : Λ.Nonempty
    · rw [image_zero_mul_eq_singleton hne, zero_mul]
      refine le_antisymm ((complexIndiameter_le_complexWidth _).trans ?_)
        (complexIndiameter_nonneg _)
      have h0 : complexDirectionalWidth {(0 : ℂ)} 1 = 0 := by
        rw [complexDirectionalWidth_of_nonempty_isBounded (singleton_nonempty 0)
          isBounded_singleton_zero]
        simp
      rw [← h0]
      exact complexWidth_le_complexDirectionalWidth (singleton_nonempty 0)
        isBounded_singleton_zero norm_one
    · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, zero_mul, complexIndiameter_def]
      split_ifs with h
      · exact absurd h.1 (by simp)
      · rfl
  · by_cases h0 : Λ.Nonempty ∧ Bornology.IsBounded Λ
    · have hne := h0.1
      have hb := h0.2
      have h0' : ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ).Nonempty ∧
          Bornology.IsBounded ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ) :=
        ⟨hne.image _, isBounded_image_ofReal_mul hb hr_pos⟩
      rw [complexIndiameter_def, complexIndiameter_def, ite_eq_left h0', ite_eq_left h0]
      have hset : {d : ℝ | 0 ≤ d ∧ ∃ c : ℂ,
          Metric.closedBall c (d / 2) ⊆ (fun z : ℂ ↦ (r : ℂ) * z) '' Λ} =
          r • {d : ℝ | 0 ≤ d ∧ ∃ c : ℂ, Metric.closedBall c (d / 2) ⊆ Λ} := by
        ext d; simp only [mem_ofPred_eq, mem_smul_set, smul_eq_mul]
        constructor
        · rintro ⟨hd, c, hball⟩
          refine ⟨d / r, ⟨div_nonneg hd hr_pos.le, c / (r : ℂ), ?_⟩, mul_div_cancel₀ d hr_pos.ne'⟩
          intro z hz
          have hz' : (r : ℂ) * z ∈ Metric.closedBall c (d / 2) := by
            rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
            have hdiff : (r : ℂ) * z - c = (r : ℂ) * (z - c / (r : ℂ)) := by
              rw [mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
            rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
            rw [div_div, mul_comm r 2, ← div_div] at hz
            exact (le_div_iff₀' hr_pos).mp hz
          obtain ⟨w, hwΛ, hw⟩ := hball hz'
          have hzw : w = z := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') hw
          rwa [← hzw]
        · rintro ⟨d₀, ⟨hd₀, c₀, hball⟩, rfl⟩
          refine ⟨mul_nonneg hr_pos.le hd₀, (r : ℂ) * c₀, ?_⟩
          intro w hw
          refine ⟨w / (r : ℂ), hball ?_, mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hr_pos.ne')⟩
          rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
          have hdiff : w - (r : ℂ) * c₀ = (r : ℂ) * (w / (r : ℂ) - c₀) := by
            rw [mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hw
          have hmul : r * ‖w / (r : ℂ) - c₀‖ ≤ r * (d₀ / 2) := by linarith
          exact (mul_le_mul_iff_of_pos_left hr_pos).mp hmul
      rw [hset, Real.sSup_smul_of_nonneg hr_pos.le]
      rfl
    · have h0' : ¬(((fun z : ℂ ↦ (r : ℂ) * z) '' Λ).Nonempty ∧
          Bornology.IsBounded ((fun z : ℂ ↦ (r : ℂ) * z) '' Λ)) :=
        fun h' ↦ h0 ⟨h'.1.of_image, isBounded_of_image_ofReal_mul hr_pos h'.2⟩
      rw [complexIndiameter_def, complexIndiameter_def, ite_eq_right h0', ite_eq_right h0, mul_zero]

private lemma isBounded_segment_complex (a b : ℂ) : Bornology.IsBounded (segment ℝ a b) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖a‖ + ‖b‖, ?_⟩
  rintro _ ⟨t, u, ht, hu, htu, rfl⟩
  have ht1 : t ≤ 1 := by linarith
  have hu1 : u ≤ 1 := by linarith
  calc
    ‖t • a + u • b‖ ≤ ‖t • a‖ + ‖u • b‖ := norm_add_le _ _
    _ = t * ‖a‖ + u * ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg hu]
    _ ≤ 1 * ‖a‖ + 1 * ‖b‖ :=
      add_le_add (mul_le_mul_of_nonneg_right ht1 (norm_nonneg a))
        (mul_le_mul_of_nonneg_right hu1 (norm_nonneg b))
    _ = ‖a‖ + ‖b‖ := by ring

/-- Any line segment `segment ℝ a b` in `ℂ` has zero width. -/
theorem complexWidth_segment_eq_zero (a b : ℂ) : complexWidth (segment ℝ a b) = 0 := by
  refine le_antisymm ?_ (complexWidth_nonneg _)
  have hne : (segment ℝ a b).Nonempty := ⟨a, left_mem_segment ℝ a b⟩
  have hb : Bornology.IsBounded (segment ℝ a b) := isBounded_segment_complex a b
  obtain ⟨u, hu, horth⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (star u * (b - a)).re = 0 := by
    by_cases hba : b - a = 0
    · exact ⟨1, norm_one, by simp [hba]⟩
    · refine ⟨Complex.I * (b - a) / ((‖b - a‖ : ℝ) : ℂ), ?_, ?_⟩
      · rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.mpr hba)]
      · have hnorm0 : ((‖b - a‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hba)
        have hcalc : star (Complex.I * (b - a) / ((‖b - a‖ : ℝ) : ℂ)) * (b - a) =
            ((-Complex.I * (star (b - a) * (b - a))) / ((‖b - a‖ : ℝ) : ℂ)) := by
          simp only [star_div₀, star_mul, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
          ring
        rw [hcalc, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          neg_mul, neg_div, Complex.neg_re]
        have hpure : (Complex.I * (((‖b - a‖ ^ 2 : ℝ) : ℂ)) / ((‖b - a‖ : ℝ) : ℂ)).re = 0 := by
          have : Complex.I * (((‖b - a‖ ^ 2 : ℝ) : ℂ)) / ((‖b - a‖ : ℝ) : ℂ) =
              Complex.I * ((‖b - a‖ : ℝ) : ℂ) := by
            push_cast; field_simp [hnorm0]
          rw [this, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hpure, neg_zero]
  refine (complexWidth_le_complexDirectionalWidth hne hb hu).trans ?_
  rw [complexDirectionalWidth_of_nonempty_isBounded hne hb]
  have hconst : (fun z : ℂ ↦ (star u * z).re) '' segment ℝ a b = {(star u * a).re} := by
    ext x
    simp only [mem_image, segment_eq_image, mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ⟨a, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, hx.symm⟩⟩
    rintro ⟨_, ⟨t, -, rfl⟩, rfl⟩
    have hz : (1 - t) • a + t • b = a + ((t : ℝ) : ℂ) * (b - a) := by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [hz, mul_add, Complex.add_re, ← mul_assoc, mul_comm (star u) ((t : ℝ) : ℂ), mul_assoc,
      Complex.re_ofReal_mul, horth, mul_zero, add_zero]
  rw [hconst, csSup_singleton, csInf_singleton, sub_self]

end Set

namespace Matrix

/-! ### Matrix Numerical Range Width, Indiameter, Inradius, and Elliptical Width -/

section MatrixInvariants

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isBounded_numericalRange_aux (X : Matrix n n ℂ) :
    Bornology.IsBounded X.numericalRange :=
  (Matrix.isCompact_numericalRange X).isBounded

/-- Width `ω(X) = Set.complexWidth X.numericalRange` of the numerical range of a complex matrix. -/
@[expose] def numericalRangeWidth (X : Matrix n n ℂ) : ℝ :=
  Set.complexWidth X.numericalRange

/-- Definitional expansion of `Matrix.numericalRangeWidth`. -/
theorem numericalRangeWidth_def (X : Matrix n n ℂ) :
    X.numericalRangeWidth = Set.complexWidth X.numericalRange := rfl

/-- Indiameter `δ(X) = Set.complexIndiameter X.numericalRange` of the numerical range of a
complex matrix. -/
@[expose] def numericalRangeIndiameter (X : Matrix n n ℂ) : ℝ :=
  Set.complexIndiameter X.numericalRange

/-- Definitional expansion of `Matrix.numericalRangeIndiameter`. -/
theorem numericalRangeIndiameter_def (X : Matrix n n ℂ) :
    X.numericalRangeIndiameter = Set.complexIndiameter X.numericalRange := rfl

/-- Inradius `ε(X) = δ(X) / 2` of the numerical range of a complex matrix. -/
@[expose] def numericalRangeInradius (X : Matrix n n ℂ) : ℝ :=
  Set.complexInradius X.numericalRange

/-- Definitional expansion of `Matrix.numericalRangeInradius`. -/
theorem numericalRangeInradius_def (X : Matrix n n ℂ) :
    X.numericalRangeInradius = X.numericalRangeIndiameter / 2 := rfl

/-- Elliptical width `δ₂(X) = sup_{dim S = 2} δ(X_S)` of a complex square matrix `X`, taking value
`0` when `Fintype.card n < 2`. -/
@[expose] def ellipticalWidth (X : Matrix n n ℂ) : ℝ :=
  if 2 ≤ Fintype.card n then
    sSup {d : ℝ | ∃ (S : Submodule ℂ (EuclideanSpace ℂ n)) (hS : Module.finrank ℂ S = 2),
      d = ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compressionMatrixOfFinrank S
        hS).numericalRangeIndiameter}
  else 0

/-- Definitional expansion of `Matrix.ellipticalWidth`. -/
theorem ellipticalWidth_def (X : Matrix n n ℂ) :
    X.ellipticalWidth =
      if 2 ≤ Fintype.card n then
        sSup {d : ℝ | ∃ (S : Submodule ℂ (EuclideanSpace ℂ n)) (hS : Module.finrank ℂ S = 2),
          d = ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compressionMatrixOfFinrank S
            hS).numericalRangeIndiameter}
      else 0 := rfl

/-- A complex square matrix `X` is *essentially Hermitian* if `X = α • H + β • 1` for some
Hermitian matrix `H` and scalars `α, β ∈ ℂ`. -/
@[expose] def IsEssentiallyHermitian (X : Matrix n n ℂ) : Prop :=
  ∃ (α β : ℂ) (H : Matrix n n ℂ), H.IsHermitian ∧ X = α • H + β • (1 : Matrix n n ℂ)

omit [Fintype n] in
/-- Definitional characterization of `Matrix.IsEssentiallyHermitian`. -/
theorem isEssentiallyHermitian_iff {X : Matrix n n ℂ} :
    X.IsEssentiallyHermitian ↔
      ∃ (α β : ℂ) (H : Matrix n n ℂ), H.IsHermitian ∧ X = α • H + β • (1 : Matrix n n ℂ) := Iff.rfl

/-- `Matrix.numericalRangeWidth` is nonnegative. -/
theorem numericalRangeWidth_nonneg (X : Matrix n n ℂ) : 0 ≤ X.numericalRangeWidth :=
  Set.complexWidth_nonneg X.numericalRange

/-- `Matrix.numericalRangeIndiameter` is nonnegative. -/
theorem numericalRangeIndiameter_nonneg (X : Matrix n n ℂ) : 0 ≤ X.numericalRangeIndiameter :=
  Set.complexIndiameter_nonneg X.numericalRange

/-- `Matrix.numericalRangeInradius` is nonnegative. -/
theorem numericalRangeInradius_nonneg (X : Matrix n n ℂ) : 0 ≤ X.numericalRangeInradius :=
  Set.complexInradius_nonneg X.numericalRange

/-- Indiameter is at most width: `δ(X) ≤ ω(X)`. -/
theorem numericalRangeIndiameter_le_numericalRangeWidth (X : Matrix n n ℂ) :
    X.numericalRangeIndiameter ≤ X.numericalRangeWidth :=
  Set.complexIndiameter_le_complexWidth X.numericalRange

/-- Indiameter is bounded by twice the operator norm: `δ(X) ≤ 2 ‖X‖`. -/
theorem numericalRangeIndiameter_le_two_mul_l2_opNorm (X : Matrix n n ℂ) :
    X.numericalRangeIndiameter ≤ 2 * ‖X‖ := by
  by_cases hn : Nonempty n
  · have hne : X.numericalRange.Nonempty := Matrix.numericalRange_nonempty_iff.mpr hn
    have hb : Bornology.IsBounded X.numericalRange := isBounded_numericalRange_aux X
    rw [numericalRangeIndiameter_def, Set.complexIndiameter_def]
    split_ifs with h
    · refine csSup_le ⟨0, by
        obtain ⟨c, hc⟩ := hne
        refine ⟨le_rfl, c, ?_⟩
        rw [zero_div, Metric.closedBall_zero, singleton_subset_iff]
        exact hc⟩ ?_
      rintro d ⟨hd, c, hsub⟩
      have h1 : c + ((d / 2 : ℝ) : ℂ) ∈ Metric.closedBall c (d / 2) := by
        rw [Metric.mem_closedBall, dist_self_add_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      have h2 : c - ((d / 2 : ℝ) : ℂ) ∈ Metric.closedBall c (d / 2) := by
        rw [Metric.mem_closedBall, dist_self_sub_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      have hn1 := Matrix.norm_le_l2_opNorm_of_mem_numericalRange (hsub h1)
      have hn2 := Matrix.norm_le_l2_opNorm_of_mem_numericalRange (hsub h2)
      have hdiff : (c + ((d / 2 : ℝ) : ℂ)) - (c - ((d / 2 : ℝ) : ℂ)) = (d : ℂ) := by
        push_cast; ring
      have hd_norm : d = ‖(d : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hd]
      rw [hd_norm, ← hdiff]
      exact (norm_sub_le _ _).trans (by linarith)
    · exact absurd ⟨hne, hb⟩ h
  · have hemp : IsEmpty n := not_nonempty_iff.mp hn
    rw [numericalRangeIndiameter_def, Matrix.numericalRange_eq_empty_of_isEmpty,
      Set.complexIndiameter_def]
    split_ifs with h
    · exact absurd h.1 (by simp)
    · exact mul_nonneg (by norm_num) (norm_nonneg X)

private lemma matrix_numericalRange_eq_clm (B : Matrix n n ℂ) :
    B.numericalRange = (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B).numericalRange := by
  ext z
  simp [Matrix.mem_numericalRange_iff, ContinuousLinearMap.mem_numericalRange_iff]
  rfl

private lemma compressionMatrix_numericalRange_eq (X : Matrix n n ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ n)) {k : ℕ} (hk : Module.finrank ℂ S = k) :
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compressionMatrixOfFinrank S
      hk).numericalRange =
      ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compression S.subtypeL).numericalRange := by
  rw [matrix_numericalRange_eq_clm]
  exact ContinuousLinearMap.numericalRange_toEuclideanCLM_compressionMatrixOfFinrank
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X) S hk

private lemma compressionMatrix_numericalRange_subset (X : Matrix n n ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ n)) {k : ℕ} (hk : Module.finrank ℂ S = k) :
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compressionMatrixOfFinrank S hk).numericalRange ⊆
      X.numericalRange := by
  rw [compressionMatrix_numericalRange_eq, matrix_numericalRange_eq_clm]
  exact ContinuousLinearMap.numericalRange_compression_submodule_subset
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X) S

/-- Every two-dimensional compression has indiameter at most `δ(X)`. -/
theorem compressionMatrix_numericalRangeIndiameter_le (X : Matrix n n ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ n)) (hS : Module.finrank ℂ S = 2) :
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compressionMatrixOfFinrank S
      hS).numericalRangeIndiameter ≤ X.numericalRangeIndiameter := by
  have hne : ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compressionMatrixOfFinrank S
      hS).numericalRange.Nonempty :=
    Matrix.numericalRange_nonempty_iff.mpr inferInstance
  exact Set.complexIndiameter_mono (compressionMatrix_numericalRange_subset X S hS) hne
    (isBounded_numericalRange_aux X)

/-- `Matrix.ellipticalWidth` is nonnegative. -/
theorem ellipticalWidth_nonneg (X : Matrix n n ℂ) : 0 ≤ X.ellipticalWidth := by
  rw [ellipticalWidth_def]
  split_ifs with h2
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨S, hS, rfl⟩
    exact numericalRangeIndiameter_nonneg _
  · exact le_rfl

omit [DecidableEq n] in
private lemma exists_submodule_finrank_two (h2 : 2 ≤ Fintype.card n) :
    ∃ S : Submodule ℂ (EuclideanSpace ℂ n), Module.finrank ℂ S = 2 := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by norm_num) h2)
  let v : Fin 2 → EuclideanSpace ℂ n :=
    ![WithLp.toLp 2 (Pi.single i₀ 1), WithLp.toLp 2 (Pi.single i₁ 1)]
  have hv_lin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congr_arg (fun w : EuclideanSpace ℂ n ↦ w i₀) hg
    have h1 := congr_arg (fun w : EuclideanSpace ℂ n ↦ w i₁) hg
    simp only [Fin.sum_univ_two, v, cons_val_zero, cons_val_one, PiLp.add_apply,
      PiLp.smul_apply, Pi.single_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    intro j
    fin_cases j
    · simp only [Fin.isValue, hne, ↓reduceIte, mul_zero, add_zero, mul_one] at h0
      exact h0
    · simp only [Fin.isValue, hne.symm, ↓reduceIte, mul_zero, zero_add, mul_one] at h1
      exact h1
  refine ⟨Submodule.span ℂ (Set.range v), ?_⟩
  rw [finrank_span_eq_card hv_lin]
  simp

/-- Elliptical width is bounded above by the full numerical range indiameter: `δ₂(X) ≤ δ(X)`. -/
theorem ellipticalWidth_le_numericalRangeIndiameter (X : Matrix n n ℂ) :
    X.ellipticalWidth ≤ X.numericalRangeIndiameter := by
  rw [ellipticalWidth_def]
  split_ifs with h2
  · obtain ⟨S₀, hS₀⟩ := exists_submodule_finrank_two h2
    refine csSup_le ⟨_, ⟨S₀, hS₀, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact compressionMatrix_numericalRangeIndiameter_le X S hS
  · exact numericalRangeIndiameter_nonneg X

/-- Any two-dimensional subspace compression has indiameter bounded above by `δ₂(X)`. -/
theorem le_ellipticalWidth_of_finrank_eq_two (X : Matrix n n ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ n)) (hS : Module.finrank ℂ S = 2) :
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compressionMatrixOfFinrank S
      hS).numericalRangeIndiameter ≤ X.ellipticalWidth := by
  have h2 : 2 ≤ Fintype.card n := by
    have hle : Module.finrank ℂ S ≤ Module.finrank ℂ (EuclideanSpace ℂ n) := Submodule.finrank_le S
    simpa [finrank_euclideanSpace, hS] using hle
  rw [ellipticalWidth_def]
  split_ifs
  refine le_csSup ⟨X.numericalRangeIndiameter, ?_⟩ ⟨S, hS, rfl⟩
  rintro _ ⟨T, hT, rfl⟩
  exact compressionMatrix_numericalRangeIndiameter_le X T hT

/-- Unitary invariance of `Matrix.numericalRangeWidth`. -/
theorem numericalRangeWidth_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (Uᴴ * X * U).numericalRangeWidth = X.numericalRangeWidth := by
  simp only [numericalRangeWidth_def]
  congr 1
  exact Matrix.numericalRange_conjTranspose_mul_mul_unitary hU X

/-- Unitary invariance of `Matrix.numericalRangeIndiameter`. -/
theorem numericalRangeIndiameter_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (Uᴴ * X * U).numericalRangeIndiameter = X.numericalRangeIndiameter := by
  simp only [numericalRangeIndiameter_def]
  congr 1
  exact Matrix.numericalRange_conjTranspose_mul_mul_unitary hU X

private def unitaryLinearEquiv {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    EuclideanSpace ℂ n ≃ₗ[ℂ] EuclideanSpace ℂ n :=
  { toFun := U.toEuclideanLin
    map_add' := map_add _
    map_smul' := map_smul _
    invFun := Uᴴ.toEuclideanLin
    left_inv := fun v ↦ by
      have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
      have hlin : (Uᴴ * U).toEuclideanLin v = v := by simp [h1]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hlin
    right_inv := fun v ↦ by
      have h2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
      have hlin : (U * Uᴴ).toEuclideanLin v = v := by simp [h2]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hlin }

private lemma ellipticalWidth_conjTranspose_mul_mul_le {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (Uᴴ * X * U).ellipticalWidth ≤ X.ellipticalWidth := by
  rw [ellipticalWidth_def, ellipticalWidth_def]
  split_ifs with h2
  · obtain ⟨S₀, hS₀⟩ := exists_submodule_finrank_two h2
    refine csSup_le ⟨_, ⟨S₀, hS₀, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    let eU := unitaryLinearEquiv hU
    let S' : Submodule ℂ (EuclideanSpace ℂ n) := S.map eU.toLinearMap
    have hS' : Module.finrank ℂ S' = 2 := by
      rw [← hS]
      exact eU.finrank_map_eq S
    have heq : ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Uᴴ * X * U)).compressionMatrixOfFinrank S
        hS).numericalRangeIndiameter =
        ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compressionMatrixOfFinrank S'
          hS').numericalRangeIndiameter := by
      simp only [numericalRangeIndiameter_def]
      congr 1
      rw [compressionMatrix_numericalRange_eq, compressionMatrix_numericalRange_eq]
      have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
      ext z
      simp only [ContinuousLinearMap.mem_numericalRange_iff,
        ContinuousLinearMap.inner_compression_submodule_apply_self]
      constructor
      · rintro ⟨v, hv1, hvz⟩
        have hv1' : ‖(v : EuclideanSpace ℂ n)‖ = 1 := by simpa using hv1
        have hnorm : ‖eU (v : EuclideanSpace ℂ n)‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← inner_self_eq_norm_sq (𝕜 := ℂ),
            show eU (v : EuclideanSpace ℂ n) = U.toEuclideanLin v from rfl,
            ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]
          have hlin : Uᴴ.toEuclideanLin (U.toEuclideanLin v) = v := by
            have hmul : (Uᴴ * U).toEuclideanLin v = v := by simp [h1]
            simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hmul
          rw [hlin, inner_self_eq_norm_sq, hv1', one_pow]
        refine ⟨⟨eU v, Submodule.mem_map_of_mem v.property⟩, hnorm, ?_⟩
        have hinner : ⟪eU (v : EuclideanSpace ℂ n),
            (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X) (eU v)⟫_ℂ =
            ⟪(v : EuclideanSpace ℂ n),
              (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Uᴴ * X * U)) v⟫_ℂ := by
          change ⟪U.toEuclideanLin v, X.toEuclideanLin (U.toEuclideanLin v)⟫_ℂ =
            ⟪(v : EuclideanSpace ℂ n), (Uᴴ * X * U).toEuclideanLin v⟫_ℂ
          rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
          have hmul : Uᴴ.toEuclideanLin (X.toEuclideanLin (U.toEuclideanLin v)) =
              (Uᴴ * X * U).toEuclideanLin v := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
          rw [hmul]
        exact hinner.trans hvz
      · rintro ⟨w, hw1, hwz⟩
        obtain ⟨v, hvS, hvw⟩ := Submodule.mem_map.mp w.property
        change eU v = (w : EuclideanSpace ℂ n) at hvw
        have hw1' : ‖(w : EuclideanSpace ℂ n)‖ = 1 := by simpa using hw1
        have hnorm : ‖(⟨v, hvS⟩ : S)‖ = 1 := by
          have hv1 : ‖eU v‖ = 1 := by rw [hvw]; exact hw1'
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            show ‖(⟨v, hvS⟩ : S)‖ = ‖v‖ from rfl,
            ← inner_self_eq_norm_sq (𝕜 := ℂ)]
          have h1' : ⟪v, v⟫_ℂ = ⟪eU v, eU v⟫_ℂ := by
            change ⟪v, v⟫_ℂ = ⟪U.toEuclideanLin v, U.toEuclideanLin v⟫_ℂ
            rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]
            have hlin : Uᴴ.toEuclideanLin (U.toEuclideanLin v) = v := by
              have hmul : (Uᴴ * U).toEuclideanLin v = v := by simp [h1]
              simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hmul
            rw [hlin]
          rw [h1', inner_self_eq_norm_sq, hv1, one_pow]
        refine ⟨⟨v, hvS⟩, hnorm, ?_⟩
        have hinner : ⟪(v : EuclideanSpace ℂ n),
            (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Uᴴ * X * U)) v⟫_ℂ =
            ⟪eU v, (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X) (eU v)⟫_ℂ := by
          change ⟪v, (Uᴴ * X * U).toEuclideanLin v⟫_ℂ =
            ⟪U.toEuclideanLin v, X.toEuclideanLin (U.toEuclideanLin v)⟫_ℂ
          rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
          have hmul : Uᴴ.toEuclideanLin (X.toEuclideanLin (U.toEuclideanLin v)) =
              (Uᴴ * X * U).toEuclideanLin v := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
          rw [hmul]
        rw [hinner, hvw]
        exact hwz
    rw [heq]
    refine le_csSup ⟨X.numericalRangeIndiameter, ?_⟩ ⟨S', hS', rfl⟩
    rintro _ ⟨T, hT, rfl⟩
    exact compressionMatrix_numericalRangeIndiameter_le X T hT
  · exact le_rfl

/-- Unitary invariance of `Matrix.ellipticalWidth`. -/
theorem ellipticalWidth_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (Uᴴ * X * U).ellipticalWidth = X.ellipticalWidth := by
  refine le_antisymm (ellipticalWidth_conjTranspose_mul_mul_le hU X) ?_
  have hU' : Uᴴ ∈ unitaryGroup n ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have h2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hrev := ellipticalWidth_conjTranspose_mul_mul_le hU' (Uᴴ * X * U)
  have hid : (Uᴴ)ᴴ * (Uᴴ * X * U) * Uᴴ = X := by
    calc (Uᴴ)ᴴ * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) := by
          simp [conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = X := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  rwa [hid] at hrev

private lemma complexWidth_image_complex_affine (Λ : Set ℂ) (α β : ℂ) :
    complexWidth ((fun z : ℂ ↦ α * z + β) '' Λ) = ‖α‖ * complexWidth Λ := by
  by_cases hα : α = 0
  · subst hα
    by_cases hne : Λ.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      have himg : (fun z : ℂ ↦ (0 : ℂ) * z + β) '' Λ = {β} := by
        ext z
        simp only [mem_image, zero_mul, zero_add, mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨z₀, hz₀, h.symm⟩⟩
      rw [himg, norm_zero, zero_mul]
      have h1 : complexWidth {β} =
          complexWidth ((fun z : ℂ ↦ (1 : ℂ) * z + β) '' {(0 : ℂ)}) := by
        congr 1; ext z; simp
      rw [h1, Set.complexWidth_image_unit_mul_add _ norm_one β]
      have h0 : (fun z : ℂ ↦ ((0 : ℝ) : ℂ) * z) '' {(0 : ℂ)} = {(0 : ℂ)} := by ext z; simp
      rw [← h0, Set.complexWidth_image_ofReal_mul _ le_rfl, zero_mul]
    · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, norm_zero, zero_mul, Set.complexWidth_def]
      split_ifs with h
      · exact absurd h.1 (by simp)
      · rfl
  · have hunit : ‖α / ((‖α‖ : ℝ) : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hα)]
    have hcomp : (fun z : ℂ ↦ α * z + β) '' Λ =
        (fun w : ℂ ↦ (α / ((‖α‖ : ℝ) : ℂ)) * w + β) ''
          ((fun z : ℂ ↦ ((‖α‖ : ℝ) : ℂ) * z) '' Λ) := by
      ext w
      simp only [mem_image, exists_exists_and_eq_and]
      have hnorm0 : ((‖α‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
      refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩⟩ <;>
      · rw [← h]; congr 1; field_simp [hnorm0]
    rw [hcomp, Set.complexWidth_image_unit_mul_add _ hunit β,
      Set.complexWidth_image_ofReal_mul Λ (norm_nonneg α)]

private lemma complexIndiameter_image_complex_affine (Λ : Set ℂ) (α β : ℂ) :
    complexIndiameter ((fun z : ℂ ↦ α * z + β) '' Λ) = ‖α‖ * complexIndiameter Λ := by
  by_cases hα : α = 0
  · subst hα
    by_cases hne : Λ.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      have himg : (fun z : ℂ ↦ (0 : ℂ) * z + β) '' Λ = {β} := by
        ext z
        simp only [mem_image, zero_mul, zero_add, mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨z₀, hz₀, h.symm⟩⟩
      rw [himg, norm_zero, zero_mul]
      have h1 : complexIndiameter {β} =
          complexIndiameter ((fun z : ℂ ↦ (1 : ℂ) * z + β) '' {(0 : ℂ)}) := by
        congr 1; ext z; simp
      rw [h1, Set.complexIndiameter_image_unit_mul_add _ norm_one β]
      have h0 : (fun z : ℂ ↦ ((0 : ℝ) : ℂ) * z) '' {(0 : ℂ)} = {(0 : ℂ)} := by ext z; simp
      rw [← h0, Set.complexIndiameter_image_ofReal_mul _ le_rfl, zero_mul]
    · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, norm_zero, zero_mul,
        Set.complexIndiameter_def]
      split_ifs with h
      · exact absurd h.1 (by simp)
      · rfl
  · have hunit : ‖α / ((‖α‖ : ℝ) : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hα)]
    have hcomp : (fun z : ℂ ↦ α * z + β) '' Λ =
        (fun w : ℂ ↦ (α / ((‖α‖ : ℝ) : ℂ)) * w + β) ''
          ((fun z : ℂ ↦ ((‖α‖ : ℝ) : ℂ) * z) '' Λ) := by
      ext w
      simp only [mem_image, exists_exists_and_eq_and]
      have hnorm0 : ((‖α‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)
      refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩⟩ <;>
      · rw [← h]; congr 1; field_simp [hnorm0]
    rw [hcomp, Set.complexIndiameter_image_unit_mul_add _ hunit β,
      Set.complexIndiameter_image_ofReal_mul Λ (norm_nonneg α)]

/-- Affine covariance of `Matrix.numericalRangeWidth`: `ω(α X + β I) = ‖α‖ ω(X)`. -/
theorem numericalRangeWidth_smul_add_smul_one (α β : ℂ) (X : Matrix n n ℂ) :
    (α • X + β • (1 : Matrix n n ℂ)).numericalRangeWidth = ‖α‖ * X.numericalRangeWidth := by
  rw [numericalRangeWidth_def, numericalRangeWidth_def,
    Matrix.numericalRange_smul_add_smul_one α β X, complexWidth_image_complex_affine]

/-- Affine covariance of `Matrix.numericalRangeIndiameter`: `δ(α X + β I) = ‖α‖ δ(X)`. -/
theorem numericalRangeIndiameter_smul_add_smul_one (α β : ℂ) (X : Matrix n n ℂ) :
    (α • X + β • (1 : Matrix n n ℂ)).numericalRangeIndiameter =
      ‖α‖ * X.numericalRangeIndiameter := by
  rw [numericalRangeIndiameter_def, numericalRangeIndiameter_def,
    Matrix.numericalRange_smul_add_smul_one α β X, complexIndiameter_image_complex_affine]

/-- Affine covariance of `Matrix.ellipticalWidth`: `δ₂(α X + β I) = ‖α‖ δ₂(X)`. -/
theorem ellipticalWidth_smul_add_smul_one (α β : ℂ) (X : Matrix n n ℂ) :
    (α • X + β • (1 : Matrix n n ℂ)).ellipticalWidth = ‖α‖ * X.ellipticalWidth := by
  rw [ellipticalWidth_def, ellipticalWidth_def]
  split_ifs with h2
  · have hcomp (S : Submodule ℂ (EuclideanSpace ℂ n)) (hS : Module.finrank ℂ S = 2) :
        ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (α • X + β • (1 : Matrix n n ℂ))).compressionMatrixOfFinrank S
          hS).numericalRangeIndiameter =
          ‖α‖ * ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compressionMatrixOfFinrank S
            hS).numericalRangeIndiameter := by
      rw [numericalRangeIndiameter_def, numericalRangeIndiameter_def,
        compressionMatrix_numericalRange_eq, compressionMatrix_numericalRange_eq,
        ← complexIndiameter_image_complex_affine _ α β]
      congr 1; ext z
      simp only [mem_image, ContinuousLinearMap.mem_numericalRange_iff,
        ContinuousLinearMap.inner_compression_submodule_apply_self]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, hv1, hvz⟩
        have hv1' : ‖(v : EuclideanSpace ℂ n)‖ = 1 := by simpa using hv1
        refine ⟨⟪(v : EuclideanSpace ℂ n), (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X) v⟫_ℂ,
          ⟨v, hv1, rfl⟩, ?_⟩
        have hlin :
            (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (α • X + β • 1))
              (v : EuclideanSpace ℂ n) =
            α • (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X) v + β • (v : EuclideanSpace ℂ n) := by
          change (α • X + β • 1).toEuclideanLin v = α • X.toEuclideanLin v + β • v
          rw [map_add Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin,
            map_smul Matrix.toEuclideanLin]
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
        rw [hlin, inner_add_right, inner_smul_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hv1'] at hvz
        simpa using hvz
      · rintro ⟨w, ⟨v, hv1, rfl⟩, rfl⟩
        have hv1' : ‖(v : EuclideanSpace ℂ n)‖ = 1 := by simpa using hv1
        refine ⟨v, hv1, ?_⟩
        have hlin :
            (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (α • X + β • 1))
              (v : EuclideanSpace ℂ n) =
            α • (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X) v + β • (v : EuclideanSpace ℂ n) := by
          change (α • X + β • 1).toEuclideanLin v = α • X.toEuclideanLin v + β • v
          rw [map_add Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin,
            map_smul Matrix.toEuclideanLin]
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
        rw [hlin, inner_add_right, inner_smul_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hv1']
        simp
    have hset : {d : ℝ | ∃ (S : Submodule ℂ (EuclideanSpace ℂ n)) (hS : Module.finrank ℂ S = 2),
        d = ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (α • X + β • (1 : Matrix n n ℂ))).compressionMatrixOfFinrank S
          hS).numericalRangeIndiameter} =
        ‖α‖ • {d : ℝ | ∃ (S : Submodule ℂ (EuclideanSpace ℂ n)) (hS : Module.finrank ℂ S = 2),
          d = ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X).compressionMatrixOfFinrank S
            hS).numericalRangeIndiameter} := by
      ext d; simp only [mem_ofPred_eq, mem_smul_set, smul_eq_mul]
      refine ⟨fun ⟨S, hS, h⟩ ↦ ⟨_, ⟨S, hS, rfl⟩, (h.trans (hcomp S hS)).symm⟩,
        fun ⟨_, ⟨S, hS, rfl⟩, h⟩ ↦ ⟨S, hS, h.symm.trans (hcomp S hS).symm⟩⟩
    rw [hset, Real.sSup_smul_of_nonneg (norm_nonneg α)]
    rfl
  · rw [mul_zero]

/-- Any Hermitian matrix has zero numerical-range width. -/
theorem IsHermitian.numericalRangeWidth_eq_zero {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H.numericalRangeWidth = 0 := by
  by_cases hn : Nonempty n
  · refine le_antisymm ?_ (numericalRangeWidth_nonneg H)
    have hne : H.numericalRange.Nonempty := Matrix.numericalRange_nonempty_iff.mpr hn
    have hb : Bornology.IsBounded H.numericalRange := isBounded_numericalRange_aux H
    rw [numericalRangeWidth_def]
    refine (Set.complexWidth_le_complexDirectionalWidth hne hb
      (u := Complex.I) Complex.norm_I).trans ?_
    rw [Set.complexDirectionalWidth_of_nonempty_isBounded hne hb]
    have himg : (fun z : ℂ ↦ (star Complex.I * z).re) '' H.numericalRange = {(0 : ℝ)} := by
      ext x
      simp only [mem_image, mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨z, hz, rfl⟩
        have him : z.im = 0 :=
          (Matrix.forall_mem_numericalRange_im_eq_zero_iff_isHermitian.mpr hH) z hz
        simp [Complex.conj_I, him]
      · obtain ⟨i⟩ := hn
        have him : (H i i).im = 0 :=
          (Matrix.forall_mem_numericalRange_im_eq_zero_iff_isHermitian.mpr hH) (H i i)
            (Matrix.diag_mem_numericalRange H i)
        refine ⟨H i i, Matrix.diag_mem_numericalRange H i, ?_⟩
        rw [hx]
        simp [Complex.conj_I, him]
    rw [himg, csSup_singleton, csInf_singleton, sub_self]
  · have hemp : IsEmpty n := not_nonempty_iff.mp hn
    rw [numericalRangeWidth_def, Matrix.numericalRange_eq_empty_of_isEmpty,
      Set.complexWidth_def]
    split_ifs with h
    · exact absurd h.1 (by simp)
    · rfl

/-- Every essentially Hermitian matrix has zero numerical-range width. -/
theorem IsEssentiallyHermitian.numericalRangeWidth_eq_zero {X : Matrix n n ℂ}
    (hX : X.IsEssentiallyHermitian) : X.numericalRangeWidth = 0 := by
  obtain ⟨α, β, H, hH, rfl⟩ := hX
  rw [numericalRangeWidth_smul_add_smul_one, hH.numericalRangeWidth_eq_zero, mul_zero]

/-- Every essentially Hermitian matrix has zero elliptical width. -/
theorem IsEssentiallyHermitian.ellipticalWidth_eq_zero {X : Matrix n n ℂ}
    (hX : X.IsEssentiallyHermitian) : X.ellipticalWidth = 0 :=
  le_antisymm ((ellipticalWidth_le_numericalRangeIndiameter X).trans
    ((numericalRangeIndiameter_le_numericalRangeWidth X).trans hX.numericalRangeWidth_eq_zero.le))
    (ellipticalWidth_nonneg X)

end MatrixInvariants

/-! ### Open Conjecture and Sharpness Questions on Positive Block Matrices -/

/-- Bourin–Lee conjecture on positive `2 × 2` block matrices: if every positive semidefinite
block matrix `fromBlocks A X Xᴴ B` satisfies `‖fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖`, then `X` is
essentially Hermitian (`X = α • H + β • 1` for some Hermitian `H`). -/
@[expose] def BourinLeeEssentialHermitianConjecture : Prop :=
  ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ),
    (∀ (A B : Matrix (Fin n) (Fin n) ℂ),
      (Matrix.fromBlocks A X Xᴴ B).PosSemidef →
      ‖Matrix.fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖) →
    X.IsEssentiallyHermitian

/-- Definitional expansion of `Matrix.BourinLeeEssentialHermitianConjecture`. -/
theorem bourinLeeEssentialHermitianConjecture_def :
    BourinLeeEssentialHermitianConjecture ↔
      ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ),
        (∀ (A B : Matrix (Fin n) (Fin n) ℂ),
          (Matrix.fromBlocks A X Xᴴ B).PosSemidef →
          ‖Matrix.fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖) →
        X.IsEssentiallyHermitian := Iff.rfl

/-- Bourin–Lee sharpness question for general eigenvalue indices: for every `r > 0` and `ε > 0`,
whether there exist `n ≥ 1`, a normal matrix `N` whose spectrum lies in a closed disk of radius
`r`, a positive semidefinite block matrix `fromBlocks A N Nᴴ B`, and `j < n` with
`λ_{1 + 2j}(fromBlocks A N Nᴴ B) ≥ λ_{1 + j}(A + B) + r - ε`. -/
@[expose] def BourinLeeSharpnessQuestion : Prop :=
  ∀ (r ε : ℝ), 0 < r → 0 < ε →
    ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
      IsStarNormal N ∧
      (∀ μ ∈ spectrum ℂ N, μ ∈ Metric.closedBall c r) ∧
      ∃ (A B : Matrix (Fin n) (Fin n) ℂ)
        (hM : (Matrix.fromBlocks A N Nᴴ B).PosSemidef)
        (hAB : (A + B).IsHermitian)
        (j : Fin n),
        have h2j : 2 * j.val < Fintype.card (Fin n ⊕ Fin n) := by
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        hAB.eigenvalues₀ ⟨j.val, by simp⟩ + r - ε ≤
          hM.isHermitian.eigenvalues₀ ⟨2 * j.val, h2j⟩

/-- Definitional expansion of `Matrix.BourinLeeSharpnessQuestion`. -/
theorem bourinLeeSharpnessQuestion_def :
    BourinLeeSharpnessQuestion ↔
      ∀ (r ε : ℝ), 0 < r → 0 < ε →
        ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
          IsStarNormal N ∧
          (∀ μ ∈ spectrum ℂ N, μ ∈ Metric.closedBall c r) ∧
          ∃ (A B : Matrix (Fin n) (Fin n) ℂ)
            (hM : (Matrix.fromBlocks A N Nᴴ B).PosSemidef)
            (hAB : (A + B).IsHermitian)
            (j : Fin n),
            have h2j : 2 * j.val < Fintype.card (Fin n ⊕ Fin n) := by
              simp only [Fintype.card_sum, Fintype.card_fin]; omega
            hAB.eigenvalues₀ ⟨j.val, by simp⟩ + r - ε ≤
              hM.isHermitian.eigenvalues₀ ⟨2 * j.val, h2j⟩ := Iff.rfl

/-- Bourin–Lee sharpness question at the top eigenvalue (`j = 0`): for every `r > 0` and `ε > 0`,
whether there exist `n ≥ 1`, a normal matrix `N` whose spectrum lies in a closed disk of radius
`r`, and a positive semidefinite block matrix `fromBlocks A N Nᴴ B` with
`‖fromBlocks A N Nᴴ B‖ ≥ ‖A + B‖ + r - ε`. -/
@[expose] def BourinLeeSharpnessZeroQuestion : Prop :=
  ∀ (r ε : ℝ), 0 < r → 0 < ε →
    ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
      IsStarNormal N ∧
      (∀ μ ∈ spectrum ℂ N, μ ∈ Metric.closedBall c r) ∧
      ∃ (A B : Matrix (Fin n) (Fin n) ℂ),
        (Matrix.fromBlocks A N Nᴴ B).PosSemidef ∧
        ‖A + B‖ + r - ε ≤ ‖Matrix.fromBlocks A N Nᴴ B‖

/-- Definitional expansion of `Matrix.BourinLeeSharpnessZeroQuestion`. -/
theorem bourinLeeSharpnessZeroQuestion_def :
    BourinLeeSharpnessZeroQuestion ↔
      ∀ (r ε : ℝ), 0 < r → 0 < ε →
        ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
          IsStarNormal N ∧
          (∀ μ ∈ spectrum ℂ N, μ ∈ Metric.closedBall c r) ∧
          ∃ (A B : Matrix (Fin n) (Fin n) ℂ),
            (Matrix.fromBlocks A N Nᴴ B).PosSemidef ∧
            ‖A + B‖ + r - ε ≤ ‖Matrix.fromBlocks A N Nᴴ B‖ := Iff.rfl

end Matrix
