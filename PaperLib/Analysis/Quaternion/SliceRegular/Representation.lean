module

public import PaperLib.Analysis.Quaternion.SliceRegular.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville

/-!
# Gentili--Struppa Splitting Lemma, Slice Liouville Theorem, and Representation Formula

This module develops the structural theorems of quaternionic left slice-regular functions on top
of `PaperLib.Analysis.Quaternion.SliceRegular.Basic`:

1. **Gentili--Struppa Splitting Lemma and Slice Liouville Theorem**:
   Orthogonal splitting $f(\iota_I(z)) = \iota_I(F(z)) + \iota_I(G(z)) J$
   (`Quaternion.sliceSplitFst`, `Quaternion.sliceSplitSnd`), equivalence with complex
   holomorphicity of $F$ and $G$, and constancy of bounded entire left slice-regular functions.
2. **Identity Principle, Gentili--Struppa Representation Formula, and Spherical Zeros Dichotomy**:
   Slice topology of axially symmetric slice domains, identity theorem from real-axis accumulation,
   reconstructing $f(\iota_I(z))$ from a single reference slice $J \in \mathbb{S}$, and the
   spherical zeros dichotomy on each axial $2$-sphere $[q]$.

## Main declarations

- `Quaternion.sliceSplitFst`, `Quaternion.sliceSplitSnd`,
  `Quaternion.hasLeftSliceDerivAt_iff_hasDerivAt_sliceSplit`,
  `Quaternion.forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplit`:
  Gentili--Struppa Splitting Lemma.
- `Quaternion.eq_const_of_isLeftSliceRegularOn_univ_of_norm_le`,
  `Quaternion.isLeftSliceRegularOn_univ_and_bounded_iff_exists_const`: Slice Liouville Theorem.
- `Quaternion.eqOn_of_isLeftSliceRegularOn_of_accPt_real`,
  `Quaternion.eqOn_of_isLeftSliceRegularOn_of_eqOn_real`: Identity Principle.
- `Quaternion.leftSliceRegular_representation_formula`: Gentili--Struppa Representation Formula.
- `Quaternion.spherical_zeros_dichotomy_of_isLeftSliceRegularOn`: Spherical Zeros Dichotomy.

## References

* Amedeo Altavilla, Samuele Mongodi, *Slice regular functions as covering maps and global
  $\star$-roots*, arXiv:2109.06920 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology PaperLib.Quaternion
open scoped Quaternion RealInnerProductSpace

namespace Quaternion

/-! ### 1. Gentili--Struppa Splitting Lemma and Slice Liouville Theorem -/

section SplittingAndLiouville

/-- First complex coordinate $F$ in $f(\iota_I(z)) = \iota_I(F(z)) + \iota_I(G(z)) J$. -/
noncomputable def sliceSplitFst (f : ℍ → ℍ) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    (z : ℂ) : ℂ := ((sliceSplitCLE hI hJ hIJ).symm (f (sliceEmbed I z))).1

/-- Definitional unfolding of `Quaternion.sliceSplitFst`. -/
theorem sliceSplitFst_def (f : ℍ → ℍ) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (z : ℂ) :
    sliceSplitFst f hI hJ hIJ z = ((sliceSplitCLE hI hJ hIJ).symm (f (sliceEmbed I z))).1 := rfl

/-- Second complex coordinate $G$ in $f(\iota_I(z)) = \iota_I(F(z)) + \iota_I(G(z)) J$. -/
noncomputable def sliceSplitSnd (f : ℍ → ℍ) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    (z : ℂ) : ℂ := ((sliceSplitCLE hI hJ hIJ).symm (f (sliceEmbed I z))).2

/-- Definitional unfolding of `Quaternion.sliceSplitSnd`. -/
theorem sliceSplitSnd_def (f : ℍ → ℍ) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (z : ℂ) :
    sliceSplitSnd f hI hJ hIJ z = ((sliceSplitCLE hI hJ hIJ).symm (f (sliceEmbed I z))).2 := rfl

/-- Real part of the first splitting coordinate `Quaternion.sliceSplitFst`. -/
@[simp, grind =]
theorem re_sliceSplitFst (f : ℍ → ℍ) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (z : ℂ) :
    (sliceSplitFst f hI hJ hIJ z).re = (f (sliceEmbed I z)).re := by simp [sliceSplitFst_def]

/-- Imaginary part of the first splitting coordinate `Quaternion.sliceSplitFst`. -/
@[simp, grind =]
theorem im_sliceSplitFst (f : ℍ → ℍ) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (z : ℂ) :
    (sliceSplitFst f hI hJ hIJ z).im = ⟪f (sliceEmbed I z), I⟫ := by simp [sliceSplitFst_def]

/-- Real part of the second splitting coordinate `Quaternion.sliceSplitSnd`. -/
@[simp, grind =]
theorem re_sliceSplitSnd (f : ℍ → ℍ) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (z : ℂ) :
    (sliceSplitSnd f hI hJ hIJ z).re = ⟪f (sliceEmbed I z), J⟫ := by simp [sliceSplitSnd_def]

/-- Imaginary part of the second splitting coordinate `Quaternion.sliceSplitSnd`. -/
@[simp, grind =]
theorem im_sliceSplitSnd (f : ℍ → ℍ) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (z : ℂ) :
    (sliceSplitSnd f hI hJ hIJ z).im = ⟪f (sliceEmbed I z), I * J⟫ := by simp [sliceSplitSnd_def]

/-- Orthogonal splitting decomposition $f(\iota_I(z)) = \iota_I(F(z)) + \iota_I(G(z)) J$. -/
@[simp, grind =]
theorem sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd (f : ℍ → ℍ) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (z : ℂ) :
    sliceEmbed I (sliceSplitFst f hI hJ hIJ z) + sliceEmbed I (sliceSplitSnd f hI hJ hIJ z) * J =
      f (sliceEmbed I z) := by
  simpa [sliceSplitFst_def, sliceSplitSnd_def] using
    (sliceSplitCLE hI hJ hIJ).apply_symm_apply (f (sliceEmbed I z))

/-- Pythagorean norm identity $\|F(z)\|^2 + \|G(z)\|^2 = \|f(\iota_I(z))\|^2$ for the orthogonal
splitting coordinates. -/
theorem norm_sq_sliceSplitFst_add_sliceSplitSnd (f : ℍ → ℍ) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (z : ℂ) :
    ‖sliceSplitFst f hI hJ hIJ z‖ ^ 2 + ‖sliceSplitSnd f hI hJ hIJ z‖ ^ 2 =
      ‖f (sliceEmbed I z)‖ ^ 2 := by
  rw [← norm_sq_sliceEmbed_add_mul hI hJ hIJ, sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd]

private lemma hasFDerivAt_real_smul_one_iff_hasDerivAt {F : ℂ → ℂ} {f' z : ℂ} :
    HasFDerivAt F (f' • (1 : ℂ →L[ℝ] ℂ)) z ↔ HasDerivAt F f' z := by
  rw [hasDerivAt_iff_hasFDerivAt, ← Complex.restrictScalars_toSpanSingleton]
  exact ⟨fun h ↦ hasFDerivAt_of_restrictScalars ℝ h rfl, fun h ↦ h.restrictScalars ℝ⟩

/-- **Pointwise Gentili--Struppa Splitting Lemma**: under $f(\iota_I(w)) = \iota_I(F(w)) +
\iota_I(G(w)) J$, $f$ has left slice derivative $\iota_I(f') + \iota_I(g') J$ along $I$ at $z$ iff
$F$ and $G$ have complex derivatives $f'$ and $g'$ at $z$. -/
theorem hasLeftSliceDerivAt_iff_hasDerivAt_sliceSplit {f : ℍ → ℍ} {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {F G : ℂ → ℂ}
    (hFG : ∀ w : ℂ, f (sliceEmbed I w) = sliceEmbed I (F w) + sliceEmbed I (G w) * J)
    {z f' g' : ℂ} :
    HasLeftSliceDerivAt f I z (sliceEmbed I f' + sliceEmbed I g' * J) ↔
      HasDerivAt F f' z ∧ HasDerivAt G g' z := by
  set Ψ : (ℂ × ℂ) ≃L[ℝ] ℍ := sliceSplitCLE hI hJ hIJ
  have hfun : (fun w : ℂ ↦ f (sliceEmbed I w)) = Ψ ∘ fun w : ℂ ↦ (F w, G w) :=
    funext fun w ↦ by simpa [Ψ] using hFG w
  have hclm : sliceRightMulCLM I (sliceEmbed I f' + sliceEmbed I g' * J) =
      Ψ.toContinuousLinearMap.comp ((f' • (1 : ℂ →L[ℝ] ℂ)).prod (g' • (1 : ℂ →L[ℝ] ℂ))) := by
    ext1 h
    simp only [sliceRightMulCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.prod_apply, smul_apply,
      one_apply_eq_self, smul_eq_mul, Ψ, sliceSplitCLE_apply, mul_add, ← mul_assoc,
      ← sliceEmbed_mul hI]
    rw [mul_comm h f', mul_comm h g']
  rw [hasLeftSliceDerivAt_iff, hfun, hclm, Ψ.comp_hasFDerivAt_iff,
    ← hasFDerivAt_real_smul_one_iff_hasDerivAt (F := F),
    ← hasFDerivAt_real_smul_one_iff_hasDerivAt (F := G)]
  exact ⟨fun h ↦ ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp z h,
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp z h⟩,
    fun ⟨hF, hG⟩ ↦ hF.prodMk hG⟩

/-- Existential pointwise Splitting Lemma at $z \in \mathbb{C}$. -/
theorem exists_hasLeftSliceDerivAt_iff_differentiableAt_sliceSplit {f : ℍ → ℍ} {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {F G : ℂ → ℂ}
    (hFG : ∀ w : ℂ, f (sliceEmbed I w) = sliceEmbed I (F w) + sliceEmbed I (G w) * J) {z : ℂ} :
    (∃ b : ℍ, HasLeftSliceDerivAt f I z b) ↔ DifferentiableAt ℂ F z ∧ DifferentiableAt ℂ G z := by
  constructor
  · rintro ⟨b, hb⟩
    set p : ℂ × ℂ := (sliceSplitCLE hI hJ hIJ).symm b
    have hb_eq : b = sliceEmbed I p.1 + sliceEmbed I p.2 * J := by
      simpa [p] using ((sliceSplitCLE hI hJ hIJ).apply_symm_apply b).symm
    rw [hb_eq, hasLeftSliceDerivAt_iff_hasDerivAt_sliceSplit hI hJ hIJ hFG] at hb
    exact ⟨hb.1.differentiableAt, hb.2.differentiableAt⟩
  · rintro ⟨hF, hG⟩
    exact ⟨sliceEmbed I (deriv F z) + sliceEmbed I (deriv G z) * J,
      (hasLeftSliceDerivAt_iff_hasDerivAt_sliceSplit hI hJ hIJ hFG).mpr
        ⟨hF.hasDerivAt, hG.hasDerivAt⟩⟩

/-- **Gentili--Struppa Splitting Lemma on open subsets of $\mathbb{C}$**: $f$ admits a left slice
derivative along $I$ at every $z \in V$ iff $F$ and $G$ are holomorphic on $V$. -/
theorem forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplit {f : ℍ → ℍ} {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {F G : ℂ → ℂ}
    (hFG : ∀ w : ℂ, f (sliceEmbed I w) = sliceEmbed I (F w) + sliceEmbed I (G w) * J)
    {V : Set ℂ} (hV : IsOpen V) :
    (∀ z ∈ V, ∃ b : ℍ, HasLeftSliceDerivAt f I z b) ↔
      DifferentiableOn ℂ F V ∧ DifferentiableOn ℂ G V := by
  simp only [exists_hasLeftSliceDerivAt_iff_differentiableAt_sliceSplit hI hJ hIJ hFG]
  exact ⟨fun h ↦ ⟨fun z hz ↦ (h z hz).1.differentiableWithinAt,
      fun z hz ↦ (h z hz).2.differentiableWithinAt⟩,
    fun ⟨hF, hG⟩ z hz ↦ ⟨hF.differentiableAt (hV.mem_nhds hz),
      hG.differentiableAt (hV.mem_nhds hz)⟩⟩

/-- Formula $f'_I(z) = \iota_I(F'(z)) + \iota_I(G'(z)) J$ on open $V \subseteq \mathbb{C}$. -/
theorem leftSliceDeriv_eq_of_differentiableOn_sliceSplit {f : ℍ → ℍ} {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {F G : ℂ → ℂ}
    (hFG : ∀ w : ℂ, f (sliceEmbed I w) = sliceEmbed I (F w) + sliceEmbed I (G w) * J)
    {V : Set ℂ} (hV : IsOpen V)
    (h : ∀ z ∈ V, ∃ b : ℍ, HasLeftSliceDerivAt f I z b) {z : ℂ} (hz : z ∈ V) :
    leftSliceDeriv f I z = sliceEmbed I (deriv F z) + sliceEmbed I (deriv G z) * J := by
  obtain ⟨hF, hG⟩ :=
    (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplit hI hJ hIJ hFG hV).mp h
  exact ((hasLeftSliceDerivAt_iff_hasDerivAt_sliceSplit hI hJ hIJ hFG).mpr
    ⟨(hF.differentiableAt (hV.mem_nhds hz)).hasDerivAt,
      (hG.differentiableAt (hV.mem_nhds hz)).hasDerivAt⟩).leftSliceDeriv_eq

/-- Canonical open-set Splitting Lemma stated directly in terms of `sliceSplitFst` and
`sliceSplitSnd`. -/
theorem forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd (f : ℍ → ℍ)
    {I J : ℍ} (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {V : Set ℂ} (hV : IsOpen V) :
    (∀ z ∈ V, ∃ b : ℍ, HasLeftSliceDerivAt f I z b) ↔
      DifferentiableOn ℂ (sliceSplitFst f hI hJ hIJ) V ∧
        DifferentiableOn ℂ (sliceSplitSnd f hI hJ hIJ) V :=
  forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplit hI hJ hIJ
    (fun w ↦ (sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd f hI hJ hIJ w).symm) hV

/-- Canonical derivative formula $f'_I(z) = \iota_I(F'(z)) + \iota_I(G'(z)) J$ in terms of
`sliceSplitFst` and `sliceSplitSnd`. -/
theorem leftSliceDeriv_eq_sliceSplitFst_snd {f : ℍ → ℍ} {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {z : ℂ} (h : ∃ b : ℍ, HasLeftSliceDerivAt f I z b) :
    leftSliceDeriv f I z =
      sliceEmbed I (deriv (sliceSplitFst f hI hJ hIJ) z) +
        sliceEmbed I (deriv (sliceSplitSnd f hI hJ hIJ) z) * J := by
  have hFG : ∀ w : ℂ, f (sliceEmbed I w) =
      sliceEmbed I (sliceSplitFst f hI hJ hIJ w) +
        sliceEmbed I (sliceSplitSnd f hI hJ hIJ w) * J :=
    fun w ↦ (sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd f hI hJ hIJ w).symm
  obtain ⟨hF, hG⟩ := (exists_hasLeftSliceDerivAt_iff_differentiableAt_sliceSplit hI hJ hIJ hFG).mp h
  exact ((hasLeftSliceDerivAt_iff_hasDerivAt_sliceSplit hI hJ hIJ hFG).mpr
    ⟨hF.hasDerivAt, hG.hasDerivAt⟩).leftSliceDeriv_eq

/-- **Slice Liouville Theorem (norm bound form)**: every bounded entire left slice-regular function
$f : \mathbb{H} \to \mathbb{H}$ satisfies $f(q) = f(0)$ for all $q \in \mathbb{H}$. -/
theorem eq_const_of_isLeftSliceRegularOn_univ_of_norm_le {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f Set.univ) {M : ℝ} (hM : ∀ q : ℍ, ‖f q‖ ≤ M) (q : ℍ) :
    f q = f 0 := by
  obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  set F : ℂ → ℂ := sliceSplitFst f hI hJ hIJ
  set G : ℂ → ℂ := sliceSplitSnd f hI hJ hIJ
  have hdiff_on : DifferentiableOn ℂ F Set.univ ∧ DifferentiableOn ℂ G Set.univ :=
    (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd
      f hI hJ hIJ isOpen_univ).mp fun z _ ↦ hf hI (Set.mem_univ z)
  have hF_diff : Differentiable ℂ F := differentiableOn_univ.mp hdiff_on.1
  have hG_diff : Differentiable ℂ G := differentiableOn_univ.mp hdiff_on.2
  have hM_nonneg : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hFG_le : ∀ w : ℂ, ‖F w‖ ≤ M ∧ ‖G w‖ ≤ M := fun w ↦ by
    have hsq := norm_sq_sliceSplitFst_add_sliceSplitSnd f hI hJ hIJ w
    have hfw : ‖f (sliceEmbed I w)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM _) 2
    exact ⟨by nlinarith [sq_nonneg ‖G w‖, norm_nonneg (F w)],
      by nlinarith [sq_nonneg ‖F w‖, norm_nonneg (G w)]⟩
  have hF_bdd : Bornology.IsBounded (Set.range F) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨w, rfl⟩; exact (hFG_le w).1⟩
  have hG_bdd : Bornology.IsBounded (Set.range G) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨w, rfl⟩; exact (hFG_le w).2⟩
  calc f q = f (sliceEmbed I ⟨q.re, ‖q.im‖⟩) := by rw [hIq]
    _ = sliceEmbed I (F ⟨q.re, ‖q.im‖⟩) + sliceEmbed I (G ⟨q.re, ‖q.im‖⟩) * J :=
        (sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd f hI hJ hIJ _).symm
    _ = sliceEmbed I (F 0) + sliceEmbed I (G 0) * J := by
        rw [hF_diff.apply_eq_apply_of_bounded hF_bdd _ 0,
          hG_diff.apply_eq_apply_of_bounded hG_bdd _ 0]
    _ = f 0 := by rw [sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd, sliceEmbed_zero]

/-- **Slice Liouville Theorem (characterization form)**: $f : \mathbb{H} \to \mathbb{H}$ is left
slice regular on $\mathbb{H}$ with bounded range iff $f$ is constant. -/
theorem isLeftSliceRegularOn_univ_and_bounded_iff_exists_const {f : ℍ → ℍ} :
    (IsLeftSliceRegularOn f Set.univ ∧ Bornology.IsBounded (Set.range f)) ↔
      ∃ c : ℍ, ∀ q : ℍ, f q = c := by
  constructor
  · rintro ⟨hf, hbdd⟩
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    exact ⟨f 0, eq_const_of_isLeftSliceRegularOn_univ_of_norm_le hf fun q ↦
      hM (f q) (Set.mem_range_self q)⟩
  · rintro ⟨c, hc⟩
    rw [funext hc]
    exact ⟨isLeftSliceRegularOn_const c Set.univ,
      Bornology.isBounded_singleton.subset Set.range_const_subset⟩

end SplittingAndLiouville

/-! ### 2. Identity Principle, Gentili--Struppa Representation Formula, and Spherical Zeros -/

section RepresentationAndZeros

/-- For open $U \subseteq \mathbb{H}$, the slice preimage $U_I = \iota_I^{-1}(U)$ is open in
$\mathbb{C}$. -/
theorem isOpen_slicePreimage (I : ℍ) {U : Set ℍ} (hU : IsOpen U) : IsOpen (slicePreimage I U) :=
  hU.preimage (continuous_sliceEmbed I)

/-- For axially symmetric $U \subseteq \mathbb{H}$, $U_I$ is independent of $I \in \mathbb{S}$. -/
theorem slicePreimage_eq_of_isAxiallySymmetric {U : Set ℍ} (hU : IsAxiallySymmetric U)
    {I J : ℍ} (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) :
    slicePreimage I U = slicePreimage J U := by
  ext z; simp only [mem_slicePreimage_iff]
  exact ⟨fun hz ↦ hU hz (sliceEmbed_mem_sAxialSphere_sliceEmbed hI hJ z),
    fun hz ↦ hU hz (sliceEmbed_mem_sAxialSphere_sliceEmbed hJ hI z)⟩

/-- For axially symmetric $U \subseteq \mathbb{H}$ and $I \in \mathbb{S}$, $U_I$ is invariant under
complex conjugation. -/
theorem star_mem_slicePreimage_iff {U : Set ℍ} (hU : IsAxiallySymmetric U)
    {I : ℍ} (hI : I ∈ imaginaryUnitSphere) {z : ℂ} :
    star z ∈ slicePreimage I U ↔ z ∈ slicePreimage I U := by
  simp only [mem_slicePreimage_iff]
  exact ⟨fun hz ↦ star_star z ▸ hU hz (sliceEmbed_star_mem_sAxialSphere_sliceEmbed hI hI (star z)),
    fun hz ↦ hU hz (sliceEmbed_star_mem_sAxialSphere_sliceEmbed hI hI z)⟩

private noncomputable def upperSliceCoord (q : ℍ) : ℂ := ⟨q.re, ‖q.im‖⟩

private lemma continuous_upperSliceCoord : Continuous upperSliceCoord := by
  have him : Continuous (fun q : ℍ ↦ q.im) := by
    have heq : (fun q : ℍ ↦ q.im) = fun q : ℍ ↦ q - (q.re : ℍ) :=
      funext fun q ↦ eq_sub_of_add_eq' (re_add_im q)
    rw [heq]; exact continuous_id.sub (continuous_coe.comp continuous_re)
  have heq : upperSliceCoord = fun q : ℍ ↦ (q.re : ℂ) + (‖q.im‖ : ℂ) * Complex.I :=
    funext fun q ↦ Complex.ext (by simp [upperSliceCoord]) (by simp [upperSliceCoord])
  rw [heq]
  exact (Complex.continuous_ofReal.comp continuous_re).add
    ((Complex.continuous_ofReal.comp him.norm).mul continuous_const)

private lemma upperSliceCoord_coe_real (r : ℝ) : upperSliceCoord (r : ℍ) = (r : ℂ) :=
  Complex.ext (by simp [upperSliceCoord]) (by simp [upperSliceCoord])

private lemma upperSliceCoord_sliceEmbed_of_im_nonneg {I : ℍ} (hI : I ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : 0 ≤ z.im) : upperSliceCoord (sliceEmbed I z) = z :=
  Complex.ext (by simp [upperSliceCoord, re_sliceEmbed hI])
    (by simp [upperSliceCoord, im_sliceEmbed hI, norm_smul,
      norm_eq_one_of_mem_imaginaryUnitSphere hI, abs_of_nonneg hz])

private lemma isOpen_of_union_connectedComponentIn {S : Set ℂ} (hS : IsOpen S)
    (P : Set ℂ → Prop) : IsOpen {z ∈ S | P (connectedComponentIn S z)} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨hzS, hzP⟩
  refine ⟨connectedComponentIn S z, fun w hw ↦ ?_, hS.connectedComponentIn,
    mem_connectedComponentIn hzS⟩
  exact ⟨connectedComponentIn_subset S z hw, by rwa [← connectedComponentIn_eq hw]⟩

private lemma isOpen_sdiff_of_union_connectedComponentIn {S : Set ℂ} (hS : IsOpen S)
    (P : Set ℂ → Prop) : IsOpen (S \ {z ∈ S | P (connectedComponentIn S z)}) := by
  have heq : S \ {z ∈ S | P (connectedComponentIn S z)} =
      {z ∈ S | ¬ P (connectedComponentIn S z)} := by ext z; simp
  rw [heq]; exact isOpen_of_union_connectedComponentIn hS fun C ↦ ¬ P C

private lemma star_mapsTo_connectedComponentIn {U : Set ℍ} (hsym : IsAxiallySymmetric U)
    {I : ℍ} (hI : I ∈ imaginaryUnitSphere) {z w : ℂ}
    (hw : w ∈ connectedComponentIn (slicePreimage I U) z) :
    star w ∈ connectedComponentIn (slicePreimage I U) (star z) := by
  set S : Set ℂ := slicePreimage I U
  have hzS : z ∈ S := connectedComponentIn_nonempty_iff.mp ⟨w, hw⟩
  have himg_pre : IsPreconnected ((star : ℂ → ℂ) '' connectedComponentIn S z) :=
    isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn
  have himg_sub : (star : ℂ → ℂ) '' connectedComponentIn S z ⊆ S := by
    rintro _ ⟨u, hu, rfl⟩
    exact (star_mem_slicePreimage_iff hsym hI).mpr (connectedComponentIn_subset S z hu)
  exact himg_pre.subset_connectedComponentIn ⟨z, mem_connectedComponentIn hzS, rfl⟩ himg_sub
    ⟨w, hw, rfl⟩

private lemma eq_slicePreimage_of_clopen_of_star_mem {U : Set ℍ}
    (hdom : IsSliceDomain U) (hsym : IsAxiallySymmetric U) {I : ℍ}
    (hI : I ∈ imaginaryUnitSphere) {W : Set ℂ}
    (hWS : W ⊆ slicePreimage I U) (hW_open : IsOpen W)
    (hWc_open : IsOpen (slicePreimage I U \ W)) (hW_star : ∀ z ∈ W, star z ∈ W)
    (hW_real : ∃ x₀ : ℝ, (x₀ : ℍ) ∈ U ∧ (x₀ : ℂ) ∈ W) :
    W = slicePreimage I U := by
  set U₁ : Set ℍ := upperSliceCoord ⁻¹' W
  set U₂ : Set ℍ := upperSliceCoord ⁻¹' (slicePreimage I U \ W)
  have hU₁_open : IsOpen U₁ := hW_open.preimage continuous_upperSliceCoord
  have hU₂_open : IsOpen U₂ := hWc_open.preimage continuous_upperSliceCoord
  have hU_sub : U ⊆ U₁ ∪ U₂ := fun q hq ↦ by
    have hmem : upperSliceCoord q ∈ slicePreimage I U :=
      hsym hq (sliceEmbed_re_norm_im_mem_sAxialSphere hI q)
    by_cases hqW : upperSliceCoord q ∈ W
    · exact Or.inl hqW
    · exact Or.inr ⟨hmem, hqW⟩
  obtain ⟨x₀, hx₀U, hx₀W⟩ := hW_real
  have hU₁_ne : (U ∩ U₁).Nonempty :=
    ⟨(x₀ : ℍ), hx₀U, by simpa [U₁, upperSliceCoord_coe_real] using hx₀W⟩
  have hU_in_U₁ : ∀ q ∈ U, upperSliceCoord q ∈ W := fun q hq ↦ by
    by_contra hnotW
    have hU₂_ne : (U ∩ U₂).Nonempty :=
      ⟨q, hq, hsym hq (sliceEmbed_re_norm_im_mem_sAxialSphere hI q), hnotW⟩
    obtain ⟨_, -, hp₁, hp₂⟩ := hdom.isPreconnected U₁ U₂ hU₁_open hU₂_open hU_sub hU₁_ne hU₂_ne
    exact hp₂.2 hp₁
  refine Set.Subset.antisymm hWS fun z hz ↦ ?_
  rcases le_or_gt 0 z.im with hzim | hzim
  · rw [← upperSliceCoord_sliceEmbed_of_im_nonneg hI hzim]; exact hU_in_U₁ (sliceEmbed I z) hz
  · have hsz_im : 0 ≤ (star z).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
    have hsz_W : star z ∈ W := by
      rw [← upperSliceCoord_sliceEmbed_of_im_nonneg hI hsz_im]
      exact hU_in_U₁ (sliceEmbed I (star z)) ((star_mem_slicePreimage_iff hsym hI).mpr hz)
    simpa using hW_star (star z) hsz_W

/-- For an axially symmetric slice domain $U \subseteq \mathbb{H}$ and $I \in \mathbb{S}$, every
connected component of $U_I = \iota_I^{-1}(U)$ intersects $\mathbb{R}$. -/
theorem connectedComponentIn_slicePreimage_inter_real_nonempty {U : Set ℍ}
    (hdom : IsSliceDomain U) (hsym : IsAxiallySymmetric U) {I : ℍ}
    (hI : I ∈ imaginaryUnitSphere) {z : ℂ} (hz : z ∈ slicePreimage I U) :
    (connectedComponentIn (slicePreimage I U) z ∩ Set.range ((↑) : ℝ → ℂ)).Nonempty := by
  let S : Set ℂ := slicePreimage I U
  have hS_open : IsOpen S := isOpen_slicePreimage I hdom.isOpen
  let P : Set ℂ → Prop := fun C ↦ (C ∩ Set.range ((↑) : ℝ → ℂ)).Nonempty
  let W : Set ℂ := {w ∈ S | P (connectedComponentIn S w)}
  have hW_star : ∀ w ∈ W, star w ∈ W := by
    rintro w ⟨hwS, _, ⟨huC, r, rfl⟩⟩
    exact ⟨(star_mem_slicePreimage_iff hsym hI).mpr hwS, (r : ℂ),
      by simpa using star_mapsTo_connectedComponentIn hsym hI huC, r, rfl⟩
  obtain ⟨_, hx₁U, x₁, rfl⟩ := hdom.inter_real_nonempty
  have hx₁S : (x₁ : ℂ) ∈ S := by simpa [S, mem_slicePreimage_iff] using hx₁U
  have hW_eq : W = S := eq_slicePreimage_of_clopen_of_star_mem hdom hsym hI (fun _ hw ↦ hw.1)
    (isOpen_of_union_connectedComponentIn hS_open P)
    (isOpen_sdiff_of_union_connectedComponentIn hS_open P) hW_star
    ⟨x₁, hx₁U, hx₁S, (x₁ : ℂ), mem_connectedComponentIn hx₁S, x₁, rfl⟩
  exact (hW_eq.symm.subset hz).2

/-- **Identity Principle (accumulation form)**: if $U \subseteq \mathbb{H}$ is an axially symmetric
slice domain, $f, g : \mathbb{H} \to \mathbb{H}$ are left slice regular on $U$, and
$\{t \in \mathbb{R} \mid t \in U \wedge t \neq x_0 \wedge f(t) = g(t)\}$ accumulates at
$x_0 \in U \cap \mathbb{R}$, then $f$ and $g$ agree on $U$. -/
theorem eqOn_of_isLeftSliceRegularOn_of_accPt_real {U : Set ℍ}
    (hdom : IsSliceDomain U) (hsym : IsAxiallySymmetric U) {f g : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U) {x₀ : ℝ} (hx₀ : (x₀ : ℍ) ∈ U)
    (hacc : AccPt x₀ (𝓟 {t : ℝ | (t : ℍ) ∈ U ∧ t ≠ x₀ ∧ f (t : ℍ) = g (t : ℍ)})) :
    Set.EqOn f g U := by
  set h : ℍ → ℍ := fun q ↦ f q - g q
  have hh_reg : IsLeftSliceRegularOn h U := hf.sub hg
  set I₀ : ℍ := ⟨0, 1, 0, 0⟩
  have hI₀ : I₀ ∈ imaginaryUnitSphere := imI_mem_imaginaryUnitSphere
  let S : Set ℂ := slicePreimage I₀ U
  have hS_open : IsOpen S := isOpen_slicePreimage I₀ hdom.isOpen
  let P : Set ℂ → Prop := fun C ↦ ∀ K ∈ imaginaryUnitSphere, ∀ w ∈ C, h (sliceEmbed K w) = 0
  let W : Set ℂ := {z ∈ S | P (connectedComponentIn S z)}
  have hW_star : ∀ z ∈ W, star z ∈ W := by
    rintro z ⟨hzS, hz0⟩
    refine ⟨(star_mem_slicePreimage_iff hsym hI₀).mpr hzS, fun K hK w hw ↦ ?_⟩
    have hsw : star w ∈ connectedComponentIn S z := by
      simpa using star_mapsTo_connectedComponentIn hsym hI₀ hw
    have hvan := hz0 (-K) (neg_mem_imaginaryUnitSphere_iff.mpr hK) (star w) hsw
    rwa [sliceEmbed_neg_left, star_star] at hvan
  have hx₀S : (x₀ : ℂ) ∈ S := by simpa [S, mem_slicePreimage_iff] using hx₀
  have hx₀W : (x₀ : ℂ) ∈ W := by
    refine ⟨hx₀S, fun K hK w hw ↦ ?_⟩
    set C₀ : Set ℂ := connectedComponentIn S (x₀ : ℂ)
    have hC₀_open : IsOpen C₀ := hS_open.connectedComponentIn
    have hC₀_sub_K : C₀ ⊆ slicePreimage K U := (connectedComponentIn_subset S (x₀ : ℂ)).trans
      (slicePreimage_eq_of_isAxiallySymmetric hsym hI₀ hK).subset
    obtain ⟨J, hJ, hKJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal K
    set F : ℂ → ℂ := sliceSplitFst h hK hJ hKJ
    set G : ℂ → ℂ := sliceSplitSnd h hK hJ hKJ
    have hFG_diff : DifferentiableOn ℂ F C₀ ∧ DifferentiableOn ℂ G C₀ :=
      (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd
        h hK hJ hKJ hC₀_open).mp fun u hu ↦ hh_reg hK (hC₀_sub_K hu)
    have hne_ev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, (t : ℂ) ∈ ({(x₀ : ℂ)}ᶜ : Set ℂ) :=
      Filter.Eventually.mono self_mem_nhdsWithin fun t ht hEq ↦ ht (Complex.ofReal_injective hEq)
    have htend_ne : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hne_ev
    have hfreq_FG : ∃ᶠ u : ℂ in 𝓝[≠] (x₀ : ℂ), F u = 0 ∧ G u = 0 := fun hev ↦
      accPt_iff_frequently_nhdsNE.mp hacc <| by
        filter_upwards [htend_ne.eventually hev] with t ht ⟨_, _, hft⟩
        have h0 : h (t : ℍ) = 0 := sub_eq_zero.mpr hft
        exact ht ⟨Complex.ext (by simp [F, h0]) (by simp [F, h0]),
          Complex.ext (by simp [G, h0]) (by simp [G, h0])⟩
    have hFw : F w = 0 := ((Complex.analyticOnNhd_iff_differentiableOn hC₀_open).mpr
      hFG_diff.1).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hx₀S)
      (hfreq_FG.mono fun _ hu ↦ hu.1) hw
    have hGw : G w = 0 := ((Complex.analyticOnNhd_iff_differentiableOn hC₀_open).mpr
      hFG_diff.2).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hx₀S)
      (hfreq_FG.mono fun _ hu ↦ hu.2) hw
    rw [← sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd h hK hJ hKJ w]
    change sliceEmbed K (F w) + sliceEmbed K (G w) * J = 0; simp [hFw, hGw]
  have hW_eq : W = S := eq_slicePreimage_of_clopen_of_star_mem hdom hsym hI₀ (fun _ hz ↦ hz.1)
    (isOpen_of_union_connectedComponentIn hS_open P)
    (isOpen_sdiff_of_union_connectedComponentIn hS_open P) hW_star ⟨x₀, hx₀, hx₀W⟩
  intro q hq
  obtain ⟨K, hK, hKq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  let z : ℂ := ⟨q.re, ‖q.im‖⟩
  have hzS : z ∈ S := by
    change z ∈ slicePreimage I₀ U
    rw [slicePreimage_eq_of_isAxiallySymmetric hsym hI₀ hK, mem_slicePreimage_iff]
    simpa [z, hKq] using hq
  exact sub_eq_zero.mp (by rw [← hKq]; exact (hW_eq ▸ hzS).2 K hK z (mem_connectedComponentIn hzS))

/-- **Identity Principle from equality on the real axis**: left slice-regular functions on an
axially symmetric slice domain $U$ agreeing on $U \cap \mathbb{R}$ agree on all of $U$. -/
theorem eqOn_of_isLeftSliceRegularOn_of_eqOn_real {U : Set ℍ}
    (hdom : IsSliceDomain U) (hsym : IsAxiallySymmetric U) {f g : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U)
    (hreal : ∀ t : ℝ, (t : ℍ) ∈ U → f (t : ℍ) = g (t : ℍ)) : Set.EqOn f g U := by
  obtain ⟨_, hx₀U, x₀, rfl⟩ := hdom.inter_real_nonempty
  have hopen_real : IsOpen {t : ℝ | (t : ℍ) ∈ U} := hdom.isOpen.preimage continuous_coe
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, (t : ℍ) ∈ U ∧ t ≠ x₀ ∧ f (t : ℍ) = g (t : ℍ) := by
    filter_upwards [nhdsWithin_le_nhds (hopen_real.mem_nhds hx₀U), self_mem_nhdsWithin]
      with t htU htne
    exact ⟨htU, htne, hreal t htU⟩
  exact eqOn_of_isLeftSliceRegularOn_of_accPt_real hdom hsym hf hg hx₀U
    (accPt_iff_frequently_nhdsNE.mpr hev.frequently)

private lemma ext_clm_complex_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : ℂ →L[ℝ] E} (h1 : L₁ 1 = L₂ 1) (hI : L₁ Complex.I = L₂ Complex.I) : L₁ = L₂ := by
  ext1 z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
  rw [hz, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, hI]

/-- **Gentili--Struppa Representation Formula**: for left slice-regular $f$ on an axially symmetric
slice domain $U$, $I, J \in \mathbb{S}$, and $z \in U_I$,
$f(\iota_I(z)) = \frac{1}{2}(f(\iota_J(z)) + f(\iota_J(\bar{z}))) +
\frac{1}{2} I (J (f(\iota_J(\bar{z})) - f(\iota_J(z))))$. -/
theorem leftSliceRegular_representation_formula {U : Set ℍ}
    (hdom : IsSliceDomain U) (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ slicePreimage I U) :
    f (sliceEmbed I z) =
      (2⁻¹ : ℝ) • (f (sliceEmbed J z) + f (sliceEmbed J (star z))) +
        (2⁻¹ : ℝ) • (I * (J * (f (sliceEmbed J (star z)) - f (sliceEmbed J z)))) := by
  classical
  set φ : ℂ → ℍ := fun w ↦ f (sliceEmbed J w)
  set ψ : ℂ → ℍ := fun w ↦ f (sliceEmbed J (star w))
  set α : ℂ → ℍ := fun w ↦ (2⁻¹ : ℝ) • (φ w + ψ w)
  set β : ℂ → ℍ := fun w ↦ (2⁻¹ : ℝ) • (J * (ψ w - φ w))
  have hα_star : ∀ w : ℂ, α (star w) = α w := fun w ↦ by simp [α, φ, ψ, add_comm]
  have hβ_star : ∀ w : ℂ, β (star w) = -β w := fun w ↦ by
    simp only [β, φ, ψ, star_star, ← neg_sub (f (sliceEmbed J (star w))) (f (sliceEmbed J w)),
      mul_neg, smul_neg]
  have hα_real : ∀ t : ℝ, α (t : ℂ) = f (t : ℍ) := fun t ↦ by
    simp only [α, φ, ψ, Complex.star_def, Complex.conj_ofReal, sliceEmbed_coe_real, ← two_smul ℝ,
      smul_smul]; norm_num
  have hβ_real : ∀ t : ℝ, β (t : ℂ) = 0 := fun t ↦ by simp [β, φ, ψ]
  set fTilde : ℍ → ℍ := fun q ↦
    if q.im = 0 then α (q.re : ℂ)
    else α ⟨q.re, ‖q.im‖⟩ + (‖q.im‖⁻¹ • q.im) * β ⟨q.re, ‖q.im‖⟩
  have hfTilde_pos : ∀ K ∈ imaginaryUnitSphere, ∀ w : ℂ, 0 < w.im →
      fTilde (sliceEmbed K w) = α w + K * β w := fun K hK w hwgt ↦ by
    have him : (sliceEmbed K w).im = w.im • K := im_sliceEmbed hK w
    have him_ne : (sliceEmbed K w).im ≠ 0 :=
      him ▸ smul_ne_zero hwgt.ne' (ne_zero_of_mem_imaginaryUnitSphere hK)
    have hnorm : ‖(sliceEmbed K w).im‖ = w.im := by
      rw [him, norm_smul, norm_eq_one_of_mem_imaginaryUnitSphere hK, mul_one,
        Real.norm_eq_abs, abs_of_pos hwgt]
    have hcoord : (⟨(sliceEmbed K w).re, ‖(sliceEmbed K w).im‖⟩ : ℂ) = w :=
      Complex.ext (by simp [re_sliceEmbed hK]) (by simp [hnorm])
    have hunit : ‖(sliceEmbed K w).im‖⁻¹ • (sliceEmbed K w).im = K := by
      rw [hnorm, him, smul_smul, inv_mul_cancel₀ hwgt.ne', one_smul]
    simp only [fTilde, him_ne, ↓reduceIte, hcoord, hunit]
  have hfTilde_slice : ∀ K ∈ imaginaryUnitSphere, ∀ w : ℂ,
      fTilde (sliceEmbed K w) = α w + K * β w := fun K hK w ↦ by
    rcases lt_trichotomy w.im 0 with hwlt | hw0 | hwgt
    · have hsw : 0 < (star w).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
      calc fTilde (sliceEmbed K w) = fTilde (sliceEmbed (-K) (star w)) := by
              rw [sliceEmbed_neg_left, star_star]
        _ = α (star w) + (-K) * β (star w) :=
              hfTilde_pos (-K) (neg_mem_imaginaryUnitSphere_iff.mpr hK) (star w) hsw
        _ = α w + K * β w := by rw [hα_star, hβ_star, neg_mul_neg]
    · have him0 : (sliceEmbed K w).im = 0 := by simp [im_sliceEmbed hK, hw0]
      have hw_eq : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [hw0])
      simp only [fTilde, him0, ↓reduceIte, re_sliceEmbed hK, hw_eq]
      rw [← hw_eq, hβ_real, mul_zero, add_zero]
    · exact hfTilde_pos K hK w hwgt
  have hfTilde_reg : IsLeftSliceRegularOn fTilde U := by
    intro K hK w hw
    have hwJ : w ∈ slicePreimage J U := (slicePreimage_eq_of_isAxiallySymmetric hsym hK hJ) ▸ hw
    obtain ⟨b₁, hb₁⟩ := hf hJ hwJ
    obtain ⟨b₂, hb₂⟩ := hf hJ ((star_mem_slicePreimage_iff hsym hJ).mpr hwJ)
    set Lφ : ℂ →L[ℝ] ℍ := sliceRightMulCLM J b₁
    set Lψ : ℂ →L[ℝ] ℍ := (sliceRightMulCLM J b₂).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have hψ_fd : HasFDerivAt ψ Lψ w := HasFDerivAt.comp w hb₂ Complex.conjCLE.hasFDerivAt
    have hα_fd : HasFDerivAt α ((2⁻¹ : ℝ) • (Lφ + Lψ)) w :=
      (HasFDerivAt.add hb₁ hψ_fd).const_smul (2⁻¹ : ℝ)
    have hβ_fd : HasFDerivAt β
        ((2⁻¹ : ℝ) • (ContinuousLinearMap.mul ℝ ℍ J).comp (Lψ - Lφ)) w :=
      ((ContinuousLinearMap.mul ℝ ℍ J).hasFDerivAt.comp w (hψ_fd.sub hb₁)).const_smul (2⁻¹ : ℝ)
    set LK : ℂ →L[ℝ] ℍ := (2⁻¹ : ℝ) • (Lφ + Lψ) +
      (ContinuousLinearMap.mul ℝ ℍ K).comp
        ((2⁻¹ : ℝ) • (ContinuousLinearMap.mul ℝ ℍ J).comp (Lψ - Lφ))
    have hsum_fd : HasFDerivAt (fun u : ℂ ↦ α u + K * β u) LK w :=
      hα_fd.add ((ContinuousLinearMap.mul ℝ ℍ K).hasFDerivAt.comp w hβ_fd)
    have hJJ : J * J = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hJ
    have hKK : K * K = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hK
    have hLK_eq : LK = sliceRightMulCLM K (LK 1) := by
      refine ext_clm_complex_real (by simp) ?_
      simp only [LK, Lφ, Lψ, add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        map_one, Complex.conj_I, sliceRightMulCLM_apply, sliceEmbed_one, sliceEmbed_neg,
        sliceEmbed_I, one_mul, neg_mul]
      simp only [mul_add, mul_smul_comm, mul_sub, mul_neg, neg_mul, ← mul_assoc, hJJ, hKK,
        one_mul, neg_neg, sub_neg_eq_add, ← smul_add]
      exact congrArg ((2⁻¹ : ℝ) • ·) (by abel)
    exact ⟨LK 1, hasLeftSliceDerivAt_iff.mpr (hLK_eq ▸
      hsum_fd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ hfTilde_slice K hK u))⟩
  have hfTilde_real : ∀ t : ℝ, (t : ℍ) ∈ U → f (t : ℍ) = fTilde (t : ℍ) := fun t _ ↦ by
    simp [fTilde, hα_real]
  calc f (sliceEmbed I z)
      = fTilde (sliceEmbed I z) :=
          eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym hf hfTilde_reg hfTilde_real hz
    _ = α z + I * β z := hfTilde_slice I hI z
    _ = (2⁻¹ : ℝ) • (f (sliceEmbed J z) + f (sliceEmbed J (star z))) +
          (2⁻¹ : ℝ) • (I * (J * (f (sliceEmbed J (star z)) - f (sliceEmbed J z)))) := by
        simp [α, β, φ, ψ]

/-- **Spherical Zeros Dichotomy**: for left slice-regular $f$ on an axially symmetric slice domain
$U$ and $q \in U$, either $f$ vanishes on all of $[q]$ or $\{p \in [q] \mid f(p) = 0\}$ has at most
one element. -/
theorem spherical_zeros_dichotomy_of_isLeftSliceRegularOn {U : Set ℍ}
    (hdom : IsSliceDomain U) (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) {q : ℍ} (hq : q ∈ U) :
    (∀ p ∈ sAxialSphere q, f p = 0) ∨ Set.Subsingleton {p ∈ sAxialSphere q | f p = 0} := by
  obtain ⟨J, hJ, hJq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hzJ : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ slicePreimage J U := by
    simpa [mem_slicePreimage_iff, hJq] using hq
  set α₀ : ℍ :=
    (2⁻¹ : ℝ) • (f (sliceEmbed J ⟨q.re, ‖q.im‖⟩) + f (sliceEmbed J (star ⟨q.re, ‖q.im‖⟩)))
  set β₀ : ℍ :=
    (2⁻¹ : ℝ) • (J * (f (sliceEmbed J (star ⟨q.re, ‖q.im‖⟩)) - f (sliceEmbed J ⟨q.re, ‖q.im‖⟩)))
  have hrep : ∀ I ∈ imaginaryUnitSphere, f (sliceEmbed I ⟨q.re, ‖q.im‖⟩) = α₀ + I * β₀ := by
    intro I hI
    have hzI : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ slicePreimage I U := by
      rwa [slicePreimage_eq_of_isAxiallySymmetric hsym hI hJ]
    simpa [α₀, β₀, mul_smul_comm] using
      leftSliceRegular_representation_formula hdom hsym hf hI hJ hzI
  by_cases hβ : β₀ = 0
  · by_cases hα : α₀ = 0
    · refine Or.inl fun p hp ↦ ?_
      obtain ⟨I, hI, rfl⟩ := mem_sAxialSphere_iff_exists_imaginaryUnitSphere.mp hp
      rw [hrep I hI, hα, hβ, mul_zero, add_zero]
    · refine Or.inr ?_
      have hemp : {p ∈ sAxialSphere q | f p = 0} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p ⟨hp, hfp⟩ ↦ by
          obtain ⟨I, hI, rfl⟩ := mem_sAxialSphere_iff_exists_imaginaryUnitSphere.mp hp
          rw [hrep I hI, hβ, mul_zero, add_zero] at hfp; exact hα hfp
      rw [hemp]; exact Set.subsingleton_empty
  · refine Or.inr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    obtain ⟨I₁, hI₁, rfl⟩ := mem_sAxialSphere_iff_exists_imaginaryUnitSphere.mp hp₁.1
    obtain ⟨I₂, hI₂, rfl⟩ := mem_sAxialSphere_iff_exists_imaginaryUnitSphere.mp hp₂.1
    have h₁ : α₀ + I₁ * β₀ = 0 := by rw [← hrep I₁ hI₁]; exact hp₁.2
    have h₂ : α₀ + I₂ * β₀ = 0 := by rw [← hrep I₂ hI₂]; exact hp₂.2
    rw [mul_right_cancel₀ hβ (add_left_cancel (h₁.trans h₂.symm))]

end RepresentationAndZeros

end Quaternion
