module

public import PaperLib.Analysis.Quaternion.SliceRegular.Extension

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Slice $\ast$-Product, Regular Conjugation, Symmetrization, and $\ast$-Inverses

This module develops the noncommutative algebra of quaternionic left slice-regular functions on
axially symmetric slice domains on top of `PaperLib.Analysis.Quaternion.SliceRegular.Extension`:

1. **Slice $\ast$-product (`Quaternion.sliceMul`)**:
   $(f \ast g)(q) = f(q)\,g(f(q)^{-1} q f(q))$ when $f(q) \ne 0$ and $0$ otherwise, with splitting
   formula along every orthogonal frame $(I, J)$, closure of left slice regularity, associativity,
   bilinearity, unit laws, axial-sphere norm bound $\|f \ast g(q)\| \le \|f(q)\| M$, and explicit
   non-pointwise / non-commutativity witnesses.
2. **Regular conjugate (`Quaternion.regularConj`), symmetrization (`Quaternion.sliceSymmetrize`),
   and $\ast$-inverse (`Quaternion.sliceInv`)**:
   canonical representation-formula conjugate $f^c(q) = \overline{\alpha(z)} + I_q
   \overline{\beta(z)}$ (satisfying $f^c(t) = \overline{f(t)}$ on $\mathbb{R}$), orthogonal
   splitting formulas, closure of left slice regularity, involutivity $(f^c)^c = f$, axial-sphere
   norm preservation $\exists p \in [q],\,\|f^c(q)\| = \|f(p)\|$, commutativity
   $f^c \ast f = f \ast f^c = f^s$, two-sided norm estimates for $f^c$ and $f^s$, slice regularity
   and two-sided inversion identities for $f^{-\ast}(q) = f^s(q)^{-1} f^c(q)$ on zero-free domains,
   and the quantitative estimate $\|f^{-\ast}(q)\| \le M / \delta^2$.

## Main declarations

- `Quaternion.sliceMul`: noncommutative slice $\ast$-product of quaternionic functions.
- `Quaternion.sliceMul_sliceEmbed`, `Quaternion.IsLeftSliceRegularOn.sliceMul`,
  `Quaternion.sliceMul_assoc`, `Quaternion.sliceMul_add`, `Quaternion.add_sliceMul`,
  `Quaternion.norm_sliceMul_le`: splitting formula, slice regularity, algebra laws, and norm bound
  for `Quaternion.sliceMul`.
- `Quaternion.regularConj`, `Quaternion.regularConj_sliceEmbed`,
  `Quaternion.IsLeftSliceRegularOn.regularConj`,
  `Quaternion.exists_mem_sAxialSphere_norm_regularConj_eq`, `Quaternion.norm_regularConj_le`,
  `Quaternion.le_norm_regularConj`: regular conjugate, slice regularity, and axial-sphere norm
  preservation.
- `Quaternion.sliceSymmetrize`, `Quaternion.sliceSymmetrize_sliceEmbed`,
  `Quaternion.sliceMul_regularConj_comm`, `Quaternion.IsLeftSliceRegularOn.sliceSymmetrize`,
  `Quaternion.norm_sliceSymmetrize_le`, `Quaternion.le_norm_sliceSymmetrize`: slice
  symmetrization $f^s = f \ast f^c$.
- `Quaternion.sliceInv`, `Quaternion.sliceInv_sliceEmbed`,
  `Quaternion.IsLeftSliceRegularOn.sliceInv`, `Quaternion.sliceMul_sliceInv`,
  `Quaternion.sliceInv_sliceMul`, `Quaternion.norm_sliceInv_le`: slice $\ast$-inverse
  $f^{-\ast}(q) = f^s(q)^{-1} f^c(q)$ and quantitative norm bound.

## References

* Amedeo Altavilla, Samuele Mongodi, *Slice regular functions as covering maps and global
  $\star$-roots*, arXiv:2109.06920 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology PaperLib.Quaternion
open scoped Quaternion RealInnerProductSpace

namespace Quaternion

/-! ### 1. Slice $\ast$-product -/

section SliceMul

/-- Noncommutative slice $\ast$-product of quaternionic functions:
$(f \ast g)(q) = f(q)\,g(f(q)^{-1} q f(q))$ (which automatically vanishes when $f(q) = 0$). -/
noncomputable def sliceMul (f g : ℍ → ℍ) (q : ℍ) : ℍ := f q * g ((f q)⁻¹ * q * f q)

/-- Definitional unfolding of `Quaternion.sliceMul`. -/
theorem sliceMul_def (f g : ℍ → ℍ) (q : ℍ) : sliceMul f g q = f q * g ((f q)⁻¹ * q * f q) := rfl

/-- `Quaternion.sliceMul f g q` vanishes whenever `f q = 0`. -/
theorem sliceMul_of_eq_zero {f g : ℍ → ℍ} {q : ℍ} (hq : f q = 0) : sliceMul f g q = 0 := by
  simp [sliceMul_def, hq]

/-- Zero is a left absorbing element for `Quaternion.sliceMul`. -/
@[simp]
theorem zero_sliceMul (g : ℍ → ℍ) (q : ℍ) : sliceMul (fun _ ↦ 0) g q = 0 := by simp [sliceMul_def]

/-- Zero is a right absorbing element for `Quaternion.sliceMul`. -/
@[simp]
theorem sliceMul_zero (f : ℍ → ℍ) (q : ℍ) : sliceMul f (fun _ ↦ 0) q = 0 := by simp [sliceMul_def]

/-- The constant function $1$ is a left identity for `Quaternion.sliceMul`. -/
@[simp]
theorem one_sliceMul (g : ℍ → ℍ) (q : ℍ) : sliceMul (fun _ ↦ 1) g q = g q := by simp [sliceMul_def]

/-- The constant function $1$ is a right identity for `Quaternion.sliceMul`. -/
@[simp]
theorem sliceMul_one (f : ℍ → ℍ) (q : ℍ) : sliceMul f (fun _ ↦ 1) q = f q := by simp [sliceMul_def]

/-- Right $\ast$-multiplication by a constant coincides with pointwise right multiplication. -/
theorem sliceMul_const_right (f : ℍ → ℍ) (c q : ℍ) : sliceMul f (fun _ ↦ c) q = f q * c := rfl

/-- Along the real axis $\mathbb{R} \subseteq \mathbb{H}$, `Quaternion.sliceMul` coincides with
pointwise multiplication. -/
@[simp, grind =]
theorem sliceMul_coe_real (f g : ℍ → ℍ) (t : ℝ) :
    sliceMul f g (t : ℍ) = f (t : ℍ) * g (t : ℍ) := by
  by_cases hq : f (t : ℍ) = 0
  · simp [sliceMul_def, hq]
  · rw [sliceMul_def, ← coe_commutes t (f (t : ℍ))⁻¹, mul_assoc, inv_mul_cancel₀ hq, mul_one]

/-- Left distributivity of `Quaternion.sliceMul` over pointwise addition. -/
theorem sliceMul_add (f g h : ℍ → ℍ) (q : ℍ) :
    sliceMul f (fun p ↦ g p + h p) q = sliceMul f g q + sliceMul f h q := by
  simp [sliceMul_def, mul_add]

/-- Left distributivity of `Quaternion.sliceMul` over pointwise subtraction. -/
theorem sliceMul_sub (f g h : ℍ → ℍ) (q : ℍ) :
    sliceMul f (fun p ↦ g p - h p) q = sliceMul f g q - sliceMul f h q := by
  simp [sliceMul_def, mul_sub]

/-- Right negation pulls out of `Quaternion.sliceMul`. -/
theorem sliceMul_neg (f g : ℍ → ℍ) (q : ℍ) :
    sliceMul f (fun p ↦ -g p) q = -sliceMul f g q := by simp [sliceMul_def]

/-- Left negation pulls out of `Quaternion.sliceMul`. -/
theorem neg_sliceMul (f g : ℍ → ℍ) (q : ℍ) :
    sliceMul (fun p ↦ -f p) g q = -sliceMul f g q := by simp [sliceMul_def]

/-- Right real scalar multiplication pulls out of `Quaternion.sliceMul`. -/
theorem sliceMul_real_smul (f g : ℍ → ℍ) (r : ℝ) (q : ℍ) :
    sliceMul f (fun p ↦ r • g p) q = r • sliceMul f g q := by simp [sliceMul_def]

/-- Left real scalar multiplication pulls out of `Quaternion.sliceMul`. -/
theorem real_smul_sliceMul (f g : ℍ → ℍ) (r : ℝ) (q : ℍ) :
    sliceMul (fun p ↦ r • f p) g q = r • sliceMul f g q := by
  by_cases hr : r = 0
  · simp [sliceMul_def, hr]
  · by_cases hq : f q = 0
    · simp [sliceMul_def, hq]
    · have hrf : r • f q ≠ 0 := smul_ne_zero hr hq
      have hconj : (r • f q)⁻¹ * q * (r • f q) = (f q)⁻¹ * q * f q := by
        have hinv : (r • f q)⁻¹ = r⁻¹ • (f q)⁻¹ := by
          rw [← coe_mul_eq_smul, mul_inv_rev, ← coe_inv, ← coe_commutes, coe_mul_eq_smul]
        rw [hinv, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
          mul_inv_cancel₀ hr, one_smul]
      rw [sliceMul_def, sliceMul_def, hconj, smul_mul_assoc]

/-- Left distributivity of `Quaternion.sliceMul` over finite sums. -/
theorem sliceMul_sum {ι : Type*} (s : Finset ι) (f : ℍ → ℍ) (g : ι → ℍ → ℍ) (q : ℍ) :
    sliceMul f (fun p ↦ ∑ i ∈ s, g i p) q = ∑ i ∈ s, sliceMul f (g i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha, sliceMul_add, ih]

private lemma inv_conj_mem_sAxialSphere {a : ℍ} (ha : a ≠ 0) (q : ℍ) :
    a⁻¹ * q * a ∈ sAxialSphere q := by
  rw [mem_sAxialSphere_iff_exists_isUnit_conj]
  refine ⟨(Units.mk0 a ha)⁻¹, ?_⟩
  simp [Units.val_inv_eq_inv_val]

private lemma mul_sliceEmbed_I {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (w : ℂ) :
    I * sliceEmbed I w = sliceEmbed I (Complex.I * w) := by
  rw [sliceEmbed_mul hI, sliceEmbed_I]

private lemma sliceEmbed_mul_I {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (w : ℂ) :
    sliceEmbed I w * I = sliceEmbed I (w * Complex.I) := by
  rw [sliceEmbed_mul hI, sliceEmbed_I]

/-- Axial-sphere norm bound for `Quaternion.sliceMul`: if $\|g(p)\| \le M$ on the axial
$2$-sphere $[q]$, then $\|(f \ast g)(q)\| \le \|f(q)\| M$. -/
theorem norm_sliceMul_le {f g : ℍ → ℍ} {q : ℍ} {M : ℝ}
    (hM : ∀ p ∈ sAxialSphere q, ‖g p‖ ≤ M) :
    ‖sliceMul f g q‖ ≤ ‖f q‖ * M := by
  by_cases hq : f q = 0
  · simp [sliceMul_of_eq_zero hq, hq]
  · rw [sliceMul_def, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ (inv_conj_mem_sAxialSphere hq q)) (norm_nonneg _)

/-- **Orthogonal splitting formula for `Quaternion.sliceMul`**: if $g$ is left slice regular on
an axially symmetric slice domain $U$ and $I, J \in \mathbb{S}$ satisfy $\langle I, J \rangle = 0$,
then for every $z \in U_I$,
$(f \ast g)(\iota_I(z)) = \iota_I(F(z) H(z) - G(z) \overline{K(\bar{z})}) +
\iota_I(F(z) K(z) + G(z) \overline{H(\bar{z})}) J$. -/
theorem sliceMul_sliceEmbed {U : Set ℍ} (hdom : IsSliceDomain U) (hsym : IsAxiallySymmetric U)
    (f : ℍ → ℍ) {g : ℍ → ℍ} (hg : IsLeftSliceRegularOn g U) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {z : ℂ} (hz : z ∈ slicePreimage I U) :
    sliceMul f g (sliceEmbed I z) =
      sliceEmbed I
        (sliceSplitFst f hI hJ hIJ z * sliceSplitFst g hI hJ hIJ z -
          sliceSplitSnd f hI hJ hIJ z * star (sliceSplitSnd g hI hJ hIJ (star z))) +
        sliceEmbed I
          (sliceSplitFst f hI hJ hIJ z * sliceSplitSnd g hI hJ hIJ z +
            sliceSplitSnd f hI hJ hIJ z * star (sliceSplitFst g hI hJ hIJ (star z))) * J := by
  set u : ℂ := sliceSplitFst f hI hJ hIJ z
  set v : ℂ := sliceSplitSnd f hI hJ hIJ z
  set a : ℍ := f (sliceEmbed I z)
  have ha_split : a = sliceEmbed I u + sliceEmbed I v * J :=
    (sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd f hI hJ hIJ z).symm
  by_cases ha : a = 0
  · have huv : u = 0 ∧ v = 0 := by
      have h0 : sliceEmbed I u + sliceEmbed I v * J = sliceEmbed I 0 + sliceEmbed I 0 * J := by
        simp [← ha_split, ha]
      exact (sliceEmbed_add_mul_eq_iff hI hJ hIJ).mp h0
    rw [sliceMul_of_eq_zero ha, huv.1, huv.2]
    simp
  · set L : ℍ := a⁻¹ * I * a
    have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
    have hJJ : J * J = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hJ
    have hL : L ∈ imaginaryUnitSphere := by
      rw [mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one]
      calc L * L = a⁻¹ * (I * (a * a⁻¹) * I) * a := by simp only [L, mul_assoc]
        _ = a⁻¹ * (I * I) * a := by rw [mul_inv_cancel₀ ha, mul_one, mul_assoc]
        _ = -1 := by rw [hII, mul_neg_one, neg_mul, inv_mul_cancel₀ ha]
    have hconj_q : a⁻¹ * sliceEmbed I z * a = sliceEmbed L z := by
      simpa [L, inv_inv] using conj_sliceEmbed_of_conj_eq (u := a⁻¹) (inv_ne_zero ha)
        (by simp) z
    have hzL : z ∈ slicePreimage L U :=
      (slicePreimage_eq_of_isAxiallySymmetric hsym hI hL) ▸ hz
    set g₁ : ℍ := g (sliceEmbed I z)
    set g₂ : ℍ := g (sliceEmbed I (star z))
    have hrep : g (sliceEmbed L z) =
        (2⁻¹ : ℝ) • (g₁ + g₂) + (2⁻¹ : ℝ) • (L * (I * (g₂ - g₁))) :=
      leftSliceRegular_representation_formula hdom hsym hg hL hI hzL
    have haL : a * L = I * a := by
      simp only [L, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    have hIaI : I * a * I = -sliceEmbed I u + sliceEmbed I v * J := by
      have hcomm : I * sliceEmbed I u = sliceEmbed I u * I := by
        rw [mul_sliceEmbed_I hI, sliceEmbed_mul_I hI, mul_comm]
      have hIJI : I * J * I = J := by
        rw [anticommute_of_mem_imaginaryUnitSphere_of_inner_eq_zero hI hJ hIJ, neg_mul,
          mul_assoc, hII, mul_neg_one, neg_neg]
      have hI_vJ : I * (sliceEmbed I v * J) * I = sliceEmbed I v * J := by
        have hcommv : I * sliceEmbed I v = sliceEmbed I v * I := by
          rw [mul_sliceEmbed_I hI, sliceEmbed_mul_I hI, mul_comm]
        calc I * (sliceEmbed I v * J) * I
            = (I * sliceEmbed I v) * J * I := by simp only [mul_assoc]
          _ = sliceEmbed I v * (I * J * I) := by rw [hcommv]; simp only [mul_assoc]
          _ = sliceEmbed I v * J := by rw [hIJI]
      rw [ha_split, mul_add, add_mul, hI_vJ, hcomm, mul_assoc, hII, mul_neg_one]
    have hmul_rep : a * g (sliceEmbed L z) = sliceEmbed I u * g₁ + sliceEmbed I v * J * g₂ := by
      have h2 : a * (L * (I * (g₂ - g₁))) = (I * a * I) * (g₂ - g₁) := by
        calc a * (L * (I * (g₂ - g₁)))
            = (a * L) * I * (g₂ - g₁) := by simp only [mul_assoc]
          _ = (I * a * I) * (g₂ - g₁) := by rw [haL]
      rw [hrep, mul_add, mul_smul_comm, mul_smul_comm, h2, hIaI, ha_split, ← smul_add]
      have halg : (sliceEmbed I u + sliceEmbed I v * J) * (g₁ + g₂) +
          (-sliceEmbed I u + sliceEmbed I v * J) * (g₂ - g₁) =
            (2 : ℝ) • (sliceEmbed I u * g₁ + sliceEmbed I v * J * g₂) := by
        rw [two_smul]
        simp only [add_mul, mul_add, mul_sub, neg_mul]
        abel
      rw [halg, smul_smul]
      norm_num
    have hg₁_split : g₁ = sliceEmbed I (sliceSplitFst g hI hJ hIJ z) +
        sliceEmbed I (sliceSplitSnd g hI hJ hIJ z) * J :=
      (sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd g hI hJ hIJ z).symm
    have hg₂_split : g₂ = sliceEmbed I (sliceSplitFst g hI hJ hIJ (star z)) +
        sliceEmbed I (sliceSplitSnd g hI hJ hIJ (star z)) * J :=
      (sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd g hI hJ hIJ (star z)).symm
    have hJ_embed : ∀ w : ℂ, J * sliceEmbed I w = sliceEmbed I (star w) * J := fun w ↦ by
      simpa using (sliceEmbed_mul_symm_of_inner_eq_zero hI hJ hIJ (star w)).symm
    rw [sliceMul_def, hconj_q, hmul_rep, hg₁_split, hg₂_split, mul_add, mul_add,
      ← mul_assoc (sliceEmbed I u), ← sliceEmbed_mul hI, ← sliceEmbed_mul hI,
      mul_assoc (sliceEmbed I v) J, hJ_embed,
      mul_assoc (sliceEmbed I v) J (sliceEmbed I (sliceSplitSnd g hI hJ hIJ (star z)) * J),
      ← mul_assoc J (sliceEmbed I (sliceSplitSnd g hI hJ hIJ (star z))) J, hJ_embed,
      mul_assoc (sliceEmbed I (star (sliceSplitSnd g hI hJ hIJ (star z)))) J J, hJJ,
      mul_neg_one, mul_neg, ← mul_assoc (sliceEmbed I v), ← sliceEmbed_mul hI,
      ← sliceEmbed_mul hI, sliceEmbed_sub, sliceEmbed_add, add_mul]
    abel

private lemma hasDerivAt_star_comp_star {F : ℂ → ℂ} {z f' : ℂ}
    (hF : HasDerivAt F f' (star z)) :
    HasDerivAt (fun w : ℂ ↦ star (F (star w))) (star f') z := by
  rw [hasDerivAt_iff_isLittleO] at hF ⊢
  have hcomp := hF.comp_tendsto (Complex.continuous_conj.continuousAt.tendsto (x := z))
  rw [Asymptotics.isLittleO_iff] at hcomp ⊢
  intro c hc
  filter_upwards [hcomp hc] with w hw
  have hL : ‖star (F (star w)) - star (F (star z)) - (w - z) • star f'‖ =
      ‖F (star w) - F (star z) - (star w - star z) • f'‖ := by
    rw [← Complex.norm_conj (F (star w) - F (star z) - (star w - star z) • f')]
    congr 1
    simp only [smul_eq_mul, Complex.star_def, map_sub, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  have hR : ‖w - z‖ = ‖star w - star z‖ := by
    rw [← Complex.norm_conj (w - z), Complex.star_def, map_sub]
  rw [hL, hR]
  exact hw

private lemma differentiableOn_star_comp_star {U : Set ℍ} (hopen : IsOpen U)
    (hsym : IsAxiallySymmetric U) {I : ℍ} (hI : I ∈ imaginaryUnitSphere)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (slicePreimage I U)) :
    DifferentiableOn ℂ (fun w : ℂ ↦ star (F (star w))) (slicePreimage I U) := by
  intro z hz
  have hopenI : IsOpen (slicePreimage I U) := isOpen_slicePreimage I hopen
  have hsz : star z ∈ slicePreimage I U := (star_mem_slicePreimage_iff hsym hI).mpr hz
  exact (hasDerivAt_star_comp_star (hF.differentiableAt (hopenI.mem_nhds hsz)).hasDerivAt
    ).differentiableAt.differentiableWithinAt

private lemma isLeftSliceRegularOn_of_sliceSplit_from_regular {U : Set ℍ} (hopen : IsOpen U)
    (hsym : IsAxiallySymmetric U) {f h : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    (hsplit : ∀ {I J : ℍ} (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere)
      (hIJ : ⟪I, J⟫ = 0),
      DifferentiableOn ℂ (sliceSplitFst f hI hJ hIJ) (slicePreimage I U) →
      DifferentiableOn ℂ (sliceSplitSnd f hI hJ hIJ) (slicePreimage I U) →
      DifferentiableOn ℂ (fun w ↦ star (sliceSplitFst f hI hJ hIJ (star w)))
        (slicePreimage I U) →
      ∃ A B : ℂ → ℂ, DifferentiableOn ℂ A (slicePreimage I U) ∧
        DifferentiableOn ℂ B (slicePreimage I U) ∧
        ∀ z ∈ slicePreimage I U, h (sliceEmbed I z) = sliceEmbed I (A z) + sliceEmbed I (B z) * J) :
    IsLeftSliceRegularOn h U := by
  intro I hI z hz
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  have hopenI : IsOpen (slicePreimage I U) := isOpen_slicePreimage I hopen
  obtain ⟨hF, hG⟩ := (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd
    f hI hJ hIJ hopenI).mp fun w hw ↦ hf hI hw
  have hFc := differentiableOn_star_comp_star hopen hsym hI hF
  obtain ⟨A, B, hA, hB, hEq⟩ := hsplit hI hJ hIJ hF hG hFc
  have hAz : DifferentiableAt ℂ A z := hA.differentiableAt (hopenI.mem_nhds hz)
  have hBz : DifferentiableAt ℂ B z := hB.differentiableAt (hopenI.mem_nhds hz)
  set h₀ : ℍ → ℍ := sliceExtend I (fun w ↦ sliceEmbed I (A w) + sliceEmbed I (B w) * J)
  have hh₀ : HasLeftSliceDerivAt h₀ I z (sliceEmbed I (deriv A z) + sliceEmbed I (deriv B z) * J) :=
    (hasLeftSliceDerivAt_iff_hasDerivAt_sliceSplit hI hJ hIJ
      (fun w ↦ sliceExtend_sliceEmbed hI _ w)).mpr ⟨hAz.hasDerivAt, hBz.hasDerivAt⟩
  refine ⟨_, hh₀.congr_of_eventuallyEq ?_⟩
  filter_upwards [hopenI.mem_nhds hz] with w hw
  dsimp only [h₀]
  rw [hEq w hw, sliceExtend_sliceEmbed hI]

/-- Closure of left slice regularity under the slice $\ast$-product on any axially symmetric
slice domain $U \subseteq \mathbb{H}$. -/
theorem IsLeftSliceRegularOn.sliceMul {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f g : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U) :
    IsLeftSliceRegularOn (sliceMul f g) U := by
  refine isLeftSliceRegularOn_of_sliceSplit_from_regular hdom.isOpen hsym hf
    fun {I _} hI hJ hIJ hF hG _ ↦ ?_
  have hopenI : IsOpen (slicePreimage I U) := isOpen_slicePreimage I hdom.isOpen
  obtain ⟨hH, hK⟩ := (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd
    g hI hJ hIJ hopenI).mp fun z hz ↦ hg hI hz
  have hHc := differentiableOn_star_comp_star hdom.isOpen hsym hI hH
  have hKc := differentiableOn_star_comp_star hdom.isOpen hsym hI hK
  exact ⟨_, _, (hF.mul hH).sub (hG.mul hKc), (hF.mul hK).add (hG.mul hHc),
    fun z hz ↦ sliceMul_sliceEmbed hdom hsym f hg hI hJ hIJ hz⟩

/-- Associativity of `Quaternion.sliceMul` for left slice-regular functions on an axially
symmetric slice domain $U$. -/
theorem sliceMul_assoc {U : Set ℍ} (hdom : IsSliceDomain U) (hsym : IsAxiallySymmetric U)
    {f g h : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U)
    (hh : IsLeftSliceRegularOn h U) {q : ℍ} (hq : q ∈ U) :
    sliceMul (sliceMul f g) h q = sliceMul f (sliceMul g h) q := by
  have h1 : IsLeftSliceRegularOn (sliceMul (sliceMul f g) h) U :=
    IsLeftSliceRegularOn.sliceMul hdom hsym (IsLeftSliceRegularOn.sliceMul hdom hsym hf hg) hh
  have h2 : IsLeftSliceRegularOn (sliceMul f (sliceMul g h)) U :=
    IsLeftSliceRegularOn.sliceMul hdom hsym hf (IsLeftSliceRegularOn.sliceMul hdom hsym hg hh)
  exact eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym h1 h2
    (fun t _ ↦ by simp [mul_assoc]) hq

/-- Right distributivity of `Quaternion.sliceMul` over pointwise addition when the right factor
is left slice regular on an axially symmetric slice domain $U$. -/
theorem add_sliceMul {U : Set ℍ} (hdom : IsSliceDomain U) (hsym : IsAxiallySymmetric U)
    (f g : ℍ → ℍ) {h : ℍ → ℍ} (hh : IsLeftSliceRegularOn h U) {q : ℍ} (hq : q ∈ U) :
    sliceMul (fun p ↦ f p + g p) h q = sliceMul f h q + sliceMul g h q := by
  obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  set z : ℂ := ⟨q.re, ‖q.im‖⟩
  have hz : z ∈ slicePreimage I U := by simpa [mem_slicePreimage_iff, z, hIq] using hq
  have hfst : sliceSplitFst (fun p ↦ f p + g p) hI hJ hIJ z =
      sliceSplitFst f hI hJ hIJ z + sliceSplitFst g hI hJ hIJ z := by
    apply Complex.ext <;> simp [sliceSplitFst_def, inner_add_left]
  have hsnd : sliceSplitSnd (fun p ↦ f p + g p) hI hJ hIJ z =
      sliceSplitSnd f hI hJ hIJ z + sliceSplitSnd g hI hJ hIJ z := by
    apply Complex.ext <;> simp [sliceSplitSnd_def, inner_add_left]
  rw [← hIq, sliceMul_sliceEmbed hdom hsym (fun p ↦ f p + g p) hh hI hJ hIJ hz,
    sliceMul_sliceEmbed hdom hsym f hh hI hJ hIJ hz,
    sliceMul_sliceEmbed hdom hsym g hh hI hJ hIJ hz, hfst, hsnd]
  simp only [add_mul, sliceEmbed_add, sliceEmbed_sub]
  abel

/-- Right distributivity of `Quaternion.sliceMul` over pointwise subtraction when the right factor
is left slice regular on an axially symmetric slice domain $U$. -/
theorem sub_sliceMul {U : Set ℍ} (hdom : IsSliceDomain U) (hsym : IsAxiallySymmetric U)
    (f g : ℍ → ℍ) {h : ℍ → ℍ} (hh : IsLeftSliceRegularOn h U) {q : ℍ} (hq : q ∈ U) :
    sliceMul (fun p ↦ f p - g p) h q = sliceMul f h q - sliceMul g h q := by
  have hfun : (fun p ↦ f p - g p) = fun p ↦ f p + (-g p) := funext fun p ↦ sub_eq_add_neg _ _
  rw [hfun, add_sliceMul hdom hsym f (fun p ↦ -g p) hh hq, neg_sliceMul, sub_eq_add_neg]

/-- Right distributivity of `Quaternion.sliceMul` over finite sums when the right factor is left
slice regular on an axially symmetric slice domain $U$. -/
theorem sum_sliceMul {ι : Type*} (s : Finset ι) {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) (f : ι → ℍ → ℍ) {h : ℍ → ℍ}
    (hh : IsLeftSliceRegularOn h U) {q : ℍ} (hq : q ∈ U) :
    sliceMul (fun p ↦ ∑ i ∈ s, f i p) h q = ∑ i ∈ s, sliceMul (f i) h q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [add_sliceMul hdom hsym (f a) (fun p ↦ ∑ i ∈ s, f i p) hh hq, ih]

/-- Non-tautology witness: the slice $\ast$-product of $q \mapsto q \mathbf{j}$ and $q \mapsto q$
differs from their pointwise product at $q = \mathbf{i}$. -/
theorem sliceMul_ne_mul_witness :
    sliceMul (fun q : ℍ ↦ q * ⟨0, 0, 1, 0⟩) (fun q : ℍ ↦ q) ⟨0, 1, 0, 0⟩ ≠
      ((⟨0, 1, 0, 0⟩ : ℍ) * ⟨0, 0, 1, 0⟩) * ⟨0, 1, 0, 0⟩ := by
  have hk : (⟨0, 1, 0, 0⟩ : ℍ) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by ext <;> simp
  have hinv : (⟨0, 0, 0, 1⟩ : ℍ)⁻¹ = -⟨0, 0, 0, 1⟩ :=
    inv_eq_neg_of_mem_imaginaryUnitSphere imK_mem_imaginaryUnitSphere
  rw [sliceMul_def, hk, hinv]
  intro heq
  have hJ := congrArg QuaternionAlgebra.imJ heq
  norm_num at hJ

/-- Non-commutativity witness for `Quaternion.sliceMul`. -/
theorem sliceMul_not_comm_witness :
    sliceMul (fun q : ℍ ↦ q * ⟨0, 1, 0, 0⟩) (fun q : ℍ ↦ q * ⟨0, 0, 1, 0⟩) 1 ≠
      sliceMul (fun q : ℍ ↦ q * ⟨0, 0, 1, 0⟩) (fun q : ℍ ↦ q * ⟨0, 1, 0, 0⟩) 1 := by
  rw [show (1 : ℍ) = ((1 : ℝ) : ℍ) by simp, sliceMul_coe_real, sliceMul_coe_real]
  intro heq
  have hK := congrArg QuaternionAlgebra.imK heq
  norm_num at hK

end SliceMul

/-! ### 2. Regular conjugate, symmetrization, and $\ast$-inverse -/

section RegularConjAndInv

/-- Canonical regular conjugate $f^c : \mathbb{H} \to \mathbb{H}$ of $f$,
defined via the representation-formula components along $\mathbf{i} = \langle 0, 1, 0, 0 \rangle$
as $f^c(q) = \overline{\alpha(z)} + I_q \overline{\beta(z)}$. On $\mathbb{R}$,
$f^c(t) = \overline{f(t)}$. -/
noncomputable def regularConj (f : ℍ → ℍ) (q : ℍ) : ℍ :=
  let I₀ : ℍ := ⟨0, 1, 0, 0⟩
  let z : ℂ := ⟨q.re, ‖q.im‖⟩
  let Iq : ℍ := ‖q.im‖⁻¹ • q.im
  let α : ℍ := (2⁻¹ : ℝ) • (f (sliceEmbed I₀ z) + f (sliceEmbed I₀ (star z)))
  let β : ℍ := (2⁻¹ : ℝ) • (I₀ * (f (sliceEmbed I₀ (star z)) - f (sliceEmbed I₀ z)))
  star α + Iq * star β

/-- Definitional unfolding of `Quaternion.regularConj`. -/
theorem regularConj_def (f : ℍ → ℍ) (q : ℍ) :
    regularConj f q =
      star ((2⁻¹ : ℝ) •
          (f (sliceEmbed ⟨0, 1, 0, 0⟩ ⟨q.re, ‖q.im‖⟩) +
            f (sliceEmbed ⟨0, 1, 0, 0⟩ (star ⟨q.re, ‖q.im‖⟩)))) +
        (‖q.im‖⁻¹ • q.im) *
          star ((2⁻¹ : ℝ) • ((⟨0, 1, 0, 0⟩ : ℍ) *
            (f (sliceEmbed ⟨0, 1, 0, 0⟩ (star ⟨q.re, ‖q.im‖⟩)) -
              f (sliceEmbed ⟨0, 1, 0, 0⟩ ⟨q.re, ‖q.im‖⟩)))) :=
  rfl

/-- Along the real axis $\mathbb{R} \subseteq \mathbb{H}$, `Quaternion.regularConj f` coincides
with pointwise quaternionic conjugation. -/
@[simp, grind =]
theorem regularConj_coe_real (f : ℍ → ℍ) (t : ℝ) :
    regularConj f (t : ℍ) = star (f (t : ℍ)) := by
  have hz : (⟨(t : ℍ).re, ‖(t : ℍ).im‖⟩ : ℂ) = (t : ℂ) := Complex.ext rfl (by simp)
  rw [regularConj_def, hz]
  simp only [Quaternion.im, im_coe, smul_zero, zero_mul, add_zero, Complex.star_def,
    Complex.conj_ofReal, sliceEmbed_coe_real, ← two_smul ℝ, smul_smul]
  norm_num

/-- The regular conjugate of a constant function $q \mapsto c$ is $q \mapsto \bar{c}$. -/
@[simp]
theorem regularConj_const (c q : ℍ) : regularConj (fun _ ↦ c) q = star c := by
  simp only [regularConj_def, sub_self, mul_zero, smul_zero, star_zero, add_zero,
    ← two_smul ℝ, smul_smul]
  norm_num

private lemma regularConj_sliceEmbed_imI (f : ℍ → ℍ) {K : ℍ} (hK : K ∈ imaginaryUnitSphere)
    (w : ℂ) :
    regularConj f (sliceEmbed K w) =
      star ((2⁻¹ : ℝ) • (f (sliceEmbed ⟨0, 1, 0, 0⟩ w) + f (sliceEmbed ⟨0, 1, 0, 0⟩ (star w)))) +
        K * star ((2⁻¹ : ℝ) • ((⟨0, 1, 0, 0⟩ : ℍ) *
          (f (sliceEmbed ⟨0, 1, 0, 0⟩ (star w)) - f (sliceEmbed ⟨0, 1, 0, 0⟩ w)))) := by
  set I₀ : ℍ := ⟨0, 1, 0, 0⟩
  set α : ℂ → ℍ := fun u ↦ (2⁻¹ : ℝ) • (f (sliceEmbed I₀ u) + f (sliceEmbed I₀ (star u)))
  set β : ℂ → ℍ := fun u ↦ (2⁻¹ : ℝ) • (I₀ * (f (sliceEmbed I₀ (star u)) - f (sliceEmbed I₀ u)))
  have hpos : ∀ {L : ℍ}, L ∈ imaginaryUnitSphere → ∀ {u : ℂ}, 0 < u.im →
      regularConj f (sliceEmbed L u) = star (α u) + L * star (β u) := by
    intro L hL u hu
    have him : (sliceEmbed L u).im = u.im • L := im_sliceEmbed hL u
    have hnorm : ‖(sliceEmbed L u).im‖ = u.im := by
      rw [him, norm_smul, norm_eq_one_of_mem_imaginaryUnitSphere hL, mul_one,
        Real.norm_eq_abs, abs_of_pos hu]
    have hcoord : (⟨(sliceEmbed L u).re, ‖(sliceEmbed L u).im‖⟩ : ℂ) = u :=
      Complex.ext (by simp [re_sliceEmbed hL]) (by simp [hnorm])
    have hunit : ‖(sliceEmbed L u).im‖⁻¹ • (sliceEmbed L u).im = L := by
      rw [hnorm, him, smul_smul, inv_mul_cancel₀ hu.ne', one_smul]
    simp only [regularConj_def, hcoord, hunit, α, β, I₀]
  rcases lt_trichotomy w.im 0 with hwlt | hw0 | hwgt
  · have hsw : 0 < (star w).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
    have hαs : α (star w) = α w := by simp [α, add_comm]
    have hβs : β (star w) = -β w := by
      simp only [β, star_star, ← neg_sub (f (sliceEmbed I₀ (star w))) (f (sliceEmbed I₀ w)),
        mul_neg, smul_neg]
    calc regularConj f (sliceEmbed K w)
        = regularConj f (sliceEmbed (-K) (star w)) := by rw [sliceEmbed_neg_left, star_star]
      _ = star (α (star w)) + (-K) * star (β (star w)) :=
          hpos (neg_mem_imaginaryUnitSphere_iff.mpr hK) hsw
      _ = star (α w) + K * star (β w) := by rw [hαs, hβs, star_neg, neg_mul_neg]
  · have him0 : (sliceEmbed K w).im = 0 := by simp [im_sliceEmbed hK, hw0]
    have hw_eq : (w.re : ℂ) = w := Complex.ext rfl (by simp [hw0])
    have hstar_w : star w = w := by rw [← hw_eq]; simp
    have hcoord : (⟨(sliceEmbed K w).re, ‖(sliceEmbed K w).im‖⟩ : ℂ) = w :=
      Complex.ext (by simp [re_sliceEmbed hK]) (by simp [him0, hw0])
    rw [regularConj_def, hcoord, him0, hstar_w]
    simp only [smul_zero, add_zero, sub_self, mul_zero, star_zero]
    rfl
  · exact hpos hK hwgt

private lemma representation_coeff_indep {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {I J : ℍ} (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ slicePreimage I U) :
    (2⁻¹ : ℝ) • (f (sliceEmbed J z) + f (sliceEmbed J (star z))) =
      (2⁻¹ : ℝ) • (f (sliceEmbed I z) + f (sliceEmbed I (star z))) ∧
    (2⁻¹ : ℝ) • (J * (f (sliceEmbed J (star z)) - f (sliceEmbed J z))) =
      (2⁻¹ : ℝ) • (I * (f (sliceEmbed I (star z)) - f (sliceEmbed I z))) := by
  set α : ℍ := (2⁻¹ : ℝ) • (f (sliceEmbed J z) + f (sliceEmbed J (star z)))
  set β : ℍ := (2⁻¹ : ℝ) • (J * (f (sliceEmbed J (star z)) - f (sliceEmbed J z)))
  have h1 : f (sliceEmbed I z) = α + I * β := by
    simpa [α, β, mul_smul_comm] using
      leftSliceRegular_representation_formula hdom hsym hf hI hJ hz
  have hsz : star z ∈ slicePreimage I U := (star_mem_slicePreimage_iff hsym hI).mpr hz
  have h2 : f (sliceEmbed I (star z)) = α - I * β := by
    have hrep := leftSliceRegular_representation_formula hdom hsym hf hI hJ hsz
    rw [star_star, add_comm (f (sliceEmbed J (star z))) (f (sliceEmbed J z)),
      ← neg_sub (f (sliceEmbed J (star z))) (f (sliceEmbed J z)), mul_neg, mul_neg,
      smul_neg, ← sub_eq_add_neg] at hrep
    simpa [α, β, mul_smul_comm] using hrep
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  constructor
  · rw [h1, h2]
    have hsum : α + I * β + (α - I * β) = (2 : ℝ) • α := by rw [two_smul]; abel
    rw [hsum, smul_smul]; norm_num
  · rw [h1, h2]
    have hdiff : α - I * β - (α + I * β) = -((2 : ℝ) • (I * β)) := by rw [two_smul]; abel
    rw [hdiff, mul_neg, mul_smul_comm, ← mul_assoc, hII, neg_one_mul]
    simp only [smul_neg, neg_neg, smul_smul]
    norm_num

/-- **Orthogonal splitting formula for `Quaternion.regularConj`**: for left slice-regular $f$ on
an axially symmetric slice domain $U$ and orthogonal $I, J \in \mathbb{S}$,
$f^c(\iota_I(z)) = \iota_I(\overline{F(\bar{z})}) - \iota_I(G(z)) J$. -/
theorem regularConj_sliceEmbed {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {I J : ℍ} (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {z : ℂ} (hz : z ∈ slicePreimage I U) :
    regularConj f (sliceEmbed I z) =
      sliceEmbed I (star (sliceSplitFst f hI hJ hIJ (star z))) -
        sliceEmbed I (sliceSplitSnd f hI hJ hIJ z) * J := by
  have hind := representation_coeff_indep hdom hsym hf hI imI_mem_imaginaryUnitSphere hz
  rw [regularConj_sliceEmbed_imI f hI z, hind.1, hind.2]
  set F₁ : ℂ := sliceSplitFst f hI hJ hIJ z
  set F₂ : ℂ := sliceSplitFst f hI hJ hIJ (star z)
  set G₁ : ℂ := sliceSplitSnd f hI hJ hIJ z
  set G₂ : ℂ := sliceSplitSnd f hI hJ hIJ (star z)
  have hf1 : f (sliceEmbed I z) = sliceEmbed I F₁ + sliceEmbed I G₁ * J :=
    (sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd f hI hJ hIJ z).symm
  have hf2 : f (sliceEmbed I (star z)) = sliceEmbed I F₂ + sliceEmbed I G₂ * J :=
    (sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd f hI hJ hIJ (star z)).symm
  have hstar_mulJ : ∀ w : ℂ, star (sliceEmbed I w * J) = -(sliceEmbed I w * J) := fun w ↦ by
    rw [star_mul, star_eq_neg_of_mem_imaginaryUnitSphere hJ, star_sliceEmbed hI, neg_mul,
      ← sliceEmbed_mul_symm_of_inner_eq_zero hI hJ hIJ w]
  have hI_embed : ∀ w : ℂ, I * sliceEmbed I w = sliceEmbed I (Complex.I * w) :=
    fun w ↦ mul_sliceEmbed_I hI w
  rw [hf1, hf2]
  have hα : star ((2⁻¹ : ℝ) •
      (sliceEmbed I F₁ + sliceEmbed I G₁ * J + (sliceEmbed I F₂ + sliceEmbed I G₂ * J))) =
      (2⁻¹ : ℝ) • (sliceEmbed I (star F₁ + star F₂) - sliceEmbed I (G₁ + G₂) * J) := by
    rw [star_smul, star_add, star_add, star_add, star_sliceEmbed hI, star_sliceEmbed hI,
      hstar_mulJ, hstar_mulJ, sliceEmbed_add, sliceEmbed_add, add_mul]
    congr 1; abel
  have hβ_inner : I * (sliceEmbed I F₂ + sliceEmbed I G₂ * J -
      (sliceEmbed I F₁ + sliceEmbed I G₁ * J)) =
      sliceEmbed I (Complex.I * (F₂ - F₁)) + sliceEmbed I (Complex.I * (G₂ - G₁)) * J := by
    have hdiff : sliceEmbed I F₂ + sliceEmbed I G₂ * J -
        (sliceEmbed I F₁ + sliceEmbed I G₁ * J) =
        sliceEmbed I (F₂ - F₁) + sliceEmbed I (G₂ - G₁) * J := by
      rw [sliceEmbed_sub, sliceEmbed_sub, sub_mul]; abel
    rw [hdiff, mul_add, ← mul_assoc, hI_embed, hI_embed]
  have hβ : I * star ((2⁻¹ : ℝ) • (I * (sliceEmbed I F₂ + sliceEmbed I G₂ * J -
      (sliceEmbed I F₁ + sliceEmbed I G₁ * J)))) =
      (2⁻¹ : ℝ) • (sliceEmbed I (star F₂ - star F₁) + sliceEmbed I (G₂ - G₁) * J) := by
    rw [hβ_inner, star_smul, star_add, star_sliceEmbed hI, hstar_mulJ, mul_smul_comm, mul_add,
      mul_neg, ← mul_assoc, hI_embed, hI_embed]
    have h1 : Complex.I * star (Complex.I * (F₂ - F₁)) = star F₂ - star F₁ := by
      simp [← mul_assoc]
    have h2 : Complex.I * (Complex.I * (G₂ - G₁)) = -(G₂ - G₁) := by
      simp [← mul_assoc]
    rw [h1, h2, sliceEmbed_neg, neg_mul, neg_neg]
  rw [hα, hβ, ← smul_add]
  have hcomb : sliceEmbed I (star F₁ + star F₂) - sliceEmbed I (G₁ + G₂) * J +
      (sliceEmbed I (star F₂ - star F₁) + sliceEmbed I (G₂ - G₁) * J) =
      (2 : ℝ) • (sliceEmbed I (star F₂) - sliceEmbed I G₁ * J) := by
    rw [two_smul, sliceEmbed_add, sliceEmbed_add, sliceEmbed_sub, sliceEmbed_sub,
      add_mul, sub_mul]
    abel
  rw [hcomb, smul_smul]
  norm_num

/-- Closure of left slice regularity under `Quaternion.regularConj` on any axially symmetric
slice domain $U \subseteq \mathbb{H}$. -/
theorem IsLeftSliceRegularOn.regularConj {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) :
    IsLeftSliceRegularOn (regularConj f) U :=
  isLeftSliceRegularOn_of_sliceSplit_from_regular hdom.isOpen hsym hf fun hI hJ hIJ _ hG hFc ↦
    ⟨_, _, hFc, hG.neg, fun z hz ↦ by
      rw [regularConj_sliceEmbed hdom hsym hf hI hJ hIJ hz, Pi.neg_apply, sliceEmbed_neg, neg_mul,
        sub_eq_add_neg]⟩

/-- Involutivity of `Quaternion.regularConj`: $(f^c)^c = f$ on any axially symmetric slice domain
$U \subseteq \mathbb{H}$. -/
theorem regularConj_regularConj {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) : regularConj (regularConj f) q = f q :=
  eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym
    (IsLeftSliceRegularOn.regularConj hdom hsym (IsLeftSliceRegularOn.regularConj hdom hsym hf)) hf
    (fun t _ ↦ by simp) hq

/-- Axial-sphere norm preservation of `Quaternion.regularConj`: for every $q \in U$, there exists
$p \in [q]$ such that $\|f^c(q)\| = \|f(p)\|$. -/
theorem exists_mem_sAxialSphere_norm_regularConj_eq {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) : ∃ p ∈ sAxialSphere q, ‖regularConj f q‖ = ‖f p‖ := by
  obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  set z : ℂ := ⟨q.re, ‖q.im‖⟩
  set I₀ : ℍ := ⟨0, 1, 0, 0⟩
  have hI₀ : I₀ ∈ imaginaryUnitSphere := imI_mem_imaginaryUnitSphere
  set α : ℍ := (2⁻¹ : ℝ) • (f (sliceEmbed I₀ z) + f (sliceEmbed I₀ (star z)))
  set β : ℍ := (2⁻¹ : ℝ) • (I₀ * (f (sliceEmbed I₀ (star z)) - f (sliceEmbed I₀ z)))
  have hfc : regularConj f q = star α + I * star β := by
    rw [← hIq]
    exact regularConj_sliceEmbed_imI f hI z
  have hnorm_fc : ‖regularConj f q‖ = ‖α - β * I‖ := by
    rw [hfc, ← norm_star, star_add, star_star, star_mul, star_star,
      star_eq_neg_of_mem_imaginaryUnitSphere hI, mul_neg, ← sub_eq_add_neg]
  have hrep : ∀ K ∈ imaginaryUnitSphere, f (sliceEmbed K z) = α + K * β := by
    intro K hK
    have hzK : z ∈ slicePreimage K U := by
      have hzI : z ∈ slicePreimage I U := by simpa [mem_slicePreimage_iff, z, hIq] using hq
      rwa [slicePreimage_eq_of_isAxiallySymmetric hsym hK hI]
    simpa [α, β, I₀, mul_smul_comm] using
      leftSliceRegular_representation_formula hdom hsym hf hK hI₀ hzK
  by_cases hβ : β = 0
  · refine ⟨q, self_mem_sAxialSphere q, ?_⟩
    rw [hnorm_fc, ← hIq, hrep I hI, hβ]
    simp
  · set K : ℍ := -(β * I * β⁻¹)
    have hK : K ∈ imaginaryUnitSphere := by
      rw [mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one]
      have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
      calc K * K = β * (I * (β⁻¹ * β) * I) * β⁻¹ := by simp only [K, neg_mul_neg, mul_assoc]
        _ = β * (I * I) * β⁻¹ := by rw [inv_mul_cancel₀ hβ, mul_one, mul_assoc]
        _ = -1 := by rw [hII, mul_neg_one, neg_mul, mul_inv_cancel₀ hβ]
    refine ⟨sliceEmbed K z, sliceEmbed_re_norm_im_mem_sAxialSphere hK q, ?_⟩
    rw [hnorm_fc, hrep K hK]
    have hKβ : K * β = -(β * I) := by
      simp only [K, neg_mul, mul_assoc, inv_mul_cancel₀ hβ, mul_one]
    rw [hKβ, ← sub_eq_add_neg]

/-- Upper norm estimate for `Quaternion.regularConj` on an axial $2$-sphere. -/
theorem norm_regularConj_le {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) {M : ℝ} (hM : ∀ p ∈ sAxialSphere q, ‖f p‖ ≤ M) :
    ‖regularConj f q‖ ≤ M := by
  obtain ⟨p, hp, hnorm⟩ := exists_mem_sAxialSphere_norm_regularConj_eq hdom hsym hf hq
  rw [hnorm]
  exact hM p hp

/-- Lower norm estimate for `Quaternion.regularConj` on an axial $2$-sphere. -/
theorem le_norm_regularConj {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) {δ : ℝ} (hδ : ∀ p ∈ sAxialSphere q, δ ≤ ‖f p‖) :
    δ ≤ ‖regularConj f q‖ := by
  obtain ⟨p, hp, hnorm⟩ := exists_mem_sAxialSphere_norm_regularConj_eq hdom hsym hf hq
  rw [hnorm]
  exact hδ p hp

/-- Non-tautology witness: the regular conjugate of $q \mapsto q$ is not pointwise conjugation
at $q = \mathbf{i}$. -/
theorem regularConj_id_ne_star_imI :
    regularConj (fun q : ℍ ↦ q) ⟨0, 1, 0, 0⟩ ≠ star (⟨0, 1, 0, 0⟩ : ℍ) := by
  have h1 : regularConj (fun q : ℍ ↦ q) ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ := by
    have hI := imI_mem_imaginaryUnitSphere
    have hJ := imJ_mem_imaginaryUnitSphere
    have hIJ : ⟪(⟨0, 1, 0, 0⟩ : ℍ), ⟨0, 0, 1, 0⟩⟫ = 0 := by simp [inner_def]
    have h := regularConj_sliceEmbed isSliceDomain_univ isAxiallySymmetric_univ
      (isLeftSliceRegularOn_id Set.univ) hI hJ hIJ (z := Complex.I) (Set.mem_univ _)
    have hfst : sliceSplitFst (fun q : ℍ ↦ q) hI hJ hIJ (star Complex.I) = star Complex.I := by
      apply Complex.ext <;> simp [sliceSplitFst_def, sliceEmbed_def, inner_def]
    have hsnd : sliceSplitSnd (fun q : ℍ ↦ q) hI hJ hIJ Complex.I = 0 := by
      apply Complex.ext <;> simp [sliceSplitSnd_def, sliceEmbed_def, inner_def]
    rw [hfst, hsnd, star_star, sliceEmbed_I, sliceEmbed_zero, zero_mul, sub_zero] at h
    exact h
  rw [h1]
  intro heq
  have hI := congrArg QuaternionAlgebra.imI heq
  norm_num at hI

/-- Symmetrization $f^s := f \ast f^c$ of a quaternionic function
$f : \mathbb{H} \to \mathbb{H}$. -/
noncomputable def sliceSymmetrize (f : ℍ → ℍ) : ℍ → ℍ :=
  sliceMul f (regularConj f)

/-- Definitional unfolding of `Quaternion.sliceSymmetrize`. -/
theorem sliceSymmetrize_def (f : ℍ → ℍ) :
    sliceSymmetrize f = sliceMul f (regularConj f) :=
  rfl

private lemma mul_star_eq_coe_normSq (q : ℍ) : q * star q = ((normSq q : ℝ) : ℍ) := by
  ext
  · simp only [re_mul, re_star, imI_star, imJ_star, imK_star, re_coe, normSq_def']
    ring
  · simp only [imI_mul, re_star, imI_star, imJ_star, imK_star, imI_coe]; ring
  · simp only [imJ_mul, re_star, imI_star, imJ_star, imK_star, imJ_coe]; ring
  · simp only [imK_mul, re_star, imI_star, imJ_star, imK_star, imK_coe]; ring

private lemma star_mul_eq_coe_normSq (q : ℍ) : star q * q = ((normSq q : ℝ) : ℍ) := by
  ext
  · simp only [re_mul, re_star, imI_star, imJ_star, imK_star, re_coe, normSq_def']
    ring
  · simp only [imI_mul, re_star, imI_star, imJ_star, imK_star, imI_coe]; ring
  · simp only [imJ_mul, re_star, imI_star, imJ_star, imK_star, imJ_coe]; ring
  · simp only [imK_mul, re_star, imI_star, imJ_star, imK_star, imK_coe]; ring

/-- Along the real axis $\mathbb{R} \subseteq \mathbb{H}$, `Quaternion.sliceSymmetrize f` equals
the squared norm $\|f(t)\|^2 = \mathrm{normSq}(f(t))$. -/
@[simp, grind =]
theorem sliceSymmetrize_coe_real (f : ℍ → ℍ) (t : ℝ) :
    sliceSymmetrize f (t : ℍ) = ((normSq (f (t : ℍ)) : ℝ) : ℍ) := by
  rw [sliceSymmetrize_def, sliceMul_coe_real, regularConj_coe_real, mul_star_eq_coe_normSq]

/-- **Slice-preserving splitting formula for `Quaternion.sliceSymmetrize`**: for left slice-regular
$f$ on an axially symmetric slice domain $U$ and orthogonal $I, J \in \mathbb{S}$,
$f^s(\iota_I(z)) = \iota_I(F(z) \overline{F(\bar{z})} + G(z) \overline{G(\bar{z})})$. -/
theorem sliceSymmetrize_sliceEmbed {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {I J : ℍ} (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {z : ℂ} (hz : z ∈ slicePreimage I U) :
    sliceSymmetrize f (sliceEmbed I z) =
      sliceEmbed I
        (sliceSplitFst f hI hJ hIJ z * star (sliceSplitFst f hI hJ hIJ (star z)) +
          sliceSplitSnd f hI hJ hIJ z * star (sliceSplitSnd f hI hJ hIJ (star z))) := by
  have hfc : IsLeftSliceRegularOn (regularConj f) U :=
    IsLeftSliceRegularOn.regularConj hdom hsym hf
  have hsz : star z ∈ slicePreimage I U := (star_mem_slicePreimage_iff hsym hI).mpr hz
  have hsplit_fc : ∀ w ∈ slicePreimage I U,
      sliceSplitFst (regularConj f) hI hJ hIJ w = star (sliceSplitFst f hI hJ hIJ (star w)) ∧
      sliceSplitSnd (regularConj f) hI hJ hIJ w = -sliceSplitSnd f hI hJ hIJ w := by
    intro w hw
    have h1 := regularConj_sliceEmbed hdom hsym hf hI hJ hIJ hw
    rw [← sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd (regularConj f) hI hJ hIJ w,
      sub_eq_add_neg, ← neg_mul, ← sliceEmbed_neg] at h1
    exact (sliceEmbed_add_mul_eq_iff hI hJ hIJ).mp h1
  obtain ⟨hH, hK⟩ := hsplit_fc z hz
  obtain ⟨hHs, hKs⟩ := hsplit_fc (star z) hsz
  rw [sliceSymmetrize_def, sliceMul_sliceEmbed hdom hsym f hfc hI hJ hIJ hz, hH, hK, hHs, hKs]
  have h1 : sliceSplitFst f hI hJ hIJ z * star (sliceSplitFst f hI hJ hIJ (star z)) -
      sliceSplitSnd f hI hJ hIJ z * star (-sliceSplitSnd f hI hJ hIJ (star z)) =
      sliceSplitFst f hI hJ hIJ z * star (sliceSplitFst f hI hJ hIJ (star z)) +
        sliceSplitSnd f hI hJ hIJ z * star (sliceSplitSnd f hI hJ hIJ (star z)) := by
    rw [star_neg, mul_neg, sub_neg_eq_add]
  have h2 : sliceSplitFst f hI hJ hIJ z * -sliceSplitSnd f hI hJ hIJ z +
      sliceSplitSnd f hI hJ hIJ z * star (star (sliceSplitFst f hI hJ hIJ (star (star z)))) =
      0 := by
    rw [star_star, star_star, mul_neg, mul_comm (sliceSplitSnd f hI hJ hIJ z)]
    ring
  rw [h1, h2, sliceEmbed_zero, zero_mul, add_zero]

/-- Closure of left slice regularity under `Quaternion.sliceSymmetrize` on any axially symmetric
slice domain $U \subseteq \mathbb{H}$. -/
theorem IsLeftSliceRegularOn.sliceSymmetrize {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) :
    IsLeftSliceRegularOn (sliceSymmetrize f) U :=
  IsLeftSliceRegularOn.sliceMul hdom hsym hf (IsLeftSliceRegularOn.regularConj hdom hsym hf)

/-- Commutativity of $f$ and $f^c$ under the slice $\ast$-product: $f^c \ast f = f \ast f^c = f^s$
on any axially symmetric slice domain $U \subseteq \mathbb{H}$. -/
theorem sliceMul_regularConj_comm {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) : sliceMul (regularConj f) f q = sliceSymmetrize f q :=
  eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym
    (IsLeftSliceRegularOn.sliceMul hdom hsym (IsLeftSliceRegularOn.regularConj hdom hsym hf) hf)
    (IsLeftSliceRegularOn.sliceSymmetrize hdom hsym hf)
    (fun t _ ↦ by
      rw [sliceMul_coe_real, regularConj_coe_real, sliceSymmetrize_coe_real,
        star_mul_eq_coe_normSq]) hq

/-- Left $\ast$-multiplication by `Quaternion.sliceSymmetrize f` coincides with pointwise left
multiplication because $f^s$ is slice-preserving. -/
theorem sliceSymmetrize_sliceMul {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    (g : ℍ → ℍ) {q : ℍ} (hq : q ∈ U) :
    sliceMul (sliceSymmetrize f) g q = sliceSymmetrize f q * g q := by
  by_cases hs : sliceSymmetrize f q = 0
  · rw [sliceMul_of_eq_zero hs, hs, zero_mul]
  · obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
    obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
    set z : ℂ := ⟨q.re, ‖q.im‖⟩
    have hz : z ∈ slicePreimage I U := by simpa [mem_slicePreimage_iff, z, hIq] using hq
    set w : ℂ := sliceSplitFst f hI hJ hIJ z * star (sliceSplitFst f hI hJ hIJ (star z)) +
      sliceSplitSnd f hI hJ hIJ z * star (sliceSplitSnd f hI hJ hIJ (star z))
    have hsw : sliceSymmetrize f q = sliceEmbed I w := by
      rw [← hIq]; exact sliceSymmetrize_sliceEmbed hdom hsym hf hI hJ hIJ hz
    have hw0 : w ≠ 0 := fun h0 ↦ hs (by simp [hsw, h0])
    have hconj : (sliceSymmetrize f q)⁻¹ * q * sliceSymmetrize f q = q := by
      rw [hsw, ← hIq, ← sliceEmbed_inv hI, ← sliceEmbed_mul hI, ← sliceEmbed_mul hI,
        mul_comm w⁻¹ z, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
    rw [sliceMul_def, hconj]

/-- If $f$ does not vanish on the axial $2$-sphere $[q] \subseteq U$, then $f^s(q) \ne 0$. -/
theorem sliceSymmetrize_ne_zero {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) (hne : ∀ p ∈ sAxialSphere q, f p ≠ 0) :
    sliceSymmetrize f q ≠ 0 := by
  have hfq : f q ≠ 0 := hne q (self_mem_sAxialSphere q)
  set p : ℍ := (f q)⁻¹ * q * f q
  have hp_sph : p ∈ sAxialSphere q := inv_conj_mem_sAxialSphere hfq q
  have hpU : p ∈ U := hsym hq hp_sph
  obtain ⟨r, hrp, hnorm⟩ := exists_mem_sAxialSphere_norm_regularConj_eq hdom hsym hf hpU
  have hrq : r ∈ sAxialSphere q := (sAxialSphere_eq_of_mem hp_sph) ▸ hrp
  have hfcp : regularConj f p ≠ 0 := by
    intro h0
    have hfr : ‖f r‖ = 0 := by rw [← hnorm, h0, norm_zero]
    exact hne r hrq (norm_eq_zero.mp hfr)
  rw [sliceSymmetrize_def, sliceMul_def]
  exact mul_ne_zero hfq hfcp

/-- Upper norm estimate $\|f^s(q)\| \le M^2$ when $\|f\| \le M$ on $[q]$. -/
theorem norm_sliceSymmetrize_le {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) {M : ℝ} (hM : ∀ p ∈ sAxialSphere q, ‖f p‖ ≤ M) :
    ‖sliceSymmetrize f q‖ ≤ M ^ 2 := by
  have hfc_le : ∀ p ∈ sAxialSphere q, ‖regularConj f p‖ ≤ M := fun p hp ↦
    norm_regularConj_le hdom hsym hf (hsym hq hp) fun r hr ↦
      hM r ((sAxialSphere_eq_of_mem hp) ▸ hr)
  have hM0 : 0 ≤ M := (norm_nonneg (f q)).trans (hM q (self_mem_sAxialSphere q))
  calc ‖sliceSymmetrize f q‖
      ≤ ‖f q‖ * M := norm_sliceMul_le hfc_le
    _ ≤ M * M := mul_le_mul_of_nonneg_right (hM q (self_mem_sAxialSphere q)) hM0
    _ = M ^ 2 := (sq M).symm

/-- Lower norm estimate $\delta^2 \le \|f^s(q)\|$ when $0 \le \delta \le \|f\|$ on $[q]$. -/
theorem le_norm_sliceSymmetrize {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ p ∈ sAxialSphere q, δ ≤ ‖f p‖) :
    δ ^ 2 ≤ ‖sliceSymmetrize f q‖ := by
  rcases hδ0.eq_or_lt with rfl | hδpos
  · simp
  · have hfq_pos : 0 < ‖f q‖ := hδpos.trans_le (hδ q (self_mem_sAxialSphere q))
    have hfq : f q ≠ 0 := norm_pos_iff.mp hfq_pos
    set p : ℍ := (f q)⁻¹ * q * f q
    have hp_sph : p ∈ sAxialSphere q := inv_conj_mem_sAxialSphere hfq q
    have hfc_ge : δ ≤ ‖regularConj f p‖ :=
      le_norm_regularConj hdom hsym hf (hsym hq hp_sph) fun r hr ↦
        hδ r ((sAxialSphere_eq_of_mem hp_sph) ▸ hr)
    rw [sliceSymmetrize_def, sliceMul_def, norm_mul, sq]
    exact mul_le_mul (hδ q (self_mem_sAxialSphere q)) hfc_ge hδ0 (norm_nonneg _)

/-- Slice $\ast$-inverse $f^{-\ast}(q) := f^s(q)^{-1} f^c(q)$ of $f : \mathbb{H} \to \mathbb{H}$. -/
noncomputable def sliceInv (f : ℍ → ℍ) (q : ℍ) : ℍ :=
  (sliceSymmetrize f q)⁻¹ * regularConj f q

/-- Definitional unfolding of `Quaternion.sliceInv`. -/
theorem sliceInv_def (f : ℍ → ℍ) (q : ℍ) :
    sliceInv f q = (sliceSymmetrize f q)⁻¹ * regularConj f q :=
  rfl

/-- Along the real axis $\mathbb{R} \subseteq \mathbb{H}$, `Quaternion.sliceInv f` coincides with
the pointwise multiplicative inverse $f(t)^{-1}$. -/
@[simp, grind =]
theorem sliceInv_coe_real (f : ℍ → ℍ) (t : ℝ) :
    sliceInv f (t : ℍ) = (f (t : ℍ))⁻¹ := by
  rw [sliceInv_def, sliceSymmetrize_coe_real, regularConj_coe_real, ← coe_inv, coe_mul_eq_smul,
    inv_def]

/-- **Orthogonal splitting formula for `Quaternion.sliceInv`**: for left slice-regular $f$ on an
axially symmetric slice domain $U$ and orthogonal $I, J \in \mathbb{S}$,
$f^{-\ast}(\iota_I(z)) = \iota_I(S(z)^{-1} \overline{F(\bar{z})}) - \iota_I(S(z)^{-1} G(z)) J$
where $S(z) = F(z) \overline{F(\bar{z})} + G(z) \overline{G(\bar{z})}$. -/
theorem sliceInv_sliceEmbed {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {I J : ℍ} (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {z : ℂ} (hz : z ∈ slicePreimage I U) :
    sliceInv f (sliceEmbed I z) =
      sliceEmbed I
        ((sliceSplitFst f hI hJ hIJ z * star (sliceSplitFst f hI hJ hIJ (star z)) +
          sliceSplitSnd f hI hJ hIJ z * star (sliceSplitSnd f hI hJ hIJ (star z)))⁻¹ *
          star (sliceSplitFst f hI hJ hIJ (star z))) -
        sliceEmbed I
          ((sliceSplitFst f hI hJ hIJ z * star (sliceSplitFst f hI hJ hIJ (star z)) +
            sliceSplitSnd f hI hJ hIJ z * star (sliceSplitSnd f hI hJ hIJ (star z)))⁻¹ *
            sliceSplitSnd f hI hJ hIJ z) * J := by
  rw [sliceInv_def, sliceSymmetrize_sliceEmbed hdom hsym hf hI hJ hIJ hz,
    regularConj_sliceEmbed hdom hsym hf hI hJ hIJ hz, ← sliceEmbed_inv hI, mul_sub,
    ← mul_assoc, ← sliceEmbed_mul hI, ← sliceEmbed_mul hI]

/-- Closure of left slice regularity under `Quaternion.sliceInv` for zero-free functions on an
axially symmetric slice domain $U \subseteq \mathbb{H}$. -/
theorem IsLeftSliceRegularOn.sliceInv {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    (hne : ∀ q ∈ U, f q ≠ 0) :
    IsLeftSliceRegularOn (sliceInv f) U := by
  refine isLeftSliceRegularOn_of_sliceSplit_from_regular hdom.isOpen hsym hf
    fun {I J} hI hJ hIJ hF hG hFc ↦ ?_
  have hGc := differentiableOn_star_comp_star hdom.isOpen hsym hI hG
  set S : ℂ → ℂ := fun z ↦
    sliceSplitFst f hI hJ hIJ z * star (sliceSplitFst f hI hJ hIJ (star z)) +
      sliceSplitSnd f hI hJ hIJ z * star (sliceSplitSnd f hI hJ hIJ (star z))
  have hS_diff : DifferentiableOn ℂ S (slicePreimage I U) := (hF.mul hFc).add (hG.mul hGc)
  have hS_ne : ∀ z ∈ slicePreimage I U, S z ≠ 0 := by
    intro z hz hSz0
    have hqU : sliceEmbed I z ∈ U := hz
    have hsym_ne : Quaternion.sliceSymmetrize f (sliceEmbed I z) ≠ 0 :=
      sliceSymmetrize_ne_zero hdom hsym hf hqU fun p hp ↦ hne p (hsym hqU hp)
    apply hsym_ne
    rw [sliceSymmetrize_sliceEmbed hdom hsym hf hI hJ hIJ hz]
    change sliceEmbed I (S z) = 0
    simp [hSz0]
  have hSinv_diff : DifferentiableOn ℂ (fun z ↦ (S z)⁻¹) (slicePreimage I U) :=
    hS_diff.inv hS_ne
  refine ⟨fun z ↦ (S z)⁻¹ * star (sliceSplitFst f hI hJ hIJ (star z)),
    fun z ↦ -((S z)⁻¹ * sliceSplitSnd f hI hJ hIJ z), hSinv_diff.mul hFc,
    (hSinv_diff.mul hG).neg, fun z hz ↦ ?_⟩
  rw [sliceInv_sliceEmbed hdom hsym hf hI hJ hIJ hz, sliceEmbed_neg, neg_mul, sub_eq_add_neg]

/-- Right $\ast$-inverse identity $f \ast f^{-\ast} = 1$ on any zero-free axially symmetric
slice domain $U \subseteq \mathbb{H}$. -/
theorem sliceMul_sliceInv {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    (hne : ∀ q ∈ U, f q ≠ 0) {q : ℍ} (hq : q ∈ U) :
    sliceMul f (sliceInv f) q = 1 :=
  eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym
    (IsLeftSliceRegularOn.sliceMul hdom hsym hf (IsLeftSliceRegularOn.sliceInv hdom hsym hf hne))
    (isLeftSliceRegularOn_const 1 U)
    (fun t ht ↦ by rw [sliceMul_coe_real, sliceInv_coe_real, mul_inv_cancel₀ (hne _ ht)]) hq

/-- Left $\ast$-inverse identity $f^{-\ast} \ast f = 1$ on any zero-free axially symmetric
slice domain $U \subseteq \mathbb{H}$. -/
theorem sliceInv_sliceMul {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    (hne : ∀ q ∈ U, f q ≠ 0) {q : ℍ} (hq : q ∈ U) :
    sliceMul (sliceInv f) f q = 1 :=
  eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym
    (IsLeftSliceRegularOn.sliceMul hdom hsym (IsLeftSliceRegularOn.sliceInv hdom hsym hf hne) hf)
    (isLeftSliceRegularOn_const 1 U)
    (fun t ht ↦ by rw [sliceMul_coe_real, sliceInv_coe_real, inv_mul_cancel₀ (hne _ ht)]) hq

/-- Quantitative norm estimate $\|f^{-\ast}(q)\| \le M / \delta^2$ whenever
$0 < \delta \le \|f(p)\| \le M$ for all $p \in [q]$. -/
theorem norm_sliceInv_le {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) {δ M : ℝ} (hδ0 : 0 < δ)
    (hlow : ∀ p ∈ sAxialSphere q, δ ≤ ‖f p‖) (hup : ∀ p ∈ sAxialSphere q, ‖f p‖ ≤ M) :
    ‖sliceInv f q‖ ≤ M / δ ^ 2 := by
  have hfc_le : ‖regularConj f q‖ ≤ M := norm_regularConj_le hdom hsym hf hq hup
  have hfs_ge : δ ^ 2 ≤ ‖sliceSymmetrize f q‖ := le_norm_sliceSymmetrize hdom hsym hf hq hδ0.le hlow
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  rw [sliceInv_def, norm_mul, norm_inv, inv_mul_eq_div]
  exact div_le_div₀ (by linarith [norm_nonneg (regularConj f q)]) hfc_le hδ2_pos hfs_ge

end RegularConjAndInv

end Quaternion
