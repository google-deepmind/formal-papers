module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiSymbol
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Non-Singular Bogovskii Integral Operator on Star-Shaped Domains

This module defines the non-singular two-term Bogovskii integral operator on $\mathbb{R}^3$,
$$(\mathcal{B}_\eta h)_j(x) = -\int_0^1 (1 + s)^2 \int_{\mathbb{R}^3}
  \bigl(h(x + w)\,\eta(x - s w) + h(x + s w)\,\eta(x - w)\bigr)\,w_j\,dw\,ds,$$
and establishes its algebraic, differential, support, and non-singular $L^q$ properties for smooth
compactly supported data:

* **Star-shaped compact support**: if $U$ is star-shaped with respect to $B$,
  $\mathrm{supp} h \Subset U$, and $\mathrm{supp} \eta \Subset B$, then
  $\mathrm{supp}(\mathcal{B}_\eta h) \Subset U$.
* **Smoothness and shift rule**: $\mathcal{B}_\eta h \in C_c^\infty(U; \mathbb{C}^3)$ with exact
  differentiation rule
  $\partial_{x_k}(\mathcal{B}_\eta h)_j = (\mathcal{B}_\eta (\partial_{x_k} h))_j +
  (\mathcal{B}_{\partial_{x_k} \eta} h)_j$.
* **Exact divergence identity**: $\mathrm{div}(\mathcal{B}_\eta h)(x) =
  (\int \eta)\,h(x) - (\int h)\,\eta(x)$, proved completely elementarily by integration by parts
  in $w$ and the 1D fundamental theorem of calculus in $s$.
* **Non-singular $L^q \to L^q$ estimate**: $\|\mathcal{B}_\eta h\|_{L^q} \le C\|h\|_{L^q}$ for
  all $1 \le q < \infty$.

## Main declarations

* `TauCeti.PDE.IsStarShapedWRT`: star-shapedness of a set $U \subseteq \mathbb{R}^3$ with respect
  to a subset $B \subseteq \mathbb{R}^3$.
* `TauCeti.PDE.bogovskiiRawCoord`, `TauCeti.PDE.bogovskiiRaw`: non-singular Bogovskii operator.
* `TauCeti.PDE.contDiff_bogovskiiRawCoord`, `TauCeti.PDE.isSmoothCompactVec3TestOn_bogovskiiRaw`:
  $C_c^\infty(U; \mathbb{C}^3)$ preservation on star-shaped domains.
* `TauCeti.PDE.partialDerivComplex_bogovskiiRawCoord`: exact differentiation shift rule.
* `TauCeti.PDE.divOfGrad_classicalGrad_bogovskiiRaw`: exact divergence identity.
* `TauCeti.PDE.exists_eLpNorm_bogovskiiRawCoord_le`: $L^q \to L^q$ boundedness ($1 \le q$).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real InnerProductSpace

/-! ### Helper Lemmas on Derivatives and Radial Integrability -/

/-- Complex partial derivative equals real-part plus $i$ times imaginary-part partial derivative. -/
theorem partialDerivComplex_eq_re_add_I_im {f : Euclid3 → ℂ} {x : Euclid3}
    (hf : DifferentiableAt ℝ f x) (k : Fin 3) :
    partialDerivComplex k f x =
      (partialDerivReal k (fun y ↦ (f y).re) x : ℂ) +
        Complex.I * (partialDerivReal k (fun y ↦ (f y).im) x : ℂ) := by
  have hre : partialDerivReal k (fun y ↦ (f y).re) x = (partialDerivComplex k f x).re := by
    rw [partialDerivReal_apply, partialDerivComplex_apply]
    have hc := (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    change fderiv ℝ (Complex.reCLM ∘ f) x (EuclideanSpace.single k 1) = _
    rw [hc]; rfl
  have him : partialDerivReal k (fun y ↦ (f y).im) x = (partialDerivComplex k f x).im := by
    rw [partialDerivReal_apply, partialDerivComplex_apply]
    have hc := (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    change fderiv ℝ (Complex.imCLM ∘ f) x (EuclideanSpace.single k 1) = _
    rw [hc]; rfl
  rw [hre, him]
  apply Complex.ext <;> simp

/-- For differentiable vector fields, `classicalGradVec3C` agrees entrywise with
`partialDerivComplex`. -/
theorem classicalGradVec3C_eq_partialDerivComplex {u : Euclid3 → Vec3C} {x : Euclid3}
    (hu : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ u y j) x) (j k : Fin 3) :
    classicalGradVec3C u x (j, k) = partialDerivComplex k (fun y ↦ u y j) x := by
  rw [classicalGradVec3C_apply, partialDerivComplex_eq_re_add_I_im (hu j) k]

/-- On $\mathbb{R}^3$, $z \mapsto \|z\|^{-2}$ is integrable on every ball $B(0, R)$. -/
theorem integrableOn_norm_rpow_neg_two_ball (R : ℝ) :
    IntegrableOn (fun z : Euclid3 ↦ ‖z‖ ^ (-2 : ℝ)) (ball 0 R) volume :=
  TauCeti.integrableOn_norm_rpow_ball (E := Euclid3) (s := (-2 : ℝ)) (R := R)
    (by rw [finrank_euclideanSpace_fin]; norm_num)

/-! ### Star-Shaped Domains and Non-Singular Bogovskii Operator -/

/-- A subset $U \subseteq \mathbb{R}^3$ is star-shaped with respect to $B \subseteq \mathbb{R}^3$
if every closed segment joining a point of $U$ to a point of $B$ remains inside $U$. -/
def IsStarShapedWRT (U B : Set Euclid3) : Prop :=
  ∀ x ∈ U, ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ U

/-- Coordinate $j \in \{0, 1, 2\}$ of the non-singular two-term Bogovskii operator associated with
weight $\eta : \mathbb{R}^3 \to \mathbb{R}$ and scalar datum $h : \mathbb{R}^3 \to \mathbb{C}$. -/
def bogovskiiRawCoord (η : Euclid3 → ℝ) (h : Euclid3 → ℂ) (j : Fin 3) (x : Euclid3) : ℂ :=
  -∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) *
    ∫ w : Euclid3,
      (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ)

/-- Evaluation formula for `bogovskiiRawCoord`. -/
lemma bogovskiiRawCoord_apply (η : Euclid3 → ℝ) (h : Euclid3 → ℂ) (j : Fin 3) (x : Euclid3) :
    bogovskiiRawCoord η h j x =
      -∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) *
        ∫ w : Euclid3,
          (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ) :=
  rfl

/-- Vector-valued non-singular Bogovskii operator $\mathcal{B}_\eta h : \mathbb{R}^3 \to
\mathbb{C}^3$. -/
def bogovskiiRaw (η : Euclid3 → ℝ) (h : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ bogovskiiRawCoord η h j x

/-- Definitional `WithLp.toLp 2` representation of `bogovskiiRaw`. -/
lemma bogovskiiRaw_def (η : Euclid3 → ℝ) (h : Euclid3 → ℂ) (x : Euclid3) :
    bogovskiiRaw η h x = WithLp.toLp 2 fun j : Fin 3 ↦ bogovskiiRawCoord η h j x := rfl

/-- Coordinate evaluation of `bogovskiiRaw`. -/
@[simp, grind =] lemma bogovskiiRaw_apply (η : Euclid3 → ℝ) (h : Euclid3 → ℂ) (x : Euclid3)
    (j : Fin 3) : bogovskiiRaw η h x j = bogovskiiRawCoord η h j x := rfl

/-! ### Support Reduction and Star-Shaped Compact Support -/

/-- Outside $\overline{B}(0, 2 R_0)$, at least one of $x + w$ or $x - s w$ exits $B(0, R_0)$ for
$s \in [0, 1]$. -/
private lemma bogovskii_term1_outside {R₀ : ℝ} {x w : Euclid3} {s : ℝ} (hs : 0 ≤ s)
    (hw : w ∉ closedBall (0 : Euclid3) (2 * R₀)) :
    x + w ∉ ball (0 : Euclid3) R₀ ∨ x - s • w ∉ ball (0 : Euclid3) R₀ := by
  by_contra h
  push Not at h
  have hw_gt : 2 * R₀ < ‖w‖ := by rw [mem_closedBall_zero_iff, not_le] at hw; exact hw
  have hlt1 : ‖x + w‖ < R₀ := mem_ball_zero_iff.mp h.1
  have hlt2 : ‖x - s • w‖ < R₀ := mem_ball_zero_iff.mp h.2
  have hdiff : (1 + s) • w = (x + w) - (x - s • w) := by rw [add_smul, one_smul]; abel
  have hnorm : (1 + s) * ‖w‖ < 2 * R₀ := by
    calc (1 + s) * ‖w‖ = ‖(1 + s) • w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      _ = ‖(x + w) - (x - s • w)‖ := by rw [hdiff]
      _ ≤ ‖x + w‖ + ‖x - s • w‖ := norm_sub_le _ _
      _ < R₀ + R₀ := add_lt_add hlt1 hlt2
      _ = 2 * R₀ := by ring
  nlinarith [norm_nonneg w]

/-- Outside $\overline{B}(0, 2 R_0)$, at least one of $x + s w$ or $x - w$ exits $B(0, R_0)$ for
$s \in [0, 1]$. -/
private lemma bogovskii_term2_outside {R₀ : ℝ} {x w : Euclid3} {s : ℝ} (hs : 0 ≤ s)
    (hw : w ∉ closedBall (0 : Euclid3) (2 * R₀)) :
    x + s • w ∉ ball (0 : Euclid3) R₀ ∨ x - w ∉ ball (0 : Euclid3) R₀ := by
  by_contra h
  push Not at h
  have hw_gt : 2 * R₀ < ‖w‖ := by rw [mem_closedBall_zero_iff, not_le] at hw; exact hw
  have hlt1 : ‖x + s • w‖ < R₀ := mem_ball_zero_iff.mp h.1
  have hlt2 : ‖x - w‖ < R₀ := mem_ball_zero_iff.mp h.2
  have hdiff : (1 + s) • w = (x + s • w) - (x - w) := by rw [add_smul, one_smul]; abel
  have hnorm : (1 + s) * ‖w‖ < 2 * R₀ := by
    calc (1 + s) * ‖w‖ = ‖(1 + s) • w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      _ = ‖(x + s • w) - (x - w)‖ := by rw [hdiff]
      _ ≤ ‖x + s • w‖ + ‖x - w‖ := norm_sub_le _ _
      _ < R₀ + R₀ := add_lt_add hlt1 hlt2
      _ = 2 * R₀ := by ring
  nlinarith [norm_nonneg w]

/-- If $\mathrm{supp} \eta, \mathrm{supp} h \subseteq B(0, R_0)$ and $s \ge 0$,
then the inner Bogovskii integrand vanishes for all $w \notin \overline{B}(0, 2 R_0)$. -/
private lemma bogovskii_inner_eq_zero_of_notMem_closedBall {η : Euclid3 → ℝ} {h : Euclid3 → ℂ}
    {R₀ : ℝ} (hηR : tsupport η ⊆ ball 0 R₀) (hhR : tsupport h ⊆ ball 0 R₀)
    {x w : Euclid3} {s : ℝ} (hs : 0 ≤ s)
    (hw : w ∉ closedBall (0 : Euclid3) (2 * R₀)) :
    h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ) = 0 := by
  have h1 : h (x + w) * (η (x - s • w) : ℂ) = 0 := by
    rcases bogovskii_term1_outside hs hw with hm | hm
    · rw [image_eq_zero_of_notMem_tsupport (fun h' ↦ hm (hhR h'))]; simp
    · rw [image_eq_zero_of_notMem_tsupport (fun h' ↦ hm (hηR h'))]; simp
  have h2 : h (x + s • w) * (η (x - w) : ℂ) = 0 := by
    rcases bogovskii_term2_outside hs hw with hm | hm
    · rw [image_eq_zero_of_notMem_tsupport (fun h' ↦ hm (hhR h'))]; simp
    · rw [image_eq_zero_of_notMem_tsupport (fun h' ↦ hm (hηR h'))]; simp
  rw [h1, h2, add_zero]

/-- Rewriting the inner $\mathbb{R}^3$-integral of `bogovskiiRawCoord` as an integral over the
compact ball $\overline{B}(0, 2 R_0)$. -/
private lemma bogovskii_inner_eq_setIntegral_closedBall {η : Euclid3 → ℝ} {h : Euclid3 → ℂ}
    {R₀ : ℝ} (hηR : tsupport η ⊆ ball 0 R₀) (hhR : tsupport h ⊆ ball 0 R₀)
    (j : Fin 3) (x : Euclid3) {s : ℝ} (hs : 0 ≤ s) :
    (∫ w : Euclid3,
      (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ)) =
    ∫ w in closedBall (0 : Euclid3) (2 * R₀),
      (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ) := by
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  by_cases hw : w ∈ closedBall (0 : Euclid3) (2 * R₀)
  · rw [indicator_of_mem hw]
  · rw [indicator_of_notMem hw, bogovskii_inner_eq_zero_of_notMem_closedBall hηR hhR hs hw,
      zero_mul]

/-- Joint continuity of the inner Bogovskii integrand in $(s, w)$. -/
private lemma continuous_bogovskii_inner {η : Euclid3 → ℝ} (hηc : Continuous η)
    {h : Euclid3 → ℂ} (hhc : Continuous h) (j : Fin 3) (x : Euclid3) :
    Continuous (fun p : ℝ × Euclid3 ↦
      (h (x + p.2) * (η (x - p.1 • p.2) : ℂ) +
        h (x + p.1 • p.2) * (η (x - p.2) : ℂ)) * (p.2 j : ℂ)) :=
  (((hhc.comp (continuous_const.add continuous_snd)).mul
      (Complex.continuous_ofReal.comp
        (hηc.comp (continuous_const.sub (continuous_fst.smul continuous_snd))))).add
    ((hhc.comp (continuous_const.add (continuous_fst.smul continuous_snd))).mul
      (Complex.continuous_ofReal.comp
        (hηc.comp (continuous_const.sub continuous_snd))))).mul
    (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp continuous_snd))

/-- If $U$ is star-shaped with respect to $B$, $\mathrm{supp} h \Subset U$, and
$\mathrm{supp} \eta \Subset B$, then `bogovskiiRawCoord η h j` has compact support
contained in $U$. -/
theorem hasCompactSupport_and_tsupport_subset_bogovskiiRawCoord {U B : Set Euclid3}
    (hstar : IsStarShapedWRT U B) {η : Euclid3 → ℝ} {h : Euclid3 → ℂ}
    (hηs : HasCompactSupport η) (hηB : tsupport η ⊆ B)
    (hhs : HasCompactSupport h) (hhU : tsupport h ⊆ U) (j : Fin 3) :
    HasCompactSupport (bogovskiiRawCoord η h j) ∧ tsupport (bogovskiiRawCoord η h j) ⊆ U := by
  let Φ : ℝ × Euclid3 × Euclid3 → Euclid3 := fun p ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2
  let K : Set Euclid3 := Φ '' (Icc (0 : ℝ) 1 ×ˢ (tsupport h ×ˢ tsupport η))
  have hK_cpt : IsCompact K := by
    refine (isCompact_Icc.prod (hhs.isCompact.prod hηs.isCompact)).image ?_
    exact ((continuous_const.sub continuous_fst).smul
      (continuous_fst.comp continuous_snd)).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd))
  have hK_sub : K ⊆ U := by
    rintro x ⟨⟨t, y₁, y₂⟩, ⟨ht, hy₁, hy₂⟩, rfl⟩
    exact hstar y₁ (hhU hy₁) y₂ (hηB hy₂) t ht
  have hsupp_sub : Function.support (bogovskiiRawCoord η h j) ⊆ K := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxK
    apply hx
    rw [bogovskiiRawCoord_apply]
    suffices ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : Euclid3,
        h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ) = 0 by
      have h0 : ∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) *
          ∫ w : Euclid3,
            (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ) =
          ∫ s in Icc (0 : ℝ) 1, (0 : ℂ) :=
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by simp [this s hs]
      rw [h0, integral_zero, neg_zero]
    intro s hs w
    have h1s_pos : 0 < 1 + s := by linarith [hs.1]
    have h1 : h (x + w) * (η (x - s • w) : ℂ) = 0 := by
      by_cases hm1 : x + w ∈ tsupport h
      · by_cases hm2 : x - s • w ∈ tsupport η
        · exfalso; apply hxK
          let t : ℝ := (1 + s)⁻¹
          have ht : t ∈ Icc (0 : ℝ) 1 :=
            ⟨inv_nonneg.mpr h1s_pos.le, inv_le_one_of_one_le₀ (by linarith [hs.1])⟩
          refine ⟨(t, x + w, x - s • w), ⟨ht, hm1, hm2⟩, ?_⟩
          simp only [Φ]
          have hc1 : (1 - t) + t = 1 := sub_add_cancel 1 t
          have hc2 : (1 - t) - t * s = 0 := by
            simp only [t]; field_simp [h1s_pos.ne']; ring
          calc (1 - t) • (x + w) + t • (x - s • w)
              = ((1 - t) + t) • x + ((1 - t) - t * s) • w := by module
            _ = x := by rw [hc1, hc2, one_smul, zero_smul, add_zero]
        · rw [image_eq_zero_of_notMem_tsupport hm2]; simp
      · rw [image_eq_zero_of_notMem_tsupport hm1]; simp
    have h2 : h (x + s • w) * (η (x - w) : ℂ) = 0 := by
      by_cases hm1 : x + s • w ∈ tsupport h
      · by_cases hm2 : x - w ∈ tsupport η
        · exfalso; apply hxK
          let t : ℝ := s / (1 + s)
          have ht : t ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hs.1 h1s_pos.le, (div_le_one h1s_pos).mpr (by linarith [hs.1])⟩
          refine ⟨(t, x + s • w, x - w), ⟨ht, hm1, hm2⟩, ?_⟩
          simp only [Φ]
          have hc1 : (1 - t) + t = 1 := sub_add_cancel 1 t
          have hc2 : (1 - t) * s - t = 0 := by
            simp only [t]; field_simp [h1s_pos.ne']; ring
          calc (1 - t) • (x + s • w) + t • (x - w)
              = ((1 - t) + t) • x + ((1 - t) * s - t) • w := by module
            _ = x := by rw [hc1, hc2, one_smul, zero_smul, add_zero]
        · rw [image_eq_zero_of_notMem_tsupport hm2]; simp
      · rw [image_eq_zero_of_notMem_tsupport hm1]; simp
    rw [h1, h2, add_zero]
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp_sub,
    (closure_minimal hsupp_sub hK_cpt.isClosed).trans hK_sub⟩

/-! ### Linearity on Continuous Compactly Supported Data -/

/-- Scalar homogeneity of `bogovskiiRawCoord` in $h$. -/
theorem bogovskiiRawCoord_smul_left (η : Euclid3 → ℝ) (c : ℂ) (h : Euclid3 → ℂ) (j : Fin 3) :
    bogovskiiRawCoord η (c • h) j = c • bogovskiiRawCoord η h j := by
  ext x
  simp only [bogovskiiRawCoord_apply, Pi.smul_apply, smul_eq_mul]
  have hstep : ∀ s : ℝ,
      ∫ w : Euclid3,
        (c * h (x + w) * (η (x - s • w) : ℂ) + c * h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ) =
      c * ∫ w : Euclid3,
        (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ) := by
    intro s; rw [← integral_const_mul]; congr 1; ext w; ring
  simp_rw [hstep]
  have hstep2 :
      (fun s : ℝ ↦ ((1 + s) ^ 2 : ℂ) * (c * ∫ w : Euclid3,
        (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ))) =
      fun s : ℝ ↦ c * (((1 + s) ^ 2 : ℂ) * ∫ w : Euclid3,
        (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ)) := by
    ext s; ring
  rw [hstep2, integral_const_mul]; ring

/-- Additivity of `bogovskiiRawCoord` in continuous compactly supported $h$. -/
theorem bogovskiiRawCoord_add_left {η : Euclid3 → ℝ} (hηc : Continuous η)
    (hηs : HasCompactSupport η) {h₁ h₂ : Euclid3 → ℂ}
    (hh₁c : Continuous h₁) (hh₁s : HasCompactSupport h₁)
    (hh₂c : Continuous h₂) (hh₂s : HasCompactSupport h₂) (j : Fin 3) :
    bogovskiiRawCoord η (h₁ + h₂) j =
      bogovskiiRawCoord η h₁ j + bogovskiiRawCoord η h₂ j := by
  obtain ⟨Rη, hRη⟩ := hηs.isBounded.subset_ball (0 : Euclid3)
  obtain ⟨R₁, hR₁⟩ := hh₁s.isBounded.subset_ball (0 : Euclid3)
  obtain ⟨R₂, hR₂⟩ := hh₂s.isBounded.subset_ball (0 : Euclid3)
  let R₀ : ℝ := max (max Rη (max R₁ R₂)) 1
  have hηR : tsupport η ⊆ ball 0 R₀ :=
    hRη.trans (ball_subset_ball ((le_max_left _ _).trans (le_max_left _ _)))
  have hh₁R : tsupport h₁ ⊆ ball 0 R₀ :=
    hR₁.trans (ball_subset_ball
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
  have hh₂R : tsupport h₂ ⊆ ball 0 R₀ :=
    hR₂.trans (ball_subset_ball
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
  have h_int_w : ∀ (h : Euclid3 → ℂ), Continuous h → tsupport h ⊆ ball 0 R₀ →
      ∀ (x : Euclid3) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      Integrable (fun w : Euclid3 ↦
        (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ))
        volume := fun h hhc hhR x s hs ↦
    ((continuous_bogovskii_inner hηc hhc j x).comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R₀))
          fun w hw ↦ by
            rw [Function.mem_support] at hw; by_contra hnot
            exact hw (by
              dsimp only [Function.comp_apply, id_eq]
              rw [bogovskii_inner_eq_zero_of_notMem_closedBall hηR hhR hs.1 hnot, zero_mul]))
  have h_int_s : ∀ (h : Euclid3 → ℂ), Continuous h → tsupport h ⊆ ball 0 R₀ →
      ∀ (x : Euclid3), IntegrableOn (fun s : ℝ ↦ ((1 + s) ^ 2 : ℂ) * ∫ w : Euclid3,
        (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ))
        (Icc (0 : ℝ) 1) volume := by
    intro h hhc hhR x
    let K_w := closedBall (0 : Euclid3) (2 * R₀)
    have hK_cpt : CompactSpace K_w := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hμ_int : Integrable (fun _ : K_w ↦ (1 : ℝ)) (volume.comap Subtype.val) :=
      (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).mp
        (integrableOn_const (isCompact_closedBall (0 : Euclid3) (2 * R₀)).measure_lt_top.ne)
    have hIc : Continuous (fun s : ℝ ↦ ∫ w in K_w,
        (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ)) := by
      rw [continuous_iff_continuousAt]
      intro s₀
      have hc := TauCeti.continuousAt_integral_smul_of_continuousOn hμ_int continuous_subtypeVal
        isOpen_univ (continuous_bogovskii_inner hηc hhc j x).continuousOn
        (x₀ := s₀) (fun _ ↦ mem_univ _)
      refine hc.congr (Eventually.of_forall fun s ↦ ?_)
      simp only [one_smul]; dsimp only [K_w]
      rw [integral_subtype_comap
        (f := fun w : Euclid3 ↦ (h (x + w) * (η (x - s • w) : ℂ) +
          h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ))
        measurableSet_closedBall]
    have hprod : Continuous (fun s : ℝ ↦ ((1 + s) ^ 2 : ℂ) * ∫ w in K_w,
        (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ)) :=
      (((continuous_const.add Complex.continuous_ofReal).pow 2).mul hIc)
    refine hprod.continuousOn.integrableOn_Icc.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    rw [bogovskii_inner_eq_setIntegral_closedBall hηR hhR j x hs.1]
  ext x
  simp only [bogovskiiRawCoord_apply, Pi.add_apply]
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1,
      ((1 + s) ^ 2 : ℂ) * (∫ w : Euclid3,
        ((h₁ (x + w) + h₂ (x + w)) * (η (x - s • w) : ℂ) +
          (h₁ (x + s • w) + h₂ (x + s • w)) * (η (x - w) : ℂ)) * (w j : ℂ)) =
      ((1 + s) ^ 2 : ℂ) * (∫ w : Euclid3,
        (h₁ (x + w) * (η (x - s • w) : ℂ) + h₁ (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ)) +
      ((1 + s) ^ 2 : ℂ) * (∫ w : Euclid3,
        (h₂ (x + w) * (η (x - s • w) : ℂ) + h₂ (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ)) := by
    intro s hs
    have heq : (fun w : Euclid3 ↦
        ((h₁ (x + w) + h₂ (x + w)) * (η (x - s • w) : ℂ) +
          (h₁ (x + s • w) + h₂ (x + s • w)) * (η (x - w) : ℂ)) * (w j : ℂ)) =
      fun w : Euclid3 ↦
        (h₁ (x + w) * (η (x - s • w) : ℂ) + h₁ (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ) +
        (h₂ (x + w) * (η (x - s • w) : ℂ) + h₂ (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ) := by
      ext w; ring
    rw [heq, integral_add (h_int_w h₁ hh₁c hh₁R x s hs) (h_int_w h₂ hh₂c hh₂R x s hs), mul_add]
  rw [setIntegral_congr_fun measurableSet_Icc hinner,
    integral_add (h_int_s h₁ hh₁c hh₁R x) (h_int_s h₂ hh₂c hh₂R x)]
  ring

/-- Vector-valued scalar homogeneity of `bogovskiiRaw` in $h$. -/
theorem bogovskiiRaw_smul_left (η : Euclid3 → ℝ) (c : ℂ) (h : Euclid3 → ℂ) :
    bogovskiiRaw η (c • h) = c • bogovskiiRaw η h := by
  ext x j
  simp only [bogovskiiRaw_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  exact congrFun (bogovskiiRawCoord_smul_left η c h j) x

/-- Vector-valued additivity of `bogovskiiRaw` in continuous compactly supported $h$. -/
theorem bogovskiiRaw_add_left {η : Euclid3 → ℝ} (hηc : Continuous η)
    (hηs : HasCompactSupport η) {h₁ h₂ : Euclid3 → ℂ}
    (hh₁c : Continuous h₁) (hh₁s : HasCompactSupport h₁)
    (hh₂c : Continuous h₂) (hh₂s : HasCompactSupport h₂) :
    bogovskiiRaw η (h₁ + h₂) = bogovskiiRaw η h₁ + bogovskiiRaw η h₂ := by
  ext x j
  simp only [bogovskiiRaw_apply, Pi.add_apply, PiLp.add_apply]
  exact congrFun (bogovskiiRawCoord_add_left hηc hηs hh₁c hh₁s hh₂c hh₂s j) x

/-! ### Smoothness and Exact Differentiation Shift Rule -/

/-- Joint smoothness of the inner Bogovskii integrand in $((x, s), w)$. -/
private lemma contDiff_bogovskii_inner {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h) (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : (Euclid3 × ℝ) × Euclid3 ↦
      (h (p.1.1 + p.2) * (η (p.1.1 - p.1.2 • p.2) : ℂ) +
        h (p.1.1 + p.1.2 • p.2) * (η (p.1.1 - p.2) : ℂ)) * (p.2 j : ℂ)) := by
  have h1 : ContDiff ℝ ∞ (fun p : (Euclid3 × ℝ) × Euclid3 ↦ h (p.1.1 + p.2)) :=
    hh.comp ((contDiff_fst.comp contDiff_fst).add contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun p : (Euclid3 × ℝ) × Euclid3 ↦ (η (p.1.1 - p.1.2 • p.2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hη.comp
      ((contDiff_fst.comp contDiff_fst).sub ((contDiff_snd.comp contDiff_fst).smul contDiff_snd)))
  have h3 : ContDiff ℝ ∞ (fun p : (Euclid3 × ℝ) × Euclid3 ↦ h (p.1.1 + p.1.2 • p.2)) :=
    hh.comp ((contDiff_fst.comp contDiff_fst).add
      ((contDiff_snd.comp contDiff_fst).smul contDiff_snd))
  have h4 : ContDiff ℝ ∞ (fun p : (Euclid3 × ℝ) × Euclid3 ↦ (η (p.1.1 - p.2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (hη.comp ((contDiff_fst.comp contDiff_fst).sub contDiff_snd))
  have h5 : ContDiff ℝ ∞ (fun p : (Euclid3 × ℝ) × Euclid3 ↦ (p.2 j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff.comp contDiff_snd)
  exact ((h1.mul h2).add (h3.mul h4)).mul h5

/-- Common open ball containing the compact supports of $\eta$ and $h$. -/
private lemma exists_ball_of_hasCompactSupport_pair {η : Euclid3 → ℝ} {h : Euclid3 → ℂ}
    (hηs : HasCompactSupport η) (hhs : HasCompactSupport h) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ tsupport η ⊆ ball 0 R₀ ∧ tsupport h ⊆ ball 0 R₀ := by
  obtain ⟨Rη, hRη⟩ := hηs.isBounded.subset_ball (0 : Euclid3)
  obtain ⟨Rh, hRh⟩ := hhs.isBounded.subset_ball (0 : Euclid3)
  refine ⟨max (max Rη Rh) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hRη.trans (ball_subset_ball ((le_max_left _ _).trans (le_max_left _ _))),
    hRh.trans (ball_subset_ball ((le_max_right _ _).trans (le_max_left _ _)))⟩

/-- Constant $1$ is integrable with respect to `volume.comap Subtype.val` on any closed ball. -/
private lemma integrable_one_comap_closedBall (R : ℝ) :
    Integrable (fun _ : closedBall (0 : Euclid3) R ↦ (1 : ℝ)) (volume.comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).mp
    (integrableOn_const (isCompact_closedBall (0 : Euclid3) R).measure_lt_top.ne)

/-- Constant $1$ is integrable with respect to `volume.comap Subtype.val` on $[0, 1]$. -/
private lemma integrable_one_comap_Icc :
    Integrable (fun _ : Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (volume.comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)

/-- Continuity of `bogovskiiRawCoord η h j` on $\mathbb{R}^3$ for continuous compactly supported
$\eta$ and $h$. -/
private lemma continuous_bogovskiiRawCoord {η : Euclid3 → ℝ} (hηc : Continuous η)
    {R₀ : ℝ} (hηR : tsupport η ⊆ ball 0 R₀) {h : Euclid3 → ℂ} (hhc : Continuous h)
    (hhR : tsupport h ⊆ ball 0 R₀) (j : Fin 3) :
    Continuous (bogovskiiRawCoord η h j) := by
  let K_w : Set Euclid3 := closedBall (0 : Euclid3) (2 * R₀)
  have hK_w_cpt : CompactSpace K_w := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hμ_w := integrable_one_comap_closedBall (2 * R₀)
  let F_w : (Euclid3 × ℝ) × Euclid3 → ℂ := fun p ↦
    (h (p.1.1 + p.2) * (η (p.1.1 - p.1.2 • p.2) : ℂ) +
      h (p.1.1 + p.1.2 • p.2) * (η (p.1.1 - p.2) : ℂ)) * (p.2 j : ℂ)
  have hF_w : Continuous F_w :=
    (((hhc.comp ((continuous_fst.comp continuous_fst).add continuous_snd)).mul
        (Complex.continuous_ofReal.comp (hηc.comp
          ((continuous_fst.comp continuous_fst).sub
            ((continuous_snd.comp continuous_fst).smul continuous_snd))))).add
      ((hhc.comp ((continuous_fst.comp continuous_fst).add
          ((continuous_snd.comp continuous_fst).smul continuous_snd))).mul
        (Complex.continuous_ofReal.comp (hηc.comp
          ((continuous_fst.comp continuous_fst).sub continuous_snd))))).mul
      (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp continuous_snd))
  let G_inner : Euclid3 × ℝ → ℂ := fun p ↦ ∫ w : K_w, (1 : ℝ) • F_w (p, (w : Euclid3))
    ∂(volume.comap Subtype.val)
  have hG_inner : Continuous G_inner := continuous_iff_continuousAt.mpr fun p₀ ↦
    TauCeti.continuousAt_integral_smul_of_continuousOn hμ_w continuous_subtypeVal isOpen_univ
      hF_w.continuousOn (x₀ := p₀) (fun _ ↦ mem_univ _)
  let K_s : Set ℝ := Icc (0 : ℝ) 1
  have hK_s_cpt : CompactSpace K_s := isCompact_iff_compactSpace.mp isCompact_Icc
  have hμ_s := integrable_one_comap_Icc
  let F_s : Euclid3 × ℝ → ℂ := fun p ↦ ((1 + p.2) ^ 2 : ℂ) * G_inner p
  have hF_s : Continuous F_s :=
    (((continuous_const.add (Complex.continuous_ofReal.comp continuous_snd)).pow 2).mul hG_inner)
  have houter : Continuous (fun x : Euclid3 ↦
      -∫ s : K_s, (1 : ℝ) • F_s (x, (s : ℝ)) ∂(volume.comap Subtype.val)) :=
    (continuous_iff_continuousAt.mpr fun x₀ ↦
      TauCeti.continuousAt_integral_smul_of_continuousOn hμ_s continuous_subtypeVal isOpen_univ
        hF_s.continuousOn (x₀ := x₀) (fun _ ↦ mem_univ _)).neg
  have heq : bogovskiiRawCoord η h j = fun x : Euclid3 ↦
      -∫ s : K_s, (1 : ℝ) • F_s (x, (s : ℝ)) ∂(volume.comap Subtype.val) := by
    ext x; rw [bogovskiiRawCoord_apply]; congr 1
    simp only [K_s, one_smul]
    rw [integral_subtype_comap (f := fun s : ℝ ↦ F_s (x, s)) measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp only [F_s, G_inner, K_w, one_smul]
    rw [integral_subtype_comap (f := fun w : Euclid3 ↦ F_w ((x, s), w)) measurableSet_closedBall,
      bogovskii_inner_eq_setIntegral_closedBall hηR hhR j x hs.1]
  rw [heq]; exact houter

/-- Smoothness of `bogovskiiRawCoord η h j` on $\mathbb{R}^3$ for $\eta, h \in C_c^\infty$. -/
theorem contDiff_bogovskiiRawCoord {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηs : HasCompactSupport η) {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h)
    (hhs : HasCompactSupport h) (j : Fin 3) :
    ContDiff ℝ ∞ (bogovskiiRawCoord η h j) := by
  obtain ⟨R₀, _, hηR, hhR⟩ := exists_ball_of_hasCompactSupport_pair hηs hhs
  let K_w : Set Euclid3 := closedBall (0 : Euclid3) (2 * R₀)
  have hK_w_cpt : CompactSpace K_w := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hμ_w := integrable_one_comap_closedBall (2 * R₀)
  let F_w : (Euclid3 × ℝ) × Euclid3 → ℂ := fun p ↦
    (h (p.1.1 + p.2) * (η (p.1.1 - p.1.2 • p.2) : ℂ) +
      h (p.1.1 + p.1.2 • p.2) * (η (p.1.1 - p.2) : ℂ)) * (p.2 j : ℂ)
  let G_inner : Euclid3 × ℝ → ℂ := fun p ↦ ∫ w : K_w, (1 : ℝ) • F_w (p, (w : Euclid3))
    ∂(volume.comap Subtype.val)
  have hG_inner : ContDiff ℝ ∞ G_inner := by
    rw [← contDiffOn_univ]
    exact TauCeti.contDiffOn_integral_smul_of_contDiffOn hμ_w continuous_subtypeVal isOpen_univ
      (contDiff_bogovskii_inner hη hh j).contDiffOn (fun _ _ _ ↦ mem_univ _)
  let K_s : Set ℝ := Icc (0 : ℝ) 1
  have hK_s_cpt : CompactSpace K_s := isCompact_iff_compactSpace.mp isCompact_Icc
  have hμ_s := integrable_one_comap_Icc
  let F_s : Euclid3 × ℝ → ℂ := fun p ↦ ((1 + p.2) ^ 2 : ℂ) * G_inner p
  have hF_s : ContDiff ℝ ∞ F_s :=
    (((contDiff_const.add (Complex.ofRealCLM.contDiff.comp contDiff_snd)).pow 2).mul hG_inner)
  have houter : ContDiff ℝ ∞ (fun x : Euclid3 ↦
      -∫ s : K_s, (1 : ℝ) • F_s (x, (s : ℝ)) ∂(volume.comap Subtype.val)) := by
    refine ContDiff.neg ?_
    rw [← contDiffOn_univ]
    exact TauCeti.contDiffOn_integral_smul_of_contDiffOn hμ_s continuous_subtypeVal isOpen_univ
      hF_s.contDiffOn (fun _ _ _ ↦ mem_univ _)
  have heq : bogovskiiRawCoord η h j = fun x : Euclid3 ↦
      -∫ s : K_s, (1 : ℝ) • F_s (x, (s : ℝ)) ∂(volume.comap Subtype.val) := by
    ext x; rw [bogovskiiRawCoord_apply]; congr 1
    simp only [K_s, one_smul]
    rw [integral_subtype_comap (f := fun s : ℝ ↦ F_s (x, s)) measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp only [F_s, G_inner, K_w, one_smul]
    rw [integral_subtype_comap (f := fun w : Euclid3 ↦ F_w ((x, s), w)) measurableSet_closedBall,
      bogovskii_inner_eq_setIntegral_closedBall hηR hhR j x hs.1]
  rw [heq]; exact houter

/-- Star-shaped $C_c^\infty$ preservation: if $U$ is star-shaped with respect to $B$,
$h \in C_c^\infty(U; \mathbb{C})$, and $\eta \in C_c^\infty(B; \mathbb{R})$, then
`bogovskiiRaw η h` belongs to `IsSmoothCompactVec3TestOn U`. -/
theorem isSmoothCompactVec3TestOn_bogovskiiRaw {U B : Set Euclid3} (hstar : IsStarShapedWRT U B)
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn B η)
    {h : Euclid3 → ℂ} (hhre : IsSmoothCompactSupportedOn U (fun x ↦ (h x).re))
    (hhim : IsSmoothCompactSupportedOn U (fun x ↦ (h x).im)) :
    IsSmoothCompactVec3TestOn U (bogovskiiRaw η h) := by
  have hh_eq : h = fun x ↦ ((h x).re : ℂ) + Complex.I * ((h x).im : ℂ) := by
    ext x; apply Complex.ext <;> simp
  have hh_cd : ContDiff ℝ ∞ h := by
    rw [hh_eq]
    exact (Complex.ofRealCLM.contDiff.comp hhre.2.1).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hhim.2.1))
  have hh_K : IsCompact (tsupport (fun x ↦ (h x).re) ∪ tsupport (fun x ↦ (h x).im)) :=
    hhre.1.isCompact.union hhim.1.isCompact
  have hh_supp_sub : Function.support h ⊆
      tsupport (fun x ↦ (h x).re) ∪ tsupport (fun x ↦ (h x).im) := by
    intro x hx; rw [Function.mem_support] at hx; by_contra hnot; apply hx
    exact Complex.ext
      (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (h y).re) fun hm ↦ hnot (Or.inl hm))
      (image_eq_zero_of_notMem_tsupport (f := fun y ↦ (h y).im) fun hm ↦ hnot (Or.inr hm))
  have hh_cs : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact hh_K hh_supp_sub
  have hh_tsU : tsupport h ⊆ U :=
    (closure_minimal hh_supp_sub hh_K.isClosed).trans (union_subset hhre.2.2 hhim.2.2)
  intro j
  obtain ⟨hcs, hts⟩ :=
    hasCompactSupport_and_tsupport_subset_bogovskiiRawCoord hstar hη.1 hη.2.2 hh_cs hh_tsU j
  have hcd := contDiff_bogovskiiRawCoord hη.2.1 hη.1 hh_cd hh_cs j
  refine ⟨⟨hcs.comp_left Complex.zero_re, Complex.reCLM.contDiff.comp hcd,
      (tsupport_comp_subset Complex.zero_re _).trans hts⟩,
    ⟨hcs.comp_left Complex.zero_im, Complex.imCLM.contDiff.comp hcd,
      (tsupport_comp_subset Complex.zero_im _).trans hts⟩⟩

/-- **Exact differentiation shift rule**: for $\eta, h \in C_c^\infty(\mathbb{R}^3)$,
$$\partial_{x_k}(\mathcal{B}_\eta h)_j(x) =
  (\mathcal{B}_\eta (\partial_{x_k} h))_j(x) + (\mathcal{B}_{\partial_{x_k}\eta} h)_j(x).$$ -/
theorem partialDerivComplex_bogovskiiRawCoord {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηs : HasCompactSupport η) {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h)
    (hhs : HasCompactSupport h) (j k : Fin 3) (x : Euclid3) :
    partialDerivComplex k (bogovskiiRawCoord η h j) x =
      bogovskiiRawCoord η (partialDerivComplex k h) j x +
        bogovskiiRawCoord (partialDerivReal k η) h j x := by
  obtain ⟨R₀, _, hηR, hhR⟩ := exists_ball_of_hasCompactSupport_pair hηs hhs
  have hdηR : tsupport (partialDerivReal k η) ⊆ ball 0 R₀ :=
    (tsupport_partialDerivReal_subset k η).trans hηR
  have hdhR : tsupport (partialDerivComplex k h) ⊆ ball 0 R₀ := by
    refine (closure_minimal (fun y hy ↦ ?_) isClosed_closure).trans hhR
    rw [Function.mem_support] at hy; by_contra hnot
    exact hy (by rw [partialDerivComplex_apply, fderiv_of_notMem_tsupport ℝ hnot]; simp)
  let K_w : Set Euclid3 := closedBall (0 : Euclid3) (2 * R₀)
  have hK_w_cpt : CompactSpace K_w := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hμ_w := integrable_one_comap_closedBall (2 * R₀)
  let K_s : Set ℝ := Icc (0 : ℝ) 1
  have hK_s_cpt : CompactSpace K_s := isCompact_iff_compactSpace.mp isCompact_Icc
  have hμ_s := integrable_one_comap_Icc
  let F_w : (Euclid3 × ℝ) × Euclid3 → ℂ := fun p ↦
    (h (p.1.1 + p.2) * (η (p.1.1 - p.1.2 • p.2) : ℂ) +
      h (p.1.1 + p.1.2 • p.2) * (η (p.1.1 - p.2) : ℂ)) * (p.2 j : ℂ)
  have hF_w : ContDiff ℝ ∞ F_w := contDiff_bogovskii_inner hη hh j
  let G_inner : Euclid3 × ℝ → ℂ := fun p ↦ ∫ w : K_w, (1 : ℝ) • F_w (p, (w : Euclid3))
    ∂(volume.comap Subtype.val)
  have hG_inner : ContDiff ℝ ∞ G_inner := by
    rw [← contDiffOn_univ]
    exact TauCeti.contDiffOn_integral_smul_of_contDiffOn hμ_w continuous_subtypeVal isOpen_univ
      hF_w.contDiffOn (fun _ _ _ ↦ mem_univ _)
  let F_s : Euclid3 × ℝ → ℂ := fun p ↦ ((1 + p.2) ^ 2 : ℂ) * G_inner p
  have hF_s : ContDiff ℝ ∞ F_s :=
    (((contDiff_const.add (Complex.ofRealCLM.contDiff.comp contDiff_snd)).pow 2).mul hG_inner)
  have hraw_eq : bogovskiiRawCoord η h j = -fun y : Euclid3 ↦
      ∫ s : K_s, (1 : ℝ) • F_s (y, (s : ℝ)) ∂(volume.comap Subtype.val) := by
    ext y; rw [bogovskiiRawCoord_apply, Pi.neg_apply]; congr 1
    simp only [K_s, one_smul]
    rw [integral_subtype_comap (f := fun s : ℝ ↦ F_s (y, s)) measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp only [F_s, G_inner, K_w, one_smul]
    rw [integral_subtype_comap (f := fun w : Euclid3 ↦ F_w ((y, s), w)) measurableSet_closedBall,
      bogovskii_inner_eq_setIntegral_closedBall hηR hhR j y hs.1]
  let ek : Euclid3 := EuclideanSpace.single k 1
  have hfd_s := (TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hμ_s continuous_subtypeVal
    isOpen_univ (hF_s.of_le (by simp)).contDiffOn (x₀ := x) (fun _ ↦ mem_univ _)).neg
  have hfd_s_int : Integrable (fun s : K_s ↦
      (1 : ℝ) • fderiv ℝ (fun y : Euclid3 ↦ F_s (y, (s : ℝ))) x) (volume.comap Subtype.val) :=
    TauCeti.integrable_smul_of_continuousOn hμ_s continuous_subtypeVal
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0)
        (hF_s.of_le (by simp)).contDiffOn isOpen_univ).continuousOn (fun _ ↦ mem_univ _)
  have hstep1 : partialDerivComplex k (bogovskiiRawCoord η h j) x =
      -∫ s : K_s, fderiv ℝ (fun y : Euclid3 ↦ F_s (y, (s : ℝ))) x ek
        ∂(volume.comap Subtype.val) := by
    rw [partialDerivComplex_apply, hraw_eq, hfd_s.fderiv, neg_apply]; congr 1
    have hc := (ContinuousLinearMap.apply ℝ ℂ ek).integral_comp_comm hfd_s_int
    simpa only [one_smul, ContinuousLinearMap.apply_apply] using hc.symm
  have hstep2 : ∀ s : K_s,
      fderiv ℝ (fun y : Euclid3 ↦ F_s (y, (s : ℝ))) x ek =
        ((1 + (s : ℝ)) ^ 2 : ℂ) * ∫ w : K_w,
          ((partialDerivComplex k h (x + (w : Euclid3)) *
              (η (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
            partialDerivComplex k h (x + (s : ℝ) • (w : Euclid3)) *
              (η (x - (w : Euclid3)) : ℂ)) +
          (h (x + (w : Euclid3)) *
              (partialDerivReal k η (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
            h (x + (s : ℝ) • (w : Euclid3)) *
              (partialDerivReal k η (x - (w : Euclid3)) : ℂ))) *
            (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val) := by
    intro s
    let F_ws : Euclid3 × Euclid3 → ℂ := fun q ↦ F_w ((q.1, (s : ℝ)), q.2)
    have hF_ws : ContDiff ℝ ∞ F_ws :=
      hF_w.comp (((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
    have hfd_w := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hμ_w continuous_subtypeVal
      isOpen_univ (hF_ws.of_le (by simp)).contDiffOn (x₀ := x) (fun _ ↦ mem_univ _)
    have hfd_w_int : Integrable (fun w : K_w ↦
        (1 : ℝ) • fderiv ℝ (fun y : Euclid3 ↦ F_ws (y, (w : Euclid3))) x)
        (volume.comap Subtype.val) :=
      TauCeti.integrable_smul_of_continuousOn hμ_w continuous_subtypeVal
        (ContDiffOn.fderiv_partial_of_isOpen (m := 0)
          (hF_ws.of_le (by simp)).contDiffOn isOpen_univ).continuousOn (fun _ ↦ mem_univ _)
    rw [(hfd_w.const_mul ((1 + (s : ℝ)) ^ 2 : ℂ)).fderiv, smul_apply, smul_eq_mul]; congr 1
    have hcw := (ContinuousLinearMap.apply ℝ ℂ ek).integral_comp_comm hfd_w_int
    dsimp only [ContinuousLinearMap.apply_apply] at hcw
    rw [← hcw]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [one_smul, F_ws, F_w]
    have hd_h1 : HasFDerivAt (fun y : Euclid3 ↦ h (y + (w : Euclid3)))
        (fderiv ℝ h (x + (w : Euclid3))) x := by
      have h0 := (hh.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (w : Euclid3))
      rwa [ContinuousLinearMap.comp_id] at h0
    have hd_h2 : HasFDerivAt (fun y : Euclid3 ↦ h (y + (s : ℝ) • (w : Euclid3)))
        (fderiv ℝ h (x + (s : ℝ) • (w : Euclid3))) x := by
      have h0 := (hh.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const ((s : ℝ) • (w : Euclid3)))
      rwa [ContinuousLinearMap.comp_id] at h0
    have hd_η1 : HasFDerivAt (fun y : Euclid3 ↦ (η (y - (s : ℝ) • (w : Euclid3)) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ η (x - (s : ℝ) • (w : Euclid3)))) x := by
      have h0 := (hη.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const ((s : ℝ) • (w : Euclid3)))
      rw [ContinuousLinearMap.comp_id] at h0
      exact Complex.ofRealCLM.hasFDerivAt.comp x h0
    have hd_η2 : HasFDerivAt (fun y : Euclid3 ↦ (η (y - (w : Euclid3)) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ η (x - (w : Euclid3)))) x := by
      have h0 := (hη.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const (w : Euclid3))
      rw [ContinuousLinearMap.comp_id] at h0
      exact Complex.ofRealCLM.hasFDerivAt.comp x h0
    have hprod := (((hd_h1.mul hd_η1).add (hd_h2.mul hd_η2)).mul_const (((w : Euclid3) j : ℝ) : ℂ))
    refine (congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L ek) hprod.fderiv).trans ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, partialDerivComplex_apply, partialDerivReal_apply]; ring
  rw [hstep1]; simp_rw [hstep2]
  have h_int_w' : ∀ (η' : Euclid3 → ℝ) (h' : Euclid3 → ℂ), Continuous η' → Continuous h' →
      ∀ s : K_s, Integrable (fun w : K_w ↦
        (h' (x + (w : Euclid3)) * (η' (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
          h' (x + (s : ℝ) • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ)) (volume.comap Subtype.val) := fun η' h' hη'c hh'c s ↦ by
    simpa only [one_smul] using TauCeti.integrable_smul_of_continuousOn hμ_w continuous_subtypeVal
      (continuous_bogovskii_inner hη'c hh'c j x).continuousOn (x := (s : ℝ)) (fun _ ↦ mem_univ _)
  have h_int_s' : ∀ (η' : Euclid3 → ℝ) (h' : Euclid3 → ℂ), Continuous η' → Continuous h' →
      Integrable (fun s : K_s ↦ ((1 + (s : ℝ)) ^ 2 : ℂ) * ∫ w : K_w,
        (h' (x + (w : Euclid3)) * (η' (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
          h' (x + (s : ℝ) • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val))
        (volume.comap Subtype.val) := fun η' h' hη'c hh'c ↦ by
    have hIc : Continuous (fun s : ℝ ↦ ∫ w : K_w, (1 : ℝ) •
        ((h' (x + (w : Euclid3)) * (η' (x - s • (w : Euclid3)) : ℂ) +
          h' (x + s • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ)) ∂(volume.comap Subtype.val)) := by
      rw [continuous_iff_continuousAt]
      exact fun s₀ ↦ TauCeti.continuousAt_integral_smul_of_continuousOn hμ_w continuous_subtypeVal
        isOpen_univ (continuous_bogovskii_inner hη'c hh'c j x).continuousOn
        (x₀ := s₀) (fun _ ↦ mem_univ _)
    have hpc : Continuous (fun s : ℝ ↦ ((1 + s) ^ 2 : ℂ) * ∫ w : K_w,
        (h' (x + (w : Euclid3)) * (η' (x - s • (w : Euclid3)) : ℂ) +
          h' (x + s • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val)) :=
      ((continuous_const.add Complex.continuous_ofReal).pow 2).mul
        (by simpa only [one_smul] using hIc)
    simpa only [one_smul] using TauCeti.integrable_smul_of_continuousOn hμ_s continuous_subtypeVal
      (F := fun p : Unit × ℝ ↦ ((1 + p.2) ^ 2 : ℂ) * ∫ w : K_w,
        (h' (x + (w : Euclid3)) * (η' (x - p.2 • (w : Euclid3)) : ℂ) +
          h' (x + p.2 • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val))
      (hpc.comp continuous_snd).continuousOn (x := ()) (fun _ ↦ mem_univ _)
  have hdh_c : Continuous (partialDerivComplex k h) := continuous_partialDerivComplex hh k
  have hdη_c : Continuous (partialDerivReal k η) := (contDiff_partialDerivReal k hη).continuous
  have hsplit_s : (fun s : K_s ↦ ((1 + (s : ℝ)) ^ 2 : ℂ) * ∫ w : K_w,
      ((partialDerivComplex k h (x + (w : Euclid3)) * (η (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
        partialDerivComplex k h (x + (s : ℝ) • (w : Euclid3)) * (η (x - (w : Euclid3)) : ℂ)) +
      (h (x + (w : Euclid3)) * (partialDerivReal k η (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
        h (x + (s : ℝ) • (w : Euclid3)) * (partialDerivReal k η (x - (w : Euclid3)) : ℂ))) *
        (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val)) =
    fun s : K_s ↦
      ((1 + (s : ℝ)) ^ 2 : ℂ) * ∫ w : K_w,
        (partialDerivComplex k h (x + (w : Euclid3)) * (η (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
          partialDerivComplex k h (x + (s : ℝ) • (w : Euclid3)) * (η (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val) +
      ((1 + (s : ℝ)) ^ 2 : ℂ) * ∫ w : K_w,
        (h (x + (w : Euclid3)) * (partialDerivReal k η (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
          h (x + (s : ℝ) • (w : Euclid3)) * (partialDerivReal k η (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val) := by
    ext s
    have hadd_w : (fun w : K_w ↦
        ((partialDerivComplex k h (x + (w : Euclid3)) * (η (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
          partialDerivComplex k h (x + (s : ℝ) • (w : Euclid3)) * (η (x - (w : Euclid3)) : ℂ)) +
        (h (x + (w : Euclid3)) * (partialDerivReal k η (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
          h (x + (s : ℝ) • (w : Euclid3)) * (partialDerivReal k η (x - (w : Euclid3)) : ℂ))) *
          (((w : Euclid3) j : ℝ) : ℂ)) =
      fun w : K_w ↦
        (partialDerivComplex k h (x + (w : Euclid3)) * (η (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
          partialDerivComplex k h (x + (s : ℝ) • (w : Euclid3)) * (η (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ) +
        (h (x + (w : Euclid3)) * (partialDerivReal k η (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
          h (x + (s : ℝ) • (w : Euclid3)) * (partialDerivReal k η (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ) := by ext w; ring
    rw [hadd_w, integral_add (h_int_w' η (partialDerivComplex k h) hη.continuous hdh_c s)
      (h_int_w' (partialDerivReal k η) h hdη_c hh.continuous s), mul_add]
  rw [hsplit_s, integral_add (h_int_s' η (partialDerivComplex k h) hη.continuous hdh_c)
    (h_int_s' (partialDerivReal k η) h hdη_c hh.continuous), neg_add]
  have hback : ∀ (η' : Euclid3 → ℝ) (h' : Euclid3 → ℂ),
      tsupport η' ⊆ ball 0 R₀ → tsupport h' ⊆ ball 0 R₀ →
      -∫ s : K_s, ((1 + (s : ℝ)) ^ 2 : ℂ) * ∫ w : K_w,
        (h' (x + (w : Euclid3)) * (η' (x - (s : ℝ) • (w : Euclid3)) : ℂ) +
          h' (x + (s : ℝ) • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val)
        ∂(volume.comap Subtype.val) = bogovskiiRawCoord η' h' j x := by
    intro η' h' hη'R hh'R; rw [bogovskiiRawCoord_apply]; congr 1
    dsimp only [K_s]
    rw [integral_subtype_comap (f := fun s : ℝ ↦ ((1 + s) ^ 2 : ℂ) * ∫ w : K_w,
        (h' (x + (w : Euclid3)) * (η' (x - s • (w : Euclid3)) : ℂ) +
          h' (x + s • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
          (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val)) measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    dsimp only [K_w]
    rw [integral_subtype_comap (f := fun w : Euclid3 ↦
        (h' (x + w) * (η' (x - s • w) : ℂ) + h' (x + s • w) * (η' (x - w) : ℂ)) * (w j : ℂ))
        measurableSet_closedBall,
      bogovskii_inner_eq_setIntegral_closedBall hη'R hh'R j x hs.1]
  rw [hback η (partialDerivComplex k h) hηR hdhR, hback (partialDerivReal k η) h hdηR hhR]

/-! ### Exact Divergence Identity -/

/-- Euler-type integration by parts on $\mathbb{R}^3$: for $\Phi \in C_c^\infty(\mathbb{R}^3;
\mathbb{C})$, $\int_{\mathbb{R}^3} D\Phi(w)[w]\,dw = -3 \int_{\mathbb{R}^3} \Phi(w)\,dw$. -/
private lemma integral_fderiv_self_eq_neg_three_mul {Φ : Euclid3 → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦs : HasCompactSupport Φ) :
    ∫ w : Euclid3, fderiv ℝ Φ w w = -3 * ∫ w : Euclid3, Φ w := by
  have hcd_j : ∀ j : Fin 3, ContDiff ℝ 1 (fun u : Euclid3 ↦ (u j : ℂ) * Φ u) := fun j ↦
    (Complex.ofRealCLM.contDiff.comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff).mul
      (hΦ.of_le (by simp))
  have hsupp_j : ∀ j : Fin 3, HasCompactSupport (fun u : Euclid3 ↦ (u j : ℂ) * Φ u) := fun j ↦
    hΦs.mono fun u hu ↦ by contrapose hu; simp [hu]
  have hpoint : ∀ w : Euclid3,
      ∑ j : Fin 3, fderiv ℝ (fun u : Euclid3 ↦ (u j : ℂ) * Φ u) w
        (EuclideanSpace.single j 1) = 3 * Φ w + fderiv ℝ Φ w w := by
    intro w
    have hterm : ∀ j : Fin 3,
        fderiv ℝ (fun u : Euclid3 ↦ (u j : ℂ) * Φ u) w (EuclideanSpace.single j 1) =
          Φ w + (w j : ℂ) * fderiv ℝ Φ w (EuclideanSpace.single j 1) := by
      intro j
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp w (PiLp.proj (𝕜 := ℝ) 2 _ j).hasFDerivAt
      refine (congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L (EuclideanSpace.single j 1))
        (h1.mul (hΦ.differentiable (by simp) w).hasFDerivAt).fderiv).trans ?_
      simp [EuclideanSpace.single, smul_eq_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hw_decomp : w = ∑ j : Fin 3, (w j) • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [EuclideanSpace.single, Pi.single_apply]
    have hlin : ∑ j : Fin 3, (w j : ℂ) * fderiv ℝ Φ w (EuclideanSpace.single j 1) =
        fderiv ℝ Φ w w := by
      conv_rhs => arg 2; rw [hw_decomp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Complex.real_smul]
    rw [hlin]; simp
  have hint_Φ : Integrable Φ volume := hΦ.continuous.integrable_of_hasCompactSupport hΦs
  have hint_df : Integrable (fun w : Euclid3 ↦ fderiv ℝ Φ w w) volume :=
    ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_id).integrable_of_hasCompactSupport
      ((hΦs.fderiv ℝ).mono fun w hw ↦ by
        contrapose hw; simp only [Function.mem_support, not_not] at hw ⊢; simp [hw])
  have hsum0 : ∫ w : Euclid3, (3 * Φ w + fderiv ℝ Φ w w) = 0 := by
    calc ∫ w : Euclid3, (3 * Φ w + fderiv ℝ Φ w w)
        = ∫ w : Euclid3, ∑ j : Fin 3,
            fderiv ℝ (fun u : Euclid3 ↦ (u j : ℂ) * Φ u) w (EuclideanSpace.single j 1) := by
          congr 1; ext w; exact (hpoint w).symm
      _ = ∑ j : Fin 3, ∫ w : Euclid3,
            fderiv ℝ (fun u : Euclid3 ↦ (u j : ℂ) * Φ u) w (EuclideanSpace.single j 1) :=
          integral_finsetSum _ fun j _ ↦
            TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hcd_j j) (hsupp_j j) _
      _ = 0 := Finset.sum_eq_zero fun j _ ↦
          TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hcd_j j) (hsupp_j j) _
  rw [integral_add (hint_Φ.const_mul 3) hint_df, integral_const_mul] at hsum0
  linear_combination hsum0

/-- Helper step for the exact divergence identity: computes the radial-derivative integral in $w$
in terms of the $s$-primitives $a, b$ and their derivatives $a', b'$. -/
private lemma bogovskii_div_euler_step {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h) {R₀ : ℝ}
    (hηR : tsupport η ⊆ ball 0 R₀) (hhR : tsupport h ⊆ ball 0 R₀) (x : Euclid3) :
    let K_w : Set Euclid3 := closedBall (0 : Euclid3) (2 * R₀)
    let a : ℝ → ℂ := fun s ↦ ∫ w : K_w, h (x + (w : Euclid3)) *
      (η (x - s • (w : Euclid3)) : ℂ) ∂(volume.comap Subtype.val)
    let b : ℝ → ℂ := fun s ↦ ∫ w : K_w, h (x + s • (w : Euclid3)) *
      (η (x - (w : Euclid3)) : ℂ) ∂(volume.comap Subtype.val)
    let a' : ℝ → ℂ := fun s ↦ ∫ w : K_w, -h (x + (w : Euclid3)) *
      ((fderiv ℝ η (x - s • (w : Euclid3)) (w : Euclid3) : ℝ) : ℂ) ∂(volume.comap Subtype.val)
    let b' : ℝ → ℂ := fun s ↦ ∫ w : K_w, fderiv ℝ h (x + s • (w : Euclid3)) (w : Euclid3) *
      (η (x - (w : Euclid3)) : ℂ) ∂(volume.comap Subtype.val)
    (∀ s : ℝ, HasDerivAt a (a' s) s) ∧
    (∀ s : ℝ, HasDerivAt b (b' s) s) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, a s = ∫ w : Euclid3, h (x + w) * (η (x - s • w) : ℂ)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, b s = ∫ w : Euclid3, h (x + s • w) * (η (x - w) : ℂ)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      ((1 + s) ^ 2 : ℂ) * ∫ w : K_w,
        ((fderiv ℝ h (x + (w : Euclid3)) (w : Euclid3) * (η (x - s • (w : Euclid3)) : ℂ) +
          h (x + (w : Euclid3)) *
            ((fderiv ℝ η (x - s • (w : Euclid3)) (w : Euclid3) : ℝ) : ℂ)) +
        (fderiv ℝ h (x + s • (w : Euclid3)) (w : Euclid3) * (η (x - (w : Euclid3)) : ℂ) +
          h (x + s • (w : Euclid3)) *
            ((fderiv ℝ η (x - (w : Euclid3)) (w : Euclid3) : ℝ) : ℂ)))
        ∂(volume.comap Subtype.val) =
      3 * ((1 + s) ^ 2 : ℂ) * (b s - a s) + ((1 + s) ^ 3 : ℂ) * (b' s - a' s)) := by
  intro K_w a b a' b'
  have hK_w_cpt : CompactSpace K_w := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hμ_w := integrable_one_comap_closedBall (2 * R₀)
  let F : ℝ × Euclid3 → ℂ := fun p ↦ h (x + p.2) * (η (x - p.1 • p.2) : ℂ)
  let G : ℝ × Euclid3 → ℂ := fun p ↦ h (x + p.1 • p.2) * (η (x - p.2) : ℂ)
  have hF_cd : ContDiff ℝ ∞ F :=
    (hh.comp (contDiff_const.add contDiff_snd)).mul
      (Complex.ofRealCLM.contDiff.comp
        (hη.comp (contDiff_const.sub (contDiff_fst.smul contDiff_snd))))
  have hG_cd : ContDiff ℝ ∞ G :=
    (hh.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))).mul
      (Complex.ofRealCLM.contDiff.comp (hη.comp (contDiff_const.sub contDiff_snd)))
  have hF_out : ∀ {s : ℝ} {w : Euclid3}, 0 ≤ s → w ∉ K_w →
      (x + w ∉ tsupport h ∨ x - s • w ∉ tsupport η) := fun hs hw ↦
    (bogovskii_term1_outside hs hw).imp (fun hm h' ↦ hm (hhR h')) (fun hm h' ↦ hm (hηR h'))
  have hG_out : ∀ {s : ℝ} {w : Euclid3}, 0 ≤ s → w ∉ K_w →
      (x + s • w ∉ tsupport h ∨ x - w ∉ tsupport η) := fun hs hw ↦
    (bogovskii_term2_outside hs hw).imp (fun hm h' ↦ hm (hhR h')) (fun hm h' ↦ hm (hηR h'))
  have ha_eq : ∀ s ∈ Icc (0 : ℝ) 1, a s = ∫ w : Euclid3, F (s, w) := by
    intro s hs; dsimp only [a, K_w]
    rw [integral_subtype_comap (f := fun w : Euclid3 ↦ F (s, w)) measurableSet_closedBall,
      ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    by_cases hw : w ∈ closedBall (0 : Euclid3) (2 * R₀)
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      rcases hF_out hs.1 hw with hm | hm
      · simp [F, image_eq_zero_of_notMem_tsupport hm]
      · simp [F, image_eq_zero_of_notMem_tsupport hm]
  have hb_eq : ∀ s ∈ Icc (0 : ℝ) 1, b s = ∫ w : Euclid3, G (s, w) := by
    intro s hs; dsimp only [b, K_w]
    rw [integral_subtype_comap (f := fun w : Euclid3 ↦ G (s, w)) measurableSet_closedBall,
      ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    by_cases hw : w ∈ closedBall (0 : Euclid3) (2 * R₀)
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      rcases hG_out hs.1 hw with hm | hm
      · simp [G, image_eq_zero_of_notMem_tsupport hm]
      · simp [G, image_eq_zero_of_notMem_tsupport hm]
  have ha_deriv : ∀ s : ℝ, HasDerivAt a (a' s) s := by
    intro s
    have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hμ_w continuous_subtypeVal
      isOpen_univ (hF_cd.of_le (by simp)).contDiffOn (x₀ := s) (fun _ ↦ mem_univ _)
    have hint : Integrable (fun w : K_w ↦ (1 : ℝ) • fderiv ℝ (fun t : ℝ ↦ F (t, (w : Euclid3))) s)
        (volume.comap Subtype.val) :=
      TauCeti.integrable_smul_of_continuousOn hμ_w continuous_subtypeVal
        (ContDiffOn.fderiv_partial_of_isOpen (m := 0)
          (hF_cd.of_le (by simp)).contDiffOn isOpen_univ).continuousOn (fun _ ↦ mem_univ _)
    have h1 := hfd.hasDerivAt
    have hc := (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).integral_comp_comm hint
    simp only [ContinuousLinearMap.apply_apply, one_smul] at hc h1
    rw [← hc] at h1
    have ha_f : (fun t : ℝ ↦ ∫ w : K_w, F (t, (w : Euclid3)) ∂(volume.comap Subtype.val)) = a := rfl
    rw [ha_f] at h1
    convert h1 using 1
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    have hline : HasDerivAt (fun t : ℝ ↦ x - t • (w : Euclid3)) (-(w : Euclid3)) s := by
      simpa using ((hasDerivAt_id s).smul_const (w : Euclid3)).const_sub x
    have h_d := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      ((hη.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline)).const_mul
        (h (x + (w : Euclid3)))
    have hd_eq : deriv (fun t : ℝ ↦ F (t, (w : Euclid3))) s = _ := h_d.deriv
    rw [fderiv_apply_one_eq_deriv, hd_eq]
    simp only [Complex.ofRealCLM_apply, map_neg]; ring
  have hb_deriv : ∀ s : ℝ, HasDerivAt b (b' s) s := by
    intro s
    have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hμ_w continuous_subtypeVal
      isOpen_univ (hG_cd.of_le (by simp)).contDiffOn (x₀ := s) (fun _ ↦ mem_univ _)
    have hint : Integrable (fun w : K_w ↦ (1 : ℝ) • fderiv ℝ (fun t : ℝ ↦ G (t, (w : Euclid3))) s)
        (volume.comap Subtype.val) :=
      TauCeti.integrable_smul_of_continuousOn hμ_w continuous_subtypeVal
        (ContDiffOn.fderiv_partial_of_isOpen (m := 0)
          (hG_cd.of_le (by simp)).contDiffOn isOpen_univ).continuousOn (fun _ ↦ mem_univ _)
    have h1 := hfd.hasDerivAt
    have hc := (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).integral_comp_comm hint
    simp only [ContinuousLinearMap.apply_apply, one_smul] at hc h1
    rw [← hc] at h1
    have hb_f : (fun t : ℝ ↦ ∫ w : K_w, G (t, (w : Euclid3)) ∂(volume.comap Subtype.val)) = b := rfl
    rw [hb_f] at h1
    convert h1 using 1
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (w : Euclid3)) (w : Euclid3) s := by
      simpa using ((hasDerivAt_id s).smul_const (w : Euclid3)).const_add x
    have h_d := ((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline).mul_const
      (η (x - (w : Euclid3)) : ℂ)
    have hd_eq : deriv (fun t : ℝ ↦ G (t, (w : Euclid3))) s = _ := h_d.deriv
    rw [fderiv_apply_one_eq_deriv, hd_eq]
  have hF_Euler : ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ w : K_w, (fderiv ℝ h (x + (w : Euclid3)) (w : Euclid3) *
          (η (x - s • (w : Euclid3)) : ℂ) -
        (s : ℂ) * h (x + (w : Euclid3)) *
          ((fderiv ℝ η (x - s • (w : Euclid3)) (w : Euclid3) : ℝ) : ℂ))
        ∂(volume.comap Subtype.val) = -3 * a s := by
    intro s hs
    have hΦ_cd : ContDiff ℝ ∞ (fun w : Euclid3 ↦ F (s, w)) :=
      hF_cd.comp (contDiff_const.prodMk contDiff_id)
    have hΦ_cs : HasCompactSupport (fun w : Euclid3 ↦ F (s, w)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R₀)) fun w hw ↦ by
        rw [Function.mem_support] at hw; by_contra hnot; apply hw
        rcases hF_out hs.1 hnot with hm | hm
        · simp [F, image_eq_zero_of_notMem_tsupport hm]
        · simp [F, image_eq_zero_of_notMem_tsupport hm]
    dsimp only [K_w]
    rw [integral_subtype_comap (f := fun w : Euclid3 ↦
        fderiv ℝ h (x + w) w * (η (x - s • w) : ℂ) -
          (s : ℂ) * h (x + w) * ((fderiv ℝ η (x - s • w) w : ℝ) : ℂ)) measurableSet_closedBall,
      ← integral_indicator measurableSet_closedBall, ha_eq s hs,
      ← integral_fderiv_self_eq_neg_three_mul hΦ_cd hΦ_cs]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    have hfd_pt : fderiv ℝ (fun u : Euclid3 ↦ F (s, u)) w w =
        fderiv ℝ h (x + w) w * (η (x - s • w) : ℂ) -
          (s : ℂ) * h (x + w) * ((fderiv ℝ η (x - s • w) w : ℝ) : ℂ) := by
      have hd1 : HasFDerivAt (fun u : Euclid3 ↦ h (x + u)) (fderiv ℝ h (x + w)) w := by
        have h0 := (hh.differentiable (by simp) _).hasFDerivAt.comp w
          ((hasFDerivAt_id w).const_add x)
        rwa [ContinuousLinearMap.comp_id] at h0
      have hd2 : HasFDerivAt (fun u : Euclid3 ↦ (η (x - s • u) : ℂ))
          (Complex.ofRealCLM.comp ((fderiv ℝ η (x - s • w)).comp
            ((-s) • ContinuousLinearMap.id ℝ Euclid3))) w := by
        have hlin : HasFDerivAt (fun u : Euclid3 ↦ x - s • u)
            ((-s) • ContinuousLinearMap.id ℝ Euclid3) w := by
          have h0 := ((-s) • ContinuousLinearMap.id ℝ Euclid3).hasFDerivAt (x := w) |>.const_add x
          have heq : (fun u : Euclid3 ↦ x + ((-s) • ContinuousLinearMap.id ℝ Euclid3) u) =
              fun u : Euclid3 ↦ x - s • u := by ext u; simp [sub_eq_add_neg]
          rwa [heq] at h0
        exact Complex.ofRealCLM.hasFDerivAt.comp w
          ((hη.differentiable (by simp) _).hasFDerivAt.comp w hlin)
      refine (congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L w) (hd1.mul hd2).fderiv).trans ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]; push_cast; ring
    by_cases hw : w ∈ closedBall (0 : Euclid3) (2 * R₀)
    · rw [indicator_of_mem hw, hfd_pt]
    · rw [indicator_of_notMem hw, hfd_pt]
      rcases hF_out hs.1 hw with hm | hm
      · rw [image_eq_zero_of_notMem_tsupport hm, fderiv_of_notMem_tsupport ℝ hm]; simp
      · rw [image_eq_zero_of_notMem_tsupport hm, fderiv_of_notMem_tsupport ℝ hm]; simp
  have hG_Euler : ∀ s ∈ Icc (0 : ℝ) 1,
      ∫ w : K_w, ((s : ℂ) * fderiv ℝ h (x + s • (w : Euclid3)) (w : Euclid3) *
          (η (x - (w : Euclid3)) : ℂ) -
        h (x + s • (w : Euclid3)) *
          ((fderiv ℝ η (x - (w : Euclid3)) (w : Euclid3) : ℝ) : ℂ))
        ∂(volume.comap Subtype.val) = -3 * b s := by
    intro s hs
    have hΦ_cd : ContDiff ℝ ∞ (fun w : Euclid3 ↦ G (s, w)) :=
      hG_cd.comp (contDiff_const.prodMk contDiff_id)
    have hΦ_cs : HasCompactSupport (fun w : Euclid3 ↦ G (s, w)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R₀)) fun w hw ↦ by
        rw [Function.mem_support] at hw; by_contra hnot; apply hw
        rcases hG_out hs.1 hnot with hm | hm
        · simp [G, image_eq_zero_of_notMem_tsupport hm]
        · simp [G, image_eq_zero_of_notMem_tsupport hm]
    dsimp only [K_w]
    rw [integral_subtype_comap (f := fun w : Euclid3 ↦
        (s : ℂ) * fderiv ℝ h (x + s • w) w * (η (x - w) : ℂ) -
          h (x + s • w) * ((fderiv ℝ η (x - w) w : ℝ) : ℂ)) measurableSet_closedBall,
      ← integral_indicator measurableSet_closedBall, hb_eq s hs,
      ← integral_fderiv_self_eq_neg_three_mul hΦ_cd hΦ_cs]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    have hfd_pt : fderiv ℝ (fun u : Euclid3 ↦ G (s, u)) w w =
        (s : ℂ) * fderiv ℝ h (x + s • w) w * (η (x - w) : ℂ) -
          h (x + s • w) * ((fderiv ℝ η (x - w) w : ℝ) : ℂ) := by
      have hd1 : HasFDerivAt (fun u : Euclid3 ↦ h (x + s • u))
          ((fderiv ℝ h (x + s • w)).comp (s • ContinuousLinearMap.id ℝ Euclid3)) w :=
        (hh.differentiable (by simp) _).hasFDerivAt.comp w
          ((s • ContinuousLinearMap.id ℝ Euclid3).hasFDerivAt.const_add x)
      have hd2 : HasFDerivAt (fun u : Euclid3 ↦ (η (x - u) : ℂ))
          (Complex.ofRealCLM.comp ((fderiv ℝ η (x - w)).comp
            (-ContinuousLinearMap.id ℝ Euclid3))) w :=
        Complex.ofRealCLM.hasFDerivAt.comp w
          ((hη.differentiable (by simp) _).hasFDerivAt.comp w ((hasFDerivAt_id w).const_sub x))
      refine (congrArg (fun L : Euclid3 →L[ℝ] ℂ ↦ L w) (hd1.mul hd2).fderiv).trans ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        neg_apply, ContinuousLinearMap.id_apply, map_smul, map_neg, Complex.real_smul,
        smul_eq_mul]; ring
    by_cases hw : w ∈ closedBall (0 : Euclid3) (2 * R₀)
    · rw [indicator_of_mem hw, hfd_pt]
    · rw [indicator_of_notMem hw, hfd_pt]
      rcases hG_out hs.1 hw with hm | hm
      · rw [image_eq_zero_of_notMem_tsupport hm, fderiv_of_notMem_tsupport ℝ hm]; simp
      · rw [image_eq_zero_of_notMem_tsupport hm, fderiv_of_notMem_tsupport ℝ hm]; simp
  refine ⟨ha_deriv, hb_deriv, ha_eq, hb_eq, fun s hs ↦ ?_⟩
  have h_int_K : ∀ (g : Euclid3 → ℂ), Continuous g →
      Integrable (fun w : K_w ↦ g (w : Euclid3)) (volume.comap Subtype.val) := fun g hg ↦ by
    simpa only [one_smul] using TauCeti.integrable_smul_of_continuousOn hμ_w
      continuous_subtypeVal (F := fun p : Unit × Euclid3 ↦ g p.2)
      (hg.comp continuous_snd).continuousOn (x := ()) (fun _ ↦ mem_univ _)
  have hdh_c : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have hdη_c : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have h1a : Continuous (fun w : Euclid3 ↦ fderiv ℝ h (x + w) w) :=
    (hdh_c.comp (continuous_const.add continuous_id)).clm_apply continuous_id
  have h1b : Continuous (fun w : Euclid3 ↦ (η (x - s • w) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (hη.continuous.comp (continuous_const.sub (continuous_const_smul s)))
  have h1c : Continuous (fun w : Euclid3 ↦ h (x + w)) :=
    hh.continuous.comp (continuous_const.add continuous_id)
  have h1d : Continuous (fun w : Euclid3 ↦ ((fderiv ℝ η (x - s • w) w : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((hdη_c.comp (continuous_const.sub (continuous_const_smul s))).clm_apply continuous_id)
  have h2a : Continuous (fun w : Euclid3 ↦ fderiv ℝ h (x + s • w) w) :=
    (hdh_c.comp (continuous_const.add (continuous_const_smul s))).clm_apply continuous_id
  have h2b : Continuous (fun w : Euclid3 ↦ (η (x - w) : ℂ)) :=
    Complex.continuous_ofReal.comp (hη.continuous.comp (continuous_const.sub continuous_id))
  have h2c : Continuous (fun w : Euclid3 ↦ h (x + s • w)) :=
    hh.continuous.comp (continuous_const.add (continuous_const_smul s))
  have h2d : Continuous (fun w : Euclid3 ↦ ((fderiv ℝ η (x - w) w : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((hdη_c.comp (continuous_const.sub continuous_id)).clm_apply continuous_id)
  let g1 : Euclid3 → ℂ := fun w ↦ fderiv ℝ h (x + w) w * (η (x - s • w) : ℂ) -
    (s : ℂ) * h (x + w) * ((fderiv ℝ η (x - s • w) w : ℝ) : ℂ)
  let g2 : Euclid3 → ℂ := fun w ↦ (s : ℂ) * fderiv ℝ h (x + s • w) w * (η (x - w) : ℂ) -
    h (x + s • w) * ((fderiv ℝ η (x - w) w : ℝ) : ℂ)
  let g3 : Euclid3 → ℂ := fun w ↦ -h (x + w) * ((fderiv ℝ η (x - s • w) w : ℝ) : ℂ)
  let g4 : Euclid3 → ℂ := fun w ↦ fderiv ℝ h (x + s • w) w * (η (x - w) : ℂ)
  have hc1 : Continuous g1 := (h1a.mul h1b).sub ((continuous_const.mul h1c).mul h1d)
  have hc2 : Continuous g2 := ((continuous_const.mul h2a).mul h2b).sub (h2c.mul h2d)
  have hc3 : Continuous g3 := h1c.neg.mul h1d
  have hc4 : Continuous g4 := h2a.mul h2b
  have halg : (fun w : K_w ↦
      ((fderiv ℝ h (x + (w : Euclid3)) (w : Euclid3) * (η (x - s • (w : Euclid3)) : ℂ) +
        h (x + (w : Euclid3)) * ((fderiv ℝ η (x - s • (w : Euclid3)) (w : Euclid3) : ℝ) : ℂ)) +
      (fderiv ℝ h (x + s • (w : Euclid3)) (w : Euclid3) * (η (x - (w : Euclid3)) : ℂ) +
        h (x + s • (w : Euclid3)) *
          ((fderiv ℝ η (x - (w : Euclid3)) (w : Euclid3) : ℝ) : ℂ)))) =
    fun w : K_w ↦ (g1 w - g2 w) + (1 + s : ℂ) * (g4 w - g3 w) := by
    ext w; simp only [g1, g2, g3, g4]; ring
  have hi12 : Integrable (fun w : K_w ↦ g1 w - g2 w) (volume.comap Subtype.val) :=
    h_int_K _ (hc1.sub hc2)
  have hi43 : Integrable (fun w : K_w ↦ (1 + s : ℂ) * (g4 w - g3 w)) (volume.comap Subtype.val) :=
    h_int_K _ (continuous_const.mul (hc4.sub hc3))
  rw [halg, integral_add hi12 hi43, integral_sub (h_int_K _ hc1) (h_int_K _ hc2),
    integral_const_mul, integral_sub (h_int_K _ hc4) (h_int_K _ hc3), hF_Euler s hs, hG_Euler s hs]
  change ((1 + s) ^ 2 : ℂ) * (-3 * a s - -3 * b s + (1 + s : ℂ) * (b' s - a' s)) = _
  ring

/-- **Exact divergence identity for the non-singular Bogovskii operator**: for all
$\eta \in C_c^\infty(\mathbb{R}^3; \mathbb{R})$ and $h \in C_c^\infty(\mathbb{R}^3; \mathbb{C})$,
$$\mathrm{div}(\mathcal{B}_\eta h)(x) =
  \Bigl(\int_{\mathbb{R}^3} \eta\Bigr)\,h(x) - \Bigl(\int_{\mathbb{R}^3} h\Bigr)\,\eta(x).$$ -/
theorem divOfGrad_classicalGrad_bogovskiiRaw {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηs : HasCompactSupport η) {h : Euclid3 → ℂ} (hh : ContDiff ℝ ∞ h)
    (hhs : HasCompactSupport h) (x : Euclid3) :
    divOfGrad (classicalGradVec3C (bogovskiiRaw η h) x) =
      ((∫ y : Euclid3, η y : ℝ) : ℂ) * h x - (∫ y : Euclid3, h y) * (η x : ℂ) := by
  obtain ⟨R₀, _, hηR, hhR⟩ := exists_ball_of_hasCompactSupport_pair hηs hhs
  have hdηR : ∀ k : Fin 3, tsupport (partialDerivReal k η) ⊆ ball 0 R₀ := fun k ↦
    (tsupport_partialDerivReal_subset k η).trans hηR
  have hdhR : ∀ k : Fin 3, tsupport (partialDerivComplex k h) ⊆ ball 0 R₀ := fun k ↦ by
    refine (closure_minimal (fun y hy ↦ ?_) isClosed_closure).trans hhR
    rw [Function.mem_support] at hy; by_contra hnot
    exact hy (by rw [partialDerivComplex_apply, fderiv_of_notMem_tsupport ℝ hnot]; simp)
  let K_w : Set Euclid3 := closedBall (0 : Euclid3) (2 * R₀)
  have hK_w_cpt : CompactSpace K_w := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hμ_w := integrable_one_comap_closedBall (2 * R₀)
  let a : ℝ → ℂ := fun s ↦ ∫ w : K_w, h (x + (w : Euclid3)) *
    (η (x - s • (w : Euclid3)) : ℂ) ∂(volume.comap Subtype.val)
  let b : ℝ → ℂ := fun s ↦ ∫ w : K_w, h (x + s • (w : Euclid3)) *
    (η (x - (w : Euclid3)) : ℂ) ∂(volume.comap Subtype.val)
  let a' : ℝ → ℂ := fun s ↦ ∫ w : K_w, -h (x + (w : Euclid3)) *
    ((fderiv ℝ η (x - s • (w : Euclid3)) (w : Euclid3) : ℝ) : ℂ) ∂(volume.comap Subtype.val)
  let b' : ℝ → ℂ := fun s ↦ ∫ w : K_w, fderiv ℝ h (x + s • (w : Euclid3)) (w : Euclid3) *
    (η (x - (w : Euclid3)) : ℂ) ∂(volume.comap Subtype.val)
  obtain ⟨ha_deriv, hb_deriv, ha_eq, hb_eq, hdiv_step⟩ :=
    bogovskii_div_euler_step hη hh hηR hhR x
  have hdiv_eq : divOfGrad (classicalGradVec3C (bogovskiiRaw η h) x) =
      -∫ s in (0 : ℝ)..1,
        (3 * ((1 + s) ^ 2 : ℂ) * (b s - a s) + ((1 + s) ^ 3 : ℂ) * (b' s - a' s)) := by
    rw [divOfGrad_def]
    have h_int_w' : ∀ (j : Fin 3) (η' : Euclid3 → ℝ) (h' : Euclid3 → ℂ),
        Continuous η' → Continuous h' → ∀ s : ℝ,
        Integrable (fun w : K_w ↦
          (h' (x + (w : Euclid3)) * (η' (x - s • (w : Euclid3)) : ℂ) +
            h' (x + s • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
            (((w : Euclid3) j : ℝ) : ℂ)) (volume.comap Subtype.val) := fun j η' h' hη'c hh'c s ↦ by
      simpa only [one_smul] using TauCeti.integrable_smul_of_continuousOn hμ_w
        continuous_subtypeVal (continuous_bogovskii_inner hη'c hh'c j x).continuousOn
        (x := s) (fun _ ↦ mem_univ _)
    have h_int_s' : ∀ (j : Fin 3) (η' : Euclid3 → ℝ) (h' : Euclid3 → ℂ),
        Continuous η' → Continuous h' →
        IntegrableOn (fun s : ℝ ↦ ((1 + s) ^ 2 : ℂ) * ∫ w : K_w,
          (h' (x + (w : Euclid3)) * (η' (x - s • (w : Euclid3)) : ℂ) +
            h' (x + s • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
            (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val))
          (Icc (0 : ℝ) 1) volume := fun j η' h' hη'c hh'c ↦ by
      have hIc : Continuous (fun s : ℝ ↦ ∫ w : K_w, (1 : ℝ) •
          ((h' (x + (w : Euclid3)) * (η' (x - s • (w : Euclid3)) : ℂ) +
            h' (x + s • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
            (((w : Euclid3) j : ℝ) : ℂ)) ∂(volume.comap Subtype.val)) := by
        rw [continuous_iff_continuousAt]
        exact fun s₀ ↦ TauCeti.continuousAt_integral_smul_of_continuousOn hμ_w
          continuous_subtypeVal isOpen_univ (continuous_bogovskii_inner hη'c hh'c j x).continuousOn
          (x₀ := s₀) (fun _ ↦ mem_univ _)
      exact (((continuous_const.add Complex.continuous_ofReal).pow 2).mul
        (by simpa only [one_smul] using hIc)).continuousOn.integrableOn_Icc
    have hcoord : ∀ j : Fin 3,
        classicalGradVec3C (bogovskiiRaw η h) x (j, j) =
          -∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) * ∫ w : K_w,
            ((partialDerivComplex j h (x + (w : Euclid3)) * (η (x - s • (w : Euclid3)) : ℂ) +
              h (x + (w : Euclid3)) * (partialDerivReal j η (x - s • (w : Euclid3)) : ℂ)) +
            (partialDerivComplex j h (x + s • (w : Euclid3)) * (η (x - (w : Euclid3)) : ℂ) +
              h (x + s • (w : Euclid3)) * (partialDerivReal j η (x - (w : Euclid3)) : ℂ))) *
              (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val) := by
      intro j
      rw [classicalGradVec3C_eq_partialDerivComplex (fun i ↦
          (contDiff_bogovskiiRawCoord hη hηs hh hhs i).differentiable (by simp) x),
        show (fun y ↦ bogovskiiRaw η h y j) = bogovskiiRawCoord η h j from rfl,
        partialDerivComplex_bogovskiiRawCoord hη hηs hh hhs j j x,
        bogovskiiRawCoord_apply, bogovskiiRawCoord_apply]
      have h_iK : ∀ (η' : Euclid3 → ℝ) (h' : Euclid3 → ℂ),
          tsupport η' ⊆ ball 0 R₀ → tsupport h' ⊆ ball 0 R₀ →
          ∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) * ∫ w : Euclid3,
            (h' (x + w) * (η' (x - s • w) : ℂ) + h' (x + s • w) * (η' (x - w) : ℂ)) * (w j : ℂ) =
          ∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) * ∫ w : K_w,
            (h' (x + (w : Euclid3)) * (η' (x - s • (w : Euclid3)) : ℂ) +
              h' (x + s • (w : Euclid3)) * (η' (x - (w : Euclid3)) : ℂ)) *
              (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val) :=
        fun η' h' hη'R hh'R ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          dsimp only [K_w]
          rw [bogovskii_inner_eq_setIntegral_closedBall hη'R hh'R j x hs.1,
            ← integral_subtype_comap (f := fun w : Euclid3 ↦
              (h' (x + w) * (η' (x - s • w) : ℂ) + h' (x + s • w) * (η' (x - w) : ℂ)) *
                (w j : ℂ)) measurableSet_closedBall]
      have hdh_c : Continuous (partialDerivComplex j h) := continuous_partialDerivComplex hh j
      have hdη_c : Continuous (partialDerivReal j η) := (contDiff_partialDerivReal j hη).continuous
      rw [h_iK η (partialDerivComplex j h) hηR (hdhR j),
        h_iK (partialDerivReal j η) h (hdηR j) hhR, ← neg_add, ← integral_add
          (h_int_s' j η (partialDerivComplex j h) hη.continuous hdh_c)
          (h_int_s' j (partialDerivReal j η) h hdη_c hh.continuous)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      rw [← mul_add, ← integral_add
        (h_int_w' j η (partialDerivComplex j h) hη.continuous hdh_c s)
        (h_int_w' j (partialDerivReal j η) h hdη_c hh.continuous s)]
      congr 1; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); ring
    simp_rw [hcoord, Finset.sum_neg_distrib]
    congr 1
    have hterm_int_w : ∀ (j : Fin 3) (s : ℝ), Integrable (fun w : K_w ↦
        ((partialDerivComplex j h (x + (w : Euclid3)) * (η (x - s • (w : Euclid3)) : ℂ) +
          h (x + (w : Euclid3)) * (partialDerivReal j η (x - s • (w : Euclid3)) : ℂ)) +
        (partialDerivComplex j h (x + s • (w : Euclid3)) * (η (x - (w : Euclid3)) : ℂ) +
          h (x + s • (w : Euclid3)) * (partialDerivReal j η (x - (w : Euclid3)) : ℂ))) *
          (((w : Euclid3) j : ℝ) : ℂ)) (volume.comap Subtype.val) := fun j s ↦ by
      have heq : (fun w : K_w ↦
          ((partialDerivComplex j h (x + (w : Euclid3)) * (η (x - s • (w : Euclid3)) : ℂ) +
            h (x + (w : Euclid3)) * (partialDerivReal j η (x - s • (w : Euclid3)) : ℂ)) +
          (partialDerivComplex j h (x + s • (w : Euclid3)) * (η (x - (w : Euclid3)) : ℂ) +
            h (x + s • (w : Euclid3)) * (partialDerivReal j η (x - (w : Euclid3)) : ℂ))) *
            (((w : Euclid3) j : ℝ) : ℂ)) =
        (fun w : K_w ↦ (partialDerivComplex j h (x + (w : Euclid3)) *
            (η (x - s • (w : Euclid3)) : ℂ) +
          partialDerivComplex j h (x + s • (w : Euclid3)) * (η (x - (w : Euclid3)) : ℂ)) *
            (((w : Euclid3) j : ℝ) : ℂ)) +
        (fun w : K_w ↦ (h (x + (w : Euclid3)) *
            (partialDerivReal j η (x - s • (w : Euclid3)) : ℂ) +
          h (x + s • (w : Euclid3)) * (partialDerivReal j η (x - (w : Euclid3)) : ℂ)) *
            (((w : Euclid3) j : ℝ) : ℂ)) := by ext w; simp only [Pi.add_apply]; ring
      rw [heq]
      exact (h_int_w' j η (partialDerivComplex j h) hη.continuous
          (continuous_partialDerivComplex hh j) s).add
        (h_int_w' j (partialDerivReal j η) h (contDiff_partialDerivReal j hη).continuous
          hh.continuous s)
    have hterm_int_s : ∀ j : Fin 3, IntegrableOn (fun s : ℝ ↦ ((1 + s) ^ 2 : ℂ) * ∫ w : K_w,
        ((partialDerivComplex j h (x + (w : Euclid3)) * (η (x - s • (w : Euclid3)) : ℂ) +
          h (x + (w : Euclid3)) * (partialDerivReal j η (x - s • (w : Euclid3)) : ℂ)) +
        (partialDerivComplex j h (x + s • (w : Euclid3)) * (η (x - (w : Euclid3)) : ℂ) +
          h (x + s • (w : Euclid3)) * (partialDerivReal j η (x - (w : Euclid3)) : ℂ))) *
          (((w : Euclid3) j : ℝ) : ℂ) ∂(volume.comap Subtype.val)) (Icc (0 : ℝ) 1) volume := by
      intro j
      refine ((h_int_s' j η (partialDerivComplex j h) hη.continuous
        (continuous_partialDerivComplex hh j)).add
        (h_int_s' j (partialDerivReal j η) h (contDiff_partialDerivReal j hη).continuous
          hh.continuous)).congr_fun (fun s _ ↦ ?_) measurableSet_Icc
      simp only [Pi.add_apply, ← mul_add, ← integral_add
        (h_int_w' j η (partialDerivComplex j h) hη.continuous
          (continuous_partialDerivComplex hh j) s)
        (h_int_w' j (partialDerivReal j η) h (contDiff_partialDerivReal j hη).continuous
          hh.continuous s)]
      congr 1; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); ring
    rw [← integral_finsetSum _ (fun j _ ↦ hterm_int_s j), intervalIntegral.integral_of_le
      zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    rw [← Finset.mul_sum, ← integral_finsetSum _ (fun j _ ↦ hterm_int_w j s), ← hdiv_step s hs]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    have hw_eq : (w : Euclid3) =
        ∑ j : Fin 3, ((w : Euclid3) j) • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [EuclideanSpace.single, Pi.single_apply]
    have hlinC : ∀ L : Euclid3 →L[ℝ] ℂ, L (w : Euclid3) =
        ∑ j : Fin 3, L (EuclideanSpace.single j 1) * (((w : Euclid3) j : ℝ) : ℂ) := by
      intro L; conv_lhs => rw [hw_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Complex.real_smul, mul_comm]
    have hlinR : ∀ L : Euclid3 →L[ℝ] ℝ, ((L (w : Euclid3) : ℝ) : ℂ) =
        ∑ j : Fin 3, ((L (EuclideanSpace.single j 1) : ℝ) : ℂ) * (((w : Euclid3) j : ℝ) : ℂ) := by
      intro L; conv_lhs => rw [hw_eq]
      rw [map_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, smul_eq_mul, Complex.ofReal_mul, mul_comm]
    dsimp only
    rw [hlinC (fderiv ℝ h (x + (w : Euclid3))), hlinR (fderiv ℝ η (x - s • (w : Euclid3))),
      hlinC (fderiv ℝ h (x + s • (w : Euclid3))), hlinR (fderiv ℝ η (x - (w : Euclid3)))]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      partialDerivComplex_apply, partialDerivReal_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let Φ : ℝ → ℂ := fun s ↦ ((1 + s) ^ 3 : ℂ) * (b s - a s)
  have hΦ_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt Φ (3 * ((1 + s) ^ 2 : ℂ) * (b s - a s) + ((1 + s) ^ 3 : ℂ) * (b' s - a' s)) s := by
    intro s _
    have h1r : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 3) (3 * (1 + s) ^ 2) s := by
      have h0 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) 1 s := (hasDerivAt_id s).const_add 1
      convert h0.fun_pow' 3 using 1; simp [Finset.sum_range_succ]; ring
    have h1 : HasDerivAt (fun t : ℝ ↦ ((1 + t) ^ 3 : ℂ)) (3 * ((1 + s) ^ 2 : ℂ)) s := by
      convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1r using 1
      · ext t; simp
      · simp
    convert h1.mul ((hb_deriv s).sub (ha_deriv s)) using 1
  have hΦ'_cont : Continuous (fun s : ℝ ↦
      3 * ((1 + s) ^ 2 : ℂ) * (b s - a s) + ((1 + s) ^ 3 : ℂ) * (b' s - a' s)) := by
    have ha_c : Continuous a := continuous_iff_continuousAt.mpr fun s₀ ↦ by
      have hFc : Continuous (fun p : ℝ × Euclid3 ↦ h (x + p.2) * (η (x - p.1 • p.2) : ℂ)) :=
        (hh.continuous.comp (continuous_const.add continuous_snd)).mul
          (Complex.continuous_ofReal.comp
            (hη.continuous.comp (continuous_const.sub (continuous_fst.smul continuous_snd))))
      simpa only [a, one_smul] using TauCeti.continuousAt_integral_smul_of_continuousOn hμ_w
        continuous_subtypeVal isOpen_univ hFc.continuousOn (x₀ := s₀) (fun _ ↦ mem_univ _)
    have hb_c : Continuous b := continuous_iff_continuousAt.mpr fun s₀ ↦ by
      have hGc : Continuous (fun p : ℝ × Euclid3 ↦ h (x + p.1 • p.2) * (η (x - p.2) : ℂ)) :=
        (hh.continuous.comp (continuous_const.add (continuous_fst.smul continuous_snd))).mul
          (Complex.continuous_ofReal.comp
            (hη.continuous.comp (continuous_const.sub continuous_snd)))
      simpa only [b, one_smul] using TauCeti.continuousAt_integral_smul_of_continuousOn hμ_w
        continuous_subtypeVal isOpen_univ hGc.continuousOn (x₀ := s₀) (fun _ ↦ mem_univ _)
    have ha'_c : Continuous a' := continuous_iff_continuousAt.mpr fun s₀ ↦ by
      have hc : Continuous (fun p : ℝ × Euclid3 ↦
          -h (x + p.2) * ((fderiv ℝ η (x - p.1 • p.2) p.2 : ℝ) : ℂ)) :=
        (hh.continuous.comp (continuous_const.add continuous_snd)).neg.mul
          (Complex.continuous_ofReal.comp (((hη.continuous_fderiv (by simp)).comp
            (continuous_const.sub (continuous_fst.smul continuous_snd))).clm_apply
              continuous_snd))
      simpa only [a', one_smul] using TauCeti.continuousAt_integral_smul_of_continuousOn hμ_w
        continuous_subtypeVal isOpen_univ hc.continuousOn (x₀ := s₀) (fun _ ↦ mem_univ _)
    have hb'_c : Continuous b' := continuous_iff_continuousAt.mpr fun s₀ ↦ by
      have hc : Continuous (fun p : ℝ × Euclid3 ↦
          fderiv ℝ h (x + p.1 • p.2) p.2 * (η (x - p.2) : ℂ)) :=
        (((hh.continuous_fderiv (by simp)).comp
          (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply
            continuous_snd).mul
          (Complex.continuous_ofReal.comp
            (hη.continuous.comp (continuous_const.sub continuous_snd)))
      simpa only [b', one_smul] using TauCeti.continuousAt_integral_smul_of_continuousOn hμ_w
        continuous_subtypeVal isOpen_univ hc.continuousOn (x₀ := s₀) (fun _ ↦ mem_univ _)
    exact ((continuous_const.mul ((continuous_const.add Complex.continuous_ofReal).pow 2)).mul
        (hb_c.sub ha_c)).add
      (((continuous_const.add Complex.continuous_ofReal).pow 3).mul (hb'_c.sub ha'_c))
  rw [hdiv_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
    (hΦ'_cont.intervalIntegrable 0 1)]
  have h1_eq : b 1 = a 1 := by simp only [a, b, one_smul]
  have ha0 : a 0 = (∫ y : Euclid3, h y) * (η x : ℂ) :=
    (ha_eq 0 ⟨le_rfl, zero_le_one⟩).trans (by
      simp only [zero_smul, sub_zero, integral_mul_const]
      rw [integral_add_left_eq_self h x])
  have hb0 : b 0 = ((∫ y : Euclid3, η y : ℝ) : ℂ) * h x :=
    (hb_eq 0 ⟨le_rfl, zero_le_one⟩).trans (by
      simp only [zero_smul, add_zero, integral_const_mul]
      rw [show (∫ a : Euclid3, (η (x - a) : ℂ)) = ((∫ a : Euclid3, η (x - a) : ℝ) : ℂ) from
          Complex.ofRealLI.integral_comp_comm (fun a : Euclid3 ↦ η (x - a)),
        integral_sub_left_eq_self η volume x, mul_comm])
  simp only [Φ, h1_eq, sub_self, mul_zero, ha0, hb0, Complex.ofReal_zero]; ring

/-! ### Non-Singular $L^q \to L^q$ Estimate -/

/-- **Non-singular $L^q \to L^q$ bound for `bogovskiiRawCoord`**: for every $R_0 > 0$,
continuous $\eta$ with $\mathrm{supp} \eta \subseteq B(0, R_0)$, and $q \ge 1$, there exists
$C \in \mathbb{R}_{\ge 0}$ (independent of $h$ and $j$) such that for every continuous $h$ with
$\mathrm{supp} h \subseteq B(0, R_0)$,
$$\|(\mathcal{B}_\eta h)_j\|_{L^q(\mathbb{R}^3)} \le C\,\|h\|_{L^q(\mathbb{R}^3)}.$$ -/
theorem exists_eLpNorm_bogovskiiRawCoord_le {η : Euclid3 → ℝ} (hηc : Continuous η)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hηR : tsupport η ⊆ ball 0 R₀) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ≥0, ∀ (j : Fin 3) (h : Euclid3 → ℂ), Continuous h → tsupport h ⊆ ball 0 R₀ →
      eLpNorm (bogovskiiRawCoord η h j) (ENNReal.ofReal q) volume ≤
        C * eLpNorm h (ENNReal.ofReal q) volume := by
  have hηs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀)
      (subset_tsupport η |>.trans (hηR.trans ball_subset_closedBall))
  obtain ⟨M, hM⟩ := hηc.norm.bddAbove_range_of_hasCompactSupport hηs.norm
  have hM0 : 0 ≤ M := (norm_nonneg (η 0)).trans (hM ⟨0, rfl⟩)
  let K_w : Set Euclid3 := closedBall (0 : Euclid3) (2 * R₀)
  have hvol_ne : volume K_w ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  let C_e : ℝ≥0∞ := ENNReal.ofReal (16 * R₀ * M) * volume K_w
  have hC_ne : C_e ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne
  refine ⟨C_e.toNNReal, fun j h hhc hhR ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC_ne]
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (continuous_bogovskiiRawCoord hηc hηR hhc hhR j).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hhc.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq_pos.le]
  let ν_s : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let ν_w : Measure Euclid3 := volume.restrict K_w
  let f : Euclid3 → ℝ → Euclid3 → ℝ≥0∞ := fun x s w ↦ ‖h (x + w)‖ₑ + ‖h (x + s • w)‖ₑ
  have hpt : ∀ x : Euclid3, ‖bogovskiiRawCoord η h j x‖ₑ ≤
      ENNReal.ofReal (8 * R₀ * M) * ∫⁻ s, (∫⁻ w, f x s w ∂ν_w) ∂ν_s := by
    intro x
    rw [bogovskiiRawCoord_apply, eNorm_neg]
    calc ‖∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) * ∫ w : Euclid3,
            (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ)‖ₑ
        ≤ ∫⁻ s, ‖((1 + s) ^ 2 : ℂ) * ∫ w : Euclid3,
            (h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) *
              (w j : ℂ)‖ₑ ∂ν_s :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ s, ENNReal.ofReal (8 * R₀ * M) * (∫⁻ w, f x s w ∂ν_w) ∂ν_s := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
          rw [bogovskii_inner_eq_setIntegral_closedBall hηR hhR j x hs.1, eNorm_mul]
          have h1s : ‖((1 + s) ^ 2 : ℂ)‖ₑ ≤ ENNReal.ofReal 4 := by
            rw [← ofReal_norm, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
              Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [hs.1, hs.2])
          have hinner : ‖∫ w in K_w, (h (x + w) * (η (x - s • w) : ℂ) +
              h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ)‖ₑ ≤
              ENNReal.ofReal (2 * R₀ * M) * ∫⁻ w, f x s w ∂ν_w := by
            refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_closedBall
              fun w hw ↦ ?_)
            have hwj : ‖(w j : ℂ)‖ₑ ≤ ENNReal.ofReal (2 * R₀) := by
              rw [← ofReal_norm, Complex.norm_real]
              exact ENNReal.ofReal_le_ofReal
                ((PiLp.norm_apply_le w j).trans (mem_closedBall_zero_iff.mp hw))
            have hη1 : ‖(η (x - s • w) : ℂ)‖ₑ ≤ ENNReal.ofReal M := by
              rw [← ofReal_norm, Complex.norm_real]
              exact ENNReal.ofReal_le_ofReal (hM ⟨x - s • w, rfl⟩)
            have hη2 : ‖(η (x - w) : ℂ)‖ₑ ≤ ENNReal.ofReal M := by
              rw [← ofReal_norm, Complex.norm_real]
              exact ENNReal.ofReal_le_ofReal (hM ⟨x - w, rfl⟩)
            calc ‖(h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)) *
                    (w j : ℂ)‖ₑ
                = ‖h (x + w) * (η (x - s • w) : ℂ) + h (x + s • w) * (η (x - w) : ℂ)‖ₑ *
                    ‖(w j : ℂ)‖ₑ := eNorm_mul _ _
              _ ≤ (‖h (x + w)‖ₑ * ‖(η (x - s • w) : ℂ)‖ₑ +
                    ‖h (x + s • w)‖ₑ * ‖(η (x - w) : ℂ)‖ₑ) * ENNReal.ofReal (2 * R₀) := by
                  refine mul_le_mul' ?_ hwj
                  calc _ ≤ ‖h (x + w) * (η (x - s • w) : ℂ)‖ₑ +
                          ‖h (x + s • w) * (η (x - w) : ℂ)‖ₑ := eNorm_add_le _ _
                    _ = _ := by rw [eNorm_mul, eNorm_mul]
              _ ≤ (‖h (x + w)‖ₑ * ENNReal.ofReal M + ‖h (x + s • w)‖ₑ * ENNReal.ofReal M) *
                    ENNReal.ofReal (2 * R₀) := by gcongr
              _ = ENNReal.ofReal (2 * R₀ * M) * f x s w := by
                  rw [show (2 * R₀ * M : ℝ) = M * (2 * R₀) by ring, ENNReal.ofReal_mul hM0]
                  simp only [f]; ring
          calc ‖((1 + s) ^ 2 : ℂ)‖ₑ * ‖∫ w in K_w, _‖ₑ
              ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (2 * R₀ * M) * ∫⁻ w, f x s w ∂ν_w) :=
                mul_le_mul' h1s hinner
            _ = ENNReal.ofReal (8 * R₀ * M) * ∫⁻ w, f x s w ∂ν_w := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
                congr 2; ring
      _ = ENNReal.ofReal (8 * R₀ * M) * ∫⁻ s, (∫⁻ w, f x s w ∂ν_w) ∂ν_s :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hf_meas : Measurable (fun p : (Euclid3 × ℝ) × Euclid3 ↦ f p.1.1 p.1.2 p.2) :=
    ((hhc.comp ((continuous_fst.comp continuous_fst).add continuous_snd)).eNorm.measurable).add
      ((hhc.comp ((continuous_fst.comp continuous_fst).add
        ((continuous_snd.comp continuous_fst).smul continuous_snd))).eNorm.measurable)
  have hg_meas : Measurable (fun p : Euclid3 × ℝ ↦ ∫⁻ w, f p.1 p.2 w ∂ν_w) :=
    hf_meas.lintegral_prod_right' (ν := ν_w)
  have hmink1 := TauCeti.lintegral_Lp_lintegral_le (μ := volume) (ν := ν_s)
    (f := fun x s ↦ ∫⁻ w, f x s w ∂ν_w) hg_meas.aemeasurable hq
  have hmink2 : ∀ s : ℝ,
      (∫⁻ x, (∫⁻ w, f x s w ∂ν_w) ^ q) ^ (1 / q) ≤
        ∫⁻ w, (∫⁻ x, f x s w ^ q) ^ (1 / q) ∂ν_w := fun s ↦
    TauCeti.lintegral_Lp_lintegral_le (μ := volume) (ν := ν_w)
      (f := fun x w ↦ f x s w)
      (hf_meas.comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable hq
  have hslice : ∀ (s : ℝ) (w : Euclid3),
      (∫⁻ x, f x s w ^ q) ^ (1 / q) ≤ 2 * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by
    intro s w
    have hadd := ENNReal.lintegral_Lp_add_le (μ := volume)
      (f := fun x : Euclid3 ↦ ‖h (x + w)‖ₑ) (g := fun x : Euclid3 ↦ ‖h (x + s • w)‖ₑ)
      (hhc.comp (continuous_id.add continuous_const)).eNorm.aemeasurable
      (hhc.comp (continuous_id.add continuous_const)).eNorm.aemeasurable hq
    have htr1 : ∫⁻ x : Euclid3, ‖h (x + w)‖ₑ ^ q = ∫⁻ x : Euclid3, ‖h x‖ₑ ^ q :=
      lintegral_add_right_eq_self (fun x ↦ ‖h x‖ₑ ^ q) w
    have htr2 : ∫⁻ x : Euclid3, ‖h (x + s • w)‖ₑ ^ q = ∫⁻ x : Euclid3, ‖h x‖ₑ ^ q :=
      lintegral_add_right_eq_self (fun x ↦ ‖h x‖ₑ ^ q) (s • w)
    calc (∫⁻ x, f x s w ^ q) ^ (1 / q)
        ≤ (∫⁻ x, ‖h (x + w)‖ₑ ^ q) ^ (1 / q) + (∫⁻ x, ‖h (x + s • w)‖ₑ ^ q) ^ (1 / q) := hadd
      _ = 2 * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by rw [htr1, htr2, two_mul]
  calc (∫⁻ x, ‖bogovskiiRawCoord η h j x‖ₑ ^ q) ^ (1 / q)
      ≤ (∫⁻ x, (ENNReal.ofReal (8 * R₀ * M) * ∫⁻ s, (∫⁻ w, f x s w ∂ν_w) ∂ν_s) ^ q) ^ (1 / q) := by
        gcongr with x; exact hpt x
    _ = ENNReal.ofReal (8 * R₀ * M) *
          (∫⁻ x, (∫⁻ s, (∫⁻ w, f x s w ∂ν_w) ∂ν_s) ^ q) ^ (1 / q) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
        rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (8 * R₀ * M) * ∫⁻ s, (∫⁻ x, (∫⁻ w, f x s w ∂ν_w) ^ q) ^ (1 / q) ∂ν_s := by
        gcongr
    _ ≤ ENNReal.ofReal (8 * R₀ * M) *
          ∫⁻ s, (∫⁻ w, (∫⁻ x, f x s w ^ q) ^ (1 / q) ∂ν_w) ∂ν_s := by
        gcongr; exact hmink2 _
    _ ≤ ENNReal.ofReal (8 * R₀ * M) *
          ∫⁻ s, (∫⁻ w, 2 * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) ∂ν_w) ∂ν_s := by
        gcongr; exact hslice _ _
    _ = C_e * (∫⁻ x, ‖h x‖ₑ ^ q) ^ (1 / q) := by
        simp only [lintegral_const, Measure.restrict_apply_univ, ν_w, ν_s, Real.volume_Icc,
          sub_zero, ENNReal.ofReal_one, mul_one, C_e]
        have h16 : ENNReal.ofReal (16 * R₀ * M) = ENNReal.ofReal (8 * R₀ * M) * 2 := by
          rw [show (16 * R₀ * M : ℝ) = (8 * R₀ * M) * 2 by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
        rw [h16]; ring

end TauCeti.PDE
