module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Bi-Univalent Inverse Pairs, Global Inverse Identities, and Canonical Examples

Develops pair-based and global-inverse theory for the bi-univalent class $\Sigma$
(`Complex.IsBiUnivalent`) on the open unit disc `Metric.ball (0 : ℂ) 1`:
1. Bi-univalent inverse pairs (`PaperLib.Complex.IsBiUnivalentInverse`) and their equivalence with
   `Complex.IsBiUnivalent` (`PaperLib.Complex.isBiUnivalent_iff_exists_isBiUnivalentInverse`) and
   `Complex.biUnivalentInv` (`PaperLib.Complex.IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv`);
2. Symmetry of bi-univalent inverse pairs, inversion closure of $\Sigma$, uniqueness on
   `Metric.ball (0 : ℂ) 1` via the identity theorem, and global inverse identities on connected
   open subsets $U \subseteq B(0, 1)$ containing $0$ and on the Koebe disc $B(0, 1 / 4)$;
3. Initial Taylor coefficient projections $b_0, b_1, b_2, b_3, b_4$ (`Complex.taylorCoeffZero`) for
   `PaperLib.Complex.IsBiUnivalentInverse` and `Complex.biUnivalentInv`;
4. Explicit bi-univalent pairs in $\Sigma$ (`PaperLib.Complex.biUnivalentGeom`,
   `PaperLib.Complex.biUnivalentNegLog`, `PaperLib.Complex.biUnivalentArtanh`).

## Main definitions

- `PaperLib.Complex.IsBiUnivalentInverse`: bi-univalent inverse pairs `(f, g)` on
  `Metric.ball (0 : ℂ) 1`.
- `PaperLib.Complex.biUnivalentGeom`: the Möbius-geometric model $f_c(z) = z / (1 - c z)$ for
  $|c| \le 1$.
- `PaperLib.Complex.biUnivalentNegLog`, `PaperLib.Complex.biUnivalentNegLogInv`: the negative
  logarithmic bi-univalent pair $(-\log(1 - z), (e^w - 1) / e^w)$.
- `PaperLib.Complex.biUnivalentArtanh`, `PaperLib.Complex.biUnivalentArtanhInv`: the inverse
  hyperbolic tangent bi-univalent pair $(\frac{1}{2}\log\frac{1+z}{1-z}, (e^{2w}-1)/(e^{2w}+1))$.

## Main results

- `PaperLib.Complex.isBiUnivalent_iff_exists_isBiUnivalentInverse`,
  `PaperLib.Complex.IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv`: equivalence of
  `PaperLib.Complex.IsBiUnivalentInverse` with `Complex.IsBiUnivalent` and
  `Complex.biUnivalentInv`.
- `PaperLib.Complex.IsBiUnivalentInverse.symm`, `PaperLib.Complex.IsBiUnivalent.biUnivalentInv`,
  `PaperLib.Complex.IsBiUnivalentInverse.eqOn_ball`,
  `PaperLib.Complex.IsBiUnivalentInverse.eqOn_biUnivalentInv`,
  `PaperLib.Complex.IsBiUnivalent.eqOn_biUnivalentInv_biUnivalentInv`: symmetry, inversion closure,
  and identity-theorem uniqueness on `Metric.ball (0 : ℂ) 1`.
- `PaperLib.Complex.IsBiUnivalentInverse.left_inv_on_isConnected`,
  `PaperLib.Complex.IsBiUnivalentInverse.right_inv_on_isConnected`,
  `PaperLib.Complex.IsBiUnivalentInverse.mapsTo_and_apply_inv_ball_one_fourth`,
  `PaperLib.Complex.IsBiUnivalentInverse.mapsTo_and_inv_apply_ball_one_fourth`: global inverse
  identities on connected open subsets and on `Metric.ball (0 : ℂ) (1 / 4)`.
- `PaperLib.Complex.IsBiUnivalentInverse.taylorCoeffZero_right_one`,
  `PaperLib.Complex.IsBiUnivalentInverse.taylorCoeffZero_right_two`,
  `PaperLib.Complex.IsBiUnivalentInverse.taylorCoeffZero_right_three`,
  `PaperLib.Complex.IsBiUnivalentInverse.taylorCoeffZero_right_four`: initial inverse Taylor
  coefficients up to order four on `PaperLib.Complex.IsBiUnivalentInverse`.
- `PaperLib.Complex.isBiUnivalent_biUnivalentGeom`,
  `PaperLib.Complex.isBiUnivalent_biUnivalentNegLog`,
  `PaperLib.Complex.isBiUnivalent_biUnivalentArtanh`: bi-univalence of the three canonical models.

## References

- M. Lewin, *On a coefficient problem for bi-univalent functions*, Proc. Amer. Math. Soc. 18 (1)
  (1967), 63–68, DOI: `10.1090/s0002-9939-1967-0206255-1`.
- E. Netanyahu, *The minimal distance of the image boundary from the origin and the second
  coefficient of a univalent function in |z| < 1*, Arch. Rational Mech. Anal. 32 (2) (1969),
  100–112, DOI: `10.1007/bf00247676`.
- D. A. Brannan and T. S. Taha, *On some classes of bi-univalent functions*, in Mathematical
  Analysis and its Applications, Elsevier (1988), 53–60,
  DOI: `10.1016/b978-0-08-031636-9.50012-7`.
- J. B. Conway, *Functions of One Complex Variable I*, Graduate Texts in Mathematics 11,
  Springer (1978), DOI: `10.1007/978-1-4612-6313-5`.
- J. A. Jenkins, *Univalent Functions and Conformal Mapping*, Springer (1958),
  DOI: `10.1007/978-3-642-88563-1`.
* Hari Mohan Srivastava, Pishtiwan Othman Sabir, Sevtap Sümer Eker, Abbas Kareem Wanas, Pshtiwan
  Othman Mohammed, et al., *Some $m$-Fold Symmetric Bi-Univalent Function Classes and Their
  Associated Taylor-Maclaurin Coefficient Bounds*, arXiv:2304.11571 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace PaperLib.Complex

open _root_.Complex

/-! ### Bi-univalent inverse pairs and compatibility with `IsBiUnivalent` -/

section BiUnivalentDefs

/-- `(f, g)` is a bi-univalent inverse pair on `Metric.ball (0 : ℂ) 1` if both `f` and `g` belong
to the normalized schlicht class `Complex.IsSchlicht` and `g` is a local holomorphic inverse of `f`
at the origin. -/
def IsBiUnivalentInverse (f g : ℂ → ℂ) : Prop :=
  IsSchlicht f ∧ IsSchlicht g ∧ IsLocalInverseAtZero f g

/-- Unfolded characterization of `PaperLib.Complex.IsBiUnivalentInverse`. -/
theorem isBiUnivalentInverse_def {f g : ℂ → ℂ} :
    IsBiUnivalentInverse f g ↔ IsSchlicht f ∧ IsSchlicht g ∧ IsLocalInverseAtZero f g := Iff.rfl

/-- Characterization of `PaperLib.Complex.IsBiUnivalentInverse`. -/
@[grind =]
theorem isBiUnivalentInverse_iff {f g : ℂ → ℂ} :
    IsBiUnivalentInverse f g ↔ IsSchlicht f ∧ IsSchlicht g ∧ IsLocalInverseAtZero f g := Iff.rfl

/-- Left projection: in a bi-univalent inverse pair `(f, g)`, `f` belongs to `Complex.IsSchlicht`.
-/
theorem IsBiUnivalentInverse.isSchlicht_left {f g : ℂ → ℂ} (h : IsBiUnivalentInverse f g) :
    IsSchlicht f := h.1

/-- Right projection: in a bi-univalent inverse pair `(f, g)`, `g` belongs to `Complex.IsSchlicht`.
-/
theorem IsBiUnivalentInverse.isSchlicht_right {f g : ℂ → ℂ} (h : IsBiUnivalentInverse f g) :
    IsSchlicht g := h.2.1

/-- Local-inverse projection: in a bi-univalent inverse pair `(f, g)`, `g` is a local holomorphic
inverse of `f` at `0`. -/
theorem IsBiUnivalentInverse.isLocalInverseAtZero {f g : ℂ → ℂ} (h : IsBiUnivalentInverse f g) :
    IsLocalInverseAtZero f g := h.2.2

/-- Congruence of `PaperLib.Complex.IsBiUnivalentInverse` under agreement on
`Metric.ball (0 : ℂ) 1` in both arguments. -/
theorem IsBiUnivalentInverse.congr {f₁ f₂ g₁ g₂ : ℂ → ℂ} (h : IsBiUnivalentInverse f₁ g₁)
    (hf : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (hg : Set.EqOn g₁ g₂ (Metric.ball 0 1)) :
    IsBiUnivalentInverse f₂ g₂ := by
  have hf₂ : IsSchlicht f₂ := h.isSchlicht_left.congr hf
  have hg₂ : IsSchlicht g₂ := h.isSchlicht_right.congr hg
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg₂_diff : DifferentiableAt ℂ g₂ 0 :=
    hg₂.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)
  have hg_ev : g₁ =ᶠ[𝓝 (0 : ℂ)] g₂ := hg.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  have hg₂_ball : ∀ᶠ w in 𝓝 (0 : ℂ), g₂ w ∈ Metric.ball (0 : ℂ) 1 :=
    hg₂_diff.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hg₂.map_zero]; exact h0))
  refine ⟨hf₂, hg₂, isLocalInverseAtZero_iff.mpr ⟨hg₂_diff, hg₂.map_zero, ?_⟩⟩
  filter_upwards [hg_ev, hg₂_ball, (isLocalInverseAtZero_iff.mp h.isLocalInverseAtZero).2.2]
    with w hgw hw_ball hfgw
  dsimp only [Function.comp_apply] at hfgw ⊢
  rw [← hf hw_ball, ← hgw, hfgw]

/-- The pair `(id, id)` is a bi-univalent inverse pair. -/
theorem isBiUnivalentInverse_id : IsBiUnivalentInverse id id :=
  ⟨isSchlicht_id, isSchlicht_id, isLocalInverseAtZero_iff.mpr ⟨differentiableAt_id, rfl, .rfl⟩⟩

/-- Positive non-vacuity witness for `PaperLib.Complex.IsBiUnivalentInverse`. -/
theorem exists_isBiUnivalentInverse : ∃ f g : ℂ → ℂ, IsBiUnivalentInverse f g :=
  ⟨id, id, isBiUnivalentInverse_id⟩

/-- Negative non-tautology witness for `PaperLib.Complex.IsBiUnivalentInverse`. -/
theorem exists_not_isBiUnivalentInverse : ∃ f g : ℂ → ℂ, ¬ IsBiUnivalentInverse f g :=
  ⟨fun _ ↦ 0, id, fun h ↦
    not_isNormalizedAnalytic_const 0 h.isSchlicht_left.isNormalizedAnalytic⟩

/-- Characterization of `Complex.IsBiUnivalent` via existence of a
`PaperLib.Complex.IsBiUnivalentInverse` partner. -/
theorem isBiUnivalent_iff_exists_isBiUnivalentInverse {f : ℂ → ℂ} :
    IsBiUnivalent f ↔ ∃ g : ℂ → ℂ, IsBiUnivalentInverse f g :=
  ⟨fun ⟨hf, g, hg, hinv⟩ ↦ ⟨g, hf, hg, hinv⟩, fun ⟨g, hf, hg, hinv⟩ ↦ ⟨hf, g, hg, hinv⟩⟩

/-- No constant function belongs to `Complex.IsBiUnivalent`. -/
theorem not_isBiUnivalent_const (c : ℂ) : ¬ IsBiUnivalent (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Negative non-tautology witness for `Complex.IsBiUnivalent`. -/
theorem exists_not_isBiUnivalent : ∃ f : ℂ → ℂ, ¬ IsBiUnivalent f :=
  ⟨fun _ ↦ 0, not_isBiUnivalent_const 0⟩

/-- For `IsBiUnivalent f`, `(f, biUnivalentInv f)` is a bi-univalent inverse pair. -/
theorem IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    IsBiUnivalentInverse f (biUnivalentInv f) :=
  ⟨hf.isSchlicht, hf.isSchlicht_biUnivalentInv, hf.isLocalInverseAtZero_biUnivalentInv⟩

end BiUnivalentDefs

/-! ### Symmetry, uniqueness on `ball 0 1`, and global inverse identities -/

section SymmetryUniquenessAndGlobalInv

/-- **Symmetry of bi-univalent inverse pairs.** If `(f, g)` is a bi-univalent inverse pair, then
`(g, f)` is also a bi-univalent inverse pair. -/
theorem IsBiUnivalentInverse.symm {f g : ℂ → ℂ} (h : IsBiUnivalentInverse f g) :
    IsBiUnivalentInverse g f := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_diff : DifferentiableAt ℂ f 0 :=
    h.isSchlicht_left.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)
  obtain ⟨hg_diff, hg0, hfg⟩ := isLocalInverseAtZero_iff.mp h.isLocalInverseAtZero
  have hg_ball : ∀ᶠ w in 𝓝 (0 : ℂ), g w ∈ Metric.ball (0 : ℂ) 1 :=
    hg_diff.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hg0]; exact h0))
  have hf_tendsto : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [h.isSchlicht_left.map_zero] using hf_diff.continuousAt.tendsto
  refine ⟨h.isSchlicht_right, h.isSchlicht_left,
    isLocalInverseAtZero_iff.mpr ⟨hf_diff, h.isSchlicht_left.map_zero, ?_⟩⟩
  filter_upwards [isOpen_ball.mem_nhds h0, hf_tendsto.eventually (hg_ball.and hfg)]
    with z hz ⟨hgfz_mem, hfgfz⟩
  exact h.isSchlicht_left.injOn hgfz_mem hz hfgfz

/-- Symmetry equivalence for `PaperLib.Complex.IsBiUnivalentInverse`. -/
theorem isBiUnivalentInverse_comm {f g : ℂ → ℂ} :
    IsBiUnivalentInverse f g ↔ IsBiUnivalentInverse g f :=
  ⟨IsBiUnivalentInverse.symm, IsBiUnivalentInverse.symm⟩

/-- **Inversion closure of $\Sigma$.** For every `f ∈ IsBiUnivalent`, `biUnivalentInv f` also
belongs to `IsBiUnivalent`. -/
theorem IsBiUnivalent.biUnivalentInv {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    IsBiUnivalent (_root_.Complex.biUnivalentInv f) :=
  isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr
    ⟨f, (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv hf).symm⟩

/-- **Uniqueness of bi-univalent inverses on `Metric.ball (0 : ℂ) 1`.** Any two bi-univalent
inverses `g₁, g₂` of `f` agree throughout `Metric.ball (0 : ℂ) 1` by the identity theorem. -/
theorem IsBiUnivalentInverse.eqOn_ball {f g₁ g₂ : ℂ → ℂ} (h₁ : IsBiUnivalentInverse f g₁)
    (h₂ : IsBiUnivalentInverse f g₂) : Set.EqOn g₁ g₂ (Metric.ball 0 1) :=
  (h₁.isSchlicht_right.differentiableOn.analyticOnNhd
    isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (h₂.isSchlicht_right.differentiableOn.analyticOnNhd isOpen_ball)
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos)
      (h₁.isSchlicht_left.isNormalizedAnalytic.eq_eventuallyEq_of_isLocalInverseAtZero
        h₁.isLocalInverseAtZero h₂.isLocalInverseAtZero)

/-- Every bi-univalent inverse `g` of `f` agrees with `biUnivalentInv f` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsBiUnivalentInverse.eqOn_biUnivalentInv {f g : ℂ → ℂ} (h : IsBiUnivalentInverse f g) :
    Set.EqOn g (biUnivalentInv f) (Metric.ball 0 1) :=
  let hf : IsBiUnivalent f := isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr ⟨g, h⟩
  h.eqOn_ball (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv hf)

/-- **Involution law on `Metric.ball (0 : ℂ) 1`.** For `f ∈ IsBiUnivalent`,
`biUnivalentInv (biUnivalentInv f)` agrees with `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBiUnivalent.eqOn_biUnivalentInv_biUnivalentInv {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    Set.EqOn (_root_.Complex.biUnivalentInv (_root_.Complex.biUnivalentInv f)) f
      (Metric.ball 0 1) :=
  (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv hf).symm.eqOn_biUnivalentInv.symm

/-- Congruence of `Complex.biUnivalentInv` on `Metric.ball (0 : ℂ) 1` for bi-univalent maps. -/
theorem IsBiUnivalent.biUnivalentInv_congr {f₁ f₂ : ℂ → ℂ} (hf : IsBiUnivalent f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (_root_.Complex.biUnivalentInv f₁) (_root_.Complex.biUnivalentInv f₂)
      (Metric.ball 0 1) :=
  ((IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv hf).congr heq
    (Set.eqOn_refl _ _)).eqOn_biUnivalentInv

/-- **Global left-inverse identity on connected open subsets.** If `(f, g)` is a bi-univalent
inverse pair and `U ⊆ Metric.ball (0 : ℂ) 1` is a connected open set containing `0` with
`Set.MapsTo f U (Metric.ball 0 1)`, then `g (f z) = z` for every `z ∈ U`. -/
theorem IsBiUnivalentInverse.left_inv_on_isConnected {f g : ℂ → ℂ} (h : IsBiUnivalentInverse f g)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U) (hU_sub : U ⊆ Metric.ball 0 1)
    (h0 : (0 : ℂ) ∈ U) (hmaps : Set.MapsTo f U (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ U) :
    g (f z) = z := by
  have han : AnalyticOnNhd ℂ (g ∘ f) U :=
    (h.isSchlicht_right.differentiableOn.comp
      (h.isSchlicht_left.differentiableOn.mono hU_sub) hmaps).analyticOnNhd hU_open
  exact han.eqOn_of_preconnected_of_eventuallyEq (differentiableOn_id.analyticOnNhd hU_open)
    hU_conn.isPreconnected h0
    (isLocalInverseAtZero_iff.mp h.symm.isLocalInverseAtZero).2.2 hz

/-- **Global right-inverse identity on connected open subsets.** If `(f, g)` is a bi-univalent
inverse pair and `V ⊆ Metric.ball (0 : ℂ) 1` is a connected open set containing `0` with
`Set.MapsTo g V (Metric.ball 0 1)`, then `f (g w) = w` for every `w ∈ V`. -/
theorem IsBiUnivalentInverse.right_inv_on_isConnected {f g : ℂ → ℂ} (h : IsBiUnivalentInverse f g)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_conn : IsConnected V) (hV_sub : V ⊆ Metric.ball 0 1)
    (h0 : (0 : ℂ) ∈ V) (hmaps : Set.MapsTo g V (Metric.ball 0 1)) {w : ℂ} (hw : w ∈ V) :
    f (g w) = w :=
  h.symm.left_inv_on_isConnected hV_open hV_conn hV_sub h0 hmaps hw

/-- **Global right-inverse identity on the Koebe disc `Metric.ball (0 : ℂ) (1 / 4)`.** For every
bi-univalent inverse pair `(f, g)`, `g` maps `Metric.ball (0 : ℂ) (1 / 4)` into
`Metric.ball (0 : ℂ) 1` and satisfies `f (g w) = w` for all `w ∈ Metric.ball (0 : ℂ) (1 / 4)`. -/
theorem IsBiUnivalentInverse.mapsTo_and_apply_inv_ball_one_fourth {f g : ℂ → ℂ}
    (h : IsBiUnivalentInverse f g) :
    Set.MapsTo g (Metric.ball 0 (1 / 4)) (Metric.ball 0 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (1 / 4), f (g w) = w := by
  have hsub := ball_one_fourth_subset_image_of_isSchlicht h.isSchlicht_left
  let φ : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball 0 (1 / 4)) :=
    ((DifferentiableOn.invFunOn h.isSchlicht_left.differentiableOn isOpen_ball
      h.isSchlicht_left.injOn).mono hsub).analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 (1 / 4)) :=
    (h.isSchlicht_right.differentiableOn.mono
      (Metric.ball_subset_ball (by norm_num))).analyticOnNhd isOpen_ball
  have heq : Set.EqOn g φ (Metric.ball 0 (1 / 4)) :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hφ_an (convex_ball 0 (1 / 4)).isPreconnected
      (mem_ball_self (by norm_num))
      (h.isSchlicht_left.isNormalizedAnalytic.eq_eventuallyEq_of_isLocalInverseAtZero
        h.isLocalInverseAtZero h.isSchlicht_left.isLocalInverseAtZero_invFunOn)
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [heq hw]
    exact Function.invFunOn_mem (hsub hw)
  · rw [heq hw]
    exact Function.invFunOn_eq (hsub hw)

/-- **Global left-inverse identity on the Koebe disc `Metric.ball (0 : ℂ) (1 / 4)`.** For every
bi-univalent inverse pair `(f, g)`, `f` maps `Metric.ball (0 : ℂ) (1 / 4)` into
`Metric.ball (0 : ℂ) 1` and satisfies `g (f z) = z` for all `z ∈ Metric.ball (0 : ℂ) (1 / 4)`. -/
theorem IsBiUnivalentInverse.mapsTo_and_inv_apply_ball_one_fourth {f g : ℂ → ℂ}
    (h : IsBiUnivalentInverse f g) :
    Set.MapsTo f (Metric.ball 0 (1 / 4)) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) (1 / 4), g (f z) = z :=
  h.symm.mapsTo_and_apply_inv_ball_one_fourth

/-- Pointwise Koebe-disc right-inverse law for `Complex.biUnivalentInv`. -/
theorem IsBiUnivalent.biUnivalentInv_mem_and_apply_ball_one_fourth {f : ℂ → ℂ}
    (hf : IsBiUnivalent f) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (1 / 4)) :
    _root_.Complex.biUnivalentInv f w ∈ Metric.ball (0 : ℂ) 1 ∧
      f (_root_.Complex.biUnivalentInv f w) = w :=
  ⟨(IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv
      hf).mapsTo_and_apply_inv_ball_one_fourth.1 hw,
    (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv
      hf).mapsTo_and_apply_inv_ball_one_fourth.2 w hw⟩

/-- Pointwise Koebe-disc left-inverse law for `Complex.biUnivalentInv`. -/
theorem IsBiUnivalent.mem_and_biUnivalentInv_apply_ball_one_fourth {f : ℂ → ℂ}
    (hf : IsBiUnivalent f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 4)) :
    f z ∈ Metric.ball (0 : ℂ) 1 ∧ _root_.Complex.biUnivalentInv f (f z) = z :=
  ⟨(IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv
      hf).mapsTo_and_inv_apply_ball_one_fourth.1 hz,
    (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv
      hf).mapsTo_and_inv_apply_ball_one_fourth.2 z hz⟩

end SymmetryUniquenessAndGlobalInv

/-! ### Initial Taylor coefficients of local and bi-univalent inverses -/

section InverseTaylorCoefficients

/-- Every local holomorphic inverse `g` at `0` satisfies `taylorCoeffZero g 0 = 0`. -/
theorem IsLocalInverseAtZero.taylorCoeffZero_zero {f g : ℂ → ℂ} (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 0 = 0 := by
  rw [_root_.Complex.taylorCoeffZero_zero, (isLocalInverseAtZero_iff.mp hg).2.1]

/-- Zeroth inverse Taylor coefficient $b_0 = 0$ for a bi-univalent inverse pair `(f, g)`. -/
theorem IsBiUnivalentInverse.taylorCoeffZero_right_zero {f g : ℂ → ℂ}
    (h : IsBiUnivalentInverse f g) :
    taylorCoeffZero g 0 = 0 :=
  IsLocalInverseAtZero.taylorCoeffZero_zero h.isLocalInverseAtZero

/-- First inverse Taylor coefficient $b_1 = 1$ for a bi-univalent inverse pair `(f, g)`. -/
theorem IsBiUnivalentInverse.taylorCoeffZero_right_one {f g : ℂ → ℂ}
    (h : IsBiUnivalentInverse f g) :
    taylorCoeffZero g 1 = 1 :=
  h.isSchlicht_left.isNormalizedAnalytic.taylorCoeffZero_localInv_one h.isLocalInverseAtZero

/-- Second inverse Taylor coefficient $b_2 = -a_2$ for a bi-univalent inverse pair `(f, g)`. -/
theorem IsBiUnivalentInverse.taylorCoeffZero_right_two {f g : ℂ → ℂ}
    (h : IsBiUnivalentInverse f g) :
    taylorCoeffZero g 2 = -taylorCoeffZero f 2 :=
  h.isSchlicht_left.isNormalizedAnalytic.taylorCoeffZero_localInv_two h.isLocalInverseAtZero

/-- Third inverse Taylor coefficient $b_3 = 2 a_2^2 - a_3$ for a bi-univalent inverse pair `(f, g)`.
-/
theorem IsBiUnivalentInverse.taylorCoeffZero_right_three {f g : ℂ → ℂ}
    (h : IsBiUnivalentInverse f g) :
    taylorCoeffZero g 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 :=
  h.isSchlicht_left.isNormalizedAnalytic.taylorCoeffZero_localInv_three h.isLocalInverseAtZero

/-- Fourth inverse Taylor coefficient $b_4 = -(5 a_2^3 - 5 a_2 a_3 + a_4)$ for a bi-univalent
inverse pair `(f, g)`. -/
theorem IsBiUnivalentInverse.taylorCoeffZero_right_four {f g : ℂ → ℂ}
    (h : IsBiUnivalentInverse f g) :
    taylorCoeffZero g 4 =
      -(5 * taylorCoeffZero f 2 ^ 3 - 5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
          taylorCoeffZero f 4) :=
  h.isSchlicht_left.isNormalizedAnalytic.taylorCoeffZero_localInv_four h.isLocalInverseAtZero

/-- Zeroth Taylor coefficient $b_0 = 0$ of `biUnivalentInv f` for `f ∈ IsBiUnivalent`. -/
theorem IsBiUnivalent.taylorCoeffZero_biUnivalentInv_zero {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    taylorCoeffZero (_root_.Complex.biUnivalentInv f) 0 = 0 :=
  (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv hf).taylorCoeffZero_right_zero

/-- First Taylor coefficient $b_1 = 1$ of `biUnivalentInv f` for `f ∈ IsBiUnivalent`. -/
theorem IsBiUnivalent.taylorCoeffZero_biUnivalentInv_one {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    taylorCoeffZero (_root_.Complex.biUnivalentInv f) 1 = 1 :=
  (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv hf).taylorCoeffZero_right_one

end InverseTaylorCoefficients

/-! ### Canonical bi-univalent examples and Koebe non-membership -/

section ExamplesAndKoebe

/-- The Möbius-geometric model $f_c(z) = z / (1 - c z)$ in $\Sigma$ for $|c| \le 1$. -/
noncomputable def biUnivalentGeom (c z : ℂ) : ℂ :=
  z / (1 - c * z)

/-- Definitional formula for `PaperLib.Complex.biUnivalentGeom c`. -/
theorem biUnivalentGeom_def (c : ℂ) :
    biUnivalentGeom c = fun z : ℂ ↦ z / (1 - c * z) := by rfl

/-- Pointwise evaluation formula `biUnivalentGeom c z = z / (1 - c * z)`. -/
@[grind =]
theorem biUnivalentGeom_apply (c z : ℂ) :
    biUnivalentGeom c z = z / (1 - c * z) := by rfl

/-- For `‖c‖ ≤ 1`, `biUnivalentGeom c` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_biUnivalentGeom {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsSchlicht (biUnivalentGeom c) := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - c * z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans_lt (mem_ball_zero_iff.mp hz))).ne_zero
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (biUnivalentGeom c) (1 / (1 - c * z) ^ 2) z := fun z hz ↦ by
    rw [biUnivalentGeom_def]
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id' z).const_mul c).const_sub 1
    exact ((hasDerivAt_id' z).div hsub (hne z hz)).congr_deriv
      (by have := hne z hz; field_simp [this]; ring)
  refine isSchlicht_iff.mpr ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, ?_,
    by simp [biUnivalentGeom_apply], by simpa using (hd 0 (mem_ball_self one_pos)).deriv⟩
  intro z₁ hz₁ z₂ hz₂ heq
  simp only [biUnivalentGeom_apply] at heq
  rw [div_eq_div_iff (hne z₁ hz₁) (hne z₂ hz₂)] at heq
  linear_combination heq

/-- For `‖c‖ ≤ 1`, `(biUnivalentGeom c, biUnivalentGeom (-c))` is a bi-univalent inverse pair. -/
theorem isBiUnivalentInverse_biUnivalentGeom {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsBiUnivalentInverse (biUnivalentGeom c) (biUnivalentGeom (-c)) := by
  have hc_neg : ‖-c‖ ≤ 1 := by rwa [norm_neg]
  have hg := isSchlicht_biUnivalentGeom hc_neg
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨isSchlicht_biUnivalentGeom hc, hg, isLocalInverseAtZero_iff.mpr
    ⟨hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0), hg.map_zero, ?_⟩⟩
  filter_upwards [isOpen_ball.mem_nhds
    (mem_ball_self (x := (0 : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2))] with w hw
  have hw_lt : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp hw
  have hden1 : 1 + c * w ≠ 0 := by
    rw [show 1 + c * w = 1 - (-c) * w by ring]
    exact (isUnit_one_sub_of_norm_lt_one (by
      rw [norm_mul, norm_neg]
      exact (mul_le_of_le_one_left (norm_nonneg w) hc).trans_lt (by linarith))).ne_zero
  have hsub_eq : 1 - (-c) * w = 1 + c * w := by ring
  have hrew : 1 - c * (w / (1 + c * w)) = 1 / (1 + c * w) := by
    field_simp [hden1]; ring
  dsimp only [Function.comp_apply, id_eq]
  rw [biUnivalentGeom_apply, biUnivalentGeom_apply, hsub_eq, hrew,
    div_div_div_cancel_right₀ hden1, div_one]

/-- For `‖c‖ ≤ 1`, `biUnivalentGeom c` belongs to the bi-univalent class $\Sigma$. -/
theorem isBiUnivalent_biUnivalentGeom {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsBiUnivalent (biUnivalentGeom c) :=
  isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr
    ⟨biUnivalentGeom (-c), isBiUnivalentInverse_biUnivalentGeom hc⟩

/-- The negative logarithmic bi-univalent function $f_{\mathrm{log}}(z) = -\log(1 - z)$. -/
noncomputable def biUnivalentNegLog (z : ℂ) : ℂ :=
  -_root_.Complex.log (1 - z)

/-- Definitional formula for `PaperLib.Complex.biUnivalentNegLog`. -/
theorem biUnivalentNegLog_def :
    biUnivalentNegLog = fun z : ℂ ↦ -_root_.Complex.log (1 - z) := by rfl

/-- Pointwise evaluation formula `biUnivalentNegLog z = -Complex.log (1 - z)`. -/
@[grind =]
theorem biUnivalentNegLog_apply (z : ℂ) :
    biUnivalentNegLog z = -_root_.Complex.log (1 - z) := by rfl

/-- The bi-univalent inverse $g_{\mathrm{log}}(w) = (e^w - 1) / e^w$ of `biUnivalentNegLog`. -/
noncomputable def biUnivalentNegLogInv (w : ℂ) : ℂ :=
  (_root_.Complex.exp w - 1) / _root_.Complex.exp w

/-- Definitional formula for `PaperLib.Complex.biUnivalentNegLogInv`. -/
theorem biUnivalentNegLogInv_def :
    biUnivalentNegLogInv =
      fun w : ℂ ↦ (_root_.Complex.exp w - 1) / _root_.Complex.exp w := by rfl

/-- Pointwise evaluation formula `biUnivalentNegLogInv w = (Complex.exp w - 1) / Complex.exp w`. -/
@[grind =]
theorem biUnivalentNegLogInv_apply (w : ℂ) :
    biUnivalentNegLogInv w = (_root_.Complex.exp w - 1) / _root_.Complex.exp w := by rfl

/-- `PaperLib.Complex.biUnivalentNegLog` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_biUnivalentNegLog : IsSchlicht biUnivalentNegLog := by
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ∈ _root_.Complex.slitPlane :=
    fun _ hz ↦ one_sub_mem_slitPlane_iff_slitPlaneOne.mpr (ball_zero_one_subset_slitPlaneOne hz)
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt biUnivalentNegLog ((1 - z)⁻¹) z := fun z hz ↦ by
    rw [biUnivalentNegLog_def]
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub 1
    exact ((_root_.Complex.hasDerivAt_log (hslit z hz)).comp z hsub).neg.congr_deriv (by ring)
  refine isSchlicht_iff.mpr ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, ?_,
    by simp [biUnivalentNegLog_apply], by simpa using (hd 0 (mem_ball_self one_pos)).deriv⟩
  intro z₁ hz₁ z₂ hz₂ heq
  simp only [biUnivalentNegLog_apply, neg_inj] at heq
  have hexp := congrArg _root_.Complex.exp heq
  rw [_root_.Complex.exp_log (_root_.Complex.slitPlane_ne_zero (hslit z₁ hz₁)),
    _root_.Complex.exp_log (_root_.Complex.slitPlane_ne_zero (hslit z₂ hz₂))] at hexp
  linear_combination -hexp

/-- `PaperLib.Complex.biUnivalentNegLogInv` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_biUnivalentNegLogInv : IsSchlicht biUnivalentNegLogInv := by
  have hrew : biUnivalentNegLogInv = fun w : ℂ ↦ 1 - _root_.Complex.exp (-w) := funext fun w ↦ by
    rw [biUnivalentNegLogInv_apply, sub_div, div_self (_root_.Complex.exp_ne_zero w),
      _root_.Complex.exp_neg, one_div]
  have hd : ∀ w : ℂ, HasDerivAt biUnivalentNegLogInv (_root_.Complex.exp (-w)) w := fun w ↦ by
    rw [hrew]
    exact ((hasDerivAt_neg w).cexp.const_sub 1).congr_deriv (by ring)
  refine isSchlicht_iff.mpr ⟨fun w _ ↦ (hd w).differentiableAt.differentiableWithinAt, ?_,
    by simp [biUnivalentNegLogInv_apply], by simpa using (hd 0).deriv⟩
  intro w₁ hw₁ w₂ hw₂ heq
  have heq' : 1 - _root_.Complex.exp (-w₁) = 1 - _root_.Complex.exp (-w₂) := by
    simpa only [hrew] using heq
  have hexp : _root_.Complex.exp (-w₁) = _root_.Complex.exp (-w₂) := by linear_combination -heq'
  obtain ⟨k, hk⟩ := _root_.Complex.exp_eq_exp_iff_exists_int.mp hexp
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero, neg_inj] at hk
    exact hk
  · exfalso
    have hdiff : w₂ - w₁ = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
      push_cast; linear_combination hk
    have hnorm := congrArg norm hdiff
    rw [norm_mul, _root_.Complex.norm_I, mul_one, _root_.Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos Real.two_pi_pos] at hnorm
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hlt2 : ‖w₂ - w₁‖ < 2 :=
      (norm_sub_le w₂ w₁).trans_lt
        (by linarith [mem_ball_zero_iff.mp hw₁, mem_ball_zero_iff.mp hw₂])
    nlinarith [Real.two_le_pi]

/-- `(biUnivalentNegLog, biUnivalentNegLogInv)` is a bi-univalent inverse pair. -/
theorem isBiUnivalentInverse_biUnivalentNegLog :
    IsBiUnivalentInverse biUnivalentNegLog biUnivalentNegLogInv := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨isSchlicht_biUnivalentNegLog, isSchlicht_biUnivalentNegLogInv,
    isLocalInverseAtZero_iff.mpr
      ⟨isSchlicht_biUnivalentNegLogInv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0),
        isSchlicht_biUnivalentNegLogInv.map_zero, ?_⟩⟩
  filter_upwards [isOpen_ball.mem_nhds h0] with w hw
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have him_abs : |w.im| < Real.pi :=
    (_root_.Complex.abs_im_le_norm w).trans_lt (hw_lt.trans (by linarith [Real.two_le_pi]))
  obtain ⟨him_lo, him_hi⟩ := abs_lt.mp him_abs
  have h1_sub : 1 - biUnivalentNegLogInv w = _root_.Complex.exp (-w) := by
    rw [biUnivalentNegLogInv_apply, _root_.Complex.exp_neg]
    field_simp [_root_.Complex.exp_ne_zero w]
    ring
  dsimp only [Function.comp_apply, id_eq]
  rw [biUnivalentNegLog_apply, h1_sub,
    _root_.Complex.log_exp (by simp; linarith) (by simp; linarith), neg_neg]

/-- `PaperLib.Complex.biUnivalentNegLog` belongs to the bi-univalent class $\Sigma$. -/
theorem isBiUnivalent_biUnivalentNegLog : IsBiUnivalent biUnivalentNegLog :=
  isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr
    ⟨biUnivalentNegLogInv, isBiUnivalentInverse_biUnivalentNegLog⟩

/-- The inverse hyperbolic tangent bi-univalent function
$f_{\mathrm{artanh}}(z) = \frac{1}{2} \log\frac{1 + z}{1 - z}$. -/
noncomputable def biUnivalentArtanh (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * _root_.Complex.log ((1 + z) / (1 - z))

/-- Definitional formula for `PaperLib.Complex.biUnivalentArtanh`. -/
theorem biUnivalentArtanh_def :
    biUnivalentArtanh = fun z : ℂ ↦ (1 / 2 : ℂ) * _root_.Complex.log ((1 + z) / (1 - z)) := by rfl

/-- Pointwise evaluation formula
`biUnivalentArtanh z = (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))`. -/
@[grind =]
theorem biUnivalentArtanh_apply (z : ℂ) :
    biUnivalentArtanh z = (1 / 2 : ℂ) * _root_.Complex.log ((1 + z) / (1 - z)) := by rfl

/-- The bi-univalent inverse $g_{\mathrm{artanh}}(w) = (e^{2w} - 1) / (e^{2w} + 1)$ of
`biUnivalentArtanh`. -/
noncomputable def biUnivalentArtanhInv (w : ℂ) : ℂ :=
  (_root_.Complex.exp (2 * w) - 1) / (_root_.Complex.exp (2 * w) + 1)

/-- Definitional formula for `PaperLib.Complex.biUnivalentArtanhInv`. -/
theorem biUnivalentArtanhInv_def :
    biUnivalentArtanhInv =
      fun w : ℂ ↦ (_root_.Complex.exp (2 * w) - 1) / (_root_.Complex.exp (2 * w) + 1) := by rfl

/-- Pointwise evaluation formula
`biUnivalentArtanhInv w = (Complex.exp (2 * w) - 1) / (Complex.exp (2 * w) + 1)`. -/
@[grind =]
theorem biUnivalentArtanhInv_apply (w : ℂ) :
    biUnivalentArtanhInv w =
      (_root_.Complex.exp (2 * w) - 1) / (_root_.Complex.exp (2 * w) + 1) := by rfl

/-- `PaperLib.Complex.biUnivalentArtanh` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_biUnivalentArtanh : IsSchlicht biUnivalentArtanh := by
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z) / (1 - z) ∈ _root_.Complex.slitPlane :=
    fun z hz ↦ by
      rw [← cayleyCaratheodoryKernel_apply, _root_.Complex.mem_slitPlane_iff]
      exact Or.inl (isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz)
  have h1_sub : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 :=
    fun _ hz ↦ (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have h1_add : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 := fun z hz ↦ by
    rw [show 1 + z = 1 - (-z) by ring]
    exact (isUnit_one_sub_of_norm_lt_one (by simpa using mem_ball_zero_iff.mp hz)).ne_zero
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt biUnivalentArtanh (1 / (1 - z ^ 2)) z := fun z hz ↦ by
    rw [biUnivalentArtanh_def]
    have hd_num : HasDerivAt (fun u : ℂ ↦ 1 + u) 1 z := by
      simpa using (hasDerivAt_id' z).const_add 1
    have hd_den : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub 1
    have hd_q : HasDerivAt (fun u : ℂ ↦ (1 + u) / (1 - u)) (2 / (1 - z) ^ 2) z :=
      (hd_num.div hd_den (h1_sub z hz)).congr_deriv
        (by have := h1_sub z hz; field_simp [this]; ring)
    refine (((_root_.Complex.hasDerivAt_log (hslit z hz)).comp z hd_q).const_mul
      (1 / 2 : ℂ)).congr_deriv ?_
    have hs := h1_sub z hz; have ha := h1_add z hz
    have hsq : 1 - z ^ 2 ≠ 0 := by
      rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
      exact mul_ne_zero hs ha
    field_simp [hs, ha, hsq]
    ring
  refine isSchlicht_iff.mpr ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, ?_,
    by simp [biUnivalentArtanh_apply], by simpa using (hd 0 (mem_ball_self one_pos)).deriv⟩
  intro z₁ hz₁ z₂ hz₂ heq
  simp only [biUnivalentArtanh_apply] at heq
  have hlog :
      _root_.Complex.log ((1 + z₁) / (1 - z₁)) = _root_.Complex.log ((1 + z₂) / (1 - z₂)) :=
    mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) heq
  have hexp := congrArg _root_.Complex.exp hlog
  rw [_root_.Complex.exp_log (_root_.Complex.slitPlane_ne_zero (hslit z₁ hz₁)),
    _root_.Complex.exp_log (_root_.Complex.slitPlane_ne_zero (hslit z₂ hz₂)),
    div_eq_div_iff (h1_sub z₁ hz₁) (h1_sub z₂ hz₂)] at hexp
  linear_combination hexp / 2

private lemma exp_two_mul_add_one_ne_zero {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    _root_.Complex.exp (2 * w) + 1 ≠ 0 := by
  intro hzero
  have hexp : _root_.Complex.exp (2 * w) = _root_.Complex.exp (Real.pi * I) := by
    rw [_root_.Complex.exp_pi_mul_I]
    linear_combination hzero
  obtain ⟨k, hk⟩ := _root_.Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hrw : 2 * w = (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * I := by
    push_cast; linear_combination hk
  have hnorm := congrArg norm hrw
  rw [norm_mul, _root_.Complex.norm_ofNat, norm_mul, _root_.Complex.norm_I, mul_one,
    _root_.Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] at hnorm
  have hodd_ne : (2 * k + 1 : ℤ) ≠ 0 := by omega
  have hge1 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    simpa [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat] using
      (show (1 : ℝ) ≤ ((|2 * k + 1| : ℤ) : ℝ) from by exact_mod_cast Int.one_le_abs hodd_ne)
  nlinarith [mem_ball_zero_iff.mp hw, Real.two_le_pi]

/-- `PaperLib.Complex.biUnivalentArtanhInv` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_biUnivalentArtanhInv : IsSchlicht biUnivalentArtanhInv := by
  have hd : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt biUnivalentArtanhInv
        (4 * _root_.Complex.exp (2 * w) / (_root_.Complex.exp (2 * w) + 1) ^ 2) w :=
    fun w hw ↦ by
      rw [biUnivalentArtanhInv_def]
      have hd_exp :
          HasDerivAt (fun u : ℂ ↦ _root_.Complex.exp (2 * u))
            (2 * _root_.Complex.exp (2 * w)) w := by
        have hlin : HasDerivAt (fun u : ℂ ↦ 2 * u) 2 w := by
          simpa using (hasDerivAt_id' w).const_mul (2 : ℂ)
        exact hlin.cexp.congr_deriv (by ring)
      have hden := exp_two_mul_add_one_ne_zero hw
      exact ((hd_exp.sub_const 1).div (hd_exp.add_const 1) hden).congr_deriv
        (by field_simp [hden]; ring)
  refine isSchlicht_iff.mpr ⟨fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt, ?_,
    by simp [biUnivalentArtanhInv_apply], ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [biUnivalentArtanhInv_apply] at heq
    rw [div_eq_div_iff (exp_two_mul_add_one_ne_zero hw₁)
      (exp_two_mul_add_one_ne_zero hw₂)] at heq
    have hexp : _root_.Complex.exp (2 * w₁) = _root_.Complex.exp (2 * w₂) := by
      linear_combination heq / 2
    obtain ⟨k, hk⟩ := _root_.Complex.exp_eq_exp_iff_exists_int.mp hexp
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Int.cast_zero, zero_mul, add_zero] at hk
      exact mul_left_cancel₀ two_ne_zero hk
    · exfalso
      have hdiff : w₁ - w₂ = (((k : ℝ) * Real.pi : ℝ) : ℂ) * I := by
        push_cast; linear_combination hk / 2
      have hnorm := congrArg norm hdiff
      rw [norm_mul, _root_.Complex.norm_I, mul_one, _root_.Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos Real.pi_pos] at hnorm
      have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hlt2 : ‖w₁ - w₂‖ < 2 :=
        (norm_sub_le w₁ w₂).trans_lt
          (by linarith [mem_ball_zero_iff.mp hw₁, mem_ball_zero_iff.mp hw₂])
      nlinarith [Real.two_le_pi]
  · rw [(hd 0 (mem_ball_self one_pos)).deriv]
    norm_num

/-- `(biUnivalentArtanh, biUnivalentArtanhInv)` is a bi-univalent inverse pair. -/
theorem isBiUnivalentInverse_biUnivalentArtanh :
    IsBiUnivalentInverse biUnivalentArtanh biUnivalentArtanhInv := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨isSchlicht_biUnivalentArtanh, isSchlicht_biUnivalentArtanhInv,
    isLocalInverseAtZero_iff.mpr
      ⟨isSchlicht_biUnivalentArtanhInv.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0),
        isSchlicht_biUnivalentArtanhInv.map_zero, ?_⟩⟩
  filter_upwards [isOpen_ball.mem_nhds h0] with w hw
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have him_abs : |(2 * w).im| < Real.pi := by
    have h1 := _root_.Complex.abs_im_le_norm (2 * w)
    rw [norm_mul, _root_.Complex.norm_ofNat] at h1
    exact h1.trans_lt (by linarith [Real.two_le_pi])
  obtain ⟨him_lo, him_hi⟩ := abs_lt.mp him_abs
  have hden := exp_two_mul_add_one_ne_zero hw
  have hquot : (1 + biUnivalentArtanhInv w) / (1 - biUnivalentArtanhInv w) =
      _root_.Complex.exp (2 * w) := by
    rw [biUnivalentArtanhInv_apply]
    have hsub_ne :
        1 - (_root_.Complex.exp (2 * w) - 1) / (_root_.Complex.exp (2 * w) + 1) ≠ 0 := by
      rw [show 1 - (_root_.Complex.exp (2 * w) - 1) / (_root_.Complex.exp (2 * w) + 1) =
          2 / (_root_.Complex.exp (2 * w) + 1) by field_simp [hden]; ring]
      exact div_ne_zero two_ne_zero hden
    field_simp [hden, hsub_ne]
    ring
  dsimp only [Function.comp_apply, id_eq]
  rw [biUnivalentArtanh_apply, hquot, _root_.Complex.log_exp him_lo him_hi.le]
  ring

/-- `PaperLib.Complex.biUnivalentArtanh` belongs to the bi-univalent class $\Sigma$. -/
theorem isBiUnivalent_biUnivalentArtanh : IsBiUnivalent biUnivalentArtanh :=
  isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr
    ⟨biUnivalentArtanhInv, isBiUnivalentInverse_biUnivalentArtanh⟩

end ExamplesAndKoebe

end PaperLib.Complex
