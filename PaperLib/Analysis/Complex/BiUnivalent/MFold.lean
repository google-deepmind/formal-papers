module

public import PaperLib.Analysis.Complex.BiUnivalent.Basic
public import PaperLib.Analysis.Complex.BiUnivalent.Symmetry

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# $m$-Fold Symmetric Bi-Univalent Functions

Develops the $m$-fold symmetric bi-univalent class $\Sigma_m = \mathcal{A}_m \cap \Sigma$ on
`Metric.ball (0 : ℂ) 1` for $m \ge 1$:
1. The class `PaperLib.Complex.IsMFoldBiUnivalent` ($\Sigma_m$), its characterizations and
   projections, congruence on `Metric.ball (0 : ℂ) 1`, edge/non-vacuity witnesses, and the
   identification $\Sigma_1 = \Sigma$ (`PaperLib.Complex.isMFoldBiUnivalent_one_iff`);
2. Inversion closure of $\Sigma_m$
   (`PaperLib.Complex.IsBiUnivalentInverse.isMFoldBiUnivalent_right`,
   `PaperLib.Complex.IsMFoldBiUnivalent.biUnivalentInv`) and explicit $m$-fold inverse Taylor
   coefficients $b_n = 0$ ($n \not\equiv 1 \pmod m$), $b_1 = 1$, $b_{m+1}$, $b_{2m+1}$, $b_{3m+1}$
   on `Complex.biUnivalentInv`;
3. The root-pullback equivalence $F \in \Sigma \iff h \in \Sigma_m$ under $h(z)^m = F(z^m)$
   (`PaperLib.Complex.isMFoldBiUnivalent_iff_of_pow_eq`,
   `PaperLib.Complex.isMFoldBiUnivalent_mFoldPullback_iff`), backed by the converse construction
   `PaperLib.Complex.IsMFoldSymmetricSchlicht.exists_isSchlicht_pow_eq` and pullback preservation
   `PaperLib.Complex.IsBiUnivalentInverse.mFoldPullback`;
4. Canonical families in $\Sigma_m$ — the $m$-fold binomial kernels
   `PaperLib.Complex.mFoldBinomialFun`, the logarithmic and inverse-hyperbolic-tangent root
   pullbacks (`PaperLib.Complex.mFoldNegLog`, `PaperLib.Complex.mFoldArtanh` and their
   `PaperLib.Complex.mFoldPullback` realizations) — together with $m$-fold Koebe non-membership
   `PaperLib.Complex.mFoldKoebe` $\in \mathcal{S}_m \setminus \Sigma_m$
   (`PaperLib.Complex.isMFoldSymmetricSchlicht_mFoldKoebe`,
   `PaperLib.Complex.not_isMFoldBiUnivalent_mFoldKoebe`).

## Main definitions

- `PaperLib.Complex.IsMFoldBiUnivalent`: the $m$-fold symmetric bi-univalent class
  $\Sigma_m = \mathcal{A}_m \cap \Sigma$ on `Metric.ball (0 : ℂ) 1`.
- `PaperLib.Complex.mFoldNegLog`: the explicit $m$-fold symmetric logarithmic branch
  $L_m(z) = z (\Delta_0 f_{\mathrm{log}}(z^m))^{1/m}$.
- `PaperLib.Complex.mFoldArtanh`: the explicit $m$-fold symmetric inverse-hyperbolic-tangent branch
  $A_m(z) = z (\Delta_0 f_{\mathrm{artanh}}(z^m))^{1/m}$.
- `PaperLib.Complex.mFoldKoebe`: the $m$-fold symmetric Koebe function
  $k_m(z) = z (1 - z^m)^{-2/m}$.

## Main results

- `PaperLib.Complex.isMFoldBiUnivalent_one_iff`: identification $\Sigma_1 = \Sigma$.
- `PaperLib.Complex.IsBiUnivalentInverse.isMFoldBiUnivalent_right`,
  `PaperLib.Complex.IsMFoldBiUnivalent.biUnivalentInv`,
  `PaperLib.Complex.IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_of_forall_ne`,
  `PaperLib.Complex.IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_add_one`,
  `PaperLib.Complex.IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_two_mul_add_one`,
  `PaperLib.Complex.IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_three_mul_add_one`: inversion
  closure and $m$-fold inverse Taylor coefficients.
- `PaperLib.Complex.IsMFoldSymmetricSchlicht.exists_isSchlicht_pow_eq`,
  `PaperLib.Complex.eqOn_ball_of_comp_pow_eq`,
  `PaperLib.Complex.IsBiUnivalentInverse.mFoldPullback`,
  `PaperLib.Complex.isMFoldBiUnivalent_iff_of_pow_eq`,
  `PaperLib.Complex.isMFoldBiUnivalent_mFoldPullback_iff`: root-pullback correspondence between
  $\Sigma$ and $\Sigma_m$.
- `PaperLib.Complex.isBiUnivalentInverse_mFoldBinomialFun`,
  `PaperLib.Complex.isMFoldBiUnivalent_mFoldBinomialFun`,
  `PaperLib.Complex.mFoldNegLog_pow`, `PaperLib.Complex.isMFoldBiUnivalent_mFoldNegLog`,
  `PaperLib.Complex.mFoldArtanh_pow`, `PaperLib.Complex.isMFoldBiUnivalent_mFoldArtanh`,
  `PaperLib.Complex.isMFoldSymmetricSchlicht_mFoldKoebe`,
  `PaperLib.Complex.not_isMFoldBiUnivalent_mFoldKoebe`: explicit families in $\Sigma_m$ and
  $m$-fold Koebe non-membership.

## References

- O. Lehto, *Univalent Functions and Teichmüller Spaces*, Springer (1987),
  DOI: `10.1007/978-1-4613-8652-0`.
- G. Schober, *Univalent Functions—Selected Topics*, Lecture Notes in Mathematics 478, Springer
  (1975), DOI: `10.1007/bfb0077279`.
- M. Lewin, *On a coefficient problem for bi-univalent functions*, Proc. Amer. Math. Soc. 18 (1)
  (1967), 63–68, DOI: `10.1090/s0002-9939-1967-0206255-1`.
- D. A. Brannan and T. S. Taha, *On some classes of bi-univalent functions*, in Mathematical
  Analysis and its Applications, Elsevier (1988), 53–60,
  DOI: `10.1016/b978-0-08-031636-9.50012-7`.
- G. Ş. Sălăgean, *Subclasses of univalent functions*, in Lecture Notes in Mathematics, Springer
  (1983), 362–372, DOI: `10.1007/bfb0066543`.
* Hari Mohan Srivastava, Pishtiwan Othman Sabir, Sevtap Sümer Eker, Abbas Kareem Wanas, Pshtiwan
  Othman Mohammed, et al., *Some $m$-Fold Symmetric Bi-Univalent Function Classes and Their
  Associated Taylor-Maclaurin Coefficient Bounds*, arXiv:2304.11571 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Section 1: The $m$-fold symmetric bi-univalent class $\Sigma_m$ -/

section DefsAndBasic

/-- The $m$-fold symmetric bi-univalent class $\Sigma_m = \mathcal{A}_m \cap \Sigma$ on
`Metric.ball (0 : ℂ) 1`. -/
def IsMFoldBiUnivalent (m : ℕ) (f : ℂ → ℂ) : Prop :=
  IsMFoldSymmetricAnalytic m f ∧ IsBiUnivalent f

/-- Unfolded characterization of `PaperLib.Complex.IsMFoldBiUnivalent`. -/
theorem isMFoldBiUnivalent_def {m : ℕ} {f : ℂ → ℂ} :
    IsMFoldBiUnivalent m f ↔ IsMFoldSymmetricAnalytic m f ∧ IsBiUnivalent f := Iff.rfl

/-- Characterization of `PaperLib.Complex.IsMFoldBiUnivalent`. -/
@[grind =]
theorem isMFoldBiUnivalent_iff {m : ℕ} {f : ℂ → ℂ} :
    IsMFoldBiUnivalent m f ↔ IsMFoldSymmetricAnalytic m f ∧ IsBiUnivalent f := Iff.rfl

/-- Every `f ∈ IsMFoldBiUnivalent m` belongs to `PaperLib.Complex.IsMFoldSymmetricAnalytic m`. -/
theorem IsMFoldBiUnivalent.isMFoldSymmetricAnalytic {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldBiUnivalent m f) : IsMFoldSymmetricAnalytic m f := hf.1

/-- Every `f ∈ IsMFoldBiUnivalent m` belongs to `Complex.IsBiUnivalent`. -/
theorem IsMFoldBiUnivalent.isBiUnivalent {m : ℕ} {f : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f) :
    IsBiUnivalent f := hf.2

/-- Every `f ∈ IsMFoldBiUnivalent m` belongs to `PaperLib.Complex.IsMFoldSymmetricSchlicht m`. -/
theorem IsMFoldBiUnivalent.isMFoldSymmetricSchlicht {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldBiUnivalent m f) : IsMFoldSymmetricSchlicht m f :=
  isMFoldSymmetricSchlicht_iff.mpr ⟨hf.isMFoldSymmetricAnalytic, hf.isBiUnivalent.isSchlicht⟩

/-- Every `f ∈ IsMFoldBiUnivalent m` satisfies `1 ≤ m`. -/
theorem IsMFoldBiUnivalent.one_le {m : ℕ} {f : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f) : 1 ≤ m :=
  hf.isMFoldSymmetricAnalytic.one_le

/-- Every `f ∈ IsMFoldBiUnivalent m` belongs to `Complex.IsSchlicht`. -/
theorem IsMFoldBiUnivalent.isSchlicht {m : ℕ} {f : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f) :
    IsSchlicht f :=
  hf.isBiUnivalent.isSchlicht

/-- Every `f ∈ IsMFoldBiUnivalent m` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsMFoldBiUnivalent.isNormalizedAnalytic {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldBiUnivalent m f) : IsNormalizedAnalytic f :=
  hf.isSchlicht.isNormalizedAnalytic

/-- Membership in `PaperLib.Complex.IsMFoldBiUnivalent m` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsMFoldBiUnivalent.congr {m : ℕ} {f₁ f₂ : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsMFoldBiUnivalent m f₂ :=
  ⟨hf.isMFoldSymmetricAnalytic.congr heq, hf.isBiUnivalent.congr heq⟩

/-- Characterization $\Sigma_m = \mathcal{S}_m \cap \Sigma$. -/
theorem isMFoldBiUnivalent_iff_isMFoldSymmetricSchlicht_and_isBiUnivalent {m : ℕ} {f : ℂ → ℂ} :
    IsMFoldBiUnivalent m f ↔ IsMFoldSymmetricSchlicht m f ∧ IsBiUnivalent f :=
  ⟨fun hf ↦ ⟨hf.isMFoldSymmetricSchlicht, hf.isBiUnivalent⟩,
    fun ⟨hs, hb⟩ ↦ ⟨hs.isMFoldSymmetricAnalytic, hb⟩⟩

/-- For every `1 ≤ m`, the identity map belongs to `PaperLib.Complex.IsMFoldBiUnivalent m`. -/
theorem isMFoldBiUnivalent_id {m : ℕ} (hm : 1 ≤ m) : IsMFoldBiUnivalent m id :=
  ⟨isMFoldSymmetricAnalytic_id hm, isBiUnivalent_id⟩

/-- No function belongs to `PaperLib.Complex.IsMFoldBiUnivalent 0`. -/
theorem not_isMFoldBiUnivalent_zero_left (f : ℂ → ℂ) : ¬ IsMFoldBiUnivalent 0 f :=
  fun hf ↦ Nat.not_succ_le_zero 0 hf.one_le

/-- No constant function belongs to `PaperLib.Complex.IsMFoldBiUnivalent m`. -/
theorem not_isMFoldBiUnivalent_const (m : ℕ) (c : ℂ) : ¬ IsMFoldBiUnivalent m (fun _ ↦ c) :=
  fun hf ↦ not_isBiUnivalent_const c hf.isBiUnivalent

/-- Positive non-vacuity witness for `PaperLib.Complex.IsMFoldBiUnivalent m` when `1 ≤ m`. -/
theorem exists_isMFoldBiUnivalent {m : ℕ} (hm : 1 ≤ m) :
    ∃ f : ℂ → ℂ, IsMFoldBiUnivalent m f :=
  ⟨id, isMFoldBiUnivalent_id hm⟩

/-- Negative non-tautology witness for `PaperLib.Complex.IsMFoldBiUnivalent m`. -/
theorem exists_not_isMFoldBiUnivalent (m : ℕ) : ∃ f : ℂ → ℂ, ¬ IsMFoldBiUnivalent m f :=
  ⟨fun _ ↦ 0, not_isMFoldBiUnivalent_const m 0⟩

/-- **Identification at $m = 1$:** $\Sigma_1 = \Sigma$. -/
theorem isMFoldBiUnivalent_one_iff {f : ℂ → ℂ} : IsMFoldBiUnivalent 1 f ↔ IsBiUnivalent f := by
  rw [isMFoldBiUnivalent_iff, isMFoldSymmetricAnalytic_one_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.isNormalizedAnalytic, h⟩⟩

end DefsAndBasic

/-! ### Section 2: Inversion closure and $m$-fold inverse Taylor coefficients -/

section InversionClosureAndCoeffs

/-- **Inversion closure for bi-univalent inverse pairs:** if `(f, g)` is a bi-univalent inverse
pair and `f ∈ IsMFoldSymmetricAnalytic m`, then `g ∈ IsMFoldBiUnivalent m`. -/
theorem IsBiUnivalentInverse.isMFoldBiUnivalent_right {m : ℕ} {f g : ℂ → ℂ}
    (hinv : IsBiUnivalentInverse f g) (hf : IsMFoldSymmetricAnalytic m f) :
    IsMFoldBiUnivalent m g :=
  ⟨hf.of_isLocalInverseAtZero hinv.isSchlicht_right.differentiableOn hinv.isLocalInverseAtZero,
    isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr ⟨f, hinv.symm⟩⟩

/-- **Inversion closure of $\Sigma_m$:** for `f ∈ IsMFoldBiUnivalent m`, `biUnivalentInv f` also
belongs to `IsMFoldBiUnivalent m`. -/
theorem IsMFoldBiUnivalent.biUnivalentInv {m : ℕ} {f : ℂ → ℂ} (hf : IsMFoldBiUnivalent m f) :
    IsMFoldBiUnivalent m (_root_.Complex.biUnivalentInv f) :=
  (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv hf.isBiUnivalent).isMFoldBiUnivalent_right
    hf.isMFoldSymmetricAnalytic

/-- Vanishing of off-progression inverse Taylor coefficients `b_n = 0` ($n \not\equiv 1 \pmod m$)
for a bi-univalent inverse pair `(f, g)` with `f ∈ IsMFoldSymmetricAnalytic m`. -/
theorem IsBiUnivalentInverse.taylorCoeffZero_right_of_forall_ne {m : ℕ} {f g : ℂ → ℂ}
    (hinv : IsBiUnivalentInverse f g) (hf : IsMFoldSymmetricAnalytic m f) {n : ℕ}
    (hn : ∀ k : ℕ, n ≠ m * k + 1) : taylorCoeffZero g n = 0 :=
  (hinv.isMFoldBiUnivalent_right hf).isMFoldSymmetricAnalytic.taylorCoeffZero_eq_zero hn

/-- First nontrivial $m$-fold inverse Taylor coefficient $b_{m+1} = -a_{m+1}$ for a bi-univalent
inverse pair `(f, g)` with `f ∈ IsMFoldSymmetricAnalytic m`. -/
theorem IsBiUnivalentInverse.taylorCoeffZero_right_add_one {m : ℕ} {f g : ℂ → ℂ}
    (hinv : IsBiUnivalentInverse f g) (hf : IsMFoldSymmetricAnalytic m f) :
    taylorCoeffZero g (m + 1) = -taylorCoeffZero f (m + 1) :=
  hf.taylorCoeffZero_localInv_add_one hinv.isLocalInverseAtZero

/-- Second nontrivial $m$-fold inverse Taylor coefficient $b_{2m+1} = (m + 1) a_{m+1}^2 - a_{2m+1}$
for a bi-univalent inverse pair `(f, g)` with `f ∈ IsMFoldSymmetricAnalytic m`. -/
theorem IsBiUnivalentInverse.taylorCoeffZero_right_two_mul_add_one {m : ℕ} {f g : ℂ → ℂ}
    (hinv : IsBiUnivalentInverse f g) (hf : IsMFoldSymmetricAnalytic m f) :
    taylorCoeffZero g (2 * m + 1) =
      ((m + 1 : ℕ) : ℂ) * (taylorCoeffZero f (m + 1)) ^ 2 - taylorCoeffZero f (2 * m + 1) :=
  hf.taylorCoeffZero_localInv_two_mul_add_one hinv.isLocalInverseAtZero

/-- Third nontrivial $m$-fold inverse Taylor coefficient
$b_{3m+1} = -\bigl(\frac{1}{2}(m+1)(3m+2) a_{m+1}^3 - (3m+2) a_{m+1} a_{2m+1} + a_{3m+1}\bigr)$
for a bi-univalent inverse pair `(f, g)` with `f ∈ IsMFoldSymmetricAnalytic m`. -/
theorem IsBiUnivalentInverse.taylorCoeffZero_right_three_mul_add_one {m : ℕ} {f g : ℂ → ℂ}
    (hinv : IsBiUnivalentInverse f g) (hf : IsMFoldSymmetricAnalytic m f) :
    taylorCoeffZero g (3 * m + 1) =
      -((1 / 2 : ℂ) * ((m + 1 : ℕ) : ℂ) * ((3 * m + 2 : ℕ) : ℂ) *
            (taylorCoeffZero f (m + 1)) ^ 3 -
          ((3 * m + 2 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) * taylorCoeffZero f (2 * m + 1) +
          taylorCoeffZero f (3 * m + 1)) :=
  hf.taylorCoeffZero_localInv_three_mul_add_one hinv.isLocalInverseAtZero

/-- Vanishing of off-progression Taylor coefficients of `biUnivalentInv f` for
`f ∈ IsMFoldBiUnivalent m`. -/
theorem IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_of_forall_ne {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldBiUnivalent m f) {n : ℕ} (hn : ∀ k : ℕ, n ≠ m * k + 1) :
    taylorCoeffZero (_root_.Complex.biUnivalentInv f) n = 0 :=
  (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv
    hf.isBiUnivalent).taylorCoeffZero_right_of_forall_ne hf.isMFoldSymmetricAnalytic hn

/-- First Taylor coefficient $b_1 = 1$ of `biUnivalentInv f` for `f ∈ IsMFoldBiUnivalent m`. -/
theorem IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_one {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldBiUnivalent m f) : taylorCoeffZero (_root_.Complex.biUnivalentInv f) 1 = 1 :=
  IsBiUnivalent.taylorCoeffZero_biUnivalentInv_one hf.isBiUnivalent

/-- Taylor coefficient $b_{m+1} = -a_{m+1}$ of `biUnivalentInv f` for
`f ∈ IsMFoldBiUnivalent m`. -/
theorem IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_add_one {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldBiUnivalent m f) :
    taylorCoeffZero (_root_.Complex.biUnivalentInv f) (m + 1) = -taylorCoeffZero f (m + 1) :=
  (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv
    hf.isBiUnivalent).taylorCoeffZero_right_add_one hf.isMFoldSymmetricAnalytic

/-- Taylor coefficient $b_{2m+1} = (m + 1) a_{m+1}^2 - a_{2m+1}$ of `biUnivalentInv f` for
`f ∈ IsMFoldBiUnivalent m`. -/
theorem IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_two_mul_add_one {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldBiUnivalent m f) :
    taylorCoeffZero (_root_.Complex.biUnivalentInv f) (2 * m + 1) =
      ((m + 1 : ℕ) : ℂ) * (taylorCoeffZero f (m + 1)) ^ 2 - taylorCoeffZero f (2 * m + 1) :=
  (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv
    hf.isBiUnivalent).taylorCoeffZero_right_two_mul_add_one hf.isMFoldSymmetricAnalytic

/-- Taylor coefficient
$b_{3m+1} = -\bigl(\frac{1}{2}(m+1)(3m+2) a_{m+1}^3 - (3m+2) a_{m+1} a_{2m+1} + a_{3m+1}\bigr)$
of `biUnivalentInv f` for `f ∈ IsMFoldBiUnivalent m`. -/
theorem IsMFoldBiUnivalent.taylorCoeffZero_biUnivalentInv_three_mul_add_one {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldBiUnivalent m f) :
    taylorCoeffZero (_root_.Complex.biUnivalentInv f) (3 * m + 1) =
      -((1 / 2 : ℂ) * ((m + 1 : ℕ) : ℂ) * ((3 * m + 2 : ℕ) : ℂ) *
            (taylorCoeffZero f (m + 1)) ^ 3 -
          ((3 * m + 2 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) * taylorCoeffZero f (2 * m + 1) +
          taylorCoeffZero f (3 * m + 1)) :=
  (IsBiUnivalent.isBiUnivalentInverse_biUnivalentInv
    hf.isBiUnivalent).taylorCoeffZero_right_three_mul_add_one hf.isMFoldSymmetricAnalytic

end InversionClosureAndCoeffs

/-! ### Section 3: Root-pullback equivalence between $\Sigma$ and $\Sigma_m$ -/

section RootPullbackEquivalence

private lemma pow_mem_ball_zero_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ^ m ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz (by omega)

private lemma exists_pow_eq_of_mem_ball {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {v : ℂ}
    (hv : v ∈ Metric.ball (0 : ℂ) (δ ^ m)) : ∃ w ∈ Metric.ball (0 : ℂ) δ, w ^ m = v := by
  by_cases hv0 : v = 0
  · exact ⟨0, mem_ball_self hδ, by rw [hv0, zero_pow (by omega)]⟩
  · let w : ℂ := _root_.Complex.exp (_root_.Complex.log v / (m : ℂ))
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hwm : w ^ m = v := by
      rw [← _root_.Complex.exp_natCast_mul,
        show (m : ℂ) * (_root_.Complex.log v / (m : ℂ)) = _root_.Complex.log v by
          field_simp [hm_ne],
        _root_.Complex.exp_log hv0]
    refine ⟨w, mem_ball_zero_iff.mpr (lt_of_pow_lt_pow_left₀ m hδ.le ?_), hwm⟩
    rw [← norm_pow, hwm]; exact mem_ball_zero_iff.mp hv

/-- Surjectivity descent for `z ↦ z ^ m`: for `1 ≤ m`, if `F₁ (z ^ m) = F₂ (z ^ m)` for all
`z ∈ Metric.ball (0 : ℂ) 1`, then `F₁ = F₂` on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_ball_of_comp_pow_eq {m : ℕ} (hm : 1 ≤ m) {F₁ F₂ : ℂ → ℂ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, F₁ (z ^ m) = F₂ (z ^ m)) :
    Set.EqOn F₁ F₂ (Metric.ball 0 1) := fun u hu ↦ by
  obtain ⟨z, hz, rfl⟩ := exists_pow_eq_of_mem_ball hm one_pos (by simpa using hu)
  exact h z hz

/-- **Converse root-pullback construction:** every $m$-fold symmetric schlicht function
`h ∈ IsMFoldSymmetricSchlicht m` descends to a normalized schlicht function `F ∈ IsSchlicht`
satisfying `h z ^ m = F (z ^ m)` on `Metric.ball (0 : ℂ) 1`, uniquely determined on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsMFoldSymmetricSchlicht.exists_isSchlicht_pow_eq {m : ℕ} {h : ℂ → ℂ}
    (hh : IsMFoldSymmetricSchlicht m h) :
    ∃ F : ℂ → ℂ, IsSchlicht F ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ m = F (z ^ m)) ∧
      ∀ G : ℂ → ℂ, (∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ m = G (z ^ m)) →
        Set.EqOn G F (Metric.ball 0 1) := by
  have hm := hh.isMFoldSymmetricAnalytic.one_le
  obtain ⟨ψ, hψ_diff, hψ0, _, hψ_eq⟩ :=
    hh.isMFoldSymmetricAnalytic.exists_differentiableOn_mul_comp_pow
  let F : ℂ → ℂ := fun u ↦ u * ψ u ^ m
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    differentiableOn_id.mul (hψ_diff.pow m)
  have hF_d0 : deriv F 0 = 1 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hdψm : HasDerivAt (fun u ↦ ψ u ^ m) (deriv (fun u ↦ ψ u ^ m) 0) 0 :=
      ((hψ_diff.pow m).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hd := (hasDerivAt_id' (0 : ℂ)).fun_mul hdψm
    rw [hd.deriv]
    simp [hψ0]
  have hF_norm : IsNormalizedAnalytic F :=
    isNormalizedAnalytic_iff.mpr ⟨hF_diff, by simp [F], hF_d0⟩
  have hF_pow : ∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ m = F (z ^ m) := fun z hz ↦ by
    dsimp only [F]
    rw [hψ_eq z hz, mul_pow]
  obtain ⟨_, hrot⟩ := (isMFoldSymmetricAnalytic_iff_rotational hm).mp hh.isMFoldSymmetricAnalytic
  have hF_inj : Set.InjOn F (Metric.ball 0 1) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    obtain ⟨w₁, hw₁, rfl⟩ := exists_pow_eq_of_mem_ball hm one_pos (by simpa using hu₁)
    obtain ⟨w₂, hw₂, rfl⟩ := exists_pow_eq_of_mem_ball hm one_pos (by simpa using hu₂)
    have hpow_eq : h w₁ ^ m = h w₂ ^ m := by
      rw [hF_pow w₁ hw₁, hF_pow w₂ hw₂, heq]
    by_cases hw2_0 : h w₂ = 0
    · have hw1_0 : h w₁ = 0 := by
        by_contra hne
        exact pow_ne_zero m hne (by rw [hpow_eq, hw2_0, zero_pow (by omega)])
      rw [hh.isSchlicht.injOn hw₁ hw₂ (hw1_0.trans hw2_0.symm)]
    · let ζ : ℂ := h w₁ / h w₂
      have hζm : ζ ^ m = 1 := by
        dsimp only [ζ]
        rw [div_pow, hpow_eq, div_self (pow_ne_zero m hw2_0)]
      have hζ_norm : ‖ζ‖ = 1 := _root_.Complex.norm_eq_one_of_pow_eq_one hζm (by omega)
      have hζw₂_mem : ζ * w₂ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul]
        exact mem_ball_zero_iff.mp hw₂
      have hw_eq : h w₁ = h (ζ * w₂) := by
        rw [hrot ζ hζm w₂ hw₂]
        dsimp only [ζ]
        rw [div_mul_cancel₀ _ hw2_0]
      rw [hh.isSchlicht.injOn hw₁ hζw₂_mem hw_eq, mul_pow, hζm, one_mul]
  refine ⟨F, isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hF_norm, hF_inj⟩, hF_pow,
    fun G hG ↦ eqOn_ball_of_comp_pow_eq hm fun z hz ↦ (hG z hz).symm.trans (hF_pow z hz)⟩

private lemma isLocalInverseAtZero_of_pow_eq {m : ℕ} (hm : 1 ≤ m) {F G h g : ℂ → ℂ}
    (hh : IsNormalizedAnalytic h) (hg : IsNormalizedAnalytic g) (hFG : IsLocalInverseAtZero F G)
    (hh_pow : ∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ m = F (z ^ m))
    (hg_pow : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w ^ m = G (w ^ m)) :
    IsLocalInverseAtZero h g := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg0_diff : DifferentiableAt ℂ g 0 :=
    hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)
  have hg_ball : ∀ᶠ w in 𝓝 (0 : ℂ), g w ∈ Metric.ball (0 : ℂ) 1 :=
    hg0_diff.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hg.map_zero]; exact h0))
  have hpow_tend : Tendsto (fun w : ℂ ↦ w ^ m) (𝓝 0) (𝓝 0) := by
    have ht := (continuous_pow m : Continuous fun w : ℂ ↦ w ^ m).tendsto 0
    rwa [zero_pow (by omega : m ≠ 0)] at ht
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds h0)
      (Filter.inter_mem hg_ball (hpow_tend.eventually (isLocalInverseAtZero_iff.mp hFG).2.2)))
  let φ : ℂ → ℂ := h ∘ g
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 δ) :=
    hh.differentiableOn.comp
      (hg.differentiableOn.mono fun _ hw ↦ (hδ_spec (Metric.mem_ball.mp hw)).1)
      fun _ hw ↦ (hδ_spec (Metric.mem_ball.mp hw)).2.1
  have hφ0 : φ 0 = 0 := by simp [φ, hg.map_zero, hh.map_zero]
  have hh0_diff : DifferentiableAt ℂ h 0 :=
    hh.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)
  have hφ'0 : deriv φ 0 = 1 := by
    have hd := (by simpa [hg.map_zero, hh.deriv_zero] using hh0_diff.hasDerivAt :
      HasDerivAt h 1 (g 0)).comp 0 (by simpa [hg.deriv_zero] using hg0_diff.hasDerivAt)
    simpa [φ] using hd.deriv
  let q : ℂ → ℂ := dslope φ 0
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 δ) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hδ))).mpr hφ_diff
  have hq0 : q 0 = 1 := by simp [q, dslope_same, hφ'0]
  have hq_pow : ∀ w ∈ Metric.ball (0 : ℂ) δ, q w ^ m = 1 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0; simp [hq0]
    · obtain ⟨hwb, hgwb, hFGw⟩ := hδ_spec (Metric.mem_ball.mp hw)
      have hφ_pow : φ w ^ m = w ^ m := by
        change h (g w) ^ m = w ^ m
        rw [hh_pow (g w) hgwb, hg_pow w hwb]
        exact hFGw
      have hmul : w ^ m * q w ^ m = w ^ m * 1 := by
        rw [← mul_pow, mul_one]
        have hds := sub_smul_dslope φ 0 w
        rw [sub_zero, smul_eq_mul, hφ0, sub_zero] at hds
        rw [show q w = dslope φ 0 w from rfl, hds, hφ_pow]
      exact mul_left_cancel₀ (pow_ne_zero m hw0) hmul
  have hq_deriv : ∀ w ∈ Metric.ball (0 : ℂ) δ, deriv q w = 0 := fun w hw ↦ by
    have hd1 : HasDerivAt (fun z ↦ q z ^ m) ((m : ℂ) * q w ^ (m - 1) * deriv q w) w :=
      ((hq_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).pow m
    have hd2 := (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hq_pow)
    have hmul : (m : ℂ) * q w ^ m * deriv q w = 0 := by
      have h1 := congrArg (fun x ↦ q w * x) (hd1.unique hd2)
      rwa [mul_zero, ← mul_assoc, ← mul_assoc, mul_comm (q w) (m : ℂ), mul_assoc (m : ℂ),
        ← pow_succ', Nat.sub_add_cancel hm] at h1
    rw [hq_pow w hw, mul_one, mul_eq_zero] at hmul
    exact hmul.resolve_left (Nat.cast_ne_zero.mpr (by omega))
  refine isLocalInverseAtZero_iff.mpr ⟨hg0_diff, hg.map_zero, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
  have hqw : q w = 1 := (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 δ).isPreconnected
    hq_diff hq_deriv hw (mem_ball_self hδ)).trans hq0
  have hds := sub_smul_dslope φ 0 w
  rw [sub_zero, smul_eq_mul, hφ0, sub_zero] at hds
  change φ w = w
  rw [← hds, show dslope φ 0 w = q w from rfl, hqw, mul_one]

/-- **Pullback preservation of bi-univalent inverse pairs:** for `1 ≤ m`, if `(F, G)` is a
bi-univalent inverse pair, then `(mFoldPullback m F, mFoldPullback m G)` is also a bi-univalent
inverse pair. -/
theorem IsBiUnivalentInverse.mFoldPullback {m : ℕ} (hm : 1 ≤ m) {F G : ℂ → ℂ}
    (hFG : IsBiUnivalentInverse F G) :
    IsBiUnivalentInverse (mFoldPullback m F) (mFoldPullback m G) :=
  have hh := isMFoldSymmetricSchlicht_mFoldPullback hm hFG.isSchlicht_left
  have hg := isMFoldSymmetricSchlicht_mFoldPullback hm hFG.isSchlicht_right
  isBiUnivalentInverse_iff.mpr ⟨hh.isSchlicht, hg.isSchlicht,
    isLocalInverseAtZero_of_pow_eq hm hh.isSchlicht.isNormalizedAnalytic
      hg.isSchlicht.isNormalizedAnalytic hFG.isLocalInverseAtZero
      (fun _ hz ↦ mFoldPullback_pow hm hFG.isSchlicht_left hz)
      (fun _ hw ↦ mFoldPullback_pow hm hFG.isSchlicht_right hw)⟩

/-- **Root-pullback equivalence between $\Sigma$ and $\Sigma_m$:** for `1 ≤ m`, `F ∈ IsSchlicht`,
and `h ∈ IsMFoldSymmetricSchlicht m` satisfying `(h z) ^ m = F (z ^ m)` on `Metric.ball (0 : ℂ) 1`,
`F` is bi-univalent if and only if `h` is $m$-fold symmetric bi-univalent. -/
theorem isMFoldBiUnivalent_iff_of_pow_eq {m : ℕ} (hm : 1 ≤ m) {F h : ℂ → ℂ} (hF : IsSchlicht F)
    (hh : IsMFoldSymmetricSchlicht m h)
    (hpow : ∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ m = F (z ^ m)) :
    IsBiUnivalent F ↔ IsMFoldBiUnivalent m h := by
  constructor
  · intro hF_bi
    obtain ⟨G, hFG⟩ := isBiUnivalent_iff_exists_isBiUnivalentInverse.mp hF_bi
    have hg := isMFoldSymmetricSchlicht_mFoldPullback hm hFG.isSchlicht_right
    have hinv_hg : IsLocalInverseAtZero h (mFoldPullback m G) :=
      isLocalInverseAtZero_of_pow_eq hm hh.isSchlicht.isNormalizedAnalytic
        hg.isSchlicht.isNormalizedAnalytic hFG.isLocalInverseAtZero hpow
        (fun _ hw ↦ mFoldPullback_pow hm hFG.isSchlicht_right hw)
    exact ⟨hh.isMFoldSymmetricAnalytic,
      isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr
        ⟨mFoldPullback m G, isBiUnivalentInverse_iff.mpr ⟨hh.isSchlicht, hg.isSchlicht, hinv_hg⟩⟩⟩
  · intro hh_bi
    obtain ⟨g, hhg⟩ := isBiUnivalent_iff_exists_isBiUnivalentInverse.mp hh_bi.isBiUnivalent
    have hg_symm := hhg.isMFoldBiUnivalent_right hh.isMFoldSymmetricAnalytic
    obtain ⟨G, hG, hg_pow, _⟩ := hg_symm.isMFoldSymmetricSchlicht.exists_isSchlicht_pow_eq
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hg_ball : ∀ᶠ w in 𝓝 (0 : ℂ), g w ∈ Metric.ball (0 : ℂ) 1 :=
      (hG.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0) |> fun _ ↦
        (hhg.isSchlicht_right.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds h0)).continuousAt.eventually
          (isOpen_ball.mem_nhds (by rw [hhg.isSchlicht_right.map_zero]; exact h0)))
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp
      (Filter.inter_mem (isOpen_ball.mem_nhds h0)
        (Filter.inter_mem hg_ball (isLocalInverseAtZero_iff.mp hhg.isLocalInverseAtZero).2.2))
    refine isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr
      ⟨G, isBiUnivalentInverse_iff.mpr ⟨hF, hG, isLocalInverseAtZero_iff.mpr
        ⟨hG.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0), hG.map_zero, ?_⟩⟩⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (pow_pos hδ m))] with u hu
    obtain ⟨w, hwδ, rfl⟩ := exists_pow_eq_of_mem_ball hm hδ hu
    obtain ⟨hwb, hgwb, hhgw⟩ := hδ_spec (Metric.mem_ball.mp hwδ)
    simp only [Function.comp_apply, id_eq] at hhgw ⊢
    rw [← hg_pow w hwb, ← hpow (g w) hgwb, hhgw]

/-- **Root-pullback equivalence for `PaperLib.Complex.mFoldPullback`:** for `1 ≤ m` and
`F ∈ IsSchlicht`, `mFoldPullback m F ∈ IsMFoldBiUnivalent m ↔ IsBiUnivalent F`. -/
theorem isMFoldBiUnivalent_mFoldPullback_iff {m : ℕ} (hm : 1 ≤ m) {F : ℂ → ℂ} (hF : IsSchlicht F) :
    IsMFoldBiUnivalent m (mFoldPullback m F) ↔ IsBiUnivalent F :=
  (isMFoldBiUnivalent_iff_of_pow_eq hm hF (isMFoldSymmetricSchlicht_mFoldPullback hm hF)
    (fun _ hz ↦ mFoldPullback_pow hm hF hz)).symm

end RootPullbackEquivalence

/-! ### Section 4: Explicit families in $\Sigma_m$ and $m$-fold Koebe non-membership -/

section ExamplesAndKoebe

/-- For `1 ≤ m` and `‖c‖ ≤ 1`, `(mFoldBinomialFun m c, mFoldBinomialFun m (-c))` is a bi-univalent
inverse pair. -/
theorem isBiUnivalentInverse_mFoldBinomialFun {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsBiUnivalentInverse (mFoldBinomialFun m c) (mFoldBinomialFun m (-c)) :=
  isBiUnivalentInverse_iff.mpr
    ⟨(isMFoldSymmetricSchlicht_mFoldBinomialFun hm hc).isSchlicht,
      (isMFoldSymmetricSchlicht_mFoldBinomialFun hm (by simpa using hc)).isSchlicht,
      isLocalInverseAtZero_mFoldBinomialFun hm hc⟩

/-- For `1 ≤ m` and `‖c‖ ≤ 1`, `mFoldBinomialFun m c` belongs to
`PaperLib.Complex.IsMFoldBiUnivalent m`. -/
theorem isMFoldBiUnivalent_mFoldBinomialFun {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsMFoldBiUnivalent m (mFoldBinomialFun m c) :=
  ⟨(isMFoldSymmetricSchlicht_mFoldBinomialFun hm hc).isMFoldSymmetricAnalytic,
    isBiUnivalent_iff_exists_isBiUnivalentInverse.mpr
      ⟨mFoldBinomialFun m (-c), isBiUnivalentInverse_mFoldBinomialFun hm hc⟩⟩

private lemma re_dslope_pos_of_hasDerivAt {f f' : ℂ → ℂ} (hf0 : f 0 = 0) (hf'0 : f' 0 = 1)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (f' z) z)
    (hf'_cont : ContinuousOn f' (Metric.ball 0 1))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (f' z).re)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 u ∈ _root_.Complex.slitPlane := by
  rw [_root_.Complex.mem_slitPlane_iff]
  left
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [dslope_same, (hd 0 (mem_ball_self one_pos)).deriv, hf'0]
    exact one_re.symm ▸ zero_lt_one
  · have htu_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans_lt (mem_ball_zero_iff.mp hu)
    have hcont_c : ContinuousOn (fun t : ℝ ↦ f' ((t : ℂ) * u)) (Set.Icc 0 1) :=
      hf'_cont.comp (continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ htu_mem t ht
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * u)) (u * f' ((t : ℂ) * u)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const u
      exact ((hd _ (htu_mem t ht)).scomp t hlin).congr_deriv (by simp [smul_eq_mul])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuousOn_const.mul hcont_c).intervalIntegrable_of_Icc zero_le_one)
    simp only [_root_.Complex.ofReal_one, one_mul, _root_.Complex.ofReal_zero, zero_mul, hf0,
      sub_zero] at hint
    rw [intervalIntegral.integral_const_mul] at hint
    have hdslope : dslope f 0 u = ∫ t in (0 : ℝ)..1, f' ((t : ℂ) * u) := by
      rw [dslope_of_ne _ hu0, slope_def_field, hf0, sub_zero, sub_zero, ← hint,
        mul_div_cancel_left₀ _ hu0]
    rw [hdslope, show (∫ t in (0 : ℝ)..1, f' ((t : ℂ) * u)).re =
        ∫ t in (0 : ℝ)..1, (f' ((t : ℂ) * u)).re from
      (by simpa [RCLike.re_eq_complex_re] using (intervalIntegral.intervalIntegral_re
        (hcont_c.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)).symm)]
    have hcont_r : ContinuousOn (fun t : ℝ ↦ (f' ((t : ℂ) * u)).re) (Set.Icc 0 1) :=
      _root_.Complex.continuous_re.comp_continuousOn hcont_c
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr zero_le_one) hcont_r
    have hm_pos : 0 < (f' ((t₀ : ℂ) * u)).re := hre _ (htu_mem t₀ ht₀)
    have hle : ∫ _ in (0 : ℝ)..1, (f' ((t₀ : ℂ) * u)).re ≤
        ∫ t in (0 : ℝ)..1, (f' ((t : ℂ) * u)).re :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hcont_r.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ hmin ht
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hle
    exact lt_of_lt_of_le hm_pos hle

private lemma eqOn_mFoldPullback_of_dslope_slitPlane {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : IsSchlicht f)
    (hslit : ∀ u ∈ Metric.ball (0 : ℂ) 1, dslope f 0 u ∈ _root_.Complex.slitPlane) :
    Set.EqOn (fun z ↦ z * dslope f 0 (z ^ m) ^ (1 / (m : ℂ))) (mFoldPullback m f)
      (Metric.ball 0 1) := by
  let g : ℂ → ℂ := fun z ↦ z * dslope f 0 (z ^ m) ^ (1 / (m : ℂ))
  have hq_diff := hf.isNormalizedAnalytic.differentiableOn_dslope
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (dslope f 0 (z ^ m) ^ (1 / (m : ℂ)) +
        z * ((1 / (m : ℂ)) * dslope f 0 (z ^ m) ^ (1 / (m : ℂ) - 1) *
          (deriv (dslope f 0) (z ^ m) * ((m : ℂ) * z ^ (m - 1))))) z := fun z hz ↦ by
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ m) ((m : ℂ) * z ^ (m - 1)) z := hasDerivAt_pow m z
    have hq_at : HasDerivAt (dslope f 0) (deriv (dslope f 0) (z ^ m)) (z ^ m) :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds (pow_mem_ball_zero_one hm hz))).hasDerivAt
    have hq_comp :
        HasDerivAt (fun w : ℂ ↦ dslope f 0 (w ^ m))
          (deriv (dslope f 0) (z ^ m) * ((m : ℂ) * z ^ (m - 1))) z :=
      hq_at.comp z hpow
    have hcp := hq_comp.cpow_const (c := 1 / (m : ℂ))
      (hslit (z ^ m) (pow_mem_ball_zero_one hm hz))
    exact ((hasDerivAt_id' z).fun_mul hcp).congr_deriv (by ring)
  have hg_norm : IsNormalizedAnalytic g := by
    have hd0 := (hg_deriv 0 (mem_ball_self one_pos)).deriv
    simp only [zero_pow (by omega : m ≠ 0), hf.isNormalizedAnalytic.dslope_zero,
      _root_.Complex.one_cpow, zero_mul, add_zero] at hd0
    exact isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt, by simp [g], hd0⟩
  have hg_pow : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ^ m = f (z ^ m) := fun z hz ↦ by
    have hne : dslope f 0 (z ^ m) ≠ 0 :=
      _root_.Complex.slitPlane_ne_zero (hslit (z ^ m) (pow_mem_ball_zero_one hm hz))
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [g]
    rw [mul_pow, _root_.Complex.cpow_def_of_ne_zero hne, ← _root_.Complex.exp_natCast_mul,
      show (m : ℂ) * (_root_.Complex.log (dslope f 0 (z ^ m)) * (1 / (m : ℂ))) =
          _root_.Complex.log (dslope f 0 (z ^ m)) by field_simp [hm_ne],
      _root_.Complex.exp_log hne, ← hf.isNormalizedAnalytic.eq_mul_dslope (z ^ m)]
  exact eqOn_mFoldPullback_of_pow_eq hm hf hg_norm.differentiableOn hg_norm.deriv_zero hg_pow

/-- For `1 ≤ m`, `(mFoldPullback m biUnivalentNegLog, mFoldPullback m biUnivalentNegLogInv)` is
a bi-univalent inverse pair. -/
theorem isBiUnivalentInverse_mFoldPullback_biUnivalentNegLog {m : ℕ} (hm : 1 ≤ m) :
    IsBiUnivalentInverse (mFoldPullback m biUnivalentNegLog)
      (mFoldPullback m biUnivalentNegLogInv) :=
  isBiUnivalentInverse_biUnivalentNegLog.mFoldPullback hm

/-- For `1 ≤ m`, `mFoldPullback m biUnivalentNegLog` belongs to
`PaperLib.Complex.IsMFoldBiUnivalent m`. -/
theorem isMFoldBiUnivalent_mFoldPullback_biUnivalentNegLog {m : ℕ} (hm : 1 ≤ m) :
    IsMFoldBiUnivalent m (mFoldPullback m biUnivalentNegLog) :=
  (isMFoldBiUnivalent_mFoldPullback_iff hm isSchlicht_biUnivalentNegLog).mpr
    isBiUnivalent_biUnivalentNegLog

/-- The explicit $m$-fold symmetric logarithmic branch
$L_m(z) = z \bigl(\Delta_0 f_{\mathrm{log}}(z^m)\bigr)^{1/m}$. -/
noncomputable def mFoldNegLog (m : ℕ) (z : ℂ) : ℂ :=
  z * (dslope biUnivalentNegLog 0 (z ^ m)) ^ (1 / (m : ℂ))

/-- Definitional formula for `PaperLib.Complex.mFoldNegLog`. -/
theorem mFoldNegLog_def (m : ℕ) :
    mFoldNegLog m = fun z ↦ z * (dslope biUnivalentNegLog 0 (z ^ m)) ^ (1 / (m : ℂ)) := by
  funext z; rw [mFoldNegLog]

/-- Pointwise evaluation formula `mFoldNegLog m z`. -/
@[grind =]
theorem mFoldNegLog_apply (m : ℕ) (z : ℂ) :
    mFoldNegLog m z = z * (dslope biUnivalentNegLog 0 (z ^ m)) ^ (1 / (m : ℂ)) := by
  rw [mFoldNegLog]

/-- On `Metric.ball (0 : ℂ) 1`, the difference quotient `dslope biUnivalentNegLog 0` takes values
in `Complex.slitPlane`. -/
theorem dslope_biUnivalentNegLog_mem_slitPlane {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    dslope biUnivalentNegLog 0 u ∈ _root_.Complex.slitPlane := by
  have h1sub_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 - z).re := fun z hz ↦ by
    have hlt := mem_ball_zero_iff.mp hz
    have hle := _root_.Complex.re_le_norm z
    rw [_root_.Complex.sub_re, _root_.Complex.one_re]; linarith
  have h1sub_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h0 ↦
    lt_irrefl 0 (by simpa [h0] using h1sub_re z hz)
  refine re_dslope_pos_of_hasDerivAt (f' := fun z ↦ (1 - z)⁻¹)
    isSchlicht_biUnivalentNegLog.map_zero (by norm_num)
    (fun z hz ↦ ?_) ?_ (fun z hz ↦ ?_) hu
  · rw [biUnivalentNegLog_def]
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub 1
    exact ((_root_.Complex.hasDerivAt_log (Or.inl (h1sub_re z hz))).comp z hsub).neg.congr_deriv
      (by ring)
  · exact (continuousOn_const.sub continuousOn_id).inv₀ h1sub_ne
  · rw [_root_.Complex.inv_re]
    exact div_pos (h1sub_re z hz) (_root_.Complex.normSq_pos.mpr (h1sub_ne z hz))

/-- Agreement on `Metric.ball (0 : ℂ) 1` between `mFoldNegLog m` and
`mFoldPullback m biUnivalentNegLog` for `1 ≤ m`. -/
theorem mFoldNegLog_eqOn_mFoldPullback {m : ℕ} (hm : 1 ≤ m) :
    Set.EqOn (mFoldNegLog m) (mFoldPullback m biUnivalentNegLog) (Metric.ball 0 1) :=
  fun z hz ↦ by
    rw [mFoldNegLog_apply]
    exact eqOn_mFoldPullback_of_dslope_slitPlane hm isSchlicht_biUnivalentNegLog
      (fun _ hu ↦ dslope_biUnivalentNegLog_mem_slitPlane hu) hz

/-- Power identity `mFoldNegLog m z ^ m = biUnivalentNegLog (z ^ m)` for `1 ≤ m` and
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem mFoldNegLog_pow {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mFoldNegLog m z ^ m = biUnivalentNegLog (z ^ m) := by
  rw [mFoldNegLog_eqOn_mFoldPullback hm hz, mFoldPullback_pow hm isSchlicht_biUnivalentNegLog hz]

/-- For `1 ≤ m`, `(mFoldNegLog m, mFoldPullback m biUnivalentNegLogInv)` is a bi-univalent
inverse pair. -/
theorem isBiUnivalentInverse_mFoldNegLog {m : ℕ} (hm : 1 ≤ m) :
    IsBiUnivalentInverse (mFoldNegLog m) (mFoldPullback m biUnivalentNegLogInv) :=
  (isBiUnivalentInverse_mFoldPullback_biUnivalentNegLog hm).congr
    (mFoldNegLog_eqOn_mFoldPullback hm).symm (Set.eqOn_refl _ _)

/-- For `1 ≤ m`, `mFoldNegLog m` belongs to `PaperLib.Complex.IsMFoldBiUnivalent m`. -/
theorem isMFoldBiUnivalent_mFoldNegLog {m : ℕ} (hm : 1 ≤ m) :
    IsMFoldBiUnivalent m (mFoldNegLog m) :=
  (isMFoldBiUnivalent_mFoldPullback_biUnivalentNegLog hm).congr
    (mFoldNegLog_eqOn_mFoldPullback hm).symm

/-- For `1 ≤ m`, `(mFoldPullback m biUnivalentArtanh, mFoldPullback m biUnivalentArtanhInv)` is
a bi-univalent inverse pair. -/
theorem isBiUnivalentInverse_mFoldPullback_biUnivalentArtanh {m : ℕ} (hm : 1 ≤ m) :
    IsBiUnivalentInverse (mFoldPullback m biUnivalentArtanh)
      (mFoldPullback m biUnivalentArtanhInv) :=
  isBiUnivalentInverse_biUnivalentArtanh.mFoldPullback hm

/-- For `1 ≤ m`, `mFoldPullback m biUnivalentArtanh` belongs to
`PaperLib.Complex.IsMFoldBiUnivalent m`. -/
theorem isMFoldBiUnivalent_mFoldPullback_biUnivalentArtanh {m : ℕ} (hm : 1 ≤ m) :
    IsMFoldBiUnivalent m (mFoldPullback m biUnivalentArtanh) :=
  (isMFoldBiUnivalent_mFoldPullback_iff hm isSchlicht_biUnivalentArtanh).mpr
    isBiUnivalent_biUnivalentArtanh

/-- The explicit $m$-fold symmetric inverse-hyperbolic-tangent branch
$A_m(z) = z \bigl(\Delta_0 f_{\mathrm{artanh}}(z^m)\bigr)^{1/m}$. -/
noncomputable def mFoldArtanh (m : ℕ) (z : ℂ) : ℂ :=
  z * (dslope biUnivalentArtanh 0 (z ^ m)) ^ (1 / (m : ℂ))

/-- Definitional formula for `PaperLib.Complex.mFoldArtanh`. -/
theorem mFoldArtanh_def (m : ℕ) :
    mFoldArtanh m = fun z ↦ z * (dslope biUnivalentArtanh 0 (z ^ m)) ^ (1 / (m : ℂ)) := by
  funext z; rw [mFoldArtanh]

/-- Pointwise evaluation formula `mFoldArtanh m z`. -/
@[grind =]
theorem mFoldArtanh_apply (m : ℕ) (z : ℂ) :
    mFoldArtanh m z = z * (dslope biUnivalentArtanh 0 (z ^ m)) ^ (1 / (m : ℂ)) := by
  rw [mFoldArtanh]

/-- On `Metric.ball (0 : ℂ) 1`, the difference quotient `dslope biUnivalentArtanh 0` takes values
in `Complex.slitPlane`. -/
theorem dslope_biUnivalentArtanh_mem_slitPlane {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    dslope biUnivalentArtanh 0 u ∈ _root_.Complex.slitPlane := by
  have h1sq_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 - z ^ 2).re := fun z hz ↦ by
    have hlt := pow_mem_ball_zero_one (by omega : 1 ≤ 2) hz
    have hle := _root_.Complex.re_le_norm (z ^ 2)
    rw [_root_.Complex.sub_re, _root_.Complex.one_re]; linarith [mem_ball_zero_iff.mp hlt]
  have h1sq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 2 ≠ 0 := fun z hz h0 ↦
    lt_irrefl 0 (by simpa [h0] using h1sq_re z hz)
  refine re_dslope_pos_of_hasDerivAt (f' := fun z ↦ (1 - z ^ 2)⁻¹)
    isSchlicht_biUnivalentArtanh.map_zero (by norm_num)
    (fun z hz ↦ ?_) ?_ (fun z hz ↦ ?_) hu
  · have hlt := mem_ball_zero_iff.mp hz
    have h1sub : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    have h1add : 1 + z ≠ 0 := by
      rw [show 1 + z = 1 - (-z) by ring]
      exact (isUnit_one_sub_of_norm_lt_one (by simpa using hlt)).ne_zero
    have hslit : (1 + z) / (1 - z) ∈ _root_.Complex.slitPlane := by
      rw [← cayleyCaratheodoryKernel_apply, _root_.Complex.mem_slitPlane_iff]
      exact Or.inl (isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz)
    have hd_num : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id' z).const_add 1
    have hd_den : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub 1
    have hd_q : HasDerivAt (fun w : ℂ ↦ (1 + w) / (1 - w)) (2 / (1 - z) ^ 2) z :=
      (hd_num.div hd_den h1sub).congr_deriv (by field_simp [h1sub]; ring)
    rw [biUnivalentArtanh_def]
    refine (((_root_.Complex.hasDerivAt_log hslit).comp z hd_q).const_mul (1 / 2 : ℂ)).congr_deriv
      ?_
    have hsq := h1sq_ne z hz
    field_simp [h1sub, h1add, hsq]
    ring
  · exact (continuousOn_const.sub (continuousOn_id.pow 2)).inv₀ h1sq_ne
  · rw [_root_.Complex.inv_re]
    exact div_pos (h1sq_re z hz) (_root_.Complex.normSq_pos.mpr (h1sq_ne z hz))

/-- Agreement on `Metric.ball (0 : ℂ) 1` between `mFoldArtanh m` and
`mFoldPullback m biUnivalentArtanh` for `1 ≤ m`. -/
theorem mFoldArtanh_eqOn_mFoldPullback {m : ℕ} (hm : 1 ≤ m) :
    Set.EqOn (mFoldArtanh m) (mFoldPullback m biUnivalentArtanh) (Metric.ball 0 1) :=
  fun z hz ↦ by
    rw [mFoldArtanh_apply]
    exact eqOn_mFoldPullback_of_dslope_slitPlane hm isSchlicht_biUnivalentArtanh
      (fun _ hu ↦ dslope_biUnivalentArtanh_mem_slitPlane hu) hz

/-- Power identity `mFoldArtanh m z ^ m = biUnivalentArtanh (z ^ m)` for `1 ≤ m` and
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem mFoldArtanh_pow {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mFoldArtanh m z ^ m = biUnivalentArtanh (z ^ m) := by
  rw [mFoldArtanh_eqOn_mFoldPullback hm hz, mFoldPullback_pow hm isSchlicht_biUnivalentArtanh hz]

/-- For `1 ≤ m`, `(mFoldArtanh m, mFoldPullback m biUnivalentArtanhInv)` is a bi-univalent inverse
pair. -/
theorem isBiUnivalentInverse_mFoldArtanh {m : ℕ} (hm : 1 ≤ m) :
    IsBiUnivalentInverse (mFoldArtanh m) (mFoldPullback m biUnivalentArtanhInv) :=
  (isBiUnivalentInverse_mFoldPullback_biUnivalentArtanh hm).congr
    (mFoldArtanh_eqOn_mFoldPullback hm).symm (Set.eqOn_refl _ _)

/-- For `1 ≤ m`, `mFoldArtanh m` belongs to `PaperLib.Complex.IsMFoldBiUnivalent m`. -/
theorem isMFoldBiUnivalent_mFoldArtanh {m : ℕ} (hm : 1 ≤ m) :
    IsMFoldBiUnivalent m (mFoldArtanh m) :=
  (isMFoldBiUnivalent_mFoldPullback_biUnivalentArtanh hm).congr
    (mFoldArtanh_eqOn_mFoldPullback hm).symm

/-- The $m$-fold symmetric Koebe function $k_m(z) = z (1 - z^m)^{-2/m}$. -/
noncomputable def mFoldKoebe (m : ℕ) (z : ℂ) : ℂ :=
  z * (1 - z ^ m) ^ (-(2 / (m : ℂ)))

/-- Definitional formula for `PaperLib.Complex.mFoldKoebe`. -/
theorem mFoldKoebe_def (m : ℕ) :
    mFoldKoebe m = fun z ↦ z * (1 - z ^ m) ^ (-(2 / (m : ℂ))) := by
  funext z; rw [mFoldKoebe]

/-- Pointwise evaluation formula `mFoldKoebe m z = z * (1 - z ^ m) ^ (-(2 / (m : ℂ)))`. -/
@[grind =]
theorem mFoldKoebe_apply (m : ℕ) (z : ℂ) :
    mFoldKoebe m z = z * (1 - z ^ m) ^ (-(2 / (m : ℂ))) := by
  rw [mFoldKoebe]

/-- Power identity `mFoldKoebe m z ^ m = koebeFun (z ^ m)` for `1 ≤ m` and
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem mFoldKoebe_pow {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mFoldKoebe m z ^ m = koebeFun (z ^ m) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1sub_ne : 1 - z ^ m ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (pow_mem_ball_zero_one hm hz))).ne_zero
  rw [mFoldKoebe_apply, koebeFun_apply, mul_pow, _root_.Complex.cpow_def_of_ne_zero h1sub_ne,
    ← _root_.Complex.exp_natCast_mul,
    show (m : ℂ) * (_root_.Complex.log (1 - z ^ m) * -(2 / (m : ℂ))) =
        -(((2 : ℕ) : ℂ) * _root_.Complex.log (1 - z ^ m)) by
      push_cast; field_simp [hm_ne],
    _root_.Complex.exp_neg, _root_.Complex.exp_natCast_mul, _root_.Complex.exp_log h1sub_ne,
    div_eq_mul_inv]

/-- Agreement on `Metric.ball (0 : ℂ) 1` between `mFoldKoebe m` and `mFoldPullback m koebeFun`
for `1 ≤ m`. -/
theorem mFoldKoebe_eqOn_mFoldPullback {m : ℕ} (hm : 1 ≤ m) :
    Set.EqOn (mFoldKoebe m) (mFoldPullback m koebeFun) (Metric.ball 0 1) := by
  have hk_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (mFoldKoebe m) ((1 - z ^ m) ^ (-(2 / (m : ℂ))) +
        z * ((-(2 / (m : ℂ))) * (1 - z ^ m) ^ (-(2 / (m : ℂ)) - 1) *
          (-(m : ℂ) * z ^ (m - 1)))) z := fun z hz ↦ by
    have hslit : 1 - z ^ m ∈ _root_.Complex.slitPlane :=
      one_sub_mem_slitPlane_iff_slitPlaneOne.mpr
        (ball_zero_one_subset_slitPlaneOne (pow_mem_ball_zero_one hm hz))
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ m) (-(m : ℂ) * z ^ (m - 1)) z :=
      ((hasDerivAt_pow m z).const_sub 1).congr_deriv (by ring)
    have hcp := hsub.cpow_const (c := -(2 / (m : ℂ))) hslit
    rw [mFoldKoebe_def]
    exact ((hasDerivAt_id' z).fun_mul hcp).congr_deriv (by ring)
  have hd0 := (hk_deriv 0 (mem_ball_self one_pos)).deriv
  simp only [zero_pow (by omega : m ≠ 0), sub_zero, _root_.Complex.one_cpow, zero_mul,
    add_zero] at hd0
  have hnorm : IsNormalizedAnalytic (mFoldKoebe m) :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hk_deriv z hz).differentiableAt.differentiableWithinAt,
        by simp [mFoldKoebe_apply], hd0⟩
  exact eqOn_mFoldPullback_of_pow_eq hm isSchlicht_koebeFun hnorm.differentiableOn
    hnorm.deriv_zero (fun _ hz ↦ mFoldKoebe_pow hm hz)

/-- For `1 ≤ m`, the $m$-fold symmetric Koebe function belongs to
`PaperLib.Complex.IsMFoldSymmetricSchlicht m`. -/
theorem isMFoldSymmetricSchlicht_mFoldKoebe {m : ℕ} (hm : 1 ≤ m) :
    IsMFoldSymmetricSchlicht m (mFoldKoebe m) :=
  (isMFoldSymmetricSchlicht_mFoldPullback hm isSchlicht_koebeFun).congr
    (mFoldKoebe_eqOn_mFoldPullback hm).symm

/-- **Non-membership of the $m$-fold Koebe function in $\Sigma_m$:** for `1 ≤ m`, `mFoldKoebe m`
does not belong to `PaperLib.Complex.IsMFoldBiUnivalent m`. -/
theorem not_isMFoldBiUnivalent_mFoldKoebe {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsMFoldBiUnivalent m (mFoldKoebe m) := fun h ↦
  not_isBiUnivalent_koebeFun
    ((isMFoldBiUnivalent_iff_of_pow_eq hm isSchlicht_koebeFun
      (isMFoldSymmetricSchlicht_mFoldKoebe hm) (fun _ hz ↦ mFoldKoebe_pow hm hz)).mpr h)

end ExamplesAndKoebe

end PaperLib.Complex
