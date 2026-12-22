module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Poincare.TransverseBoundary
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.InnerProduct

/-!
# Vertical Barotropic–Baroclinic Decomposition and Poincaré–Wirtinger Coercivity

This module develops the vertical barotropic–baroclinic decomposition along a compact vertical
interval $[a, b] \subseteq \mathbb{R}$ equipped with one-dimensional Lebesgue measure, underlying
the Lions–Temam–Wang and Cao–Titi formulation of the oceanic and atmospheric primitive equations.

For profiles valued in real normed, Banach, and Hilbert spaces, we establish the unconditional
pointwise splitting into a depth-independent barotropic mean and a zero-mean baroclinic
fluctuation, the idempotent projection algebra and continuous-linear-map commutation laws, Hilbert
$L^2([a, b]; E)$ orthogonality and Pythagorean energy splitting, the Cao–Titi bilinear
Reynolds-stress decomposition, uniform vertical oscillation and Poincaré–Wirtinger $L^\infty$ and
$L^2$ coercivity bounds for $C^1$ profiles, and explicit barotropic and optimal first baroclinic
cosine-mode witnesses.

## Main declarations

* `TauCeti.PDE.barotropicMean`: vertical set average
  $\overline{f}_{[a, b]} = \fint_{[a, b]} f(z)\,dz$
  of a profile $f : \mathbb{R} \to E$.
* `TauCeti.PDE.baroclinicPart`: vertical baroclinic fluctuation
  $\widetilde{f}_{[a, b]}(z) = f(z) - \overline{f}_{[a, b]}$.
* `TauCeti.PDE.IsBarotropicOn`, `TauCeti.PDE.IsBaroclinicOn`: purely barotropic ($f = \overline{f}$
  on $[a, b]$) and purely baroclinic ($\overline{f}_{[a, b]} = 0$) vertical mode predicates.
* `TauCeti.PDE.barotropicField`, `TauCeti.PDE.baroclinicField`: fiberwise barotropic and baroclinic
  projections on horizontal–vertical fields $u : M \to \mathbb{R} \to E$.
* `TauCeti.PDE.setIntegral_norm_sq_eq_barotropic_add_baroclinic`,
  `TauCeti.PDE.setIntegral_inner_eq_barotropic_add_baroclinic`: Hilbert $L^2([a, b]; E)$
  orthogonality, Pythagorean norm-square splitting, and polarized inner-product decomposition.
* `TauCeti.PDE.barotropicMean_bilinear`, `TauCeti.PDE.baroclinicPart_bilinear`: Cao–Titi bilinear
  Reynolds-stress identities for continuous bilinear maps on real Banach spaces.
* `TauCeti.PDE.norm_sub_sq_le_sub_mul_setIntegral_norm_deriv_sq`,
  `TauCeti.PDE.norm_baroclinicPart_sq_le_setIntegral_norm_deriv_sq`,
  `TauCeti.PDE.setIntegral_norm_baroclinicPart_sq_le_sq_mul_setIntegral_norm_deriv_sq`: vertical
  oscillation, $L^\infty$, and Poincaré–Wirtinger $L^2$ coercivity bounds on $[a, b]$.
* `TauCeti.PDE.baroclinicCosineMode`: smooth first baroclinic cosine mode
  $\psi_1(z) = \cos(\pi(z - a)/(b - a))\,e_0$ with homogeneous Neumann endpoint derivatives and
  optimal Wirtinger ratio $(b - a)^2 / \pi^2$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Set
open scoped ContDiff InnerProductSpace

private lemma volume_Icc_ne_zero {a b : ℝ} (hab : a < b) :
    volume (Icc a b) ≠ 0 := by
  rw [Real.volume_Icc]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

private lemma volume_Icc_ne_top (a b : ℝ) :
    volume (Icc a b) ≠ ⊤ := by
  simp [Real.volume_Icc]

private lemma hasDerivAt_scaled_vertical {a b : ℝ} (z : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.pi * (r - a) / (b - a)) (Real.pi / (b - a)) z := by
  have hsub : HasDerivAt (fun r : ℝ ↦ r - a) 1 z := (hasDerivAt_id z).sub_const a
  simpa [mul_one, mul_div_assoc] using (hsub.const_mul Real.pi).div_const (b - a)

/-! ### Barotropic mean, baroclinic fluctuation, and projection algebra -/

section NormedSpace

variable {M E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Barotropic vertical mean $\overline{f}_{[a, b]} = \fint_{[a, b]} f(z)\,dz$ of a profile
$f : \mathbb{R} \to E$ over the compact interval $[a, b]$ with respect to Lebesgue measure. -/
def barotropicMean (a b : ℝ) (f : ℝ → E) : E :=
  ⨍ z in Icc a b, f z

/-- Definitional unfolding of `barotropicMean`. -/
theorem barotropicMean_def (a b : ℝ) (f : ℝ → E) :
    barotropicMean a b f = ⨍ z in Icc a b, f z := rfl

/-- The barotropic vertical mean of the zero profile vanishes. -/
@[simp]
theorem barotropicMean_zero (a b : ℝ) :
    barotropicMean a b (0 : ℝ → E) = 0 := by
  simp [barotropicMean_def]

/-- Negation commutes with the barotropic vertical mean. -/
@[simp]
theorem barotropicMean_neg (a b : ℝ) (f : ℝ → E) :
    barotropicMean a b (-f) = -barotropicMean a b f :=
  average_neg (volume.restrict (Icc a b)) f

/-- Real scalar homogeneity $\overline{r f}_{[a, b]} = r\,\overline{f}_{[a, b]}$ of the barotropic
mean. -/
theorem barotropicMean_smul (a b : ℝ) (r : ℝ) (f : ℝ → E) :
    barotropicMean a b (r • f) = r • barotropicMean a b f := by
  simpa [barotropicMean_def, Pi.smul_apply] using
    average_const_smul (volume.restrict (Icc a b)) r f

/-- On a Banach space $E$ with $a < b$, the barotropic mean of a constant profile $z \mapsto c$ on
$[a, b]$ equals $c$. -/
theorem barotropicMean_const [CompleteSpace E] {a b : ℝ} (hab : a < b) (c : E) :
    barotropicMean a b (fun _ ↦ c) = c := by
  rw [barotropicMean_def]
  exact setAverage_const (volume_Icc_ne_zero hab) (volume_Icc_ne_top a b) c

/-- For $a \le b$, scaling the barotropic mean on $[a, b]$ by the interval depth $b - a$ recovers
the Bochner set integral $\int_{[a, b]} f(z)\,dz$. -/
theorem sub_smul_barotropicMean {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    (b - a) • barotropicMean a b f = ∫ z in Icc a b, f z := by
  rw [barotropicMean_def, ← Real.volume_real_Icc_of_le hab]
  exact measure_smul_setAverage f (volume_Icc_ne_top a b)

/-- Additivity $\overline{f + g}_{[a, b]} = \overline{f}_{[a, b]} + \overline{g}_{[a, b]}$ of the
barotropic mean for Bochner integrable profiles on $[a, b]$. -/
theorem barotropicMean_add {a b : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b)) :
    barotropicMean a b (f + g) = barotropicMean a b f + barotropicMean a b g := by
  simpa [barotropicMean_def] using setAverage_add hf hg

/-- Subtractivity $\overline{f - g}_{[a, b]} = \overline{f}_{[a, b]} - \overline{g}_{[a, b]}$ of
the barotropic mean for Bochner integrable profiles on $[a, b]$. -/
theorem barotropicMean_sub {a b : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b)) :
    barotropicMean a b (f - g) = barotropicMean a b f - barotropicMean a b g := by
  simpa [barotropicMean_def] using setAverage_sub hf hg

/-- Continuous linear maps between real Banach spaces commute with the barotropic mean on $[a, b]$
for integrable profiles when $a < b$. -/
theorem _root_.ContinuousLinearMap.map_barotropicMean [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) :
    L (barotropicMean a b f) = barotropicMean a b (fun z ↦ L (f z)) := by
  rw [barotropicMean_def, barotropicMean_def, setAverage_eq, setAverage_eq,
    Real.volume_real_Icc_of_le hab.le, L.map_smul, L.integral_comp_comm hf]

/-- Baroclinic vertical fluctuation $\widetilde{f}_{[a, b]}(z) = f(z) - \overline{f}_{[a, b]}$ of a
profile $f : \mathbb{R} \to E$ relative to $[a, b]$. -/
def baroclinicPart (a b : ℝ) (f : ℝ → E) (z : ℝ) : E :=
  f z - barotropicMean a b f

/-- Definitional unfolding of `baroclinicPart`. -/
theorem baroclinicPart_def (a b : ℝ) (f : ℝ → E) :
    baroclinicPart a b f = fun z ↦ f z - barotropicMean a b f := rfl

/-- Pointwise evaluation formula for `baroclinicPart`. -/
@[simp, grind =]
theorem baroclinicPart_apply (a b : ℝ) (f : ℝ → E) (z : ℝ) :
    baroclinicPart a b f z = f z - barotropicMean a b f := rfl

/-- Unconditional pointwise decomposition $f(z) = \overline{f}_{[a, b]} + \widetilde{f}_{[a, b]}(z)$
at every $z \in \mathbb{R}$. -/
theorem barotropicMean_add_baroclinicPart (a b : ℝ) (f : ℝ → E) (z : ℝ) :
    barotropicMean a b f + baroclinicPart a b f z = f z :=
  add_sub_cancel _ _

/-- The baroclinic fluctuation of the zero profile vanishes identically. -/
@[simp]
theorem baroclinicPart_zero (a b : ℝ) :
    baroclinicPart a b (0 : ℝ → E) = 0 := by
  ext z
  simp

/-- Negation commutes with the baroclinic fluctuation operator. -/
@[simp]
theorem baroclinicPart_neg (a b : ℝ) (f : ℝ → E) :
    baroclinicPart a b (-f) = -baroclinicPart a b f := by
  ext z
  simp [sub_eq_add_neg, add_comm]

/-- Real scalar homogeneity $\widetilde{r f}_{[a, b]} = r\,\widetilde{f}_{[a, b]}$ of the baroclinic
fluctuation. -/
theorem baroclinicPart_smul (a b : ℝ) (r : ℝ) (f : ℝ → E) :
    baroclinicPart a b (r • f) = r • baroclinicPart a b f := by
  ext z
  simp [barotropicMean_smul, smul_sub]

/-- On a Banach space $E$ with $a < b$, the baroclinic fluctuation of any constant profile vanishes
identically on $\mathbb{R}$. -/
theorem baroclinicPart_const [CompleteSpace E] {a b : ℝ} (hab : a < b) (c : E) :
    baroclinicPart a b (fun _ ↦ c) = 0 := by
  ext z
  simp [barotropicMean_const hab]

/-- Additivity $\widetilde{f + g}_{[a, b]} = \widetilde{f}_{[a, b]} + \widetilde{g}_{[a, b]}$ of the
baroclinic fluctuation for integrable profiles on $[a, b]$. -/
theorem baroclinicPart_add {a b : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b)) :
    baroclinicPart a b (f + g) = baroclinicPart a b f + baroclinicPart a b g := by
  ext z
  simp only [baroclinicPart_apply, Pi.add_apply, barotropicMean_add hf hg]
  abel

/-- Subtractivity $\widetilde{f - g}_{[a, b]} = \widetilde{f}_{[a, b]} - \widetilde{g}_{[a, b]}$ of
the baroclinic fluctuation for integrable profiles on $[a, b]$. -/
theorem baroclinicPart_sub {a b : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b)) :
    baroclinicPart a b (f - g) = baroclinicPart a b f - baroclinicPart a b g := by
  ext z
  simp only [baroclinicPart_apply, Pi.sub_apply, barotropicMean_sub hf hg]
  abel

/-- Continuous linear maps between real Banach spaces commute pointwise with the baroclinic
fluctuation operator on $[a, b]$ for integrable profiles when $a < b$. -/
theorem _root_.ContinuousLinearMap.comp_baroclinicPart [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) (z : ℝ) :
    L (baroclinicPart a b f z) = baroclinicPart a b (fun ζ ↦ L (f ζ)) z := by
  rw [baroclinicPart_apply, baroclinicPart_apply, L.map_sub, L.map_barotropicMean hab hf]

/-- If $f : \mathbb{R} \to E$ is Bochner integrable on $[a, b]$, then so is its baroclinic
fluctuation $\widetilde{f}_{[a, b]}$. -/
theorem IntegrableOn.baroclinicPart {a b : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) :
    IntegrableOn (baroclinicPart a b f) (Icc a b) :=
  hf.sub (integrableOn_const (volume_Icc_ne_top a b))

/-- On a Banach space $E$ with $a < b$, the baroclinic fluctuation of any profile integrable on
$[a, b]$ has zero integral over $[a, b]$. -/
theorem setIntegral_baroclinicPart_eq_zero [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) :
    ∫ z in Icc a b, baroclinicPart a b f z = 0 := by
  rw [baroclinicPart_def, integral_sub hf (integrableOn_const (volume_Icc_ne_top a b)),
    setIntegral_const, Real.volume_real_Icc_of_le hab.le, sub_smul_barotropicMean hab.le, sub_self]

/-- On a Banach space $E$ with $a < b$, the barotropic mean of $\widetilde{f}_{[a, b]}$ vanishes
for every profile $f$ integrable on $[a, b]$. -/
theorem barotropicMean_baroclinicPart [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) :
    barotropicMean a b (baroclinicPart a b f) = 0 := by
  rw [barotropicMean_def, setAverage_eq, setIntegral_baroclinicPart_eq_zero hab hf, smul_zero]

/-- On a Banach space $E$ with $a < b$, the baroclinic fluctuation operator is idempotent on
profiles integrable on $[a, b]$. -/
theorem baroclinicPart_idem [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) :
    baroclinicPart a b (baroclinicPart a b f) = baroclinicPart a b f := by
  ext z
  rw [baroclinicPart_apply, barotropicMean_baroclinicPart hab hf, sub_zero]

/-- A profile $f : \mathbb{R} \to E$ is purely barotropic on $[a, b]$ if $f(z)$ equals its
barotropic mean $\overline{f}_{[a, b]}$ at every $z \in [a, b]$. -/
def IsBarotropicOn (a b : ℝ) (f : ℝ → E) : Prop :=
  ∀ z ∈ Icc a b, f z = barotropicMean a b f

/-- Definitional unfolding of `IsBarotropicOn`. -/
theorem isBarotropicOn_def (a b : ℝ) (f : ℝ → E) :
    IsBarotropicOn a b f = (∀ z ∈ Icc a b, f z = barotropicMean a b f) := rfl

/-- Characterization of `IsBarotropicOn` by pointwise equality with the barotropic mean on
$[a, b]$. -/
@[simp, grind =]
theorem isBarotropicOn_iff {a b : ℝ} {f : ℝ → E} :
    IsBarotropicOn a b f ↔ ∀ z ∈ Icc a b, f z = barotropicMean a b f := Iff.rfl

/-- A profile $f$ is purely barotropic on $[a, b]$ if and only if its baroclinic fluctuation
vanishes at every point of $[a, b]$. -/
theorem isBarotropicOn_iff_baroclinicPart_eq_zero {a b : ℝ} {f : ℝ → E} :
    IsBarotropicOn a b f ↔ ∀ z ∈ Icc a b, baroclinicPart a b f z = 0 := by
  simp [sub_eq_zero]

/-- On a Banach space $E$ with $a < b$, every constant profile is purely barotropic on $[a, b]$. -/
theorem isBarotropicOn_const [CompleteSpace E] {a b : ℝ} (hab : a < b) (c : E) :
    IsBarotropicOn a b (fun _ ↦ c) := by
  intro z _
  exact (barotropicMean_const hab c).symm

/-- A profile $f : \mathbb{R} \to E$ is purely baroclinic on $[a, b]$ if its barotropic mean
$\overline{f}_{[a, b]}$ vanishes. -/
def IsBaroclinicOn (a b : ℝ) (f : ℝ → E) : Prop :=
  barotropicMean a b f = 0

/-- Definitional unfolding of `IsBaroclinicOn`. -/
theorem isBaroclinicOn_def (a b : ℝ) (f : ℝ → E) :
    IsBaroclinicOn a b f = (barotropicMean a b f = 0) := rfl

/-- Characterization of `IsBaroclinicOn` by vanishing of the barotropic mean on $[a, b]$. -/
@[simp, grind =]
theorem isBaroclinicOn_iff {a b : ℝ} {f : ℝ → E} :
    IsBaroclinicOn a b f ↔ barotropicMean a b f = 0 := Iff.rfl

/-- If $f$ is purely baroclinic on $[a, b]$, then its baroclinic fluctuation coincides with $f$. -/
theorem IsBaroclinicOn.baroclinicPart_eq {a b : ℝ} {f : ℝ → E} (hf : IsBaroclinicOn a b f) :
    baroclinicPart a b f = f := by
  ext z
  rw [baroclinicPart_apply, isBaroclinicOn_iff.mp hf, sub_zero]

/-- On a Banach space $E$ with $a < b$, the baroclinic fluctuation of any profile integrable on
$[a, b]$ is purely baroclinic on $[a, b]$. -/
theorem isBaroclinicOn_baroclinicPart [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) :
    IsBaroclinicOn a b (baroclinicPart a b f) :=
  barotropicMean_baroclinicPart hab hf

/-- When $a < b$, a profile $f$ is purely baroclinic on $[a, b]$ if and only if its Bochner set
integral over $[a, b]$ vanishes. -/
theorem isBaroclinicOn_iff_setIntegral_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → E} :
    IsBaroclinicOn a b f ↔ ∫ z in Icc a b, f z = 0 := by
  have hba : (b - a)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr hab).ne'
  rw [isBaroclinicOn_iff, barotropicMean_def, setAverage_eq, Real.volume_real_Icc_of_le hab.le,
    smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hba, Or.inr⟩

/-- A profile $f : \mathbb{R} \to E$ is purely baroclinic on $[a, b]$ if and only if it is fixed by
`baroclinicPart a b`. -/
theorem isBaroclinicOn_iff_baroclinicPart_eq_self {a b : ℝ} {f : ℝ → E} :
    IsBaroclinicOn a b f ↔ baroclinicPart a b f = f := by
  refine ⟨IsBaroclinicOn.baroclinicPart_eq, fun h ↦ ?_⟩
  have ha := congr_fun h a
  rw [baroclinicPart_apply, sub_eq_self] at ha
  exact ha

/-- Fiberwise barotropic field $\mathcal{P}_{\mathrm{bt}}^{[a, b]} u : M \to E$ of a
horizontal–vertical field $u : M \to \mathbb{R} \to E$. -/
def barotropicField (a b : ℝ) (u : M → ℝ → E) (x : M) : E :=
  barotropicMean a b (u x)

/-- Definitional unfolding of `barotropicField`. -/
theorem barotropicField_def (a b : ℝ) (u : M → ℝ → E) :
    barotropicField a b u = fun x ↦ barotropicMean a b (u x) := rfl

/-- Pointwise evaluation formula for `barotropicField`. -/
@[simp, grind =]
theorem barotropicField_apply (a b : ℝ) (u : M → ℝ → E) (x : M) :
    barotropicField a b u x = barotropicMean a b (u x) := rfl

/-- Fiberwise baroclinic field $\mathcal{P}_{\mathrm{bc}}^{[a, b]} u : M \to \mathbb{R} \to E$ of a
horizontal–vertical field $u : M \to \mathbb{R} \to E$. -/
def baroclinicField (a b : ℝ) (u : M → ℝ → E) (x : M) (z : ℝ) : E :=
  baroclinicPart a b (u x) z

/-- Definitional unfolding of `baroclinicField`. -/
theorem baroclinicField_def (a b : ℝ) (u : M → ℝ → E) :
    baroclinicField a b u = fun x z ↦ baroclinicPart a b (u x) z := rfl

/-- Pointwise evaluation formula for `baroclinicField`. -/
@[simp, grind =]
theorem baroclinicField_apply (a b : ℝ) (u : M → ℝ → E) (x : M) (z : ℝ) :
    baroclinicField a b u x z = baroclinicPart a b (u x) z := rfl

/-- Pointwise horizontal–vertical decomposition
$u(x, z) = (\mathcal{P}_{\mathrm{bt}}^{[a, b]} u)(x) +
(\mathcal{P}_{\mathrm{bc}}^{[a, b]} u)(x, z)$.
-/
theorem barotropicField_add_baroclinicField (a b : ℝ) (u : M → ℝ → E) (x : M) (z : ℝ) :
    barotropicField a b u x + baroclinicField a b u x z = u x z :=
  barotropicMean_add_baroclinicPart a b (u x) z

/-- On a Banach space $E$ with $a < b$, every vertical slice of `baroclinicField a b u` at $x$ with
integrable $u(x, \cdot)$ is purely baroclinic on $[a, b]$. -/
theorem isBaroclinicOn_baroclinicField_slice [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {u : M → ℝ → E} {x : M} (hux : IntegrableOn (u x) (Icc a b)) :
    IsBaroclinicOn a b (baroclinicField a b u x) :=
  isBaroclinicOn_baroclinicPart hab hux

/-- On a Banach space $E$ with $a < b$, the fiberwise barotropic projection annihilates the
fiberwise baroclinic projection on slices integrable over $[a, b]$. -/
theorem barotropicField_baroclinicField [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {u : M → ℝ → E} (hu : ∀ x, IntegrableOn (u x) (Icc a b)) :
    barotropicField a b (baroclinicField a b u) = 0 := by
  ext x
  exact barotropicMean_baroclinicPart hab (hu x)

/-- On a Banach space $E$ with $a < b$, the fiberwise baroclinic projection is idempotent on fields
whose vertical slices are integrable over $[a, b]$. -/
theorem baroclinicField_idem [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {u : M → ℝ → E} (hu : ∀ x, IntegrableOn (u x) (Icc a b)) :
    baroclinicField a b (baroclinicField a b u) = baroclinicField a b u := by
  ext x z
  exact congr_fun (baroclinicPart_idem hab (hu x)) z

end NormedSpace

/-! ### Hilbert orthogonality and Pythagorean energy splitting -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a real Hilbert space $E$ with $a < b$, the baroclinic fluctuation of any profile integrable
on $[a, b]$ is $L^2([a, b]; E)$-orthogonal to every constant vector $c \in E$ on the left. -/
theorem setIntegral_inner_const_baroclinicPart_eq_zero {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) (c : E) :
    ∫ z in Icc a b, ⟪c, baroclinicPart a b f z⟫_ℝ = 0 := by
  rw [integral_inner (IntegrableOn.baroclinicPart hf) c, setIntegral_baroclinicPart_eq_zero hab hf,
    inner_zero_right]

/-- In a real Hilbert space $E$ with $a < b$, the baroclinic fluctuation of any profile integrable
on $[a, b]$ is $L^2([a, b]; E)$-orthogonal to every constant vector $c \in E$ on the right. -/
theorem setIntegral_inner_baroclinicPart_const_eq_zero {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) (c : E) :
    ∫ z in Icc a b, ⟪baroclinicPart a b f z, c⟫_ℝ = 0 := by
  simp_rw [real_inner_comm c]
  exact setIntegral_inner_const_baroclinicPart_eq_zero hab hf c

/-- In a real Hilbert space $E$ with $a < b$, the barotropic mean $\overline{f}_{[a, b]}$ and
baroclinic fluctuation $\widetilde{f}_{[a, b]}$ are orthogonal over $[a, b]$. -/
theorem setIntegral_inner_barotropicMean_baroclinicPart_eq_zero {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) :
    ∫ z in Icc a b, ⟪barotropicMean a b f, baroclinicPart a b f z⟫_ℝ = 0 :=
  setIntegral_inner_const_baroclinicPart_eq_zero hab hf (barotropicMean a b f)

omit [CompleteSpace E] in
/-- If $f \in L^2([a, b]; E)$, then its baroclinic fluctuation $\widetilde{f}_{[a, b]}$ also lies
in $L^2([a, b]; E)$. -/
theorem MemLp.baroclinicPart {a b : ℝ} {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    MemLp (baroclinicPart a b f) 2 (volume.restrict (Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr (volume_Icc_ne_top a b)
  exact hf.sub (memLp_const (barotropicMean a b f))

/-- Pythagorean vertical energy decomposition in $L^2([a, b]; E)$ for $a < b$:
$\int_{[a, b]} \|f(z)\|^2\,dz = (b - a)\|\overline{f}_{[a, b]}\|^2 +
\int_{[a, b]} \|\widetilde{f}_{[a, b]}(z)\|^2\,dz$. -/
theorem setIntegral_norm_sq_eq_barotropic_add_baroclinic {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    ∫ z in Icc a b, ‖f z‖ ^ 2 =
      (b - a) * ‖barotropicMean a b f‖ ^ 2 + ∫ z in Icc a b, ‖baroclinicPart a b f z‖ ^ 2 := by
  have hfin : volume (Icc a b) ≠ ⊤ := volume_Icc_ne_top a b
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := isFiniteMeasure_restrict.mpr hfin
  have hfi : IntegrableOn f (Icc a b) := hf.integrable one_le_two
  have hf2 : IntegrableOn (fun z ↦ ‖f z - 0‖ ^ 2) (Icc a b) :=
    (hf.integrable_norm_pow two_ne_zero).congr (Filter.Eventually.of_forall fun z ↦ by simp)
  have horth := TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add hfin
    hfi hf2
  simp only [sub_zero, Real.volume_real_Icc_of_le hab.le] at horth
  rw [horth, add_comm]
  rfl

/-- Barotropic $L^2$ contractivity: $(b - a)\|\overline{f}_{[a, b]}\|^2 \le \int_{[a, b]} \|f\|^2$
for $f \in L^2([a, b]; E)$ and $a < b$. -/
theorem mul_norm_barotropicMean_sq_le_setIntegral {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    (b - a) * ‖barotropicMean a b f‖ ^ 2 ≤ ∫ z in Icc a b, ‖f z‖ ^ 2 := by
  rw [setIntegral_norm_sq_eq_barotropic_add_baroclinic hab hf]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Baroclinic $L^2$ contractivity:
$\int_{[a, b]} \|\widetilde{f}_{[a, b]}\|^2 \le \int_{[a, b]} \|f\|^2$ for $f \in L^2([a, b]; E)$
and $a < b$. -/
theorem setIntegral_norm_baroclinicPart_sq_le {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    ∫ z in Icc a b, ‖baroclinicPart a b f z‖ ^ 2 ≤ ∫ z in Icc a b, ‖f z‖ ^ 2 := by
  rw [setIntegral_norm_sq_eq_barotropic_add_baroclinic hab hf]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg _))

/-- Polarized inner-product splitting in $L^2([a, b]; E)$ for $a < b$:
$\int_{[a, b]} \langle f, g \rangle = (b - a)\langle \overline{f}_{[a, b]}, \overline{g}_{[a, b]}
\rangle + \int_{[a, b]} \langle \widetilde{f}_{[a, b]}, \widetilde{g}_{[a, b]} \rangle$. -/
theorem setIntegral_inner_eq_barotropic_add_baroclinic {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    ∫ z in Icc a b, ⟪f z, g z⟫_ℝ =
      (b - a) * ⟪barotropicMean a b f, barotropicMean a b g⟫_ℝ +
        ∫ z in Icc a b, ⟪baroclinicPart a b f z, baroclinicPart a b g z⟫_ℝ := by
  have hfin : volume (Icc a b) ≠ ⊤ := volume_Icc_ne_top a b
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := isFiniteMeasure_restrict.mpr hfin
  have hfi : IntegrableOn f (Icc a b) := hf.integrable one_le_two
  have hgi : IntegrableOn g (Icc a b) := hg.integrable one_le_two
  have hf_bc : MemLp (baroclinicPart a b f) 2 (volume.restrict (Icc a b)) :=
    MemLp.baroclinicPart hf
  have hg_bc : MemLp (baroclinicPart a b g) 2 (volume.restrict (Icc a b)) :=
    MemLp.baroclinicPart hg
  have hpt : ∀ z, ⟪f z, g z⟫_ℝ =
      (⟪barotropicMean a b f, barotropicMean a b g⟫_ℝ +
        ⟪barotropicMean a b f, baroclinicPart a b g z⟫_ℝ) +
      (⟪baroclinicPart a b f z, barotropicMean a b g⟫_ℝ +
        ⟪baroclinicPart a b f z, baroclinicPart a b g z⟫_ℝ) := fun z ↦ by
    rw [← barotropicMean_add_baroclinicPart a b f z, ← barotropicMean_add_baroclinicPart a b g z,
      inner_add_left, inner_add_right, inner_add_right]
  have hi1 : IntegrableOn (fun _ : ℝ ↦ ⟪barotropicMean a b f, barotropicMean a b g⟫_ℝ) (Icc a b) :=
    integrableOn_const hfin
  have hi2 : IntegrableOn (fun z ↦ ⟪barotropicMean a b f, baroclinicPart a b g z⟫_ℝ) (Icc a b) :=
    (memLp_const (barotropicMean a b f)).integrable_inner hg_bc
  have hi3 : IntegrableOn (fun z ↦ ⟪baroclinicPart a b f z, barotropicMean a b g⟫_ℝ) (Icc a b) :=
    hf_bc.integrable_inner (memLp_const (barotropicMean a b g))
  have hi4 : IntegrableOn (fun z ↦ ⟪baroclinicPart a b f z, baroclinicPart a b g z⟫_ℝ) (Icc a b) :=
    hf_bc.integrable_inner hg_bc
  have hi12 : IntegrableOn (fun z ↦ ⟪barotropicMean a b f, barotropicMean a b g⟫_ℝ +
      ⟪barotropicMean a b f, baroclinicPart a b g z⟫_ℝ) (Icc a b) := hi1.add hi2
  have hi34 : IntegrableOn (fun z ↦ ⟪baroclinicPart a b f z, barotropicMean a b g⟫_ℝ +
      ⟪baroclinicPart a b f z, baroclinicPart a b g z⟫_ℝ) (Icc a b) := hi3.add hi4
  simp_rw [hpt]
  rw [integral_add hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4,
    setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul,
    setIntegral_inner_const_baroclinicPart_eq_zero hab hgi,
    setIntegral_inner_baroclinicPart_const_eq_zero hab hfi, add_zero, zero_add]

end Hilbert

/-! ### Cao–Titi bilinear Reynolds-stress decomposition -/

section Bilinear

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma bilinear_pointwise_decomp (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (a b : ℝ)
    (f : ℝ → E₁) (g : ℝ → E₂) (z : ℝ) :
    B (f z) (g z) =
      (B (barotropicMean a b f) (barotropicMean a b g) +
        B (barotropicMean a b f) (baroclinicPart a b g z) +
        B (baroclinicPart a b f z) (barotropicMean a b g)) +
      B (baroclinicPart a b f z) (baroclinicPart a b g z) := by
  conv_lhs =>
    rw [← barotropicMean_add_baroclinicPart a b f z, ← barotropicMean_add_baroclinicPart a b g z]
  simp only [map_add, add_apply]
  abel

/-- If $f : \mathbb{R} \to E_1$, $g : \mathbb{R} \to E_2$, and $z \mapsto B(f(z))(g(z))$ are
Bochner integrable on $[a, b]$ for a continuous bilinear map $B$, then the baroclinic Reynolds
product $z \mapsto B(\widetilde{f}_{[a, b]}(z))(\widetilde{g}_{[a, b]}(z))$ is integrable on
$[a, b]$. -/
theorem integrableOn_bilinear_baroclinicPart (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {a b : ℝ}
    {f : ℝ → E₁} {g : ℝ → E₂} (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hfg : IntegrableOn (fun z ↦ B (f z) (g z)) (Icc a b)) :
    IntegrableOn (fun z ↦ B (baroclinicPart a b f z) (baroclinicPart a b g z)) (Icc a b) := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ B (barotropicMean a b f) (barotropicMean a b g)) (Icc a b) :=
    integrableOn_const (volume_Icc_ne_top a b)
  have h2 : IntegrableOn (fun z ↦ B (barotropicMean a b f) (baroclinicPart a b g z)) (Icc a b) :=
    (B (barotropicMean a b f)).integrable_comp (IntegrableOn.baroclinicPart hg)
  have h3 : IntegrableOn (fun z ↦ B (baroclinicPart a b f z) (barotropicMean a b g)) (Icc a b) :=
    (B.flip (barotropicMean a b g)).integrable_comp (IntegrableOn.baroclinicPart hf)
  have hsub := hfg.sub ((h1.add h2).add h3)
  refine hsub.congr_fun (fun z _ ↦ ?_) measurableSet_Icc
  simp only [Pi.sub_apply, Pi.add_apply, bilinear_pointwise_decomp B a b f g z,
    add_sub_cancel_left]

variable [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace F]

/-- Cao–Titi barotropic Reynolds-stress identity: for $a < b$ and a continuous bilinear map $B$ on
real Banach spaces, $\overline{B(f, g)}_{[a, b]} = B(\overline{f}_{[a, b]})(\overline{g}_{[a, b]}) +
\overline{B(\widetilde{f}_{[a, b]}, \widetilde{g}_{[a, b]})}_{[a, b]}$. -/
theorem barotropicMean_bilinear (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {a b : ℝ} (hab : a < b)
    {f : ℝ → E₁} {g : ℝ → E₂} (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hfg : IntegrableOn (fun z ↦ B (f z) (g z)) (Icc a b)) :
    barotropicMean a b (fun z ↦ B (f z) (g z)) =
      B (barotropicMean a b f) (barotropicMean a b g) +
        barotropicMean a b (fun z ↦ B (baroclinicPart a b f z) (baroclinicPart a b g z)) := by
  have h1 : IntegrableOn (fun _ : ℝ ↦ B (barotropicMean a b f) (barotropicMean a b g)) (Icc a b) :=
    integrableOn_const (volume_Icc_ne_top a b)
  have h2 : IntegrableOn (fun z ↦ B (barotropicMean a b f) (baroclinicPart a b g z)) (Icc a b) :=
    (B (barotropicMean a b f)).integrable_comp (IntegrableOn.baroclinicPart hg)
  have h3 : IntegrableOn (fun z ↦ B (baroclinicPart a b f z) (barotropicMean a b g)) (Icc a b) :=
    (B.flip (barotropicMean a b g)).integrable_comp (IntegrableOn.baroclinicPart hf)
  have h4 := integrableOn_bilinear_baroclinicPart B hf hg hfg
  have hexp : (fun z ↦ B (f z) (g z)) =
      ((fun _ ↦ B (barotropicMean a b f) (barotropicMean a b g)) +
        fun z ↦ B (barotropicMean a b f) (baroclinicPart a b g z)) +
        (fun z ↦ B (baroclinicPart a b f z) (barotropicMean a b g)) +
      fun z ↦ B (baroclinicPart a b f z) (baroclinicPart a b g z) := by
    ext z
    exact bilinear_pointwise_decomp B a b f g z
  have hm2 :
      barotropicMean a b (fun z ↦ B (barotropicMean a b f) (baroclinicPart a b g z)) = 0 := by
    rw [← (B (barotropicMean a b f)).map_barotropicMean hab
      (IntegrableOn.baroclinicPart hg),
      barotropicMean_baroclinicPart hab hg, map_zero]
  have hm3 :
      barotropicMean a b (fun z ↦ B (baroclinicPart a b f z) (barotropicMean a b g)) = 0 := by
    change barotropicMean a b
      (fun z ↦ B.flip (barotropicMean a b g) (baroclinicPart a b f z)) = 0
    rw [← (B.flip (barotropicMean a b g)).map_barotropicMean hab
      (IntegrableOn.baroclinicPart hf),
      barotropicMean_baroclinicPart hab hf, map_zero]
  rw [hexp, barotropicMean_add ((h1.add h2).add h3) h4, barotropicMean_add (h1.add h2) h3,
    barotropicMean_add h1 h2, barotropicMean_const hab, hm2, hm3, add_zero, add_zero]

/-- Cao–Titi baroclinic bilinear fluctuation formula: for $a < b$ and a continuous bilinear map $B$
on real Banach spaces, $\widetilde{B(f, g)}_{[a, b]}(z)$ expands into the two barotropic–baroclinic
cross-interactions plus the zero-mean fluctuation of $B(\widetilde{f}_{[a, b]},
\widetilde{g}_{[a, b]})$. -/
theorem baroclinicPart_bilinear (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {a b : ℝ} (hab : a < b)
    {f : ℝ → E₁} {g : ℝ → E₂} (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hfg : IntegrableOn (fun z ↦ B (f z) (g z)) (Icc a b)) (z : ℝ) :
    baroclinicPart a b (fun ζ ↦ B (f ζ) (g ζ)) z =
      B (barotropicMean a b f) (baroclinicPart a b g z) +
        B (baroclinicPart a b f z) (barotropicMean a b g) +
        B (baroclinicPart a b f z) (baroclinicPart a b g z) -
        barotropicMean a b (fun ζ ↦ B (baroclinicPart a b f ζ) (baroclinicPart a b g ζ)) := by
  rw [baroclinicPart_apply, bilinear_pointwise_decomp B a b f g z,
    barotropicMean_bilinear B hab hf hg hfg]
  abel

end Bilinear

/-! ### Vertical oscillation, $L^\infty$, and Poincaré–Wirtinger coercivity -/

section PoincareWirtinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform vertical oscillation bound on $[a, b]$: for $a < b$ and $f \in C^1([a, b]; E)$,
$\|f(z) - f(\zeta)\|^2 \le (b - a)\int_{[a, b]} \|f'(r)\|^2\,dr$ for all $z, \zeta \in [a, b]$. -/
theorem norm_sub_sq_le_sub_mul_setIntegral_norm_deriv_sq {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b)) {z ζ : ℝ}
    (hz : z ∈ Icc a b) (hζ : ζ ∈ Icc a b) :
    ‖f z - f ζ‖ ^ 2 ≤ (b - a) * ∫ r in Icc a b, ‖deriv f r‖ ^ 2 := by
  have hd := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have heq : derivWithin f (Icc a b) =ᵐ[volume.restrict (Icc a b)] deriv f := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  have hi : IntegrableOn (fun r ↦ ‖deriv f r‖ ^ 2) (Icc a b) :=
    (hd.norm.pow 2).integrableOn_Icc.congr (by
      filter_upwards [heq] with r hr
      exact congrArg (fun x : E ↦ ‖x‖ ^ 2) hr)
  wlog hle : ζ ≤ z generalizing z ζ
  · rw [norm_sub_rev]
    exact this hζ hz (le_of_not_ge hle)
  have hsub : Icc ζ b ⊆ Icc a b := Icc_subset_Icc_left hζ.1
  calc ‖f z - f ζ‖ ^ 2
      ≤ (b - ζ) * ∫ r in Icc ζ b, ‖deriv f r‖ ^ 2 :=
        TauCeti.norm_sub_sq_le_integral_norm_deriv_sq (hf.mono hsub) hζ.2 ⟨hle, hz.2⟩
    _ ≤ (b - a) * ∫ r in Icc a b, ‖deriv f r‖ ^ 2 :=
        mul_le_mul (sub_le_sub_left hζ.1 b)
          (setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            hsub.eventuallySubset)
          (integral_nonneg fun _ ↦ sq_nonneg _) (sub_nonneg.mpr hab.le)

/-- Pointwise vertical $L^\infty$ Poincaré–Wirtinger bound on a real Banach space $E$: for $a < b$,
$f \in C^1([a, b]; E)$, and $z \in [a, b]$,
$\|\widetilde{f}_{[a, b]}(z)\|^2 \le (b - a)\int_{[a, b]} \|f'(r)\|^2\,dr$. -/
theorem norm_baroclinicPart_sq_le_setIntegral_norm_deriv_sq [CompleteSpace E] {a b : ℝ}
    (hab : a < b) {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b)) {z : ℝ} (hz : z ∈ Icc a b) :
    ‖baroclinicPart a b f z‖ ^ 2 ≤ (b - a) * ∫ r in Icc a b, ‖deriv f r‖ ^ 2 := by
  have hvol0 : volume (Icc a b) ≠ 0 := volume_Icc_ne_zero hab
  have hvol_top : volume (Icc a b) ≠ ⊤ := volume_Icc_ne_top a b
  have hf_cont : ContinuousOn f (Icc a b) := hf.continuousOn
  have hf_int : IntegrableOn f (Icc a b) := hf_cont.integrableOn_Icc
  have hdiff_cont : ContinuousOn (fun ζ ↦ f z - f ζ) (Icc a b) :=
    continuousOn_const.sub hf_cont
  have hdiff_sq_int : IntegrableOn (fun ζ ↦ ‖f z - f ζ‖ ^ 2) (Icc a b) :=
    (hdiff_cont.norm.pow 2).integrableOn_Icc
  have heq : baroclinicPart a b f z = ⨍ ζ in Icc a b, (f z - f ζ) := by
    rw [baroclinicPart_apply, barotropicMean_def,
      setAverage_fun_sub (integrableOn_const hvol_top) hf_int,
      setAverage_const hvol0 hvol_top]
  have hvpos : 0 ≤ (volume.real (Icc a b))⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hnorm_le : ‖⨍ ζ in Icc a b, (f z - f ζ)‖ ≤ ⨍ ζ in Icc a b, ‖f z - f ζ‖ := by
    rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_of_nonneg hvpos]
    exact smul_le_smul_of_nonneg_left (norm_integral_le_integral_norm _) hvpos
  calc ‖baroclinicPart a b f z‖ ^ 2
      = ‖⨍ ζ in Icc a b, (f z - f ζ)‖ ^ 2 := by rw [heq]
    _ ≤ (⨍ ζ in Icc a b, ‖f z - f ζ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ ⨍ ζ in Icc a b, ‖f z - f ζ‖ ^ 2 :=
        TauCeti.sq_setAverage_norm_le_setAverage_norm_sq hdiff_sq_int
    _ ≤ ⨍ _ζ in Icc a b, ((b - a) * ∫ r in Icc a b, ‖deriv f r‖ ^ 2) := by
        rw [setAverage_eq, setAverage_eq]
        exact smul_le_smul_of_nonneg_left
          (setIntegral_mono_on hdiff_sq_int (integrableOn_const hvol_top) measurableSet_Icc
            fun ζ hζ ↦ norm_sub_sq_le_sub_mul_setIntegral_norm_deriv_sq hab hf hz hζ)
          hvpos
    _ = (b - a) * ∫ r in Icc a b, ‖deriv f r‖ ^ 2 :=
        setAverage_const hvol0 hvol_top _

/-- Vertical $L^2$ Poincaré–Wirtinger coercivity on a real Banach space $E$: for $a < b$ and
$f \in C^1([a, b]; E)$,
$\int_{[a, b]} \|\widetilde{f}_{[a, b]}(z)\|^2\,dz \le (b - a)^2 \int_{[a, b]} \|f'(r)\|^2\,dr$. -/
theorem setIntegral_norm_baroclinicPart_sq_le_sq_mul_setIntegral_norm_deriv_sq [CompleteSpace E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∫ z in Icc a b, ‖baroclinicPart a b f z‖ ^ 2 ≤
      (b - a) ^ 2 * ∫ r in Icc a b, ‖deriv f r‖ ^ 2 := by
  have hbc_sq_int : IntegrableOn (fun z ↦ ‖baroclinicPart a b f z‖ ^ 2) (Icc a b) :=
    ((hf.continuousOn.sub continuousOn_const).norm.pow 2).integrableOn_Icc
  calc ∫ z in Icc a b, ‖baroclinicPart a b f z‖ ^ 2
      ≤ ∫ _z in Icc a b, ((b - a) * ∫ r in Icc a b, ‖deriv f r‖ ^ 2) :=
        setIntegral_mono_on hbc_sq_int (integrableOn_const (volume_Icc_ne_top a b))
          measurableSet_Icc fun z hz ↦
            norm_baroclinicPart_sq_le_setIntegral_norm_deriv_sq hab hf hz
    _ = (b - a) ^ 2 * ∫ r in Icc a b, ‖deriv f r‖ ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
        ring

end PoincareWirtinger

/-! ### First baroclinic cosine mode and non-vacuity separation witnesses -/

section CosineWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First baroclinic vertical cosine eigenmode
$\psi_1(z) = \cos\bigl(\frac{\pi(z - a)}{b - a}\bigr)\,e_0$ along $[a, b]$ with amplitude
$e_0 \in E$. -/
def baroclinicCosineMode (a b : ℝ) (e₀ : E) (z : ℝ) : E :=
  Real.cos (Real.pi * (z - a) / (b - a)) • e₀

/-- Definitional unfolding of `baroclinicCosineMode`. -/
theorem baroclinicCosineMode_def (a b : ℝ) (e₀ : E) :
    baroclinicCosineMode a b e₀ = fun z ↦ Real.cos (Real.pi * (z - a) / (b - a)) • e₀ := rfl

/-- Pointwise evaluation formula for `baroclinicCosineMode`. -/
@[simp, grind =]
theorem baroclinicCosineMode_apply (a b : ℝ) (e₀ : E) (z : ℝ) :
    baroclinicCosineMode a b e₀ z = Real.cos (Real.pi * (z - a) / (b - a)) • e₀ := rfl

/-- The first baroclinic cosine mode is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_baroclinicCosineMode (a b : ℝ) (e₀ : E) :
    ContDiff ℝ ∞ (baroclinicCosineMode a b e₀) := by
  rw [baroclinicCosineMode_def]
  exact (Real.contDiff_cos.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _)).smul contDiff_const

private lemma hasDerivAt_baroclinicCosineMode {a b : ℝ} (e₀ : E) (z : ℝ) :
    HasDerivAt (baroclinicCosineMode a b e₀)
      ((-Real.sin (Real.pi * (z - a) / (b - a)) * (Real.pi / (b - a))) • e₀) z := by
  rw [baroclinicCosineMode_def]
  exact ((Real.hasDerivAt_cos _).comp z (hasDerivAt_scaled_vertical z)).smul_const e₀

private lemma deriv_baroclinicCosineMode_eq {a b : ℝ} (e₀ : E) (z : ℝ) :
    deriv (baroclinicCosineMode a b e₀) z =
      (-Real.sin (Real.pi * (z - a) / (b - a)) * (Real.pi / (b - a))) • e₀ :=
  (hasDerivAt_baroclinicCosineMode e₀ z).deriv

/-- Homogeneous Neumann bottom boundary condition $\psi_1'(a) = 0$ for the first baroclinic cosine
mode. -/
theorem deriv_baroclinicCosineMode_left (a b : ℝ) (e₀ : E) :
    deriv (baroclinicCosineMode a b e₀) a = 0 := by
  rw [deriv_baroclinicCosineMode_eq]
  simp

/-- Homogeneous Neumann top boundary condition $\psi_1'(b) = 0$ for the first baroclinic cosine mode
when $a < b$. -/
theorem deriv_baroclinicCosineMode_right {a b : ℝ} (hab : a < b) (e₀ : E) :
    deriv (baroclinicCosineMode a b e₀) b = 0 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [deriv_baroclinicCosineMode_eq, mul_div_cancel_right₀ Real.pi hba, Real.sin_pi]
  simp

private lemma setIntegral_cos_scaled_eq_zero {a b : ℝ} (hab : a < b) :
    ∫ z in Icc a b, Real.cos (Real.pi * (z - a) / (b - a)) = 0 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  let F : ℝ → ℝ := fun z ↦ (b - a) / Real.pi * Real.sin (Real.pi * (z - a) / (b - a))
  have hderiv : ∀ z ∈ uIcc a b,
      HasDerivAt F (Real.cos (Real.pi * (z - a) / (b - a))) z := by
    intro z _
    refine (((hasDerivAt_scaled_vertical z).sin).const_mul ((b - a) / Real.pi)).congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun x ↦ Real.cos (Real.pi * (x - a) / (b - a))) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have harg : Real.pi * (b - a) / (b - a) = Real.pi := mul_div_cancel_right₀ Real.pi hba
  simp [F, harg]

private lemma setIntegral_cos_sq_scaled {a b : ℝ} (hab : a < b) :
    ∫ z in Icc a b, Real.cos (Real.pi * (z - a) / (b - a)) ^ 2 = (b - a) / 2 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  let F : ℝ → ℝ := fun z ↦
    z / 2 + (b - a) / (4 * Real.pi) * Real.sin (2 * (Real.pi * (z - a) / (b - a)))
  have hderiv : ∀ z ∈ uIcc a b,
      HasDerivAt F (Real.cos (Real.pi * (z - a) / (b - a)) ^ 2) z := by
    intro z _
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * (Real.pi * (r - a) / (b - a)))
        (2 * Real.pi / (b - a)) z := by
      simpa [mul_div_assoc] using (hasDerivAt_scaled_vertical z).const_mul 2
    have hid : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
    refine (hid.add ((hlin.sin).const_mul ((b - a) / (4 * Real.pi)))).congr_deriv ?_
    rw [Real.cos_sq]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x ↦ Real.cos (Real.pi * (x - a) / (b - a)) ^ 2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have harg : 2 * (Real.pi * (b - a) / (b - a)) = 2 * Real.pi := by
    rw [mul_div_cancel_right₀ Real.pi hba]
  simp only [F, sub_self, mul_zero, zero_div, Real.sin_zero, harg, Real.sin_two_pi, add_zero]
  ring

private lemma setIntegral_sin_sq_scaled {a b : ℝ} (hab : a < b) :
    ∫ z in Icc a b, Real.sin (Real.pi * (z - a) / (b - a)) ^ 2 = (b - a) / 2 := by
  have hcos : IntegrableOn (fun z ↦ Real.cos (Real.pi * (z - a) / (b - a)) ^ 2) (Icc a b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  simp_rw [Real.sin_sq]
  rw [integral_sub (integrableOn_const (volume_Icc_ne_top a b)) hcos, setIntegral_const,
    Real.volume_real_Icc_of_le hab.le, smul_eq_mul, mul_one, setIntegral_cos_sq_scaled hab]
  ring

/-- On a Banach space $E$ with $a < b$, the first baroclinic cosine mode is purely baroclinic on
$[a, b]$. -/
theorem isBaroclinicOn_baroclinicCosineMode [CompleteSpace E] {a b : ℝ} (hab : a < b) (e₀ : E) :
    IsBaroclinicOn a b (baroclinicCosineMode a b e₀) := by
  rw [isBaroclinicOn_iff_setIntegral_eq_zero hab]
  simp_rw [baroclinicCosineMode_apply]
  rw [integral_smul_const, setIntegral_cos_scaled_eq_zero hab, zero_smul]

/-- On a Banach space $E$ with $a < b$, the first baroclinic cosine mode with nonzero amplitude
$e_0 \ne 0$ is not purely barotropic on $[a, b]$. -/
theorem not_isBarotropicOn_baroclinicCosineMode [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {e₀ : E} (he₀ : e₀ ≠ 0) :
    ¬ IsBarotropicOn a b (baroclinicCosineMode a b e₀) := by
  intro hbt
  have ha := hbt a ⟨le_rfl, hab.le⟩
  rw [isBaroclinicOn_iff.mp (isBaroclinicOn_baroclinicCosineMode hab e₀)] at ha
  simp only [baroclinicCosineMode_apply, sub_self, mul_zero, zero_div, Real.cos_zero,
    one_smul] at ha
  exact he₀ ha

/-- Exact $L^2([a, b]; E)$ norm-square identity for the first baroclinic cosine mode when $a < b$:
$\int_{[a, b]} \|\psi_1(z)\|^2\,dz = \frac{b - a}{2}\|e_0\|^2$. -/
theorem setIntegral_norm_baroclinicCosineMode_sq {a b : ℝ} (hab : a < b) (e₀ : E) :
    ∫ z in Icc a b, ‖baroclinicCosineMode a b e₀ z‖ ^ 2 = (b - a) / 2 * ‖e₀‖ ^ 2 := by
  have hpt : ∀ z, ‖baroclinicCosineMode a b e₀ z‖ ^ 2 =
      Real.cos (Real.pi * (z - a) / (b - a)) ^ 2 * ‖e₀‖ ^ 2 := fun z ↦ by
    rw [baroclinicCosineMode_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [hpt]
  rw [integral_mul_const, setIntegral_cos_sq_scaled hab]

/-- Exact vertical Dirichlet energy identity for the first baroclinic cosine mode when $a < b$:
$\int_{[a, b]} \|\psi_1'(z)\|^2\,dz = \frac{\pi^2}{2(b - a)}\|e_0\|^2$. -/
theorem setIntegral_norm_deriv_baroclinicCosineMode_sq {a b : ℝ} (hab : a < b) (e₀ : E) :
    ∫ z in Icc a b, ‖deriv (baroclinicCosineMode a b e₀) z‖ ^ 2 =
      Real.pi ^ 2 / (2 * (b - a)) * ‖e₀‖ ^ 2 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hpt : ∀ z, ‖deriv (baroclinicCosineMode a b e₀) z‖ ^ 2 =
      Real.sin (Real.pi * (z - a) / (b - a)) ^ 2 * ((Real.pi / (b - a)) ^ 2 * ‖e₀‖ ^ 2) :=
    fun z ↦ by
      rw [deriv_baroclinicCosineMode_eq, norm_smul, mul_pow, Real.norm_eq_abs, abs_mul, mul_pow,
        abs_neg, sq_abs, sq_abs, mul_assoc]
  simp_rw [hpt]
  rw [integral_mul_const, setIntegral_sin_sq_scaled hab]
  field_simp

/-- Exact optimal Wirtinger eigenvalue identity for the first baroclinic cosine mode when $a < b$:
$\int_{[a, b]} \|\psi_1(z)\|^2\,dz = \frac{(b - a)^2}{\pi^2} \int_{[a, b]} \|\psi_1'(z)\|^2\,dz$. -/
theorem setIntegral_norm_baroclinicCosineMode_sq_eq_wirtinger {a b : ℝ} (hab : a < b) (e₀ : E) :
    ∫ z in Icc a b, ‖baroclinicCosineMode a b e₀ z‖ ^ 2 =
      (b - a) ^ 2 / Real.pi ^ 2 * ∫ z in Icc a b, ‖deriv (baroclinicCosineMode a b e₀) z‖ ^ 2 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [setIntegral_norm_baroclinicCosineMode_sq hab,
    setIntegral_norm_deriv_baroclinicCosineMode_sq hab]
  field_simp

/-- On any nontrivial real Banach space $E$ with $a < b$, there exists a profile that is purely
barotropic on $[a, b]$ and not purely baroclinic on $[a, b]$. -/
theorem exists_isBarotropicOn_and_not_isBaroclinicOn [CompleteSpace E] [Nontrivial E]
    {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → E, IsBarotropicOn a b f ∧ ¬ IsBaroclinicOn a b f := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ e₀, isBarotropicOn_const hab e₀, ?_⟩
  rw [isBaroclinicOn_iff, barotropicMean_const hab]
  exact he₀

/-- On any nontrivial real Banach space $E$ with $a < b$, there exists a smooth profile that is
purely baroclinic on $[a, b]$ and not purely barotropic on $[a, b]$. -/
theorem exists_isBaroclinicOn_and_not_isBarotropicOn [CompleteSpace E] [Nontrivial E]
    {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ IsBaroclinicOn a b f ∧ ¬ IsBarotropicOn a b f := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  exact ⟨baroclinicCosineMode a b e₀, contDiff_baroclinicCosineMode a b e₀,
    isBaroclinicOn_baroclinicCosineMode hab e₀, not_isBarotropicOn_baroclinicCosineMode hab he₀⟩

end CosineWitness

end TauCeti.PDE
