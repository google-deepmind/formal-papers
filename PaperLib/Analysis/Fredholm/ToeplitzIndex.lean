module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import TauCeti.Analysis.Complex.ContinuousLog.AddCircle

import TauCeti.Analysis.Fourier.Hardy.Coburn
import TauCeti.Analysis.Fourier.Hardy.Compact
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Compact
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Gohberg--Krein Continuous-Symbol Toeplitz Index and Spectral Theorem

On the boundary Hardy Hilbert space `TauCeti.HardySpace` ($H^2(\mathbb{T}) \subseteq
L^2(\mathbb{T})$) of the unit circle `UnitAddCircle` ($\mathbb{T} = \mathbb{R}/\mathbb{Z}$), each
continuous symbol $a \in C(\mathbb{T}, \mathbb{C})$ induces a bounded Toeplitz operator
`TauCeti.continuousToeplitz a` by compressing multiplication by `a` to $H^2(\mathbb{T})$.

This module develops the continuous-symbol Toeplitz symbol calculus in the Calkin algebra and
establishes the Gohberg--Krein index and spectral theorems:

1. **Continuous-symbol Toeplitz map and circle winding number**
   (`TauCeti.continuousToeplitz`, `TauCeti.circleWindingNumber`):
   isometricity `‖continuousToeplitz a‖ = ‖a‖`, involution `(continuousToeplitz a)† =
   continuousToeplitz (star a)`, logarithmic factorization $a(t) = e_d(t) \exp(L(t))$, and
   algebraic and local-constancy laws for `circleWindingNumber` under products, inversion,
   conjugation, Fourier monomials, exponentials, and uniform perturbations bounded by
   $\inf_{t \in \mathbb{T}} |a(t)|$.
2. **Calkin symbol isometric unital `⋆`-homomorphism**
   (`TauCeti.toeplitzCalkinStarAlgHom`):
   compactness of continuous-symbol Toeplitz semicommutators, absence of nonzero compact Toeplitz
   operators (`TauCeti.isCompactOperator_toeplitz_iff`,
   `TauCeti.isCompactOperator_continuousToeplitz_iff`), injectivity and `C⋆`-isometricity of
   `toeplitzCalkinStarAlgHom : C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] CalkinAlgebra ℂ HardySpace`, and
   equality of essential, Calkin, supremum, and operator norms
   `(continuousToeplitz a).essentialNorm = ‖a‖ = ‖continuousToeplitz a‖`.
3. **Gohberg--Krein continuous-symbol Toeplitz Fredholm, index, and spectral theorem**
   (`TauCeti.isFredholm_continuousToeplitz_iff`, `TauCeti.essentialSpectrum_continuousToeplitz`,
   `TauCeti.index_continuousToeplitz`, `TauCeti.isUnit_continuousToeplitz_tfae`,
   `TauCeti.spectrum_continuousToeplitz`):
   `(continuousToeplitz a).IsFredholm ↔ ∀ t, a t ≠ 0` with essential spectrum
   `essentialSpectrum ℂ (continuousToeplitz a) = Set.range a`; the Noether / Gohberg--Krein index
   formula `(continuousToeplitz a).index = -circleWindingNumber a`; the four-way equivalence of
   `IsUnit`, `IsBrowder`, `IsWeyl`, and nowhere-vanishing zero winding via Coburn's alternative;
   and `spectrum ℂ (continuousToeplitz a) = browderSpectrum ℂ (continuousToeplitz a) =
   weylSpectrum ℂ (continuousToeplitz a)` together with the winding-number spectrum formula.

## Main declarations

* `TauCeti.continuousToeplitz`, `TauCeti.norm_continuousToeplitz`,
  `TauCeti.continuousToeplitz_injective`: continuous-symbol Toeplitz operator map
  `C(UnitAddCircle, ℂ) →L[ℂ] HardySpace →L[ℂ] HardySpace` and its isometric and `⋆`-linear laws.
* `TauCeti.circleWindingNumber`, `TauCeti.circleWindingNumber_eq_iff`,
  `TauCeti.exists_continuousMap_exp_eq_of_forall_ne_zero`,
  `TauCeti.circleWindingNumber_eq_of_norm_sub_lt_sInf`,
  `TauCeti.isLocallyConstant_circleWindingNumber`: integer winding number of nowhere-vanishing
  continuous circle symbols, logarithmic factorization, multiplicative/homotopy laws, and local
  constancy on `(C(UnitAddCircle, ℂ))ˣ`.
* `TauCeti.isCompactOperator_toeplitz_iff`,
  `TauCeti.isCompactOperator_continuousToeplitz_comp_sub`,
  `TauCeti.toeplitzCalkinStarAlgHom`, `TauCeti.isometry_toeplitzCalkinStarAlgHom`,
  `TauCeti.essentialNorm_continuousToeplitz`: Calkin symbol `⋆`-monomorphism and norm equalities.
* `TauCeti.isFredholm_continuousToeplitz_iff`, `TauCeti.essentialSpectrum_continuousToeplitz`,
  `TauCeti.index_continuousToeplitz`: Fredholm criterion, essential spectrum `Set.range a`, and
  Gohberg--Krein index formula `(continuousToeplitz a).index = -circleWindingNumber a`.
* `TauCeti.isUnit_continuousToeplitz_tfae`, `TauCeti.spectrum_continuousToeplitz`,
  `TauCeti.browderSpectrum_continuousToeplitz`, `TauCeti.weylSpectrum_continuousToeplitz`:
  four-way invertibility characterization and full spectral decomposition.
* `TauCeti.exists_continuousToeplitz_fredholm_index_neg_one`,
  `TauCeti.exists_continuousToeplitz_invertible_nonconstant`,
  `TauCeti.exists_continuousToeplitz_not_isFredholm`: concrete non-vacuity witnesses on
  `C(UnitAddCircle, ℂ)` and `HardySpace`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace TauCeti

/-! ### Continuous-symbol embedding into circle $L^\infty$ and Toeplitz operators -/

section ContinuousToeplitz

private lemma toLp_one_unitAddCircle :
    ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
      (1 : C(UnitAddCircle, ℂ)) = 1 := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
      (1 : C(UnitAddCircle, ℂ)),
    Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1))] with t ht h1
  rw [ht, h1]
  rfl

private lemma toLp_const_unitAddCircle (c : ℂ) :
    ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
      (ContinuousMap.const UnitAddCircle c) =
      Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
      (ContinuousMap.const UnitAddCircle c),
    Lp.coeFn_const ∞ (AddCircle.haarAddCircle (T := 1)) c] with t ht hc
  rw [ht, hc]
  rfl

private lemma toLp_mul_unitAddCircle (a b : C(UnitAddCircle, ℂ)) :
    ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (a * b) =
      ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ a *
        ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ b := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
      (a * b),
    Lp.coeFn_mul (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ a)
      (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ b),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1)) a,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1)) b]
    with t hab hmul ha hb
  rw [hab, hmul, Pi.mul_apply, ha, hb, mul_apply]

private lemma toLp_star_unitAddCircle (a : C(UnitAddCircle, ℂ)) :
    ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (star a) =
      star (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ a) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
      (star a),
    Lp.coeFn_star (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ a),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1)) a]
    with t h1 h2 h3
  rw [h1, h2, Pi.star_apply, h3, ContinuousMap.star_apply]

private lemma norm_toLp_infty_unitAddCircle (a : C(UnitAddCircle, ℂ)) :
    ‖ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ a‖ = ‖a‖ := by
  set aLp := ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ a
  refine le_antisymm ?_ ?_
  · have h := ContinuousMap.toLp_norm_le (E := ℂ) (p := ∞)
      (AddCircle.haarAddCircle (T := 1)) (𝕜 := ℂ)
    simpa [aLp] using ContinuousLinearMap.le_of_opNorm_le _ h a
  · rw [ContinuousMap.norm_eq_iSup_norm]
    refine ciSup_le fun t ↦ ?_
    by_contra! hlt
    have hopen : IsOpen {x : UnitAddCircle | ‖aLp‖ < ‖a x‖} :=
      isOpen_lt continuous_const a.continuous.norm
    have hpos : AddCircle.haarAddCircle {x : UnitAddCircle | ‖aLp‖ < ‖a x‖} ≠ 0 :=
      hopen.measure_ne_zero AddCircle.haarAddCircle ⟨t, hlt⟩
    have hae : ∀ᵐ x ∂AddCircle.haarAddCircle (T := 1), ‖a x‖ ≤ ‖aLp‖ := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
          (AddCircle.haarAddCircle (T := 1)) a,
        MeasureTheory.Lp.ae_norm_le_norm_top aLp] with x hx hle
      rwa [hx] at hle
    exact hpos (measure_mono_null (fun _ hx ↦ not_le.mpr hx) (ae_iff.mp hae))

/-- The **continuous-symbol Toeplitz operator** map $a \mapsto T_a = P_{H^2} M_{\iota(a)}|_{H^2}$
sending a continuous symbol $a \in C(\mathbb{T}, \mathbb{C})$ on the unit circle to its bounded
Toeplitz operator on `TauCeti.HardySpace`. -/
noncomputable def continuousToeplitz :
    C(UnitAddCircle, ℂ) →L[ℂ] HardySpace →L[ℂ] HardySpace :=
  toeplitz.comp (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ)

/-- Definitional unfolding of `TauCeti.continuousToeplitz`. -/
theorem continuousToeplitz_def :
    continuousToeplitz =
      toeplitz.comp (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ) :=
  (rfl)

/-- Applying `continuousToeplitz` to a continuous symbol `a` compresses `toLp ∞ ... a`. -/
@[grind =]
theorem continuousToeplitz_apply (a : C(UnitAddCircle, ℂ)) :
    continuousToeplitz a =
      toeplitz (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ a) :=
  (rfl)

/-- The continuous-symbol Toeplitz operator of the constant symbol `1` is the identity on
`HardySpace`. -/
@[simp]
theorem continuousToeplitz_one :
    continuousToeplitz 1 = ContinuousLinearMap.id ℂ HardySpace := by
  rw [continuousToeplitz_apply, toLp_one_unitAddCircle]
  have h1 : (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) 1 :=
    (map_one _).symm
  rw [h1, toeplitz_algebraMap, one_smul]

/-- A constant continuous symbol `c` acts as scalar multiplication `c • id` on `HardySpace`. -/
@[simp]
theorem continuousToeplitz_const (c : ℂ) :
    continuousToeplitz (ContinuousMap.const UnitAddCircle c) =
      c • ContinuousLinearMap.id ℂ HardySpace := by
  rw [continuousToeplitz_apply, toLp_const_unitAddCircle, toeplitz_const]

/-- Taking the Hilbert-space adjoint of `continuousToeplitz a` conjugates the symbol `a`. -/
@[simp]
theorem adjoint_continuousToeplitz (a : C(UnitAddCircle, ℂ)) :
    ContinuousLinearMap.adjoint (continuousToeplitz a) = continuousToeplitz (star a) := by
  rw [continuousToeplitz_apply, continuousToeplitz_apply, adjoint_toeplitz,
    toLp_star_unitAddCircle]

/-- The `C⋆`-involution `star` on `continuousToeplitz a` conjugates the symbol `a`. -/
@[simp]
theorem star_continuousToeplitz (a : C(UnitAddCircle, ℂ)) :
    star (continuousToeplitz a) = continuousToeplitz (star a) :=
  adjoint_continuousToeplitz a

/-- On a Fourier monomial `fourier k`, `continuousToeplitz` agrees with
`toeplitz (fourierLp ∞ k)`. -/
@[simp]
theorem continuousToeplitz_fourier (k : ℤ) :
    continuousToeplitz (AddCircle.fourier (T := 1) k) = toeplitz (AddCircle.fourierLp (T :=
        1) ∞ k) :=
  (rfl)

/-- The operator norm of a continuous-symbol Toeplitz operator equals the supremum norm of its
symbol. -/
@[simp]
theorem norm_continuousToeplitz (a : C(UnitAddCircle, ℂ)) :
    ‖continuousToeplitz a‖ = ‖a‖ := by
  rw [continuousToeplitz_apply, norm_toeplitz, norm_toLp_infty_unitAddCircle]

/-- The continuous-symbol Toeplitz map `a ↦ continuousToeplitz a` is an isometry. -/
theorem isometry_continuousToeplitz : Isometry continuousToeplitz :=
  AddMonoidHomClass.isometry_of_norm continuousToeplitz norm_continuousToeplitz

/-- A continuous circle symbol is uniquely determined by its Toeplitz operator on Hardy space. -/
theorem continuousToeplitz_injective : Function.Injective continuousToeplitz :=
  isometry_continuousToeplitz.injective

end ContinuousToeplitz

/-! ### Nowhere-vanishing continuous symbols and the circle winding number -/

section WindingNumber

private lemma forall_ne_zero_iff_zero_notMem_range {a : C(UnitAddCircle, ℂ)} :
    (∀ t : UnitAddCircle, a t ≠ 0) ↔ (0 : ℂ) ∉ Set.range a := by
  simp [Set.mem_range, eq_comm]

/-- The **winding number** $\mathrm{wind}(a) \in \mathbb{Z}$ around $0$ of a nowhere-vanishing
continuous symbol $a \in C(\mathbb{T}, \mathbb{C})$ on the unit circle, defined as the unique
integer $d$ such that $t \mapsto a(t) e^{-2\pi i d t}$ admits a continuous complex logarithm on
$\mathbb{T}$ (and taking value `0` if $a$ vanishes somewhere). -/
noncomputable def circleWindingNumber (a : C(UnitAddCircle, ℂ)) : ℤ :=
  have := Classical.propDecidable (∀ t : UnitAddCircle, a t ≠ 0)
  if h : ∀ t : UnitAddCircle, a t ≠ 0 then
    Classical.choose (exists_hasContinuousLogOn_div_fourier a.continuous h)
  else
    0

/-- Definitional unfolding of `TauCeti.circleWindingNumber`. -/
theorem circleWindingNumber_def (a : C(UnitAddCircle, ℂ)) :
    circleWindingNumber a =
      have := Classical.propDecidable (∀ t : UnitAddCircle, a t ≠ 0)
      if h : ∀ t : UnitAddCircle, a t ≠ 0 then
        Classical.choose (exists_hasContinuousLogOn_div_fourier a.continuous h)
      else
        0 :=
  (rfl)

/-- For a nowhere-vanishing continuous symbol $a \in C(\mathbb{T}, \mathbb{C})$, the quotient
$t \mapsto a(t) / e_{\mathrm{wind}(a)}(t)$ admits a continuous complex logarithm on
`UnitAddCircle`. -/
theorem hasContinuousLogOn_div_fourier_circleWindingNumber {a : C(UnitAddCircle, ℂ)}
    (ha : ∀ t : UnitAddCircle, a t ≠ 0) :
    HasContinuousLogOn (fun t ↦ a t / AddCircle.fourier (circleWindingNumber a) t) Set.univ := by
  rw [circleWindingNumber_def, dite_eq_left_of_eq_true (eq_true ha)]
  exact Classical.choose_spec (exists_hasContinuousLogOn_div_fourier a.continuous ha)

/-- Uniqueness characterization of the circle winding number: for nowhere-vanishing
$a \in C(\mathbb{T}, \mathbb{C})$, $\mathrm{wind}(a) = d$ if and only if
$t \mapsto a(t) / e_d(t)$ admits a continuous complex logarithm on `UnitAddCircle`. -/
theorem circleWindingNumber_eq_iff {a : C(UnitAddCircle, ℂ)}
    (ha : ∀ t : UnitAddCircle, a t ≠ 0) {d : ℤ} :
    circleWindingNumber a = d ↔
      HasContinuousLogOn (fun x ↦ a x / AddCircle.fourier d x) Set.univ :=
  ⟨fun hd ↦ hd ▸ hasContinuousLogOn_div_fourier_circleWindingNumber ha,
    fun hd ↦ eq_of_hasContinuousLogOn_div_fourier one_ne_zero
      (hasContinuousLogOn_div_fourier_circleWindingNumber ha) hd⟩

/-- Every nowhere-vanishing continuous symbol $a \in C(\mathbb{T}, \mathbb{C})$ factors globally
as $a(t) = e_{\mathrm{wind}(a)}(t) \exp(L(t))$ for some continuous $L \in C(\mathbb{T},
\mathbb{C})$. -/
theorem exists_continuousMap_exp_eq_of_forall_ne_zero {a : C(UnitAddCircle, ℂ)}
    (ha : ∀ t : UnitAddCircle, a t ≠ 0) :
    ∃ L : C(UnitAddCircle, ℂ),
      ∀ t : UnitAddCircle, a t =
          AddCircle.fourier (circleWindingNumber a) t * Complex.exp (L t) := by
  obtain ⟨L, hLc, hLe⟩ :=
    hasContinuousLogOn_iff.mp (hasContinuousLogOn_div_fourier_circleWindingNumber ha)
  refine ⟨⟨L, continuousOn_univ.mp hLc⟩, fun t ↦ ?_⟩
  have ht := hLe t (Set.mem_univ t)
  have hf := fourier_apply_ne_zero (circleWindingNumber a) t
  have hmul : a t = Complex.exp (L t) * AddCircle.fourier (circleWindingNumber a) t :=
    ((eq_div_iff hf).mp ht).symm
  simpa only [ContinuousMap.coe_mk, mul_comm] using hmul

/-- Multiplicativity of the circle winding number: $\mathrm{wind}(a b) = \mathrm{wind}(a) +
\mathrm{wind}(b)$ for nowhere-vanishing continuous symbols $a, b \in C(\mathbb{T}, \mathbb{C})$. -/
theorem circleWindingNumber_mul {a b : C(UnitAddCircle, ℂ)}
    (ha : ∀ t : UnitAddCircle, a t ≠ 0) (hb : ∀ t : UnitAddCircle, b t ≠ 0) :
    circleWindingNumber (a * b) = circleWindingNumber a + circleWindingNumber b := by
  have hab : ∀ t : UnitAddCircle, (a * b) t ≠ 0 := fun t ↦ mul_ne_zero (ha t) (hb t)
  rw [circleWindingNumber_eq_iff hab]
  refine ((hasContinuousLogOn_div_fourier_circleWindingNumber ha).mul
    (hasContinuousLogOn_div_fourier_circleWindingNumber hb)).congr fun t _ ↦ ?_
  change a t / AddCircle.fourier (circleWindingNumber a) t * (b t / AddCircle.fourier
      (circleWindingNumber b) t) =
    (a * b) t / AddCircle.fourier (circleWindingNumber a + circleWindingNumber b) t
  rw [mul_apply, AddCircle.fourier_add, div_mul_div_comm]

/-- Pointwise inversion negates the circle winding number: $\mathrm{wind}(a^{-1}) =
-\mathrm{wind}(a)$ for nowhere-vanishing $a \in C(\mathbb{T}, \mathbb{C})$. -/
theorem circleWindingNumber_inv {a : C(UnitAddCircle, ℂ)}
    (ha : ∀ t : UnitAddCircle, a t ≠ 0) :
    circleWindingNumber ⟨fun t ↦ (a t)⁻¹, a.continuous.inv₀ ha⟩ = -circleWindingNumber a := by
  let aInv : C(UnitAddCircle, ℂ) := ⟨fun t ↦ (a t)⁻¹, a.continuous.inv₀ ha⟩
  have haInv : ∀ t : UnitAddCircle, aInv t ≠ 0 := fun t ↦ inv_ne_zero (ha t)
  rw [circleWindingNumber_eq_iff haInv]
  refine (hasContinuousLogOn_div_fourier_circleWindingNumber ha).inv.congr fun t _ ↦ ?_
  have hneg := fourier_neg_mul_fourier (circleWindingNumber a) t
  have hf := fourier_apply_ne_zero (-circleWindingNumber a) t
  change (a t / AddCircle.fourier (circleWindingNumber a) t)⁻¹ =
      (a t)⁻¹ / AddCircle.fourier (-circleWindingNumber a) t
  rw [inv_div, eq_div_iff hf]
  calc
    AddCircle.fourier (circleWindingNumber a) t / a t *
        AddCircle.fourier (-circleWindingNumber a) t =
        (AddCircle.fourier (-circleWindingNumber a) t *
          AddCircle.fourier (circleWindingNumber a) t) * (a t)⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    _ = (a t)⁻¹ := by rw [hneg, one_mul]

/-- In the unit group `(C(UnitAddCircle, ℂ))ˣ`, inversion negates the circle winding number. -/
@[simp]
theorem circleWindingNumber_units_inv (u : (C(UnitAddCircle, ℂ))ˣ) :
    circleWindingNumber (↑u⁻¹ : C(UnitAddCircle, ℂ)) =
      -circleWindingNumber (u : C(UnitAddCircle, ℂ)) := by
  have hu : ∀ t : UnitAddCircle, (u : C(UnitAddCircle, ℂ)) t ≠ 0 :=
    (ContinuousMap.isUnit_iff_forall_ne_zero (u : C(UnitAddCircle, ℂ))).mp u.isUnit
  have heq : (↑u⁻¹ : C(UnitAddCircle, ℂ)) = ⟨fun t ↦ ((u : C(UnitAddCircle, ℂ)) t)⁻¹,
      (u : C(UnitAddCircle, ℂ)).continuous.inv₀ hu⟩ := by
    ext t
    apply mul_left_cancel₀ (hu t)
    have hmul : (u : C(UnitAddCircle, ℂ)) t * (↑u⁻¹ : C(UnitAddCircle, ℂ)) t = 1 :=
      congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f t) u.val_inv
    exact hmul.trans (mul_inv_cancel₀ (hu t)).symm
  rw [heq]
  exact circleWindingNumber_inv hu

/-- Complex conjugation negates the circle winding number: $\mathrm{wind}(\overline{a}) =
-\mathrm{wind}(a)$ for nowhere-vanishing $a \in C(\mathbb{T}, \mathbb{C})$. -/
theorem circleWindingNumber_star {a : C(UnitAddCircle, ℂ)}
    (ha : ∀ t : UnitAddCircle, a t ≠ 0) :
    circleWindingNumber (star a) = -circleWindingNumber a := by
  have hsa : ∀ t : UnitAddCircle, (star a) t ≠ 0 := fun t ↦ star_ne_zero.mpr (ha t)
  rw [circleWindingNumber_eq_iff hsa]
  obtain ⟨L, hLc, hLe⟩ :=
    hasContinuousLogOn_iff.mp (hasContinuousLogOn_div_fourier_circleWindingNumber ha)
  refine hasContinuousLogOn_iff.mpr ⟨fun t ↦ star (L t), continuous_star.comp_continuousOn hLc,
    fun t ht ↦ ?_⟩
  have h1 := congrArg (starRingEnd ℂ) (hLe t ht)
  rw [← Complex.exp_conj, map_div₀] at h1
  simpa only [RCLike.star_def, ContinuousMap.star_apply, AddCircle.fourier_neg] using h1

/-- Every Fourier monomial $e_k(t) = e^{2\pi i k t}$ ($k \in \mathbb{Z}$) has winding number $k$. -/
@[simp, grind =]
theorem circleWindingNumber_fourier (k : ℤ) :
    circleWindingNumber (AddCircle.fourier (T := 1) k) = k := by
  rw [circleWindingNumber_eq_iff (fourier_apply_ne_zero k)]
  exact (hasContinuousLogOn_const one_ne_zero).congr fun t _ ↦
    (div_self (fourier_apply_ne_zero k t)).symm

/-- The unit constant function `1 : C(UnitAddCircle, ℂ)` has winding number `0`. -/
@[simp, grind =]
theorem circleWindingNumber_one :
    circleWindingNumber (1 : C(UnitAddCircle, ℂ)) = 0 := by
  have h1 : (1 : C(UnitAddCircle, ℂ)) = AddCircle.fourier (T := 1) 0 := by
    ext t
    exact (AddCircle.fourier_zero (x := t)).symm
  rw [h1, circleWindingNumber_fourier]

/-- Any nonzero constant continuous symbol has winding number `0`. -/
theorem circleWindingNumber_const {c : ℂ} (hc : c ≠ 0) :
    circleWindingNumber (ContinuousMap.const UnitAddCircle c) = 0 := by
  rw [circleWindingNumber_eq_iff (fun _ ↦ hc)]
  exact (hasContinuousLogOn_const hc).congr fun t _ ↦ by
    rw [ContinuousMap.const_apply, AddCircle.fourier_zero, div_one]

/-- Every continuous exponential symbol $t \mapsto \exp(L(t))$ has winding number `0`. -/
@[simp]
theorem circleWindingNumber_exp_comp (L : C(UnitAddCircle, ℂ)) :
    circleWindingNumber ⟨fun t ↦ Complex.exp (L t), Complex.continuous_exp.comp L.continuous⟩ =
      0 := by
  rw [circleWindingNumber_eq_iff (fun t ↦ Complex.exp_ne_zero (L t))]
  exact hasContinuousLogOn_iff.mpr ⟨L, L.continuous.continuousOn, fun t _ ↦ by simp⟩

/-- Rouché-type stability of the circle winding number: if $|b(t) - a(t)| < |a(t)|$ for every
$t \in \mathbb{T}$, then both $a$ and $b$ are nowhere vanishing and
$\mathrm{wind}(b) = \mathrm{wind}(a)$. -/
theorem circleWindingNumber_eq_of_norm_sub_lt {a b : C(UnitAddCircle, ℂ)}
    (h : ∀ t : UnitAddCircle, ‖b t - a t‖ < ‖a t‖) :
    (∀ t : UnitAddCircle, b t ≠ 0) ∧ circleWindingNumber b = circleWindingNumber a := by
  have ha : ∀ t : UnitAddCircle, a t ≠ 0 := fun t ht ↦ by
    have ht0 := h t
    rw [ht, norm_zero] at ht0
    exact ht0.not_ge (norm_nonneg _)
  have hratio_slit : ∀ t ∈ (Set.univ : Set UnitAddCircle),
      b t / a t ∈ Complex.slitPlane := fun t _ ↦ by
    have hat : a t ≠ 0 := ha t
    have hpos : 0 < ‖a t‖ := norm_pos_iff.mpr hat
    have hrw : b t / a t = 1 + (b t - a t) / a t := by
      field_simp [hat]
      ring
    rw [hrw]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one hpos]
    exact h t
  have hlog_ratio : HasContinuousLogOn (fun t ↦ b t / a t) Set.univ :=
    hasContinuousLogOn_of_mapsTo_slitPlane
      (b.continuous.continuousOn.div a.continuous.continuousOn fun t _ ↦ ha t)
      hratio_slit
  have hb : ∀ t : UnitAddCircle, b t ≠ 0 := fun t ht ↦
    hlog_ratio.ne_zero (Set.mem_univ t) (by rw [ht, zero_div])
  refine ⟨hb, (circleWindingNumber_eq_iff hb).mpr ?_⟩
  refine (hlog_ratio.mul (hasContinuousLogOn_div_fourier_circleWindingNumber ha)).congr
    fun t _ ↦ ?_
  have hat : a t ≠ 0 := ha t
  field_simp [hat, fourier_apply_ne_zero]

private lemma sInf_norm_pos_of_forall_ne_zero {a : C(UnitAddCircle, ℂ)}
    (ha : ∀ t : UnitAddCircle, a t ≠ 0) :
    0 < sInf ((fun t : UnitAddCircle ↦ ‖a t‖) '' Set.univ) := by
  have hcomp : IsCompact ((fun t : UnitAddCircle ↦ ‖a t‖) '' Set.univ) :=
    isCompact_univ.image a.continuous.norm
  have hne : ((fun t : UnitAddCircle ↦ ‖a t‖) '' Set.univ).Nonempty :=
    ⟨‖a 0‖, 0, Set.mem_univ 0, rfl⟩
  have hmem := hcomp.sInf_mem hne
  rw [Set.mem_image] at hmem
  obtain ⟨t₀, -, ht₀⟩ := hmem
  rw [← ht₀]
  exact norm_pos_iff.mpr (ha t₀)

/-- Uniform perturbation stability of the circle winding number: if
$\|b - a\|_\infty < \inf_{t \in \mathbb{T}} |a(t)|$, then $b$ is nowhere vanishing and
$\mathrm{wind}(b) = \mathrm{wind}(a)$. -/
theorem circleWindingNumber_eq_of_norm_sub_lt_sInf {a b : C(UnitAddCircle, ℂ)}
    (hlt : ‖b - a‖ < sInf ((fun t : UnitAddCircle ↦ ‖a t‖) '' Set.univ)) :
    (∀ t : UnitAddCircle, b t ≠ 0) ∧ circleWindingNumber b = circleWindingNumber a := by
  have hbdd : BddBelow ((fun t : UnitAddCircle ↦ ‖a t‖) '' Set.univ) :=
    ⟨0, by rintro _ ⟨t, -, rfl⟩; exact norm_nonneg _⟩
  refine circleWindingNumber_eq_of_norm_sub_lt fun t ↦ ?_
  calc
    ‖b t - a t‖ = ‖(b - a) t‖ := rfl
    _ ≤ ‖b - a‖ := (b - a).norm_coe_le_norm t
    _ < sInf ((fun x : UnitAddCircle ↦ ‖a x‖) '' Set.univ) := hlt
    _ ≤ ‖a t‖ := csInf_le hbdd ⟨t, Set.mem_univ t, rfl⟩

/-- The circle winding number `u ↦ circleWindingNumber (u : C(UnitAddCircle, ℂ))` is locally
constant on the group of units `(C(UnitAddCircle, ℂ))ˣ`. -/
theorem isLocallyConstant_circleWindingNumber :
    IsLocallyConstant (fun u : (C(UnitAddCircle, ℂ))ˣ ↦
      circleWindingNumber (u : C(UnitAddCircle, ℂ))) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  have hu : ∀ t : UnitAddCircle, (u : C(UnitAddCircle, ℂ)) t ≠ 0 :=
    (ContinuousMap.isUnit_iff_forall_ne_zero (u : C(UnitAddCircle, ℂ))).mp u.isUnit
  have hε : 0 < sInf ((fun t : UnitAddCircle ↦ ‖(u : C(UnitAddCircle, ℂ)) t‖) '' Set.univ) :=
    sInf_norm_pos_of_forall_ne_zero hu
  have hball : Metric.ball (u : C(UnitAddCircle, ℂ))
      (sInf ((fun t : UnitAddCircle ↦ ‖(u : C(UnitAddCircle, ℂ)) t‖) '' Set.univ)) ∈
      𝓝 (u : C(UnitAddCircle, ℂ)) :=
    Metric.ball_mem_nhds _ hε
  filter_upwards [Units.continuous_val.continuousAt hball] with v hv
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hv
  exact (circleWindingNumber_eq_of_norm_sub_lt_sInf hv).2

end WindingNumber

/-! ### Compact Toeplitz operators and the Calkin symbol `⋆`-monomorphism -/

section CalkinSymbol

/-- No nonzero Toeplitz operator on `HardySpace` is compact: for any essentially bounded symbol
$a \in L^\infty(\mathbb{T})$, $T_a$ is compact if and only if $a = 0$. -/
@[simp]
theorem isCompactOperator_toeplitz_iff {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsCompactOperator (toeplitz a) ↔ a = 0 := by
  refine ⟨fun hK ↦ ?_, fun h0 ↦ by rw [h0, map_zero]; exact isCompactOperator_zero⟩
  have hlim : Tendsto (fun n : ℕ ↦ ‖toeplitz a (hardyBasis n)‖) atTop (𝓝 0) := by
    have h := hardyBasis.tendsto_compact_comp_finiteReflection_apply
      (toeplitz a) hK (hardyBasis 0)
    simpa only [norm_zero] using (h.congr fun n ↦ by
      have h0 : hardyBasis 0 = hardyBasis ((0 : Fin (n + 1)) : ℕ) := rfl
      rw [h0, HilbertBasis.finiteReflection_basis, Fin.val_rev, Fin.val_zero,
        Nat.zero_add, Nat.add_sub_cancel]).norm
  have hcoeff (k : ℤ) : AddCircle.fourierCoeff a k = 0 := by
    refine norm_eq_zero.mp (tendsto_nhds_unique (l := atTop)
      (f := fun _ : ℕ ↦ ‖AddCircle.fourierCoeff a k‖) tendsto_const_nhds ?_)
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
      have hmat := inner_hardyBasis_toeplitz_hardyBasis a (n + m) n
      have hidx : ((n + m : ℕ) : ℤ) - (n : ℤ) = (m : ℤ) := by omega
      rw [hidx] at hmat
      rw [← hmat]
      exact (norm_inner_le_norm _ _).trans_eq
        (by rw [hardyBasis.orthonormal.norm_eq_one, one_mul])
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (hlim.comp (tendsto_add_atTop_nat m))
      have hmat := inner_hardyBasis_toeplitz_hardyBasis a n (n + m)
      have hidx : (n : ℤ) - ((n + m : ℕ) : ℤ) = -(m : ℤ) := by omega
      rw [hidx] at hmat
      rw [← hmat]
      exact (norm_inner_le_norm _ _).trans_eq
        (by rw [hardyBasis.orthonormal.norm_eq_one, one_mul]; rfl)
  have hint : Integrable a (AddCircle.haarAddCircle (T := 1)) :=
    (Lp.memLp a).integrable le_top
  exact Lp.eq_zero_iff_ae_eq_zero.mpr
    (MeasureTheory.Integrable.ae_eq_zero_of_forall_fourierCoeff_eq_zero hint hcoeff)

/-- For a continuous symbol $a \in C(\mathbb{T}, \mathbb{C})$, the Toeplitz operator
`continuousToeplitz a` is compact if and only if $a = 0$. -/
@[simp]
theorem isCompactOperator_continuousToeplitz_iff {a : C(UnitAddCircle, ℂ)} :
    IsCompactOperator (continuousToeplitz a) ↔ a = 0 := by
  rw [continuousToeplitz_apply, isCompactOperator_toeplitz_iff, ← map_zero (ContinuousMap.toLp
    (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ), ContinuousMap.toLp_inj]

/-- For continuous circle symbols $a, b \in C(\mathbb{T}, \mathbb{C})$, the Toeplitz
semicommutator $T_a T_b - T_{a b}$ is compact on `HardySpace`. -/
theorem isCompactOperator_continuousToeplitz_comp_sub (a b : C(UnitAddCircle, ℂ)) :
    IsCompactOperator
      (continuousToeplitz a ∘L continuousToeplitz b - continuousToeplitz (a * b)) := by
  rw [continuousToeplitz_apply, continuousToeplitz_apply, continuousToeplitz_apply,
    toLp_mul_unitAddCircle]
  exact isCompactOperator_toeplitz_comp_sub_toeplitz_toLp _ b

/-- The **Calkin symbol homomorphism** $\Psi \colon C(\mathbb{T}, \mathbb{C}) \to
\mathcal{C}(H^2(\mathbb{T}))$ sending a continuous circle symbol $a$ to the Calkin coset
$\pi_{H^2}(T_a)$, bundled as a unital `⋆`-algebra homomorphism. -/
noncomputable def toeplitzCalkinStarAlgHom :
    C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ HardySpace where
  toFun a := ContinuousLinearMap.calkinStarAlgHom HardySpace (continuousToeplitz a)
  map_one' := by
    rw [continuousToeplitz_one]
    exact map_one (ContinuousLinearMap.calkinStarAlgHom HardySpace)
  map_mul' a b := by
    simp only [ContinuousLinearMap.calkinStarAlgHom_apply]
    rw [← map_mul, eq_comm, ContinuousLinearMap.calkinMk_eq_iff]
    exact isCompactOperator_continuousToeplitz_comp_sub a b
  map_zero' := by rw [map_zero, map_zero]
  map_add' a b := by rw [map_add, map_add]
  commutes' c := by
    have hc : algebraMap ℂ C(UnitAddCircle, ℂ) c = ContinuousMap.const UnitAddCircle c := rfl
    rw [hc, continuousToeplitz_const, ContinuousLinearMap.calkinStarAlgHom_apply,
      Algebra.algebraMap_eq_smul_one, ← map_one (ContinuousLinearMap.calkinMk ℂ HardySpace),
      ← map_smul]
    rfl
  map_star' a := by rw [← star_continuousToeplitz, map_star]

/-- Definitional unfolding of `TauCeti.toeplitzCalkinStarAlgHom`. -/
theorem toeplitzCalkinStarAlgHom_def (a : C(UnitAddCircle, ℂ)) :
    toeplitzCalkinStarAlgHom a =
      ContinuousLinearMap.calkinStarAlgHom HardySpace (continuousToeplitz a) :=
  (rfl)

/-- Applying `toeplitzCalkinStarAlgHom` produces the Calkin coset of `continuousToeplitz a`. -/
@[grind =]
theorem toeplitzCalkinStarAlgHom_apply (a : C(UnitAddCircle, ℂ)) :
    toeplitzCalkinStarAlgHom a =
      ContinuousLinearMap.calkinMk ℂ HardySpace (continuousToeplitz a) := by
  rw [toeplitzCalkinStarAlgHom_def, ContinuousLinearMap.calkinStarAlgHom_apply]

/-- The Calkin symbol `⋆`-homomorphism `toeplitzCalkinStarAlgHom` is injective because the only
compact continuous-symbol Toeplitz operator is `0`. -/
theorem toeplitzCalkinStarAlgHom_injective :
    Function.Injective toeplitzCalkinStarAlgHom := by
  intro a b hab
  rw [toeplitzCalkinStarAlgHom_apply, toeplitzCalkinStarAlgHom_apply,
    ContinuousLinearMap.calkinMk_eq_iff, ← map_sub, isCompactOperator_continuousToeplitz_iff,
    sub_eq_zero] at hab
  exact hab

/-- Because `toeplitzCalkinStarAlgHom` is an injective `⋆`-homomorphism between complex
`C⋆`-algebras, it preserves norms: $\|\Psi(a)\|_{\mathcal{C}(H^2)} = \|a\|_\infty$. -/
@[simp]
theorem norm_toeplitzCalkinStarAlgHom (a : C(UnitAddCircle, ℂ)) :
    ‖toeplitzCalkinStarAlgHom a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map toeplitzCalkinStarAlgHom toeplitzCalkinStarAlgHom_injective a

/-- The Calkin symbol `⋆`-homomorphism `toeplitzCalkinStarAlgHom` is an isometry. -/
theorem isometry_toeplitzCalkinStarAlgHom :
    Isometry toeplitzCalkinStarAlgHom :=
  NonUnitalStarAlgHom.isometry toeplitzCalkinStarAlgHom toeplitzCalkinStarAlgHom_injective

/-- For every continuous symbol $a \in C(\mathbb{T}, \mathbb{C})$, the essential norm of $T_a$
equals the supremum norm $\|a\|_\infty$. -/
@[simp]
theorem essentialNorm_continuousToeplitz (a : C(UnitAddCircle, ℂ)) :
    (continuousToeplitz a).essentialNorm = ‖a‖ := by
  rw [← ContinuousLinearMap.norm_calkinMk, ← toeplitzCalkinStarAlgHom_apply,
    norm_toeplitzCalkinStarAlgHom]

/-- For every continuous symbol $a \in C(\mathbb{T}, \mathbb{C})$, the essential norm of $T_a$
equals its full operator norm $\|T_a\|$. -/
theorem essentialNorm_continuousToeplitz_eq_norm (a : C(UnitAddCircle, ℂ)) :
    (continuousToeplitz a).essentialNorm = ‖continuousToeplitz a‖ := by
  rw [essentialNorm_continuousToeplitz, norm_continuousToeplitz]

end CalkinSymbol

/-! ### Gohberg--Krein continuous-symbol Toeplitz index and spectral theorem -/

section GohbergKrein

private lemma isUnit_starAlgHom_iff_of_injective {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (hφ : Function.Injective φ) (a : A) :
    IsUnit (φ a) ↔ IsUnit a := by
  let e : A ≃⋆ₐ[ℂ] φ.range :=
    StarAlgEquiv.ofBijective φ.rangeRestrict
      ⟨fun x y hxy ↦ hφ (congrArg Subtype.val hxy), φ.rangeRestrict_surjective⟩
  have hcoe : IsUnit (φ a) ↔ IsUnit (φ.rangeRestrict a) :=
    StarSubalgebra.coe_isUnit (S := φ.range) (a := φ.rangeRestrict a)
  exact hcoe.trans (MulEquiv.isUnit_map e.toRingEquiv.toMulEquiv)

private lemma continuousToeplitz_sub_const (a : C(UnitAddCircle, ℂ)) (μ : ℂ) :
    continuousToeplitz (a - ContinuousMap.const UnitAddCircle μ) =
      continuousToeplitz a - μ • (1 : HardySpace →L[ℂ] HardySpace) := by
  rw [map_sub, continuousToeplitz_const]
  rfl

/-- **Gohberg--Krein Fredholm criterion (unit form)**: for $a \in C(\mathbb{T}, \mathbb{C})$,
`continuousToeplitz a` is Fredholm on `HardySpace` if and only if $a$ is a unit in
$C(\mathbb{T}, \mathbb{C})$. -/
theorem isFredholm_continuousToeplitz_iff_isUnit {a : C(UnitAddCircle, ℂ)} :
    (continuousToeplitz a).IsFredholm ↔ IsUnit a := by
  rw [← ContinuousLinearMap.isUnit_calkinMk_iff_isFredholm, ← toeplitzCalkinStarAlgHom_apply]
  exact @isUnit_starAlgHom_iff_of_injective _
    (ContinuousLinearMap.CalkinAlgebra ℂ HardySpace) _ _ toeplitzCalkinStarAlgHom
    toeplitzCalkinStarAlgHom_injective a

/-- **Gohberg--Krein Fredholm criterion**: for a continuous symbol $a \in C(\mathbb{T},
\mathbb{C})$, the Toeplitz operator `continuousToeplitz a` is Fredholm on `HardySpace` if and
only if $a$ is nowhere vanishing on `UnitAddCircle`. -/
@[simp]
theorem isFredholm_continuousToeplitz_iff {a : C(UnitAddCircle, ℂ)} :
    (continuousToeplitz a).IsFredholm ↔ ∀ t : UnitAddCircle, a t ≠ 0 :=
  isFredholm_continuousToeplitz_iff_isUnit.trans (ContinuousMap.isUnit_iff_forall_ne_zero a)

/-- Range formulation of the continuous-symbol Toeplitz Fredholm criterion: $T_a$ is Fredholm if
and only if $0 \notin a(\mathbb{T})$. -/
theorem isFredholm_continuousToeplitz_iff_zero_notMem_range {a : C(UnitAddCircle, ℂ)} :
    (continuousToeplitz a).IsFredholm ↔ (0 : ℂ) ∉ Set.range a :=
  isFredholm_continuousToeplitz_iff.trans forall_ne_zero_iff_zero_notMem_range

/-- **Fredholm essential spectrum of a continuous-symbol Toeplitz operator**:
$\sigma_{\mathrm{ess}}(T_a) = a(\mathbb{T})$. -/
@[grind =]
theorem essentialSpectrum_continuousToeplitz (a : C(UnitAddCircle, ℂ)) :
    ContinuousLinearMap.essentialSpectrum ℂ (continuousToeplitz a) = Set.range a := by
  ext μ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, ← continuousToeplitz_sub_const,
    isFredholm_continuousToeplitz_iff]
  push Not
  constructor
  · rintro ⟨t, ht⟩
    rw [sub_apply, ContinuousMap.const_apply, sub_eq_zero] at ht
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩

/-- **Gohberg--Krein / Noether Toeplitz index formula**: for every nowhere-vanishing continuous
symbol $a \in C(\mathbb{T}, \mathbb{C})$, the Fredholm index of $T_a$ on `HardySpace` equals minus
the circle winding number of $a$: $\mathrm{ind}(T_a) = -\mathrm{wind}(a)$. -/
theorem index_continuousToeplitz {a : C(UnitAddCircle, ℂ)}
    (ha : ∀ t : UnitAddCircle, a t ≠ 0) :
    (continuousToeplitz a).index = -circleWindingNumber a := by
  obtain ⟨L, hL⟩ := exists_continuousMap_exp_eq_of_forall_ne_zero ha
  set d := circleWindingNumber a
  let γ : ℝ → C(UnitAddCircle, ℂ) := fun s ↦
    AddCircle.fourier d * ⟨fun t ↦ Complex.exp ((s : ℂ) * L t),
      Complex.continuous_exp.comp (continuous_const.mul L.continuous)⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.mul continuous_const ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).mul (L.continuous.comp continuous_snd))
  have hγ_ne (s : ℝ) (t : UnitAddCircle) : γ s t ≠ 0 :=
    mul_ne_zero (fourier_apply_ne_zero d t) (Complex.exp_ne_zero _)
  have hγ1 : γ 1 = a := by ext t; simp [γ, hL t]
  have hγ0 : γ 0 = AddCircle.fourier d := by ext t; simp [γ]
  have hind := Continuous.index_eq_of_preconnectedSpace
    (continuousToeplitz.continuous.comp hγ_cont)
    (fun s ↦ isFredholm_continuousToeplitz_iff.mpr (hγ_ne s)) 1 0
  simpa only [Function.comp_apply, hγ1, hγ0, continuousToeplitz_fourier,
    index_toeplitz_fourierLp] using hind

/-- **Gohberg--Krein four-way invertibility equivalence**: for a continuous symbol
$a \in C(\mathbb{T}, \mathbb{C})$, the following are equivalent:
1. `IsUnit (continuousToeplitz a)` (invertibility in $\mathcal{B}(H^2(\mathbb{T}))$);
2. `(continuousToeplitz a).IsBrowder` (Fredholm with finite ascent and finite descent);
3. `(continuousToeplitz a).IsWeyl` (Fredholm of index `0`);
4. $a$ is nowhere vanishing on `UnitAddCircle` and `circleWindingNumber a = 0`. -/
theorem isUnit_continuousToeplitz_tfae (a : C(UnitAddCircle, ℂ)) :
    List.TFAE
      [IsUnit (continuousToeplitz a),
       (continuousToeplitz a).IsBrowder,
       (continuousToeplitz a).IsWeyl,
       (∀ t : UnitAddCircle, a t ≠ 0) ∧ circleWindingNumber a = 0] := by
  tfae_have 1 → 2 := IsUnit.isBrowder
  tfae_have 2 → 3 := ContinuousLinearMap.IsBrowder.isWeyl
  tfae_have 3 → 4 := fun hW ↦ by
    have ha : ∀ t : UnitAddCircle, a t ≠ 0 := isFredholm_continuousToeplitz_iff.mp hW.isFredholm
    have hind := hW.index_eq_zero
    rw [index_continuousToeplitz ha, neg_eq_zero] at hind
    exact ⟨ha, hind⟩
  tfae_have 4 → 1 := fun ⟨ha, hwind⟩ ↦ by
    have hF : (continuousToeplitz a).IsFredholm := isFredholm_continuousToeplitz_iff.mpr ha
    have hind : (continuousToeplitz a).index = 0 := by
      rw [index_continuousToeplitz ha, hwind, neg_zero]
    have hinv : (continuousToeplitz a).IsInvertible :=
      isInvertible_toeplitz_of_isFredholm_of_index_eq_zero hF hind
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr hinv.bijective
  tfae_finish

/-- `continuousToeplitz a` is invertible in `HardySpace →L[ℂ] HardySpace` iff it is Browder. -/
theorem isUnit_continuousToeplitz_iff_isBrowder {a : C(UnitAddCircle, ℂ)} :
    IsUnit (continuousToeplitz a) ↔ (continuousToeplitz a).IsBrowder :=
  (isUnit_continuousToeplitz_tfae a).out 1 2

/-- `continuousToeplitz a` is invertible in `HardySpace →L[ℂ] HardySpace` iff it is Weyl
(Fredholm of index `0`). -/
theorem isUnit_continuousToeplitz_iff_isWeyl {a : C(UnitAddCircle, ℂ)} :
    IsUnit (continuousToeplitz a) ↔ (continuousToeplitz a).IsWeyl :=
  (isUnit_continuousToeplitz_tfae a).out 1 3

/-- `continuousToeplitz a` is a unit iff $a$ is nowhere vanishing with winding number `0`. -/
theorem isUnit_continuousToeplitz_iff_winding {a : C(UnitAddCircle, ℂ)} :
    IsUnit (continuousToeplitz a) ↔
      (∀ t : UnitAddCircle, a t ≠ 0) ∧ circleWindingNumber a = 0 :=
  (isUnit_continuousToeplitz_tfae a).out 1 4

/-- `continuousToeplitz a` is invertible (`ContinuousLinearMap.IsInvertible`) iff $a$ is nowhere
vanishing with winding number `0`. -/
theorem isInvertible_continuousToeplitz_iff_winding {a : C(UnitAddCircle, ℂ)} :
    (continuousToeplitz a).IsInvertible ↔
      (∀ t : UnitAddCircle, a t ≠ 0) ∧ circleWindingNumber a = 0 := by
  refine ⟨fun h ↦ isUnit_continuousToeplitz_iff_winding.mp
      (ContinuousLinearMap.isUnit_iff_bijective.mpr h.bijective),
    fun ⟨ha, hw⟩ ↦ ?_⟩
  have hF : (continuousToeplitz a).IsFredholm := isFredholm_continuousToeplitz_iff.mpr ha
  have hind : (continuousToeplitz a).index = 0 := by
    rw [index_continuousToeplitz ha, hw, neg_zero]
  exact isInvertible_toeplitz_of_isFredholm_of_index_eq_zero hF hind

private lemma mem_spectrum_continuousToeplitz_iff_not_unit_sub
    (a : C(UnitAddCircle, ℂ)) (μ : ℂ) :
    μ ∈ spectrum ℂ (continuousToeplitz a) ↔
      ¬ IsUnit (continuousToeplitz (a - ContinuousMap.const UnitAddCircle μ)) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, continuousToeplitz_sub_const]
  have hsymm (X Y : HardySpace →L[ℂ] HardySpace) (h : IsUnit (X - Y)) : IsUnit (Y - X) := by
    have hbij : Function.Bijective (X - Y) := ContinuousLinearMap.isUnit_iff_bijective.mp h
    have hneg : Y - X = -(X - Y) := (neg_sub X Y).symm
    rw [hneg, ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨fun f g hfg ↦ hbij.1 (neg_inj.mp hfg),
      fun g ↦ let ⟨f, hf⟩ := hbij.2 (-g); ⟨f, neg_eq_iff_eq_neg.mpr hf⟩⟩
  exact not_congr ⟨hsymm _ _, hsymm _ _⟩

/-- **Gohberg--Krein spectral formula**: for every continuous symbol $a \in C(\mathbb{T},
\mathbb{C})$, the spectrum of $T_a$ is the union of the essential spectrum $a(\mathbb{T})$ and the
connected components of $\mathbb{C} \setminus a(\mathbb{T})$ around which $a$ has nonzero winding
number. -/
theorem spectrum_continuousToeplitz (a : C(UnitAddCircle, ℂ)) :
    spectrum ℂ (continuousToeplitz a) =
      Set.range a ∪
        {μ : ℂ | (∀ t : UnitAddCircle, a t ≠ μ) ∧
          circleWindingNumber (a - ContinuousMap.const UnitAddCircle μ) ≠ 0} := by
  ext μ
  rw [mem_spectrum_continuousToeplitz_iff_not_unit_sub, isUnit_continuousToeplitz_iff_winding]
  by_cases hmem : μ ∈ Set.range a
  · obtain ⟨t, ht⟩ := hmem
    refine ⟨fun _ ↦ Or.inl ⟨t, ht⟩, fun _ ⟨h1, _⟩ ↦ h1 t (by simp [ht])⟩
  · have hne : ∀ t : UnitAddCircle, a t ≠ μ := fun t h ↦ hmem ⟨t, h⟩
    have hne_sub : ∀ t : UnitAddCircle, (a - ContinuousMap.const UnitAddCircle μ) t ≠ 0 :=
      fun t ↦ sub_ne_zero.mpr (hne t)
    constructor
    · intro hnot
      exact Or.inr ⟨hne, fun hw ↦ hnot ⟨hne_sub, hw⟩⟩
    · rintro (hr | ⟨_, hw⟩)
      · exact absurd hr hmem
      · exact fun ⟨_, hw0⟩ ↦ hw hw0

/-- For every continuous symbol $a \in C(\mathbb{T}, \mathbb{C})$, the Browder spectrum of $T_a$
coincides with its full spectrum $\sigma(T_a)$. -/
theorem browderSpectrum_continuousToeplitz (a : C(UnitAddCircle, ℂ)) :
    ContinuousLinearMap.browderSpectrum ℂ (continuousToeplitz a) =
      spectrum ℂ (continuousToeplitz a) := by
  ext μ
  rw [ContinuousLinearMap.mem_browderSpectrum_iff, mem_spectrum_continuousToeplitz_iff_not_unit_sub,
    isUnit_continuousToeplitz_iff_isBrowder, continuousToeplitz_sub_const]

/-- For every continuous symbol $a \in C(\mathbb{T}, \mathbb{C})$, the Weyl spectrum of $T_a$
coincides with its full spectrum $\sigma(T_a)$. -/
theorem weylSpectrum_continuousToeplitz (a : C(UnitAddCircle, ℂ)) :
    ContinuousLinearMap.weylSpectrum ℂ (continuousToeplitz a) =
      spectrum ℂ (continuousToeplitz a) := by
  ext μ
  rw [ContinuousLinearMap.mem_weylSpectrum_iff, mem_spectrum_continuousToeplitz_iff_not_unit_sub,
    isUnit_continuousToeplitz_iff_isWeyl, continuousToeplitz_sub_const]

end GohbergKrein

/-! ### Non-vacuity witnesses on `C(UnitAddCircle, ℂ)` and `HardySpace` -/

section Witnesses

/-- Non-vacuity witness 1 (`fourier 1`): the unilateral shift symbol $e_1(t) = e^{2\pi i t}$ is
nowhere vanishing of winding number `1`, so $T_{e_1}$ is Fredholm of index `-1`, not invertible,
and $0 \in \sigma(T_{e_1}) \setminus e_1(\mathbb{T})$. -/
theorem exists_continuousToeplitz_fredholm_index_neg_one :
    ∃ a : C(UnitAddCircle, ℂ),
      (∀ t : UnitAddCircle, a t ≠ 0) ∧
        circleWindingNumber a = 1 ∧
        (continuousToeplitz a).IsFredholm ∧
        (continuousToeplitz a).index = -1 ∧
        ¬ IsUnit (continuousToeplitz a) ∧
        (0 : ℂ) ∈ spectrum ℂ (continuousToeplitz a) \ Set.range a := by
  refine ⟨AddCircle.fourier (T := 1) 1, fourier_apply_ne_zero 1, circleWindingNumber_fourier 1,
    isFredholm_continuousToeplitz_iff.mpr (fourier_apply_ne_zero 1), ?_, ?_, ?_⟩
  · rw [index_continuousToeplitz (fourier_apply_ne_zero 1), circleWindingNumber_fourier]
  · rw [isUnit_continuousToeplitz_iff_winding, circleWindingNumber_fourier]
    rintro ⟨-, h10⟩
    exact one_ne_zero h10
  · refine ⟨?_, forall_ne_zero_iff_zero_notMem_range.mp (fourier_apply_ne_zero 1)⟩
    rw [spectrum_continuousToeplitz]
    refine Or.inr ⟨fourier_apply_ne_zero 1, ?_⟩
    have hsub : AddCircle.fourier (T := 1) 1 - ContinuousMap.const UnitAddCircle (0 : ℂ) =
        AddCircle.fourier (T := 1) 1 := by ext t; simp
    rw [hsub, circleWindingNumber_fourier]
    exact one_ne_zero

/-- Non-vacuity witness 2 (`1 + (1 / 2) • fourier 1`): a nonconstant symbol $a(t) = 1 +
\frac{1}{2} e^{2\pi i t}$ that is nowhere vanishing of winding number `0`, so $T_a$ is Fredholm of
index `0` and invertible on `HardySpace`. -/
theorem exists_continuousToeplitz_invertible_nonconstant :
    ∃ a : C(UnitAddCircle, ℂ),
      (∃ t₁ t₂ : UnitAddCircle, a t₁ ≠ a t₂) ∧
        (∀ t : UnitAddCircle, a t ≠ 0) ∧
        circleWindingNumber a = 0 ∧
        (continuousToeplitz a).IsFredholm ∧
        (continuousToeplitz a).index = 0 ∧
        IsUnit (continuousToeplitz a) := by
  let a : C(UnitAddCircle, ℂ) := 1 + ((2 : ℂ)⁻¹) • AddCircle.fourier (T := 1) 1
  have hdiff : ∀ t : UnitAddCircle, ‖a t - (1 : C(UnitAddCircle, ℂ)) t‖ <
      ‖(1 : C(UnitAddCircle, ℂ)) t‖ := by
    intro t
    have hnorm : ‖AddCircle.fourier (T := 1) 1 t‖ = 1 := by
      rw [AddCircle.fourier_apply]
      exact Circle.norm_coe _
    have hsub : a t - (1 : C(UnitAddCircle, ℂ)) t = (2 : ℂ)⁻¹ * AddCircle.fourier (T := 1) 1 t := by
      simp [a]
    rw [hsub, norm_mul, hnorm, mul_one, one_apply, norm_one]
    norm_num
  obtain ⟨ha_ne, ha_wind⟩ := circleWindingNumber_eq_of_norm_sub_lt hdiff
  rw [circleWindingNumber_one] at ha_wind
  have hnonconst : ∃ t₁ t₂ : UnitAddCircle, a t₁ ≠ a t₂ := by
    refine ⟨(0 : ℝ), ((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
    intro heq
    have h0 : AddCircle.fourier (T := 1) 1 ((0 : ℝ) : UnitAddCircle) = 1 := by
      rw [QuotientAddGroup.mk_zero, AddCircle.fourier_eval_zero]
    have hhalf : AddCircle.fourier (T := 1) 1 ((1 / 2 : ℝ) : UnitAddCircle) = -1 := by
      rw [fourier_coe_half_period one_ne_zero 1, zpow_one]
    simp only [a, add_apply, one_apply, smul_apply,
      h0, hhalf, smul_eq_mul] at heq
    norm_num at heq
  exact ⟨a, hnonconst, ha_ne, ha_wind, isFredholm_continuousToeplitz_iff.mpr ha_ne,
    by rw [index_continuousToeplitz ha_ne, ha_wind, neg_zero],
    isUnit_continuousToeplitz_iff_winding.mpr ⟨ha_ne, ha_wind⟩⟩

/-- Non-vacuity witness 3 (`1 - fourier 1`): the continuous symbol $1 - e_1$ is nonzero yet
vanishes at $0 \in \mathbb{T}$, so its Toeplitz operator is neither compact nor Fredholm. -/
theorem exists_continuousToeplitz_not_isFredholm :
    ∃ a : C(UnitAddCircle, ℂ),
      a ≠ 0 ∧
        ¬ IsCompactOperator (continuousToeplitz a) ∧
        ¬ (continuousToeplitz a).IsFredholm ∧
        (0 : ℂ) ∈ spectrum ℂ (continuousToeplitz a) := by
  let a : C(UnitAddCircle, ℂ) := 1 - AddCircle.fourier (T := 1) 1
  have ha_zero : a ((0 : ℝ) : UnitAddCircle) = 0 := by simp [a, QuotientAddGroup.mk_zero]
  have ha_ne : a ≠ 0 := by
    intro h0
    have heval : a ((1 / 2 : ℝ) : UnitAddCircle) = 0 :=
      congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f ((1 / 2 : ℝ) : UnitAddCircle)) h0
    have hhalf : AddCircle.fourier (T := 1) 1 ((1 / 2 : ℝ) : UnitAddCircle) = -1 := by
      rw [fourier_coe_half_period one_ne_zero 1, zpow_one]
    simp only [a, sub_apply, one_apply, hhalf] at heval
    norm_num at heval
  have hnotF : ¬ (continuousToeplitz a).IsFredholm := by
    rw [isFredholm_continuousToeplitz_iff]
    intro hall
    exact hall ((0 : ℝ) : UnitAddCircle) ha_zero
  refine ⟨a, ha_ne, ?_, hnotF, ?_⟩
  · rwa [isCompactOperator_continuousToeplitz_iff]
  · rw [spectrum_continuousToeplitz]
    exact Or.inl ⟨((0 : ℝ) : UnitAddCircle), ha_zero⟩

end Witnesses

end TauCeti

end
