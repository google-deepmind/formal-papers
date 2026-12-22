module

public import PaperLib.Analysis.FiniteFieldRestriction.GaussKernel
public import TauCeti.MeasureTheory.Integral.RieszThorin

import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Positivity
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Variety Fourier Extension Operators, Extended `L^p` Norms, Duality, and Interpolation

Canonical Fourier restriction and extension operators on an arbitrary subset $V \subseteq F^n$
over a finite commutative ring $F$ equipped with normalized surface probability measure $d\sigma_V$,
extended-$L^p$ norms and exact extension/restriction best constants, a paraboloid coordinate bridge
to `paraboloidExt`, exact Hölder duality, exponent monotonicity, finite-measure Riesz--Thorin
interpolation, the $RR^*$ convolution identity, and Plancherel on $F^n$.

## Main declarations

* `FiniteFieldRestriction.varietyFourier`, `FiniteFieldRestriction.varietyConv`,
  `FiniteFieldRestriction.varietyExt`: discrete Fourier transform, additive convolution, and the
  variety Fourier extension operator $(f\,d\sigma_V)^\vee$ on $F^n$.
* `FiniteFieldRestriction.ambientLpNorm`, `FiniteFieldRestriction.varietyLpNorm`,
  `FiniteFieldRestriction.varietySurfaceMeasure`, `FiniteFieldRestriction.extensionBestConst`,
  `FiniteFieldRestriction.restrictionBestConst`: extended-$L^p$ norms on $F^n$ and
  $(V, d\sigma_V)$, measure-theoretic `eLpNorm` bridges, and optimal extension/restriction
  constants $R^*_V(p \to r)$ and $R_V(a \to b)$.
* `FiniteFieldRestriction.paraboloidFinset`,
  `FiniteFieldRestriction.extensionBestConst_paraboloidFinset_le_iff`: coordinate-split embedding of
  `paraboloid F m` into $F^{m + 1}$ and equivalence of extension bounds.
* `FiniteFieldRestriction.extensionBestConst_eq_restrictionBestConst`,
  `FiniteFieldRestriction.extensionBestConst_anti_left`,
  `FiniteFieldRestriction.extensionBestConst_anti_right`,
  `FiniteFieldRestriction.finite_riesz_thorin`,
  `FiniteFieldRestriction.extensionBestConst_interpolate_le`,
  `FiniteFieldRestriction.varietyLpNorm_two_sq_varietyFourier_eq`,
  `FiniteFieldRestriction.sum_norm_varietyFourier_sq`,
  `FiniteFieldRestriction.varietyFourier_varietyExt_one`: exact duality, exponent monotonicity,
  finite-measure Riesz--Thorin interpolation, $RR^*$ convolution identity, and Plancherel on $F^n$.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace FiniteFieldRestriction

private lemma ofReal_norm_sq' (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-! ### 1. Canonical Variety Operators -/

section VarietyFourier

variable {F : Type*} [CommRing F] [Fintype F] {n : ℕ}

/-- Discrete Fourier transform $\widehat{g}(x) = \sum_{m \in F^n} g(m)\,e(-m \cdot x)$ on
$F^n$. -/
def varietyFourier (e : AddChar F ℂ) (g : (Fin n → F) → ℂ) (x : Fin n → F) : ℂ :=
  ∑ m : Fin n → F, g m * e (-(dotProd m x))

theorem varietyFourier_def (e : AddChar F ℂ) (g : (Fin n → F) → ℂ) (x : Fin n → F) :
    varietyFourier e g x = ∑ m : Fin n → F, g m * e (-(dotProd m x)) := rfl

@[simp] theorem varietyFourier_zero (e : AddChar F ℂ) (x : Fin n → F) :
    varietyFourier e (0 : (Fin n → F) → ℂ) x = 0 := by simp [varietyFourier]

@[simp] theorem varietyFourier_add (e : AddChar F ℂ) (f g : (Fin n → F) → ℂ) (x : Fin n → F) :
    varietyFourier e (f + g) x = varietyFourier e f x + varietyFourier e g x := by
  simp only [varietyFourier, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem varietyFourier_sub (e : AddChar F ℂ) (f g : (Fin n → F) → ℂ) (x : Fin n → F) :
    varietyFourier e (f - g) x = varietyFourier e f x - varietyFourier e g x := by
  simp only [varietyFourier, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem varietyFourier_neg (e : AddChar F ℂ) (g : (Fin n → F) → ℂ) (x : Fin n → F) :
    varietyFourier e (-g) x = -varietyFourier e g x := by
  simp only [varietyFourier, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem varietyFourier_smul (e : AddChar F ℂ) (c : ℂ) (g : (Fin n → F) → ℂ)
    (x : Fin n → F) : varietyFourier e (c • g) x = c * varietyFourier e g x := by
  simp only [varietyFourier, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem varietyFourier_at_zero (e : AddChar F ℂ) (g : (Fin n → F) → ℂ) :
    varietyFourier e g 0 = ∑ m : Fin n → F, g m := by simp [varietyFourier]

/-- The discrete Fourier transform `varietyFourier e` as a `ℂ`-linear map. -/
def varietyFourierLinearMap (e : AddChar F ℂ) : ((Fin n → F) → ℂ) →ₗ[ℂ] ((Fin n → F) → ℂ) where
  toFun := varietyFourier e
  map_add' f g := funext fun x ↦ varietyFourier_add e f g x
  map_smul' c g := funext fun x ↦ varietyFourier_smul e c g x

@[simp, grind =] theorem varietyFourierLinearMap_apply (e : AddChar F ℂ)
    (g : (Fin n → F) → ℂ) : varietyFourierLinearMap (n := n) e g = varietyFourier e g := rfl

end VarietyFourier

section VarietyConv

variable {F : Type*} [AddGroup F] [Fintype F] {n : ℕ}

/-- Discrete additive convolution $(f * g)(m) = \sum_{k \in F^n} f(k)\,g(m - k)$ on $F^n$. -/
def varietyConv (f g : (Fin n → F) → ℂ) (m : Fin n → F) : ℂ :=
  ∑ k : Fin n → F, f k * g (m - k)

theorem varietyConv_def (f g : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyConv f g m = ∑ k : Fin n → F, f k * g (m - k) := rfl

@[simp] theorem varietyConv_zero_left (g : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyConv 0 g m = 0 := by simp [varietyConv]

@[simp] theorem varietyConv_zero_right (f : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyConv f 0 m = 0 := by simp [varietyConv]

@[simp] theorem varietyConv_add_left (f₁ f₂ g : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyConv (f₁ + f₂) g m = varietyConv f₁ g m + varietyConv f₂ g m := by
  simp only [varietyConv, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem varietyConv_add_right (f g₁ g₂ : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyConv f (g₁ + g₂) m = varietyConv f g₁ m + varietyConv f g₂ m := by
  simp only [varietyConv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem varietyConv_smul_left (c : ℂ) (f g : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyConv (c • f) g m = c * varietyConv f g m := by
  simp only [varietyConv, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem varietyConv_smul_right (c : ℂ) (f g : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyConv f (c • g) m = c * varietyConv f g m := by
  simp only [varietyConv, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- Right convolution $g \mapsto g * K$ as a `ℂ`-linear map on $F^n \to \mathbb{C}$. -/
def varietyConvRightLinearMap (K : (Fin n → F) → ℂ) :
    ((Fin n → F) → ℂ) →ₗ[ℂ] ((Fin n → F) → ℂ) where
  toFun g := varietyConv g K
  map_add' g₁ g₂ := funext fun m ↦ varietyConv_add_left g₁ g₂ K m
  map_smul' c g := funext fun m ↦ varietyConv_smul_left c g K m

@[simp, grind =] theorem varietyConvRightLinearMap_apply (K g : (Fin n → F) → ℂ) :
    varietyConvRightLinearMap K g = varietyConv g K := rfl

end VarietyConv

/-- The discrete Fourier transform on $F^n$ converts additive convolution into pointwise
multiplication: $\widehat{f * g}(x) = \widehat{f}(x)\,\widehat{g}(x)$. -/
theorem varietyFourier_varietyConv {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    (e : AddChar F ℂ) (f g : (Fin n → F) → ℂ) (x : Fin n → F) :
    varietyFourier e (varietyConv f g) x = varietyFourier e f x * varietyFourier e g x := by
  simp only [varietyFourier, varietyConv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight k) _ _ fun m ↦ ?_
  have hdot : -(dotProd m x) = -(dotProd k x) + -(dotProd (m - k) x) := by
    rw [dotProd_sub_left]; ring
  simp only [Equiv.subRight_apply, hdot, e.map_add_eq_mul]; ring

section VarietyExt

variable {F : Type*} [CommRing F] {n : ℕ}

/-- Variety Fourier extension operator
$(f\,d\sigma_V)^\vee(m) = |V|^{-1} \sum_{x \in V} f(x)\,e(m \cdot x)$ on $F^n$. -/
noncomputable def varietyExt (e : AddChar F ℂ) (V : Finset (Fin n → F))
    (f : (Fin n → F) → ℂ) (m : Fin n → F) : ℂ :=
  (V.card : ℂ)⁻¹ * ∑ x ∈ V, f x * e (dotProd m x)

theorem varietyExt_def (e : AddChar F ℂ) (V : Finset (Fin n → F))
    (f : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyExt e V f m = (V.card : ℂ)⁻¹ * ∑ x ∈ V, f x * e (dotProd m x) := rfl

@[simp] theorem varietyExt_zero (e : AddChar F ℂ) (V : Finset (Fin n → F)) (m : Fin n → F) :
    varietyExt e V (0 : (Fin n → F) → ℂ) m = 0 := by simp [varietyExt]

@[simp] theorem varietyExt_add (e : AddChar F ℂ) (V : Finset (Fin n → F))
    (f g : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyExt e V (f + g) m = varietyExt e V f m + varietyExt e V g m := by
  simp only [varietyExt, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

@[simp] theorem varietyExt_sub (e : AddChar F ℂ) (V : Finset (Fin n → F))
    (f g : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyExt e V (f - g) m = varietyExt e V f m - varietyExt e V g m := by
  simp only [varietyExt, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

@[simp] theorem varietyExt_neg (e : AddChar F ℂ) (V : Finset (Fin n → F))
    (f : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyExt e V (-f) m = -varietyExt e V f m := by
  simp only [varietyExt, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

@[simp] theorem varietyExt_smul (e : AddChar F ℂ) (V : Finset (Fin n → F)) (c : ℂ)
    (f : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyExt e V (c • f) m = c * varietyExt e V f m := by
  simp only [varietyExt, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem varietyExt_congr_on (e : AddChar F ℂ) (V : Finset (Fin n → F))
    {f g : (Fin n → F) → ℂ} (h : ∀ x ∈ V, f x = g x) (m : Fin n → F) :
    varietyExt e V f m = varietyExt e V g m :=
  congrArg ((V.card : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun x hx ↦ by rw [h x hx])

theorem varietyExt_one_zero (e : AddChar F ℂ) {V : Finset (Fin n → F)} (hV : V.Nonempty) :
    varietyExt e V 1 0 = 1 := by
  simp only [varietyExt, Pi.one_apply, dotProd_zero_left, AddChar.map_zero_eq_one, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hV.card_pos.ne')

theorem star_varietyExt_one [Finite F] (e : AddChar F ℂ) (V : Finset (Fin n → F))
    (m : Fin n → F) : star (varietyExt e V 1 m) = varietyExt e V 1 (-m) := by
  rw [varietyExt, varietyExt, star_mul, star_sum, mul_comm, Complex.star_def, map_inv₀,
    map_natCast]
  refine congrArg ((V.card : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Pi.one_apply, one_mul, one_mul, ← Complex.star_def, star_addChar_eq_neg, dotProd_neg_left]

/-- The variety extension operator `varietyExt e V` as a `ℂ`-linear map. -/
noncomputable def varietyExtLinearMap (e : AddChar F ℂ) (V : Finset (Fin n → F)) :
    ((Fin n → F) → ℂ) →ₗ[ℂ] ((Fin n → F) → ℂ) where
  toFun := varietyExt e V
  map_add' f g := funext fun m ↦ varietyExt_add e V f g m
  map_smul' c f := funext fun m ↦ varietyExt_smul e V c f m

@[simp, grind =] theorem varietyExtLinearMap_apply (e : AddChar F ℂ) (V : Finset (Fin n → F))
    (f : (Fin n → F) → ℂ) : varietyExtLinearMap e V f = varietyExt e V f := rfl

end VarietyExt

/-! ### 2. Extended `L^p` Norms, Measure Bridge, and Best Constants -/

section ExtendedLpNorms

/-- Extended $L^r(\alpha, dm)$ norm on a finite type $\alpha$ equipped with counting measure,
with $L^\infty$ given by $\max_{m \in \alpha} |g(m)|$ and $L^0$ normalized to $0$. -/
noncomputable def ambientLpNorm {α : Type*} [Fintype α] (r : ℝ≥0∞) (g : α → ℂ) : ℝ :=
  if r = 0 then 0
  else if r = ⊤ then (((Finset.univ : Finset α).sup (fun m ↦ ‖g m‖₊) : ℝ≥0) : ℝ)
  else ffLpNorm r.toReal g

section AmbientLpNormAPI

variable {α : Type*} [Fintype α]

theorem ambientLpNorm_def (r : ℝ≥0∞) (g : α → ℂ) :
    ambientLpNorm r g =
      if r = 0 then 0
      else if r = ⊤ then (((Finset.univ : Finset α).sup (fun m ↦ ‖g m‖₊) : ℝ≥0) : ℝ)
      else ffLpNorm r.toReal g := rfl

@[simp] theorem ambientLpNorm_zero_exp (g : α → ℂ) : ambientLpNorm 0 g = 0 := by
  simp [ambientLpNorm]

@[simp] theorem ambientLpNorm_top (g : α → ℂ) :
    ambientLpNorm ⊤ g = (((Finset.univ : Finset α).sup (fun m ↦ ‖g m‖₊) : ℝ≥0) : ℝ) := by
  simp [ambientLpNorm]

theorem ambientLpNorm_ofReal {r : ℝ} (hr : 0 < r) (g : α → ℂ) :
    ambientLpNorm (ENNReal.ofReal r) g = ffLpNorm r g := by
  simp [ambientLpNorm, ENNReal.ofReal_ne_zero_iff.mpr hr, ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]

theorem ambientLpNorm_eq_ffLpNorm {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ⊤) (g : α → ℂ) :
    ambientLpNorm r g = ffLpNorm r.toReal g := by simp [ambientLpNorm, hr0, hrtop]

theorem ambientLpNorm_nonneg (r : ℝ≥0∞) (g : α → ℂ) : 0 ≤ ambientLpNorm r g := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · by_cases hrtop : r = ⊤
    · subst hrtop; simp
    · rw [ambientLpNorm_eq_ffLpNorm hr0 hrtop]; exact ffLpNorm_nonneg _ _

@[simp] theorem ambientLpNorm_zero (r : ℝ≥0∞) : ambientLpNorm r (0 : α → ℂ) = 0 := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · by_cases hrtop : r = ⊤
    · subst hrtop; simp
    · rw [ambientLpNorm_eq_ffLpNorm hr0 hrtop]
      exact ffLpNorm_zero (ENNReal.toReal_pos hr0 hrtop).ne'

theorem norm_le_ambientLpNorm {r : ℝ≥0∞} (hr0 : r ≠ 0) (g : α → ℂ) (m : α) :
    ‖g m‖ ≤ ambientLpNorm r g := by
  by_cases hrtop : r = ⊤
  · subst hrtop
    rw [ambientLpNorm_top]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun x ↦ ‖g x‖₊) (Finset.mem_univ m))
  · rw [ambientLpNorm_eq_ffLpNorm hr0 hrtop]
    exact norm_le_ffLpNorm (ENNReal.toReal_pos hr0 hrtop) g m

theorem ambientLpNorm_top_le_iff (g : α → ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ambientLpNorm ⊤ g ≤ M ↔ ∀ m : α, ‖g m‖ ≤ M := by
  rw [ambientLpNorm_top]
  refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · exact (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ m))).trans h
  · have hnn : (Finset.univ : Finset α).sup (fun m ↦ ‖g m‖₊) ≤ M.toNNReal :=
      Finset.sup_le fun m _ ↦ by rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM]; exact h m
    exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal M hM)

theorem ambientLpNorm_one (g : α → ℂ) : ambientLpNorm 1 g = ∑ m : α, ‖g m‖ := by
  rw [ambientLpNorm_eq_ffLpNorm one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, ffLpNorm_one]

theorem ambientLpNorm_two_sq (g : α → ℂ) : ambientLpNorm 2 g ^ 2 = ∑ m : α, ‖g m‖ ^ 2 := by
  rw [ambientLpNorm_eq_ffLpNorm (by norm_num) (by simp), ENNReal.toReal_ofNat, ffLpNorm_two_sq]

theorem ambientLpNorm_rpow {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ⊤) (g : α → ℂ) :
    ambientLpNorm r g ^ r.toReal = ∑ m : α, ‖g m‖ ^ r.toReal := by
  rw [ambientLpNorm_eq_ffLpNorm hr0 hrtop, ffLpNorm_rpow (ENNReal.toReal_pos hr0 hrtop).ne']

theorem ambientLpNorm_indicator [DecidableEq α] {r : ℝ≥0∞} (hr0 : r ≠ 0) {S : Finset α}
    (hS : S.Nonempty) :
    ambientLpNorm r (fun m ↦ if m ∈ S then (1 : ℂ) else 0) = (S.card : ℝ) ^ (r⁻¹).toReal := by
  by_cases hrtop : r = ⊤
  · subst hrtop
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
    refine le_antisymm
      ((ambientLpNorm_top_le_iff _ zero_le_one).mpr fun m ↦ by split_ifs <;> simp) ?_
    rcases hS with ⟨m₀, hm₀⟩
    have h1 : (1 : ℝ) = ‖if m₀ ∈ S then (1 : ℂ) else 0‖ := by simp [hm₀]
    exact h1 ▸ norm_le_ambientLpNorm ENNReal.top_ne_zero
      (fun m ↦ if m ∈ S then (1 : ℂ) else 0) m₀
  · rw [ambientLpNorm_eq_ffLpNorm hr0 hrtop, ffLpNorm_def, ENNReal.toReal_inv, one_div]
    congr 1
    have hsum : ∑ m : α, ‖if m ∈ S then (1 : ℂ) else 0‖ ^ r.toReal =
        ∑ m : α, if m ∈ S then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp [(ENNReal.toReal_pos hr0 hrtop).ne']
    rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem ambientLpNorm_anti_exp {r₁ r₂ : ℝ≥0∞} (hr₂ : 1 ≤ r₂) (hle : r₂ ≤ r₁) (g : α → ℂ) :
    ambientLpNorm r₁ g ≤ ambientLpNorm r₂ g := by
  have hr₂0 : r₂ ≠ 0 := (zero_lt_one.trans_le hr₂).ne'
  have hr₁0 : r₁ ≠ 0 := (zero_lt_one.trans_le (hr₂.trans hle)).ne'
  by_cases hr₁top : r₁ = ⊤
  · subst hr₁top
    exact (ambientLpNorm_top_le_iff _ (ambientLpNorm_nonneg _ _)).mpr (norm_le_ambientLpNorm hr₂0 g)
  · have hr₂top : r₂ ≠ ⊤ := ne_top_of_le_ne_top hr₁top hle
    have hpos₂ : 0 < r₂.toReal := ENNReal.toReal_pos hr₂0 hr₂top
    have hpos₁ : 0 < r₁.toReal := ENNReal.toReal_pos hr₁0 hr₁top
    have hr_le : r₂.toReal ≤ r₁.toReal := ENNReal.toReal_mono hr₁top hle
    have hpow : ∑ m : α, ‖g m‖ ^ r₁.toReal ≤ ambientLpNorm r₂ g ^ r₁.toReal := by
      calc
        ∑ m : α, ‖g m‖ ^ r₁.toReal
          = ∑ m : α, ‖g m‖ ^ (r₁.toReal - r₂.toReal) * ‖g m‖ ^ r₂.toReal :=
            Finset.sum_congr rfl fun m _ ↦ by
              by_cases hm : g m = 0
              · simp [hm, hpos₁.ne', hpos₂.ne']
              · rw [← Real.rpow_add (norm_pos_iff.mpr hm), sub_add_cancel]
        _ ≤ ∑ m : α, ambientLpNorm r₂ g ^ (r₁.toReal - r₂.toReal) * ‖g m‖ ^ r₂.toReal :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) (norm_le_ambientLpNorm hr₂0 g m)
                (sub_nonneg.mpr hr_le))
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ambientLpNorm r₂ g ^ (r₁.toReal - r₂.toReal) * ambientLpNorm r₂ g ^ r₂.toReal := by
            rw [← Finset.mul_sum, ← ambientLpNorm_rpow hr₂0 hr₂top]
        _ = ambientLpNorm r₂ g ^ r₁.toReal := by
            rcases eq_or_lt_of_le (ambientLpNorm_nonneg r₂ g) with h0 | hpos
            · rw [← h0, Real.zero_rpow hpos₁.ne', Real.zero_rpow hpos₂.ne', mul_zero]
            · rw [← Real.rpow_add hpos, sub_add_cancel]
    calc
      ambientLpNorm r₁ g
        = (ambientLpNorm r₁ g ^ r₁.toReal) ^ (1 / r₁.toReal) := by
          rw [← Real.rpow_mul (ambientLpNorm_nonneg _ _), mul_one_div_cancel hpos₁.ne',
            Real.rpow_one]
      _ ≤ (ambientLpNorm r₂ g ^ r₁.toReal) ^ (1 / r₁.toReal) := by
          rw [ambientLpNorm_rpow hr₁0 hr₁top]
          exact Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hpow (div_nonneg zero_le_one hpos₁.le)
      _ = ambientLpNorm r₂ g := by
          rw [← Real.rpow_mul (ambientLpNorm_nonneg _ _), mul_one_div_cancel hpos₁.ne',
            Real.rpow_one]

end AmbientLpNormAPI

/-- Extended $L^p(V, d\sigma_V)$ norm on a finite subset $V \subseteq F^n$ equipped with
normalized surface probability measure $d\sigma_V$, with $L^\infty$ given by
$\max_{x \in V} |f(x)|$ and $L^0$ normalized to $0$. -/
noncomputable def varietyLpNorm {F : Type*} {n : ℕ}
    (V : Finset (Fin n → F)) (p : ℝ≥0∞) (f : (Fin n → F) → ℂ) : ℝ :=
  if p = 0 then 0
  else if p = ⊤ then ((V.sup (fun x ↦ ‖f x‖₊) : ℝ≥0) : ℝ)
  else ((V.card : ℝ)⁻¹ * ∑ x ∈ V, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal)

section VarietyLpNormAPI

variable {F : Type*} {n : ℕ}

theorem varietyLpNorm_def (V : Finset (Fin n → F)) (p : ℝ≥0∞) (f : (Fin n → F) → ℂ) :
    varietyLpNorm V p f =
      if p = 0 then 0
      else if p = ⊤ then ((V.sup (fun x ↦ ‖f x‖₊) : ℝ≥0) : ℝ)
      else ((V.card : ℝ)⁻¹ * ∑ x ∈ V, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) := rfl

@[simp] theorem varietyLpNorm_zero_exp (V : Finset (Fin n → F)) (f : (Fin n → F) → ℂ) :
    varietyLpNorm V 0 f = 0 := by simp [varietyLpNorm]

@[simp] theorem varietyLpNorm_top (V : Finset (Fin n → F)) (f : (Fin n → F) → ℂ) :
    varietyLpNorm V ⊤ f = ((V.sup (fun x ↦ ‖f x‖₊) : ℝ≥0) : ℝ) := by simp [varietyLpNorm]

theorem varietyLpNorm_ofReal (V : Finset (Fin n → F)) {p : ℝ} (hp : 0 < p)
    (f : (Fin n → F) → ℂ) :
    varietyLpNorm V (ENNReal.ofReal p) f = ((V.card : ℝ)⁻¹ * ∑ x ∈ V, ‖f x‖ ^ p) ^ (1 / p) := by
  simp [varietyLpNorm, ENNReal.ofReal_ne_zero_iff.mpr hp, ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]

theorem varietyLpNorm_eq_real (V : Finset (Fin n → F)) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (f : (Fin n → F) → ℂ) :
    varietyLpNorm V p f = ((V.card : ℝ)⁻¹ * ∑ x ∈ V, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal) := by
  simp [varietyLpNorm, hp0, hptop]

theorem varietyLpNorm_nonneg (V : Finset (Fin n → F)) (p : ℝ≥0∞) (f : (Fin n → F) → ℂ) :
    0 ≤ varietyLpNorm V p f := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hptop : p = ⊤
    · subst hptop; simp
    · rw [varietyLpNorm_eq_real V hp0 hptop]
      exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) _

@[simp] theorem varietyLpNorm_zero (V : Finset (Fin n → F)) (p : ℝ≥0∞) :
    varietyLpNorm V p (0 : (Fin n → F) → ℂ) = 0 := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hptop : p = ⊤
    · subst hptop; simp
    · rw [varietyLpNorm_eq_real V hp0 hptop]
      have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      simp [Real.zero_rpow hpos.ne', Real.zero_rpow (inv_ne_zero hpos.ne')]

theorem varietyLpNorm_congr_on (V : Finset (Fin n → F)) (p : ℝ≥0∞) {f g : (Fin n → F) → ℂ}
    (h : ∀ x ∈ V, f x = g x) : varietyLpNorm V p f = varietyLpNorm V p g := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hptop : p = ⊤
    · subst hptop; simp only [varietyLpNorm_top]
      exact congrArg _ (Finset.sup_congr rfl fun x hx ↦ by rw [h x hx])
    · rw [varietyLpNorm_eq_real V hp0 hptop, varietyLpNorm_eq_real V hp0 hptop]
      congr 2; exact Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]

theorem norm_le_varietyLpNorm_top (V : Finset (Fin n → F)) (f : (Fin n → F) → ℂ) {x : Fin n → F}
    (hx : x ∈ V) : ‖f x‖ ≤ varietyLpNorm V ⊤ f := by
  rw [varietyLpNorm_top]; exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y ↦ ‖f y‖₊) hx)

theorem varietyLpNorm_top_le_iff (V : Finset (Fin n → F)) (f : (Fin n → F) → ℂ) {M : ℝ}
    (hM : 0 ≤ M) : varietyLpNorm V ⊤ f ≤ M ↔ ∀ x ∈ V, ‖f x‖ ≤ M := by
  rw [varietyLpNorm_top]
  refine ⟨fun h x hx ↦ (NNReal.coe_le_coe.mpr (Finset.le_sup hx)).trans h, fun h ↦ ?_⟩
  have hnn : V.sup (fun y ↦ ‖f y‖₊) ≤ M.toNNReal :=
    Finset.sup_le fun x hx ↦ by rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM]; exact h x hx
  exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal M hM)

theorem varietyLpNorm_rpow (V : Finset (Fin n → F)) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (f : (Fin n → F) → ℂ) :
    varietyLpNorm V p f ^ p.toReal = (V.card : ℝ)⁻¹ * ∑ x ∈ V, ‖f x‖ ^ p.toReal := by
  rw [varietyLpNorm_eq_real V hp0 hptop,
    ← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)),
    one_div_mul_cancel (ENNReal.toReal_pos hp0 hptop).ne', Real.rpow_one]

theorem varietyLpNorm_two_sq (V : Finset (Fin n → F)) (f : (Fin n → F) → ℂ) :
    varietyLpNorm V 2 f ^ 2 = (V.card : ℝ)⁻¹ * ∑ x ∈ V, ‖f x‖ ^ 2 := by
  simpa [Real.rpow_two] using varietyLpNorm_rpow V (p := 2) (by norm_num) (by simp) f

theorem varietyLpNorm_one (V : Finset (Fin n → F)) (f : (Fin n → F) → ℂ) :
    varietyLpNorm V 1 f = (V.card : ℝ)⁻¹ * ∑ x ∈ V, ‖f x‖ := by
  rw [varietyLpNorm_eq_real V one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one]; simp

theorem varietyLpNorm_of_norm_eq_one_on {V : Finset (Fin n → F)} (hV : V.Nonempty)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) {f : (Fin n → F) → ℂ} (hf : ∀ x ∈ V, ‖f x‖ = 1) :
    varietyLpNorm V p f = 1 := by
  by_cases hptop : p = ⊤
  · subst hptop
    refine le_antisymm ((varietyLpNorm_top_le_iff _ _ zero_le_one).mpr fun x hx ↦ (hf x hx).le) ?_
    rcases hV with ⟨x₀, hx₀⟩
    exact (hf x₀ hx₀).symm ▸ norm_le_varietyLpNorm_top V f hx₀
  · rw [varietyLpNorm_eq_real V hp0 hptop]
    have hsum : ∑ x ∈ V, ‖f x‖ ^ p.toReal = V.card := by
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [hf x hx, Real.one_rpow],
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hV.card_pos.ne'), Real.one_rpow]

theorem varietyLpNorm_const_one {V : Finset (Fin n → F)} (hV : V.Nonempty)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) : varietyLpNorm V p 1 = 1 :=
  varietyLpNorm_of_norm_eq_one_on hV hp0 fun _ _ ↦ by simp

theorem varietyLpNorm_indicator [DecidableEq F] {V H : Finset (Fin n → F)} (hH : H.Nonempty)
    (hHV : H ⊆ V) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    varietyLpNorm V p (fun x ↦ if x ∈ H then (1 : ℂ) else 0) =
      ((H.card : ℝ) / (V.card : ℝ)) ^ (p⁻¹).toReal := by
  by_cases hptop : p = ⊤
  · subst hptop
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
    refine le_antisymm ((varietyLpNorm_top_le_iff _ _ zero_le_one).mpr fun x _ ↦ by
      split_ifs <;> simp) ?_
    rcases hH with ⟨x₀, hx₀⟩
    have h1 : (1 : ℝ) = ‖if x₀ ∈ H then (1 : ℂ) else 0‖ := by simp [hx₀]
    exact h1 ▸ norm_le_varietyLpNorm_top V (fun x ↦ if x ∈ H then (1 : ℂ) else 0) (hHV hx₀)
  · rw [varietyLpNorm_eq_real V hp0 hptop, ENNReal.toReal_inv, one_div]
    have hsum : ∑ x ∈ V, ‖if x ∈ H then (1 : ℂ) else 0‖ ^ p.toReal = H.card := by
      have hite : ∀ x ∈ V, ‖if x ∈ H then (1 : ℂ) else 0‖ ^ p.toReal =
          if x ∈ H then (1 : ℝ) else 0 := fun x _ ↦ by
        split_ifs <;> simp [(ENNReal.toReal_pos hp0 hptop).ne']
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hHV,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, inv_mul_eq_div]

end VarietyLpNormAPI

section MeasureBridge

open MeasureTheory

/-- Normalized surface probability measure $d\sigma_V = |V|^{-1} \sum_{x \in V} \delta_x$
on a subset $V \subseteq F^n$. -/
noncomputable def varietySurfaceMeasure {F : Type*} {n : ℕ}
    [m : MeasurableSpace (Fin n → F)] (V : Finset (Fin n → F)) : Measure (Fin n → F) :=
  (V.card : ℝ≥0∞)⁻¹ • ∑ x ∈ V, Measure.dirac x

theorem isProbabilityMeasure_varietySurfaceMeasure {F : Type*} {n : ℕ}
    [m : MeasurableSpace (Fin n → F)] {V : Finset (Fin n → F)} (hV : V.Nonempty) :
    IsProbabilityMeasure (varietySurfaceMeasure V) := by
  refine ⟨?_⟩
  rw [varietySurfaceMeasure, smul_apply, smul_eq_mul]
  have hsum : (∑ x ∈ V, (Measure.dirac x : Measure (Fin n → F))) Set.univ = V.card := by
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hV.card_pos.ne') (ENNReal.natCast_ne_top _)

private lemma ofReal_rpow_norm_eq {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖z‖ₑ ^ r = ENNReal.ofReal (‖z‖ ^ r) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hr.le]

theorem ofReal_ambientLpNorm_eq_eLpNorm {α : Type*} [Fintype α]
    [mα : MeasurableSpace α] [MeasurableSingletonClass α]
    (r : ℝ≥0∞) (g : α → ℂ) :
    ENNReal.ofReal (ambientLpNorm r g) = eLpNorm g r Measure.count := by
  have hg : AEStronglyMeasurable g Measure.count := .of_discrete
  by_cases hr0 : r = 0
  · subst hr0; simp [hg]
  · by_cases hrtop : r = ⊤
    · subst hrtop
      rw [ambientLpNorm_top, eLpNorm_exponent_top hg, eLpNormEssSup_count]
      refine le_antisymm ?_ ?_
      · refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [ENNReal.toReal_iSup (fun _ ↦ eNorm_ne_top), ← ambientLpNorm_top,
          ambientLpNorm_top_le_iff _ (Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
        exact fun m ↦ le_trans (by simp)
          (le_ciSup (Finite.bddAbove_range fun i ↦ (‖g i‖ₑ).toReal) m)
      · refine iSup_le fun m ↦ ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (by simpa only [ambientLpNorm_top] using norm_le_ambientLpNorm ENNReal.top_ne_zero g m)
    · have hpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      rw [ambientLpNorm_eq_ffLpNorm hr0 hrtop, ffLpNorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hg, lintegral_count]
      simp_rw [ofReal_rpow_norm_eq hpos]
      rw [tsum_fintype,
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]

theorem ambientLpNorm_eq_toReal_eLpNorm {α : Type*} [Fintype α]
    [mα : MeasurableSpace α] [MeasurableSingletonClass α] (r : ℝ≥0∞) (g : α → ℂ) :
    ambientLpNorm r g = (eLpNorm g r Measure.count).toReal := by
  rw [← ofReal_ambientLpNorm_eq_eLpNorm r g, ENNReal.toReal_ofReal (ambientLpNorm_nonneg r g)]

theorem ambientLpNorm_smul {α : Type*} [Fintype α] (r : ℝ≥0∞) (c : ℂ) (g : α → ℂ) :
    ambientLpNorm r (c • g) = ‖c‖ * ambientLpNorm r g := by
  let _ : MeasurableSpace α := ⊤
  rw [ambientLpNorm_eq_toReal_eLpNorm, ambientLpNorm_eq_toReal_eLpNorm, eLpNorm_const_smul,
    ENNReal.toReal_mul, toReal_eNorm]

theorem ambientLpNorm_add_le {α : Type*} [Fintype α] {r : ℝ≥0∞} (hr : 1 ≤ r) (f g : α → ℂ) :
    ambientLpNorm r (f + g) ≤ ambientLpNorm r f + ambientLpNorm r g := by
  let _ : MeasurableSpace α := ⊤
  have : IsFiniteMeasure (Measure.count : Measure α) := ⟨by simp⟩
  have hf_ne : eLpNorm f r Measure.count ≠ ⊤ := MemLp.of_discrete.eLpNorm_ne_top
  have hg_ne : eLpNorm g r Measure.count ≠ ⊤ := MemLp.of_discrete.eLpNorm_ne_top
  rw [ambientLpNorm_eq_toReal_eLpNorm, ambientLpNorm_eq_toReal_eLpNorm,
    ambientLpNorm_eq_toReal_eLpNorm, ← ENNReal.toReal_add hf_ne hg_ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_ne, hg_ne⟩) (eLpNorm_add_le hr)

theorem ambientLpNorm_mono_norm {α : Type*} [Fintype α] (r : ℝ≥0∞) {f g : α → ℂ}
    (h : ∀ m, ‖f m‖ ≤ ‖g m‖) : ambientLpNorm r f ≤ ambientLpNorm r g := by
  let _ : MeasurableSpace α := ⊤
  have : IsFiniteMeasure (Measure.count : Measure α) := ⟨by simp⟩
  rw [ambientLpNorm_eq_toReal_eLpNorm, ambientLpNorm_eq_toReal_eLpNorm]
  exact ENNReal.toReal_mono MemLp.of_discrete.eLpNorm_ne_top
    (eLpNorm_mono_eNorm .of_discrete fun m ↦ by
      simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (h m))

@[simp] theorem ambientLpNorm_neg {α : Type*} [Fintype α] (r : ℝ≥0∞) (g : α → ℂ) :
    ambientLpNorm r (-g) = ambientLpNorm r g := by
  simpa using ambientLpNorm_smul r (-1) g

private lemma ae_varietySurfaceMeasure_iff {F : Type*} {n : ℕ}
    [m : MeasurableSpace (Fin n → F)] [MeasurableSingletonClass (Fin n → F)]
    (V : Finset (Fin n → F)) (P : (Fin n → F) → Prop) :
    (∀ᵐ x ∂(varietySurfaceMeasure V), P x) ↔ ∀ x ∈ V, P x := by
  have hc : (V.card : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  rw [varietySurfaceMeasure, Measure.ae_ennreal_smul_measure_eq hc, ae_finsetSum_measure_iff]
  simp [ae_dirac_eq]

theorem aestronglyMeasurable_varietySurfaceMeasure {F : Type*} {n : ℕ}
    [m : MeasurableSpace (Fin n → F)] [MeasurableSingletonClass (Fin n → F)]
    {V : Finset (Fin n → F)} (f : (Fin n → F) → ℂ) :
    AEStronglyMeasurable f (varietySurfaceMeasure V) := by
  classical
  let g : (Fin n → F) → ℂ := ∑ y ∈ V, fun x ↦ if x = y then f y else 0
  have hg_sm : StronglyMeasurable g := Finset.stronglyMeasurable_sum V fun y _ ↦
    StronglyMeasurable.ite (measurableSet_singleton y) stronglyMeasurable_const
      stronglyMeasurable_const
  have hae : g =ᵐ[varietySurfaceMeasure V] f := by
    rw [Filter.EventuallyEq, ae_varietySurfaceMeasure_iff V]
    intro x hx; simp only [g, Finset.sum_apply, Finset.sum_ite_eq, hx, ↓reduceIte]
  exact hg_sm.aestronglyMeasurable.congr hae

theorem ofReal_varietyLpNorm_eq_eLpNorm {F : Type*} {n : ℕ}
    [m : MeasurableSpace (Fin n → F)] [MeasurableSingletonClass (Fin n → F)]
    {V : Finset (Fin n → F)} (hV : V.Nonempty) (p : ℝ≥0∞) (f : (Fin n → F) → ℂ) :
    ENNReal.ofReal (varietyLpNorm V p f) = eLpNorm f p (varietySurfaceMeasure V) := by
  have hf : AEStronglyMeasurable f (varietySurfaceMeasure V) :=
    aestronglyMeasurable_varietySurfaceMeasure f
  by_cases hp0 : p = 0
  · subst hp0; simp [hf]
  · by_cases hptop : p = ⊤
    · subst hptop
      rw [varietyLpNorm_top, eLpNorm_exponent_top hf]
      refine le_antisymm ?_ ?_
      · have hae : ∀ x ∈ V, ‖f x‖ₑ ≤ eLpNormEssSup f (varietySurfaceMeasure V) :=
          (ae_varietySurfaceMeasure_iff V _).mp (eNorm_ae_le_eLpNormEssSup f _)
        have hlt : eLpNormEssSup f (varietySurfaceMeasure V) ≠ ⊤ := by
          refine ne_of_lt (lt_of_le_of_lt (eLpNormEssSup_le_of_ae_eNorm_bound
            (C := V.sup (fun x ↦ ‖f x‖ₑ)) ?_) ?_)
          · change ∀ᵐ x ∂varietySurfaceMeasure V, ‖f x‖ₑ ≤ V.sup (fun y ↦ ‖f y‖ₑ)
            rw [ae_varietySurfaceMeasure_iff V]
            exact fun x hx ↦ Finset.le_sup (f := fun y ↦ ‖f y‖ₑ) hx
          · rw [Finset.sup_lt_iff ENNReal.zero_lt_top]; exact fun _ _ ↦ eNorm_lt_top
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [← varietyLpNorm_top, varietyLpNorm_top_le_iff _ _ ENNReal.toReal_nonneg]
        exact fun x hx ↦ le_trans (by simp) (ENNReal.toReal_mono hlt (hae x hx))
      · rw [eLpNormEssSup_eq_essSup_eNorm]
        refine essSup_le_of_ae_le _ ?_
        change ∀ᵐ x ∂varietySurfaceMeasure V, _
        rw [ae_varietySurfaceMeasure_iff V]
        intro x hx; dsimp only; rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (by simpa only [varietyLpNorm_top] using norm_le_varietyLpNorm_top V f hx)
    · have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [varietyLpNorm_eq_real V hp0 hptop,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf,
        varietySurfaceMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
      simp_rw [lintegral_dirac, ofReal_rpow_norm_eq hpos]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hV.card_pos),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)]

theorem varietyLpNorm_eq_toReal_eLpNorm {F : Type*} {n : ℕ}
    [m : MeasurableSpace (Fin n → F)] [MeasurableSingletonClass (Fin n → F)]
    {V : Finset (Fin n → F)} (hV : V.Nonempty) (p : ℝ≥0∞) (f : (Fin n → F) → ℂ) :
    varietyLpNorm V p f = (eLpNorm f p (varietySurfaceMeasure V)).toReal := by
  rw [← ofReal_varietyLpNorm_eq_eLpNorm hV p f, ENNReal.toReal_ofReal (varietyLpNorm_nonneg V p f)]

theorem varietyLpNorm_mono_exp {F : Type*} {n : ℕ}
    {V : Finset (Fin n → F)} (hV : V.Nonempty) {p₁ p₂ : ℝ≥0∞} (hle : p₂ ≤ p₁)
    (f : (Fin n → F) → ℂ) : varietyLpNorm V p₂ f ≤ varietyLpNorm V p₁ f := by
  let _ : MeasurableSpace (Fin n → F) := ⊤
  have : IsProbabilityMeasure (varietySurfaceMeasure V) :=
    isProbabilityMeasure_varietySurfaceMeasure hV
  rw [← ENNReal.ofReal_le_ofReal_iff (varietyLpNorm_nonneg V p₁ f),
    ofReal_varietyLpNorm_eq_eLpNorm hV p₂ f, ofReal_varietyLpNorm_eq_eLpNorm hV p₁ f]
  exact eLpNorm_le_eLpNorm_of_exponent_le hle

end MeasureBridge

section BestConstants

variable {F : Type*} [CommRing F] [Fintype F] {n : ℕ}

/-- Optimal extension constant $R^*_V(p \to r)$: the infimum of $C \ge 0$ such that
$\|(f\,d\sigma_V)^\vee\|_{L^r(F^n)} \le C\,\|f\|_{L^p(V, d\sigma_V)}$ for all $f$. -/
noncomputable def extensionBestConst (e : AddChar F ℂ) (V : Finset (Fin n → F))
    (p r : ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ f : (Fin n → F) → ℂ,
    ambientLpNorm r (varietyExt e V f) ≤ C * varietyLpNorm V p f}

/-- Optimal restriction constant $R_V(a \to b)$: the infimum of $C \ge 0$ such that
$\|\widehat{g}\|_{L^b(V, d\sigma_V)} \le C\,\|g\|_{L^a(F^n)}$ for all $g$. -/
noncomputable def restrictionBestConst (e : AddChar F ℂ) (V : Finset (Fin n → F))
    (a b : ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ g : (Fin n → F) → ℂ,
    varietyLpNorm V b (varietyFourier e g) ≤ C * ambientLpNorm a g}

theorem extensionBestConst_def (e : AddChar F ℂ) (V : Finset (Fin n → F)) (p r : ℝ≥0∞) :
    extensionBestConst e V p r =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ f : (Fin n → F) → ℂ,
        ambientLpNorm r (varietyExt e V f) ≤ C * varietyLpNorm V p f} := rfl

theorem restrictionBestConst_def (e : AddChar F ℂ) (V : Finset (Fin n → F)) (a b : ℝ≥0∞) :
    restrictionBestConst e V a b =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ g : (Fin n → F) → ℂ,
        varietyLpNorm V b (varietyFourier e g) ≤ C * ambientLpNorm a g} := rfl

theorem extensionBestConst_nonneg (e : AddChar F ℂ) (V : Finset (Fin n → F)) (p r : ℝ≥0∞) :
    0 ≤ extensionBestConst e V p r := Real.sInf_nonneg fun _ h ↦ h.1

theorem restrictionBestConst_nonneg (e : AddChar F ℂ) (V : Finset (Fin n → F)) (a b : ℝ≥0∞) :
    0 ≤ restrictionBestConst e V a b := Real.sInf_nonneg fun _ h ↦ h.1

private lemma le_sInf_mul_of_witness_bound {X : Type*} {L R : X → ℝ} (hR : ∀ x, 0 ≤ R x)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, L x ≤ M * R x) (x : X) :
    L x ≤ sInf {C : ℝ | 0 ≤ C ∧ ∀ y, L y ≤ C * R y} * R x := by
  let S := {C : ℝ | 0 ≤ C ∧ ∀ y, L y ≤ C * R y}
  have hS_ne : S.Nonempty := ⟨M, hM, hbound⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hden : 0 < R x + 1 := by linarith [hR x]
  have hlt : sInf S < sInf S + ε / (R x + 1) := by linarith [div_pos hε hden]
  obtain ⟨C, hC, hClt⟩ := exists_lt_of_csInf_lt hS_ne hlt
  have h1 : ε / (R x + 1) * R x ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith [hε]
  calc
    L x ≤ C * R x := hC.2 x
    _ ≤ (sInf S + ε / (R x + 1)) * R x := mul_le_mul_of_nonneg_right hClt.le (hR x)
    _ ≤ sInf S * R x + ε := by rw [add_mul]; linarith

private lemma varietyExt_trivial_bound (e : AddChar F ℂ) {V : Finset (Fin n → F)}
    (hV : V.Nonempty) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (f : (Fin n → F) → ℂ) :
    ambientLpNorm r (varietyExt e V f) ≤ (Fintype.card F : ℝ) ^ n * varietyLpNorm V p f := by
  have hpoint : ∀ m : Fin n → F, ‖varietyExt e V f m‖ ≤ varietyLpNorm V p f := fun m ↦ by
    calc
      ‖varietyExt e V f m‖
        ≤ (V.card : ℝ)⁻¹ * ∑ x ∈ V, ‖f x‖ := by
          rw [varietyExt_def, norm_mul, norm_inv, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
          exact Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_addChar_eq_one, mul_one]
      _ = varietyLpNorm V 1 f := (varietyLpNorm_one V f).symm
      _ ≤ varietyLpNorm V p f := varietyLpNorm_mono_exp hV hp f
  have hcard : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ n :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  by_cases hrtop : r = ⊤
  · subst hrtop
    exact ((ambientLpNorm_top_le_iff _ (varietyLpNorm_nonneg _ _ _)).mpr hpoint).trans
      (le_mul_of_one_le_left (varietyLpNorm_nonneg _ _ _) hcard)
  · have hpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
    have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr
    rw [ambientLpNorm_eq_ffLpNorm hr0 hrtop, ffLpNorm_def]
    calc
      (∑ m : Fin n → F, ‖varietyExt e V f m‖ ^ r.toReal) ^ (1 / r.toReal)
        ≤ (∑ _m : Fin n → F, varietyLpNorm V p f ^ r.toReal) ^ (1 / r.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.sum_le_sum fun m _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hpoint m) hpos.le)
            (by positivity)
      _ = ((Fintype.card F : ℝ) ^ n) ^ (1 / r.toReal) * varietyLpNorm V p f := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_nonneg (varietyLpNorm_nonneg _ _ _) _),
            ← Real.rpow_mul (varietyLpNorm_nonneg _ _ _), mul_one_div_cancel hpos.ne',
            Real.rpow_one]
      _ ≤ (Fintype.card F : ℝ) ^ n * varietyLpNorm V p f :=
          mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hcard
            (div_le_one_of_le₀ hr1 (by positivity))).trans_eq (Real.rpow_one _))
            (varietyLpNorm_nonneg _ _ _)

private lemma varietyFourier_trivial_bound (e : AddChar F ℂ) (V : Finset (Fin n → F))
    {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) (g : (Fin n → F) → ℂ) :
    varietyLpNorm V b (varietyFourier e g) ≤ (Fintype.card F : ℝ) ^ n * ambientLpNorm a g := by
  classical
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have hpoint : ∀ x : Fin n → F,
      ‖varietyFourier e g x‖ ≤ (Fintype.card F : ℝ) ^ n * ambientLpNorm a g := fun x ↦ by
    calc
      ‖varietyFourier e g x‖ ≤ ∑ m : Fin n → F, ‖g m‖ := by
        rw [varietyFourier_def]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ by
          rw [norm_mul, norm_addChar_eq_one, mul_one])
      _ ≤ ∑ _m : Fin n → F, ambientLpNorm a g :=
          Finset.sum_le_sum fun m _ ↦ norm_le_ambientLpNorm ha0 g m
      _ = (Fintype.card F : ℝ) ^ n * ambientLpNorm a g := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow]
  have hb0 : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  by_cases hV : V.Nonempty
  · refine (varietyLpNorm_mono_exp hV le_top _).trans ?_
    rw [varietyLpNorm_top_le_iff _ _ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (ambientLpNorm_nonneg _ _))]
    exact fun x _ ↦ hpoint x
  · rw [Finset.not_nonempty_iff_eq_empty.mp hV]
    by_cases hbtop : b = ⊤
    · subst hbtop
      simp only [varietyLpNorm_top, Finset.sup_empty, bot_eq_zero', NNReal.coe_zero]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (ambientLpNorm_nonneg a g)
    · rw [varietyLpNorm_eq_real ∅ hb0 hbtop]
      simp only [Finset.card_empty, Nat.cast_zero, inv_zero, Finset.sum_empty, mul_zero,
        Real.zero_rpow (one_div_ne_zero (ENNReal.toReal_pos hb0 hbtop).ne')]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (ambientLpNorm_nonneg a g)

theorem ambientLpNorm_varietyExt_le_extensionBestConst (e : AddChar F ℂ)
    {V : Finset (Fin n → F)} (hV : V.Nonempty) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (f : (Fin n → F) → ℂ) :
    ambientLpNorm r (varietyExt e V f) ≤ extensionBestConst e V p r * varietyLpNorm V p f :=
  le_sInf_mul_of_witness_bound (varietyLpNorm_nonneg V p) (pow_nonneg (Nat.cast_nonneg _) _)
    (varietyExt_trivial_bound e hV hp hr) f

theorem extensionBestConst_le_iff (e : AddChar F ℂ) {V : Finset (Fin n → F)} (hV : V.Nonempty)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) {C : ℝ} (hC : 0 ≤ C) :
    extensionBestConst e V p r ≤ C ↔
      ∀ f : (Fin n → F) → ℂ, ambientLpNorm r (varietyExt e V f) ≤ C * varietyLpNorm V p f :=
  ⟨fun h f ↦ (ambientLpNorm_varietyExt_le_extensionBestConst e hV hp hr f).trans
    (mul_le_mul_of_nonneg_right h (varietyLpNorm_nonneg V p f)),
    fun h ↦ csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hC, h⟩⟩

theorem le_extensionBestConst_of_witness (e : AddChar F ℂ) {V : Finset (Fin n → F)}
    (hV : V.Nonempty) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (f : (Fin n → F) → ℂ) {c : ℝ}
    (hc : c * varietyLpNorm V p f ≤ ambientLpNorm r (varietyExt e V f))
    (hf : 0 < varietyLpNorm V p f) : c ≤ extensionBestConst e V p r :=
  le_of_mul_le_mul_right (hc.trans (ambientLpNorm_varietyExt_le_extensionBestConst e hV hp hr f)) hf

theorem varietyLpNorm_varietyFourier_le_restrictionBestConst (e : AddChar F ℂ)
    (V : Finset (Fin n → F)) {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) (g : (Fin n → F) → ℂ) :
    varietyLpNorm V b (varietyFourier e g) ≤ restrictionBestConst e V a b * ambientLpNorm a g :=
  le_sInf_mul_of_witness_bound (ambientLpNorm_nonneg a) (pow_nonneg (Nat.cast_nonneg _) _)
    (varietyFourier_trivial_bound e V ha hb) g

theorem restrictionBestConst_le_iff (e : AddChar F ℂ) (V : Finset (Fin n → F))
    {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) {C : ℝ} (hC : 0 ≤ C) :
    restrictionBestConst e V a b ≤ C ↔
      ∀ g : (Fin n → F) → ℂ, varietyLpNorm V b (varietyFourier e g) ≤ C * ambientLpNorm a g :=
  ⟨fun h g ↦ (varietyLpNorm_varietyFourier_le_restrictionBestConst e V ha hb g).trans
    (mul_le_mul_of_nonneg_right h (ambientLpNorm_nonneg a g)),
    fun h ↦ csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hC, h⟩⟩

end BestConstants

end ExtendedLpNorms

/-! ### 3. Paraboloid Coordinate Bridge -/

section ParaboloidBridge

/-- Embedding of `paraboloid F m` into `Fin (m + 1) → F` via `coordSplitEquiv F m`. -/
def paraboloidFinset (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] (m : ℕ) :
    Finset (Fin (m + 1) → F) :=
  (paraboloid F m).map (coordSplitEquiv F m).toEmbedding

theorem paraboloidFinset_def (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] (m : ℕ) :
    paraboloidFinset F m = (paraboloid F m).map (coordSplitEquiv F m).toEmbedding := rfl

@[simp] theorem mem_paraboloidFinset_iff {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {m : ℕ} {x : Fin (m + 1) → F} :
    x ∈ paraboloidFinset F m ↔ (coordSplitEquiv F m).symm x ∈ paraboloid F m := by
  rw [paraboloidFinset, Finset.mem_map]
  exact ⟨by rintro ⟨ξ, hξ, rfl⟩; simpa using hξ,
    fun hx ↦ ⟨(coordSplitEquiv F m).symm x, hx, by simp⟩⟩

@[simp] theorem card_paraboloidFinset (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (m : ℕ) : (paraboloidFinset F m).card = Fintype.card F ^ m := by
  rw [paraboloidFinset, Finset.card_map, card_paraboloid]

theorem paraboloidFinset_nonempty (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (m : ℕ) : (paraboloidFinset F m).Nonempty := by
  rw [← Finset.card_pos, card_paraboloidFinset]; exact pow_pos Fintype.card_pos m

theorem varietyExt_paraboloidFinset_eq {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} (e : AddChar F ℂ) (f : (Fin m → F) × F → ℂ) (x : (Fin m → F) × F) :
    varietyExt e (paraboloidFinset F m) (fun y ↦ f ((coordSplitEquiv F m).symm y))
        (coordSplitEquiv F m x) =
      paraboloidExt e f x := by
  rw [varietyExt_def, paraboloidExt_def, paraboloidFinset, Finset.sum_map,
    Finset.card_map, card_paraboloid]
  have hcard : ((Fintype.card F ^ m : ℕ) : ℂ)⁻¹ = (Fintype.card F : ℂ) ^ (-(m : ℤ)) := by
    rw [Nat.cast_pow, zpow_neg, zpow_natCast]
  rw [hcard]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, dotProd_coordSplitEquiv]

theorem ambientLpNorm_comp_coordSplitEquiv {F : Type*} [Fintype F] {m : ℕ} {r : ℝ} (hr : 0 < r)
    (g : (Fin m → F) × F → ℂ) :
    ambientLpNorm (ENNReal.ofReal r) (fun x ↦ g ((coordSplitEquiv F m).symm x)) =
      ffLpNorm r g := by
  rw [ambientLpNorm_ofReal hr, ffLpNorm_def, ffLpNorm_def]
  exact congrArg (· ^ (1 / r)) (Fintype.sum_equiv (coordSplitEquiv F m).symm _ _ fun _ ↦ rfl)

theorem varietyLpNorm_paraboloidFinset_comp {F : Type*} [CommSemiring F] [Fintype F]
    [DecidableEq F] {m : ℕ} {p : ℝ} (hp : 0 < p) (f : (Fin m → F) × F → ℂ) :
    varietyLpNorm (paraboloidFinset F m) (ENNReal.ofReal p)
        (fun y ↦ f ((coordSplitEquiv F m).symm y)) =
      paraboloidLpNorm p f := by
  rw [varietyLpNorm_ofReal _ hp, paraboloidLpNorm_def, paraboloidFinset, Finset.card_map,
    Finset.sum_map, card_paraboloid]
  have hcard : ((Fintype.card F ^ m : ℕ) : ℝ)⁻¹ = (Fintype.card F : ℝ) ^ (-(m : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg _)]
  rw [hcard]
  congr 2
  exact Finset.sum_congr rfl fun ξ _ ↦ by simp

theorem extensionBestConst_paraboloidFinset_le_iff {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {m : ℕ} (e : AddChar F ℂ) {p r C : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hC : 0 ≤ C) :
    extensionBestConst e (paraboloidFinset F m) (ENNReal.ofReal p) (ENNReal.ofReal r) ≤ C ↔
      ∀ f : (Fin m → F) × F → ℂ, ffLpNorm r (paraboloidExt e f) ≤ C * paraboloidLpNorm p f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [extensionBestConst_le_iff e (paraboloidFinset_nonempty F m)
    (ENNReal.one_le_ofReal.mpr hp) (ENNReal.one_le_ofReal.mpr hr) hC]
  have hbridge : ∀ f : (Fin m → F) × F → ℂ,
      ambientLpNorm (ENNReal.ofReal r)
          (varietyExt e (paraboloidFinset F m) (fun y ↦ f ((coordSplitEquiv F m).symm y))) =
        ffLpNorm r (paraboloidExt e f) := fun f ↦ by
    rw [← ambientLpNorm_comp_coordSplitEquiv hr_pos]
    refine congrArg (ambientLpNorm (ENNReal.ofReal r)) (funext fun y ↦ ?_)
    conv_lhs => rw [← Equiv.apply_symm_apply (coordSplitEquiv F m) y]
    exact varietyExt_paraboloidFinset_eq e f ((coordSplitEquiv F m).symm y)
  constructor
  · intro h f
    have hf := h (fun y ↦ f ((coordSplitEquiv F m).symm y))
    rwa [hbridge f, varietyLpNorm_paraboloidFinset_comp hp_pos] at hf
  · intro h f'
    let f : (Fin m → F) × F → ℂ := fun ξ ↦ f' (coordSplitEquiv F m ξ)
    have hf' : (fun y ↦ f ((coordSplitEquiv F m).symm y)) = f' := funext fun y ↦ by simp [f]
    have hpar := h f
    rw [← hbridge f, hf'] at hpar
    rwa [← varietyLpNorm_paraboloidFinset_comp hp_pos f, hf'] at hpar

end ParaboloidBridge

/-! ### 4. Duality, Monotonicity, Riesz--Thorin Interpolation, and `RR^*` Identity -/

section DualityMonotonicity

/-- Adjoint identity between the variety extension operator and the discrete Fourier transform. -/
theorem sum_varietyExt_mul_star_eq {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    (e : AddChar F ℂ) (V : Finset (Fin n → F)) (f g : (Fin n → F) → ℂ) :
    ∑ m : Fin n → F, varietyExt e V f m * star (g m) =
      (V.card : ℂ)⁻¹ * ∑ x ∈ V, f x * star (varietyFourier e g x) := by
  simp only [varietyExt_def, varietyFourier_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [star_sum, star_mul', star_addChar_eq_neg, neg_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma integral_varietySurfaceMeasure {F : Type*} {n : ℕ}
    [m : MeasurableSpace (Fin n → F)] [MeasurableSingletonClass (Fin n → F)]
    (V : Finset (Fin n → F)) (φ : (Fin n → F) → ℂ) :
    ∫ x, φ x ∂(varietySurfaceMeasure V) = (V.card : ℂ)⁻¹ * ∑ x ∈ V, φ x := by
  rw [varietySurfaceMeasure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_finsetSum_measure
      (fun _ _ ↦ MeasureTheory.integrable_dirac eNorm_lt_top)]
  simp only [MeasureTheory.integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma eLpNorm_comp_star {α : Type*} {m : MeasurableSpace α}
    {μ : MeasureTheory.Measure α} (q : ℝ≥0∞) (v : α → ℂ)
    (hv : MeasureTheory.AEStronglyMeasurable v μ)
    (hvs : MeasureTheory.AEStronglyMeasurable (fun x ↦ star (v x)) μ) :
    MeasureTheory.eLpNorm (fun x ↦ star (v x)) q μ = MeasureTheory.eLpNorm v q μ :=
  MeasureTheory.eLpNorm_congr_eNorm_ae hvs hv (MeasureTheory.ae_of_all μ fun x ↦ by simp)

/-- Hölder's inequality for `ambientLpNorm` on a finite type. -/
theorem norm_sum_mul_star_le_ambientLpNorm {α : Type*} [Fintype α] {r r' : ℝ≥0∞}
    (hr : r.HolderConjugate r') (u v : α → ℂ) :
    ‖∑ m : α, u m * star (v m)‖ ≤ ambientLpNorm r u * ambientLpNorm r' v := by
  let _ : MeasurableSpace α := ⊤
  rw [← MeasureTheory.integral_count (fun m ↦ u m * star (v m)),
    ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (ambientLpNorm_nonneg _ _)
      (ambientLpNorm_nonneg _ _)), ofReal_norm, ENNReal.ofReal_mul (ambientLpNorm_nonneg _ _),
    ofReal_ambientLpNorm_eq_eLpNorm, ofReal_ambientLpNorm_eq_eLpNorm,
    ← eLpNorm_comp_star r' v .of_discrete .of_discrete]
  exact TauCeti.enorm_integral_mul_le

/-- Hölder's inequality for `varietyLpNorm` on $(V, d\sigma_V)$. -/
theorem norm_variety_inner_le_varietyLpNorm {F : Type*} {n : ℕ}
    {V : Finset (Fin n → F)} (hV : V.Nonempty) {p p' : ℝ≥0∞} (hp : p.HolderConjugate p')
    (f u : (Fin n → F) → ℂ) :
    ‖(V.card : ℂ)⁻¹ * ∑ x ∈ V, f x * star (u x)‖ ≤
      varietyLpNorm V p f * varietyLpNorm V p' u := by
  let _ : MeasurableSpace (Fin n → F) := ⊤
  have hu_meas : MeasureTheory.AEStronglyMeasurable u (varietySurfaceMeasure V) :=
    aestronglyMeasurable_varietySurfaceMeasure u
  have hus_meas :
      MeasureTheory.AEStronglyMeasurable (fun x ↦ star (u x)) (varietySurfaceMeasure V) :=
    aestronglyMeasurable_varietySurfaceMeasure _
  rw [← integral_varietySurfaceMeasure V (fun x ↦ f x * star (u x)),
    ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (varietyLpNorm_nonneg _ _ _)
      (varietyLpNorm_nonneg _ _ _)), ofReal_norm, ENNReal.ofReal_mul (varietyLpNorm_nonneg _ _ _),
    ofReal_varietyLpNorm_eq_eLpNorm hV, ofReal_varietyLpNorm_eq_eLpNorm hV,
    ← eLpNorm_comp_star p' u hu_meas hus_meas]
  exact TauCeti.enorm_integral_mul_le

/-- **(1) Exact duality**: $R^*_V(p \to r) = R_V(r' \to p')$ for all extended Hölder conjugate
pairs $(p, p')$ and $(r, r')$ in $[1, \infty]$. -/
theorem extensionBestConst_eq_restrictionBestConst {F : Type*} [CommRing F] [Fintype F]
    {n : ℕ} (e : AddChar F ℂ) {V : Finset (Fin n → F)} (hV : V.Nonempty)
    {p p' r r' : ℝ≥0∞} (hp : p.HolderConjugate p') (hr : r.HolderConjugate r') :
    extensionBestConst e V p r = restrictionBestConst e V r' p' := by
  let _ : MeasurableSpace (Fin n → F) := ⊤
  have : MeasureTheory.IsProbabilityMeasure (varietySurfaceMeasure V) :=
    isProbabilityMeasure_varietySurfaceMeasure hV
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.count :
      MeasureTheory.Measure (Fin n → F)) := ⟨by simp⟩
  have := hp.symm
  rw [extensionBestConst_def, restrictionBestConst_def]
  congr 1; ext C; refine and_congr_right fun hC ↦ ?_
  constructor
  · intro hext g
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (ambientLpNorm_nonneg _ _)),
      ofReal_varietyLpNorm_eq_eLpNorm hV]
    refine (MeasureTheory.MemLp.of_discrete (μ := varietySurfaceMeasure V)
      (p := p') (f := varietyFourier e g)).eLpNorm_le_of_forall_enorm_integral_mul_le
      (q' := p) fun s _ ↦ ?_
    have hid : star ((V.card : ℂ)⁻¹ * ∑ x ∈ V, varietyFourier e g x * s x) =
        ∑ m : Fin n → F, varietyExt e V (fun x ↦ star (s x)) m * star (g m) := by
      rw [sum_varietyExt_mul_star_eq, star_mul', Complex.star_def, map_inv₀, map_natCast,
        map_sum]
      refine congrArg ((V.card : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
      simp [mul_comm]
    rw [integral_varietySurfaceMeasure, ← ofReal_norm, ← norm_star, hid, ofReal_norm,
      ← MeasureTheory.integral_count (fun m ↦ varietyExt e V (fun x ↦ star (s x)) m * star (g m))]
    calc
      ‖∫ m, varietyExt e V (fun x ↦ star (s x)) m * star (g m) ∂MeasureTheory.Measure.count‖ₑ
        ≤ MeasureTheory.eLpNorm (varietyExt e V (fun x ↦ star (s x))) r
              MeasureTheory.Measure.count *
            MeasureTheory.eLpNorm (fun m ↦ star (g m)) r' MeasureTheory.Measure.count :=
          TauCeti.enorm_integral_mul_le
      _ = ENNReal.ofReal (ambientLpNorm r (varietyExt e V (fun x ↦ star (s x)))) *
            ENNReal.ofReal (ambientLpNorm r' g) := by
          rw [eLpNorm_comp_star r' g .of_discrete .of_discrete, ofReal_ambientLpNorm_eq_eLpNorm,
            ofReal_ambientLpNorm_eq_eLpNorm]
      _ ≤ ENNReal.ofReal (C * varietyLpNorm V p (fun x ↦ star (s x))) *
            ENNReal.ofReal (ambientLpNorm r' g) := by
          gcongr; exact hext _
      _ = ENNReal.ofReal (C * ambientLpNorm r' g) *
            MeasureTheory.eLpNorm (⇑s) p (varietySurfaceMeasure V) := by
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC,
            ofReal_varietyLpNorm_eq_eLpNorm hV, eLpNorm_comp_star p (⇑s) .of_discrete .of_discrete]
          ring
  · intro hres f
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (varietyLpNorm_nonneg _ _ _)),
      ofReal_ambientLpNorm_eq_eLpNorm]
    refine (MeasureTheory.MemLp.of_discrete (μ := MeasureTheory.Measure.count)
      (p := r) (f := varietyExt e V f)).eLpNorm_le_of_forall_enorm_integral_mul_le
      (q' := r') fun s _ ↦ ?_
    have hid : ∑ m : Fin n → F, varietyExt e V f m * s m =
        (V.card : ℂ)⁻¹ * ∑ x ∈ V, f x * star (varietyFourier e (fun m ↦ star (s m)) x) := by
      have hs : (fun m ↦ star (star (s m))) = ⇑s := funext fun m ↦ star_star _
      simpa [hs] using sum_varietyExt_mul_star_eq e V f (fun m ↦ star (s m))
    rw [MeasureTheory.integral_count, hid,
      ← integral_varietySurfaceMeasure V
        (fun x ↦ f x * star (varietyFourier e (fun m ↦ star (s m)) x))]
    calc
      ‖∫ x, f x * star (varietyFourier e (fun m ↦ star (s m)) x) ∂varietySurfaceMeasure V‖ₑ
        ≤ MeasureTheory.eLpNorm f p (varietySurfaceMeasure V) *
            MeasureTheory.eLpNorm (fun x ↦ star (varietyFourier e (fun m ↦ star (s m)) x)) p'
              (varietySurfaceMeasure V) := TauCeti.enorm_integral_mul_le
      _ = ENNReal.ofReal (varietyLpNorm V p f) *
            ENNReal.ofReal (varietyLpNorm V p' (varietyFourier e (fun m ↦ star (s m)))) := by
          rw [eLpNorm_comp_star p' _ .of_discrete .of_discrete, ofReal_varietyLpNorm_eq_eLpNorm hV,
            ofReal_varietyLpNorm_eq_eLpNorm hV]
      _ ≤ ENNReal.ofReal (varietyLpNorm V p f) *
            ENNReal.ofReal (C * ambientLpNorm r' (fun m ↦ star (s m))) := by
          gcongr; exact hres _
      _ = ENNReal.ofReal (C * varietyLpNorm V p f) *
            MeasureTheory.eLpNorm (⇑s) r' MeasureTheory.Measure.count := by
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC, ofReal_ambientLpNorm_eq_eLpNorm,
            eLpNorm_comp_star r' (⇑s) .of_discrete .of_discrete]
          ring

/-- **(2a) Left exponent monotonicity**: $R^*_V(p_1 \to r) \le R^*_V(p_2 \to r)$ for
$1 \le p_2 \le p_1 \le \infty$. -/
theorem extensionBestConst_anti_left {F : Type*} [CommRing F] [Fintype F]
    {n : ℕ} (e : AddChar F ℂ) {V : Finset (Fin n → F)} (hV : V.Nonempty)
    {p₁ p₂ r : ℝ≥0∞} (hp₂ : 1 ≤ p₂) (hp : p₂ ≤ p₁) (hr : 1 ≤ r) :
    extensionBestConst e V p₁ r ≤ extensionBestConst e V p₂ r := by
  rw [extensionBestConst_le_iff e hV (hp₂.trans hp) hr (extensionBestConst_nonneg e V p₂ r)]
  exact fun f ↦ (ambientLpNorm_varietyExt_le_extensionBestConst e hV hp₂ hr f).trans
    (mul_le_mul_of_nonneg_left (varietyLpNorm_mono_exp hV hp f)
      (extensionBestConst_nonneg e V p₂ r))

/-- **(2b) Right exponent monotonicity**: $R^*_V(p \to r_1) \le R^*_V(p \to r_2)$ for
$1 \le r_2 \le r_1 \le \infty$. -/
theorem extensionBestConst_anti_right {F : Type*} [CommRing F] [Fintype F]
    {n : ℕ} (e : AddChar F ℂ) {V : Finset (Fin n → F)} (hV : V.Nonempty)
    {p r₁ r₂ : ℝ≥0∞} (hp : 1 ≤ p) (hr₂ : 1 ≤ r₂) (hr : r₂ ≤ r₁) :
    extensionBestConst e V p r₁ ≤ extensionBestConst e V p r₂ := by
  rw [extensionBestConst_le_iff e hV hp (hr₂.trans hr) (extensionBestConst_nonneg e V p r₂)]
  exact fun f ↦ (ambientLpNorm_anti_exp hr₂ hr _).trans
    (ambientLpNorm_varietyExt_le_extensionBestConst e hV hp hr₂ f)

/-- **Finite-measure Riesz--Thorin interpolation** for any `ℂ`-linear map between function spaces
on finite types equipped with finite measures, valid for all $1 \le p_0, p_1, q_0, q_1 \le \infty$
and $\theta \in [0, 1]$. -/
theorem finite_riesz_thorin {α β : Type*} [Finite α] [Finite β]
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β}
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure ν]
    (T : (α → ℂ) →ₗ[ℂ] (β → ℂ))
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f : α → ℂ, (MeasureTheory.eLpNorm (T f) q₀ ν).toReal ≤
      M₀ * (MeasureTheory.eLpNorm f p₀ μ).toReal)
    (h₁ : ∀ f : α → ℂ, (MeasureTheory.eLpNorm (T f) q₁ ν).toReal ≤
      M₁ * (MeasureTheory.eLpNorm f p₁ μ).toReal)
    (f : α → ℂ) :
    (MeasureTheory.eLpNorm (T f) q ν).toReal ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * (MeasureTheory.eLpNorm f p μ).toReal := by
  classical
  have : DiscreteMeasurableSpace α := MeasurableSingletonClass.toDiscreteMeasurableSpace
  have : DiscreteMeasurableSpace β := MeasurableSingletonClass.toDiscreteMeasurableSpace
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · have hp0 : p = p₀ := by rw [← inv_inv p, ← inv_inv p₀, hp]; simp
    have hq0 : q = q₀ := by rw [← inv_inv q, ← inv_inv q₀, hq]; simp
    subst hp0 hq0; simpa using h₀ f
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
    · have hp1 : p = p₁ := by rw [← inv_inv p, ← inv_inv p₁, hp]; simp
      have hq1 : q = q₁ := by rw [← inv_inv q, ← inv_inv q₁, hq]; simp
      subst hp1 hq1; simpa using h₁ f
    · let Tsf : MeasureTheory.SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
        { toFun := fun s ↦ MeasureTheory.AEEqFun.mk (T s)
            MeasureTheory.StronglyMeasurable.of_discrete.aestronglyMeasurable
          map_add' := fun s₁ s₂ ↦ by
            have hfun : T ⇑(s₁ + s₂) = T ⇑s₁ + T ⇑s₂ := T.map_add ⇑s₁ ⇑s₂
            apply MeasureTheory.AEEqFun.ext
            filter_upwards [MeasureTheory.AEEqFun.coeFn_mk (T ⇑(s₁ + s₂)) _,
              MeasureTheory.AEEqFun.coeFn_add
                (MeasureTheory.AEEqFun.mk (T ⇑s₁)
                  MeasureTheory.StronglyMeasurable.of_discrete.aestronglyMeasurable)
                (MeasureTheory.AEEqFun.mk (T ⇑s₂)
                  MeasureTheory.StronglyMeasurable.of_discrete.aestronglyMeasurable),
              MeasureTheory.AEEqFun.coeFn_mk (T ⇑s₁)
                MeasureTheory.StronglyMeasurable.of_discrete.aestronglyMeasurable,
              MeasureTheory.AEEqFun.coeFn_mk (T ⇑s₂)
                MeasureTheory.StronglyMeasurable.of_discrete.aestronglyMeasurable]
              with y hy1 hy2 hy3 hy4
            rw [hy1, hy2, Pi.add_apply, hy3, hy4, hfun, Pi.add_apply]
          map_smul' := fun c s ↦ by
            have hfun : T ⇑(c • s) = c • T ⇑s := T.map_smul c ⇑s
            rw [RingHom.id_apply]
            have hsm := (MeasureTheory.AEEqFun.smul_mk (μ := ν) c (T ⇑s)
              MeasureTheory.StronglyMeasurable.of_discrete.aestronglyMeasurable).symm
            refine Eq.trans ?_ hsm
            congr 1 }
      have hTsf : ∀ (s : MeasureTheory.SimpleFunc α ℂ) (r : ℝ≥0∞),
          MeasureTheory.eLpNorm (Tsf s) r ν = MeasureTheory.eLpNorm (T s) r ν := fun s r ↦
        MeasureTheory.eLpNorm_congr_ae (MeasureTheory.AEEqFun.coeFn_mk _ _)
      have htoE : ∀ {r₁ r₂ : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
          (hb : ∀ g : α → ℂ, (MeasureTheory.eLpNorm (T g) r₂ ν).toReal ≤
            M * (MeasureTheory.eLpNorm g r₁ μ).toReal)
          (s : MeasureTheory.SimpleFunc α ℂ),
          MeasureTheory.eLpNorm (Tsf s) r₂ ν ≤ (M.toNNReal : ℝ≥0∞) * MeasureTheory.eLpNorm s r₁ μ :=
        fun {r₁ r₂ M} hM hb s ↦ by
          have hL : MeasureTheory.eLpNorm (T s) r₂ ν ≠ ⊤ :=
            (MeasureTheory.MemLp.of_discrete (μ := ν) (p := r₂) (f := T s)).eLpNorm_ne_top
          have hR : MeasureTheory.eLpNorm (s : α → ℂ) r₁ μ ≠ ⊤ :=
            (MeasureTheory.MemLp.of_discrete (μ := μ) (p := r₁) (f := (s : α → ℂ))).eLpNorm_ne_top
          rw [hTsf, ← ENNReal.ofReal_toReal hL, ← ENNReal.ofReal_toReal hR,
            ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal M hM, ← ENNReal.ofReal_mul hM]
          exact ENNReal.ofReal_le_ofReal (hb s)
      have hbound := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm (T := Tsf) hq₀ hq₁
        ⟨hθ0, hθ1⟩ hp hq (M₀ := M₀.toNNReal) (M₁ := M₁.toNNReal)
        (htoE hM₀ h₀) (htoE hM₁ h₁) (MeasureTheory.SimpleFunc.ofFinite f)
      have hsf_coe : (⇑(MeasureTheory.SimpleFunc.ofFinite f) : α → ℂ) = f := rfl
      rw [hTsf, hsf_coe] at hbound
      have hf_ne : MeasureTheory.eLpNorm f p μ ≠ ⊤ :=
        (MeasureTheory.MemLp.of_discrete (μ := μ) (p := p) (f := f)).eLpNorm_ne_top
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hf_ne) hbound
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
      simpa only [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal M₀ hM₀,
        Real.coe_toNNReal M₁ hM₁] using hreal

/-- **(3) Riesz--Thorin log-convexity of extension best constants**:
$R^*_V(p \to r) \le R^*_V(p_0 \to r_0)^{1 - \theta}\, R^*_V(p_1 \to r_1)^\theta$. -/
theorem extensionBestConst_interpolate_le {F : Type*} [CommRing F] [Fintype F]
    {n : ℕ} (e : AddChar F ℂ) {V : Finset (Fin n → F)} (hV : V.Nonempty)
    {p₀ p₁ p r₀ r₁ r : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) :
    extensionBestConst e V p r ≤
      extensionBestConst e V p₀ r₀ ^ (1 - θ) * extensionBestConst e V p₁ r₁ ^ θ := by
  rw [extensionBestConst_le_iff e hV (TauCeti.one_le_of_inv_eq hp₀ hp₁ hθ hp)
    (TauCeti.one_le_of_inv_eq hr₀ hr₁ hθ hr)
    (mul_nonneg (Real.rpow_nonneg (extensionBestConst_nonneg _ _ _ _) _)
      (Real.rpow_nonneg (extensionBestConst_nonneg _ _ _ _) _))]
  intro f
  let _ : MeasurableSpace (Fin n → F) := ⊤
  have : MeasureTheory.IsProbabilityMeasure (varietySurfaceMeasure V) :=
    isProbabilityMeasure_varietySurfaceMeasure hV
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.count :
      MeasureTheory.Measure (Fin n → F)) := ⟨by simp⟩
  have hb : ∀ {p' r' : ℝ≥0∞}, 1 ≤ p' → 1 ≤ r' → ∀ g : (Fin n → F) → ℂ,
      (MeasureTheory.eLpNorm (varietyExtLinearMap e V g) r' MeasureTheory.Measure.count).toReal ≤
        extensionBestConst e V p' r' *
          (MeasureTheory.eLpNorm g p' (varietySurfaceMeasure V)).toReal := fun hp' hr' g ↦ by
    rw [varietyExtLinearMap_apply, ← ambientLpNorm_eq_toReal_eLpNorm,
      ← varietyLpNorm_eq_toReal_eLpNorm hV]
    exact ambientLpNorm_varietyExt_le_extensionBestConst e hV hp' hr' g
  have hrt := finite_riesz_thorin (varietyExtLinearMap e V) hr₀ hr₁ hθ hp hr
    (extensionBestConst_nonneg e V p₀ r₀) (extensionBestConst_nonneg e V p₁ r₁)
    (hb hp₀ hr₀) (hb hp₁ hr₁) f
  rwa [varietyExtLinearMap_apply, ← ambientLpNorm_eq_toReal_eLpNorm,
    ← varietyLpNorm_eq_toReal_eLpNorm hV] at hrt

/-- Relation between `varietyExt` of `varietyFourier` and convolution with $(d\sigma_V)^\vee$. -/
theorem varietyExt_varietyFourier_eq_varietyConv {F : Type*} [CommRing F] [Fintype F]
    {n : ℕ} (e : AddChar F ℂ) (V : Finset (Fin n → F)) (g : (Fin n → F) → ℂ) (m : Fin n → F) :
    varietyExt e V (varietyFourier e g) m = varietyConv g (varietyExt e V 1) m := by
  simp only [varietyExt_def, varietyFourier_def, varietyConv_def, Pi.one_apply, one_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hdot : dotProd (m - k) x = -(dotProd k x) + dotProd m x := by rw [dotProd_sub_left]; ring
  rw [hdot, e.map_add_eq_mul]; ring

/-- **(4a) $RR^*$ convolution identity** (complex form):
$\|\widehat{g}\|_{L^2(V, d\sigma_V)}^2 =
\sum_{m \in F^n} g(m)\,\overline{(g * (d\sigma_V)^\vee)(m)}$. -/
theorem varietyLpNorm_two_sq_varietyFourier_eq {F : Type*} [CommRing F] [Fintype F]
    {n : ℕ} (e : AddChar F ℂ) (V : Finset (Fin n → F)) (g : (Fin n → F) → ℂ) :
    ((varietyLpNorm V 2 (varietyFourier e g) ^ 2 : ℝ) : ℂ) =
      ∑ m : Fin n → F, g m * star (varietyConv g (varietyExt e V 1) m) := by
  rw [varietyLpNorm_two_sq, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  have hL : (V.card : ℂ)⁻¹ * ∑ x ∈ V, ((‖varietyFourier e g x‖ ^ 2 : ℝ) : ℂ) =
      (V.card : ℂ)⁻¹ * ∑ x ∈ V, varietyFourier e g x * star (varietyFourier e g x) :=
    congrArg _ (Finset.sum_congr rfl fun x _ ↦ ofReal_norm_sq' _)
  rw [hL, ← sum_varietyExt_mul_star_eq]
  have hreal : star (∑ m : Fin n → F, varietyExt e V (varietyFourier e g) m * star (g m)) =
      ∑ m : Fin n → F, varietyExt e V (varietyFourier e g) m * star (g m) := by
    rw [sum_varietyExt_mul_star_eq, ← hL, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
  calc
    ∑ m : Fin n → F, varietyExt e V (varietyFourier e g) m * star (g m)
      = star (∑ m : Fin n → F, varietyExt e V (varietyFourier e g) m * star (g m)) := hreal.symm
    _ = ∑ m : Fin n → F, g m * star (varietyConv g (varietyExt e V 1) m) := by
        simp only [star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [varietyExt_varietyFourier_eq_varietyConv, mul_comm]

/-- **(4a') $RR^*$ convolution identity** (real-part form). -/
theorem varietyLpNorm_two_sq_varietyFourier_re_eq {F : Type*} [CommRing F] [Fintype F]
    {n : ℕ} (e : AddChar F ℂ) (V : Finset (Fin n → F)) (g : (Fin n → F) → ℂ) :
    varietyLpNorm V 2 (varietyFourier e g) ^ 2 =
      (∑ m : Fin n → F, g m * star (varietyConv g (varietyExt e V 1) m)).re := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re
    (varietyLpNorm_two_sq_varietyFourier_eq e V g)

/-- Inner-product Plancherel identity on $F^n$ for a primitive additive character. -/
theorem sum_varietyFourier_mul_star {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (f g : (Fin n → F) → ℂ) :
    ∑ x : Fin n → F, varietyFourier e f x * star (varietyFourier e g x) =
      (Fintype.card F : ℂ) ^ n * ∑ m : Fin n → F, f m * star (g m) := by
  classical
  simp only [varietyFourier_def, star_sum, star_mul', star_addChar_eq_neg, neg_neg]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ m : Fin n → F,
      (∑ x : Fin n → F, ∑ k : Fin n → F, f m * e (-dotProd m x) * (star (g k) * e (dotProd k x))) =
        ∑ k : Fin n → F, (f m * star (g k)) * ∑ x : Fin n → F, e (dotProd (k - m) x) := fun m ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdot : dotProd (k - m) x = -(dotProd m x) + dotProd k x := by rw [dotProd_sub_left]; ring
    rw [hdot, e.map_add_eq_mul]; ring
  rw [Finset.sum_congr rfl fun m _ ↦ hswap m]
  have hchar : ∀ m k : Fin n → F,
      (f m * star (g k)) * ∑ x : Fin n → F, e (dotProd (k - m) x) =
        if k = m then (Fintype.card F : ℂ) ^ n * (f m * star (g m)) else 0 := fun m k ↦ by
    have hsum : ∑ x : Fin n → F, e (dotProd (k - m) x) =
        ∑ x : Fin n → F, e (dotProd x (k - m)) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [dotProd_comm]
    rw [hsum, sum_addChar_dotProd_eq_ite he (k - m)]
    by_cases hk : k = m
    · subst hk; simp [mul_comm]
    · simp [hk, sub_ne_zero.mpr hk]
  have hsum : ∑ m : Fin n → F, ∑ k : Fin n → F,
        (f m * star (g k)) * ∑ x : Fin n → F, e (dotProd (k - m) x) =
      ∑ m : Fin n → F, ∑ k : Fin n → F,
        if k = m then (Fintype.card F : ℂ) ^ n * (f m * star (g m)) else 0 :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ hchar m k
  rw [hsum]
  simp

/-- **(4b) Plancherel identity on $F^n$**:
$\sum_{x \in F^n} |\widehat{g}(x)|^2 = |F|^n \sum_{m \in F^n} |g(m)|^2$. -/
theorem sum_norm_varietyFourier_sq {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) (g : (Fin n → F) → ℂ) :
    ∑ x : Fin n → F, ‖varietyFourier e g x‖ ^ 2 =
      (Fintype.card F : ℝ) ^ n * ∑ m : Fin n → F, ‖g m‖ ^ 2 := by
  have h1 : ((∑ x : Fin n → F, ‖varietyFourier e g x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : Fin n → F, varietyFourier e g x * star (varietyFourier e g x) :=
    (Complex.ofReal_sum _ _).trans (Finset.sum_congr rfl fun x _ ↦ ofReal_norm_sq' _)
  have h2 : (((Fintype.card F : ℝ) ^ n * ∑ m : Fin n → F, ‖g m‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ n * ∑ m : Fin n → F, g m * star (g m) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ ofReal_norm_sq' _)
  exact Complex.ofReal_injective (h1.trans ((sum_varietyFourier_mul_star he g g).trans h2.symm))

/-- **(4c) Fourier transform of $(d\sigma_V)^\vee$**:
$\widehat{(d\sigma_V)^\vee}(x) = \frac{|F|^n}{|V|}\,\mathbf{1}_V(x)$ for a primitive
character $e$. -/
theorem varietyFourier_varietyExt_one {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive) (V : Finset (Fin n → F)) (x : Fin n → F) :
    varietyFourier e (varietyExt e V 1) x =
      if x ∈ V then (Fintype.card F : ℂ) ^ n / (V.card : ℂ) else 0 := by
  simp only [varietyFourier_def, varietyExt_def, Pi.one_apply, one_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum : ∀ y ∈ V, ∑ m : Fin n → F, (V.card : ℂ)⁻¹ * e (dotProd m y) * e (-dotProd m x) =
      (V.card : ℂ)⁻¹ * ∑ m : Fin n → F, e (dotProd m (y - x)) := fun y _ ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hdot : dotProd m (y - x) = dotProd m y + -(dotProd m x) := by rw [dotProd_sub_right]; ring
    rw [hdot, e.map_add_eq_mul]; ring
  rw [Finset.sum_congr rfl hsum]
  have hchar : ∀ y ∈ V, (V.card : ℂ)⁻¹ * ∑ m : Fin n → F, e (dotProd m (y - x)) =
      if y = x then (Fintype.card F : ℂ) ^ n / (V.card : ℂ) else 0 := fun y _ ↦ by
    rw [sum_addChar_dotProd_eq_ite he (y - x)]
    by_cases hyx : y = x
    · subst hyx; simp [div_eq_inv_mul]
    · simp [hyx, sub_ne_zero.mpr hyx]
  rw [Finset.sum_congr rfl hchar, Finset.sum_ite_eq']

end DualityMonotonicity

end FiniteFieldRestriction
