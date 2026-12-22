module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.PowerSeries.Entire.Basic
public import TauCeti.RingTheory.PowerSeries.Entire.Factorization
public import TauCeti.RingTheory.PowerSeries.Entire.Topology
import PaperLib.RingTheory.PowerSeries.UltrametricProduct
import Mathlib.Algebra.CharP.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.HasseDeriv.GaussNorm

/-!
# Non-Archimedean Meromorphic Functions and Gauss Norms

This module defines the field `PaperLib.NonarchimedeanNevanlinna.MeromorphicFun K` of
non-Archimedean meromorphic functions over a complete ultrametric normed field `K`, together with
the canonical embedding `ofEntire` of entire power series, the coordinate function `coord`, the
constant predicate `MeromorphicFun.IsConst`, and the multiplicative ultrametric Gauss norms
`entireGaussNorm` and `gaussNorm`.

## Main declarations

* `PaperLib.NonarchimedeanNevanlinna.MeromorphicFun`: the fraction field of
  `PowerSeries.IsEntire.subring K`.
* `PaperLib.NonarchimedeanNevanlinna.ofEntire`, `PaperLib.NonarchimedeanNevanlinna.coord`,
  `PaperLib.NonarchimedeanNevanlinna.MeromorphicFun.IsConst`: canonical entire embedding,
  coordinate `z`, and constant meromorphic functions.
* `PaperLib.NonarchimedeanNevanlinna.entireGaussNorm`,
  `PaperLib.NonarchimedeanNevanlinna.gaussNorm`: Gauss norms on entire series and meromorphic
  functions at positive radii.

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *Non-Archimedean second main theorem sharing small
  functions*, arXiv:2111.08917 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NonarchimedeanNevanlinna

open Filter PowerSeries
open scoped Topology

section FieldSetup

variable (K : Type*) [NormedField K]

/-- The field of non-Archimedean meromorphic functions on a normed field `K`, defined as the
fraction field of the integral domain of entire power series over `K`. -/
@[expose] def MeromorphicFun : Type _ :=
  FractionRing (PowerSeries.IsEntire.subring K)

noncomputable instance instFieldMeromorphicFun : Field (MeromorphicFun K) :=
  inferInstanceAs (Field (FractionRing (PowerSeries.IsEntire.subring K)))

noncomputable instance instInhabitedMeromorphicFun : Inhabited (MeromorphicFun K) :=
  ⟨0⟩

/-- Canonical ring embedding of the ring of entire power series into `MeromorphicFun K`. -/
noncomputable def ofEntire : PowerSeries.IsEntire.subring K →+* MeromorphicFun K :=
  algebraMap (PowerSeries.IsEntire.subring K) (FractionRing (PowerSeries.IsEntire.subring K))

/-- Canonical ring embedding of constants `K` into `MeromorphicFun K`. -/
noncomputable def constHom : K →+* MeromorphicFun K where
  toFun c :=
    ofEntire K ⟨PowerSeries.C c, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩
  map_one' := by
    have h1 : (⟨PowerSeries.C (1 : K),
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C 1)⟩ :
        PowerSeries.IsEntire.subring K) = 1 := Subtype.ext (map_one PowerSeries.C)
    rw [h1, map_one]
  map_mul' a b := by
    have hm : (⟨PowerSeries.C (a * b),
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C (a * b))⟩ :
        PowerSeries.IsEntire.subring K) =
        ⟨PowerSeries.C a, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C a)⟩ *
        ⟨PowerSeries.C b, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C b)⟩ :=
      Subtype.ext (map_mul PowerSeries.C a b)
    rw [hm, map_mul]
  map_zero' := by
    have h0 : (⟨PowerSeries.C (0 : K),
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C 0)⟩ :
        PowerSeries.IsEntire.subring K) = 0 := Subtype.ext (map_zero PowerSeries.C)
    rw [h0, map_zero]
  map_add' a b := by
    have ha : (⟨PowerSeries.C (a + b),
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C (a + b))⟩ :
        PowerSeries.IsEntire.subring K) =
        ⟨PowerSeries.C a, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C a)⟩ +
        ⟨PowerSeries.C b, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C b)⟩ :=
      Subtype.ext (map_add PowerSeries.C a b)
    rw [ha, map_add]

noncomputable instance instAlgebraMeromorphicFun : Algebra K (MeromorphicFun K) :=
  RingHom.toAlgebra (constHom K)

end FieldSetup

section BasicMeromorphic

variable {K : Type*} [NormedField K]

/-- Every element of `PowerSeries.IsEntire.subring K` is entire as a formal power series. -/
theorem isEntire_coe (h : PowerSeries.IsEntire.subring K) : (h : K⟦X⟧).IsEntire :=
  PowerSeries.IsEntire.mem_subring.mp h.property

/-- `ofEntire` is injective. -/
theorem ofEntire_injective : Function.Injective (ofEntire K) :=
  IsFractionRing.injective (PowerSeries.IsEntire.subring K)
    (FractionRing (PowerSeries.IsEntire.subring K))

@[simp]
theorem ofEntire_inj {h₁ h₂ : PowerSeries.IsEntire.subring K} :
    ofEntire K h₁ = ofEntire K h₂ ↔ h₁ = h₂ :=
  (ofEntire_injective (K := K)).eq_iff

@[simp]
theorem ofEntire_eq_zero_iff (h : PowerSeries.IsEntire.subring K) :
    ofEntire K h = 0 ↔ h = 0 := by
  rw [← map_zero (ofEntire K), ofEntire_inj]

@[simp]
theorem ofEntire_eq_one_iff (h : PowerSeries.IsEntire.subring K) :
    ofEntire K h = 1 ↔ h = 1 := by
  rw [← map_one (ofEntire K), ofEntire_inj]

/-- Every meromorphic function is a quotient of two entire series with nonzero denominator. -/
theorem MeromorphicFun.induction_on {P : MeromorphicFun K → Prop} (f : MeromorphicFun K)
    (H : ∀ (h g : PowerSeries.IsEntire.subring K), g ≠ 0 → P (ofEntire K h / ofEntire K g)) :
    P f := by
  refine Localization.induction_on f fun ⟨h, g, hg⟩ ↦ ?_
  have hg0 : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hg
  have hmk : Localization.mk h ⟨g, hg⟩ = ofEntire K h / ofEntire K g := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
    rfl
  rw [hmk]
  exact H h g hg0

/-- A quotient `ofEntire K h / ofEntire K g` identifies with `Localization.mk h g`. -/
theorem ofEntire_div_eq_mk (h g : PowerSeries.IsEntire.subring K) (hg : g ≠ 0) :
    (ofEntire K h / ofEntire K g : FractionRing (PowerSeries.IsEntire.subring K)) =
      Localization.mk h ⟨g, mem_nonZeroDivisors_iff_ne_zero.mpr hg⟩ := by
  rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rfl

/-- The algebra map `K →+* MeromorphicFun K` sends `c` to the constant entire series `C c`. -/
theorem algebraMap_eq_ofEntire (c : K) :
    algebraMap K (MeromorphicFun K) c = ofEntire K
      ⟨PowerSeries.C c, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ := by
  rfl

/-- The constant map `algebraMap K (MeromorphicFun K)` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap K (MeromorphicFun K)) := by
  intro a b hab
  rw [algebraMap_eq_ofEntire, algebraMap_eq_ofEntire, ofEntire_inj, Subtype.mk.injEq] at hab
  exact PowerSeries.C_injective hab

theorem algebraMap_inj {a b : K} :
    algebraMap K (MeromorphicFun K) a = algebraMap K (MeromorphicFun K) b ↔ a = b :=
  (algebraMap_injective (K := K)).eq_iff

instance instCharZeroMeromorphicFun [CharZero K] : CharZero (MeromorphicFun K) :=
  ⟨fun a b hab ↦ Nat.cast_injective (R := K)
    (algebraMap_injective (K := K) (by simpa using hab))⟩

instance instCharPMeromorphicFun (p : ℕ) [CharP K p] : CharP (MeromorphicFun K) p :=
  ⟨fun x ↦ by
    rw [← map_natCast (algebraMap K (MeromorphicFun K)),
      ← map_zero (algebraMap K (MeromorphicFun K)), algebraMap_inj,
      CharP.cast_eq_zero_iff K p]⟩

variable (K) in
/-- The coordinate meromorphic function `z` corresponding to the entire series `X`. -/
noncomputable def coord : MeromorphicFun K :=
  ofEntire K ⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩

variable (K) in
/-- Unfolding of `coord`. -/
theorem coord_def :
    coord K =
      ofEntire K ⟨PowerSeries.X, PowerSeries.IsEntire.mem_subring.mpr PowerSeries.isEntire_X⟩ := by
  rfl

/-- The coordinate function `coord K` is nonzero. -/
theorem coord_ne_zero : coord K ≠ 0 := by
  intro h
  rw [coord_def, ofEntire_eq_zero_iff] at h
  have h2 := congrArg (fun u : PowerSeries.IsEntire.subring K ↦ PowerSeries.coeff 1 (u : K⟦X⟧)) h
  simp at h2

/-- A meromorphic function is *constant* if it lies in the image of `K`. -/
def MeromorphicFun.IsConst (f : MeromorphicFun K) : Prop :=
  ∃ c : K, f = algebraMap K (MeromorphicFun K) c

/-- Unfolding of `MeromorphicFun.IsConst`. -/
theorem isConst_def {f : MeromorphicFun K} :
    f.IsConst ↔ ∃ c : K, f = algebraMap K (MeromorphicFun K) c :=
  Iff.rfl

/-- Every scalar in `K` gives a constant meromorphic function. -/
@[simp]
theorem isConst_algebraMap (c : K) : (algebraMap K (MeromorphicFun K) c).IsConst :=
  ⟨c, rfl⟩

/-- `0` is a constant meromorphic function. -/
@[simp]
theorem isConst_zero : (0 : MeromorphicFun K).IsConst :=
  ⟨0, (map_zero (algebraMap K (MeromorphicFun K))).symm⟩

/-- `1` is a constant meromorphic function. -/
@[simp]
theorem isConst_one : (1 : MeromorphicFun K).IsConst :=
  ⟨1, (map_one (algebraMap K (MeromorphicFun K))).symm⟩

/-- Sums of constant meromorphic functions are constant. -/
theorem MeromorphicFun.IsConst.add {f g : MeromorphicFun K}
    (hf : f.IsConst) (hg : g.IsConst) : (f + g).IsConst := by
  rcases hf with ⟨a, rfl⟩
  rcases hg with ⟨b, rfl⟩
  exact ⟨a + b, (map_add _ a b).symm⟩

/-- Negatives of constant meromorphic functions are constant. -/
theorem MeromorphicFun.IsConst.neg {f : MeromorphicFun K} (hf : f.IsConst) : (-f).IsConst := by
  rcases hf with ⟨a, rfl⟩
  exact ⟨-a, (map_neg _ a).symm⟩

/-- Differences of constant meromorphic functions are constant. -/
theorem MeromorphicFun.IsConst.sub {f g : MeromorphicFun K}
    (hf : f.IsConst) (hg : g.IsConst) : (f - g).IsConst := by
  rcases hf with ⟨a, rfl⟩
  rcases hg with ⟨b, rfl⟩
  exact ⟨a - b, (map_sub _ a b).symm⟩

/-- Products of constant meromorphic functions are constant. -/
theorem MeromorphicFun.IsConst.mul {f g : MeromorphicFun K}
    (hf : f.IsConst) (hg : g.IsConst) : (f * g).IsConst := by
  rcases hf with ⟨a, rfl⟩
  rcases hg with ⟨b, rfl⟩
  exact ⟨a * b, (map_mul _ a b).symm⟩

/-- Inverses of constant meromorphic functions are constant. -/
theorem MeromorphicFun.IsConst.inv {f : MeromorphicFun K} (hf : f.IsConst) : f⁻¹.IsConst := by
  rcases hf with ⟨a, rfl⟩
  exact ⟨a⁻¹, (map_inv₀ _ a).symm⟩

/-- Quotients of constant meromorphic functions are constant. -/
theorem MeromorphicFun.IsConst.div {f g : MeromorphicFun K}
    (hf : f.IsConst) (hg : g.IsConst) : (f / g).IsConst := by
  rcases hf with ⟨a, rfl⟩
  rcases hg with ⟨b, rfl⟩
  exact ⟨a / b, (map_div₀ _ a b).symm⟩

/-- The coordinate function `coord K` is nonconstant. -/
theorem not_isConst_coord : ¬ (coord K).IsConst := by
  rintro ⟨c, hc⟩
  rw [coord, algebraMap_eq_ofEntire, ofEntire_inj, Subtype.mk.injEq] at hc
  have h1 := congrArg (PowerSeries.coeff 1) hc
  simp at h1

end BasicMeromorphic

section EntireGaussNormBasic

variable {K : Type*} [NormedField K]

/-- The Gauss norm `|h|_r = sup_{n ≥ 0} ‖aₙ‖ rⁿ` of an entire power series `h` at radius `r`. -/
noncomputable def entireGaussNorm (h : PowerSeries.IsEntire.subring K) (r : ℝ) : ℝ :=
  (h : K⟦X⟧).gaussNorm norm r

/-- Unfolding of `entireGaussNorm`. -/
theorem entireGaussNorm_def (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    entireGaussNorm h r = (h : K⟦X⟧).gaussNorm norm r := by
  rfl

/-- `entireGaussNorm` is always nonnegative. -/
theorem entireGaussNorm_nonneg (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    0 ≤ entireGaussNorm h r :=
  PowerSeries.gaussNorm_nonneg norm r (h : K⟦X⟧) norm_nonneg

/-- The Gauss norm of `0` is `0`. -/
@[simp]
theorem entireGaussNorm_zero (r : ℝ) :
    entireGaussNorm (0 : PowerSeries.IsEntire.subring K) r = 0 :=
  PowerSeries.gaussNorm_zero norm r norm_zero

/-- The Gauss norm of a constant entire series `C c` at any radius is `‖c‖`. -/
@[simp]
theorem entireGaussNorm_C (c : K) (r : ℝ) :
    entireGaussNorm ⟨PowerSeries.C c,
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ r = ‖c‖ := by
  rw [entireGaussNorm_def]
  have hdom : ∀ m : ℕ, ‖(PowerSeries.C c : K⟦X⟧).coeff m‖ * r ^ m ≤
      ‖(PowerSeries.C c : K⟦X⟧).coeff 0‖ * r ^ 0 := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · exact le_rfl
    · simp [PowerSeries.coeff_C, hm, norm_nonneg]
  simpa using TauCeti.PowerSeries.gaussNorm_eq_of_forall_le hdom

/-- The Gauss norm of `1` at any radius is `1`. -/
@[simp]
theorem entireGaussNorm_one (r : ℝ) :
    entireGaussNorm (1 : PowerSeries.IsEntire.subring K) r = 1 := by
  have h1 : (1 : PowerSeries.IsEntire.subring K) =
      ⟨PowerSeries.C 1, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C 1)⟩ :=
    Subtype.ext (map_one PowerSeries.C).symm
  rw [h1, entireGaussNorm_C 1 r, norm_one]

/-- The Gauss norm of `X` at a nonnegative radius `r` is `r`. -/
@[simp]
theorem entireGaussNorm_X {r : ℝ} (hr : 0 ≤ r) :
    entireGaussNorm ⟨(PowerSeries.X : K⟦X⟧),
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_X (R := K))⟩ r = r := by
  rw [entireGaussNorm_def]
  have hdom : ∀ m : ℕ, ‖PowerSeries.coeff m (PowerSeries.X : K⟦X⟧)‖ * r ^ m ≤
      ‖PowerSeries.coeff (1 : ℕ) (PowerSeries.X : K⟦X⟧)‖ * r ^ (1 : ℕ) := by
    intro m
    rcases eq_or_ne m 1 with rfl | hm
    · exact le_rfl
    · simp [PowerSeries.coeff_X, hm, hr]
  simpa using TauCeti.PowerSeries.gaussNorm_eq_of_forall_le hdom

/-- Negation preserves `entireGaussNorm`. -/
@[simp]
theorem entireGaussNorm_neg (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    entireGaussNorm (-h) r = entireGaussNorm h r := by
  simp only [entireGaussNorm_def, PowerSeries.gaussNorm_eq]
  congr 1
  ext i
  simp

/-- At a positive radius, every nonzero entire series has positive Gauss norm. -/
theorem entireGaussNorm_pos {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) {r : ℝ}
    (hr : 0 < r) : 0 < entireGaussNorm h r :=
  TauCeti.PowerSeries.gaussNorm_pos hr
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted ((isEntire_coe h).isRestricted r))
    (Subtype.coe_ne_coe.mpr hh)

/-- At a positive radius, the Gauss norm of an entire series vanishes iff the series is zero. -/
@[simp]
theorem entireGaussNorm_eq_zero_iff (h : PowerSeries.IsEntire.subring K) {r : ℝ} (hr : 0 < r) :
    entireGaussNorm h r = 0 ↔ h = 0 := by
  rw [entireGaussNorm_def, PowerSeries.gaussNorm_eq_zero_iff norm r (h : K⟦X⟧) norm_zero
    norm_nonneg (fun _ ↦ norm_eq_zero.mp) hr
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted ((isEntire_coe h).isRestricted r)),
    ZeroMemClass.coe_eq_zero]

end EntireGaussNormBasic

section GaussNorm

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Multiplicativity of `entireGaussNorm` at every positive radius. -/
theorem entireGaussNorm_mul (h₁ h₂ : PowerSeries.IsEntire.subring K) {r : ℝ} (hr : 0 < r) :
    entireGaussNorm (h₁ * h₂) r = entireGaussNorm h₁ r * entireGaussNorm h₂ r :=
  TauCeti.PowerSeries.gaussNorm_mul_of_isRestricted hr
    ((isEntire_coe h₁).isRestricted r) ((isEntire_coe h₂).isRestricted r)

/-- Ultrametric triangle inequality for `entireGaussNorm` at nonnegative radii. -/
theorem entireGaussNorm_add_le (h₁ h₂ : PowerSeries.IsEntire.subring K) {r : ℝ} (hr : 0 ≤ r) :
    entireGaussNorm (h₁ + h₂) r ≤ max (entireGaussNorm h₁ r) (entireGaussNorm h₂ r) :=
  PowerSeries.gaussNorm_add_le_max norm r (h₁ : K⟦X⟧) (h₂ : K⟦X⟧) hr norm_nonneg
    IsUltrametricDist.isNonarchimedean_norm
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted ((isEntire_coe h₁).isRestricted r))
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted ((isEntire_coe h₂).isRestricted r))

/-- Ultrametric inequality for differences of entire series. -/
theorem entireGaussNorm_sub_le (h₁ h₂ : PowerSeries.IsEntire.subring K) {r : ℝ} (hr : 0 ≤ r) :
    entireGaussNorm (h₁ - h₂) r ≤ max (entireGaussNorm h₁ r) (entireGaussNorm h₂ r) := by
  rw [sub_eq_add_neg]
  simpa using entireGaussNorm_add_le h₁ (-h₂) hr

/-- Ultrametric equality when two entire series have distinct Gauss norms. -/
theorem entireGaussNorm_add_eq_max {h₁ h₂ : PowerSeries.IsEntire.subring K} {r : ℝ} (hr : 0 ≤ r)
    (hne : entireGaussNorm h₁ r ≠ entireGaussNorm h₂ r) :
    entireGaussNorm (h₁ + h₂) r = max (entireGaussNorm h₁ r) (entireGaussNorm h₂ r) := by
  wlog hlt : entireGaussNorm h₁ r < entireGaussNorm h₂ r generalizing h₁ h₂
  · rw [add_comm, max_comm]
    exact this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  rw [max_eq_right hlt.le]
  refine le_antisymm ((entireGaussNorm_add_le h₁ h₂ hr).trans_eq (max_eq_right hlt.le)) ?_
  have hsub : h₂ = (h₁ + h₂) - h₁ := (add_sub_cancel_left h₁ h₂).symm
  have hle : entireGaussNorm h₂ r ≤ max (entireGaussNorm (h₁ + h₂) r) (entireGaussNorm h₁ r) := by
    conv_lhs => rw [hsub]
    exact entireGaussNorm_sub_le (h₁ + h₂) h₁ hr
  rcases le_max_iff.mp hle with h | h
  · exact h
  · exact absurd (hlt.trans_le h) (lt_irrefl _)

/-- Ultrametric equality for differences when two entire series have distinct Gauss norms. -/
theorem entireGaussNorm_sub_eq_max {h₁ h₂ : PowerSeries.IsEntire.subring K} {r : ℝ} (hr : 0 ≤ r)
    (hne : entireGaussNorm h₁ r ≠ entireGaussNorm h₂ r) :
    entireGaussNorm (h₁ - h₂) r = max (entireGaussNorm h₁ r) (entireGaussNorm h₂ r) := by
  rw [sub_eq_add_neg]
  exact (entireGaussNorm_add_eq_max hr (by simpa using hne)).trans (by simp)

/-- Hasse derivative Gauss-norm estimate for entire series:
`|Δ⁽ᵏ⁾ h|_r ≤ r⁻ᵏ |h|_r` for all `r > 0`. -/
theorem entireGaussNorm_hasseDeriv_le (h : PowerSeries.IsEntire.subring K) (k : ℕ) {r : ℝ}
    (hr : 0 < r) :
    (PowerSeries.hasseDeriv k (h : K⟦X⟧)).gaussNorm norm r ≤ r⁻¹ ^ k * entireGaussNorm h r := by
  rw [PowerSeries.gaussNorm_eq]
  refine ciSup_le fun n ↦ ?_
  rw [PowerSeries.coeff_hasseDeriv, ← nsmul_eq_mul]
  have hnorm : ‖((n + k).choose k : ℕ) • PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ ≤
      ‖PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ :=
    IsUltrametricDist.norm_nsmul_le _ _
  have hrk : r⁻¹ ^ k * (‖PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ * r ^ (n + k)) =
      ‖PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ * r ^ n := by
    rw [pow_add, inv_pow, ← mul_assoc ((r ^ k)⁻¹), mul_comm ((r ^ k)⁻¹),
      mul_assoc _ ((r ^ k)⁻¹), mul_left_comm ((r ^ k)⁻¹) (r ^ n),
      inv_mul_cancel₀ (pow_ne_zero k hr.ne'), mul_one]
  calc ‖((n + k).choose k : ℕ) • PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ * r ^ n
      ≤ ‖PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ * r ^ n :=
        mul_le_mul_of_nonneg_right hnorm (pow_nonneg hr.le n)
    _ = r⁻¹ ^ k * (‖PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ * r ^ (n + k)) := hrk.symm
    _ ≤ r⁻¹ ^ k * entireGaussNorm h r := by
        gcongr
        exact PowerSeries.le_gaussNorm norm r (h : K⟦X⟧)
          (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted ((isEntire_coe h).isRestricted r))
          (n + k)

/-- Iterated formal derivative Gauss-norm estimate for entire series:
`|h⁽ᵏ⁾|_r ≤ r⁻ᵏ |h|_r` for all `r > 0`. -/
theorem entireGaussNorm_iterate_derivative_le (h : PowerSeries.IsEntire.subring K) (k : ℕ) {r : ℝ}
    (hr : 0 < r) :
    ((d⁄dX)^[k] (h : K⟦X⟧)).gaussNorm norm r ≤ r⁻¹ ^ k * entireGaussNorm h r := by
  rw [PowerSeries.gaussNorm_eq]
  refine ciSup_le fun n ↦ ?_
  rw [PowerSeries.coeff_iterate_derivative, ← Nat.add_descFactorial_eq_ascFactorial, ← nsmul_eq_mul]
  have hnorm : ‖((n + k).descFactorial k : ℕ) • PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ ≤
      ‖PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ :=
    IsUltrametricDist.norm_nsmul_le _ _
  have hrk : r⁻¹ ^ k * (‖PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ * r ^ (n + k)) =
      ‖PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ * r ^ n := by
    rw [pow_add, inv_pow, ← mul_assoc ((r ^ k)⁻¹), mul_comm ((r ^ k)⁻¹),
      mul_assoc _ ((r ^ k)⁻¹), mul_left_comm ((r ^ k)⁻¹) (r ^ n),
      inv_mul_cancel₀ (pow_ne_zero k hr.ne'), mul_one]
  calc ‖((n + k).descFactorial k : ℕ) • PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ * r ^ n
      ≤ ‖PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ * r ^ n :=
        mul_le_mul_of_nonneg_right hnorm (pow_nonneg hr.le n)
    _ = r⁻¹ ^ k * (‖PowerSeries.coeff (n + k) (h : K⟦X⟧)‖ * r ^ (n + k)) := hrk.symm
    _ ≤ r⁻¹ ^ k * entireGaussNorm h r := by
        gcongr
        exact PowerSeries.le_gaussNorm norm r (h : K⟦X⟧)
          (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted ((isEntire_coe h).isRestricted r))
          (n + k)

end GaussNorm

section MeromorphicGaussNorm

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem gaussNorm_lift_wd {r : ℝ} (hr : 0 < r)
    {h₁ h₂ : PowerSeries.IsEntire.subring K}
    {g₁ g₂ : nonZeroDivisors (PowerSeries.IsEntire.subring K)}
    (heq : Localization.r (nonZeroDivisors (PowerSeries.IsEntire.subring K))
      (h₁, g₁) (h₂, g₂)) :
    entireGaussNorm h₁ r / entireGaussNorm (g₁ : PowerSeries.IsEntire.subring K) r =
      entireGaussNorm h₂ r / entireGaussNorm (g₂ : PowerSeries.IsEntire.subring K) r := by
  have hg₁ : (g₁ : PowerSeries.IsEntire.subring K) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp g₁.property
  have hg₂ : (g₂ : PowerSeries.IsEntire.subring K) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp g₂.property
  obtain ⟨c, hmul⟩ := Localization.r_iff_exists.mp heq
  have hc0 : (c : PowerSeries.IsEntire.subring K) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp c.property
  have hmul' : h₁ * (g₂ : PowerSeries.IsEntire.subring K) =
      h₂ * (g₁ : PowerSeries.IsEntire.subring K) := by
    simpa [mul_comm] using mul_left_cancel₀ hc0 hmul
  have hgn : entireGaussNorm (h₁ * (g₂ : PowerSeries.IsEntire.subring K)) r =
      entireGaussNorm (h₂ * (g₁ : PowerSeries.IsEntire.subring K)) r := by rw [hmul']
  rw [entireGaussNorm_mul _ _ hr, entireGaussNorm_mul _ _ hr] at hgn
  have hn₁ : entireGaussNorm (g₁ : PowerSeries.IsEntire.subring K) r ≠ 0 :=
    (entireGaussNorm_pos hg₁ hr).ne'
  have hn₂ : entireGaussNorm (g₂ : PowerSeries.IsEntire.subring K) r ≠ 0 :=
    (entireGaussNorm_pos hg₂ hr).ne'
  rw [div_eq_div_iff hn₁ hn₂]
  exact hgn

/-- The Gauss norm `|f|_r = |h|_r / |g|_r` of a meromorphic function `f = h / g` at radius `r > 0`
(defaulting to `0` for `r ≤ 0`). -/
noncomputable def gaussNorm (f : MeromorphicFun K) (r : ℝ) : ℝ := by
  classical
  exact if hr : 0 < r then
    Localization.liftOn (f : FractionRing (PowerSeries.IsEntire.subring K))
      (fun h g ↦ entireGaussNorm h r / entireGaussNorm (g : PowerSeries.IsEntire.subring K) r)
      (gaussNorm_lift_wd hr)
  else 0

/-- At nonpositive radii `r ≤ 0`, `gaussNorm f r = 0`. -/
@[simp]
theorem gaussNorm_of_nonpos (f : MeromorphicFun K) {r : ℝ} (hr : r ≤ 0) :
    gaussNorm f r = 0 := by
  classical
  rw [gaussNorm]
  split_ifs with h
  · exact absurd h hr.not_gt
  · rfl

/-- Evaluation of `gaussNorm` on a quotient `ofEntire h / ofEntire g` at `r > 0`. -/
theorem gaussNorm_ofEntire_div (h g : PowerSeries.IsEntire.subring K) (hg : g ≠ 0) {r : ℝ}
    (hr : 0 < r) :
    gaussNorm (ofEntire K h / ofEntire K g) r = entireGaussNorm h r / entireGaussNorm g r := by
  classical
  have hmk : (ofEntire K h / ofEntire K g : FractionRing (PowerSeries.IsEntire.subring K)) =
      Localization.mk h ⟨g, mem_nonZeroDivisors_iff_ne_zero.mpr hg⟩ := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
    rfl
  rw [gaussNorm]
  split_ifs
  rw [hmk, Localization.liftOn_mk]

/-- The Gauss norm of an entire function `ofEntire h` at `r > 0` equals `entireGaussNorm h r`. -/
@[simp]
theorem gaussNorm_ofEntire (h : PowerSeries.IsEntire.subring K) {r : ℝ} (hr : 0 < r) :
    gaussNorm (ofEntire K h) r = entireGaussNorm h r := by
  have h1 : ofEntire K h = ofEntire K h / ofEntire K 1 := by simp
  rw [h1, gaussNorm_ofEntire_div h 1 one_ne_zero hr, entireGaussNorm_one r, div_one]

/-- The Gauss norm of `0` is `0`. -/
@[simp]
theorem gaussNorm_zero (r : ℝ) : gaussNorm (0 : MeromorphicFun K) r = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · exact gaussNorm_of_nonpos 0 hr
  · have h0 : (0 : MeromorphicFun K) = ofEntire K 0 / ofEntire K 1 := by simp
    rw [h0, gaussNorm_ofEntire_div 0 1 one_ne_zero hr, entireGaussNorm_zero, zero_div]

/-- The Gauss norm of `1` at a positive radius is `1`. -/
@[simp]
theorem gaussNorm_one {r : ℝ} (hr : 0 < r) : gaussNorm (1 : MeromorphicFun K) r = 1 := by
  have h1 : (1 : MeromorphicFun K) = ofEntire K 1 := (map_one _).symm
  rw [h1, gaussNorm_ofEntire 1 hr, entireGaussNorm_one r]

/-- The Gauss norm of a constant `algebraMap K (MeromorphicFun K) c` at `r > 0` is `‖c‖`. -/
@[simp]
theorem gaussNorm_algebraMap (c : K) {r : ℝ} (hr : 0 < r) :
    gaussNorm (algebraMap K (MeromorphicFun K) c) r = ‖c‖ := by
  rw [algebraMap_eq_ofEntire, gaussNorm_ofEntire _ hr, entireGaussNorm_C c r]

/-- The Gauss norm of the coordinate function `coord K` at `r > 0` is `r`. -/
@[simp]
theorem gaussNorm_coord {r : ℝ} (hr : 0 < r) : gaussNorm (coord K) r = r := by
  rw [coord, gaussNorm_ofEntire _ hr, entireGaussNorm_X hr.le]

/-- `gaussNorm` is nonnegative. -/
theorem gaussNorm_nonneg (f : MeromorphicFun K) (r : ℝ) : 0 ≤ gaussNorm f r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [gaussNorm_of_nonpos f hr]
  · induction f using MeromorphicFun.induction_on with
    | H h g hg =>
      rw [gaussNorm_ofEntire_div h g hg hr]
      exact div_nonneg (entireGaussNorm_nonneg h r) (entireGaussNorm_nonneg g r)

/-- At a positive radius, every nonzero meromorphic function has positive Gauss norm. -/
theorem gaussNorm_pos {f : MeromorphicFun K} (hf : f ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < gaussNorm f r := by
  induction f using MeromorphicFun.induction_on with
  | H h g hg =>
    have hh : h ≠ 0 := by
      rintro rfl
      exact hf (by simp)
    rw [gaussNorm_ofEntire_div h g hg hr]
    exact div_pos (entireGaussNorm_pos hh hr) (entireGaussNorm_pos hg hr)

/-- At a positive radius, `gaussNorm f r = 0 ↔ f = 0`. -/
@[simp]
theorem gaussNorm_eq_zero_iff {f : MeromorphicFun K} {r : ℝ} (hr : 0 < r) :
    gaussNorm f r = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, gaussNorm_zero]⟩
  by_contra hf
  exact (gaussNorm_pos hf hr).ne' h0

/-- Multiplicativity of `gaussNorm` on `MeromorphicFun K` at positive radii. -/
theorem gaussNorm_mul (f g : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    gaussNorm (f * g) r = gaussNorm f r * gaussNorm g r := by
  induction f using MeromorphicFun.induction_on with
  | H h₁ g₁ hg₁ =>
    induction g using MeromorphicFun.induction_on with
    | H h₂ g₂ hg₂ =>
      have hmul : (ofEntire K h₁ / ofEntire K g₁) * (ofEntire K h₂ / ofEntire K g₂) =
          ofEntire K (h₁ * h₂) / ofEntire K (g₁ * g₂) := by
        rw [map_mul, map_mul]
        ring
      rw [hmul, gaussNorm_ofEntire_div (h₁ * h₂) (g₁ * g₂) (mul_ne_zero hg₁ hg₂) hr,
        gaussNorm_ofEntire_div h₁ g₁ hg₁ hr, gaussNorm_ofEntire_div h₂ g₂ hg₂ hr,
        entireGaussNorm_mul h₁ h₂ hr, entireGaussNorm_mul g₁ g₂ hr]
      ring

/-- Inversion property of `gaussNorm` at positive radii. -/
theorem gaussNorm_inv (f : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    gaussNorm f⁻¹ r = (gaussNorm f r)⁻¹ := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · apply eq_inv_of_mul_eq_one_left
    rw [← gaussNorm_mul f⁻¹ f hr, inv_mul_cancel₀ hf, gaussNorm_one hr]

/-- Division property of `gaussNorm` at positive radii. -/
theorem gaussNorm_div (f g : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    gaussNorm (f / g) r = gaussNorm f r / gaussNorm g r := by
  rw [div_eq_mul_inv, gaussNorm_mul f g⁻¹ hr, gaussNorm_inv g hr, div_eq_mul_inv]

/-- Natural-number powers preserve `gaussNorm` at positive radii. -/
@[simp]
theorem gaussNorm_pow (f : MeromorphicFun K) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    gaussNorm (f ^ n) r = gaussNorm f r ^ n := by
  induction n with
  | zero => simp [gaussNorm_one hr]
  | succ n ih => rw [pow_succ, pow_succ, gaussNorm_mul _ f hr, ih]

/-- Integer powers preserve `gaussNorm` at positive radii. -/
@[simp]
theorem gaussNorm_zpow (f : MeromorphicFun K) (n : ℤ) {r : ℝ} (hr : 0 < r) :
    gaussNorm (f ^ n) r = gaussNorm f r ^ n := by
  cases n with
  | ofNat n => simpa using gaussNorm_pow f n hr
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, gaussNorm_inv _ hr, gaussNorm_pow f (n + 1) hr]

/-- Negation preserves `gaussNorm`. -/
@[simp]
theorem gaussNorm_neg (f : MeromorphicFun K) (r : ℝ) : gaussNorm (-f) r = gaussNorm f r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [gaussNorm_of_nonpos _ hr]
  · induction f using MeromorphicFun.induction_on with
    | H h g hg =>
      have hneg : -(ofEntire K h / ofEntire K g) = ofEntire K (-h) / ofEntire K g := by
        rw [map_neg]
        ring
      rw [hneg, gaussNorm_ofEntire_div (-h) g hg hr, gaussNorm_ofEntire_div h g hg hr,
        entireGaussNorm_neg]

/-- Ultrametric inequality for `gaussNorm` on `MeromorphicFun K` at positive radii. -/
theorem gaussNorm_add_le (f g : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    gaussNorm (f + g) r ≤ max (gaussNorm f r) (gaussNorm g r) := by
  induction f using MeromorphicFun.induction_on with
  | H h₁ g₁ hg₁ =>
    induction g using MeromorphicFun.induction_on with
    | H h₂ g₂ hg₂ =>
      have hf₁ : ofEntire K h₁ / ofEntire K g₁ =
          ofEntire K (h₁ * g₂) / ofEntire K (g₁ * g₂) := by
        have hg2' : ofEntire K g₂ ≠ 0 := by simpa using hg₂
        rw [map_mul, map_mul]
        field_simp
      have hg₁' : ofEntire K h₂ / ofEntire K g₂ =
          ofEntire K (h₂ * g₁) / ofEntire K (g₁ * g₂) := by
        have hg1' : ofEntire K g₁ ≠ 0 := by simpa using hg₁
        rw [map_mul, map_mul]
        field_simp
      rw [hf₁, hg₁', ← add_div, ← map_add,
        gaussNorm_ofEntire_div (h₁ * g₂ + h₂ * g₁) (g₁ * g₂) (mul_ne_zero hg₁ hg₂) hr,
        gaussNorm_ofEntire_div (h₁ * g₂) (g₁ * g₂) (mul_ne_zero hg₁ hg₂) hr,
        gaussNorm_ofEntire_div (h₂ * g₁) (g₁ * g₂) (mul_ne_zero hg₁ hg₂) hr]
      rcases le_total (entireGaussNorm (h₁ * g₂) r) (entireGaussNorm (h₂ * g₁) r) with hle | hle
      · exact le_trans (div_le_div_of_nonneg_right
          ((entireGaussNorm_add_le _ _ hr.le).trans_eq (max_eq_right hle))
          (entireGaussNorm_nonneg _ r)) (le_max_right _ _)
      · exact le_trans (div_le_div_of_nonneg_right
          ((entireGaussNorm_add_le _ _ hr.le).trans_eq (max_eq_left hle))
          (entireGaussNorm_nonneg _ r)) (le_max_left _ _)

/-- Ultrametric inequality for differences on `MeromorphicFun K` at positive radii. -/
theorem gaussNorm_sub_le (f g : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    gaussNorm (f - g) r ≤ max (gaussNorm f r) (gaussNorm g r) := by
  rw [sub_eq_add_neg]
  simpa using gaussNorm_add_le f (-g) hr

/-- Ultrametric equality for sums of meromorphic functions with distinct Gauss norms. -/
theorem gaussNorm_add_eq_max {f g : MeromorphicFun K} {r : ℝ} (hr : 0 < r)
    (hne : gaussNorm f r ≠ gaussNorm g r) :
    gaussNorm (f + g) r = max (gaussNorm f r) (gaussNorm g r) := by
  wlog hlt : gaussNorm f r < gaussNorm g r generalizing f g
  · rw [add_comm, max_comm]
    exact this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  rw [max_eq_right hlt.le]
  refine le_antisymm ((gaussNorm_add_le f g hr).trans_eq (max_eq_right hlt.le)) ?_
  have hle : gaussNorm g r ≤ max (gaussNorm (f + g) r) (gaussNorm f r) := by
    conv_lhs => rw [← add_sub_cancel_left f g]
    exact gaussNorm_sub_le (f + g) f hr
  rcases le_max_iff.mp hle with h | h
  · exact h
  · exact absurd (hlt.trans_le h) (lt_irrefl _)

/-- Ultrametric equality for differences of meromorphic functions with distinct Gauss norms. -/
theorem gaussNorm_sub_eq_max {f g : MeromorphicFun K} {r : ℝ} (hr : 0 < r)
    (hne : gaussNorm f r ≠ gaussNorm g r) :
    gaussNorm (f - g) r = max (gaussNorm f r) (gaussNorm g r) := by
  rw [sub_eq_add_neg]
  exact (gaussNorm_add_eq_max hr (by simpa using hne)).trans (by simp)

/-- Ultrametric bound for finite sums of meromorphic functions at positive radii. -/
theorem gaussNorm_sum_le {ι : Type*} (s : Finset ι) (u : ι → MeromorphicFun K) {r : ℝ}
    (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ i ∈ s, gaussNorm (u i) r ≤ M) :
    gaussNorm (∑ i ∈ s, u i) r ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (gaussNorm_add_le _ _ hr).trans
      (max_le (hu a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)))

/-- Ultrametric bound for finite products of meromorphic functions at positive radii. -/
theorem gaussNorm_prod {ι : Type*} (s : Finset ι) (u : ι → MeromorphicFun K) {r : ℝ}
    (hr : 0 < r) :
    gaussNorm (∏ i ∈ s, u i) r = ∏ i ∈ s, gaussNorm (u i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussNorm_one hr]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, gaussNorm_mul _ _ hr, ih]

end MeromorphicGaussNorm

end PaperLib.NonarchimedeanNevanlinna
