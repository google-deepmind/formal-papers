module

public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Data.Finsupp.BigOperators
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Arens–Eells Space, Finite Wasserstein-1 Metric, and Lipschitz Barycenters

This module develops the Arens–Eells pre-Banach space of finitely supported zero-mass signed
measures on a metric space, proves finite-support Kantorovich–Rubinstein duality via
`TauCeti.exists_cost_eq_finiteDualValue` and `LipschitzOnWith.extend_real`, equips finitely
supported probability measures with the $1$-Wasserstein metric, constructs isometric convex
embeddings into real normed spaces for both finitely supported probability measures and Polish
$1$-Wasserstein spaces, and formalizes $C$-Lipschitz barycenters.

## Main declarations

- `OptimalTransport.FiniteProbMeasure`, `OptimalTransport.FiniteProbMeasure.dirac`,
  `OptimalTransport.FiniteProbMeasure.support`, `OptimalTransport.FiniteProbMeasure.integral`,
  `OptimalTransport.FiniteProbMeasure.convexComb`, `OptimalTransport.FiniteProbMeasure.map`.
- `OptimalTransport.ZeroMassSignedMeasure`, `OptimalTransport.ZeroMassSignedMeasure.krNorm`.
- `OptimalTransport.FiniteProbMeasure.IsCoupling`,
  `OptimalTransport.FiniteProbMeasure.wassersteinDist`,
  `OptimalTransport.FiniteProbMeasure.wassersteinDist_eq_krNorm_sub`.
- `OptimalTransport.FiniteProbMeasure.toZeroMass`,
  `OptimalTransport.FiniteProbMeasure.isometry_toZeroMass`,
  `OptimalTransport.FiniteProbMeasure.convex_range_toZeroMass`,
  `OptimalTransport.FiniteProbMeasure.exists_isometry_convex_range`.
- `OptimalTransport.LipZero`, `OptimalTransport.wassersteinToDual`,
  `OptimalTransport.isometry_wassersteinToDual`,
  `OptimalTransport.convex_range_wassersteinToDual`.
- `OptimalTransport.IsLipschitzBarycenter`, `OptimalTransport.HasLipschitzBarycenter`,
  `OptimalTransport.linearBarycenter`, `OptimalTransport.isLipschitzBarycenter_linearBarycenter`,
  `OptimalTransport.hasLipschitzBarycenter_normedSpace`.

## References

* Bart Jacobs, *Drawing with Distance*, arXiv:2405.18182 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace OptimalTransport

/-! ### 1. Finitely supported probability measures -/

/-- A finitely supported probability measure on `X`: a nonnegative finitely supported real mass
function summing to `1`. -/
@[ext]
structure FiniteProbMeasure (X : Type*) where
  /-- The underlying finitely supported weight function. -/
  toFun : X →₀ ℝ
  /-- Every point carries nonnegative mass. -/
  nonneg : ∀ x, 0 ≤ toFun x
  /-- The total mass over all points equals `1`. -/
  sum_eq_one : toFun.sum (fun _ w ↦ w) = 1

namespace FiniteProbMeasure
section Basic
variable {X Y : Type*}

/-- The finite support of a finitely supported probability measure. -/
def support (μ : FiniteProbMeasure X) : Finset X := μ.toFun.support

theorem support_def (μ : FiniteProbMeasure X) : μ.support = μ.toFun.support := rfl

@[simp, grind =] theorem mem_support_iff (μ : FiniteProbMeasure X) (x : X) :
    x ∈ μ.support ↔ μ.toFun x ≠ 0 := Finsupp.mem_support_iff

@[simp] theorem sum_support_eq_one (μ : FiniteProbMeasure X) :
    ∑ x ∈ μ.support, μ.toFun x = 1 := μ.sum_eq_one

/-- Every finitely supported probability measure has nonempty support. -/
theorem support_nonempty (μ : FiniteProbMeasure X) : μ.support.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := μ.sum_support_eq_one; rw [h, Finset.sum_empty] at h1; exact zero_ne_one h1

/-- The Dirac probability measure concentrated at `x : X`. -/
def dirac (x : X) : FiniteProbMeasure X where
  toFun := Finsupp.single x 1
  nonneg y := by classical rw [Finsupp.single_apply]; split_ifs <;> norm_num
  sum_eq_one := Finsupp.sum_single_index rfl

@[simp, grind =] theorem dirac_toFun (x : X) : (dirac x).toFun = Finsupp.single x 1 := rfl

@[simp, grind =] theorem support_dirac (x : X) : (dirac x).support = {x} := by simp [support_def]

/-- `FiniteProbMeasure.dirac` is injective. -/
theorem dirac_injective : Function.Injective (dirac (X := X)) := fun x y h ↦ by
  by_contra hxy; have hval := congrArg (fun μ : FiniteProbMeasure X ↦ μ.toFun x) h
  simp [Ne.symm hxy] at hval

/-- Expectation of a real-valued function against a finitely supported probability measure. -/
def integral (μ : FiniteProbMeasure X) (f : X → ℝ) : ℝ := μ.toFun.sum (fun x w ↦ w * f x)

theorem integral_def (μ : FiniteProbMeasure X) (f : X → ℝ) :
    μ.integral f = μ.toFun.sum (fun x w ↦ w * f x) := rfl

@[simp, grind =] theorem integral_dirac (x : X) (f : X → ℝ) : (dirac x).integral f = f x := by
  simp [integral_def]

@[simp] theorem integral_const (μ : FiniteProbMeasure X) (c : ℝ) :
    μ.integral (fun _ ↦ c) = c := by
  rw [integral_def, Finsupp.sum, ← Finset.sum_mul,
    show ∑ i ∈ μ.toFun.support, μ.toFun i = 1 from μ.sum_eq_one, one_mul]

theorem integral_add (μ : FiniteProbMeasure X) (f g : X → ℝ) :
    μ.integral (fun x ↦ f x + g x) = μ.integral f + μ.integral g := by
  simp only [integral_def, Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem integral_smul (μ : FiniteProbMeasure X) (c : ℝ) (f : X → ℝ) :
    μ.integral (fun x ↦ c * f x) = c * μ.integral f := by
  simp only [integral_def, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem integral_sub (μ : FiniteProbMeasure X) (f g : X → ℝ) :
    μ.integral (fun x ↦ f x - g x) = μ.integral f - μ.integral g := by
  simp only [integral_def, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]

theorem integral_mono (μ : FiniteProbMeasure X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.integral f ≤ μ.integral g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

/-- Convex combination `(1 - t) μ + t ν` for `t ∈ [0, 1]`. -/
def convexComb (μ ν : FiniteProbMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    FiniteProbMeasure X where
  toFun := (1 - t) • μ.toFun + t • ν.toFun
  nonneg x := add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (μ.nonneg x)) (mul_nonneg ht0 (ν.nonneg x))
  sum_eq_one := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, μ.sum_eq_one, ν.sum_eq_one]; ring

@[simp, grind =] theorem convexComb_toFun (μ ν : FiniteProbMeasure X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (μ.convexComb ν ht0 ht1).toFun = (1 - t) • μ.toFun + t • ν.toFun := rfl

@[simp] theorem integral_convexComb (μ ν : FiniteProbMeasure X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (f : X → ℝ) :
    (μ.convexComb ν ht0 ht1).integral f = (1 - t) * μ.integral f + t * ν.integral f := by
  rw [integral_def, convexComb_toFun,
    Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum, integral_def]

/-- Pushforward of a finitely supported probability measure along `f : X → Y`. -/
def map (μ : FiniteProbMeasure X) (f : X → Y) : FiniteProbMeasure Y where
  toFun := μ.toFun.mapDomain f
  nonneg y := by
    classical
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    dsimp only; rw [Finsupp.single_apply]; split_ifs; exacts [μ.nonneg x, le_rfl]
  sum_eq_one := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; exact μ.sum_eq_one

@[simp, grind =] theorem map_toFun (μ : FiniteProbMeasure X) (f : X → Y) :
    (μ.map f).toFun = μ.toFun.mapDomain f := rfl

@[simp] theorem map_dirac (x : X) (f : X → Y) : (dirac x).map f = dirac (f x) := by
  ext y; simp [Finsupp.mapDomain_single]

@[simp, grind =] theorem integral_map (μ : FiniteProbMeasure X) (f : X → Y) (g : Y → ℝ) :
    (μ.map f).integral g = μ.integral (g ∘ f) := by
  rw [integral_def, map_toFun,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]; rfl

end Basic
end FiniteProbMeasure

/-! ### 2. Zero-mass signed measures and the Kantorovich–Rubinstein (Arens–Eells) norm -/

/-- A finitely supported signed measure on `X` of total mass `0` (element of $\mathcal{F}_0(X)$). -/
@[ext]
structure ZeroMassSignedMeasure (X : Type*) where
  /-- The underlying finitely supported real mass function. -/
  toFun : X →₀ ℝ
  /-- The total signed mass vanishes. -/
  sum_eq_zero : toFun.sum (fun _ w ↦ w) = 0

namespace ZeroMassSignedMeasure
section Algebraic
variable {X : Type*}

/-- Integration of a real-valued function against a zero-mass signed measure. -/
def integral (ν : ZeroMassSignedMeasure X) (f : X → ℝ) : ℝ := ν.toFun.sum (fun x w ↦ w * f x)

theorem integral_def (ν : ZeroMassSignedMeasure X) (f : X → ℝ) :
    ν.integral f = ν.toFun.sum (fun x w ↦ w * f x) := rfl

/-- Difference of two finitely supported probability measures as a zero-mass signed measure. -/
def ofSub (μ ν : FiniteProbMeasure X) : ZeroMassSignedMeasure X where
  toFun := μ.toFun - ν.toFun
  sum_eq_zero := by
    rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl), μ.sum_eq_one, ν.sum_eq_one, sub_self]

@[simp, grind =] theorem ofSub_toFun (μ ν : FiniteProbMeasure X) :
    (ofSub μ ν).toFun = μ.toFun - ν.toFun := rfl

@[simp, grind =] theorem integral_ofSub (μ ν : FiniteProbMeasure X) (f : X → ℝ) :
    (ofSub μ ν).integral f = μ.integral f - ν.integral f := by
  rw [integral_def, ofSub_toFun, Finsupp.sum_sub_index (fun _ _ _ ↦ sub_mul _ _ _)]; rfl

/-- Zero element of `ZeroMassSignedMeasure X`. -/
instance instZero : Zero (ZeroMassSignedMeasure X) := ⟨⟨0, by simp⟩⟩

/-- Addition of zero-mass signed measures. -/
instance instAdd : Add (ZeroMassSignedMeasure X) :=
  ⟨fun μ ν ↦ ⟨μ.toFun + ν.toFun, by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), μ.sum_eq_zero, ν.sum_eq_zero,
      add_zero]⟩⟩

/-- Negation of a zero-mass signed measure. -/
instance instNeg : Neg (ZeroMassSignedMeasure X) :=
  ⟨fun ν ↦ ⟨-ν.toFun, by
    rw [Finsupp.sum_neg_index (fun _ ↦ rfl), Finsupp.sum, Finset.sum_neg_distrib]
    exact neg_eq_zero.2 ν.sum_eq_zero⟩⟩

/-- Subtraction of zero-mass signed measures. -/
instance instSub : Sub (ZeroMassSignedMeasure X) :=
  ⟨fun μ ν ↦ ⟨μ.toFun - ν.toFun, by
    rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl), μ.sum_eq_zero, ν.sum_eq_zero, sub_self]⟩⟩

/-- Real scalar multiplication on `ZeroMassSignedMeasure X`. -/
instance instSMul : SMul ℝ (ZeroMassSignedMeasure X) :=
  ⟨fun c ν ↦ ⟨c • ν.toFun, by
    rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum, ν.sum_eq_zero, mul_zero]⟩⟩

@[simp, grind =] theorem zero_toFun : (0 : ZeroMassSignedMeasure X).toFun = 0 := rfl

@[simp, grind =] theorem add_toFun (μ ν : ZeroMassSignedMeasure X) :
    (μ + ν).toFun = μ.toFun + ν.toFun := rfl

@[simp, grind =] theorem neg_toFun (ν : ZeroMassSignedMeasure X) : (-ν).toFun = -ν.toFun := rfl

@[simp, grind =] theorem sub_toFun (μ ν : ZeroMassSignedMeasure X) :
    (μ - ν).toFun = μ.toFun - ν.toFun := rfl

@[simp, grind =] theorem smul_toFun (c : ℝ) (ν : ZeroMassSignedMeasure X) :
    (c • ν).toFun = c • ν.toFun := rfl

/-- Additive commutative group structure on `ZeroMassSignedMeasure X`. -/
instance instAddCommGroup : AddCommGroup (ZeroMassSignedMeasure X) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := by ext x; exact add_assoc (a.toFun x) (b.toFun x) (c.toFun x)
  zero_add a := by ext x; exact zero_add (a.toFun x)
  add_zero a := by ext x; exact add_zero (a.toFun x)
  neg_add_cancel a := by ext x; exact neg_add_cancel (a.toFun x)
  add_comm a b := by ext x; exact add_comm (a.toFun x) (b.toFun x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a.toFun x) (b.toFun x)

/-- Real vector space structure on `ZeroMassSignedMeasure X`. -/
instance instModule : Module ℝ (ZeroMassSignedMeasure X) where
  one_smul a := by ext x; exact one_mul (a.toFun x)
  mul_smul c d a := by ext x; exact mul_assoc c d (a.toFun x)
  smul_zero c := by ext x; exact mul_zero c
  smul_add c a b := by ext x; exact mul_add c (a.toFun x) (b.toFun x)
  add_smul c d a := by ext x; exact add_mul c d (a.toFun x)
  zero_smul a := by ext x; exact zero_mul (a.toFun x)

@[simp] theorem integral_zero (f : X → ℝ) : (0 : ZeroMassSignedMeasure X).integral f = 0 := by
  simp [integral_def]

@[simp] theorem integral_add (μ ν : ZeroMassSignedMeasure X) (f : X → ℝ) :
    (μ + ν).integral f = μ.integral f + ν.integral f := by
  rw [integral_def, add_toFun,
    Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]; rfl

@[simp] theorem integral_neg (ν : ZeroMassSignedMeasure X) (f : X → ℝ) :
    (-ν).integral f = -ν.integral f := by
  rw [integral_def, neg_toFun, Finsupp.sum_neg_index (fun _ ↦ zero_mul _)]
  simp only [integral_def, neg_mul, Finsupp.sum, Finset.sum_neg_distrib]

@[simp] theorem integral_sub (μ ν : ZeroMassSignedMeasure X) (f : X → ℝ) :
    (μ - ν).integral f = μ.integral f - ν.integral f := by
  rw [sub_eq_add_neg, integral_add, integral_neg, sub_eq_add_neg]

@[simp] theorem integral_smul (c : ℝ) (ν : ZeroMassSignedMeasure X) (f : X → ℝ) :
    (c • ν).integral f = c * ν.integral f := by
  rw [integral_def, smul_toFun, Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
  simp only [smul_eq_mul, mul_assoc, ← Finsupp.mul_sum, integral_def]

@[simp] theorem integral_const (ν : ZeroMassSignedMeasure X) (c : ℝ) :
    ν.integral (fun _ ↦ c) = 0 := by
  rw [integral_def, Finsupp.sum, ← Finset.sum_mul,
    show ∑ i ∈ ν.toFun.support, ν.toFun i = 0 from ν.sum_eq_zero, zero_mul]

theorem integral_sub_const (ν : ZeroMassSignedMeasure X) (f : X → ℝ) (c : ℝ) :
    ν.integral (fun x ↦ f x - c) = ν.integral f := by
  rw [integral_def, Finsupp.sum]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [show ∑ i ∈ ν.toFun.support, ν.toFun i = 0 from ν.sum_eq_zero, zero_mul, sub_zero,
    integral_def, Finsupp.sum]

@[simp] theorem ofSub_self (μ : FiniteProbMeasure X) : ofSub μ μ = 0 := by ext x; simp

theorem ofSub_add_ofSub (μ ν ρ : FiniteProbMeasure X) :
    ofSub μ ν + ofSub ν ρ = ofSub μ ρ := by ext x; simp

theorem ofSub_neg (μ ν : FiniteProbMeasure X) : -ofSub μ ν = ofSub ν μ := by ext x; simp

end Algebraic

section Normed
variable {X : Type*} [MetricSpace X]

/-- The Kantorovich–Rubinstein (Arens–Eells) norm on `ZeroMassSignedMeasure X`: the supremum of
`|∫ f dν|` over all `1`-Lipschitz functions `f : X → ℝ`. -/
def krNorm (ν : ZeroMassSignedMeasure X) : ℝ :=
  sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |ν.integral f| = r}

theorem krNorm_def (ν : ZeroMassSignedMeasure X) :
    krNorm ν = sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |ν.integral f| = r} := rfl

private theorem krSet_nonempty (ν : ZeroMassSignedMeasure X) :
    {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |ν.integral f| = r}.Nonempty :=
  ⟨0, fun _ ↦ 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le, by simp⟩

private theorem krSet_bddAbove (ν : ZeroMassSignedMeasure X) :
    BddAbove {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |ν.integral f| = r} := by
  by_cases h0 : ν.toFun.support = ∅
  · exact ⟨0, by rintro _ ⟨_, -, rfl⟩; simp [integral_def, Finsupp.sum, h0]⟩
  · obtain ⟨x₀, -⟩ := Finset.ne_empty_iff_nonempty.1 h0
    refine ⟨∑ x ∈ ν.toFun.support, |ν.toFun x| * dist x x₀, ?_⟩
    rintro _ ⟨f, hf, rfl⟩; rw [← ν.integral_sub_const f (f x₀), integral_def, Finsupp.sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun x _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using hf.dist_le_mul x x₀) (abs_nonneg _)

/-- Every `1`-Lipschitz test function satisfies `|ν.integral f| ≤ krNorm ν`. -/
theorem abs_integral_le_krNorm (ν : ZeroMassSignedMeasure X) {f : X → ℝ}
    (hf : LipschitzWith 1 f) : |ν.integral f| ≤ krNorm ν := le_csSup (krSet_bddAbove ν) ⟨f, hf, rfl⟩

theorem krNorm_nonneg (ν : ZeroMassSignedMeasure X) : 0 ≤ krNorm ν := by
  simpa using abs_integral_le_krNorm ν ((LipschitzWith.const (0 : ℝ)).weaken zero_le)

@[simp] theorem krNorm_zero : krNorm (0 : ZeroMassSignedMeasure X) = 0 :=
  le_antisymm (csSup_le (krSet_nonempty 0) (by rintro _ ⟨_, -, rfl⟩; simp)) (krNorm_nonneg 0)

theorem krNorm_add_le (μ ν : ZeroMassSignedMeasure X) : krNorm (μ + ν) ≤ krNorm μ + krNorm ν :=
  csSup_le (krSet_nonempty _) <| by
    rintro _ ⟨f, hf, rfl⟩; rw [integral_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_integral_le_krNorm μ hf)
      (abs_integral_le_krNorm ν hf))

theorem krNorm_smul (c : ℝ) (ν : ZeroMassSignedMeasure X) : krNorm (c • ν) = |c| * krNorm ν := by
  by_cases hc : c = 0
  · subst hc; simp
  have hle (a : ℝ) (η : ZeroMassSignedMeasure X) : krNorm (a • η) ≤ |a| * krNorm η :=
    csSup_le (krSet_nonempty _) fun _ ⟨f, hf, hr⟩ ↦ by
      rw [← hr, integral_smul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_krNorm η hf) (abs_nonneg a)
  refine le_antisymm (hle c ν) ?_
  have hpos : 0 < |c| := abs_pos.2 hc
  have hinv := mul_le_mul_of_nonneg_left (hle c⁻¹ (c • ν)) hpos.le
  rwa [inv_smul_smul₀ hc, abs_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hinv

theorem krNorm_neg (ν : ZeroMassSignedMeasure X) : krNorm (-ν) = krNorm ν := by
  simpa using krNorm_smul (-1 : ℝ) ν

/-- Positive definiteness of `krNorm`: a zero-mass signed measure with `krNorm ν = 0` vanishes. -/
theorem eq_zero_of_krNorm_eq_zero {ν : ZeroMassSignedMeasure X} (h : krNorm ν = 0) : ν = 0 := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ : ν.toFun.support.Nonempty := Finset.ne_empty_iff_nonempty.1 fun hemp ↦
    hne (ZeroMassSignedMeasure.ext (Finsupp.support_eq_empty.1 hemp))
  have hnx : ν.toFun x ≠ 0 := Finsupp.mem_support_iff.1 hx
  have hT : (ν.toFun.support.erase x).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum := Finset.add_sum_erase _ (fun y ↦ ν.toFun y) hx
    rw [hemp, Finset.sum_empty, add_zero] at hsum; exact hnx (hsum.trans ν.sum_eq_zero)
  let ε : ℝ := (ν.toFun.support.erase x).inf' hT (fun y ↦ dist x y)
  have hε : 0 < ε :=
    (Finset.lt_inf'_iff hT).2 fun y hy ↦ dist_pos.2 (Finset.ne_of_mem_erase hy).symm
  let f : X → ℝ := fun y ↦ max 0 (ε - dist y x)
  have hf : LipschitzWith 1 f := LipschitzWith.of_le_add fun y z ↦
    max_le (add_nonneg (le_max_left _ _) dist_nonneg) <| by
      linarith [le_max_right (0 : ℝ) (ε - dist z x), dist_triangle z y x, dist_comm y z]
  have hint : ν.integral f = ν.toFun x * ε := by
    rw [integral_def, Finsupp.sum, ← Finset.add_sum_erase _ _ hx, show f x = ε by simp [f, hε.le],
      Finset.sum_eq_zero fun y hy ↦ by
        rw [show f y = 0 from max_eq_left (sub_nonpos.2 <| by
          rw [dist_comm]; exact Finset.inf'_le (f := fun z ↦ dist x z) hy), mul_zero], add_zero]
  have hbound := abs_integral_le_krNorm ν hf
  rw [h, hint, abs_mul, abs_of_pos hε] at hbound; linarith [mul_pos (abs_pos.2 hnx) hε]

/-- Normed additive commutative group structure on `ZeroMassSignedMeasure X` induced by `krNorm`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ZeroMassSignedMeasure X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := krNorm, map_zero' := krNorm_zero, add_le' := krNorm_add_le, neg' := krNorm_neg,
      eq_zero_of_map_eq_zero' := fun _ ↦ eq_zero_of_krNorm_eq_zero }

theorem norm_def (ν : ZeroMassSignedMeasure X) : ‖ν‖ = krNorm ν := rfl

/-- Real normed space structure on `ZeroMassSignedMeasure X`. -/
instance instNormedSpace : NormedSpace ℝ (ZeroMassSignedMeasure X) where
  norm_smul_le c ν := by rw [norm_def, norm_def, Real.norm_eq_abs, krNorm_smul]

end Normed
end ZeroMassSignedMeasure

/-! ### 3. Finite-coupling Wasserstein-1 distance and Kantorovich–Rubinstein duality -/

namespace FiniteProbMeasure
section Coupling
variable {X : Type*}

/-- A finitely supported coupling `π : X × X →₀ ℝ` of two finitely supported probability measures
`μ` and `ν`: all weights are nonnegative and its coordinate pushforwards match `μ` and `ν`. -/
def IsCoupling (μ ν : FiniteProbMeasure X) (π : X × X →₀ ℝ) : Prop :=
  (∀ p, 0 ≤ π p) ∧ π.mapDomain Prod.fst = μ.toFun ∧ π.mapDomain Prod.snd = ν.toFun

theorem isCoupling_def (μ ν : FiniteProbMeasure X) (π : X × X →₀ ℝ) :
    IsCoupling μ ν π =
      ((∀ p, 0 ≤ π p) ∧ π.mapDomain Prod.fst = μ.toFun ∧ π.mapDomain Prod.snd = ν.toFun) := rfl

@[simp, grind =] theorem isCoupling_iff (μ ν : FiniteProbMeasure X) (π : X × X →₀ ℝ) :
    IsCoupling μ ν π ↔
      (∀ p, 0 ≤ π p) ∧ π.mapDomain Prod.fst = μ.toFun ∧ π.mapDomain Prod.snd = ν.toFun := Iff.rfl

theorem IsCoupling.sum_fst {μ ν : FiniteProbMeasure X} {π : X × X →₀ ℝ}
    (hπ : IsCoupling μ ν π) (f : X → ℝ) : π.sum (fun p w ↦ w * f p.1) = μ.integral f := by
  rw [integral_def, ← hπ.2.1,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]

theorem IsCoupling.sum_snd {μ ν : FiniteProbMeasure X} {π : X × X →₀ ℝ}
    (hπ : IsCoupling μ ν π) (f : X → ℝ) : π.sum (fun p w ↦ w * f p.2) = ν.integral f := by
  rw [integral_def, ← hπ.2.2,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]

/-- The independent product coupling of two finitely supported probability measures. -/
def prodCoupling (μ ν : FiniteProbMeasure X) : X × X →₀ ℝ :=
  μ.toFun.sum fun x wx ↦ ν.toFun.sum fun y wy ↦ Finsupp.single (x, y) (wx * wy)

/-- The independent product coupling satisfies `IsCoupling`. -/
theorem isCoupling_prodCoupling (μ ν : FiniteProbMeasure X) :
    IsCoupling μ ν (prodCoupling μ ν) := by
  classical
  have hsingle (a : X) (s : Finset X) (w : X → ℝ) :
      ∑ k ∈ s, Finsupp.single a (w k) = Finsupp.single a (∑ k ∈ s, w k) :=
    (map_sum (Finsupp.singleAddHom a) w s).symm
  have hμ1 : ∑ x ∈ μ.toFun.support, μ.toFun x = 1 := μ.sum_eq_one
  have hν1 : ∑ y ∈ ν.toFun.support, ν.toFun y = 1 := ν.sum_eq_one
  refine ⟨fun p ↦ ?_, ?_, ?_⟩
  · rw [prodCoupling, Finsupp.sum_apply]; refine Finset.sum_nonneg fun x _ ↦ ?_
    dsimp only; rw [Finsupp.sum_apply]; refine Finset.sum_nonneg fun y _ ↦ ?_
    dsimp only; rw [Finsupp.single_apply]; split_ifs
    exacts [mul_nonneg (μ.nonneg x) (ν.nonneg y), le_rfl]
  · simp only [prodCoupling, Finsupp.sum, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    simp_rw [hsingle, ← Finset.mul_sum, hν1, mul_one]
    exact Finsupp.sum_single μ.toFun
  · simp only [prodCoupling, Finsupp.sum, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    rw [Finset.sum_comm]; simp_rw [hsingle, ← Finset.sum_mul, hμ1, one_mul]
    exact Finsupp.sum_single ν.toFun

/-- The point-mass coupling `Finsupp.single (x, y) 1` couples `dirac x` and `dirac y`. -/
theorem isCoupling_single_dirac (x y : X) :
    IsCoupling (dirac x) (dirac y) (Finsupp.single (x, y) 1) := by
  classical
  refine ⟨fun p ↦ ?_, by simp [Finsupp.mapDomain_single], by simp [Finsupp.mapDomain_single]⟩
  rw [Finsupp.single_apply]; split_ifs <;> norm_num

/-- The basepointed Arens–Eells embedding `μ ↦ μ - δ_{x₀}` into `ZeroMassSignedMeasure X`. -/
def toZeroMass (x₀ : X) (μ : FiniteProbMeasure X) : ZeroMassSignedMeasure X :=
  ZeroMassSignedMeasure.ofSub μ (dirac x₀)

theorem toZeroMass_def (x₀ : X) (μ : FiniteProbMeasure X) :
    toZeroMass x₀ μ = ZeroMassSignedMeasure.ofSub μ (dirac x₀) := rfl

theorem toZeroMass_sub (x₀ : X) (μ ν : FiniteProbMeasure X) :
    toZeroMass x₀ μ - toZeroMass x₀ ν = ZeroMassSignedMeasure.ofSub μ ν := by
  ext x; simp [toZeroMass_def]

/-- The image of `FiniteProbMeasure X` under `toZeroMass x₀` is convex in
`ZeroMassSignedMeasure X`. -/
theorem convex_range_toZeroMass (x₀ : X) : Convex ℝ (Set.range (toZeroMass x₀)) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  refine ⟨μ.convexComb ν hb (by linarith), ?_⟩
  ext x; simp only [toZeroMass_def, ZeroMassSignedMeasure.ofSub_toFun,
    ZeroMassSignedMeasure.add_toFun, ZeroMassSignedMeasure.smul_toFun, convexComb_toFun,
    sub_apply, add_apply, smul_apply, smul_eq_mul]
  rw [show a = 1 - b by linarith]; ring

private theorem sum_single_eq_toFun {S : Finset X} (ρ : FiniteProbMeasure X)
    (hρ : ρ.support ⊆ S) (w : {x : X // x ∈ S} → ℝ) (hw : ∀ i, w i = ρ.toFun i.val) :
    ∑ i : {x : X // x ∈ S}, Finsupp.single i.val (w i) = ρ.toFun := by
  classical ext x; rw [sum_apply]; simp only [Finsupp.single_apply]
  by_cases hx : x ∈ S
  · rw [Finset.sum_eq_single (⟨x, hx⟩ : {x : X // x ∈ S})
      (fun i _ hi ↦ ite_eq_right fun h ↦ hi (Subtype.ext h.symm))
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hw]
  · rw [Finsupp.notMem_support_iff.1 (fun h ↦ hx (hρ h))]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun (h : x = i.val) ↦ hx (h.symm ▸ i.property)
end Coupling

section Wasserstein
variable {X : Type*} [MetricSpace X]

/-- The finite-coupling $1$-Wasserstein distance between two finitely supported probability
measures on a metric space `X`. -/
def wassersteinDist (μ ν : FiniteProbMeasure X) : ℝ :=
  sInf {r : ℝ | ∃ π : X × X →₀ ℝ, IsCoupling μ ν π ∧ π.sum (fun p w ↦ w * dist p.1 p.2) = r}

theorem wassersteinDist_def (μ ν : FiniteProbMeasure X) :
    wassersteinDist μ ν =
      sInf {r : ℝ | ∃ π : X × X →₀ ℝ, IsCoupling μ ν π ∧
        π.sum (fun p w ↦ w * dist p.1 p.2) = r} := rfl

private theorem couplingCostSet_bddBelow (μ ν : FiniteProbMeasure X) :
    BddBelow {r : ℝ | ∃ π : X × X →₀ ℝ, IsCoupling μ ν π ∧
      π.sum (fun p w ↦ w * dist p.1 p.2) = r} :=
  ⟨0, by rintro _ ⟨π, hπ, rfl⟩; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hπ.1 p) dist_nonneg⟩

private theorem krNorm_ofSub_le_coupling_cost {μ ν : FiniteProbMeasure X} {π : X × X →₀ ℝ}
    (hπ : IsCoupling μ ν π) :
    ‖ZeroMassSignedMeasure.ofSub μ ν‖ ≤ π.sum (fun p w ↦ w * dist p.1 p.2) := by
  rw [ZeroMassSignedMeasure.norm_def, ZeroMassSignedMeasure.krNorm_def]
  refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le, by simp⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  rw [ZeroMassSignedMeasure.integral_ofSub, ← hπ.sum_fst f, ← hπ.sum_snd f,
    Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun p _ ↦ by
    rw [abs_mul, abs_of_nonneg (hπ.1 p)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using hf.dist_le_mul p.1 p.2) (hπ.1 p)

/-- **Finite Kantorovich–Rubinstein duality.** On any metric space `X`, the finite-coupling
$1$-Wasserstein distance between two finitely supported probability measures equals the
Kantorovich–Rubinstein (Arens–Eells) norm of their difference `μ - ν`. -/
theorem wassersteinDist_eq_krNorm_sub (μ ν : FiniteProbMeasure X) :
    wassersteinDist μ ν = ‖ZeroMassSignedMeasure.ofSub μ ν‖ := by
  classical
  refine le_antisymm ?_ (le_csInf ⟨_, prodCoupling μ ν, isCoupling_prodCoupling μ ν, rfl⟩
    fun _ ⟨π, hπ, hr⟩ ↦ hr ▸ krNorm_ofSub_le_coupling_cost hπ)
  let S : Finset X := μ.support ∪ ν.support; let ι := {x : X // x ∈ S}
  have hsum_one (ρ : FiniteProbMeasure X) (hρ : ρ.support ⊆ S) :
      ∑ i : ι, ENNReal.ofReal (ρ.toFun i.val) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ρ.nonneg i.val),
      Finset.sum_coe_sort S (fun x ↦ ρ.toFun x),
      ← Finset.sum_subset hρ (fun x _ hx ↦ Finsupp.notMem_support_iff.1 hx),
      ρ.sum_support_eq_one, ENNReal.ofReal_one]
  let μS : PMF ι := PMF.ofFintype _ (hsum_one μ Finset.subset_union_left)
  let νS : PMF ι := PMF.ofFintype _ (hsum_one ν Finset.subset_union_right)
  let c : ι × ι → ℝ := fun p ↦ dist p.1.val p.2.val
  obtain ⟨A, φ, ψ, -, hfeas, hdual_eq⟩ := TauCeti.exists_cost_eq_finiteDualValue c μS νS
  let π : X × X →₀ ℝ := ∑ i : ι, ∑ j : ι, Finsupp.single (i.val, j.val) (A.toRealFun (i, j))
  have hcollapse (a : X) (w : ι → ℝ) :
      ∑ k : ι, Finsupp.single a (w k) = Finsupp.single a (∑ k : ι, w k) :=
    (map_sum (Finsupp.singleAddHom a) w Finset.univ).symm
  have hπ_cpl : IsCoupling μ ν π := ⟨fun p ↦ by
      simp only [π, sum_apply]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      rw [Finsupp.single_apply]; split_ifs; exacts [A.toRealFun_nonneg (i, j), le_rfl],
    by simp only [π, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, hcollapse]
       exact sum_single_eq_toFun μ Finset.subset_union_left _ fun i ↦ by
         rw [A.sum_toRealFun_row i]; exact ENNReal.toReal_ofReal (μ.nonneg i.val),
    by simp only [π, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
       rw [Finset.sum_comm]; simp only [hcollapse]
       exact sum_single_eq_toFun ν Finset.subset_union_right _ fun j ↦ by
         rw [A.sum_toRealFun_col j]; exact ENNReal.toReal_ofReal (ν.nonneg j.val)⟩
  have hπ_cost : π.sum (fun p w ↦ w * dist p.1 p.2) = A.cost c := by
    let h : X × X → ℝ → ℝ := fun p w ↦ w * dist p.1 p.2
    change π.sum h = A.cost c
    rw [show π.sum h = ∑ i : ι, ∑ j : ι, A.toRealFun (i, j) * dist i.val j.val by
      rw [← Finsupp.sum_finsetSum_index (h := h) (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finsupp.sum_finsetSum_index (h := h) (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      exact Finset.sum_congr rfl fun j _ ↦ Finsupp.sum_single_index (h := h) (zero_mul _),
      TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have : Nonempty ι := ⟨⟨μ.support_nonempty.choose,
    Finset.mem_union_left _ μ.support_nonempty.choose_spec⟩⟩
  let g : ι → ℝ := fun i ↦ ⨅ j : ι, (dist i.val j.val - ψ j)
  have hbdd (i : ι) : BddBelow (range fun j : ι ↦ dist i.val j.val - ψ j) := Finite.bddBelow_range _
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_le_add fun i i' ↦ by
    rw [← sub_le_iff_le_add, Subtype.dist_eq]
    exact le_ciInf fun j ↦ by linarith [ciInf_le (hbdd i) j, dist_triangle i.val i'.val j.val]
  let gRaw : X → ℝ := fun x ↦ if hx : x ∈ (S : Set X) then g ⟨x, hx⟩ else 0
  obtain ⟨f, hf_lip, hfg⟩ := (lipschitzOnWith_iff_restrict.2 <|
    show LipschitzWith 1 ((S : Set X).domRestrict gRaw) by
      rwa [show (S : Set X).domRestrict gRaw =
        g from funext fun y ↦ dite_eq_left y.property]).extend_real
  have hsum_int (ρ : FiniteProbMeasure X) (hρ : ρ.support ⊆ S) :
      ∑ i : ι, (ENNReal.ofReal (ρ.toFun i.val)).toReal * g i = ρ.integral f := by
    rw [show ∑ i : ι, (ENNReal.ofReal (ρ.toFun i.val)).toReal * g i =
        ∑ i : ι, ρ.toFun i.val * f i.val from Finset.sum_congr rfl fun i _ ↦ by
      rw [show f i.val = g i by simpa [gRaw, Finset.mem_coe, i.property] using
        (hfg (Finset.mem_coe.2 i.property)).symm, ENNReal.toReal_ofReal (ρ.nonneg i.val)],
      Finset.sum_coe_sort S (fun x ↦ ρ.toFun x * f x),
      ← Finset.sum_subset hρ (fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.1 hx, zero_mul])]; rfl
  have hdual_le : A.cost c ≤ ∑ i : ι, (μS i).toReal * g i + ∑ j : ι, (νS j).toReal * (-g j) := by
    rw [hdual_eq, TauCeti.finiteDualValue_def]
    exact add_le_add
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (le_ciInf fun j ↦ by linarith [hfeas i j]) ENNReal.toReal_nonneg)
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (by have h1 := ciInf_le (hbdd j) j; rw [dist_self, zero_sub] at h1; linarith)
        ENNReal.toReal_nonneg)
  refine ((csInf_le (couplingCostSet_bddBelow μ ν) ⟨π, hπ_cpl, hπ_cost⟩).trans hdual_le).trans ?_
  simp only [mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [show ∑ i : ι, (μS i).toReal * g i = μ.integral f from hsum_int μ Finset.subset_union_left,
    show ∑ j : ι, (νS j).toReal * g j = ν.integral f from hsum_int ν Finset.subset_union_right,
    ← ZeroMassSignedMeasure.integral_ofSub]
  exact (le_abs_self _).trans (ZeroMassSignedMeasure.abs_integral_le_krNorm _ hf_lip)

/-- Metric space structure on `FiniteProbMeasure X` induced by `wassersteinDist`. -/
instance instMetricSpace : MetricSpace (FiniteProbMeasure X) where
  dist := wassersteinDist
  dist_self μ := by rw [wassersteinDist_eq_krNorm_sub, ZeroMassSignedMeasure.ofSub_self, norm_zero]
  dist_comm μ ν := by
    simp only [wassersteinDist_eq_krNorm_sub]; rw [← ZeroMassSignedMeasure.ofSub_neg, norm_neg]
  dist_triangle μ ν ρ := by
    simp only [wassersteinDist_eq_krNorm_sub]
    rw [← ZeroMassSignedMeasure.ofSub_add_ofSub μ ν ρ]; exact norm_add_le _ _
  eq_of_dist_eq_zero {μ ν} h := by
    rw [wassersteinDist_eq_krNorm_sub, norm_eq_zero] at h
    ext x; simpa [sub_eq_zero] using congrArg (fun η : ZeroMassSignedMeasure X ↦ η.toFun x) h

theorem dist_def (μ ν : FiniteProbMeasure X) : dist μ ν = wassersteinDist μ ν := rfl

theorem dist_eq_krNorm_sub (μ ν : FiniteProbMeasure X) :
    dist μ ν = ‖ZeroMassSignedMeasure.ofSub μ ν‖ := wassersteinDist_eq_krNorm_sub μ ν

/-- Upper bound on the $1$-Wasserstein distance from any finite coupling. -/
theorem dist_le_of_coupling {μ ν : FiniteProbMeasure X} {π : X × X →₀ ℝ}
    (hπ : IsCoupling μ ν π) : dist μ ν ≤ π.sum (fun p w ↦ w * dist p.1 p.2) :=
  csInf_le (couplingCostSet_bddBelow μ ν) ⟨π, hπ, rfl⟩

/-- Every `1`-Lipschitz function satisfies `|∫ f dμ - ∫ f dν| ≤ dist μ ν`. -/
theorem integral_sub_le_dist (μ ν : FiniteProbMeasure X) {f : X → ℝ} (hf : LipschitzWith 1 f) :
    |μ.integral f - ν.integral f| ≤ dist μ ν := by
  rw [dist_eq_krNorm_sub, ZeroMassSignedMeasure.norm_def,
    ← ZeroMassSignedMeasure.integral_ofSub μ ν f]
  exact ZeroMassSignedMeasure.abs_integral_le_krNorm _ hf

@[simp] theorem dist_dirac_dirac (x y : X) : dist (dirac x) (dirac y) = dist x y := by
  refine le_antisymm ?_ ?_
  · simpa [Finsupp.sum_single_index] using dist_le_of_coupling (isCoupling_single_dirac x y)
  · simpa [dist_self, abs_of_nonneg dist_nonneg] using
      integral_sub_le_dist (dirac x) (dirac y) (LipschitzWith.dist_left y)

/-- The Dirac embedding `x ↦ dirac x` is an isometry into `FiniteProbMeasure X`. -/
theorem isometry_dirac : Isometry (dirac (X := X)) := Isometry.of_dist_eq dist_dirac_dirac

/-! ### 4. Isometric convex embedding of `FiniteProbMeasure X` -/

/-- The map `toZeroMass x₀` is an isometry from `FiniteProbMeasure X` into
`ZeroMassSignedMeasure X`. -/
theorem isometry_toZeroMass (x₀ : X) : Isometry (toZeroMass x₀) :=
  Isometry.of_dist_eq fun μ ν ↦ by rw [dist_eq_norm, toZeroMass_sub, dist_eq_krNorm_sub]
end Wasserstein

/-- For every metric space `X`, $(\mathcal{P}_{\mathrm{fin}}(X), W_1)$ is isometric to a convex
subset of the real normed space `ZeroMassSignedMeasure X`. -/
theorem exists_isometry_convex_range (X : Type*) [MetricSpace X] :
    ∃ ι : FiniteProbMeasure X → ZeroMassSignedMeasure X,
      Isometry ι ∧ Convex ℝ (Set.range ι) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX; exact ⟨toZeroMass x₀, isometry_toZeroMass x₀, convex_range_toZeroMass x₀⟩
  · let ι : FiniteProbMeasure X → ZeroMassSignedMeasure X :=
      fun μ ↦ False.elim (hX ⟨μ.support_nonempty.choose⟩)
    refine ⟨ι, Isometry.of_dist_eq fun μ ↦ False.elim (hX ⟨μ.support_nonempty.choose⟩), ?_⟩
    rw [Set.eq_empty_of_forall_notMem (s := Set.range ι) fun _ h ↦
      let ⟨μ, _⟩ := h; hX ⟨μ.support_nonempty.choose⟩]
    exact convex_empty
end FiniteProbMeasure

/-! ### 5. Pointed Lipschitz space `LipZero` and Polish Wasserstein-1 embedding -/

/-- The real normed space of Lipschitz functions `f : M → ℝ` vanishing at basepoint `o : M`,
normed by their optimal Lipschitz constant. -/
@[ext]
structure LipZero (M : Type*) [MetricSpace M] (o : M) where
  /-- The underlying real-valued function on `M`. -/
  toFun : M → ℝ
  /-- Existence of a finite Lipschitz constant. -/
  lipschitz : ∃ K : ℝ≥0, LipschitzWith K toFun
  /-- Vanishing at the basepoint `o`. -/
  map_zero_pt : toFun o = 0

namespace LipZero
section NormedSpace
variable {M : Type*} [MetricSpace M] {o : M}

/-- Coercion of `LipZero M o` to a function `M → ℝ`. -/
instance instFunLike : FunLike (LipZero M o) M ℝ where
  coe := LipZero.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : M → ℝ) (hlip : ∃ K : ℝ≥0, LipschitzWith K f) (h0 : f o = 0) :
    ((⟨f, hlip, h0⟩ : LipZero M o) : M → ℝ) = f := rfl

@[simp] theorem apply_basepoint (f : LipZero M o) : f o = 0 := f.map_zero_pt

/-- Zero element of `LipZero M o`. -/
instance instZero : Zero (LipZero M o) := ⟨⟨fun _ ↦ 0, ⟨0, LipschitzWith.const 0⟩, rfl⟩⟩

/-- Addition in `LipZero M o`. -/
instance instAdd : Add (LipZero M o) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x + g x,
    let ⟨Kf, hf⟩ := f.lipschitz; let ⟨Kg, hg⟩ := g.lipschitz; ⟨Kf + Kg, hf.add hg⟩, by simp⟩⟩

/-- Negation in `LipZero M o`. -/
instance instNeg : Neg (LipZero M o) :=
  ⟨fun f ↦ ⟨fun x ↦ -f x, let ⟨K, hf⟩ := f.lipschitz; ⟨K, hf.neg⟩, by simp⟩⟩

/-- Subtraction in `LipZero M o`. -/
instance instSub : Sub (LipZero M o) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x - g x,
    let ⟨Kf, hf⟩ := f.lipschitz; let ⟨Kg, hg⟩ := g.lipschitz; ⟨Kf + Kg, hf.sub hg⟩, by simp⟩⟩

/-- Real scalar multiplication in `LipZero M o`. -/
instance instSMul : SMul ℝ (LipZero M o) :=
  ⟨fun c f ↦ ⟨fun x ↦ c * f x, by
    obtain ⟨K, hf⟩ := f.lipschitz; let c₀ : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
    refine ⟨c₀ * K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change |c * f.toFun x - c * f.toFun y| ≤ (c₀ * K : ℝ≥0) * dist x y
    rw [← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le_mul x y)
      (abs_nonneg c), by simp⟩⟩

@[simp, grind =] theorem zero_apply (x : M) : (0 : LipZero M o) x = 0 := rfl

@[simp, grind =] theorem add_apply (f g : LipZero M o) (x : M) : (f + g) x = f x + g x := rfl

@[simp, grind =] theorem neg_apply (f : LipZero M o) (x : M) : (-f) x = -f x := rfl

@[simp, grind =] theorem sub_apply (f g : LipZero M o) (x : M) : (f - g) x = f x - g x := rfl

@[simp, grind =] theorem smul_apply (c : ℝ) (f : LipZero M o) (x : M) : (c • f) x = c * f x := rfl

/-- Additive commutative group structure on `LipZero M o`. -/
instance instAddCommGroup : AddCommGroup (LipZero M o) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)

/-- Real vector space structure on `LipZero M o`. -/
instance instModule : Module ℝ (LipZero M o) where
  one_smul a := by ext x; exact one_mul (a x)
  mul_smul c d a := by ext x; exact mul_assoc c d (a x)
  smul_zero c := by ext x; exact mul_zero c
  smul_add c a b := by ext x; exact mul_add c (a x) (b x)
  add_smul c d a := by ext x; exact add_mul c d (a x)
  zero_smul a := by ext x; exact zero_mul (a x)

/-- The optimal Lipschitz constant of `f : LipZero M o`. -/
def lipschitzConst (f : LipZero M o) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : M, |f x - f y| ≤ C * dist x y}

theorem lipschitzConst_def (f : LipZero M o) :
    lipschitzConst f = sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : M, |f x - f y| ≤ C * dist x y} := rfl

private theorem lipSet_nonempty (f : LipZero M o) :
    {C : ℝ | 0 ≤ C ∧ ∀ x y : M, |f x - f y| ≤ C * dist x y}.Nonempty :=
  let ⟨K, hK⟩ := f.lipschitz
  ⟨K, K.coe_nonneg, fun x y ↦ by
    change |f.toFun x - f.toFun y| ≤ K * dist x y; simpa [Real.dist_eq] using hK.dist_le_mul x y⟩

theorem lipschitzConst_nonneg (f : LipZero M o) : 0 ≤ lipschitzConst f :=
  le_csInf (lipSet_nonempty f) fun _ hC ↦ hC.1

/-- Every `f : LipZero M o` attains its optimal Lipschitz bound `lipschitzConst f`. -/
theorem abs_sub_le_lipschitzConst_mul_dist (f : LipZero M o) (x y : M) :
    |f x - f y| ≤ lipschitzConst f * dist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hd : 0 < dist x y := dist_pos.2 hxy
  rw [← div_le_iff₀ hd]; exact le_csInf (lipSet_nonempty f) fun _ hC ↦ (div_le_iff₀ hd).2 (hC.2 x y)

theorem lipschitzConst_le_iff (f : LipZero M o) {C : ℝ} (hC : 0 ≤ C) :
    lipschitzConst f ≤ C ↔ ∀ x y : M, |f x - f y| ≤ C * dist x y :=
  ⟨fun h x y ↦ (abs_sub_le_lipschitzConst_mul_dist f x y).trans
    (mul_le_mul_of_nonneg_right h dist_nonneg), fun h ↦ csInf_le ⟨0, fun _ hc ↦ hc.1⟩ ⟨hC, h⟩⟩

theorem abs_apply_le_lipschitzConst_mul_dist (f : LipZero M o) (x : M) :
    |f x| ≤ lipschitzConst f * dist x o := by
  simpa [apply_basepoint] using abs_sub_le_lipschitzConst_mul_dist f x o

theorem lipschitzWith_lipschitzConst (f : LipZero M o) :
    LipschitzWith ⟨lipschitzConst f, lipschitzConst_nonneg f⟩ f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]; exact abs_sub_le_lipschitzConst_mul_dist f x y

@[simp] theorem lipschitzConst_zero : lipschitzConst (0 : LipZero M o) = 0 :=
  le_antisymm ((lipschitzConst_le_iff 0 le_rfl).2 fun _ _ ↦ by simp) (lipschitzConst_nonneg 0)

theorem lipschitzConst_add_le (f g : LipZero M o) :
    lipschitzConst (f + g) ≤ lipschitzConst f + lipschitzConst g :=
  (lipschitzConst_le_iff _ (add_nonneg (lipschitzConst_nonneg f) (lipschitzConst_nonneg g))).2
    fun x y ↦ by
      rw [show (f + g) x - (f + g) y = (f x - f y) + (g x - g y) by simp [add_apply]; ring, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub_le_lipschitzConst_mul_dist f x y)
        (abs_sub_le_lipschitzConst_mul_dist g x y))

theorem lipschitzConst_smul (c : ℝ) (f : LipZero M o) :
    lipschitzConst (c • f) = |c| * lipschitzConst f := by
  have hle (a : ℝ) (g : LipZero M o) : lipschitzConst (a • g) ≤ |a| * lipschitzConst g :=
    (lipschitzConst_le_iff _ (mul_nonneg (abs_nonneg a) (lipschitzConst_nonneg g))).2 fun x y ↦ by
      simp only [smul_apply, ← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_lipschitzConst_mul_dist g x y) (abs_nonneg a)
  by_cases hc : c = 0
  · subst hc; simp
  refine le_antisymm (hle c f) ?_
  have hpos : 0 < |c| := abs_pos.2 hc
  have hmul := mul_le_mul_of_nonneg_left (hle c⁻¹ (c • f)) hpos.le
  rwa [inv_smul_smul₀ hc, abs_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

theorem lipschitzConst_neg (f : LipZero M o) : lipschitzConst (-f) = lipschitzConst f := by
  simpa using lipschitzConst_smul (-1 : ℝ) f

theorem eq_zero_of_lipschitzConst_eq_zero {f : LipZero M o} (h : lipschitzConst f = 0) :
    f = 0 := by
  ext x; have hx := abs_apply_le_lipschitzConst_mul_dist f x; rw [h, zero_mul] at hx
  exact abs_nonpos_iff.1 hx

/-- Normed additive commutative group structure on `LipZero M o`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (LipZero M o) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := lipschitzConst, map_zero' := lipschitzConst_zero, add_le' := lipschitzConst_add_le,
      neg' := lipschitzConst_neg,
      eq_zero_of_map_eq_zero' := fun _ ↦ eq_zero_of_lipschitzConst_eq_zero }

theorem norm_def (f : LipZero M o) : ‖f‖ = lipschitzConst f := rfl

/-- Real normed space structure on `LipZero M o`. -/
instance instNormedSpace : NormedSpace ℝ (LipZero M o) where
  norm_smul_le c f := by rw [norm_def, norm_def, Real.norm_eq_abs, lipschitzConst_smul]

/-- An element of `LipZero M o` lies in the closed unit ball iff it is `1`-Lipschitz. -/
theorem norm_le_one_iff_lipschitzWith (f : LipZero M o) : ‖f‖ ≤ 1 ↔ LipschitzWith 1 f := by
  rw [norm_def, lipschitzConst_le_iff f zero_le_one]
  exact ⟨fun h ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [Real.dist_eq] using h x y,
    fun h x y ↦ by simpa [Real.dist_eq] using h.dist_le_mul x y⟩

/-- Every `f : LipZero M o` is integrable against any law in `TauCeti.WassersteinSpace 1 M`. -/
theorem integrable [MeasurableSpace M] [OpensMeasurableSpace M] (μ : TauCeti.WassersteinSpace 1 M)
    (f : LipZero M o) : Integrable (fun x ↦ f x) ((μ : ProbabilityMeasure M) : Measure M) :=
  μ.hasFiniteMoment.integrable_of_lipschitzWith f.lipschitzWith_lipschitzConst

end NormedSpace
end LipZero

section PolishWassersteinEmbedding
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

/-- Evaluation of `μ ∈ W₁(M)` as a continuous linear functional `f ↦ ∫ x, f x ∂μ` on
`LipZero M o`. -/
def wassersteinToDual (o : M) (μ : TauCeti.WassersteinSpace 1 M) :
    StrongDual ℝ (LipZero M o) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂((μ : ProbabilityMeasure M) : Measure M)
      map_add' := fun f g ↦ integral_add (f.integrable μ) (g.integrable μ)
      map_smul' := fun c f ↦ by
        simpa only [LipZero.smul_apply, RingHom.id_apply, smul_eq_mul] using
          integral_const_mul c (fun x ↦ f x) }
    (∫ x, dist x o ∂((μ : ProbabilityMeasure M) : Measure M)) fun f ↦ by
      have hdist := μ.hasFiniteMoment.integrable_of_lipschitzWith (LipschitzWith.dist_left o)
      rw [Real.norm_eq_abs, LinearMap.coe_mk, AddHom.coe_mk]
      exact abs_integral_le_integral_abs.trans <|
        (integral_mono (f.integrable μ).abs (hdist.const_mul ‖f‖)
          fun x ↦ f.abs_apply_le_lipschitzConst_mul_dist x).trans_eq (by
            rw [integral_const_mul, mul_comm])

@[simp, grind =] theorem wassersteinToDual_apply (o : M) (μ : TauCeti.WassersteinSpace 1 M)
    (f : LipZero M o) :
    wassersteinToDual o μ f = ∫ x, f x ∂((μ : ProbabilityMeasure M) : Measure M) := rfl

/-- **Convexity of the $1$-Wasserstein image.** The range of `wassersteinToDual o` is a convex
subset of `StrongDual ℝ (LipZero M o)`. -/
theorem convex_range_wassersteinToDual (o : M) : Convex ℝ (Set.range (wassersteinToDual o)) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  obtain ⟨ρ, hρ⟩ := TauCeti.WassersteinSpace.exists_coe_eq_smul_add_smul hab' μ ν
  refine ⟨ρ, ?_⟩; ext f
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    wassersteinToDual_apply, hρ, integral_add_measure
      ((f.integrable μ).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable ν).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
end PolishWassersteinEmbedding

section PolishIsometry
variable {M : Type*} [MetricSpace M] [CompleteSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]

/-- **Isometric embedding of the Polish $1$-Wasserstein space.** On a Polish metric space `M` with
basepoint `o`, `wassersteinToDual o` is an isometry from `TauCeti.WassersteinSpace 1 M` into
`StrongDual ℝ (LipZero M o)`. -/
theorem isometry_wassersteinToDual (o : M) : Isometry (wassersteinToDual o) := by
  refine Isometry.of_dist_eq fun μ ν ↦ ?_
  rw [dist_eq_norm]
  set T : StrongDual ℝ (LipZero M o) := wassersteinToDual o μ - wassersteinToDual o ν
  set μM : Measure M := ((μ : ProbabilityMeasure M) : Measure M)
  set νM : Measure M := ((ν : ProbabilityMeasure M) : Measure M)
  have hne := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
  have hle_unit (h : LipZero M o) (hh : ‖h‖ ≤ 1) : T h ≤ dist μ ν := by
    have h2 := ENNReal.toReal_mono hne <|
      TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        ((LipZero.norm_le_one_iff_lipschitzWith h).1 hh) (h.integrable μ) (h.integrable ν)
    rw [← TauCeti.WassersteinSpace.dist_def μ ν] at h2
    by_cases hsign : 0 ≤ T h
    · exact (ENNReal.toReal_ofReal hsign).symm.trans_le h2
    · linarith [dist_nonneg (x := μ) (y := ν)]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound T dist_nonneg fun f ↦ ?_) ?_
  · by_cases hf0 : ‖f‖ = 0
    · simp [norm_eq_zero.1 hf0]
    have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    let g : LipZero M o := (‖f‖⁻¹) • f
    have hg : ‖g‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hfpos, inv_mul_cancel₀ hf0]
    have habs : |T g| ≤ dist μ ν := abs_le.2 ⟨by
      have hneg := hle_unit (-g) (by rw [norm_neg]; exact hg.le); rw [map_neg] at hneg; linarith,
      hle_unit g hg.le⟩
    rw [show T g = ‖f‖⁻¹ * T f by simp [g], abs_mul, abs_inv, abs_of_pos hfpos,
      inv_mul_le_iff₀ hfpos, mul_comm] at habs
    simpa [Real.norm_eq_abs] using habs
  · rw [TauCeti.WassersteinSpace.dist_def μ ν]
    have hed : TauCeti.wassersteinEDist 1 μM νM ≤ ENNReal.ofReal ‖T‖ := by
      rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero μ.hasFiniteMoment
        ν.hasFiniteMoment o]
      refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hfo ↦ ENNReal.ofReal_le_ofReal ?_
      let F : LipZero M o := ⟨f, ⟨1, hf⟩, hfo⟩
      exact ((le_abs_self (T F)).trans (by simpa [Real.norm_eq_abs] using T.le_opNorm F)).trans <|
        (mul_le_mul_of_nonneg_left ((LipZero.norm_le_one_iff_lipschitzWith F).2 hf)
          (norm_nonneg T)).trans_eq (mul_one _)
    simpa [ENNReal.toReal_ofReal (norm_nonneg T)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
end PolishIsometry

/-! ### 6. Lipschitz barycenters and canonical normed-space barycenter -/

section Barycenter
/-- A map `β : FiniteProbMeasure X → X` is a **`C`-Lipschitz barycenter** on a metric space `X`
if it is `C`-Lipschitz with respect to the $1$-Wasserstein metric and fixes every Dirac mass. -/
def IsLipschitzBarycenter (X : Type*) [MetricSpace X] (C : ℝ≥0)
    (β : FiniteProbMeasure X → X) : Prop :=
  LipschitzWith C β ∧ ∀ x : X, β (FiniteProbMeasure.dirac x) = x

theorem isLipschitzBarycenter_def (X : Type*) [MetricSpace X] (C : ℝ≥0)
    (β : FiniteProbMeasure X → X) :
    IsLipschitzBarycenter X C β =
      (LipschitzWith C β ∧ ∀ x : X, β (FiniteProbMeasure.dirac x) = x) := rfl

@[simp, grind =] theorem isLipschitzBarycenter_iff (X : Type*) [MetricSpace X] (C : ℝ≥0)
    (β : FiniteProbMeasure X → X) :
    IsLipschitzBarycenter X C β ↔
      LipschitzWith C β ∧ ∀ x : X, β (FiniteProbMeasure.dirac x) = x := Iff.rfl

/-- A metric space `X` admits a **`C`-Lipschitz barycenter** if there exists a `C`-Lipschitz
barycenter `β : FiniteProbMeasure X → X`. -/
def HasLipschitzBarycenter (X : Type*) [MetricSpace X] (C : ℝ≥0) : Prop :=
  ∃ β : FiniteProbMeasure X → X, IsLipschitzBarycenter X C β

theorem hasLipschitzBarycenter_def (X : Type*) [MetricSpace X] (C : ℝ≥0) :
    HasLipschitzBarycenter X C =
      (∃ β : FiniteProbMeasure X → X, IsLipschitzBarycenter X C β) := rfl

@[simp, grind =] theorem hasLipschitzBarycenter_iff (X : Type*) [MetricSpace X] (C : ℝ≥0) :
    HasLipschitzBarycenter X C ↔
      ∃ β : FiniteProbMeasure X → X, IsLipschitzBarycenter X C β := Iff.rfl

theorem IsLipschitzBarycenter.mono {X : Type*} [MetricSpace X] {C C' : ℝ≥0}
    {β : FiniteProbMeasure X → X} (h : IsLipschitzBarycenter X C β) (hCC' : C ≤ C') :
    IsLipschitzBarycenter X C' β := ⟨h.1.weaken hCC', h.2⟩

theorem HasLipschitzBarycenter.mono {X : Type*} [MetricSpace X] {C C' : ℝ≥0}
    (h : HasLipschitzBarycenter X C) (hCC' : C ≤ C') : HasLipschitzBarycenter X C' :=
  let ⟨β, hβ⟩ := h; ⟨β, hβ.mono hCC'⟩

/-- The canonical linear expectation barycenter `μ ↦ ∑ x, μ(x) • x` on a real normed space `E`. -/
def linearBarycenter (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : FiniteProbMeasure E) : E := μ.toFun.sum (fun x w ↦ w • x)

theorem linearBarycenter_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : FiniteProbMeasure E) : linearBarycenter E μ = μ.toFun.sum (fun x w ↦ w • x) := rfl

@[simp, grind =] theorem linearBarycenter_dirac (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) : linearBarycenter E (FiniteProbMeasure.dirac x) = x := by
  simp [linearBarycenter_def]

@[simp] theorem linearBarycenter_convexComb (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ ν : FiniteProbMeasure E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    linearBarycenter E (μ.convexComb ν ht0 ht1) =
      (1 - t) • linearBarycenter E μ + t • linearBarycenter E ν := by
  rw [linearBarycenter_def, FiniteProbMeasure.convexComb_toFun,
    Finsupp.sum_add_index' (fun x ↦ zero_smul ℝ x) (fun x w₁ w₂ ↦ add_smul w₁ w₂ x),
    Finsupp.sum_smul_index' (fun x ↦ zero_smul ℝ x),
    Finsupp.sum_smul_index' (fun x ↦ zero_smul ℝ x)]
  simp only [smul_eq_mul, mul_smul, Finsupp.sum, ← Finset.smul_sum, linearBarycenter_def]

/-- The linear expectation map is a `1`-Lipschitz barycenter on every real normed space `E`. -/
theorem isLipschitzBarycenter_linearBarycenter (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsLipschitzBarycenter E 1 (linearBarycenter E) := by
  refine ⟨LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_, linearBarycenter_dirac E⟩
  rw [NNReal.coe_one, one_mul, FiniteProbMeasure.dist_def, FiniteProbMeasure.wassersteinDist_def]
  refine le_csInf ⟨_, FiniteProbMeasure.prodCoupling μ ν,
    FiniteProbMeasure.isCoupling_prodCoupling μ ν, rfl⟩ fun _ ⟨π, hπ, hr⟩ ↦ ?_
  rw [← hr, dist_eq_norm, linearBarycenter_def, linearBarycenter_def, ← hπ.2.1, ← hπ.2.2,
    Finsupp.sum_mapDomain_index (fun x ↦ zero_smul ℝ x) (fun x w₁ w₂ ↦ add_smul w₁ w₂ x),
    Finsupp.sum_mapDomain_index (fun x ↦ zero_smul ℝ x) (fun x w₁ w₂ ↦ add_smul w₁ w₂ x),
    Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun p _ ↦ by
    dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hπ.1 p), dist_eq_norm]

/-- Every real normed space admits a `1`-Lipschitz barycenter. -/
theorem hasLipschitzBarycenter_normedSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasLipschitzBarycenter E 1 := ⟨linearBarycenter E, isLipschitzBarycenter_linearBarycenter E⟩
end Barycenter

/-! ### 7. Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses
/-- Positive witness: `ℝ` admits a `1`-Lipschitz barycenter. -/
theorem hasLipschitzBarycenter_real : HasLipschitzBarycenter ℝ 1 :=
  hasLipschitzBarycenter_normedSpace ℝ

/-- Explicit midpoint evaluation of `linearBarycenter ℝ` on `(1/2) δ₀ + (1/2) δ₂`. -/
theorem linearBarycenter_real_midpoint :
    linearBarycenter ℝ ((FiniteProbMeasure.dirac (0 : ℝ)).convexComb (FiniteProbMeasure.dirac 2)
      (t := 1 / 2) (by norm_num) (by norm_num)) = 1 := by
  rw [linearBarycenter_convexComb, linearBarycenter_dirac, linearBarycenter_dirac]; norm_num

/-- Nonzero norm witness in `ZeroMassSignedMeasure ℝ`: `‖δ₀ - δ₁‖ = 1`. -/
theorem norm_ofSub_dirac_zero_one_real :
    ‖ZeroMassSignedMeasure.ofSub
      (FiniteProbMeasure.dirac (0 : ℝ)) (FiniteProbMeasure.dirac 1)‖ = 1 := by
  rw [← FiniteProbMeasure.dist_eq_krNorm_sub, FiniteProbMeasure.dist_dirac_dirac]; simp

/-- Negative witness: the constant zero map is not a `1`-Lipschitz barycenter on `ℝ`. -/
theorem not_isLipschitzBarycenter_const_zero_real :
    ¬ IsLipschitzBarycenter ℝ 1 (fun _ ↦ (0 : ℝ)) := by
  rintro ⟨-, hdirac⟩; have h1 := hdirac 1; norm_num at h1

/-- Sharpness witness: `ℝ` does not admit a `0`-Lipschitz barycenter. -/
theorem not_hasLipschitzBarycenter_zero_real : ¬ HasLipschitzBarycenter ℝ 0 := by
  rintro ⟨β, hlip, hdirac⟩
  have h01 := hlip.dist_le_mul (FiniteProbMeasure.dirac (0 : ℝ)) (FiniteProbMeasure.dirac 1)
  rw [hdirac 0, hdirac 1, NNReal.coe_zero, zero_mul] at h01; norm_num at h01

/-- Negative coupling witness: `0 : ℝ × ℝ →₀ ℝ` is not a coupling of `δ₀` and `δ₁`. -/
theorem not_isCoupling_zero_dirac_real :
    ¬ FiniteProbMeasure.IsCoupling
      (FiniteProbMeasure.dirac (0 : ℝ)) (FiniteProbMeasure.dirac 1) 0 := by
  rintro ⟨-, hfst, -⟩; have h0 := congrArg (fun f : ℝ →₀ ℝ ↦ f 0) hfst; simp at h0
end Witnesses
end OptimalTransport
