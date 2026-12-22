/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Order.Filter.Germ.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.FieldTheory.Separable
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Polynomial.Puiseux.Monic

/-!
# The Real-Closed Ordered Field of Convergent Puiseux Germs at $+\infty$

Constructs the strictly ordered real-closed field `Real.PuiseuxGerm` of convergent real Puiseux
germs at $+\infty$, i.e., germs in `Filter.Germ (Filter.atTop : Filter ℝ) ℝ` represented
eventually by $x \mapsto x^{k/q} g(x^{-1/q})$ with $q \in \mathbb{N}_+$, $k \in \mathbb{Z}$, and
$g : \mathbb{R} \to \mathbb{R}$ real-analytic at $0$.

## Main declarations

* `Real.IsPuiseuxGerm`: predicate characterizing convergent Puiseux germs at $+\infty$.
* `Real.PuiseuxGerm`: the type of convergent Puiseux germs at $+\infty$, equipped with `Field`,
  `LinearOrder`, `IsStrictOrderedRing`, `CharZero`, and `IsRealClosed` instances.
* `Real.PuiseuxGerm.ofReal`, `Real.PuiseuxGerm.xGerm`: canonical real constants and the
  indeterminate germ at $+\infty$.
* `Real.PuiseuxGerm.exists_bounded_rep_tuple`: any finite tuple of Puiseux germs in $[-1, 1]$
  admits a common denominator $q \in \mathbb{N}_+$ and analytic functions $g_i$ at $0$ with
  $g_i(0) \in [-1, 1]$ representing the tuple as $x \mapsto g_i(x^{-1/q})$.

## Implementation notes

The proof of `IsRealClosed Real.PuiseuxGerm` establishes square roots of positive germs via
`Real.exp` and `Real.log`, and roots of odd-degree polynomials by reducing via
`EuclideanDomain.gcd` to monic separable polynomials, clearing denominators via a power scaling,
complexifying the resulting Bezout identity to deduce separability on a punctured complex disc,
applying `TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball`, and
extracting a real-analytic root branch by pigeonhole and the identity theorem.
-/

@[expose] public section

open Filter Topology Polynomial

namespace Real

/-! ### 1. Power-Scale Helpers and Convergent Puiseux Germs -/

private lemma tendsto_rpow_neg_inv_atTop (q : ℕ+) :
    Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / (q : ℝ))) atTop (𝓝 0) := by
  have hpos : (0 : ℝ) < (1 : ℝ) / (q : ℝ) := by positivity
  simpa [neg_div] using tendsto_rpow_neg_atTop hpos

private lemma rpow_neg_inv_mul_pow {x : ℝ} (hx : 0 < x) (q m : ℕ+) :
    (x ^ (-(1 : ℝ) / ((q * m : ℕ+) : ℝ))) ^ (m : ℕ) = x ^ (-(1 : ℝ) / (q : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  have hq : (q : ℝ) ≠ 0 := by positivity
  have hm : (m : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma rpow_mul_rpow_neg_inv_pow {x : ℝ} (hx : 0 < x) (q : ℕ+) (k : ℤ) (n : ℕ) :
    x ^ ((k : ℝ) / (q : ℝ)) * (x ^ (-(1 : ℝ) / (q : ℝ))) ^ n =
      x ^ (((k - (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  congr 1
  push_cast
  ring

/-- A germ at $+\infty$ in `Filter.Germ (Filter.atTop : Filter ℝ) ℝ` is a *convergent Puiseux
germ* if it is eventually represented by $x \mapsto x^{k/q} g(x^{-1/q})$ for some
$q \in \mathbb{N}_+$, $k \in \mathbb{Z}$, and $g : \mathbb{R} \to \mathbb{R}$ real-analytic at
$0$. -/
def IsPuiseuxGerm (a : Germ (atTop : Filter ℝ) ℝ) : Prop :=
  ∃ (q : ℕ+) (k : ℤ) (g : ℝ → ℝ),
    AnalyticAt ℝ g 0 ∧
      a = ((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * g (x ^ (-(1 : ℝ) / (q : ℝ)))) :
        Germ (atTop : Filter ℝ) ℝ)

lemma isPuiseuxGerm_def (a : Germ (atTop : Filter ℝ) ℝ) :
    IsPuiseuxGerm a = ∃ (q : ℕ+) (k : ℤ) (g : ℝ → ℝ),
      AnalyticAt ℝ g 0 ∧
        a = ((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * g (x ^ (-(1 : ℝ) / (q : ℝ)))) :
          Germ (atTop : Filter ℝ) ℝ) := rfl

lemma isPuiseuxGerm_of_rep {q : ℕ+} {k : ℤ} {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    IsPuiseuxGerm ((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * g (x ^ (-(1 : ℝ) / (q : ℝ)))) :
      Germ (atTop : Filter ℝ) ℝ) :=
  ⟨q, k, g, hg, rfl⟩

/-- Refining the denominator `q` to `q * m` preserves a convergent Puiseux representation. -/
private lemma puiseux_refine_denom {a : Germ (atTop : Filter ℝ) ℝ} {q : ℕ+} {k : ℤ} {g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0)
    (ha : a = ((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * g (x ^ (-(1 : ℝ) / (q : ℝ)))) :
      Germ (atTop : Filter ℝ) ℝ)) (m : ℕ+) :
    AnalyticAt ℝ (fun t : ℝ ↦ g (t ^ (m : ℕ))) 0 ∧
      a = ((fun x : ℝ ↦
        x ^ (((k * (m : ℤ) : ℤ) : ℝ) / ((q * m : ℕ+) : ℝ)) *
          g ((x ^ (-(1 : ℝ) / ((q * m : ℕ+) : ℝ))) ^ (m : ℕ))) :
        Germ (atTop : Filter ℝ) ℝ) := by
  refine ⟨hg.comp_of_eq (analyticAt_id.pow (m : ℕ)) (by simp [zero_pow m.ne_zero]), ?_⟩
  rw [ha]
  refine Germ.coe_eq.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only
  rw [rpow_neg_inv_mul_pow hx q m]
  congr 2
  have hm : (m : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Raising the exponent from `k` to `k' ≥ k` preserves a convergent Puiseux representation. -/
private lemma puiseux_raise_exp {a : Germ (atTop : Filter ℝ) ℝ} {q : ℕ+} {k k' : ℤ} {g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0)
    (ha : a = ((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * g (x ^ (-(1 : ℝ) / (q : ℝ)))) :
      Germ (atTop : Filter ℝ) ℝ)) (hle : k ≤ k') :
    AnalyticAt ℝ (fun t : ℝ ↦ t ^ (k' - k).toNat * g t) 0 ∧
      a = ((fun x : ℝ ↦
        x ^ ((k' : ℝ) / (q : ℝ)) *
          ((x ^ (-(1 : ℝ) / (q : ℝ))) ^ (k' - k).toNat *
            g (x ^ (-(1 : ℝ) / (q : ℝ))))) : Germ (atTop : Filter ℝ) ℝ) := by
  refine ⟨(analyticAt_id.pow _).mul hg, ?_⟩
  rw [ha]
  refine Germ.coe_eq.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only
  rw [← mul_assoc, rpow_mul_rpow_neg_inv_pow hx q k' (k' - k).toNat]
  have hsub : k' - ((k' - k).toNat : ℤ) = k := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hle)]
    ring
  rw [hsub]

/-- Any two convergent Puiseux germs admit representations with a common denominator `q` and a
common exponent `k`. -/
private lemma exists_common_rep_pair {a b : Germ (atTop : Filter ℝ) ℝ}
    (ha : IsPuiseuxGerm a) (hb : IsPuiseuxGerm b) :
    ∃ (q : ℕ+) (k : ℤ) (g₁ g₂ : ℝ → ℝ),
      AnalyticAt ℝ g₁ 0 ∧ AnalyticAt ℝ g₂ 0 ∧
        a = ((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * g₁ (x ^ (-(1 : ℝ) / (q : ℝ)))) :
          Germ (atTop : Filter ℝ) ℝ) ∧
        b = ((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * g₂ (x ^ (-(1 : ℝ) / (q : ℝ)))) :
          Germ (atTop : Filter ℝ) ℝ) := by
  rcases ha with ⟨q₁, k₁, f₁, hf₁, ha⟩
  rcases hb with ⟨q₂, k₂, f₂, hf₂, hb⟩
  obtain ⟨hf₁', ha'⟩ := puiseux_refine_denom hf₁ ha q₂
  obtain ⟨hf₂', hb'⟩ := puiseux_refine_denom hf₂ hb q₁
  rw [mul_comm q₂ q₁] at hb'
  let k := max (k₁ * (q₂ : ℤ)) (k₂ * (q₁ : ℤ))
  obtain ⟨hg₁, ha''⟩ := puiseux_raise_exp hf₁' ha' (le_max_left _ _)
  obtain ⟨hg₂, hb''⟩ := puiseux_raise_exp hf₂' hb' (le_max_right _ _)
  exact ⟨q₁ * q₂, k, _, _, hg₁, hg₂, ha'', hb''⟩

/-- Any finite family of convergent Puiseux germs admits representations with a common denominator
`q` and a common nonnegative exponent `K : ℕ`. -/
private lemma exists_common_rep_fin {ι : Type*} [Finite ι] {a : ι → Germ (atTop : Filter ℝ) ℝ}
    (ha : ∀ i, IsPuiseuxGerm (a i)) :
    ∃ (q : ℕ+) (K : ℕ) (g : ι → ℝ → ℝ),
      (∀ i, AnalyticAt ℝ (g i) 0) ∧
      ∀ i, a i = ((fun x : ℝ ↦ x ^ ((K : ℝ) / (q : ℝ)) * g i (x ^ (-(1 : ℝ) / (q : ℝ)))) :
        Germ (atTop : Filter ℝ) ℝ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose qi ki fi hfi hai using ha
  let q : ℕ+ := ∏ i : ι, qi i
  have hq_rep : ∀ i : ι, ∃ (k' : ℤ) (g' : ℝ → ℝ),
      AnalyticAt ℝ g' 0 ∧
      a i = ((fun x : ℝ ↦ x ^ ((k' : ℝ) / (q : ℝ)) * g' (x ^ (-(1 : ℝ) / (q : ℝ)))) :
        Germ (atTop : Filter ℝ) ℝ) := by
    intro i
    let m : ℕ+ := ∏ j ∈ Finset.univ.erase i, qi j
    have hqm : qi i * m = q := Finset.mul_prod_erase Finset.univ qi (Finset.mem_univ i)
    obtain ⟨hg', ha'⟩ := puiseux_refine_denom (hfi i) (hai i) m
    rw [hqm] at ha'
    exact ⟨ki i * (m : ℤ), _, hg', ha'⟩
  choose ki' gi' hgi' hai' using hq_rep
  let K : ℕ := Finset.univ.sup (fun i : ι ↦ (ki' i).toNat)
  have hK : ∀ i : ι, ki' i ≤ (K : ℤ) := fun i ↦ by
    have hle : (ki' i).toNat ≤ K :=
      Finset.le_sup (f := fun j : ι ↦ (ki' j).toNat) (Finset.mem_univ i)
    exact (Int.self_le_toNat (ki' i)).trans (Int.ofNat_le.mpr hle)
  have hfinal : ∀ i : ι, ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      a i = ((fun x : ℝ ↦ x ^ ((K : ℝ) / (q : ℝ)) * g (x ^ (-(1 : ℝ) / (q : ℝ)))) :
        Germ (atTop : Filter ℝ) ℝ) := by
    intro i
    obtain ⟨hg, ha''⟩ := puiseux_raise_exp (hgi' i) (hai' i) (hK i)
    exact ⟨_, hg, by simpa using ha''⟩
  choose g hg hag using hfinal
  exact ⟨q, K, g, hg, hag⟩

/-- Either a convergent Puiseux germ vanishes or it admits a representation with nonzero leading
analytic value `h 0 ≠ 0`. -/
private lemma isPuiseuxGerm_eq_zero_or_exists_ne_zero {a : Germ (atTop : Filter ℝ) ℝ}
    (ha : IsPuiseuxGerm a) :
    a = 0 ∨ ∃ (q : ℕ+) (k : ℤ) (h : ℝ → ℝ),
      AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
        a = ((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * h (x ^ (-(1 : ℝ) / (q : ℝ)))) :
          Germ (atTop : Filter ℝ) ℝ) := by
  rcases ha with ⟨q, k, g, hg, rfl⟩
  by_cases h0 : ∀ᶠ t in 𝓝 (0 : ℝ), g t = 0
  · left
    refine Germ.coe_eq.mpr ?_
    filter_upwards [(tendsto_rpow_neg_inv_atTop q).eventually h0] with x hx
    simp [hx]
  · right
    obtain ⟨n, h, hh_an, hh_ne, hgh⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h0
    refine ⟨q, k - (n : ℤ), h, hh_an, hh_ne, Germ.coe_eq.mpr ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_rpow_neg_inv_atTop q).eventually hgh] with x hx hg_eq
    simp only [sub_zero, smul_eq_mul] at hg_eq
    rw [hg_eq, ← mul_assoc, rpow_mul_rpow_neg_inv_pow hx q k n]

/-- Closure of `IsPuiseuxGerm` under constants, indeterminate, ring operations, and reciprocal. -/
lemma isPuiseuxGerm_const (r : ℝ) :
    IsPuiseuxGerm ((fun _ : ℝ ↦ r) : Germ (atTop : Filter ℝ) ℝ) := by
  refine ⟨1, 0, fun _ ↦ r, analyticAt_const, Germ.coe_eq.mpr ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  simp

lemma isPuiseuxGerm_id : IsPuiseuxGerm ((fun x : ℝ ↦ x) : Germ (atTop : Filter ℝ) ℝ) := by
  refine ⟨1, 1, fun _ ↦ 1, analyticAt_const, Germ.coe_eq.mpr ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  simp

lemma isPuiseuxGerm_add {a b : Germ (atTop : Filter ℝ) ℝ}
    (ha : IsPuiseuxGerm a) (hb : IsPuiseuxGerm b) : IsPuiseuxGerm (a + b) := by
  obtain ⟨q, k, g₁, g₂, hg₁, hg₂, rfl, rfl⟩ := exists_common_rep_pair ha hb
  refine ⟨q, k, fun t ↦ g₁ t + g₂ t, hg₁.add hg₂, ?_⟩
  change (((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * g₁ (x ^ (-(1 : ℝ) / (q : ℝ))) +
      x ^ ((k : ℝ) / (q : ℝ)) * g₂ (x ^ (-(1 : ℝ) / (q : ℝ)))) :
      Germ (atTop : Filter ℝ) ℝ) = _)
  exact Germ.coe_eq.mpr (.of_forall fun _ ↦ by ring)

lemma isPuiseuxGerm_neg {a : Germ (atTop : Filter ℝ) ℝ} (ha : IsPuiseuxGerm a) :
    IsPuiseuxGerm (-a) := by
  rcases ha with ⟨q, k, g, hg, rfl⟩
  refine ⟨q, k, fun t ↦ -g t, hg.neg, ?_⟩
  change (((fun x : ℝ ↦ -(x ^ ((k : ℝ) / (q : ℝ)) * g (x ^ (-(1 : ℝ) / (q : ℝ))))) :
    Germ (atTop : Filter ℝ) ℝ) = _)
  exact Germ.coe_eq.mpr (.of_forall fun _ ↦ by ring)

lemma isPuiseuxGerm_mul {a b : Germ (atTop : Filter ℝ) ℝ}
    (ha : IsPuiseuxGerm a) (hb : IsPuiseuxGerm b) : IsPuiseuxGerm (a * b) := by
  obtain ⟨q, k, g₁, g₂, hg₁, hg₂, rfl, rfl⟩ := exists_common_rep_pair ha hb
  refine ⟨q, k + k, fun t ↦ g₁ t * g₂ t, hg₁.mul hg₂, ?_⟩
  change (((fun x : ℝ ↦ (x ^ ((k : ℝ) / (q : ℝ)) * g₁ (x ^ (-(1 : ℝ) / (q : ℝ)))) *
      (x ^ ((k : ℝ) / (q : ℝ)) * g₂ (x ^ (-(1 : ℝ) / (q : ℝ))))) :
      Germ (atTop : Filter ℝ) ℝ) = _)
  refine Germ.coe_eq.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only
  have hrpow : x ^ ((k : ℝ) / (q : ℝ)) * x ^ ((k : ℝ) / (q : ℝ)) =
      x ^ (((k + k : ℤ) : ℝ) / (q : ℝ)) := by
    rw [← Real.rpow_add hx]; congr 1; push_cast; ring
  calc
    (x ^ ((k : ℝ) / (q : ℝ)) * g₁ (x ^ (-(1 : ℝ) / (q : ℝ)))) *
        (x ^ ((k : ℝ) / (q : ℝ)) * g₂ (x ^ (-(1 : ℝ) / (q : ℝ))))
      = (x ^ ((k : ℝ) / (q : ℝ)) * x ^ ((k : ℝ) / (q : ℝ))) *
          (g₁ (x ^ (-(1 : ℝ) / (q : ℝ))) * g₂ (x ^ (-(1 : ℝ) / (q : ℝ)))) := by ring
    _ = _ := by rw [hrpow]

lemma isPuiseuxGerm_inv {a : Germ (atTop : Filter ℝ) ℝ} (ha : IsPuiseuxGerm a) :
    IsPuiseuxGerm (Germ.map Inv.inv a) := by
  rcases isPuiseuxGerm_eq_zero_or_exists_ne_zero ha with rfl | ⟨q, k, h, hh, hh0, rfl⟩
  · have hzero : Germ.map Inv.inv (0 : Germ (atTop : Filter ℝ) ℝ) =
        ((fun _ : ℝ ↦ (0 : ℝ)) : Germ (atTop : Filter ℝ) ℝ) :=
      Germ.coe_eq.mpr (.of_forall fun _ ↦ inv_zero)
    rw [hzero]
    exact isPuiseuxGerm_const 0
  · refine ⟨q, -k, fun t ↦ (h t)⁻¹, hh.inv hh0, ?_⟩
    change (((fun x : ℝ ↦ (x ^ ((k : ℝ) / (q : ℝ)) * h (x ^ (-(1 : ℝ) / (q : ℝ))))⁻¹) :
      Germ (atTop : Filter ℝ) ℝ) = _)
    refine Germ.coe_eq.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only
    rw [mul_inv, ← Real.rpow_neg hx.le]
    congr 2
    push_cast
    ring

/-! ### 2. The Ordered Field `Real.PuiseuxGerm` -/

/-- The type of real convergent Puiseux germs at $+\infty$. -/
@[ext]
structure PuiseuxGerm where
  /-- The underlying germ at $+\infty$ in `Filter.Germ (Filter.atTop : Filter ℝ) ℝ`. -/
  toGerm : Germ (atTop : Filter ℝ) ℝ
  /-- Proof that `toGerm` admits a convergent Puiseux representation at $+\infty$. -/
  isPuiseux : IsPuiseuxGerm toGerm

namespace PuiseuxGerm

/-- Construct a `PuiseuxGerm` directly from a convergent Puiseux representation. -/
noncomputable def mkRep (q : ℕ+) (k : ℤ) (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0) : PuiseuxGerm :=
  ⟨((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * g (x ^ (-(1 : ℝ) / (q : ℝ)))) :
    Germ (atTop : Filter ℝ) ℝ), isPuiseuxGerm_of_rep hg⟩

@[simp]
lemma toGerm_mkRep (q : ℕ+) (k : ℤ) (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0) :
    (mkRep q k g hg).toGerm =
      ((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * g (x ^ (-(1 : ℝ) / (q : ℝ)))) :
        Germ (atTop : Filter ℝ) ℝ) :=
  rfl

/-- Constant real germ in `PuiseuxGerm`. -/
def ofRealFun (r : ℝ) : PuiseuxGerm :=
  ⟨((fun _ : ℝ ↦ r) : Germ (atTop : Filter ℝ) ℝ), isPuiseuxGerm_const r⟩

@[simp]
lemma toGerm_ofRealFun (r : ℝ) :
    (ofRealFun r).toGerm = ((fun _ : ℝ ↦ r) : Germ (atTop : Filter ℝ) ℝ) := rfl

/-- The indeterminate germ $x \mapsto x$ at $+\infty$. -/
def xGerm : PuiseuxGerm :=
  ⟨((fun x : ℝ ↦ x) : Germ (atTop : Filter ℝ) ℝ), isPuiseuxGerm_id⟩

@[simp]
lemma toGerm_xGerm : xGerm.toGerm = ((fun x : ℝ ↦ x) : Germ (atTop : Filter ℝ) ℝ) := rfl

/-- Choose a representative function `ℝ → ℝ` for a Puiseux germ. -/
noncomputable def rep (a : PuiseuxGerm) : ℝ → ℝ :=
  Quot.out a.toGerm

@[simp]
lemma coe_rep (a : PuiseuxGerm) : (a.rep : Germ (atTop : Filter ℝ) ℝ) = a.toGerm :=
  Quot.out_eq a.toGerm

lemma toGerm_eq_coe_iff {a : PuiseuxGerm} {f : ℝ → ℝ} :
    a.toGerm = (f : Germ (atTop : Filter ℝ) ℝ) ↔ ∀ᶠ x in atTop, a.rep x = f x := by
  rw [← a.coe_rep, Germ.coe_eq]
  rfl

lemma eq_iff_eventually_eq {a b : PuiseuxGerm} :
    a = b ↔ ∀ᶠ x in atTop, a.rep x = b.rep x := by
  rw [PuiseuxGerm.ext_iff, ← a.coe_rep, ← b.coe_rep, Germ.coe_eq]
  rfl

lemma isPuiseuxGerm_nsmul (n : ℕ) {a : Germ (atTop : Filter ℝ) ℝ} (ha : IsPuiseuxGerm a) :
    IsPuiseuxGerm (n • a) := by
  induction n with
  | zero => rw [zero_nsmul]; exact isPuiseuxGerm_const 0
  | succ n ih => rw [succ_nsmul]; exact isPuiseuxGerm_add ih ha

lemma isPuiseuxGerm_zsmul (z : ℤ) {a : Germ (atTop : Filter ℝ) ℝ} (ha : IsPuiseuxGerm a) :
    IsPuiseuxGerm (z • a) := by
  cases z with
  | ofNat n => simpa using isPuiseuxGerm_nsmul n ha
  | negSucc n => rw [negSucc_zsmul]; exact isPuiseuxGerm_neg (isPuiseuxGerm_nsmul (n + 1) ha)

lemma isPuiseuxGerm_npow (n : ℕ) {a : Germ (atTop : Filter ℝ) ℝ} (ha : IsPuiseuxGerm a) :
    IsPuiseuxGerm (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isPuiseuxGerm_const 1
  | succ n ih => rw [pow_succ]; exact isPuiseuxGerm_mul ih ha

instance instCommRing : CommRing PuiseuxGerm where
  zero := ⟨0, isPuiseuxGerm_const 0⟩
  one := ⟨1, isPuiseuxGerm_const 1⟩
  add a b := ⟨a.toGerm + b.toGerm, isPuiseuxGerm_add a.isPuiseux b.isPuiseux⟩
  neg a := ⟨-a.toGerm, isPuiseuxGerm_neg a.isPuiseux⟩
  sub a b := ⟨a.toGerm - b.toGerm, by
    rw [sub_eq_add_neg]; exact isPuiseuxGerm_add a.isPuiseux (isPuiseuxGerm_neg b.isPuiseux)⟩
  mul a b := ⟨a.toGerm * b.toGerm, isPuiseuxGerm_mul a.isPuiseux b.isPuiseux⟩
  nsmul n a := ⟨n • a.toGerm, isPuiseuxGerm_nsmul n a.isPuiseux⟩
  zsmul z a := ⟨z • a.toGerm, isPuiseuxGerm_zsmul z a.isPuiseux⟩
  npow n a := ⟨a.toGerm ^ n, isPuiseuxGerm_npow n a.isPuiseux⟩
  add_assoc a b c := PuiseuxGerm.ext (add_assoc a.toGerm b.toGerm c.toGerm)
  zero_add a := PuiseuxGerm.ext (zero_add a.toGerm)
  add_zero a := PuiseuxGerm.ext (add_zero a.toGerm)
  add_comm a b := PuiseuxGerm.ext (add_comm a.toGerm b.toGerm)
  neg_add_cancel a := PuiseuxGerm.ext (neg_add_cancel a.toGerm)
  sub_eq_add_neg a b := PuiseuxGerm.ext (sub_eq_add_neg a.toGerm b.toGerm)
  nsmul_zero a := PuiseuxGerm.ext (zero_nsmul a.toGerm)
  nsmul_succ n a := PuiseuxGerm.ext (succ_nsmul a.toGerm n)
  zsmul_zero' a := PuiseuxGerm.ext (zero_zsmul a.toGerm)
  zsmul_succ' n a := PuiseuxGerm.ext (by
    change ((n.succ : ℤ) • a.toGerm) = (n : ℤ) • a.toGerm + a.toGerm
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := PuiseuxGerm.ext (by
    change (Int.negSucc n • a.toGerm) = -((n.succ : ℤ) • a.toGerm)
    rw [negSucc_zsmul, natCast_zsmul])
  npow_zero a := PuiseuxGerm.ext (pow_zero a.toGerm)
  npow_succ n a := PuiseuxGerm.ext (pow_succ a.toGerm n)
  mul_assoc a b c := PuiseuxGerm.ext (mul_assoc a.toGerm b.toGerm c.toGerm)
  one_mul a := PuiseuxGerm.ext (one_mul a.toGerm)
  mul_one a := PuiseuxGerm.ext (mul_one a.toGerm)
  mul_comm a b := PuiseuxGerm.ext (mul_comm a.toGerm b.toGerm)
  left_distrib a b c := PuiseuxGerm.ext (left_distrib a.toGerm b.toGerm c.toGerm)
  right_distrib a b c := PuiseuxGerm.ext (right_distrib a.toGerm b.toGerm c.toGerm)
  zero_mul a := PuiseuxGerm.ext (zero_mul a.toGerm)
  mul_zero a := PuiseuxGerm.ext (mul_zero a.toGerm)

@[simp] lemma toGerm_zero : (0 : PuiseuxGerm).toGerm = 0 := rfl

@[simp] lemma toGerm_one : (1 : PuiseuxGerm).toGerm = 1 := rfl

@[simp] lemma toGerm_add (a b : PuiseuxGerm) : (a + b).toGerm = a.toGerm + b.toGerm := rfl

@[simp] lemma toGerm_neg (a : PuiseuxGerm) : (-a).toGerm = -a.toGerm := rfl

@[simp] lemma toGerm_sub (a b : PuiseuxGerm) : (a - b).toGerm = a.toGerm - b.toGerm := rfl

@[simp] lemma toGerm_mul (a b : PuiseuxGerm) : (a * b).toGerm = a.toGerm * b.toGerm := rfl

/-- Ring homomorphism sending a `PuiseuxGerm` to its underlying germ at $+\infty$. -/
def toGermRingHom : PuiseuxGerm →+* Germ (atTop : Filter ℝ) ℝ where
  toFun := toGerm
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma toGermRingHom_apply (a : PuiseuxGerm) : toGermRingHom a = a.toGerm := rfl

@[simp] lemma toGerm_pow (a : PuiseuxGerm) (n : ℕ) : (a ^ n).toGerm = a.toGerm ^ n :=
  map_pow toGermRingHom a n

/-- Ring embedding `ℝ →+* PuiseuxGerm` via constant germs. -/
def ofReal : ℝ →+* PuiseuxGerm where
  toFun := ofRealFun
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma toGerm_ofReal (r : ℝ) :
    (ofReal r).toGerm = ((fun _ : ℝ ↦ r) : Germ (atTop : Filter ℝ) ℝ) := rfl

lemma ofReal_injective : Function.Injective ofReal := by
  intro r s hrs
  have h : ∀ᶠ _ : ℝ in atTop, r = s := Germ.coe_eq.mp (congrArg toGerm hrs)
  obtain ⟨_, hx⟩ := h.exists
  exact hx

lemma eq_zero_or_exists_ne_zero (a : PuiseuxGerm) :
    a = 0 ∨ ∃ (q : ℕ+) (k : ℤ) (h : ℝ → ℝ),
      AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
        a.toGerm = ((fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ)) * h (x ^ (-(1 : ℝ) / (q : ℝ)))) :
          Germ (atTop : Filter ℝ) ℝ) := by
  rcases isPuiseuxGerm_eq_zero_or_exists_ne_zero a.isPuiseux with h0 | hne
  · exact Or.inl (PuiseuxGerm.ext h0)
  · exact Or.inr hne

lemma eventually_ne_zero_of_ne_zero {a : PuiseuxGerm} (ha : a ≠ 0) :
    ∀ᶠ x in atTop, a.rep x ≠ 0 := by
  rcases eq_zero_or_exists_ne_zero a with rfl | ⟨q, k, h, hh_an, hh0, hrep⟩
  · exact (ha rfl).elim
  · have hnhd : ∀ᶠ t in 𝓝 (0 : ℝ), h t ≠ 0 := hh_an.continuousAt.eventually_ne hh0
    filter_upwards [toGerm_eq_coe_iff.mp hrep, eventually_gt_atTop (0 : ℝ),
      (tendsto_rpow_neg_inv_atTop q).eventually hnhd] with x hfx hx hne
    rw [hfx]
    exact mul_ne_zero (Real.rpow_pos_of_pos hx _).ne' hne

lemma eventually_pos_or_eventually_neg_of_ne_zero {a : PuiseuxGerm} (ha : a ≠ 0) :
    (∀ᶠ x in atTop, 0 < a.rep x) ∨ (∀ᶠ x in atTop, a.rep x < 0) := by
  rcases eq_zero_or_exists_ne_zero a with rfl | ⟨q, k, h, hh_an, hh0, hrep⟩
  · exact (ha rfl).elim
  · rcases lt_or_gt_of_ne hh0 with hneg | hpos
    · right
      have hnhd : ∀ᶠ t in 𝓝 (0 : ℝ), h t < 0 := hh_an.continuousAt.eventually (Iio_mem_nhds hneg)
      filter_upwards [toGerm_eq_coe_iff.mp hrep, eventually_gt_atTop (0 : ℝ),
        (tendsto_rpow_neg_inv_atTop q).eventually hnhd] with x hfx hx hlt
      rw [hfx]
      exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx _) hlt
    · left
      have hnhd : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < h t := hh_an.continuousAt.eventually (Ioi_mem_nhds hpos)
      filter_upwards [toGerm_eq_coe_iff.mp hrep, eventually_gt_atTop (0 : ℝ),
        (tendsto_rpow_neg_inv_atTop q).eventually hnhd] with x hfx hx hgt
      rw [hfx]
      exact mul_pos (Real.rpow_pos_of_pos hx _) hgt

noncomputable instance instField : Field PuiseuxGerm where
  __ := instCommRing
  inv a := ⟨Germ.map Inv.inv a.toGerm, isPuiseuxGerm_inv a.isPuiseux⟩
  div a b := a * ⟨Germ.map Inv.inv b.toGerm, isPuiseuxGerm_inv b.isPuiseux⟩
  div_eq_mul_inv _ _ := rfl
  exists_pair_ne := ⟨0, 1, fun h ↦ by
    have : (0 : ℝ) = 1 := ofReal_injective (by simpa only [map_zero, map_one] using h)
    norm_num at this⟩
  mul_inv_cancel a ha := by
    apply PuiseuxGerm.ext
    change a.toGerm * Germ.map Inv.inv a.toGerm = 1
    rw [← a.coe_rep]
    refine Germ.coe_eq.mpr ?_
    filter_upwards [eventually_ne_zero_of_ne_zero ha] with x hx
    exact mul_inv_cancel₀ hx
  inv_zero := by
    apply PuiseuxGerm.ext
    change Germ.map Inv.inv (0 : Germ (atTop : Filter ℝ) ℝ) = 0
    exact Germ.coe_eq.mpr (.of_forall fun _ ↦ inv_zero)
  nnqsmul := _
  qsmul := _

@[simp] lemma toGerm_inv (a : PuiseuxGerm) : a⁻¹.toGerm = Germ.map Inv.inv a.toGerm := rfl

@[simp] lemma toGerm_div (a b : PuiseuxGerm) :
    (a / b).toGerm = a.toGerm * Germ.map Inv.inv b.toGerm := rfl

instance instCharZero : CharZero PuiseuxGerm :=
  ⟨fun m n h ↦ Nat.cast_injective (R := ℝ) <| ofReal_injective <| by
    simpa only [map_natCast] using h⟩

noncomputable instance instLinearOrder : LinearOrder PuiseuxGerm where
  le a b := a.toGerm ≤ b.toGerm
  le_refl a := le_refl a.toGerm
  le_trans _ _ _ h₁ h₂ := le_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := PuiseuxGerm.ext (le_antisymm h₁ h₂)
  le_total a b := by
    by_cases h : b - a = 0
    · left
      rw [sub_eq_zero.mp h]
    · have hsub : ∀ᶠ x in atTop, (b - a).rep x = b.rep x - a.rep x := by
        rw [← toGerm_eq_coe_iff, toGerm_sub, ← b.coe_rep, ← a.coe_rep]; rfl
      rcases eventually_pos_or_eventually_neg_of_ne_zero h with hpos | hneg
      · left
        rw [← a.coe_rep, ← b.coe_rep]
        filter_upwards [hpos, hsub] with x hx1 hx2
        linarith
      · right
        rw [← a.coe_rep, ← b.coe_rep]
        filter_upwards [hneg, hsub] with x hx1 hx2
        linarith
  toDecidableLE := Classical.decRel _

@[simp] lemma le_iff_toGerm_le (a b : PuiseuxGerm) : a ≤ b ↔ a.toGerm ≤ b.toGerm := Iff.rfl

lemma le_iff_eventually_le {a b : PuiseuxGerm} :
    a ≤ b ↔ ∀ᶠ x in atTop, a.rep x ≤ b.rep x := by
  rw [le_iff_toGerm_le, ← a.coe_rep, ← b.coe_rep]
  rfl

lemma lt_iff_eventually_lt {a b : PuiseuxGerm} :
    a < b ↔ ∀ᶠ x in atTop, a.rep x < b.rep x := by
  constructor
  · intro hab
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hsub : ∀ᶠ x in atTop, (b - a).rep x = b.rep x - a.rep x := by
      rw [← toGerm_eq_coe_iff, toGerm_sub, ← b.coe_rep, ← a.coe_rep]; rfl
    rcases eventually_pos_or_eventually_neg_of_ne_zero hne with hpos | hneg
    · filter_upwards [hpos, hsub] with x hx1 hx2
      linarith
    · exfalso
      have hle : b ≤ a := by
        rw [le_iff_eventually_le]
        filter_upwards [hneg, hsub] with x hx1 hx2
        linarith
      exact hab.not_ge hle
  · intro hlt
    refine lt_of_le_of_ne (le_iff_eventually_le.mpr (hlt.mono fun _ hx ↦ hx.le)) ?_
    intro heq
    obtain ⟨x, hxlt, hxeq⟩ := (hlt.and (eq_iff_eventually_eq.mp heq)).exists
    exact hxlt.ne hxeq

instance instIsOrderedAddMonoid : IsOrderedAddMonoid PuiseuxGerm where
  add_le_add_left a b hab c := by
    rw [le_iff_eventually_le] at hab ⊢
    have h1 : ∀ᶠ x in atTop, (a + c).rep x = a.rep x + c.rep x := by
      rw [← toGerm_eq_coe_iff, toGerm_add, ← a.coe_rep, ← c.coe_rep]; rfl
    have h2 : ∀ᶠ x in atTop, (b + c).rep x = b.rep x + c.rep x := by
      rw [← toGerm_eq_coe_iff, toGerm_add, ← b.coe_rep, ← c.coe_rep]; rfl
    filter_upwards [hab, h1, h2] with x hx hx1 hx2
    linarith

instance instZeroLEOneClass : ZeroLEOneClass PuiseuxGerm where
  zero_le_one := by
    rw [le_iff_toGerm_le]
    exact Filter.Eventually.of_forall fun _ ↦ zero_le_one

instance instIsStrictOrderedRing : IsStrictOrderedRing PuiseuxGerm :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    rw [lt_iff_eventually_lt] at ha hb ⊢
    have h0 : ∀ᶠ x in atTop, (0 : PuiseuxGerm).rep x = 0 := toGerm_eq_coe_iff.mp toGerm_zero
    have hm : ∀ᶠ x in atTop, (a * b).rep x = a.rep x * b.rep x := by
      rw [← toGerm_eq_coe_iff, toGerm_mul, ← a.coe_rep, ← b.coe_rep]; rfl
    filter_upwards [ha, hb, h0, hm] with x hxa hxb hx0 hxm
    rw [hx0] at hxa hxb
    rw [hx0, hxm]
    exact mul_pos hxa hxb

lemma ofReal_le_ofReal {r s : ℝ} : ofReal r ≤ ofReal s ↔ r ≤ s := by
  rw [le_iff_toGerm_le, toGerm_ofReal, toGerm_ofReal]
  exact ⟨fun h ↦ h.exists.choose_spec, fun h ↦ Filter.Eventually.of_forall fun _ ↦ h⟩

lemma ofReal_lt_xGerm (r : ℝ) : ofReal r < xGerm := by
  rw [lt_iff_eventually_lt]
  have hr : ∀ᶠ x in atTop, (ofReal r).rep x = r := toGerm_eq_coe_iff.mp (toGerm_ofReal r)
  have hx : ∀ᶠ x in atTop, xGerm.rep x = x := toGerm_eq_coe_iff.mp toGerm_xGerm
  filter_upwards [eventually_gt_atTop r, hr, hx] with x hgt hxr hxx
  rw [hxr, hxx]
  exact hgt

/-! ### 3. Bounded Tuples of Puiseux Germs -/

/-- A Puiseux germ lying in `[-1, 1]` has a representation with exponent `0` and constant term in
`[-1, 1]`. -/
lemma exists_bounded_rep {a : PuiseuxGerm} (hlo : -1 ≤ a) (hhi : a ≤ 1) :
    ∃ (q : ℕ+) (g : ℝ → ℝ), AnalyticAt ℝ g 0 ∧ g 0 ∈ Set.Icc (-1 : ℝ) 1 ∧
      a.toGerm = ((fun x : ℝ ↦ g (x ^ (-(1 : ℝ) / (q : ℝ)))) :
        Germ (atTop : Filter ℝ) ℝ) := by
  have hbound : ∀ᶠ x in atTop, -1 ≤ a.rep x ∧ a.rep x ≤ 1 := by
    have h1' : ∀ᶠ x in atTop, (1 : PuiseuxGerm).rep x = 1 := toGerm_eq_coe_iff.mp toGerm_one
    have h2' : ∀ᶠ x in atTop, (-1 : PuiseuxGerm).rep x = -1 := by
      rw [← toGerm_eq_coe_iff, toGerm_neg, toGerm_one]
      exact Germ.coe_eq.mpr (.of_forall fun _ ↦ rfl)
    filter_upwards [le_iff_eventually_le.mp hlo, le_iff_eventually_le.mp hhi, h1', h2'] with
      x hxlo hxhi h1x h2x
    exact ⟨by linarith, by linarith⟩
  rcases eq_zero_or_exists_ne_zero a with rfl | ⟨q, k, h, hh_an, hh0, hrep⟩
  · refine ⟨1, fun _ ↦ 0, analyticAt_const, by norm_num, Germ.coe_eq.mpr (.of_forall fun _ ↦ rfl)⟩
  · have hk : k ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hkpos : (0 : ℝ) < (k : ℝ) / (q : ℝ) := by
        have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hgt
        positivity
      have hdiv : Tendsto (fun x : ℝ ↦ |x ^ ((k : ℝ) / (q : ℝ)) * h (x ^ (-(1 : ℝ) / (q : ℝ)))|)
          atTop atTop := by
        have h1 : Tendsto (fun x : ℝ ↦ x ^ ((k : ℝ) / (q : ℝ))) atTop atTop :=
          tendsto_rpow_atTop hkpos
        have h2 : Tendsto (fun x : ℝ ↦ |h (x ^ (-(1 : ℝ) / (q : ℝ)))|) atTop (𝓝 |h 0|) :=
          (continuous_abs.continuousAt.comp hh_an.continuousAt).tendsto.comp
            (tendsto_rpow_neg_inv_atTop q)
        refine (h1.atTop_mul_pos (abs_pos.mpr hh0) h2).congr'
          ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
      obtain ⟨x, hfx, hbd, hgt1⟩ :=
        ((toGerm_eq_coe_iff.mp hrep).and
          (hbound.and (hdiv.eventually (eventually_gt_atTop 1)))).exists
      rw [hfx] at hbd
      have : |x ^ ((k : ℝ) / (q : ℝ)) * h (x ^ (-(1 : ℝ) / (q : ℝ)))| ≤ 1 := abs_le.mpr hbd
      linarith
    obtain ⟨hg, hrep0⟩ := puiseux_raise_exp hh_an hrep hk
    let g : ℝ → ℝ := fun t ↦ t ^ (0 - k).toNat * h t
    have hrep0' : a.toGerm = ((fun x : ℝ ↦ g (x ^ (-(1 : ℝ) / (q : ℝ)))) :
        Germ (atTop : Filter ℝ) ℝ) := by
      rw [hrep0]
      refine Germ.coe_eq.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
      simp [g]
    have hlim : Tendsto (fun x : ℝ ↦ g (x ^ (-(1 : ℝ) / (q : ℝ)))) atTop (𝓝 (g 0)) :=
      hg.continuousAt.tendsto.comp (tendsto_rpow_neg_inv_atTop q)
    have hmem : ∀ᶠ x in atTop, g (x ^ (-(1 : ℝ) / (q : ℝ))) ∈ Set.Icc (-1 : ℝ) 1 := by
      filter_upwards [toGerm_eq_coe_iff.mp hrep0', hbound] with x hfx hbd
      rwa [← hfx]
    exact ⟨q, g, hg, isClosed_Icc.mem_of_tendsto hlim hmem, hrep0'⟩

/-- Any finite tuple of Puiseux germs in `[-1, 1]` admits a common denominator `q : ℕ+` and
analytic functions `g : ι → ℝ → ℝ` at `0` with `g i 0 ∈ [-1, 1]` representing each coordinate. -/
lemma exists_bounded_rep_tuple {ι : Type*} [Finite ι] {a : ι → PuiseuxGerm}
    (hbd : ∀ i, -1 ≤ a i ∧ a i ≤ 1) :
    ∃ (q : ℕ+) (g : ι → ℝ → ℝ),
      (∀ i, AnalyticAt ℝ (g i) 0) ∧
      (∀ i, g i 0 ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ i, (a i).toGerm = ((fun x : ℝ ↦ g i (x ^ (-(1 : ℝ) / (q : ℝ)))) :
        Germ (atTop : Filter ℝ) ℝ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose qi gi hgi hgi0 hai using fun i ↦ exists_bounded_rep (hbd i).1 (hbd i).2
  let q : ℕ+ := ∏ i : ι, qi i
  let m : ι → ℕ+ := fun i ↦ ∏ j ∈ Finset.univ.erase i, qi j
  have hqm : ∀ i, qi i * m i = q := fun i ↦
    Finset.mul_prod_erase Finset.univ qi (Finset.mem_univ i)
  refine ⟨q, fun i t ↦ gi i (t ^ (m i : ℕ)), fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (hgi i).comp_of_eq (analyticAt_id.pow (m i : ℕ)) (by simp [zero_pow (m i).ne_zero])
  · simpa [zero_pow (m i).ne_zero] using hgi0 i
  · rw [hai i]
    refine Germ.coe_eq.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only
    rw [← hqm i, rpow_neg_inv_mul_pow hx (qi i) (m i)]

/-! ### 4. Real Closure of `Real.PuiseuxGerm` -/

/-- Every nonnegative convergent Puiseux germ is a square. -/
private lemma isSquare_of_nonneg {a : PuiseuxGerm} (ha : 0 ≤ a) : IsSquare a := by
  by_cases h0 : a = 0
  · subst h0; exact ⟨0, by simp⟩
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    rcases eq_zero_or_exists_ne_zero a with rfl | ⟨q, k, h, hh_an, hh0, hrep⟩
    · exact (h0 rfl).elim
    · have hh_pos : 0 < h 0 := by
        rcases lt_or_gt_of_ne hh0 with hneg | hgt
        · exfalso
          have hnhd : ∀ᶠ t in 𝓝 (0 : ℝ), h t < 0 :=
            hh_an.continuousAt.eventually (Iio_mem_nhds hneg)
          have h0rep : ∀ᶠ x in atTop, (0 : PuiseuxGerm).rep x = 0 :=
            toGerm_eq_coe_iff.mp toGerm_zero
          obtain ⟨x, hx, hfx, hax, h0x, hlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
            ((toGerm_eq_coe_iff.mp hrep).and ((lt_iff_eventually_lt.mp hpos).and
            (h0rep.and ((tendsto_rpow_neg_inv_atTop q).eventually hnhd))))).exists
          rw [h0x, hfx] at hax
          have := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx ((k : ℝ) / (q : ℝ))) hlt
          linarith
        · exact hgt
      let two : ℕ+ := ⟨2, by norm_num⟩
      let q' : ℕ+ := q * two
      have h2_an : AnalyticAt ℝ (fun t : ℝ ↦ h (t ^ 2)) 0 :=
        hh_an.comp_of_eq (analyticAt_id.pow 2) (by norm_num)
      have h2_pos : 0 < h ((0 : ℝ) ^ 2) := by simpa using hh_pos
      let g : ℝ → ℝ := fun t ↦ Real.exp ((1 / 2 : ℝ) * Real.log (h (t ^ 2)))
      have hg_an : AnalyticAt ℝ g 0 := (analyticAt_const.mul (h2_an.log h2_pos)).rexp'
      refine ⟨mkRep q' k g hg_an, PuiseuxGerm.ext ?_⟩
      rw [toGerm_mul, toGerm_mkRep, hrep]
      change _ = (((fun x : ℝ ↦
        (x ^ ((k : ℝ) / (q' : ℝ)) * g (x ^ (-(1 : ℝ) / (q' : ℝ)))) *
        (x ^ ((k : ℝ) / (q' : ℝ)) * g (x ^ (-(1 : ℝ) / (q' : ℝ))))) :
        Germ (atTop : Filter ℝ) ℝ))
      have hnhd : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < h t :=
        hh_an.continuousAt.eventually (Ioi_mem_nhds hh_pos)
      refine Germ.coe_eq.mpr ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_rpow_neg_inv_atTop q).eventually hnhd] with x hx hhx
      have hsq : (x ^ (-(1 : ℝ) / (q' : ℝ))) ^ 2 = x ^ (-(1 : ℝ) / (q : ℝ)) :=
        rpow_neg_inv_mul_pow hx q two
      have hrpow : x ^ ((k : ℝ) / (q' : ℝ)) * x ^ ((k : ℝ) / (q' : ℝ)) =
          x ^ ((k : ℝ) / (q : ℝ)) := by
        rw [← Real.rpow_add hx]
        congr 1
        have hq' : ((q' : ℕ) : ℝ) = (q : ℝ) * 2 := by
          have : (q' : ℕ) = (q : ℕ) * 2 := PNat.mul_coe q two
          rw [this]; push_cast; rfl
        have hq : (q : ℝ) ≠ 0 := by positivity
        rw [hq']
        field_simp
        ring
      have hgmul : g (x ^ (-(1 : ℝ) / (q' : ℝ))) * g (x ^ (-(1 : ℝ) / (q' : ℝ))) =
          h (x ^ (-(1 : ℝ) / (q : ℝ))) := by
        simp only [g, hsq, ← Real.exp_add]
        have hadd : (1 / 2 : ℝ) * Real.log (h (x ^ (-(1 : ℝ) / (q : ℝ)))) +
            (1 / 2 : ℝ) * Real.log (h (x ^ (-(1 : ℝ) / (q : ℝ)))) =
            Real.log (h (x ^ (-(1 : ℝ) / (q : ℝ)))) := by ring
        rw [hadd, Real.exp_log hhx]
      calc
        x ^ ((k : ℝ) / (q : ℝ)) * h (x ^ (-(1 : ℝ) / (q : ℝ)))
          = (x ^ ((k : ℝ) / (q' : ℝ)) * x ^ ((k : ℝ) / (q' : ℝ))) *
              (g (x ^ (-(1 : ℝ) / (q' : ℝ))) * g (x ^ (-(1 : ℝ) / (q' : ℝ)))) := by
                rw [hrpow, hgmul]
        _ = _ := by ring

/-- Simultaneous complexification of finitely many univariate real-analytic functions at `0`. -/
private lemma exists_complexification_fin {κ : Type*} [Finite κ] {f : κ → ℝ → ℝ}
    (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ R > (0 : ℝ), ∃ F : κ → ℂ → ℂ,
      (∀ i, AnalyticOnNhd ℂ (F i) (Metric.ball 0 R)) ∧
      (∀ i (t : ℝ), |t| < R → F i (t : ℂ) = (f i t : ℂ)) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let g : (Fin 1 → ℝ) → κ → ℝ := fun v i ↦ f i (v 0)
  have hg : AnalyticAt ℝ g 0 :=
    analyticAt_pi_iff.mpr fun i ↦
      (hf i).comp_of_eq ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt
        0) rfl
  obtain ⟨R, hR, G, hG, hGr, _⟩ := hg.exists_complexification_pi
  have h0ℂ : (fun i : Fin 1 ↦ ((0 : Fin 1 → ℝ) i : ℂ)) = (0 : Fin 1 → ℂ) := by ext; simp
  rw [h0ℂ] at hG
  let emb : ℂ →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  have hemb_maps : Set.MapsTo emb (Metric.ball (0 : ℂ) R) (Metric.ball (0 : Fin 1 → ℂ) R) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    exact (pi_norm_lt_iff hR).mpr fun _ ↦ hz
  refine ⟨R, hR, fun i z ↦ G (emb z) i, fun i ↦ ?_, fun i t ht ↦ ?_⟩
  · exact ((analyticOnNhd_pi_iff.mp hG) i).comp (emb.analyticOnNhd _) hemb_maps
  · let v : Fin 1 → ℝ := fun _ ↦ t
    have hv : v ∈ Metric.ball (0 : Fin 1 → ℝ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (pi_norm_lt_iff hR).mpr fun _ ↦ by simpa [Real.norm_eq_abs] using ht
    have hvℂ : (fun j : Fin 1 ↦ (v j : ℂ)) = emb (t : ℂ) := by ext; rfl
    have heq := hGr v hv
    rw [hvℂ] at heq
    exact congrFun heq i

private lemma coeff_finset_sum_poly {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp [Polynomial.lcoeff_apply]

private lemma coeff_monicSum {R : Type*} [CommRing R] {d : ℕ} (c : Fin d → R) (k : ℕ) :
    (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).coeff k =
      if h : k < d then c ⟨k, h⟩ else if k = d then 1 else 0 := by
  rw [coeff_add, coeff_X_pow, coeff_finset_sum_poly]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkd : k < d
  · have hsum : (∑ i : Fin d, if k = (i : ℕ) then c i else 0) = c ⟨k, hkd⟩ := by
      rw [Finset.sum_eq_single ⟨k, hkd⟩]
      · simp
      · intro j _ hj; simp [show k ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp [hkd, hkd.ne, hsum]
  · have hsum : (∑ i : Fin d, if k = (i : ℕ) then c i else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [show k ≠ (j : ℕ) from fun h ↦ hkd (h ▸ j.isLt)]
    simp [hkd, hsum]

private lemma monic_monicSum {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (c : Fin d → R) :
    (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).Monic ∧
      (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).natDegree = d := by
  have hle : (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_monicSum]; simp [not_lt.mpr hk.le, hk.ne']
  have hge : d ≤ (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).natDegree := by
    refine le_natDegree_of_ne_zero ?_; rw [coeff_monicSum]; simp
  have hdeg := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_monicSum]; simp

private lemma coeff_finSum {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R) (k : ℕ) :
    (∑ j : Fin m, C (a j) * X ^ (j : ℕ)).coeff k =
      if h : k < m then a ⟨k, h⟩ else 0 := by
  rw [coeff_finset_sum_poly]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkm : k < m
  · rw [Finset.sum_eq_single ⟨k, hkm⟩]
    · simp [hkm]
    · intro j _ hj; simp [show k ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hkm, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show k ≠ (j : ℕ) from fun h ↦ hkm (h ▸ j.isLt)]

private lemma coeff_mul_germ {f₁ f₂ : PuiseuxGerm[X]} {g₁ g₂ : ℝ → ℝ[X]}
    (h₁ : ∀ k, (f₁.coeff k).toGerm =
      ((fun x : ℝ ↦ (g₁ x).coeff k) : Germ (atTop : Filter ℝ) ℝ))
    (h₂ : ∀ k, (f₂.coeff k).toGerm =
      ((fun x : ℝ ↦ (g₂ x).coeff k) : Germ (atTop : Filter ℝ) ℝ)) (k : ℕ) :
    ((f₁ * f₂).coeff k).toGerm =
      ((fun x : ℝ ↦ (g₁ x * g₂ x).coeff k) : Germ (atTop : Filter ℝ) ℝ) := by
  rw [coeff_mul, ← toGermRingHom_apply, map_sum]
  have hterm : ∀ p : ℕ × ℕ,
      toGermRingHom (f₁.coeff p.1 * f₂.coeff p.2) =
        Germ.coeRingHom (atTop : Filter ℝ) (fun x : ℝ ↦ (g₁ x).coeff p.1 * (g₂ x).coeff p.2) := by
    intro p
    rw [map_mul, toGermRingHom_apply, toGermRingHom_apply, h₁ p.1, h₂ p.2]
    exact (map_mul (Germ.coeRingHom (atTop : Filter ℝ))
      (fun x : ℝ ↦ (g₁ x).coeff p.1) (fun x : ℝ ↦ (g₂ x).coeff p.2)).symm
  simp_rw [hterm]
  rw [← map_sum (Germ.coeRingHom (atTop : Filter ℝ))]
  refine Germ.coe_eq.mpr (.of_forall fun x ↦ ?_)
  simp [coeff_mul]

private lemma coeff_derivative_germ {f : PuiseuxGerm[X]} {g : ℝ → ℝ[X]}
    (h : ∀ k, (f.coeff k).toGerm =
      ((fun x : ℝ ↦ (g x).coeff k) : Germ (atTop : Filter ℝ) ℝ)) (k : ℕ) :
    ((derivative f).coeff k).toGerm =
      ((fun x : ℝ ↦ (derivative (g x)).coeff k) : Germ (atTop : Filter ℝ) ℝ) := by
  rw [coeff_derivative, toGerm_mul, h (k + 1)]
  have hcast : ((k + 1 : PuiseuxGerm)).toGerm =
      Germ.coeRingHom (atTop : Filter ℝ) (fun _ : ℝ ↦ ((k + 1 : ℕ) : ℝ)) := by
    rw [← Nat.cast_succ, ← toGermRingHom_apply, map_natCast]
    rfl
  rw [hcast]
  change (Germ.coeRingHom (atTop : Filter ℝ) (fun x : ℝ ↦ (g x).coeff (k + 1))) *
      (Germ.coeRingHom (atTop : Filter ℝ) (fun _ : ℝ ↦ ((k + 1 : ℕ) : ℝ))) = _
  rw [← map_mul (Germ.coeRingHom (atTop : Filter ℝ))]
  refine Germ.coe_eq.mpr (.of_forall fun x ↦ ?_)
  simp [coeff_derivative]

/-- Real analytic splitting of a monic odd-degree analytic polynomial family that is complex
separable on a punctured complex disc around `0`. -/
private lemma exists_analytic_real_root_of_separable_family {d : ℕ} (hodd : Odd d)
    {c : Fin d → ℝ → ℝ} {R : ℝ} (hR : 0 < R) {cℂ : Fin d → ℂ → ℂ}
    (hcℂ_an : ∀ i, AnalyticOnNhd ℂ (cℂ i) (Metric.ball 0 R))
    (hcℂ_real : ∀ i (t : ℝ), |t| < R → cℂ i (t : ℂ) = (c i t : ℂ))
    (hsep : ∀ z ∈ Metric.ball (0 : ℂ) R \ {0},
      (X ^ d + ∑ i : Fin d, C (cℂ i z) * X ^ (i : ℕ)).Separable) :
    ∃ ρ : ℝ → ℝ, AnalyticAt ℝ ρ 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0,
        (X ^ d + ∑ i : Fin d, C (c i (t ^ d.factorial)) * X ^ (i : ℕ)).eval (ρ t) = 0 := by
  let Preal : ℝ → ℝ[X] := fun t ↦ X ^ d + ∑ i : Fin d, C (c i t) * X ^ (i : ℕ)
  let Pℂ : ℂ → ℂ[X] := fun z ↦ X ^ d + ∑ i : Fin d, C (cℂ i z) * X ^ (i : ℕ)
  have hPℂ_coeff_an : ∀ k : ℕ, AnalyticOnNhd ℂ (fun z ↦ (Pℂ z).coeff k) (Metric.ball 0 R) := by
    intro k
    have hfun : (fun z ↦ (Pℂ z).coeff k) =
        fun z ↦ if h : k < d then cℂ ⟨k, h⟩ z else if k = d then 1 else 0 :=
      funext fun z ↦ coeff_monicSum (fun i ↦ cℂ i z) k
    rw [hfun]
    split_ifs with h1 h2
    · exact hcℂ_an ⟨k, h1⟩
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
  let R' : ℝ := min (1 / 2) (R / 2)
  have hR' : 0 < R' := lt_min (by norm_num) (by positivity)
  have hR'_pow : R' ^ d.factorial ≤ R := by
    have h1 : R' ^ d.factorial ≤ R' :=
      (pow_le_pow_of_le_one hR'.le ((min_le_left _ _).trans (by norm_num))
        (Nat.factorial_pos d)).trans_eq (pow_one R')
    exact h1.trans ((min_le_right _ _).trans (by linarith))
  let : ContractibleSpace (Set.univ : Set ℂ) := convex_univ.contractibleSpace ⟨0, Set.mem_univ 0⟩
  let : SimplyConnectedSpace (Set.univ : Set ℂ) := SimplyConnectedSpace.ofContractible _
  obtain ⟨r, hr_an, hr_fac, _⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball
      (E := ℂ) (U := Set.univ) (F := fun b : ℂ × ℂ ↦ Pℂ b.2) (d := d) (n := d.factorial)
      (R := R) (R' := R') isOpen_univ
      (fun i _ ↦ (hPℂ_coeff_an i).comp analyticOnNhd_snd (fun _ hb ↦ hb.2.1))
      (fun i _ ↦ (hPℂ_coeff_an i).continuousOn.comp continuousOn_snd (fun _ hb ↦ hb.2))
      (fun b _ ↦ (monic_monicSum (fun i ↦ cℂ i b.2)).1)
      (fun b _ ↦ (monic_monicSum (fun i ↦ cℂ i b.2)).2)
      (fun b hb ↦ hsep b.2 hb.2)
      (Nat.factorial_ne_zero d) hR'_pow (dvd_refl _)
  let r₀ : Fin d → ℂ → ℂ := fun i z ↦ r i (0, z)
  have hr₀_an : ∀ i, AnalyticOnNhd ℂ (r₀ i) (Metric.ball 0 R') := fun i ↦
    (hr_an i).comp ((ContinuousLinearMap.inr ℂ ℂ ℂ).analyticOnNhd _)
      (fun z hz ↦ ⟨Set.mem_univ 0, hz⟩)
  have hmap_real : ∀ t : ℝ, |t| < R → (Preal t).map Complex.ofRealHom = Pℂ (t : ℂ) := by
    intro t ht
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rw [coeff_map, Complex.ofRealHom_eq_coe]
    dsimp only [Preal, Pℂ]
    rw [coeff_monicSum, coeff_monicSum]
    split_ifs with h1 h2
    · exact (hcℂ_real ⟨k, h1⟩ t ht).symm
    · simp
    · simp
  have hreal_root : ∀ m : ℕ, ∃ i : Fin d, (r₀ i ((R' / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ)).im = 0 := by
    intro m
    let sm : ℝ := R' / ((m + 2 : ℕ) : ℝ)
    have hsm_pos : 0 < sm := by dsimp [sm]; positivity
    have hsm_lt : sm < R' := div_lt_self hR' (by norm_cast; omega)
    have hsm_ball : (sm : ℂ) ∈ Metric.ball (0 : ℂ) R' := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsm_pos]
      exact hsm_lt
    have hsm_pow_lt : |sm ^ d.factorial| < R := by
      rw [abs_of_pos (pow_pos hsm_pos _)]
      exact (pow_lt_pow_left₀ hsm_lt hsm_pos.le (Nat.factorial_ne_zero d)).trans_le hR'_pow
    obtain ⟨y, hy⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := Preal (sm ^ d.factorial))
      (by rwa [(monic_monicSum (fun i ↦ c i (sm ^ d.factorial))).2])
    have hprod : (∏ i : Fin d, ((y : ℂ) - r₀ i (sm : ℂ))) = 0 := by
      have hfac := hr_fac (0, (sm : ℂ)) ⟨Set.mem_univ 0, hsm_ball⟩
      have heval : (Pℂ ((sm : ℂ) ^ d.factorial)).eval (y : ℂ) = 0 := by
        have hcast : ((sm : ℂ) ^ d.factorial) = ((sm ^ d.factorial : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, ← hmap_real (sm ^ d.factorial) hsm_pow_lt, eval_map,
          ← Complex.ofRealHom_eq_coe y, eval₂_at_apply, hy.eq_zero, map_zero]
      rw [hfac, eval_prod] at heval
      simpa only [eval_sub, eval_X, eval_C] using heval
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
    refine ⟨i, ?_⟩
    rw [show r₀ i (sm : ℂ) = (y : ℂ) from (sub_eq_zero.mp hi).symm, Complex.ofReal_im]
  choose idx hidx using hreal_root
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
  let imFn : ℝ → ℝ := fun t ↦ (r₀ i₀ (t : ℂ)).im
  have him_an : AnalyticAt ℝ imFn 0 := (hr₀_an i₀ 0 (Metric.mem_ball_self hR')).im_ofReal
  have him_freq : ∃ᶠ t in 𝓝[≠] (0 : ℝ), imFn t = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhdsWithin_iff.mp hU
    obtain ⟨N, hN⟩ := exists_nat_gt (R' / ε)
    have hnot_sub : ¬ (idx ⁻¹' {i₀} ⊆ Set.Iio N) := fun hsub ↦
      (not_finite_iff_infinite.mpr hi₀_inf) ((Set.finite_lt_nat N).subset hsub).to_subtype
    obtain ⟨m, hm_mem, hm_ge⟩ := Set.not_subset.mp hnot_sub
    let sm : ℝ := R' / ((m + 2 : ℕ) : ℝ)
    have hsm_pos : 0 < sm := by dsimp [sm]; positivity
    have hsm_lt : sm < ε := by
      have hpos_m : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have h1 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.mp hm_ge
      have h2 : (m : ℝ) < ((m + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_add_of_pos_right (by omega)
      have := (div_lt_iff₀ hε).mp (lt_trans hN (lt_of_le_of_lt h1 h2))
      dsimp only [sm]
      rw [div_lt_iff₀ hpos_m]
      linarith
    have hmemU : sm ∈ U := hUε ⟨(by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hsm_pos]
      exact hsm_lt), hsm_pos.ne'⟩
    refine ⟨sm, hmemU, ?_⟩
    have heqi : idx m = i₀ := hm_mem
    simpa [imFn, sm, heqi] using hidx m
  have him_zero : ∀ᶠ t in 𝓝 (0 : ℝ), imFn t = 0 :=
    him_an.frequently_zero_iff_eventually_zero.mp him_freq
  let ρ : ℝ → ℝ := fun t ↦ (r₀ i₀ (t : ℂ)).re
  refine ⟨ρ, (hr₀_an i₀ 0 (Metric.mem_ball_self hR')).re_ofReal, ?_⟩
  have hball_nhd : ∀ᶠ t : ℝ in 𝓝 0, |t| < R' :=
    Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hR') fun t ht ↦ by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
  filter_upwards [hball_nhd, him_zero] with t ht him
  have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) R' := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht
  have ht_pow_lt : |t ^ d.factorial| < R := by
    rw [abs_pow]
    exact (pow_lt_pow_left₀ ht (abs_nonneg t) (Nat.factorial_ne_zero d)).trans_le hR'_pow
  have hρℂ : (ρ t : ℂ) = r₀ i₀ (t : ℂ) := by
    apply Complex.ext
    · simp [ρ]
    · simpa [imFn] using him.symm
  apply Complex.ofReal_injective
  have hcast : ((t ^ d.factorial : ℝ) : ℂ) = (t : ℂ) ^ d.factorial := by push_cast; rfl
  rw [Complex.ofReal_zero, ← Complex.ofRealHom_eq_coe, ← eval₂_at_apply, ← eval_map,
    hmap_real (t ^ d.factorial) ht_pow_lt, hcast, Complex.ofRealHom_eq_coe, hρℂ,
    hr_fac (0, (t : ℂ)) ⟨Set.mem_univ 0, ht_ball⟩, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [r₀])

/-- Every monic separable odd-degree polynomial over `PuiseuxGerm` has a root in `PuiseuxGerm`. -/
private lemma exists_isRoot_of_monic_separable_odd {P : PuiseuxGerm[X]}
    (hmonic : P.Monic) (hodd : Odd P.natDegree) (hsep : P.Separable) :
    ∃ z : PuiseuxGerm, P.IsRoot z := by
  classical
  set d := P.natDegree with hd_def
  have hd_pos : 0 < d := by rcases hodd with ⟨m, hm⟩; omega
  rcases hsep with ⟨A, B, hBez⟩
  obtain ⟨q₀, K₀, p₀, hp₀_an, hp₀_rep⟩ :=
    exists_common_rep_fin (a := fun i : Fin d ↦ (P.coeff i).toGerm) (fun i ↦ (P.coeff i).isPuiseux)
  let s : PuiseuxGerm := mkRep q₀ (K₀ : ℤ) (fun _ ↦ 1) analyticAt_const
  have hs_ne : s ≠ 0 := by
    intro hs0
    have h1 : ∀ᶠ x in atTop, x ^ ((K₀ : ℝ) / (q₀ : ℝ)) * (1 : ℝ) = 0 :=
      Germ.coe_eq.mp (congrArg toGerm hs0)
    obtain ⟨x, hx, heq⟩ := ((eventually_gt_atTop (0 : ℝ)).and h1).exists
    rw [mul_one] at heq
    exact (Real.rpow_pos_of_pos hx _).ne' heq
  let Q : PuiseuxGerm[X] := C (s⁻¹ ^ d) * P.comp (C s * X)
  have hQ_coeff : ∀ k : ℕ, Q.coeff k = s⁻¹ ^ d * (P.coeff k * s ^ k) := fun k ↦ by
    simp only [Q, coeff_C_mul]; congr 1; rw [Polynomial.comp_C_mul_X_coeff]
  have hQ_coeff_d : Q.coeff d = 1 := by
    rw [hQ_coeff, show P.coeff d = 1 from hmonic.coeff_natDegree, one_mul, ← mul_pow,
      inv_mul_cancel₀ hs_ne, one_pow]
  have hQ_deg : Q.natDegree = d :=
    le_antisymm
      (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hQ_coeff, coeff_eq_zero_of_natDegree_lt (hd_def ▸ hk), zero_mul, mul_zero])
      (le_natDegree_of_ne_zero (by rw [hQ_coeff_d]; exact one_ne_zero))
  let c₀ : Fin d → ℝ → ℝ := fun i t ↦ t ^ ((d - 1 - (i : ℕ)) * K₀) * p₀ i t
  have hc₀_an : ∀ i : Fin d, AnalyticAt ℝ (c₀ i) 0 := fun i ↦ (analyticAt_id.pow _).mul (hp₀_an i)
  have hc₀_rep : ∀ i : Fin d, (Q.coeff i).toGerm =
      ((fun x : ℝ ↦ c₀ i (x ^ (-(1 : ℝ) / (q₀ : ℝ)))) : Germ (atTop : Filter ℝ) ℝ) := by
    intro i
    rw [hQ_coeff, toGerm_mul, toGerm_mul, toGerm_pow, toGerm_pow, toGerm_inv, hp₀_rep i]
    change (((fun x : ℝ ↦
      ((x ^ ((K₀ : ℝ) / (q₀ : ℝ)) * 1)⁻¹) ^ d *
        ((x ^ ((K₀ : ℝ) / (q₀ : ℝ)) * p₀ i (x ^ (-(1 : ℝ) / (q₀ : ℝ)))) *
          (x ^ ((K₀ : ℝ) / (q₀ : ℝ)) * 1) ^ (i : ℕ))) : Germ (atTop : Filter ℝ) ℝ) = _)
    refine Germ.coe_eq.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [c₀]
    simp only [mul_one]
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
    have hexp : x ^ (-((K₀ : ℝ) / (q₀ : ℝ) * (d : ℝ))) *
          (x ^ ((K₀ : ℝ) / (q₀ : ℝ)) * x ^ ((K₀ : ℝ) / (q₀ : ℝ) * (i : ℝ))) =
        x ^ (-(1 : ℝ) / (q₀ : ℝ) * (((d - 1 - (i : ℕ)) * K₀ : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      have h1 : (i : ℕ) ≤ d - 1 := by omega
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hd_pos, Nat.cast_one]
      ring
    calc
      _ = (x ^ (-((K₀ : ℝ) / (q₀ : ℝ) * (d : ℝ))) *
            (x ^ ((K₀ : ℝ) / (q₀ : ℝ)) * x ^ ((K₀ : ℝ) / (q₀ : ℝ) * (i : ℝ)))) *
            p₀ i (x ^ (-(1 : ℝ) / (q₀ : ℝ))) := by ring
      _ = _ := by rw [hexp]
  let A₁ : PuiseuxGerm[X] := C (s ^ d) * A.comp (C s * X)
  let B₁ : PuiseuxGerm[X] := C (s ^ (d - 1)) * B.comp (C s * X)
  have hBezQ : A₁ * Q + B₁ * derivative Q = 1 := by
    have hderivQ : derivative Q = C (s⁻¹ ^ (d - 1)) * (derivative P).comp (C s * X) := by
      dsimp only [Q]
      rw [derivative_C_mul, derivative_comp, derivative_C_mul_X, ← mul_assoc,
        mul_comm _ (C s), ← map_mul]
      congr 2
      conv_lhs => rw [show d = (d - 1) + 1 from (Nat.sub_add_cancel hd_pos).symm, pow_succ']
      rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
    have hcomp : A.comp (C s * X) * P.comp (C s * X) +
        B.comp (C s * X) * (derivative P).comp (C s * X) = 1 := by
      simpa only [add_comp, mul_comp, one_comp] using
        congrArg (fun f : PuiseuxGerm[X] ↦ f.comp (C s * X)) hBez
    have hs1 : (C (s ^ d) : PuiseuxGerm[X]) * C (s⁻¹ ^ d) = 1 := by
      rw [← map_mul, ← mul_pow, mul_inv_cancel₀ hs_ne, one_pow, map_one]
    have hs2 : (C (s ^ (d - 1)) : PuiseuxGerm[X]) * C (s⁻¹ ^ (d - 1)) = 1 := by
      rw [← map_mul, ← mul_pow, mul_inv_cancel₀ hs_ne, one_pow, map_one]
    dsimp only [A₁, B₁]; rw [hderivQ]
    calc
      _ = (C (s ^ d) * C (s⁻¹ ^ d)) * (A.comp (C s * X) * P.comp (C s * X)) +
            (C (s ^ (d - 1)) * C (s⁻¹ ^ (d - 1))) *
              (B.comp (C s * X) * (derivative P).comp (C s * X)) := by ring
      _ = 1 := by rw [hs1, hs2, one_mul, one_mul, hcomp]
  let dA : ℕ := A₁.natDegree + 1
  let dB : ℕ := B₁.natDegree + 1
  obtain ⟨q₁, L₁, ab₁, hab₁_an, hab₁_rep⟩ :=
    exists_common_rep_fin
      (a := Sum.elim (fun j : Fin dA ↦ (A₁.coeff j).toGerm)
        (fun j : Fin dB ↦ (B₁.coeff j).toGerm))
      (fun u ↦ by
        rcases u with j | j
        · exact (A₁.coeff j).isPuiseux
        · exact (B₁.coeff j).isPuiseux)
  let q : ℕ+ := q₀ * q₁
  let L : ℕ := L₁ * (q₀ : ℕ)
  let c : Fin d → ℝ → ℝ := fun i t ↦ c₀ i (t ^ (q₁ : ℕ))
  let α : Fin dA → ℝ → ℝ := fun j t ↦ ab₁ (Sum.inl j) (t ^ (q₀ : ℕ))
  let β : Fin dB → ℝ → ℝ := fun j t ↦ ab₁ (Sum.inr j) (t ^ (q₀ : ℕ))
  have hc_an : ∀ i, AnalyticAt ℝ (c i) 0 := fun i ↦
    (hc₀_an i).comp_of_eq (analyticAt_id.pow (q₁ : ℕ)) (by simp [zero_pow q₁.ne_zero])
  have hα_an : ∀ j, AnalyticAt ℝ (α j) 0 := fun j ↦
    (hab₁_an (Sum.inl j)).comp_of_eq (analyticAt_id.pow (q₀ : ℕ)) (by simp [zero_pow q₀.ne_zero])
  have hβ_an : ∀ j, AnalyticAt ℝ (β j) 0 := fun j ↦
    (hab₁_an (Sum.inr j)).comp_of_eq (analyticAt_id.pow (q₀ : ℕ)) (by simp [zero_pow q₀.ne_zero])
  have hc_rep : ∀ i : Fin d, (Q.coeff i).toGerm =
      ((fun x : ℝ ↦ c i (x ^ (-(1 : ℝ) / (q : ℝ)))) : Germ (atTop : Filter ℝ) ℝ) := fun i ↦ by
    rw [hc₀_rep i]
    refine Germ.coe_eq.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [c, q]; rw [rpow_neg_inv_mul_pow hx q₀ q₁]
  have hα_rep : ∀ j : Fin dA, (A₁.coeff j).toGerm =
      ((fun x : ℝ ↦ x ^ ((L : ℝ) / (q : ℝ)) * α j (x ^ (-(1 : ℝ) / (q : ℝ)))) :
        Germ (atTop : Filter ℝ) ℝ) := fun j ↦ by
    obtain ⟨_, h'⟩ := puiseux_refine_denom (hab₁_an (Sum.inl j)) (hab₁_rep (Sum.inl j)) q₀
    simp only [Sum.elim_inl] at h'
    rw [mul_comm q₁ q₀] at h'
    rw [h']
    exact Germ.coe_eq.mpr (.of_forall fun _ ↦ by simp only [α, L, q]; push_cast; rfl)
  have hβ_rep : ∀ j : Fin dB, (B₁.coeff j).toGerm =
      ((fun x : ℝ ↦ x ^ ((L : ℝ) / (q : ℝ)) * β j (x ^ (-(1 : ℝ) / (q : ℝ)))) :
        Germ (atTop : Filter ℝ) ℝ) := fun j ↦ by
    obtain ⟨_, h'⟩ := puiseux_refine_denom (hab₁_an (Sum.inr j)) (hab₁_rep (Sum.inr j)) q₀
    simp only [Sum.elim_inr] at h'
    rw [mul_comm q₁ q₀] at h'
    rw [h']
    exact Germ.coe_eq.mpr (.of_forall fun _ ↦ by simp only [β, L, q]; push_cast; rfl)
  -- Complexify `c, α, β` simultaneously on `ball 0 R` and lift the Bezout identity.
  obtain ⟨R, hR, allℂ, hallℂ_an, hallℂ_real⟩ :=
    exists_complexification_fin (f := Sum.elim c (Sum.elim α β))
      (fun u ↦ by rcases u with i | (j | j); exacts [hc_an i, hα_an j, hβ_an j])
  let cℂ : Fin d → ℂ → ℂ := fun i ↦ allℂ (Sum.inl i)
  let αℂ : Fin dA → ℂ → ℂ := fun j ↦ allℂ (Sum.inr (Sum.inl j))
  let βℂ : Fin dB → ℂ → ℂ := fun j ↦ allℂ (Sum.inr (Sum.inr j))
  let Preal : ℝ → ℝ[X] := fun t ↦ X ^ d + ∑ i : Fin d, C (c i t) * X ^ (i : ℕ)
  let Areal : ℝ → ℝ[X] := fun t ↦ ∑ j : Fin dA, C (α j t) * X ^ (j : ℕ)
  let Breal : ℝ → ℝ[X] := fun t ↦ ∑ j : Fin dB, C (β j t) * X ^ (j : ℕ)
  let Pℂ : ℂ → ℂ[X] := fun z ↦ X ^ d + ∑ i : Fin d, C (cℂ i z) * X ^ (i : ℕ)
  let Aℂ : ℂ → ℂ[X] := fun z ↦ ∑ j : Fin dA, C (αℂ j z) * X ^ (j : ℕ)
  let Bℂ : ℂ → ℂ[X] := fun z ↦ ∑ j : Fin dB, C (βℂ j z) * X ^ (j : ℕ)
  have hQ_g : ∀ k, (Q.coeff k).toGerm =
      ((fun x : ℝ ↦ (Preal (x ^ (-(1 : ℝ) / (q : ℝ)))).coeff k) : Germ (atTop : Filter ℝ) ℝ) := by
    intro k
    by_cases hkd : k < d
    · rw [hc_rep ⟨k, hkd⟩]
      exact Germ.coe_eq.mpr (.of_forall fun x ↦ by
        dsimp only [Preal]; rw [coeff_monicSum]; simp [hkd])
    · by_cases hkeq : k = d
      · subst hkeq; rw [hQ_coeff_d, toGerm_one]
        exact Germ.coe_eq.mpr (.of_forall fun x ↦ by
          dsimp only [Preal]; rw [coeff_monicSum]; simp)
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k), toGerm_zero]
        exact Germ.coe_eq.mpr (.of_forall fun x ↦ by
          dsimp only [Preal]; rw [coeff_monicSum]; simp [hkd, hkeq])
  have hA_g : ∀ k, (A₁.coeff k).toGerm =
      ((fun x : ℝ ↦ (C (x ^ ((L : ℝ) / (q : ℝ))) * Areal (x ^ (-(1 : ℝ) / (q : ℝ)))).coeff k) :
        Germ (atTop : Filter ℝ) ℝ) := by
    intro k
    by_cases hk : k < dA
    · rw [hα_rep ⟨k, hk⟩]
      exact Germ.coe_eq.mpr (.of_forall fun x ↦ by
        dsimp only [Areal]; rw [coeff_C_mul, coeff_finSum]; simp [hk])
    · rw [coeff_eq_zero_of_natDegree_lt (by dsimp [dA] at hk; omega), toGerm_zero]
      exact Germ.coe_eq.mpr (.of_forall fun x ↦ by
        dsimp only [Areal]; rw [coeff_C_mul, coeff_finSum]; simp [hk])
  have hB_g : ∀ k, (B₁.coeff k).toGerm =
      ((fun x : ℝ ↦ (C (x ^ ((L : ℝ) / (q : ℝ))) * Breal (x ^ (-(1 : ℝ) / (q : ℝ)))).coeff k) :
        Germ (atTop : Filter ℝ) ℝ) := by
    intro k
    by_cases hk : k < dB
    · rw [hβ_rep ⟨k, hk⟩]
      exact Germ.coe_eq.mpr (.of_forall fun x ↦ by
        dsimp only [Breal]; rw [coeff_C_mul, coeff_finSum]; simp [hk])
    · rw [coeff_eq_zero_of_natDegree_lt (by dsimp [dB] at hk; omega), toGerm_zero]
      exact Germ.coe_eq.mpr (.of_forall fun x ↦ by
        dsimp only [Breal]; rw [coeff_C_mul, coeff_finSum]; simp [hk])
  have hPℂ_an : ∀ k, AnalyticOnNhd ℂ (fun z ↦ (Pℂ z).coeff k) (Metric.ball 0 R) := fun k ↦ by
    have hfun : (fun z ↦ (Pℂ z).coeff k) =
        fun z ↦ if h : k < d then cℂ ⟨k, h⟩ z else if k = d then 1 else 0 :=
      funext fun z ↦ coeff_monicSum (fun i ↦ cℂ i z) k
    rw [hfun]; split_ifs with h1 h2
    · exact hallℂ_an (Sum.inl ⟨k, h1⟩)
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
  have hAℂ_an : ∀ k, AnalyticOnNhd ℂ (fun z ↦ (Aℂ z).coeff k) (Metric.ball 0 R) := fun k ↦ by
    have hfun : (fun z ↦ (Aℂ z).coeff k) = fun z ↦ if h : k < dA then αℂ ⟨k, h⟩ z else 0 :=
      funext fun z ↦ coeff_finSum (fun j ↦ αℂ j z) k
    rw [hfun]; split_ifs with h1
    · exact hallℂ_an (Sum.inr (Sum.inl ⟨k, h1⟩))
    · exact analyticOnNhd_const
  have hBℂ_an : ∀ k, AnalyticOnNhd ℂ (fun z ↦ (Bℂ z).coeff k) (Metric.ball 0 R) := fun k ↦ by
    have hfun : (fun z ↦ (Bℂ z).coeff k) = fun z ↦ if h : k < dB then βℂ ⟨k, h⟩ z else 0 :=
      funext fun z ↦ coeff_finSum (fun j ↦ βℂ j z) k
    rw [hfun]; split_ifs with h1
    · exact hallℂ_an (Sum.inr (Sum.inr ⟨k, h1⟩))
    · exact analyticOnNhd_const
  have hBezℂ : ∀ z ∈ Metric.ball (0 : ℂ) R,
      Aℂ z * Pℂ z + Bℂ z * derivative (Pℂ z) = C (z ^ L) := by
    have hcoeff0 : ∀ k, ∀ z ∈ Metric.ball (0 : ℂ) R,
        (Aℂ z * Pℂ z + Bℂ z * derivative (Pℂ z) - C (z ^ L)).coeff k = 0 := by
      intro k
      let Dk : ℂ → ℂ := fun z ↦ (Aℂ z * Pℂ z + Bℂ z * derivative (Pℂ z) - C (z ^ L)).coeff k
      have hDk_an : AnalyticOnNhd ℂ Dk (Metric.ball 0 R) := by
        have hDk_eq : Dk =
            ((∑ p ∈ Finset.antidiagonal k, fun z ↦ (Aℂ z).coeff p.1 * (Pℂ z).coeff p.2) +
             (∑ p ∈ Finset.antidiagonal k,
               fun z ↦ (Bℂ z).coeff p.1 * ((p.2 + 1 : ℂ) * (Pℂ z).coeff (p.2 + 1)))) -
            (fun z ↦ if k = 0 then z ^ L else 0) := by
          ext z
          simp only [Dk, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, coeff_sub, coeff_add,
            coeff_mul, coeff_derivative, coeff_C]
          congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hDk_eq]
        refine ((Finset.analyticOnNhd_sum (Finset.antidiagonal k) fun (p : ℕ × ℕ) _ ↦
          (hAℂ_an p.1).mul (hPℂ_an p.2)).add
          (Finset.analyticOnNhd_sum (Finset.antidiagonal k) fun (p : ℕ × ℕ) _ ↦
            (hBℂ_an p.1).mul (analyticOnNhd_const.mul (hPℂ_an (p.2 + 1))))).sub ?_
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]; exact analyticOnNhd_id.pow L
        · simp only [hk0, ↓reduceIte]; exact analyticOnNhd_const
      have hBezk_germ :
          ((fun x : ℝ ↦ (C (x ^ ((L : ℝ) / (q : ℝ))) *
            (Areal (x ^ (-(1 : ℝ) / (q : ℝ))) * Preal (x ^ (-(1 : ℝ) / (q : ℝ))) +
             Breal (x ^ (-(1 : ℝ) / (q : ℝ))) *
               derivative (Preal (x ^ (-(1 : ℝ) / (q : ℝ)))))).coeff k) :
            Germ (atTop : Filter ℝ) ℝ) =
          ((fun _ : ℝ ↦ (1 : ℝ[X]).coeff k) : Germ (atTop : Filter ℝ) ℝ) := by
        have h := congrArg (fun f : PuiseuxGerm[X] ↦ (f.coeff k).toGerm) hBezQ
        rw [coeff_add, toGerm_add, coeff_mul_germ hA_g hQ_g,
          coeff_mul_germ hB_g (coeff_derivative_germ hQ_g)] at h
        have hrhs : ((1 : PuiseuxGerm[X]).coeff k).toGerm =
            ((fun _ : ℝ ↦ (1 : ℝ[X]).coeff k) : Germ (atTop : Filter ℝ) ℝ) := by
          rw [coeff_one, coeff_one]; split_ifs <;> rfl
        rw [hrhs] at h
        change Germ.coeRingHom (atTop : Filter ℝ) _ + Germ.coeRingHom (atTop : Filter ℝ) _ = _ at h
        rw [← map_add (Germ.coeRingHom (atTop : Filter ℝ))] at h
        rw [← h]
        refine Germ.coe_eq.mpr (.of_forall fun x ↦ ?_)
        change (C (x ^ ((L : ℝ) / (q : ℝ))) * _).coeff k = _ + _
        rw [mul_add, ← mul_assoc, ← mul_assoc, coeff_add]
      have hev_real : ∀ᶠ x : ℝ in atTop,
          (Areal (x ^ (-(1 : ℝ) / (q : ℝ))) * Preal (x ^ (-(1 : ℝ) / (q : ℝ))) +
            Breal (x ^ (-(1 : ℝ) / (q : ℝ))) *
              derivative (Preal (x ^ (-(1 : ℝ) / (q : ℝ)))) -
            C ((x ^ (-(1 : ℝ) / (q : ℝ))) ^ L)).coeff k = 0 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), Germ.coe_eq.mp hBezk_germ] with x hx hxeq
        rw [coeff_C_mul] at hxeq
        have htL : (x ^ (-(1 : ℝ) / (q : ℝ))) ^ L * x ^ ((L : ℝ) / (q : ℝ)) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
          have : -(1 : ℝ) / (q : ℝ) * (L : ℝ) + (L : ℝ) / (q : ℝ) = 0 := by ring
          rw [this, Real.rpow_zero]
        have hmul := congrArg (fun v : ℝ ↦ (x ^ (-(1 : ℝ) / (q : ℝ))) ^ L * v) hxeq
        rw [← mul_assoc, htL, one_mul] at hmul
        rw [coeff_sub, hmul, coeff_one, coeff_C]
        split_ifs <;> simp
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Dk z = 0 := by
        rw [Filter.frequently_iff]
        intro U hU
        obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhdsWithin_iff.mp hU
        have hsmall : ∀ᶠ x : ℝ in atTop, x ^ (-(1 : ℝ) / (q : ℝ)) < min ε R :=
          (tendsto_rpow_neg_inv_atTop q).eventually (Iio_mem_nhds (lt_min hε hR))
        obtain ⟨x, hx, hlt, hreal⟩ :=
          ((eventually_gt_atTop (0 : ℝ)).and (hsmall.and hev_real)).exists
        let t : ℝ := x ^ (-(1 : ℝ) / (q : ℝ))
        have ht_pos : 0 < t := Real.rpow_pos_of_pos hx _
        have ht_R : |t| < R := by
          rw [abs_of_pos ht_pos]; exact lt_of_lt_of_le hlt (min_le_right _ _)
        refine ⟨(t : ℂ), hUε ⟨(by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ht_pos]
          exact lt_of_lt_of_le hlt (min_le_left _ _)), by simp [ht_pos.ne']⟩, ?_⟩
        have hmapP : (Preal t).map Complex.ofRealHom = Pℂ (t : ℂ) :=
          AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ by
            rw [coeff_map, Complex.ofRealHom_eq_coe]
            dsimp only [Preal, Pℂ]; rw [coeff_monicSum, coeff_monicSum]
            split_ifs with h1 h2
            · exact (hallℂ_real (Sum.inl ⟨n, h1⟩) t ht_R).symm
            · simp
            · simp)
        have hmapA : (Areal t).map Complex.ofRealHom = Aℂ (t : ℂ) :=
          AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ by
            rw [coeff_map, Complex.ofRealHom_eq_coe]
            dsimp only [Areal, Aℂ]; rw [coeff_finSum, coeff_finSum]
            split_ifs with h1
            · exact (hallℂ_real (Sum.inr (Sum.inl ⟨n, h1⟩)) t ht_R).symm
            · simp)
        have hmapB : (Breal t).map Complex.ofRealHom = Bℂ (t : ℂ) :=
          AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ by
            rw [coeff_map, Complex.ofRealHom_eq_coe]
            dsimp only [Breal, Bℂ]; rw [coeff_finSum, coeff_finSum]
            split_ifs with h1
            · exact (hallℂ_real (Sum.inr (Sum.inr ⟨n, h1⟩)) t ht_R).symm
            · simp)
        have hreal' :
            (Areal t * Preal t + Breal t * derivative (Preal t) - C (t ^ L)).coeff k = 0 := hreal
        have hmap := congrArg (Complex.ofReal : ℝ → ℂ) hreal'
        rw [← Complex.ofRealHom_eq_coe, ← coeff_map, Polynomial.map_sub, Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, map_C,
          hmapP, hmapA, hmapB] at hmap
        simpa [Dk] using hmap
      exact hDk_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR) hfreq
    intro z hz
    exact sub_eq_zero.mp
      (AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ by rw [coeff_zero]; exact hcoeff0 k z hz))
  have hsepℂ : ∀ z ∈ Metric.ball (0 : ℂ) R \ {0}, (Pℂ z).Separable := by
    intro z hz
    refine ⟨C (z ^ L)⁻¹ * Aℂ z, C (z ^ L)⁻¹ * Bℂ z, ?_⟩
    calc
      _ = C (z ^ L)⁻¹ * (Aℂ z * Pℂ z + Bℂ z * derivative (Pℂ z)) := by ring
      _ = C (z ^ L)⁻¹ * C (z ^ L) := by rw [hBezℂ z hz.1]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero L hz.2), map_one]
  obtain ⟨ρ, hρ_an, hρ_root⟩ := exists_analytic_real_root_of_separable_family hodd hR
    (fun i ↦ hallℂ_an (Sum.inl i)) (fun i t ht ↦ hallℂ_real (Sum.inl i) t ht) hsepℂ
  let dfac : ℕ+ := ⟨d.factorial, Nat.factorial_pos d⟩
  let zQ : PuiseuxGerm := mkRep (q * dfac) 0 ρ hρ_an
  have hzQ_root : Q.IsRoot zQ := by
    rw [Polynomial.IsRoot, PuiseuxGerm.ext_iff, toGerm_zero]
    have hQ_eq : Q = X ^ d + ∑ i : Fin d, C (Q.coeff i) * X ^ (i : ℕ) :=
      AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ by
        rw [coeff_monicSum]; split_ifs with h1 h2
        · rfl
        · subst h2; exact hQ_coeff_d
        · exact coeff_eq_zero_of_natDegree_lt (by omega))
    have hQeval : (Q.eval zQ).toGerm =
        zQ.toGerm ^ d + ∑ i : Fin d, (Q.coeff i).toGerm * zQ.toGerm ^ (i : ℕ) := by
      conv_lhs => rw [hQ_eq]
      rw [← Polynomial.coe_evalRingHom, map_add, map_pow, map_sum]
      simp only [Polynomial.coe_evalRingHom, eval_X, eval_mul, eval_C, eval_pow]
      rw [← toGermRingHom_apply, map_add, map_pow, map_sum]
      simp only [map_mul, map_pow, toGermRingHom_apply]
    have hzQ_germ : zQ.toGerm =
        Germ.coeRingHom (atTop : Filter ℝ)
          (fun x : ℝ ↦ ρ (x ^ (-(1 : ℝ) / ((q * dfac : ℕ+) : ℝ)))) := by
      rw [toGerm_mkRep]
      exact Germ.coe_eq.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by simp)
    rw [hQeval, hzQ_germ]
    have hterm : ∀ i : Fin d,
        (Q.coeff i).toGerm *
            (Germ.coeRingHom (atTop : Filter ℝ)
              (fun x : ℝ ↦ ρ (x ^ (-(1 : ℝ) / ((q * dfac : ℕ+) : ℝ))))) ^ (i : ℕ) =
          Germ.coeRingHom (atTop : Filter ℝ)
            (fun x : ℝ ↦
              c i (x ^ (-(1 : ℝ) / (q : ℝ))) *
                ρ (x ^ (-(1 : ℝ) / ((q * dfac : ℕ+) : ℝ))) ^ (i : ℕ)) := by
      intro i
      rw [hc_rep i, ← map_pow (Germ.coeRingHom (atTop : Filter ℝ))]
      exact (map_mul (Germ.coeRingHom (atTop : Filter ℝ))
        (fun x : ℝ ↦ c i (x ^ (-(1 : ℝ) / (q : ℝ))))
        ((fun x : ℝ ↦ ρ (x ^ (-(1 : ℝ) / ((q * dfac : ℕ+) : ℝ)))) ^ (i : ℕ))).symm
    simp_rw [hterm]
    rw [← map_pow (Germ.coeRingHom (atTop : Filter ℝ)),
      ← map_sum (Germ.coeRingHom (atTop : Filter ℝ)),
      ← map_add (Germ.coeRingHom (atTop : Filter ℝ))]
    refine Germ.coe_eq.mpr ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_rpow_neg_inv_atTop (q * dfac)).eventually hρ_root] with x hx hroot
    have hpow : (x ^ (-(1 : ℝ) / ((q * dfac : ℕ+) : ℝ))) ^ d.factorial =
        x ^ (-(1 : ℝ) / (q : ℝ)) := rpow_neg_inv_mul_pow hx q dfac
    rw [hpow, ← Polynomial.coe_evalRingHom, map_add, map_pow, map_sum] at hroot
    simpa only [Polynomial.coe_evalRingHom, eval_X, eval_mul, eval_C, eval_pow, Sum.elim_inl,
      Pi.add_apply, Pi.pow_apply, Finset.sum_apply] using hroot
  refine ⟨s * zQ, ?_⟩
  rw [Polynomial.IsRoot] at hzQ_root ⊢
  have hev : Q.eval zQ = s⁻¹ ^ d * P.eval (s * zQ) := by
    simp [Q, eval_mul, eval_C, eval_comp, eval_X]
  rw [hev] at hzQ_root
  exact (mul_eq_zero.mp hzQ_root).resolve_left (pow_ne_zero d (inv_ne_zero hs_ne))

/-- Every odd-degree polynomial over `PuiseuxGerm` has a root in `PuiseuxGerm`. -/
private lemma exists_isRoot_of_odd_natDegree {P : PuiseuxGerm[X]} (hodd : Odd P.natDegree) :
    ∃ z : PuiseuxGerm, P.IsRoot z := by
  classical
  induction hdeg : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    subst hdeg
    have hP_ne : P ≠ 0 := by rintro rfl; simp at hodd
    let P₁ : PuiseuxGerm[X] := C P.leadingCoeff⁻¹ * P
    have hP₁_deg : P₁.natDegree = P.natDegree :=
      natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hP_ne))
    have hP₁_monic : P₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hP₁_deg, coeff_C_mul,
        ← Polynomial.leadingCoeff, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hP_ne)]
    have hP₁_root : ∀ z, P₁.IsRoot z → P.IsRoot z := fun z hz ↦ by
      rw [Polynomial.IsRoot, eval_mul, eval_C] at hz
      exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (leadingCoeff_ne_zero.mpr hP_ne))
    let G : PuiseuxGerm[X] := EuclideanDomain.gcd P₁ (derivative P₁)
    have hG_dvd_P₁ : G ∣ P₁ := EuclideanDomain.gcd_dvd_left P₁ (derivative P₁)
    have hG_dvd_dP₁ : G ∣ derivative P₁ := EuclideanDomain.gcd_dvd_right P₁ (derivative P₁)
    have hP₁_ne : P₁ ≠ 0 := hP₁_monic.ne_zero
    have hG_ne : G ≠ 0 := fun h0 ↦ hP₁_ne (zero_dvd_iff.mp (h0 ▸ hG_dvd_P₁))
    by_cases hG_deg : G.natDegree = 0
    · have hG_eq : G = C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hG_deg
      have hG0_ne : G.coeff 0 ≠ 0 := fun h0 ↦ hG_ne (by rw [hG_eq, h0, map_zero])
      have hsep : P₁.Separable := by
        refine ⟨C (G.coeff 0)⁻¹ * EuclideanDomain.gcdA P₁ (derivative P₁),
          C (G.coeff 0)⁻¹ * EuclideanDomain.gcdB P₁ (derivative P₁), ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab P₁ (derivative P₁)
        calc
          _ = C (G.coeff 0)⁻¹ * (P₁ * EuclideanDomain.gcdA P₁ (derivative P₁) +
                derivative P₁ * EuclideanDomain.gcdB P₁ (derivative P₁)) := by ring
          _ = C (G.coeff 0)⁻¹ * G := by rw [← hbez]
          _ = C (G.coeff 0)⁻¹ * C (G.coeff 0) := by rw [← hG_eq]
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hG0_ne, map_one]
      obtain ⟨z, hz⟩ := exists_isRoot_of_monic_separable_odd hP₁_monic (hP₁_deg ▸ hodd) hsep
      exact ⟨z, hP₁_root z hz⟩
    · obtain ⟨Q, hQ⟩ := hG_dvd_P₁
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hP₁_ne (by rw [hQ, h0, mul_zero])
      have hd_pos : 0 < P₁.natDegree := by rcases hodd with ⟨m, hm⟩; omega
      have hdP₁_ne : derivative P₁ ≠ 0 := by
        intro h0
        have hcoef : (derivative P₁).coeff (P₁.natDegree - 1) = 0 := by rw [h0, coeff_zero]
        rw [coeff_derivative, Nat.sub_add_cancel hd_pos] at hcoef
        rw [hP₁_monic.coeff_natDegree, one_mul, ← Nat.cast_succ, Nat.cast_eq_zero] at hcoef
        omega
      have hG_lt : G.natDegree < P₁.natDegree :=
        (natDegree_le_of_dvd hG_dvd_dP₁ hdP₁_ne).trans_lt (natDegree_derivative_lt hd_pos.ne')
      have hsum_deg : P₁.natDegree = G.natDegree + Q.natDegree := by
        rw [hQ, natDegree_mul hG_ne hQ_ne]
      have hQ_lt : Q.natDegree < P₁.natDegree := by omega
      have hodd_sum : Odd (G.natDegree + Q.natDegree) := by rw [← hsum_deg, hP₁_deg]; exact hodd
      rcases Nat.even_or_odd G.natDegree with hGe | hGo
      · have hQo : Odd Q.natDegree := by
          rcases hGe with ⟨a, ha⟩; rcases hodd_sum with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
        obtain ⟨z, hz⟩ := ih Q.natDegree (hP₁_deg ▸ hQ_lt) hQo rfl
        exact ⟨z, hP₁_root z (by rw [Polynomial.IsRoot, hQ, eval_mul, hz.eq_zero, mul_zero])⟩
      · obtain ⟨z, hz⟩ := ih G.natDegree (hP₁_deg ▸ hG_lt) hGo rfl
        exact ⟨z, hP₁_root z (by rw [Polynomial.IsRoot, hQ, eval_mul, hz.eq_zero, zero_mul])⟩

/-- `Real.PuiseuxGerm` is a real-closed field. -/
instance instIsRealClosed : IsRealClosed PuiseuxGerm :=
  IsRealClosed.of_linearOrderedField isSquare_of_nonneg exists_isRoot_of_odd_natDegree

end PuiseuxGerm

end Real
