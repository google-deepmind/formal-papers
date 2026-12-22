module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.SphereMap
public import TauCeti.Geometry.Manifold.Instances.PunctureFilling
public import TauCeti.Topology.PunctureFilling

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.Instances.Comap
import TauCeti.RingTheory.RootsOfUnity.PowFiber
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# Compact Superelliptic Riemann Surfaces via Puncture Filling

For integers `m, N > 0` and pairwise distinct `a : Fin N → ℂ`, this module constructs the compact
Riemann surface `RiemannSurface.SuperellipticSurface` associated to `w ^ m = ∏ i, (ζ - a i)`.

Over `RiemannSurface.superellipticBase a = ℂ \ Set.range a`, `RiemannSurface.affineSuperelliptic`
projects via `RiemannSurface.affineSuperellipticProj` as an `m`-sheeted covering map, inducing
`RiemannSurface.affineSuperellipticChartedSpace`. Compactification via `TauCeti.PunctureFilling`
along `N + Nat.gcd m N` punctured-disc embeddings yields a compact, connected, Hausdorff,
second-countable complex `1`-manifold with meromorphic coordinates `RiemannSurface.zeta` and
`RiemannSurface.wFun`, the degree-`m` finite holomorphic map `RiemannSurface.zetaSphereMap`, and
`m`-element unbranched fibers.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981, §8.
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMS Student Texts 79, Cambridge University Press, 2012, §1.2.7.
* Anwar Al Ghabra, Benjamin Piché, Vasilisa Shramchenko, *Triangular isomonodromic solutions to
  a Fuchsian system from superelliptic curves*, arXiv:2507.10692 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace RiemannSurface

open Complex Filter Function IsManifold Metric Polynomial Set Topology
open scoped ContDiff Manifold

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-! ### Affine unbranched superelliptic cover -/

section Affine

variable {m N : ℕ} {a : Fin N → ℂ}

/-- The unbranched base `ℂ \ Set.range a` of the superelliptic curve. -/
def superellipticBase (a : Fin N → ℂ) : Set ℂ := (Set.range a)ᶜ

theorem superellipticBase_def (a : Fin N → ℂ) : superellipticBase a = (Set.range a)ᶜ := by rfl

@[simp] theorem mem_superellipticBase {z : ℂ} : z ∈ superellipticBase a ↔ z ∉ Set.range a := Iff.rfl

theorem isOpen_superellipticBase : IsOpen (superellipticBase a) :=
  (Set.finite_range a).isClosed.isOpen_compl

theorem prod_sub_ne_zero_of_mem_superellipticBase {z : ℂ} (hz : z ∈ superellipticBase a) :
    ∏ i : Fin N, (z - a i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ hiz ↦ hz ⟨i, (sub_eq_zero.1 hiz).symm⟩

theorem isPathConnected_superellipticBase : IsPathConnected (superellipticBase a) :=
  (Set.finite_range a).countable.isPathConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])

/-- The affine unbranched curve `{ (ζ, w) | w ^ m = ∏ i, (ζ - a i) }` over `superellipticBase a`.
-/
def affineSuperelliptic (m : ℕ) (a : Fin N → ℂ) : Set (superellipticBase a × ℂ) :=
  {q | q.2 ^ m = ∏ i : Fin N, ((q.1 : ℂ) - a i)}

theorem affineSuperelliptic_def (m : ℕ) (a : Fin N → ℂ) :
    affineSuperelliptic m a = {q | q.2 ^ m = ∏ i : Fin N, ((q.1 : ℂ) - a i)} := by rfl

@[simp] theorem mem_affineSuperelliptic {q : superellipticBase a × ℂ} :
    q ∈ affineSuperelliptic m a ↔ q.2 ^ m = ∏ i : Fin N, ((q.1 : ℂ) - a i) := Iff.rfl

/-- The coordinate projection `(ζ, w) ↦ ζ` from `affineSuperelliptic m a` to
`superellipticBase a`. -/
def affineSuperellipticProj : affineSuperelliptic m a → superellipticBase a := fun q ↦ q.val.1

theorem affineSuperellipticProj_def (q : affineSuperelliptic m a) :
    affineSuperellipticProj q = q.val.1 := by rfl

@[simp] theorem affineSuperellipticProj_apply (q : affineSuperelliptic m a) :
    affineSuperellipticProj q = q.val.1 := by rfl

/-- Along `affineSuperelliptic m a` (`0 < m`), the `w`-coordinate does not vanish. -/
theorem snd_ne_zero_of_mem_affineSuperelliptic (hm : 0 < m) {q : superellipticBase a × ℂ}
    (hq : q ∈ affineSuperelliptic m a) : q.2 ≠ 0 := fun h ↦ by
  have hp := mem_affineSuperelliptic.1 hq; rw [h, zero_pow hm.ne'] at hp
  exact prod_sub_ne_zero_of_mem_superellipticBase q.1.property hp.symm

/-- **The affine superelliptic curve is a covering space of `ℂ \ Set.range a`.** -/
theorem isCoveringMap_affineSuperellipticProj (hm : 0 < m) :
    IsCoveringMap (affineSuperellipticProj (m := m) (a := a)) := by
  have hF := TauCeti.Polynomial.isCoveringMap_fst_isRoot (B := superellipticBase a) (𝕜 := ℂ)
    (d := m) (F := fun z ↦ X ^ m - C (∏ i : Fin N, ((z : ℂ) - a i)))
    (fun i _ ↦ by
      simp only [coeff_sub, coeff_X_pow, coeff_C]
      exact continuous_const.sub (.if_const _ (by fun_prop) continuous_const))
    (fun _ ↦ natDegree_X_pow_sub_C _) (fun z ↦ separable_X_pow_sub_C _
      (Nat.cast_ne_zero.2 hm.ne') (prod_sub_ne_zero_of_mem_superellipticBase z.property))
  exact hF.comp_homeomorph ((Homeomorph.refl _).subtype fun q ↦ by
    simp only [Homeomorph.refl_apply, mem_affineSuperelliptic, IsRoot.def, eval_sub, eval_X_pow,
      eval_C, sub_eq_zero]; rfl)

private def affineProjToComplex : affineSuperelliptic m a → ℂ :=
  fun q ↦ (affineSuperellipticProj q : ℂ)

private lemma isLocalHomeomorph_affineProjToComplex (hm : 0 < m) :
    IsLocalHomeomorph (affineProjToComplex (m := m) (a := a)) :=
  isOpen_superellipticBase.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    (isCoveringMap_affineSuperellipticProj hm).isLocalHomeomorph

/-- Complex 1-manifold charted-space structure on `affineSuperelliptic m a`. -/
@[instance_reducible]
def affineSuperellipticChartedSpace (hm : 0 < m) : ChartedSpace ℂ (affineSuperelliptic m a) :=
  (isLocalHomeomorph_affineProjToComplex hm).chartedSpaceComap (H := ℂ)

/-- The affine unbranched superelliptic curve is a complex 1-manifold under the pulled-back atlas.
-/
theorem isManifold_affineSuperelliptic (hm : 0 < m) {n : ℕ∞ω} :
    let _ := affineSuperellipticChartedSpace (a := a) hm
    IsManifold 𝓘(ℂ) n (affineSuperelliptic m a) := by
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact ((isLocalHomeomorph_affineProjToComplex hm).isManifold_chartedSpaceComap).of_le le_top

theorem chartAt_affineSuperelliptic_apply (hm : 0 < m) (q q' : affineSuperelliptic m a) :
    let _ := affineSuperellipticChartedSpace (a := a) hm
    chartAt ℂ q q' = (q'.val.1 : ℂ) := by
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact ((isLocalHomeomorph_affineProjToComplex hm).chartAt_chartedSpaceComap_apply q q').trans rfl

end Affine

/-! ### Separating radii and branch coefficients -/

section Radii

variable {m N : ℕ} {a : Fin N → ℂ}

private lemma exists_finiteRadius (ha : Function.Injective a) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ i j : Fin N, i ≠ j → 2 * r < ‖a i - a j‖ := by
  let S := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2
  by_cases hS : S.Nonempty
  · refine ⟨min 1 (S.inf' hS (fun p ↦ ‖a p.1 - a p.2‖) / 3),
      lt_min one_pos (div_pos ((Finset.lt_inf'_iff _).2 fun p hp ↦
        norm_sub_pos_iff.2 (ha.ne (Finset.mem_filter.1 hp).2)) (by norm_num)),
      min_le_left _ _, fun i j hij ↦ ?_⟩
    have hle := Finset.inf'_le (s := S) (fun p ↦ ‖a p.1 - a p.2‖)
      (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩)
    have hpos : 0 < ‖a i - a j‖ := norm_sub_pos_iff.2 (ha.ne hij)
    linarith [min_le_right 1 (S.inf' hS (fun p ↦ ‖a p.1 - a p.2‖) / 3)]
  · exact ⟨1, one_pos, le_rfl, fun i j hij ↦
      absurd ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩ hS⟩

/-- Explicit positive radius `r ≤ 1` separating branch discs (`2 * r < ‖a i - a j‖`). -/
def finiteRadius (ha : Function.Injective a) : ℝ := (exists_finiteRadius ha).choose

theorem finiteRadius_pos (ha : Function.Injective a) : 0 < finiteRadius ha :=
  (exists_finiteRadius ha).choose_spec.1

theorem finiteRadius_le_one (ha : Function.Injective a) : finiteRadius ha ≤ 1 :=
  (exists_finiteRadius ha).choose_spec.2.1

theorem two_mul_finiteRadius_lt (ha : Function.Injective a) {i j : Fin N} (hij : i ≠ j) :
    2 * finiteRadius ha < ‖a i - a j‖ := (exists_finiteRadius ha).choose_spec.2.2 i j hij

/-- Explicit bounding radius `R > 1` strictly enclosing every branch point (`‖a i‖ + 2 < R`). -/
def inftyRadius (a : Fin N → ℂ) : ℝ := 3 + ∑ i : Fin N, ‖a i‖

theorem inftyRadius_def (a : Fin N → ℂ) : inftyRadius a = 3 + ∑ i : Fin N, ‖a i‖ := by rfl

theorem one_lt_inftyRadius (a : Fin N → ℂ) : 1 < inftyRadius a := by
  rw [inftyRadius_def]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (a i)]

theorem inftyRadius_pos (a : Fin N → ℂ) : 0 < inftyRadius a :=
  zero_lt_one.trans (one_lt_inftyRadius a)

theorem norm_add_two_lt_inftyRadius (a : Fin N → ℂ) (i : Fin N) : ‖a i‖ + 2 < inftyRadius a := by
  rw [inftyRadius_def]
  linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) (Finset.mem_univ i)]

theorem norm_div_inftyRadius_lt_one (a : Fin N → ℂ) (i : Fin N) : ‖a i‖ / inftyRadius a < 1 :=
  (div_lt_one (inftyRadius_pos a)).2 (by linarith [norm_add_two_lt_inftyRadius a i])

theorem finiteRadius_lt_norm_sub_of_inftyRadius_lt (ha : Function.Injective a) {ζ : ℂ}
    (hζ : inftyRadius a < ‖ζ‖) (i : Fin N) : finiteRadius ha < ‖ζ - a i‖ := by
  linarith [norm_sub_norm_le ζ (a i), norm_add_two_lt_inftyRadius a i, finiteRadius_le_one ha]

/-- Fixed `m`-th root `c_k` satisfying `c_k ^ m = finiteRadius ha * ∏_{h ≠ k} (a k - a h)`. -/
def finiteBranchCoeff (hm : 0 < m) (ha : Function.Injective a) (k : Fin N) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq
    ((finiteRadius ha : ℂ) * ∏ h ∈ Finset.univ.erase k, (a k - a h)) hm).choose

theorem finiteBranchCoeff_pow_m (hm : 0 < m) (ha : Function.Injective a) (k : Fin N) :
    finiteBranchCoeff hm ha k ^ m =
      (finiteRadius ha : ℂ) * ∏ h ∈ Finset.univ.erase k, (a k - a h) :=
  (IsAlgClosed.exists_pow_nat_eq _ hm).choose_spec

theorem finiteBranchCoeff_ne_zero (hm : 0 < m) (ha : Function.Injective a) (k : Fin N) :
    finiteBranchCoeff hm ha k ≠ 0 := fun h ↦ by
  have hp := finiteBranchCoeff_pow_m hm ha k
  rw [h, zero_pow hm.ne', eq_comm, mul_eq_zero, ofReal_eq_zero, Finset.prod_eq_zero_iff] at hp
  exact hp.elim (finiteRadius_pos ha).ne' fun ⟨j, hj, hs⟩ ↦
    ha.ne (Finset.ne_of_mem_erase hj).symm (sub_eq_zero.1 hs)

end Radii

/-! ### Explicit puncture maps around finite branch points and infinity -/

section PunctureMaps

variable {m N : ℕ} {a : Fin N → ℂ}

private lemma exp_inv_nat_mul_log_pow (hm : 0 < m) {u : ℂ} (hu : u ∈ slitPlane) :
    Complex.exp ((1 / (m : ℂ)) * Complex.log u) ^ m = u := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [← exp_natCast_mul, show (m : ℂ) * ((1 / (m : ℂ)) * Complex.log u) = Complex.log u by
    field_simp, Complex.exp_log (slitPlane_ne_zero hu)]

private lemma analyticAt_exp_inv_nat_mul_log {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (hslit : g z ∈ slitPlane) :
    AnalyticAt ℂ (fun w ↦ Complex.exp ((1 / (m : ℂ)) * Complex.log (g w))) z :=
  AnalyticAt.cexp' (analyticAt_const.mul (hg.clog hslit))

private lemma exp_two_pi_I_div_pow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n) ^ n = 1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [← exp_natCast_mul, show (n : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / n) =
    (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp, Complex.exp_nat_mul_two_pi_mul_I]

private lemma norm_exp_two_pi_I_div (k n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n)‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (k : ℂ) / n =
    ((2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma finiteSlit_mem (hm : 0 < m) (ha : Function.Injective a) {k h : Fin N}
    (hk : h ≠ k) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    1 + (finiteRadius ha : ℂ) * ξ ^ m / (a k - a h) ∈ slitPlane := by
  refine TauCeti.one_add_div_mem_slitPlane ?_
  have hsep := two_mul_finiteRadius_lt ha hk.symm
  have hpow : ‖ξ‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg ξ) hξ hm.ne'
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (finiteRadius_pos ha).le, norm_pow]
  nlinarith [finiteRadius_pos ha]

private lemma finiteBase_mem (hm : 0 < m) (ha : Function.Injective a) (k : Fin N)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ‖ξ‖ < 1) :
    a k + (finiteRadius ha : ℂ) * ξ ^ m ∈ superellipticBase a := by
  rintro ⟨j, hj⟩
  rcases eq_or_ne j k with rfl | hjk
  · have h0 : (finiteRadius ha : ℂ) * ξ ^ m = 0 := by linear_combination -hj
    rcases mul_eq_zero.1 h0 with hr | hp
    · exact (finiteRadius_pos ha).ne' (ofReal_eq_zero.1 hr)
    · exact pow_ne_zero m hξ0 hp
  · have hnorm : ‖a j - a k‖ = finiteRadius ha * ‖ξ‖ ^ m := by
      rw [show a j - a k = (finiteRadius ha : ℂ) * ξ ^ m by linear_combination hj, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (finiteRadius_pos ha).le, norm_pow]
    nlinarith [two_mul_finiteRadius_lt ha hjk, finiteRadius_pos ha,
      pow_lt_one₀ (norm_nonneg ξ) hξ1 hm.ne']

private def finiteW (hm : 0 < m) (ha : Function.Injective a) (k : Fin N) (ξ : ℂ) : ℂ :=
  ξ * finiteBranchCoeff hm ha k * ∏ h ∈ Finset.univ.erase k,
    Complex.exp ((1 / (m : ℂ)) * Complex.log (1 + (finiteRadius ha : ℂ) * ξ ^ m / (a k - a h)))

private lemma finiteW_pow_m (hm : 0 < m) (ha : Function.Injective a) (k : Fin N) {ξ : ℂ}
    (hξ1 : ‖ξ‖ < 1) :
    finiteW hm ha k ξ ^ m = ∏ i : Fin N, (a k + (finiteRadius ha : ℂ) * ξ ^ m - a i) := by
  let ζ := a k + (finiteRadius ha : ℂ) * ξ ^ m
  have hterm : ∀ h ∈ Finset.univ.erase k, Complex.exp ((1 / (m : ℂ)) *
      Complex.log (1 + (finiteRadius ha : ℂ) * ξ ^ m / (a k - a h))) ^ m =
      (ζ - a h) / (a k - a h) := fun h hh ↦ by
    have hne : a k - a h ≠ 0 := sub_ne_zero.2 (ha.ne (Finset.ne_of_mem_erase hh).symm)
    rw [exp_inv_nat_mul_log_pow hm (finiteSlit_mem hm ha (Finset.ne_of_mem_erase hh) hξ1)]
    dsimp only [ζ]; field_simp; ring
  have hprod : (∏ h ∈ Finset.univ.erase k, (a k - a h)) *
      ∏ h ∈ Finset.univ.erase k, ((ζ - a h) / (a k - a h)) =
      ∏ h ∈ Finset.univ.erase k, (ζ - a h) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h hh ↦
      mul_div_cancel₀ _ (sub_ne_zero.2 (ha.ne (Finset.ne_of_mem_erase hh).symm))
  calc finiteW hm ha k ξ ^ m
      = ξ ^ m * ((finiteRadius ha : ℂ) * ∏ h ∈ Finset.univ.erase k, (a k - a h)) *
          ∏ h ∈ Finset.univ.erase k, ((ζ - a h) / (a k - a h)) := by
          rw [finiteW, mul_pow, mul_pow, finiteBranchCoeff_pow_m hm ha k, ← Finset.prod_pow,
            Finset.prod_congr rfl hterm]
    _ = ((finiteRadius ha : ℂ) * ξ ^ m) * ∏ h ∈ Finset.univ.erase k, (ζ - a h) := by
          rw [mul_assoc (ξ ^ m), mul_assoc _ (∏ h ∈ _, _), hprod]; ring
    _ = ∏ i : Fin N, (ζ - a i) := by
          rw [show (finiteRadius ha : ℂ) * ξ ^ m = ζ - a k by dsimp only [ζ]; ring]
          exact Finset.mul_prod_erase Finset.univ (fun i ↦ ζ - a i) (Finset.mem_univ k)

private lemma analyticOnNhd_finiteW (hm : 0 < m) (ha : Function.Injective a) (k : Fin N) :
    AnalyticOnNhd ℂ (finiteW hm ha k) (ball (0 : ℂ) 1) := fun _ hξ ↦
  (analyticAt_id.mul analyticAt_const).mul (Finset.analyticAt_fun_prod _ fun _ hh ↦
    analyticAt_exp_inv_nat_mul_log
      (analyticAt_const.add ((analyticAt_const.mul (analyticAt_id.pow m)).mul analyticAt_const))
      (finiteSlit_mem hm ha (Finset.ne_of_mem_erase hh) (mem_ball_zero_iff.1 hξ)))

private def finitePunctureMap (hm : 0 < m) (ha : Function.Injective a) (k : Fin N) (ξ : 𝔻*) :
    affineSuperelliptic m a :=
  ⟨(⟨a k + (finiteRadius ha : ℂ) * (ξ : ℂ) ^ m,
      finiteBase_mem hm ha k ξ.property.2 (mem_ball_zero_iff.1 ξ.property.1)⟩, finiteW hm ha k ξ),
    finiteW_pow_m hm ha k (mem_ball_zero_iff.1 ξ.property.1)⟩

private lemma finitePunctureMap_injective (hm : 0 < m) (ha : Function.Injective a) (k : Fin N) :
    Function.Injective (finitePunctureMap hm ha k) := fun ξ₁ ξ₂ h ↦ by
  have hz := congrArg (fun q : affineSuperelliptic m a ↦ (q.val.1 : ℂ)) h
  have hpow : (ξ₁ : ℂ) ^ m = (ξ₂ : ℂ) ^ m :=
    mul_left_cancel₀ (ofReal_ne_zero.2 (finiteRadius_pos ha).ne') (add_left_cancel hz)
  have hw := congrArg (fun q : affineSuperelliptic m a ↦ q.val.2) h
  simp only [finitePunctureMap, finiteW, hpow] at hw
  exact Subtype.ext (mul_right_cancel₀ (finiteBranchCoeff_ne_zero hm ha k)
    (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ ↦ Complex.exp_ne_zero _) hw))

private lemma m₁_pos (hm : 0 < m) (N : ℕ) : 0 < m / Nat.gcd m N :=
  Nat.div_pos (Nat.gcd_le_left N hm) (Nat.gcd_pos_of_pos_left N hm)

private lemma m_mul_N₁_eq (m N : ℕ) : m * (N / Nat.gcd m N) = (m / Nat.gcd m N) * N := by
  calc m * (N / Nat.gcd m N)
      = (Nat.gcd m N * (m / Nat.gcd m N)) * (N / Nat.gcd m N) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m N)]
    _ = (m / Nat.gcd m N) * (Nat.gcd m N * (N / Nat.gcd m N)) := by ring
    _ = (m / Nat.gcd m N) * N := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m N)]

private lemma inftySlit_mem (m : ℕ) (a : Fin N → ℂ) (h : Fin N) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    1 - a h / (inftyRadius a : ℂ) * ξ ^ (m / Nat.gcd m N) ∈ slitPlane := by
  rw [sub_eq_add_neg]; refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_neg, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (inftyRadius_pos a).le, norm_pow]
  have h1 := norm_div_inftyRadius_lt_one a h
  have h2 : ‖ξ‖ ^ (m / Nat.gcd m N) ≤ 1 := pow_le_one₀ (norm_nonneg ξ) hξ.le
  nlinarith [div_nonneg (norm_nonneg (a h)) (inftyRadius_pos a).le]

private lemma inftyBase_mem (hm : 0 < m) (a : Fin N → ℂ) {ξ : ℂ} (hξ0 : ξ ≠ 0)
    (hξ1 : ‖ξ‖ < 1) : (inftyRadius a : ℂ) / ξ ^ (m / Nat.gcd m N) ∈ superellipticBase a := by
  rintro ⟨i, hi⟩
  have hpow_pos : 0 < ‖ξ‖ ^ (m / Nat.gcd m N) := pow_pos (norm_pos_iff.2 hξ0) _
  have hpow_lt : ‖ξ‖ ^ (m / Nat.gcd m N) < 1 := pow_lt_one₀ (norm_nonneg ξ) hξ1 (m₁_pos hm N).ne'
  have hlt : inftyRadius a < ‖a i‖ := by
    rw [hi, norm_div, Complex.norm_real, Real.norm_of_nonneg (inftyRadius_pos a).le, norm_pow,
      lt_div_iff₀ hpow_pos]
    exact mul_lt_of_lt_one_right (inftyRadius_pos a) hpow_lt
  linarith [norm_add_two_lt_inftyRadius a i]

private def inftyHolFactor (m N : ℕ) (a : Fin N → ℂ) (α : Fin (Nat.gcd m N)) (ξ : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / m) *
    Complex.exp ((N : ℂ) / m * Complex.log (inftyRadius a : ℂ)) *
    ∏ h : Fin N, Complex.exp ((1 / (m : ℂ)) *
      Complex.log (1 - a h / (inftyRadius a : ℂ) * ξ ^ (m / Nat.gcd m N)))

private def inftyW (m N : ℕ) (a : Fin N → ℂ) (α : Fin (Nat.gcd m N)) (ξ : ℂ) : ℂ :=
  ξ ^ (-(↑(N / Nat.gcd m N) : ℤ)) * inftyHolFactor m N a α ξ

private lemma inftyW_eq (m N : ℕ) (a : Fin N → ℂ) (α : Fin (Nat.gcd m N)) (ξ : ℂ) :
    inftyW m N a α ξ = Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / m) *
      Complex.exp ((N : ℂ) / m * Complex.log (inftyRadius a : ℂ)) *
      ξ ^ (-(↑(N / Nat.gcd m N) : ℤ)) * ∏ h : Fin N, Complex.exp ((1 / (m : ℂ)) *
        Complex.log (1 - a h / (inftyRadius a : ℂ) * ξ ^ (m / Nat.gcd m N))) := by
  simp only [inftyW, inftyHolFactor]; ring

private lemma inftyW_pow_m (hm : 0 < m) (a : Fin N → ℂ) (α : Fin (Nat.gcd m N)) {ξ : ℂ}
    (hξ0 : ξ ≠ 0) (hξ1 : ‖ξ‖ < 1) :
    inftyW m N a α ξ ^ m = ∏ h : Fin N, ((inftyRadius a : ℂ) / ξ ^ (m / Nat.gcd m N) - a h) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hRm : Complex.exp ((N : ℂ) / m * Complex.log (inftyRadius a : ℂ)) ^ m =
      (inftyRadius a : ℂ) ^ N := by
    rw [← exp_natCast_mul, show (m : ℂ) * ((N : ℂ) / m * Complex.log (inftyRadius a : ℂ)) =
      (N : ℂ) * Complex.log (inftyRadius a : ℂ) by field_simp, exp_natCast_mul,
      Complex.exp_log (ofReal_ne_zero.2 (inftyRadius_pos a).ne')]
  have hξm : (ξ ^ (-(↑(N / Nat.gcd m N) : ℤ))) ^ m = (ξ ^ (m / Nat.gcd m N))⁻¹ ^ N := by
    rw [← zpow_natCast, ← zpow_mul, neg_mul, ← Nat.cast_mul, mul_comm (N / Nat.gcd m N),
      m_mul_N₁_eq, zpow_neg, zpow_natCast, pow_mul, inv_pow]
  have hprodm : (∏ h : Fin N, Complex.exp ((1 / (m : ℂ)) *
      Complex.log (1 - a h / (inftyRadius a : ℂ) * ξ ^ (m / Nat.gcd m N)))) ^ m =
      ∏ h : Fin N, (1 - a h / (inftyRadius a : ℂ) * ξ ^ (m / Nat.gcd m N)) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun h _ ↦ exp_inv_nat_mul_log_pow hm (inftySlit_mem m a h hξ1)
  have hR0 : (inftyRadius a : ℂ) ≠ 0 := ofReal_ne_zero.2 (inftyRadius_pos a).ne'
  have hξp0 : ξ ^ (m / Nat.gcd m N) ≠ 0 := pow_ne_zero _ hξ0
  rw [inftyW_eq, mul_pow, mul_pow, mul_pow, exp_two_pi_I_div_pow hm _, one_mul, hRm, hξm, hprodm,
    mul_assoc, show (inftyRadius a : ℂ) ^ N * ((ξ ^ (m / Nat.gcd m N))⁻¹ ^ N *
      ∏ h : Fin N, (1 - a h / (inftyRadius a : ℂ) * ξ ^ (m / Nat.gcd m N))) =
      ((∏ _h : Fin N, ((inftyRadius a : ℂ) / ξ ^ (m / Nat.gcd m N))) *
      ∏ h : Fin N, (1 - a h / (inftyRadius a : ℂ) * ξ ^ (m / Nat.gcd m N))) by
        rw [Finset.prod_const, Finset.card_fin, div_eq_mul_inv, mul_pow, mul_assoc],
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun h _ ↦ by field_simp

private lemma analyticOnNhd_inftyHolFactor (a : Fin N → ℂ) (α : Fin (Nat.gcd m N)) :
    AnalyticOnNhd ℂ (inftyHolFactor m N a α) (ball (0 : ℂ) 1) := fun _ hξ ↦
  (analyticAt_const.mul analyticAt_const).mul (Finset.analyticAt_fun_prod _ fun h _ ↦
    analyticAt_exp_inv_nat_mul_log
      (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow _)))
      (inftySlit_mem m a h (mem_ball_zero_iff.1 hξ)))

private def inftyPunctureMap (hm : 0 < m) (a : Fin N → ℂ) (α : Fin (Nat.gcd m N)) (ξ : 𝔻*) :
    affineSuperelliptic m a :=
  ⟨(⟨(inftyRadius a : ℂ) / (ξ : ℂ) ^ (m / Nat.gcd m N),
      inftyBase_mem hm a ξ.property.2 (mem_ball_zero_iff.1 ξ.property.1)⟩, inftyW m N a α ξ),
    inftyW_pow_m hm a α ξ.property.2 (mem_ball_zero_iff.1 ξ.property.1)⟩

private lemma inftyPunctureMap_eq_imp (hm : 0 < m) {α₁ α₂ : Fin (Nat.gcd m N)} {ξ₁ ξ₂ : 𝔻*}
    (h : inftyPunctureMap hm a α₁ ξ₁ = inftyPunctureMap hm a α₂ ξ₂) : α₁ = α₂ ∧ ξ₁ = ξ₂ := by
  let s := Nat.gcd m N; let m₁ := m / s; let N₁ := N / s
  have hspos : 0 < s := Nat.gcd_pos_of_pos_left N hm
  have hm₁pos : 0 < m₁ := m₁_pos hm N
  have hR0 : (inftyRadius a : ℂ) ≠ 0 := ofReal_ne_zero.2 (inftyRadius_pos a).ne'
  have hpow : (ξ₁ : ℂ) ^ m₁ = (ξ₂ : ℂ) ^ m₁ := by
    simpa [inftyPunctureMap, div_div_cancel₀ hR0] using
      congrArg (fun z ↦ (inftyRadius a : ℂ) / z)
        (congrArg (fun q : affineSuperelliptic m a ↦ (q.val.1 : ℂ)) h)
  let u : ℂˣ := Units.mk0 ((ξ₂ : ℂ) / ξ₁) (div_ne_zero ξ₂.property.2 ξ₁.property.2)
  have : NeZero m₁ := ⟨hm₁pos.ne'⟩
  obtain ⟨k, hkm₁, hk⟩ := (Complex.mem_rootsOfUnity m₁ u).1 (by
    rw [mem_rootsOfUnity', Units.val_mk0, div_pow, hpow, div_self (pow_ne_zero _ ξ₂.property.2)])
  let ζ₀ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / m₁)
  have hξ₂ : (ξ₂ : ℂ) = ζ₀ * (ξ₁ : ℂ) := by
    rw [show ζ₀ = (u : ℂ) by dsimp only [ζ₀]; rw [← hk, mul_div_assoc]]
    exact (div_mul_cancel₀ (ξ₂ : ℂ) ξ₁.property.2).symm
  have hw := congrArg (fun q : affineSuperelliptic m a ↦ q.val.2) h
  dsimp only [inftyPunctureMap] at hw
  rw [inftyW_eq, inftyW_eq, ← hpow, hξ₂, mul_zpow] at hw
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hm₁0 : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm₁pos.ne'
  have hgcd : (s : ℂ) * (m₁ : ℂ) = m := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m N)
  have hp : Complex.exp ((N : ℂ) / m * Complex.log (inftyRadius a : ℂ)) * (ξ₁ : ℂ) ^ (-(N₁ : ℤ)) *
      ∏ h : Fin N, Complex.exp ((1 / (m : ℂ)) *
        Complex.log (1 - a h / (inftyRadius a : ℂ) * (ξ₁ : ℂ) ^ m₁)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ ξ₁.property.2))
      (Finset.prod_ne_zero_iff.2 fun _ _ ↦ Complex.exp_ne_zero _)
  have hcancel : Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ) / m) =
      Complex.exp (2 * Real.pi * Complex.I * (α₂ : ℂ) / m) * ζ₀ ^ (-(N₁ : ℤ)) :=
    mul_right_cancel₀ hp (by dsimp only [s, m₁, N₁] at *; linear_combination hw)
  have hw2 : Complex.exp (2 * Real.pi * Complex.I * ((α₁ : ℤ) + (k : ℤ) * s * N₁ : ℤ) / m) =
      Complex.exp (2 * Real.pi * Complex.I * (α₂ : ℂ) / m) := by
    have hL : Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ) / m) * ζ₀ ^ N₁ =
        Complex.exp (2 * Real.pi * Complex.I * ((α₁ : ℤ) + (k : ℤ) * s * N₁ : ℤ) / m) := by
      dsimp only [ζ₀]; rw [← exp_natCast_mul, ← Complex.exp_add]
      congr 1; push_cast; field_simp; rw [← hgcd]; ring
    rw [← hL, hcancel, mul_assoc, ← zpow_natCast, ← zpow_add₀ (Complex.exp_ne_zero _),
      neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw2
  have hpi : (2 : ℂ) * Real.pi * Complex.I / m ≠ 0 := by simp [hm0]
  have hqZ : (α₁ : ℤ) + (k : ℤ) * s * N₁ = α₂ + q * m := Int.cast_injective (α := ℂ) <| by
    refine mul_left_cancel₀ hpi ?_
    calc (2 * Real.pi * Complex.I / m) * (((α₁ : ℤ) + (k : ℤ) * s * N₁ : ℤ) : ℂ)
        = 2 * Real.pi * Complex.I * ((α₁ : ℤ) + (k : ℤ) * s * N₁ : ℤ) / m := by push_cast; ring
      _ = 2 * Real.pi * Complex.I * (α₂ : ℂ) / m + q * (2 * Real.pi * Complex.I) := hq
      _ = (2 * Real.pi * Complex.I / m) * (((α₂ : ℤ) + q * m : ℤ) : ℂ) := by
          push_cast; field_simp
  have hmZ : (m : ℤ) = (s : ℤ) * (m₁ : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left m N)).symm
  have hαeq : α₁ = α₂ := by
    obtain ⟨t, ht⟩ : (s : ℤ) ∣ (α₁ : ℤ) - α₂ := ⟨q * m₁ - k * N₁, by
      rw [hmZ] at hqZ; linear_combination hqZ⟩
    have h1 : -(s : ℤ) < (s : ℤ) * t := by dsimp only [s] at *; omega
    have h2 : (s : ℤ) * t < (s : ℤ) := by dsimp only [s] at *; omega
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero, sub_eq_zero] at ht; exact Fin.ext (Int.ofNat.inj ht)
  have hk_mul : (k : ℤ) * N₁ = q * m₁ := mul_left_cancel₀ (Int.natCast_ne_zero.2 hspos.ne') <| by
    rw [hmZ, hαeq] at hqZ; linear_combination hqZ
  have hdvd : m₁ ∣ k * N₁ := Int.natCast_dvd_natCast.1 ⟨q, by push_cast; rw [hk_mul, mul_comm]⟩
  have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_lt
    ((Nat.coprime_div_gcd_div_gcd hspos).dvd_of_dvd_mul_right hdvd) hkm₁
  exact ⟨hαeq, Subtype.ext (by simp [hξ₂, ζ₀, hk0])⟩

/-- The explicit family of `N + Nat.gcd m N` punctured-disc embeddings into
`affineSuperelliptic m a`: `Sum.inl k` around `a k` and `Sum.inr α` over `∞`. -/
def superellipticPunctureMap (hm : 0 < m) (_hN : 0 < N) (ha : Function.Injective a) :
    Fin N ⊕ Fin (Nat.gcd m N) → 𝔻* → affineSuperelliptic m a
  | Sum.inl k => finitePunctureMap hm ha k
  | Sum.inr α => inftyPunctureMap hm a α

private lemma continuous_superellipticPunctureMap (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (i : Fin N ⊕ Fin (Nat.gcd m N)) :
    Continuous (superellipticPunctureMap hm hN ha i) := by
  rcases i with k | α
  · exact ((continuous_const.add (continuous_const.mul (continuous_subtypeVal.pow m))).subtype_mk
      _).prodMk ((analyticOnNhd_finiteW hm ha k).continuousOn.comp_continuous
        continuous_subtypeVal fun ξ ↦ ξ.property.1) |>.subtype_mk _
  · exact ((continuous_const.div (continuous_subtypeVal.pow _)
      fun ξ ↦ pow_ne_zero _ ξ.property.2).subtype_mk _).prodMk
      ((continuous_iff_continuousAt.2 fun ξ ↦
        (continuousAt_id.zpow₀ _ (Or.inl ξ.property.2)).comp continuous_subtypeVal.continuousAt).mul
        ((analyticOnNhd_inftyHolFactor a α).continuousOn.comp_continuous
          continuous_subtypeVal fun ξ ↦ ξ.property.1)) |>.subtype_mk _

private lemma isLocalHomeomorph_comp_puncturedDisc {g : ℂ → ℂ}
    (hg : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ∃ g' : ℂ, HasStrictDerivAt g g' z ∧ g' ≠ 0) :
    IsLocalHomeomorph (fun w : 𝔻* ↦ g w) := by
  have hgo : IsLocalHomeomorphOn g (ball (0 : ℂ) 1 \ {0}) := fun z hz ↦ by
    obtain ⟨g', hd, hne⟩ := hg z hz; let hd' := hd.hasStrictFDerivAt_equiv hne
    exact ⟨hd'.toOpenPartialHomeomorph g, hd'.mem_toOpenPartialHomeomorph_source,
      hd'.toOpenPartialHomeomorph_coe.symm⟩
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
    (hgo.comp ((isOpen_ball.sdiff isClosed_singleton).isOpenEmbedding_subtypeVal.isLocalHomeomorph
      |>.isLocalHomeomorphOn) fun w _ ↦ w.property)

/-- Each puncture map `superellipticPunctureMap hm hN ha i` is an open embedding. -/
theorem isOpenEmbedding_superellipticPunctureMap (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (i : Fin N ⊕ Fin (Nat.gcd m N)) :
    IsOpenEmbedding (superellipticPunctureMap hm hN ha i) := by
  have hinj : Function.Injective (superellipticPunctureMap hm hN ha i) := by
    rcases i with k | α
    · exact finitePunctureMap_injective hm ha k
    · exact fun _ _ h ↦ (inftyPunctureMap_eq_imp hm h).2
  have hcomp : IsLocalHomeomorph (affineProjToComplex ∘ superellipticPunctureMap hm hN ha i) := by
    rcases i with k | α
    · exact isLocalHomeomorph_comp_puncturedDisc fun z hz ↦
        ⟨(finiteRadius ha : ℂ) * ((m : ℂ) * z ^ (m - 1)),
          ((hasStrictDerivAt_pow m z).const_mul (finiteRadius ha : ℂ)).const_add (a k),
          mul_ne_zero (ofReal_ne_zero.2 (finiteRadius_pos ha).ne')
            (mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (pow_ne_zero _ hz.2))⟩
    · let m₁ := m / Nat.gcd m N; have hm₁ := m₁_pos hm N
      have hfun : (affineProjToComplex ∘ superellipticPunctureMap hm hN ha (Sum.inr α)) =
          fun w : 𝔻* ↦ (inftyRadius a : ℂ) * (w : ℂ) ^ (-(m₁ : ℤ)) := by
        ext w; dsimp only [Function.comp_apply, affineProjToComplex, superellipticPunctureMap,
          inftyPunctureMap, affineSuperellipticProj, m₁]
        rw [div_eq_mul_inv, zpow_neg, zpow_natCast]
      rw [hfun]
      exact isLocalHomeomorph_comp_puncturedDisc fun z hz ↦
        ⟨(inftyRadius a : ℂ) * (((-(m₁ : ℤ) : ℤ) : ℂ) * z ^ (-(m₁ : ℤ) - 1)),
          (hasStrictDerivAt_zpow (-(m₁ : ℤ)) z (Or.inl hz.2)).const_mul (inftyRadius a : ℂ),
          mul_ne_zero (ofReal_ne_zero.2 (inftyRadius_pos a).ne') (mul_ne_zero
            (Int.cast_ne_zero.2 (neg_ne_zero.2 (Int.natCast_ne_zero.2 hm₁.ne')))
            (zpow_ne_zero _ hz.2))⟩
  exact (hcomp.of_comp (isLocalHomeomorph_affineProjToComplex hm)
    (continuous_superellipticPunctureMap hm hN ha i)).isOpenEmbedding_of_injective hinj

private lemma exists_finitePunctureMap_of_norm_sub_lt (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) {q : affineSuperelliptic m a} {k : Fin N} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hz : ‖((q.val.1 : superellipticBase a) : ℂ) - a k‖ < finiteRadius ha * δ ^ m) :
    ∃ ξ : 𝔻*, ‖(ξ : ℂ)‖ < δ ∧ superellipticPunctureMap hm hN ha (Sum.inl k) ξ = q := by
  let z : ℂ := (q.val.1 : ℂ)
  have hzk : z - a k ≠ 0 := sub_ne_zero.2 fun h ↦ q.val.1.property ⟨k, h.symm⟩
  have hr0 : (finiteRadius ha : ℂ) ≠ 0 := ofReal_ne_zero.2 (finiteRadius_pos ha).ne'
  obtain ⟨ξ₀, hξ₀⟩ := IsAlgClosed.exists_pow_nat_eq ((z - a k) / finiteRadius ha) hm
  have hξ₀0 : ξ₀ ≠ 0 := fun h ↦ by
    rw [h, zero_pow hm.ne', eq_comm, div_eq_zero_iff] at hξ₀; exact hξ₀.elim hzk hr0
  have hξ₀δ : ‖ξ₀‖ < δ := lt_of_pow_lt_pow_left₀ m hδ0.le <| by
    rw [← norm_pow, hξ₀, norm_div, Complex.norm_real, Real.norm_of_nonneg (finiteRadius_pos ha).le]
    exact (div_lt_iff₀ (finiteRadius_pos ha)).2 (by rwa [mul_comm])
  have hz_eq : a k + (finiteRadius ha : ℂ) * ξ₀ ^ m = z := by rw [hξ₀, mul_div_cancel₀ _ hr0]; ring
  have hwm : finiteW hm ha k ξ₀ ^ m = q.val.2 ^ m := by
    rw [finiteW_pow_m hm ha k (hξ₀δ.trans_le hδ1), hz_eq]
    exact (mem_affineSuperelliptic.1 q.property).symm
  obtain ⟨η, hη⟩ := (TauCeti.pow_eq_pow_iff_exists_rootsOfUnity_smul hm.ne').1 hwm
  have : NeZero m := ⟨hm.ne'⟩
  have hη_norm : ‖((η : ℂˣ) : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity η.property
  refine ⟨⟨((η : ℂˣ) : ℂ) * ξ₀, mem_ball_zero_iff.2 (by simpa [hη_norm] using hξ₀δ.trans_le hδ1),
    mul_ne_zero (η : ℂˣ).ne_zero hξ₀0⟩, by simpa [hη_norm] using hξ₀δ,
    Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)⟩
  · dsimp only [superellipticPunctureMap, finitePunctureMap]
    rw [mul_pow, (mem_rootsOfUnity' m _).1 η.property, one_mul, hz_eq]
  · dsimp only [superellipticPunctureMap, finitePunctureMap, finiteW]
    rw [mul_pow, (mem_rootsOfUnity' m _).1 η.property, one_mul,
      show ((η : ℂˣ) : ℂ) * ξ₀ * finiteBranchCoeff hm ha k *
        ∏ h ∈ Finset.univ.erase k, Complex.exp ((1 / (m : ℂ)) *
          Complex.log (1 + (finiteRadius ha : ℂ) * ξ₀ ^ m / (a k - a h))) =
        ((η : ℂˣ) : ℂ) * finiteW hm ha k ξ₀ by simp only [finiteW]; ring,
      ← rootsOfUnity.smul_eq_mul]
    exact hη

private lemma exists_inftyPunctureMap_of_lt_norm (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) {q : affineSuperelliptic m a} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hz : inftyRadius a / δ ^ (m / Nat.gcd m N) < ‖((q.val.1 : superellipticBase a) : ℂ)‖) :
    ∃ α : Fin (Nat.gcd m N), ∃ ξ : 𝔻*,
      ‖(ξ : ℂ)‖ < δ ∧ superellipticPunctureMap hm hN ha (Sum.inr α) ξ = q := by
  let s := Nat.gcd m N; let m₁ := m / s; let N₁ := N / s
  have hspos : 0 < s := Nat.gcd_pos_of_pos_left N hm
  have hm₁pos : 0 < m₁ := m₁_pos hm N
  let z : ℂ := (q.val.1 : ℂ)
  have hzR : inftyRadius a < ‖z‖ :=
    lt_of_le_of_lt (le_div_self (inftyRadius_pos a).le (pow_pos hδ0 m₁) (pow_le_one₀ hδ0.le hδ1)) hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((inftyRadius_pos a).trans hzR)
  have hR0 : (inftyRadius a : ℂ) ≠ 0 := ofReal_ne_zero.2 (inftyRadius_pos a).ne'
  obtain ⟨ξ₀, hξ₀⟩ := IsAlgClosed.exists_pow_nat_eq ((inftyRadius a : ℂ) / z) hm₁pos
  have hξ₀0 : ξ₀ ≠ 0 := fun h ↦ by
    rw [h, zero_pow hm₁pos.ne', eq_comm, div_eq_zero_iff] at hξ₀; exact hξ₀.elim hR0 hz0
  have hξ₀δ : ‖ξ₀‖ < δ := lt_of_pow_lt_pow_left₀ m₁ hδ0.le <| by
    rw [← norm_pow, hξ₀, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (inftyRadius_pos a).le, div_lt_iff₀ (norm_pos_iff.2 hz0)]
    linarith [(div_lt_iff₀ (pow_pos hδ0 m₁)).1 hz]
  have hz_eq : (inftyRadius a : ℂ) / ξ₀ ^ m₁ = z := by rw [hξ₀, div_div_cancel₀ hR0]
  have hwm : inftyW m N a ⟨0, hspos⟩ ξ₀ ^ m = q.val.2 ^ m := by
    rw [inftyW_pow_m hm a ⟨0, hspos⟩ hξ₀0 (hξ₀δ.trans_le hδ1), hz_eq]
    exact (mem_affineSuperelliptic.1 q.property).symm
  obtain ⟨η, hη⟩ := (TauCeti.pow_eq_pow_iff_exists_rootsOfUnity_smul hm.ne').1 hwm
  have : NeZero m := ⟨hm.ne'⟩; obtain ⟨j, _, hj⟩ := (Complex.mem_rootsOfUnity m η).1 η.property
  have hη_val : ((η : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / m) := by
    rw [← hj, mul_div_assoc]
  let α : Fin s := ⟨j % s, Nat.mod_lt j hspos⟩; have : NeZero m₁ := ⟨hm₁pos.ne'⟩
  have hcop : IsUnit (N₁ : ZMod m₁) :=
    (ZMod.isUnit_iff_coprime N₁ m₁).2 (Nat.coprime_div_gcd_div_gcd hspos).symm
  let kZ : ZMod m₁ := -((j / s : ℕ) : ZMod m₁) * ↑hcop.unit⁻¹; let k : ℕ := ZMod.val kZ
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (k * N₁ + j / s) m₁).1 (by
    push_cast; rw [ZMod.natCast_zmod_val]; have hmul : (↑hcop.unit⁻¹ : ZMod m₁) * N₁ = 1 := by simp
    dsimp only [kZ]; rw [mul_assoc, hmul, mul_one, neg_add_cancel])
  let ζ₀ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / m₁)
  have hξnorm : ‖ζ₀ * ξ₀‖ = ‖ξ₀‖ := by simp [ζ₀, norm_exp_two_pi_I_div]
  have hξm₁ : (ζ₀ * ξ₀) ^ m₁ = ξ₀ ^ m₁ := by rw [mul_pow, exp_two_pi_I_div_pow hm₁pos, one_mul]
  refine ⟨α, ⟨ζ₀ * ξ₀, mem_ball_zero_iff.2 (by rw [hξnorm]; exact hξ₀δ.trans_le hδ1),
    mul_ne_zero (Complex.exp_ne_zero _) hξ₀0⟩, by rw [hξnorm]; exact hξ₀δ,
    Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)⟩
  · dsimp only [superellipticPunctureMap, inftyPunctureMap]; rw [hξm₁, hz_eq]
  · dsimp only [superellipticPunctureMap, inftyPunctureMap]; rw [inftyW_eq, hξm₁, mul_zpow]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hm₁0 : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm₁pos.ne'
    have hgcd : (s : ℂ) * (m₁ : ℂ) = m := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m N)
    have hmt : (m : ℕ) * t = s * (k * N₁ + j / s) := by
      calc m * t = s * m₁ * t := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m N)]
        _ = s * (k * N₁ + j / s) := by rw [mul_assoc, ← ht]
    have hsub : (α : ℂ) - (k : ℂ) * N₁ * s = (j : ℂ) - m * t := by
      have hmtC : (m : ℂ) * t = s * ((k : ℂ) * N₁ + (j / s : ℕ)) := by exact_mod_cast hmt
      have hjC : (j : ℂ) = (α : ℂ) + s * (j / s : ℕ) := by
        exact_mod_cast (Nat.mod_add_div j s).symm
      rw [hjC, hmtC]; ring
    have hphase : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / m) * ζ₀ ^ (-(N₁ : ℤ)) =
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / m) := by
      rw [show ζ₀ ^ (-(N₁ : ℤ)) =
          Complex.exp (-((k : ℂ) * N₁ * s * (2 * Real.pi * Complex.I) / m)) by
        dsimp only [ζ₀]; rw [← exp_intCast_mul]; congr 1; push_cast; field_simp
        rw [← hgcd]; ring, ← Complex.exp_add]
      have hexp : 2 * Real.pi * Complex.I * (α : ℂ) / m +
          -((k : ℂ) * N₁ * s * (2 * Real.pi * Complex.I) / m) =
          2 * Real.pi * Complex.I * (j : ℂ) / m + (-(t : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        calc 2 * Real.pi * Complex.I * (α : ℂ) / m +
              -((k : ℂ) * N₁ * s * (2 * Real.pi * Complex.I) / m)
            = 2 * Real.pi * Complex.I * ((α : ℂ) - (k : ℂ) * N₁ * s) / m := by ring
          _ = 2 * Real.pi * Complex.I * ((j : ℂ) - m * t) / m := by rw [hsub]
          _ = _ := by field_simp; ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hleft : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / m) *
        Complex.exp ((N : ℂ) / m * Complex.log (inftyRadius a : ℂ)) *
        (ζ₀ ^ (-(N₁ : ℤ)) * ξ₀ ^ (-(N₁ : ℤ))) *
        ∏ h : Fin N, Complex.exp ((1 / (m : ℂ)) *
          Complex.log (1 - a h / (inftyRadius a : ℂ) * ξ₀ ^ m₁)) =
        (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / m) * ζ₀ ^ (-(N₁ : ℤ))) *
          inftyW m N a ⟨0, hspos⟩ ξ₀ := by
      rw [inftyW_eq]
      have h0 : Complex.exp (2 * Real.pi * Complex.I * ((⟨0, hspos⟩ : Fin s) : ℂ) / m) = 1 := by
        simp
      dsimp only [s, m₁, N₁] at h0 ⊢; rw [h0, one_mul]; ring
    dsimp only [s, m₁, N₁] at hleft hphase ⊢
    rw [hleft, hphase, ← hη_val, ← rootsOfUnity.smul_eq_mul]; exact hη

private lemma finite_infty_norm_disjoint (hm : 0 < m) (ha : Function.Injective a) (k : Fin N)
    (ξ₁ ξ₂ : 𝔻*) : a k + (finiteRadius ha : ℂ) * (ξ₁ : ℂ) ^ m ≠
      (inftyRadius a : ℂ) / (ξ₂ : ℂ) ^ (m / Nat.gcd m N) := fun h ↦ by
  have hm₁ := m₁_pos hm N
  have hbig : inftyRadius a < ‖(inftyRadius a : ℂ) / (ξ₂ : ℂ) ^ (m / Nat.gcd m N)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (inftyRadius_pos a).le, norm_pow,
      lt_div_iff₀ (pow_pos (norm_pos_iff.2 ξ₂.property.2) _)]
    exact mul_lt_of_lt_one_right (inftyRadius_pos a)
      (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 ξ₂.property.1) hm₁.ne')
  have hsmall : ‖a k + (finiteRadius ha : ℂ) * (ξ₁ : ℂ) ^ m‖ ≤ inftyRadius a := by
    have h1 : ‖(ξ₁ : ℂ)‖ ^ m ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 ξ₁.property.1).le
    have hle := (norm_add_le (a k) ((finiteRadius ha : ℂ) * (ξ₁ : ℂ) ^ m)).trans (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (finiteRadius_pos ha).le, norm_pow])
    nlinarith [finiteRadius_pos ha, finiteRadius_le_one ha, norm_add_two_lt_inftyRadius a k]
  linarith [h ▸ hbig]

private lemma disjoint_range_superellipticPunctureMap (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) : Pairwise fun i j : Fin N ⊕ Fin (Nat.gcd m N) ↦
      Disjoint (range (superellipticPunctureMap hm hN ha i))
        (range (superellipticPunctureMap hm hN ha j)) := by
  intro i j hij; rw [Set.disjoint_left]; rintro q ⟨ξ₁, rfl⟩ ⟨ξ₂, hq⟩
  rcases i with k₁ | α₁ <;> rcases j with k₂ | α₂
  · have hk : k₁ ≠ k₂ := fun h ↦ hij (congrArg Sum.inl h)
    have hz : a k₂ + (finiteRadius ha : ℂ) * (ξ₂ : ℂ) ^ m =
        a k₁ + (finiteRadius ha : ℂ) * (ξ₁ : ℂ) ^ m :=
      congrArg (fun p : affineSuperelliptic m a ↦ (p.val.1 : ℂ)) hq
    have hfin (k : Fin N) (ξ : 𝔻*) : ‖(finiteRadius ha : ℂ) * (ξ : ℂ) ^ m‖ < finiteRadius ha := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (finiteRadius_pos ha).le, norm_pow]
      exact mul_lt_of_lt_one_right (finiteRadius_pos ha)
        (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 ξ.property.1) hm.ne')
    have htri : ‖a k₁ - a k₂‖ ≤ ‖(finiteRadius ha : ℂ) * (ξ₂ : ℂ) ^ m‖ +
        ‖(finiteRadius ha : ℂ) * (ξ₁ : ℂ) ^ m‖ :=
      (show a k₁ - a k₂ = (finiteRadius ha : ℂ) * (ξ₂ : ℂ) ^ m -
        (finiteRadius ha : ℂ) * (ξ₁ : ℂ) ^ m by linear_combination -hz) ▸ norm_sub_le _ _
    linarith [two_mul_finiteRadius_lt ha hk, hfin k₁ ξ₁, hfin k₂ ξ₂]
  · exact finite_infty_norm_disjoint hm ha k₁ ξ₁ ξ₂
      (congrArg (fun p : affineSuperelliptic m a ↦ (p.val.1 : ℂ)) hq.symm)
  · exact finite_infty_norm_disjoint hm ha k₂ ξ₂ ξ₁
      (congrArg (fun p : affineSuperelliptic m a ↦ (p.val.1 : ℂ)) hq)
  · exact hij (congrArg Sum.inr (inftyPunctureMap_eq_imp hm hq.symm).1)

private lemma pathConnectedSpace_affineSuperelliptic (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) : PathConnectedSpace (affineSuperelliptic m a) := by
  let k₀ : Fin N := ⟨0, hN⟩; let ξ₀ : 𝔻* := ⟨1 / 2, by norm_num [mem_ball_zero_iff]⟩
  let q₀ : affineSuperelliptic m a := superellipticPunctureMap hm hN ha (Sum.inl k₀) ξ₀
  have : PathConnectedSpace (superellipticBase a) :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_superellipticBase
  have : PathConnectedSpace 𝔻* := isPathConnected_iff_pathConnectedSpace.1
    (TauCeti.isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) 0 one_pos)
  have hjoin : ∀ q, Joined q₀ q := fun q ↦ by
    let γ : Path (affineSuperellipticProj q) (affineSuperellipticProj q₀) :=
      PathConnectedSpace.somePath _ _
    have hcov := isCoveringMap_affineSuperellipticProj (m := m) (a := a) hm
    let Γ := hcov.liftPath γ.toContinuousMap q γ.source
    have hΓ_join : Joined q (Γ 1) := ⟨⟨Γ, hcov.liftPath_zero γ.toContinuousMap q γ.source, rfl⟩⟩
    have hproj_eq : ((Γ 1).val.1 : ℂ) = a k₀ + (finiteRadius ha : ℂ) * (1 / 2 : ℂ) ^ m :=
      congrArg Subtype.val
        ((congrFun (hcov.liftPath_lifts γ.toContinuousMap q γ.source) 1).trans γ.target)
    have hz_small : ‖((Γ 1).val.1 : ℂ) - a k₀‖ < finiteRadius ha * (1 : ℝ) ^ m := by
      rw [hproj_eq, add_sub_cancel_left, one_pow, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (finiteRadius_pos ha).le, norm_pow]
      exact mul_lt_of_lt_one_right (finiteRadius_pos ha)
        (pow_lt_one₀ (norm_nonneg _) (by norm_num) hm.ne')
    obtain ⟨ξ₁, -, hξ₁⟩ := exists_finitePunctureMap_of_norm_sub_lt hm hN ha one_pos le_rfl hz_small
    exact (hΓ_join.trans (hξ₁ ▸ (PathConnectedSpace.joined ξ₁ ξ₀).map
      (continuous_superellipticPunctureMap hm hN ha _))).symm
  exact ⟨⟨q₀⟩, fun q₁ q₂ ↦ (hjoin q₁).symm.trans (hjoin q₂)⟩

end PunctureMaps

/-! ### Compact superelliptic Riemann surface `SuperellipticSurface` -/

section Surface

variable {m N : ℕ} {a : Fin N → ℂ}

/-- The **compact superelliptic Riemann surface** associated to `w ^ m = ∏ i, (ζ - a i)`, built
by filling the `N` finite punctures over `a 0, …, a (N - 1)` and `Nat.gcd m N` punctures over
`∞` of `affineSuperelliptic m a`. -/
abbrev SuperellipticSurface (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) : Type :=
  TauCeti.PunctureFilling (superellipticPunctureMap hm hN ha)

/-- `SuperellipticSurface hm hN ha` is Hausdorff. -/
instance instT2SpaceSuperellipticSurface (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) :
    T2Space (SuperellipticSurface hm hN ha) := by
  refine TauCeti.PunctureFilling.t2Space (continuous_superellipticPunctureMap hm hN ha)
    (fun i ↦ (isOpenEmbedding_superellipticPunctureMap hm hN ha i).isOpenMap) (fun i q ↦ ?_)
    (fun i j hij ↦ Filter.disjoint_of_disjoint_of_mem
      (disjoint_range_superellipticPunctureMap hm hN ha hij)
      Filter.range_mem_map Filter.range_mem_map)
  rcases i with k | α
  · refine Filter.disjoint_of_map (f := fun p : affineSuperelliptic m a ↦ (p.val.1 : ℂ)) ?_
    rw [Filter.map_map]
    have htend_q : Tendsto (fun p : affineSuperelliptic m a ↦ (p.val.1 : ℂ)) (𝓝 q)
        (𝓝 (q.val.1 : ℂ)) :=
      (continuous_subtypeVal.comp
        (continuous_fst.comp continuous_subtypeVal)).continuousAt.tendsto
    have htend_end : Tendsto ((fun p : affineSuperelliptic m a ↦ (p.val.1 : ℂ)) ∘
        superellipticPunctureMap hm hN ha (Sum.inl k)) (comap (↑) (𝓝 (0 : ℂ))) (𝓝 (a k)) := by
      have hc : ContinuousAt (fun z : ℂ ↦ a k + (finiteRadius ha : ℂ) * z ^ m) 0 := by fun_prop
      simpa [hm.ne', Function.comp_def, superellipticPunctureMap, finitePunctureMap] using
        hc.tendsto.comp tendsto_comap
    exact (disjoint_nhds_nhds.2 fun h ↦ q.val.1.property ⟨k, h.symm⟩).mono htend_q htend_end
  · refine Filter.disjoint_of_map (f := fun p : affineSuperelliptic m a ↦ ‖(p.val.1 : ℂ)‖) ?_
    rw [Filter.map_map]
    have hq_mem : Iio (‖(q.val.1 : ℂ)‖ + 1) ∈
        Filter.map (fun p : affineSuperelliptic m a ↦ ‖(p.val.1 : ℂ)‖) (𝓝 q) :=
      (continuous_subtypeVal.comp
        (continuous_fst.comp continuous_subtypeVal)).norm.continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds (lt_add_one _))
    have hm₁ := m₁_pos hm N; let δ : ℝ := min (1 / 2) (inftyRadius a / (‖(q.val.1 : ℂ)‖ + 2))
    have hend_mem : Ioi (‖(q.val.1 : ℂ)‖ + 1) ∈
        Filter.map ((fun p : affineSuperelliptic m a ↦ ‖(p.val.1 : ℂ)‖) ∘
          superellipticPunctureMap hm hN ha (Sum.inr α)) (comap (↑) (𝓝 (0 : ℂ))) := by
      refine Filter.mem_map.2 (Filter.mem_comap.2 ⟨ball (0 : ℂ) δ,
        ball_mem_nhds 0 (lt_min (by norm_num) (div_pos (inftyRadius_pos a) (by positivity))),
        fun ξ hξ ↦ ?_⟩)
      rw [mem_preimage, mem_ball_zero_iff] at hξ
      have hξδ : ‖(ξ : ℂ)‖ < inftyRadius a / (‖(q.val.1 : ℂ)‖ + 2) := hξ.trans_le (min_le_right _ _)
      have hpow_le : ‖(ξ : ℂ)‖ ^ (m / Nat.gcd m N) ≤ ‖(ξ : ℂ)‖ := pow_le_of_le_one
        (norm_nonneg _) (hξ.trans_le ((min_le_left _ _).trans (by norm_num))).le hm₁.ne'
      have hdiv : ‖(q.val.1 : ℂ)‖ + 2 ≤ inftyRadius a / ‖(ξ : ℂ)‖ ^ (m / Nat.gcd m N) := by
        rw [le_div_iff₀ (pow_pos (norm_pos_iff.2 ξ.property.2) _)]
        calc (‖(q.val.1 : ℂ)‖ + 2) * ‖(ξ : ℂ)‖ ^ (m / Nat.gcd m N)
            ≤ (‖(q.val.1 : ℂ)‖ + 2) * ‖(ξ : ℂ)‖ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ (‖(q.val.1 : ℂ)‖ + 2) * (inftyRadius a / (‖(q.val.1 : ℂ)‖ + 2)) :=
              mul_le_mul_of_nonneg_left hξδ.le (by positivity)
          _ = inftyRadius a := mul_div_cancel₀ _ (by positivity)
      simp only [mem_preimage, Function.comp_def, mem_Ioi, superellipticPunctureMap,
        inftyPunctureMap, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (inftyRadius_pos a).le, norm_pow]
      linarith
    exact Filter.disjoint_iff.2 ⟨_, hq_mem, _, hend_mem,
      Set.disjoint_left.2 fun r h1 h2 ↦ not_le_of_gt h1 (le_of_lt h2)⟩

/-- `SuperellipticSurface hm hN ha` is compact. -/
instance instCompactSpaceSuperellipticSurface (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) : CompactSpace (SuperellipticSurface hm hN ha) := by
  refine TauCeti.PunctureFilling.compactSpace (φ := superellipticPunctureMap hm hN ha)
    (r := 1 / 2) (by norm_num) ?_
  let r := finiteRadius ha; let R := inftyRadius a
  let m₁ := m / Nat.gcd m N; let M : ℝ := max 1 ((R * 2 ^ m₁ + R) ^ N)
  let toProd : affineSuperelliptic m a → ℂ × ℂ := fun q ↦ ((q.val.1 : ℂ), q.val.2)
  have htoProd : IsEmbedding toProd :=
    (IsEmbedding.subtypeVal.prodMap .id).comp IsEmbedding.subtypeVal
  let C : Set (ℂ × ℂ) := {p : ℂ × ℂ | ‖p.1‖ ≤ R * 2 ^ m₁ ∧ ‖p.2‖ ≤ M ∧
    (∀ k : Fin N, r * (1 / 2 : ℝ) ^ m ≤ ‖p.1 - a k‖) ∧ p.2 ^ m = ∏ i : Fin N, (p.1 - a i)}
  have hC_low : IsClosed {p : ℂ × ℂ | ∀ k : Fin N, r * (1 / 2 : ℝ) ^ m ≤ ‖p.1 - a k‖} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun k ↦
      isClosed_le continuous_const (continuous_fst.sub continuous_const).norm
  have hC_closed : IsClosed C := by
    dsimp only [C]
    exact (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter
        (hC_low.inter (isClosed_eq (continuous_snd.pow m)
          (continuous_finsetProd Finset.univ fun _ _ ↦ continuous_fst.sub continuous_const))))
  have hC_compact : IsCompact C :=
    ((isCompact_closedBall (0 : ℂ) (R * 2 ^ m₁)).prod
      (isCompact_closedBall (0 : ℂ) M)).of_isClosed_subset hC_closed
      fun _ ⟨hp1, hp2, _, _⟩ ↦ ⟨mem_closedBall_zero_iff.2 hp1, mem_closedBall_zero_iff.2 hp2⟩
  have hC_sub : C ⊆ range toProd := fun ⟨z, w⟩ ⟨_, _, hz_low, hw⟩ ↦
    ⟨⟨(⟨z, fun ⟨k, hk⟩ ↦ by
      have := hz_low k; rw [← hk, sub_self, norm_zero] at this
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
      linarith [mul_pos (finiteRadius_pos ha) hpos]⟩, w), hw⟩, rfl⟩
  have hU_open : IsOpen (⋃ i, superellipticPunctureMap hm hN ha i ''
      {w : 𝔻* | ‖(w : ℂ)‖ < 1 / 2}) :=
    isOpen_iUnion fun i ↦ (isOpenEmbedding_superellipticPunctureMap hm hN ha i).isOpenMap _
      (isOpen_lt continuous_subtypeVal.norm continuous_const)
  refine (htoProd.isInducing.isCompact_preimage' hC_compact hC_sub).of_isClosed_subset
    hU_open.isClosed_compl fun q hq ↦ ?_
  have hz_low : ∀ k : Fin N, r * (1 / 2 : ℝ) ^ m ≤ ‖(q.val.1 : ℂ) - a k‖ := fun k ↦ by
    by_contra! hlt
    obtain ⟨ξ, hξ, rfl⟩ :=
      exists_finitePunctureMap_of_norm_sub_lt hm hN ha (by norm_num) (by norm_num) hlt
    exact hq (mem_iUnion.2 ⟨Sum.inl k, ξ, hξ, rfl⟩)
  have hz_up : ‖(q.val.1 : ℂ)‖ ≤ R * 2 ^ m₁ := by
    by_contra! hgt
    obtain ⟨α, ξ, hξ, rfl⟩ := exists_inftyPunctureMap_of_lt_norm hm hN ha (q := q) (δ := 1 / 2)
      (by norm_num) (by norm_num) (by rwa [one_div, inv_pow, div_inv_eq_mul])
    exact hq (mem_iUnion.2 ⟨Sum.inr α, ξ, hξ, rfl⟩)
  have hw_up : ‖q.val.2‖ ≤ M := by
    by_contra! hgt
    have hw1 : 1 < ‖q.val.2‖ := (le_max_left 1 _).trans_lt hgt
    have hwm_ge : ‖q.val.2‖ ≤ ‖q.val.2‖ ^ m := le_self_pow₀ hw1.le hm.ne'
    have hwm_le : ‖q.val.2‖ ^ m ≤ (R * 2 ^ m₁ + R) ^ N := by
      rw [← norm_pow, mem_affineSuperelliptic.1 q.property, norm_prod]
      calc ∏ i : Fin N, ‖(q.val.1 : ℂ) - a i‖
          ≤ ∏ _i : Fin N, (R * 2 ^ m₁ + R) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun i _ ↦ (norm_sub_le (q.val.1 : ℂ) (a i)).trans
                (add_le_add hz_up (by linarith [norm_add_two_lt_inftyRadius a i]))
        _ = (R * 2 ^ m₁ + R) ^ N := by rw [Finset.prod_const, Finset.card_fin]
    linarith [le_max_right (1 : ℝ) ((R * 2 ^ m₁ + R) ^ N)]
  exact ⟨hz_up, hw_up, hz_low, mem_affineSuperelliptic.1 q.property⟩

/-- `SuperellipticSurface hm hN ha` is connected. -/
instance instConnectedSpaceSuperellipticSurface (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) : ConnectedSpace (SuperellipticSurface hm hN ha) :=
  have := (pathConnectedSpace_affineSuperelliptic hm hN ha).connectedSpace
  TauCeti.PunctureFilling.connectedSpace

/-- `SuperellipticSurface hm hN ha` has second-countable topology. -/
instance instSecondCountableTopologySuperellipticSurface (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) : SecondCountableTopology (SuperellipticSurface hm hN ha) :=
  TauCeti.PunctureFilling.secondCountableTopology
    (isOpenEmbedding_superellipticPunctureMap hm hN ha)

/-- The charted-space atlas on `SuperellipticSurface hm hN ha`. -/
@[irreducible]
instance instChartedSpaceSuperellipticSurface (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) : ChartedSpace ℂ (SuperellipticSurface hm hN ha) :=
  let _ := affineSuperellipticChartedSpace (a := a) hm
  TauCeti.PunctureFilling.chartedSpace (isOpenEmbedding_superellipticPunctureMap hm hN ha)

/-- `SuperellipticSurface hm hN ha` is a complex 1-manifold (`IsManifold 𝓘(ℂ) n`). -/
instance instIsManifoldSuperellipticSurface (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {n : ℕ∞ω} : IsManifold 𝓘(ℂ) n (SuperellipticSurface hm hN ha) := by
  suffices hω : IsManifold 𝓘(ℂ) ω (SuperellipticSurface hm hN ha) from hω.of_le le_top
  unfold instChartedSpaceSuperellipticSurface
  let _ := affineSuperellipticChartedSpace (a := a) hm
  have : IsManifold 𝓘(ℂ) ω (affineSuperelliptic m a) := isManifold_affineSuperelliptic hm
  let hπ := isLocalHomeomorph_affineProjToComplex (m := m) (a := a) hm
  refine TauCeti.PunctureFilling.isManifold (n := ω)
    (isOpenEmbedding_superellipticPunctureMap hm hN ha)
    fun i ↦ OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn_symm _ ?_
  rw [TauCeti.PunctureFilling.puncturedDiscChart_target, hπ.contMDiffOn_chartedSpaceComap_iff]
  refine ⟨TauCeti.PunctureFilling.puncturedDiscChart_target
      (isOpenEmbedding_superellipticPunctureMap hm hN ha i) ▸
      (TauCeti.PunctureFilling.puncturedDiscChart _).continuousOn_symm, ?_⟩
  rw [contMDiffOn_iff_contDiffOn]
  refine DifferentiableOn.contDiffOn (fun z hz ↦ ?_) (isOpen_ball.sdiff isClosed_singleton)
  have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ match i with
      | Sum.inl k => a k + (finiteRadius ha : ℂ) * w ^ m
      | Sum.inr _ => (inftyRadius a : ℂ) / w ^ (m / Nat.gcd m N)) z := by
    cases i with
    | inl k =>
      exact (differentiableAt_const _).add
        ((differentiableAt_const _).mul (differentiableAt_id.pow m))
    | inr _ =>
      exact (differentiableAt_const _).div (differentiableAt_id.pow _) (pow_ne_zero _ hz.2)
  refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hz] with w hw
  have hsymm := TauCeti.PunctureFilling.puncturedDiscChart_symm_apply
    (isOpenEmbedding_superellipticPunctureMap hm hN ha i) ⟨w, hw⟩
  cases i <;> simp [Function.comp_apply, hsymm, affineProjToComplex, superellipticPunctureMap,
    finitePunctureMap, inftyPunctureMap]

/-! ### Distinguished inclusions, branch points, and charts -/

/-- Canonical open inclusion of `affineSuperelliptic m a` into `SuperellipticSurface hm hN ha`. -/
def affineIncl (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (q : affineSuperelliptic m a) : SuperellipticSurface hm hN ha :=
  TauCeti.PunctureFilling.incl (superellipticPunctureMap hm hN ha) q

/-- The added branch point of `SuperellipticSurface hm hN ha` over `a k`. -/
def finiteBranchPt (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (k : Fin N) :
    SuperellipticSurface hm hN ha :=
  TauCeti.PunctureFilling.center (superellipticPunctureMap hm hN ha) (Sum.inl k)

/-- The `α`-th added point of `SuperellipticSurface hm hN ha` over `∞` (`α : Fin (Nat.gcd m N)`).
-/
def inftyPt (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (α : Fin (Nat.gcd m N)) :
    SuperellipticSurface hm hN ha :=
  TauCeti.PunctureFilling.center (superellipticPunctureMap hm hN ha) (Sum.inr α)

theorem affineIncl_injective (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) :
    Function.Injective (affineIncl hm hN ha) := TauCeti.PunctureFilling.incl_injective

theorem finiteBranchPt_injective (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) :
    Function.Injective (finiteBranchPt hm hN ha) := fun _ _ h ↦
  Sum.inl.inj (TauCeti.PunctureFilling.center_injective h)

theorem inftyPt_injective (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) :
    Function.Injective (inftyPt hm hN ha) := fun _ _ h ↦
  Sum.inr.inj (TauCeti.PunctureFilling.center_injective h)

@[simp] theorem affineIncl_inj (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {q₁ q₂ : affineSuperelliptic m a} :
    affineIncl hm hN ha q₁ = affineIncl hm hN ha q₂ ↔ q₁ = q₂ :=
  (affineIncl_injective hm hN ha).eq_iff

@[simp] theorem finiteBranchPt_inj (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {k₁ k₂ : Fin N} : finiteBranchPt hm hN ha k₁ = finiteBranchPt hm hN ha k₂ ↔ k₁ = k₂ :=
  (finiteBranchPt_injective hm hN ha).eq_iff

@[simp] theorem inftyPt_inj (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {α₁ α₂ : Fin (Nat.gcd m N)} :
    inftyPt hm hN ha α₁ = inftyPt hm hN ha α₂ ↔ α₁ = α₂ :=
  (inftyPt_injective hm hN ha).eq_iff

@[simp] theorem affineIncl_ne_finiteBranchPt (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (q : affineSuperelliptic m a) (k : Fin N) :
    affineIncl hm hN ha q ≠ finiteBranchPt hm hN ha k :=
  TauCeti.PunctureFilling.incl_ne_center q (Sum.inl k)

@[simp] theorem finiteBranchPt_ne_affineIncl (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (k : Fin N) (q : affineSuperelliptic m a) :
    finiteBranchPt hm hN ha k ≠ affineIncl hm hN ha q :=
  (affineIncl_ne_finiteBranchPt hm hN ha q k).symm

@[simp] theorem affineIncl_ne_inftyPt (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (q : affineSuperelliptic m a) (α : Fin (Nat.gcd m N)) :
    affineIncl hm hN ha q ≠ inftyPt hm hN ha α :=
  TauCeti.PunctureFilling.incl_ne_center q (Sum.inr α)

@[simp] theorem inftyPt_ne_affineIncl (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (α : Fin (Nat.gcd m N)) (q : affineSuperelliptic m a) :
    inftyPt hm hN ha α ≠ affineIncl hm hN ha q := (affineIncl_ne_inftyPt hm hN ha q α).symm

@[simp] theorem finiteBranchPt_ne_inftyPt (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (k : Fin N) (α : Fin (Nat.gcd m N)) :
    finiteBranchPt hm hN ha k ≠ inftyPt hm hN ha α := fun h ↦
  Sum.inl_ne_inr (TauCeti.PunctureFilling.center_injective h)

@[simp] theorem inftyPt_ne_finiteBranchPt (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (α : Fin (Nat.gcd m N)) (k : Fin N) :
    inftyPt hm hN ha α ≠ finiteBranchPt hm hN ha k := (finiteBranchPt_ne_inftyPt hm hN ha k α).symm

/-- Case analysis on points of `SuperellipticSurface hm hN ha`. -/
@[elab_as_elim]
protected theorem induction {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}
    {P : SuperellipticSurface hm hN ha → Prop} (affineIncl : ∀ q, P (affineIncl hm hN ha q))
    (finiteBranchPt : ∀ k, P (finiteBranchPt hm hN ha k))
    (inftyPt : ∀ α, P (inftyPt hm hN ha α)) (p : SuperellipticSurface hm hN ha) : P p := by
  induction p using TauCeti.PunctureFilling.induction with
  | incl q => exact affineIncl q
  | center i => rcases i with k | α; exacts [finiteBranchPt k, inftyPt α]

theorem isOpenEmbedding_affineIncl (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) :
    IsOpenEmbedding (affineIncl hm hN ha) :=
  TauCeti.PunctureFilling.isOpenEmbedding_incl (continuous_superellipticPunctureMap hm hN ha)

theorem denseRange_affineIncl (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) :
    DenseRange (affineIncl hm hN ha) := TauCeti.PunctureFilling.denseRange_incl

@[simp] theorem chartAt_finiteBranchPt_target (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (k : Fin N) : (chartAt ℂ (finiteBranchPt hm hN ha k)).target = ball (0 : ℂ) 1 := by
  unfold instChartedSpaceSuperellipticSurface finiteBranchPt
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact TauCeti.PunctureFilling.chartAt_center_target _ (Sum.inl k)

@[simp] theorem chartAt_inftyPt_target (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (α : Fin (Nat.gcd m N)) : (chartAt ℂ (inftyPt hm hN ha α)).target = ball (0 : ℂ) 1 := by
  unfold instChartedSpaceSuperellipticSurface inftyPt
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact TauCeti.PunctureFilling.chartAt_center_target _ (Sum.inr α)

@[simp] theorem chartAt_finiteBranchPt_apply_center (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (k : Fin N) :
    chartAt ℂ (finiteBranchPt hm hN ha k) (finiteBranchPt hm hN ha k) = 0 := by
  unfold instChartedSpaceSuperellipticSurface finiteBranchPt
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact TauCeti.PunctureFilling.chartAt_center_apply_center _ (Sum.inl k)

@[simp] theorem chartAt_inftyPt_apply_center (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (α : Fin (Nat.gcd m N)) : chartAt ℂ (inftyPt hm hN ha α) (inftyPt hm hN ha α) = 0 := by
  unfold instChartedSpaceSuperellipticSurface inftyPt
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact TauCeti.PunctureFilling.chartAt_center_apply_center _ (Sum.inr α)

private lemma chartAt_finiteBranchPt_symm_eq (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (k : Fin N) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (chartAt ℂ (finiteBranchPt hm hN ha k)).symm z =
      TauCeti.PunctureFilling.disc (superellipticPunctureMap hm hN ha) (Sum.inl k) ⟨z, hz⟩ := by
  unfold instChartedSpaceSuperellipticSurface finiteBranchPt
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact TauCeti.PunctureFilling.chartAt_center_symm_apply _ (Sum.inl k) ⟨z, hz⟩

private lemma chartAt_inftyPt_symm_eq (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (α : Fin (Nat.gcd m N)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (chartAt ℂ (inftyPt hm hN ha α)).symm z =
      TauCeti.PunctureFilling.disc (superellipticPunctureMap hm hN ha) (Sum.inr α) ⟨z, hz⟩ := by
  unfold instChartedSpaceSuperellipticSurface inftyPt
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact TauCeti.PunctureFilling.chartAt_center_symm_apply _ (Sum.inr α) ⟨z, hz⟩

end Surface

/-! ### Global coordinate functions, meromorphy, Riemann-sphere map, and fibers -/

section Coordinates

variable {m N : ℕ} {a : Fin N → ℂ} {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}

/-- Base coordinate `ζ` on `SuperellipticSurface hm hN ha` (`0` totalized at `inftyPt α`). -/
def zeta : SuperellipticSurface hm hN ha → ℂ :=
  TauCeti.PunctureFilling.extend (fun q : affineSuperelliptic m a ↦ (q.val.1 : ℂ))
    (Sum.elim a fun _ ↦ 0)

/-- Algebraic radical coordinate `w` on `SuperellipticSurface hm hN ha` (`0` at punctures). -/
def wFun : SuperellipticSurface hm hN ha → ℂ :=
  TauCeti.PunctureFilling.extend (fun q : affineSuperelliptic m a ↦ q.val.2) (fun _ ↦ 0)

@[simp] theorem zeta_affineIncl (q : affineSuperelliptic m a) :
    zeta (affineIncl hm hN ha q) = (q.val.1 : ℂ) := by
  unfold zeta affineIncl; exact TauCeti.PunctureFilling.extend_incl _ _ q

@[simp] theorem zeta_finiteBranchPt (k : Fin N) : zeta (finiteBranchPt hm hN ha k) = a k := by
  unfold zeta finiteBranchPt; exact TauCeti.PunctureFilling.extend_center _ _ (Sum.inl k)

@[simp] theorem zeta_inftyPt (α : Fin (Nat.gcd m N)) : zeta (inftyPt hm hN ha α) = 0 := by
  unfold zeta inftyPt; exact TauCeti.PunctureFilling.extend_center _ _ (Sum.inr α)

@[simp] theorem wFun_affineIncl (q : affineSuperelliptic m a) :
    wFun (affineIncl hm hN ha q) = q.val.2 := by
  unfold wFun affineIncl; exact TauCeti.PunctureFilling.extend_incl _ _ q

@[simp] theorem wFun_finiteBranchPt (k : Fin N) : wFun (finiteBranchPt hm hN ha k) = 0 := by
  unfold wFun finiteBranchPt; exact TauCeti.PunctureFilling.extend_center _ _ (Sum.inl k)

@[simp] theorem wFun_inftyPt (α : Fin (Nat.gcd m N)) : wFun (inftyPt hm hN ha α) = 0 := by
  unfold wFun inftyPt; exact TauCeti.PunctureFilling.extend_center _ _ (Sum.inr α)

theorem wFun_pow_m_affineIncl (q : affineSuperelliptic m a) :
    wFun (affineIncl hm hN ha q) ^ m = ∏ i : Fin N, (zeta (affineIncl hm hN ha q) - a i) := by
  rw [wFun_affineIncl, zeta_affineIncl]; exact mem_affineSuperelliptic.1 q.property

theorem wFun_ne_zero_affineIncl (q : affineSuperelliptic m a) :
    wFun (affineIncl hm hN ha q) ≠ 0 := by
  rw [wFun_affineIncl]; exact snd_ne_zero_of_mem_affineSuperelliptic hm q.property

theorem zeta_ne_a_affineIncl (q : affineSuperelliptic m a) (i : Fin N) :
    zeta (affineIncl hm hN ha q) ≠ a i := by
  rw [zeta_affineIncl]; exact fun h ↦ q.val.1.property ⟨i, h.symm⟩

theorem zeta_affineIncl_mem_superellipticBase (q : affineSuperelliptic m a) :
    zeta (affineIncl hm hN ha q) ∈ superellipticBase a := by
      rw [zeta_affineIncl]; exact q.val.1.property

@[simp] theorem chartAt_affineIncl_eq (q q' : affineSuperelliptic m a) :
    chartAt ℂ (affineIncl hm hN ha q) (affineIncl hm hN ha q') = zeta (affineIncl hm hN ha q') := by
  unfold instChartedSpaceSuperellipticSurface affineIncl
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact (TauCeti.PunctureFilling.chartAt_incl_apply_incl _ q q').trans
    ((chartAt_affineSuperelliptic_apply hm q q').trans (zeta_affineIncl q').symm)

@[simp] theorem chartAt_affineIncl_source (q : affineSuperelliptic m a) :
    (chartAt ℂ (affineIncl hm hN ha q)).source = affineIncl hm hN ha ''
      (@chartAt ℂ _ _ _ (affineSuperellipticChartedSpace hm) q).source := by
  unfold instChartedSpaceSuperellipticSurface affineIncl
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact TauCeti.PunctureFilling.chartAt_incl_source _ q

@[simp] theorem chartAt_affineIncl_target (q : affineSuperelliptic m a) :
    (chartAt ℂ (affineIncl hm hN ha q)).target =
      (@chartAt ℂ _ _ _ (affineSuperellipticChartedSpace hm) q).target := by
  unfold instChartedSpaceSuperellipticSurface affineIncl
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact TauCeti.PunctureFilling.chartAt_incl_target _ q

private lemma chartAt_affineIncl_symm_eq (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (q : affineSuperelliptic m a) (z : ℂ) : (chartAt ℂ (affineIncl hm hN ha q)).symm z =
      affineIncl hm hN ha ((@chartAt ℂ _ _ _ (affineSuperellipticChartedSpace hm) q).symm z) := by
  unfold instChartedSpaceSuperellipticSurface affineIncl
  let _ := affineSuperellipticChartedSpace (a := a) hm
  exact TauCeti.PunctureFilling.chartAt_incl_symm_apply _ q z

theorem chartAt_finiteBranchPt_symm_zeta (k : Fin N) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    zeta ((chartAt ℂ (finiteBranchPt hm hN ha k)).symm z) =
      a k + (finiteRadius ha : ℂ) * z ^ m := by
  rw [chartAt_finiteBranchPt_symm_eq hm hN ha k hz]
  rcases eq_or_ne z 0 with rfl | hz0
  · change zeta (TauCeti.PunctureFilling.disc _ (Sum.inl k) 0) = _
    rw [TauCeti.PunctureFilling.disc_zero, zero_pow hm.ne', mul_zero, add_zero]
    exact zeta_finiteBranchPt k
  · have hd : (⟨z, hz⟩ : ball (0 : ℂ) 1) =
        inclusion sdiff_subset ⟨z, ⟨hz, Set.mem_singleton_iff.not.2 hz0⟩⟩ := rfl
    rw [hd, TauCeti.PunctureFilling.disc_inclusion]; exact zeta_affineIncl _

theorem chartAt_finiteBranchPt_symm_wFun (k : Fin N) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    wFun ((chartAt ℂ (finiteBranchPt hm hN ha k)).symm z) = z * finiteBranchCoeff hm ha k *
      ∏ h ∈ Finset.univ.erase k, Complex.exp ((1 / (m : ℂ)) *
        Complex.log (1 + (finiteRadius ha : ℂ) * z ^ m / (a k - a h))) := by
  rw [chartAt_finiteBranchPt_symm_eq hm hN ha k hz]
  rcases eq_or_ne z 0 with rfl | hz0
  · change wFun (TauCeti.PunctureFilling.disc _ (Sum.inl k) 0) = _
    rw [TauCeti.PunctureFilling.disc_zero, zero_mul, zero_mul]; exact wFun_finiteBranchPt k
  · have hd : (⟨z, hz⟩ : ball (0 : ℂ) 1) =
        inclusion sdiff_subset ⟨z, ⟨hz, Set.mem_singleton_iff.not.2 hz0⟩⟩ := rfl
    rw [hd, TauCeti.PunctureFilling.disc_inclusion]; exact wFun_affineIncl _

theorem chartAt_inftyPt_symm_zeta (α : Fin (Nat.gcd m N)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    zeta ((chartAt ℂ (inftyPt hm hN ha α)).symm z) =
      (inftyRadius a : ℂ) / z ^ (m / Nat.gcd m N) := by
  rw [chartAt_inftyPt_symm_eq hm hN ha α hz.1]
  have hd : (⟨z, hz.1⟩ : ball (0 : ℂ) 1) = inclusion sdiff_subset ⟨z, hz⟩ := rfl
  rw [hd, TauCeti.PunctureFilling.disc_inclusion]; exact zeta_affineIncl _

theorem chartAt_inftyPt_symm_wFun (α : Fin (Nat.gcd m N)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    wFun ((chartAt ℂ (inftyPt hm hN ha α)).symm z) =
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / m) *
        Complex.exp ((N : ℂ) / m * Complex.log (inftyRadius a : ℂ)) *
        z ^ (-(↑(N / Nat.gcd m N) : ℤ)) * ∏ h : Fin N, Complex.exp ((1 / (m : ℂ)) *
          Complex.log (1 - a h / (inftyRadius a : ℂ) * z ^ (m / Nat.gcd m N))) := by
  rw [chartAt_inftyPt_symm_eq hm hN ha α hz.1]
  have hd : (⟨z, hz.1⟩ : ball (0 : ℂ) 1) = inclusion sdiff_subset ⟨z, hz⟩ := rfl
  rw [hd, TauCeti.PunctureFilling.disc_inclusion]
  exact (wFun_affineIncl _).trans (inftyW_eq m N a α z)

private lemma continuousAt_wFun_affineIncl (q : affineSuperelliptic m a) :
    ContinuousAt (wFun : SuperellipticSurface hm hN ha → ℂ) (affineIncl hm hN ha q) := by
  rw [← (isOpenEmbedding_affineIncl hm hN ha).continuousAt_iff,
    show wFun ∘ affineIncl hm hN ha = fun q' ↦ q'.val.2 from funext wFun_affineIncl]
  exact (continuous_snd.comp continuous_subtypeVal).continuousAt

private lemma zeta_comp_chartAt_affineIncl_eventuallyEq (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (q : affineSuperelliptic m a) :
    (zeta ∘ (chartAt ℂ (affineIncl hm hN ha q)).symm) =ᶠ[𝓝 (zeta (affineIncl hm hN ha q))] id := by
  let c := chartAt ℂ (affineIncl hm hN ha q)
  have hmem : c.target ∈ 𝓝 (zeta (affineIncl hm hN ha q)) := by
    simpa only [c, chartAt_affineIncl_eq] using
      c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ _))
  filter_upwards [hmem] with z hz
  have hright := c.right_inv hz; dsimp only [c, Function.comp_apply, id_eq] at hright ⊢
  rw [chartAt_affineIncl_symm_eq hm hN ha q z] at hright ⊢
  rw [chartAt_affineIncl_eq, zeta_affineIncl] at hright; rw [zeta_affineIncl, hright]

/-- `zeta` is complex-differentiable at every affine point. -/
theorem mdifferentiableAt_zeta_affineIncl (q : affineSuperelliptic m a) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)
      (affineIncl hm hN ha q) := by
  have hcont : ContinuousAt (zeta : SuperellipticSurface hm hN ha → ℂ) (affineIncl hm hN ha q) := by
    rw [← (isOpenEmbedding_affineIncl hm hN ha).continuousAt_iff,
      show zeta ∘ affineIncl hm hN ha = fun q' ↦ (q'.val.1 : ℂ) from funext zeta_affineIncl]
    exact (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).continuousAt
  have hq0 : (chartAt ℂ (affineIncl hm hN ha q)).symm (q.val.1 : ℂ) = affineIncl hm hN ha q := by
    simpa [chartAt_affineIncl_eq, zeta_affineIncl] using
      (chartAt ℂ (affineIncl hm hN ha q)).left_inv (mem_chart_source ℂ _)
  rw [mdifferentiableAt_iff]; refine ⟨hcont, ?_⟩
  simpa [writtenInExtChartAt, chartAt_affineIncl_eq, mfld_simps] using
    differentiableWithinAt_id.congr_of_eventuallyEq
      (nhdsWithin_le_nhds (zeta_comp_chartAt_affineIncl_eventuallyEq hm hN ha q))
      (by simp [hq0, zeta_affineIncl])

theorem mdifferentiableOn_zeta_range_affineIncl :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)
      (Set.range (affineIncl hm hN ha)) := by
  rintro _ ⟨q, rfl⟩; exact (mdifferentiableAt_zeta_affineIncl q).mdifferentiableWithinAt

theorem contMDiffAt_zeta_affineIncl {n : ℕ∞ω} (q : affineSuperelliptic m a) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n (zeta : SuperellipticSurface hm hN ha → ℂ)
      (affineIncl hm hN ha q) :=
  (mdifferentiableOn_zeta_range_affineIncl.contMDiffOn
    (isOpenEmbedding_affineIncl hm hN ha).isOpen_range).contMDiffAt
    ((isOpenEmbedding_affineIncl hm hN ha).isOpen_range.mem_nhds (mem_range_self q))

private lemma analyticAt_wFun_comp_chartAt_affineIncl (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (q : affineSuperelliptic m a) :
    AnalyticAt ℂ (wFun ∘ (chartAt ℂ (affineIncl hm hN ha q)).symm)
      (chartAt ℂ (affineIncl hm hN ha q) (affineIncl hm hN ha q)) := by
  let c := chartAt ℂ (affineIncl hm hN ha q)
  have hcx : affineIncl hm hN ha q ∈ c.source := mem_chart_source ℂ _
  have hcz : c (affineIncl hm hN ha q) ∈ c.target := c.map_source hcx
  let F : ℂ → ℂ[X] := fun z ↦ X ^ m - C (∏ i : Fin N, (z - a i))
  have hF : ∀ i ≤ m, AnalyticAt ℂ (fun z ↦ (F z).coeff i) (c (affineIncl hm hN ha q)) := by
    intro i _; simp only [F, coeff_sub, coeff_X_pow, coeff_C]; refine analyticAt_const.sub ?_
    split_ifs
    · exact Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_id.sub analyticAt_const
    · exact analyticAt_const
  have hcont : ContinuousAt (wFun ∘ c.symm) (c (affineIncl hm hN ha q)) := by
    simpa [c.left_inv hcx] using
      (continuousAt_wFun_affineIncl q).comp_of_eq (c.continuousAt_symm hcz) (c.left_inv hcx)
  have hroot : ∀ᶠ z in 𝓝 (c (affineIncl hm hN ha q)), (F z).IsRoot ((wFun ∘ c.symm) z) := by
    filter_upwards [c.open_target.mem_nhds hcz] with z hz
    have hright := c.right_inv hz; dsimp only [c, Function.comp_apply] at hright ⊢
    rw [chartAt_affineIncl_symm_eq hm hN ha q z] at hright ⊢
    rw [chartAt_affineIncl_eq, zeta_affineIncl] at hright
    simp only [F, IsRoot.def, eval_sub, eval_X_pow, eval_C, sub_eq_zero]
    rw [wFun_pow_m_affineIncl, zeta_affineIncl, hright]
  have hsimple : (derivative (F (c (affineIncl hm hN ha q)))).eval
      ((wFun ∘ c.symm) (c (affineIncl hm hN ha q))) ≠ 0 := by
    simp only [F, derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
      eval_pow, eval_X, Function.comp_apply, c.left_inv hcx, wFun_affineIncl]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hm.ne')
      (pow_ne_zero _ (snd_ne_zero_of_mem_affineSuperelliptic hm q.property))
  exact TauCeti.Polynomial.analyticAt_of_eventually_isRoot hF
    (.of_forall fun z ↦ (natDegree_X_pow_sub_C _).le) hcont hroot hsimple

/-- `wFun` is complex-differentiable at every affine point. -/
theorem mdifferentiableAt_wFun_affineIncl (q : affineSuperelliptic m a) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (wFun : SuperellipticSurface hm hN ha → ℂ)
      (affineIncl hm hN ha q) := by
  rw [mdifferentiableAt_iff]; refine ⟨continuousAt_wFun_affineIncl q, ?_⟩
  simpa [writtenInExtChartAt, mfld_simps] using
    (analyticAt_wFun_comp_chartAt_affineIncl hm hN ha q).differentiableAt.differentiableWithinAt

theorem mdifferentiableOn_wFun_range_affineIncl :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (wFun : SuperellipticSurface hm hN ha → ℂ)
      (Set.range (affineIncl hm hN ha)) := by
  rintro _ ⟨q, rfl⟩; exact (mdifferentiableAt_wFun_affineIncl q).mdifferentiableWithinAt

theorem contMDiffAt_wFun_affineIncl {n : ℕ∞ω} (q : affineSuperelliptic m a) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n (wFun : SuperellipticSurface hm hN ha → ℂ)
      (affineIncl hm hN ha q) :=
  (mdifferentiableOn_wFun_range_affineIncl.contMDiffOn
    (isOpenEmbedding_affineIncl hm hN ha).isOpen_range).contMDiffAt
    ((isOpenEmbedding_affineIncl hm hN ha).isOpen_range.mem_nhds (mem_range_self q))

/-- The base coordinate `zeta` is globally meromorphic on `SuperellipticSurface hm hN ha`. -/
theorem meromorphicAt_zeta (P : SuperellipticSurface hm hN ha) :
    TauCeti.RiemannSurface.MeromorphicAt (zeta : SuperellipticSurface hm hN ha → ℂ) P := by
  induction P using RiemannSurface.induction with
  | affineIncl q =>
    refine TauCeti.RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt ?_
    filter_upwards [(isOpenEmbedding_affineIncl hm hN ha).isOpen_range.mem_nhds
      (mem_range_self q)] with y ⟨q', hq'⟩
    subst hq'; exact mdifferentiableAt_zeta_affineIncl q'
  | finiteBranchPt k =>
    rw [TauCeti.RiemannSurface.meromorphicAt_def, chartAt_finiteBranchPt_apply_center]
    refine (by fun_prop : AnalyticAt ℂ
        (fun z : ℂ ↦ a k + (finiteRadius ha : ℂ) * z ^ m) 0).meromorphicAt.congr ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz
    exact (chartAt_finiteBranchPt_symm_zeta k hz).symm
  | inftyPt α =>
    rw [TauCeti.RiemannSurface.meromorphicAt_def, chartAt_inftyPt_apply_center]
    refine ((_root_.MeromorphicAt.const (inftyRadius a : ℂ) 0).fun_mul
      ((_root_.MeromorphicAt.id 0).fun_zpow (-(↑(m / Nat.gcd m N) : ℤ)))).congr ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos))
      self_mem_nhdsWithin] with z hz
    simp only [Function.comp_apply, id_eq, chartAt_inftyPt_symm_zeta α hz, div_eq_mul_inv,
      ← zpow_natCast, ← zpow_neg]

/-- The radical coordinate `wFun` is globally meromorphic on `SuperellipticSurface hm hN ha`. -/
theorem meromorphicAt_wFun (P : SuperellipticSurface hm hN ha) :
    TauCeti.RiemannSurface.MeromorphicAt (wFun : SuperellipticSurface hm hN ha → ℂ) P := by
  induction P using RiemannSurface.induction with
  | affineIncl q =>
    refine TauCeti.RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt ?_
    filter_upwards [(isOpenEmbedding_affineIncl hm hN ha).isOpen_range.mem_nhds
      (mem_range_self q)] with y ⟨q', hq'⟩
    subst hq'; exact mdifferentiableAt_wFun_affineIncl q'
  | finiteBranchPt k =>
    rw [TauCeti.RiemannSurface.meromorphicAt_def, chartAt_finiteBranchPt_apply_center]
    refine (analyticOnNhd_finiteW hm ha k 0 (mem_ball_self one_pos)).meromorphicAt.congr ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz
    exact (chartAt_finiteBranchPt_symm_wFun k hz).symm
  | inftyPt α =>
    rw [TauCeti.RiemannSurface.meromorphicAt_def, chartAt_inftyPt_apply_center]
    refine (((_root_.MeromorphicAt.id 0).fun_zpow (-(↑(N / Nat.gcd m N) : ℤ))).fun_mul
      (analyticOnNhd_inftyHolFactor a α 0 (mem_ball_self one_pos)).meromorphicAt).congr ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos))
      self_mem_nhdsWithin] with z hz
    rw [Function.comp_apply, chartAt_inftyPt_symm_wFun α hz, ← inftyW_eq]; rfl

@[simp]
theorem meromorphicOrderAt_zeta_inftyPt (α : Fin (Nat.gcd m N)) :
    TauCeti.RiemannSurface.meromorphicOrderAt
        (zeta : SuperellipticSurface hm hN ha → ℂ) (inftyPt hm hN ha α) =
      (-(↑(m / Nat.gcd m N) : ℤ) : WithTop ℤ) := by
  rw [TauCeti.RiemannSurface.meromorphicOrderAt_def, chartAt_inftyPt_apply_center]
  have hcongr : (zeta ∘ (chartAt ℂ (inftyPt hm hN ha α)).symm) =ᶠ[𝓝[≠] (0 : ℂ)]
      ((inftyRadius a : ℂ) • fun z : ℂ ↦ z ^ (-(↑(m / Nat.gcd m N) : ℤ))) := by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos))
      self_mem_nhdsWithin] with z hz
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      chartAt_inftyPt_symm_zeta α hz, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
  rw [_root_.meromorphicOrderAt_congr hcongr,
    _root_.meromorphicOrderAt_const_smul_eq_meromorphicOrderAt
      (ofReal_ne_zero.2 (inftyRadius_pos a).ne'),
    show (fun z : ℂ ↦ z ^ (-(↑(m / Nat.gcd m N) : ℤ))) =
      ((· - (0 : ℂ)) ^ (-(↑(m / Nat.gcd m N) : ℤ))) by ext z; simp [sub_zero]]
  exact _root_.meromorphicOrderAt_zpow_id_sub_const

private lemma sphereMap_zeta_finiteBranchPt (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (k : Fin N) : TauCeti.RiemannSurface.sphereMap (zeta : SuperellipticSurface hm hN ha → ℂ)
      (finiteBranchPt hm hN ha k) = (a k : OnePoint ℂ) := by
  rw [TauCeti.RiemannSurface.sphereMap_eq_coe_iff (meromorphicAt_zeta _),
    ← (chartAt ℂ (finiteBranchPt hm hN ha k)).tendsto_comp_symm_nhdsNE_iff (mem_chart_source ℂ _),
    chartAt_finiteBranchPt_apply_center]
  have htend : Tendsto (fun z : ℂ ↦ a k + (finiteRadius ha : ℂ) * z ^ m) (𝓝[≠] 0) (𝓝 (a k)) := by
    have hc : ContinuousAt (fun z : ℂ ↦ a k + (finiteRadius ha : ℂ) * z ^ m) 0 := by fun_prop
    simpa [hm.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz
  exact (chartAt_finiteBranchPt_symm_zeta k hz).symm

private lemma sphereMap_zeta_inftyPt (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (α : Fin (Nat.gcd m N)) : TauCeti.RiemannSurface.sphereMap
      (zeta : SuperellipticSurface hm hN ha → ℂ) (inftyPt hm hN ha α) =
      (OnePoint.infty : OnePoint ℂ) := by
  rw [TauCeti.RiemannSurface.sphereMap_eq_infty_iff (meromorphicAt_zeta _),
    meromorphicOrderAt_zeta_inftyPt]
  exact_mod_cast Int.neg_neg_iff_pos.2 (Int.natCast_pos.2 (m₁_pos hm N))

/-- The base coordinate `zeta` as a finite holomorphic map to the Riemann sphere `OnePoint ℂ`. -/
def zetaSphereMap (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) :
    TauCeti.RiemannSurface.FiniteHolomorphicMap (SuperellipticSurface hm hN ha) (OnePoint ℂ) :=
  TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable
    (TauCeti.RiemannSurface.mdifferentiable_sphereMap
      (meromorphicAt_zeta (hm := hm) (hN := hN) (ha := ha)))
    ⟨finiteBranchPt hm hN ha ⟨0, hN⟩, inftyPt hm hN ha ⟨0, Nat.gcd_pos_of_pos_left N hm⟩, by
      rw [sphereMap_zeta_finiteBranchPt, sphereMap_zeta_inftyPt]; exact OnePoint.coe_ne_infty _⟩

@[simp] theorem zetaSphereMap_affineIncl (q : affineSuperelliptic m a) :
    zetaSphereMap hm hN ha (affineIncl hm hN ha q) = ((q.val.1 : ℂ) : OnePoint ℂ) := by
  rw [zetaSphereMap, TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable,
    TauCeti.RiemannSurface.sphereMap_of_continuousAt
      (mdifferentiableAt_zeta_affineIncl q).continuousAt, zeta_affineIncl]

@[simp] theorem zetaSphereMap_finiteBranchPt (k : Fin N) :
    zetaSphereMap hm hN ha (finiteBranchPt hm hN ha k) = (a k : OnePoint ℂ) := by
  rw [zetaSphereMap, TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable]
  exact sphereMap_zeta_finiteBranchPt hm hN ha k

@[simp] theorem zetaSphereMap_inftyPt (α : Fin (Nat.gcd m N)) :
    zetaSphereMap hm hN ha (inftyPt hm hN ha α) = (OnePoint.infty : OnePoint ℂ) := by
  rw [zetaSphereMap, TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable]
  exact sphereMap_zeta_inftyPt hm hN ha α

/-- Every affine point is unramified (`localMultiplicity = 1`) for `zetaSphereMap`. -/
theorem localMultiplicity_zetaSphereMap_affineIncl (q : affineSuperelliptic m a) :
    TauCeti.RiemannSurface.localMultiplicity (zetaSphereMap hm hN ha)
      (affineIncl hm hN ha q) = 1 := by
  rw [TauCeti.RiemannSurface.localMultiplicity_eq_analyticOrderNatAt
    (chart_mem_maximalAtlas _) (chart_mem_maximalAtlas _) (mem_chart_source ℂ _)
    (mem_chart_source ℂ _) (.of_forall fun p ↦ (zetaSphereMap hm hN ha).holomorphic p),
    zetaSphereMap_affineIncl, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
    chartAt_affineIncl_eq, zeta_affineIncl]
  have hev : (fun z : ℂ ↦ OnePoint.affineChart
      (zetaSphereMap hm hN ha ((chartAt ℂ (affineIncl hm hN ha q)).symm z)) - (q.val.1 : ℂ)) =ᶠ[
      𝓝 (q.val.1 : ℂ)] fun z : ℂ ↦ z - (q.val.1 : ℂ) := by
    have hmem : (q.val.1 : ℂ) ∈ (chartAt ℂ (affineIncl hm hN ha q)).target := by
      have hsrc := (chartAt ℂ (affineIncl hm hN ha q)).map_source (mem_chart_source ℂ _)
      rwa [chartAt_affineIncl_eq, zeta_affineIncl] at hsrc
    filter_upwards [(chartAt ℂ (affineIncl hm hN ha q)).open_target.mem_nhds hmem] with z hz
    have hright := (chartAt ℂ (affineIncl hm hN ha q)).right_inv hz
    rw [chartAt_affineIncl_symm_eq hm hN ha q z] at hright ⊢
    rw [chartAt_affineIncl_eq, zeta_affineIncl] at hright
    rw [zetaSphereMap_affineIncl, OnePoint.affineChart_coe, hright]
  rw [TauCeti.analyticOrderNatAt_congr hev, analyticOrderNatAt, analyticOrderAt_id_sub_const_self,
    ENat.toNat_one]

/-- Over every unbranched value `z ∉ Set.range a`, the affine fiber has cardinality `m`. -/
theorem fiber_card_eq_m (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) {z : ℂ}
    (hz : z ∉ Set.range a) :
    Nat.card {P : SuperellipticSurface hm hN ha |
      zeta P = z ∧ P ∈ Set.range (affineIncl hm hN ha)} = m := by
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i : Fin N, (z - a i)) hm
  have hw₀0 : w₀ ≠ 0 := fun h ↦ by
    rw [h, zero_pow hm.ne'] at hw₀; exact prod_sub_ne_zero_of_mem_superellipticBase hz hw₀.symm
  let fibMap : rootsOfUnity m ℂ →
      {P : SuperellipticSurface hm hN ha | zeta P = z ∧ P ∈ Set.range (affineIncl hm hN ha)} :=
    fun ζ ↦ ⟨affineIncl hm hN ha ⟨(⟨z, hz⟩, ζ • w₀), by
      rw [mem_affineSuperelliptic, rootsOfUnity.smul_pow]; exact hw₀⟩,
      zeta_affineIncl _, mem_range_self _⟩
  have hbij : Function.Bijective fibMap := by
    refine ⟨fun ζ₁ ζ₂ h ↦ ?_, fun ⟨P, hzeta, q, hq⟩ ↦ ?_⟩
    · have h2 := congrArg (fun q : affineSuperelliptic m a ↦ q.val.2)
        (affineIncl_injective hm hN ha (congrArg Subtype.val h))
      dsimp only at h2; rw [rootsOfUnity.smul_eq_mul, rootsOfUnity.smul_eq_mul] at h2
      exact Subtype.ext (Units.ext (mul_right_cancel₀ hw₀0 h2))
    · subst hq; rw [zeta_affineIncl] at hzeta
      obtain ⟨ζ, hζ⟩ := (TauCeti.pow_eq_pow_iff_exists_rootsOfUnity_smul hm.ne').1
        (by rw [hw₀, ← hzeta, ← mem_affineSuperelliptic.1 q.property] : w₀ ^ m = q.val.2 ^ m)
      exact ⟨ζ, Subtype.ext (congrArg (affineIncl hm hN ha)
        (Subtype.ext (Prod.ext (Subtype.ext hzeta.symm) hζ)))⟩
  have : NeZero m := ⟨hm.ne'⟩
  rw [← Nat.card_congr (Equiv.ofBijective fibMap hbij), Complex.card_rootsOfUnity]

/-- Over any unbranched value `z ∉ Set.range a`, `wFun` maps the fiber onto `{ζ * w₀ | ζ^m = 1}`.
-/
theorem wFun_image_fiber_eq (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) {z w₀ : ℂ}
    (hz : z ∉ Set.range a) (hw₀ : w₀ ^ m = ∏ i : Fin N, (z - a i)) :
    wFun '' {P : SuperellipticSurface hm hN ha |
        zeta P = z ∧ P ∈ Set.range (affineIncl hm hN ha)} =
      {w : ℂ | ∃ ζ : rootsOfUnity m ℂ, ((ζ : ℂˣ) : ℂ) * w₀ = w} := by
  ext w; simp only [mem_image, mem_ofPred_eq]; constructor
  · rintro ⟨P, ⟨hzeta, q, rfl⟩, rfl⟩; rw [zeta_affineIncl] at hzeta
    obtain ⟨ζ, hζ⟩ := (TauCeti.pow_eq_pow_iff_exists_rootsOfUnity_smul hm.ne').1
      (by rw [hw₀, ← hzeta, ← mem_affineSuperelliptic.1 q.property] : w₀ ^ m = q.val.2 ^ m)
    exact ⟨ζ, by rw [← rootsOfUnity.smul_eq_mul, hζ, wFun_affineIncl]⟩
  · rintro ⟨ζ, rfl⟩
    refine ⟨affineIncl hm hN ha ⟨(⟨z, hz⟩, ζ • w₀), by
      rw [mem_affineSuperelliptic, rootsOfUnity.smul_pow]; exact hw₀⟩,
      ⟨zeta_affineIncl _, mem_range_self _⟩,
      (wFun_affineIncl _).trans (rootsOfUnity.smul_eq_mul ζ w₀)⟩

/-- `zetaSphereMap hm hN ha : SuperellipticSurface hm hN ha → OnePoint ℂ` has degree `m`. -/
theorem degree_zetaSphereMap (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) :
    TauCeti.RiemannSurface.degree (zetaSphereMap hm hN ha) = m := by
  let z : ℂ := inftyRadius a
  have hz : z ∉ Set.range a := fun ⟨i, hi⟩ ↦ by
    have : ‖a i‖ = inftyRadius a := by rw [hi]; simp [z, (inftyRadius_pos a).le]
    linarith [norm_add_two_lt_inftyRadius a i]
  rw [TauCeti.RiemannSurface.degree_eq_fiber_sum (zetaSphereMap hm hN ha) (z : OnePoint ℂ)]
  have hfib : ((zetaSphereMap hm hN ha) ⁻¹' {(z : OnePoint ℂ)}) =
      {P : SuperellipticSurface hm hN ha | zeta P = z ∧ P ∈ Set.range (affineIncl hm hN ha)} := by
    ext P; induction P using RiemannSurface.induction with
    | affineIncl q =>
      simp only [mem_preimage, mem_singleton_iff, zetaSphereMap_affineIncl, OnePoint.coe_eq_coe,
        mem_ofPred_eq, zeta_affineIncl, mem_range_self, and_true]
    | finiteBranchPt k =>
      simp only [mem_preimage, mem_singleton_iff, zetaSphereMap_finiteBranchPt,
        OnePoint.coe_eq_coe, mem_ofPred_eq, zeta_finiteBranchPt, mem_range,
        affineIncl_ne_finiteBranchPt, exists_false, and_false, iff_false]
      exact fun h ↦ hz ⟨k, h⟩
    | inftyPt α => simp [zetaSphereMap_inftyPt, OnePoint.infty_ne_coe]
  have hsum : ∑ P ∈ ((zetaSphereMap hm hN ha).finite_fiber (z : OnePoint ℂ)).toFinset,
      TauCeti.RiemannSurface.localMultiplicity (zetaSphereMap hm hN ha) P =
      ((zetaSphereMap hm hN ha).finite_fiber (z : OnePoint ℂ)).toFinset.card := by
    rw [Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hPm : P ∈ {P | zeta P = z ∧ P ∈ Set.range (affineIncl hm hN ha)} := by
      rw [← hfib]; exact ((zetaSphereMap hm hN ha).finite_fiber _).mem_toFinset.1 hP
    obtain ⟨q, rfl⟩ := hPm.2; exact localMultiplicity_zetaSphereMap_affineIncl q
  rw [hsum, ← Nat.card_eq_card_finite_toFinset, hfib, fiber_card_eq_m hm hN ha hz]

end Coordinates

end RiemannSurface

end
