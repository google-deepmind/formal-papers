module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Box2D
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Bivariate Iterated Partial Derivatives, Directional Differentials, and Taylor's Theorem

Reusable calculus API for real-valued bivariate functions `f : ℝ × ℝ → ℝ`, connecting iterated
coordinate partial derivatives `NumericalAnalysis.partialDeriv2D`, formal partial differentiation of
bivariate polynomials `MvPolynomial (Fin 2) ℝ`, `k`-th order directional differentials
`NumericalAnalysis.dirDiff2D`, centered bivariate Taylor polynomials
`NumericalAnalysis.taylorPoly2D`, and Courant–John Lagrange remainder and box-splitting formulas on
open neighborhoods of convex sets and `NumericalAnalysis.Box2D` domains, formalized under standard
Lean axioms.

## Main declarations

- `NumericalAnalysis.partialDeriv2D`, `NumericalAnalysis.partialDeriv2D_zero_zero`,
  `NumericalAnalysis.partialDeriv2D_fst_eq`, `NumericalAnalysis.partialDeriv2D_snd_eq`,
  `NumericalAnalysis.partialDeriv2D_mul_sep`, `NumericalAnalysis.partialDeriv2D_const_mul`,
  `NumericalAnalysis.partialDeriv2D_add`, `NumericalAnalysis.partialDeriv2D_sub`,
  `NumericalAnalysis.contDiffOn_partialDeriv2D`, `NumericalAnalysis.continuousOn_partialDeriv2D`,
  `NumericalAnalysis.partialDeriv2D_comm_iteratedDeriv`, `NumericalAnalysis.partialDeriv2D_comp`.
- `NumericalAnalysis.evalBivarPoly`, `NumericalAnalysis.contDiff_evalBivarPoly`,
  `NumericalAnalysis.continuous_evalBivarPoly`, `NumericalAnalysis.partialDeriv2D_evalBivarPoly`,
  `NumericalAnalysis.partialDeriv2D_evalBivarPoly_eq_zero_of_lt`.
- `NumericalAnalysis.dirDiff2D`, `NumericalAnalysis.abs_dirDiff2D_le_of_abs_le`,
  `NumericalAnalysis.iteratedDeriv_segment_eq_dirDiff2D`, `NumericalAnalysis.taylorPoly2D`,
  `NumericalAnalysis.contDiff_taylorPoly2D`, `NumericalAnalysis.continuous_taylorPoly2D`,
  `NumericalAnalysis.exists_bivariate_taylor_lagrange_remainder`,
  `NumericalAnalysis.exists_bivariate_taylor_split_on_box`.
- `NumericalAnalysis.partialDeriv2D_sq_mul_witness`,
  `NumericalAnalysis.partialDeriv2D_cubic_poly_vanish_witness`,
  `NumericalAnalysis.taylorPoly2D_quad_exact_witness`.

## References

* Bingwei Zhang, Thomas Chen, Kai Hormann, Chee Yap, *Bivariate range functions with superior
  convergence order*, arXiv:2604.14400 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology Interval ContDiff

namespace NumericalAnalysis

noncomputable section

/-! ### Part 1: Iterated bivariate partial derivatives (`partialDeriv2D`) -/

/-- Mixed partial derivative `∂^(i+j) f / (∂x^i ∂y^j)` of `f : ℝ × ℝ → ℝ` at `p : ℝ × ℝ`, defined
by differentiating `j` times in the second coordinate followed by `i` times in the first. -/
def partialDeriv2D (i j : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv i (fun x ↦ iteratedDeriv j (fun y ↦ f (x, y)) p.2) p.1

theorem partialDeriv2D_def (i j : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D i j f p =
      iteratedDeriv i (fun x ↦ iteratedDeriv j (fun y ↦ f (x, y)) p.2) p.1 := by rfl

/-- Order `(0, 0)` partial derivative evaluates to `f p`. -/
@[simp, grind =] theorem partialDeriv2D_zero_zero (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 0 0 f p = f p := by rw [partialDeriv2D_def]; simp

/-- Function-level identity `partialDeriv2D 0 0 f = f`. -/
theorem partialDeriv2D_zero_zero_fn (f : ℝ × ℝ → ℝ) : partialDeriv2D 0 0 f = f :=
  funext fun p ↦ partialDeriv2D_zero_zero f p

/-- Pure horizontal iterated derivative `partialDeriv2D i 0 f p`. -/
theorem partialDeriv2D_fst_eq (i : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D i 0 f p = iteratedDeriv i (fun x ↦ f (x, p.2)) p.1 := by
  rw [partialDeriv2D_def]; simp

/-- Pure vertical iterated derivative `partialDeriv2D 0 j f p`. -/
theorem partialDeriv2D_snd_eq (j : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 0 j f p = iteratedDeriv j (fun y ↦ f (p.1, y)) p.2 := by
  rw [partialDeriv2D_def]; simp

/-- First-order horizontal partial derivative `partialDeriv2D 1 0 f p`. -/
theorem partialDeriv2D_one_zero (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 1 0 f p = deriv (fun x ↦ f (x, p.2)) p.1 := by
  rw [partialDeriv2D_fst_eq, iteratedDeriv_one]

/-- First-order vertical partial derivative `partialDeriv2D 0 1 f p`. -/
theorem partialDeriv2D_zero_one (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 0 1 f p = deriv (fun y ↦ f (p.1, y)) p.2 := by
  rw [partialDeriv2D_snd_eq, iteratedDeriv_one]

/-- Separable product identity: for any `g, h : ℝ → ℝ` (with no smoothness assumptions required),
`partialDeriv2D i j (fun q ↦ g q.1 * h q.2) p = iteratedDeriv i g p.1 * iteratedDeriv j h p.2`. -/
theorem partialDeriv2D_mul_sep (i j : ℕ) (g h : ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D i j (fun q ↦ g q.1 * h q.2) p =
      iteratedDeriv i g p.1 * iteratedDeriv j h p.2 := by
  rw [partialDeriv2D_def, show (fun x ↦ iteratedDeriv j (fun y ↦ g x * h y) p.2) =
    fun x ↦ g x * iteratedDeriv j h p.2 from funext fun x ↦ iteratedDeriv_const_mul_field (g x) h]
  exact iteratedDeriv_mul_const_field g (iteratedDeriv j h p.2)

/-- Constant-multiple scaling of `partialDeriv2D` holds unconditionally for all `c : ℝ`. -/
theorem partialDeriv2D_const_mul (i j : ℕ) (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D i j (fun q ↦ c * f q) p = c * partialDeriv2D i j f p := by
  rw [partialDeriv2D_def, partialDeriv2D_def,
    show (fun x ↦ iteratedDeriv j (fun y ↦ c * f (x, y)) p.2) =
      fun x ↦ c * iteratedDeriv j (fun y ↦ f (x, y)) p.2 from
      funext fun x ↦ iteratedDeriv_const_mul_field c (fun y ↦ f (x, y))]
  exact iteratedDeriv_const_mul_field c _

/-- Negation commutes unconditionally with `partialDeriv2D`. -/
theorem partialDeriv2D_neg (i j : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D i j (fun q ↦ -f q) p = -partialDeriv2D i j f p := by
  simpa only [neg_one_mul] using partialDeriv2D_const_mul i j (-1) f p

private def pderivX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ f (x, p.2)) p.1

private def pderivY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun y ↦ f (p.1, y)) p.2

private lemma iteratedDeriv_snd_eq_iterate_pderivY (j : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedDeriv j (fun y ↦ f (p.1, y)) p.2 = (pderivY^[j] f) p := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply',
      show (iteratedDeriv j fun y ↦ f (p.1, y)) = fun y ↦ (pderivY^[j] f) (p.1, y) from
        funext fun y ↦ ih (p.1, y)]; rfl

private lemma iteratedDeriv_fst_eq_iterate_pderivX (i : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedDeriv i (fun x ↦ f (x, p.2)) p.1 = (pderivX^[i] f) p := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply',
      show (iteratedDeriv i fun x ↦ f (x, p.2)) = fun x ↦ (pderivX^[i] f) (x, p.2) from
        funext fun x ↦ ih (x, p.2)]; rfl

private lemma partialDeriv2D_eq_iterate (i j : ℕ) (f : ℝ × ℝ → ℝ) :
    partialDeriv2D i j f = pderivX^[i] (pderivY^[j] f) := by
  ext p; rw [partialDeriv2D_def,
    show (fun x ↦ iteratedDeriv j (fun y ↦ f (x, y)) p.2) = fun x ↦ (pderivY^[j] f) (x, p.2) from
      funext fun x ↦ iteratedDeriv_snd_eq_iterate_pderivY j f (x, p.2),
    iteratedDeriv_fst_eq_iterate_pderivX]

private lemma iteratedDeriv_comm_eq_iterate (i j : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedDeriv j (fun y ↦ iteratedDeriv i (fun x ↦ f (x, y)) p.1) p.2 =
      (pderivY^[j] (pderivX^[i] f)) p := by
  rw [show (fun y ↦ iteratedDeriv i (fun x ↦ f (x, y)) p.1) = fun y ↦ (pderivX^[i] f) (p.1, y) from
    funext fun y ↦ iteratedDeriv_fst_eq_iterate_pderivX i f (p.1, y),
    iteratedDeriv_snd_eq_iterate_pderivY]

private lemma eqOn_pderivX_of_isOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g : ℝ × ℝ → ℝ} (hfg : Set.EqOn f g Ω) : Set.EqOn (pderivX f) (pderivX g) Ω := fun _ hp ↦
  Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem ((hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp)
      fun _ hx ↦ hfg hx)

private lemma eqOn_pderivY_of_isOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g : ℝ × ℝ → ℝ} (hfg : Set.EqOn f g Ω) : Set.EqOn (pderivY f) (pderivY g) Ω := fun _ hp ↦
  Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem ((hΩ.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp)
      fun _ hy ↦ hfg hy)

private lemma eqOn_iterate_pderivX_of_isOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (i : ℕ) {f g : ℝ × ℝ → ℝ} (hfg : Set.EqOn f g Ω) :
    Set.EqOn (pderivX^[i] f) (pderivX^[i] g) Ω := by
  induction i with
  | zero => exact hfg
  | succ i ih => intro p hp; simpa only [Function.iterate_succ_apply'] using
      eqOn_pderivX_of_isOpen hΩ ih hp

private lemma eqOn_iterate_pderivY_of_isOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (j : ℕ) {f g : ℝ × ℝ → ℝ} (hfg : Set.EqOn f g Ω) :
    Set.EqOn (pderivY^[j] f) (pderivY^[j] g) Ω := by
  induction j with
  | zero => exact hfg
  | succ j ih => intro p hp; simpa only [Function.iterate_succ_apply'] using
      eqOn_pderivY_of_isOpen hΩ ih hp

/-- Local congruence: if `f` and `g` agree on an open set `Ω`, all mixed partial derivatives
`partialDeriv2D i j f` and `partialDeriv2D i j g` agree on `Ω`. -/
theorem partialDeriv2D_congr_of_isOpen {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g : ℝ × ℝ → ℝ} (hfg : Set.EqOn f g Ω) (i j : ℕ) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialDeriv2D i j f p = partialDeriv2D i j g p := by
  rw [partialDeriv2D_eq_iterate, partialDeriv2D_eq_iterate]
  exact eqOn_iterate_pderivX_of_isOpen hΩ i (eqOn_iterate_pderivY_of_isOpen hΩ j hfg) hp

private lemma pderivX_eq_fderiv_of_differentiableAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) : pderivX f p = fderiv ℝ f p (1, 0) :=
  (hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

private lemma pderivY_eq_fderiv_of_differentiableAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) : pderivY f p = fderiv ℝ f p (0, 1) :=
  (hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

private lemma contDiffOn_fderiv_apply_of_isOpen {k : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f Ω) (v : ℝ × ℝ) :
    ContDiffOn ℝ (k : ℕ) (fun p ↦ fderiv ℝ f p v) Ω := by
  have hfw := hf.fderivWithin hΩ.uniqueDiffOn (m := (k : ℕ)) (by norm_cast)
  refine ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hfw).congr fun p hp ↦ ?_
  simp [Function.comp_apply, fderivWithin_of_isOpen hΩ hp]

private lemma contDiffOn_pderivX {k : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f Ω) : ContDiffOn ℝ (k : ℕ) (pderivX f) Ω :=
  (contDiffOn_fderiv_apply_of_isOpen hΩ hf (1, 0)).congr fun _ hp ↦
    pderivX_eq_fderiv_of_differentiableAt
      ((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by positivity))

private lemma contDiffOn_pderivY {k : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (k + 1 : ℕ) f Ω) : ContDiffOn ℝ (k : ℕ) (pderivY f) Ω :=
  (contDiffOn_fderiv_apply_of_isOpen hΩ hf (0, 1)).congr fun _ hp ↦
    pderivY_eq_fderiv_of_differentiableAt
      ((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by positivity))

private lemma contDiffOn_iterate_pderivX {i m : ℕ} (hi : i ≤ m) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) :
    ContDiffOn ℝ ((m - i : ℕ)) (pderivX^[i] f) Ω := by
  induction i generalizing m with
  | zero => simpa using hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_pderivX hΩ
      (by simpa [show m - i = m - (i + 1) + 1 by omega] using ih (Nat.le_of_succ_le hi) hf)

private lemma contDiffOn_iterate_pderivY {j m : ℕ} (hj : j ≤ m) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) :
    ContDiffOn ℝ ((m - j : ℕ)) (pderivY^[j] f) Ω := by
  induction j generalizing m with
  | zero => simpa using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_pderivY hΩ
      (by simpa [show m - j = m - (j + 1) + 1 by omega] using ih (Nat.le_of_succ_le hj) hf)

/-- Smoothness of `partialDeriv2D`: if `f` is `C^m` on an open set `Ω ⊆ ℝ × ℝ` and `i + j ≤ m`,
then `partialDeriv2D i j f` is `C^(m - (i + j))` on `Ω`. -/
theorem contDiffOn_partialDeriv2D {i j m : ℕ} (hij : i + j ≤ m) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) :
    ContDiffOn ℝ ((m - (i + j) : ℕ)) (partialDeriv2D i j f) Ω := by
  rw [partialDeriv2D_eq_iterate]
  simpa [show m - j - i = m - (i + j) by omega] using
    contDiffOn_iterate_pderivX (i := i) (m := m - j) (by omega) hΩ
      (contDiffOn_iterate_pderivY (j := j) (m := m) (by omega) hΩ hf)

/-- Continuity of `partialDeriv2D`: if `f` is `C^m` on an open set `Ω ⊆ ℝ × ℝ` and `i + j ≤ m`,
then `partialDeriv2D i j f` is continuous on `Ω`. -/
theorem continuousOn_partialDeriv2D {i j m : ℕ} (hij : i + j ≤ m) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) :
    ContinuousOn (partialDeriv2D i j f) Ω :=
  (contDiffOn_partialDeriv2D hij hΩ hf).continuousOn

private lemma pderivX_pderivY_comm_single {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (2 : ℕ) f Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    pderivX (pderivY f) p = pderivY (pderivX f) p := by
  have hfat : ContDiffAt ℝ (2 : ℕ) f p := hf.contDiffAt (hΩ.mem_nhds hp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hfat.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  have hclm_y := (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp p hfd.hasFDerivAt
  have hclm_x := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp p hfd.hasFDerivAt
  have heqY : Set.EqOn (pderivY f)
      (⇑(ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)) ∘ fderiv ℝ f) Ω := fun _ hq ↦
    pderivY_eq_fderiv_of_differentiableAt
      ((hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt two_ne_zero)
  have heqX : Set.EqOn (pderivX f)
      (⇑(ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) ∘ fderiv ℝ f) Ω := fun _ hq ↦
    pderivX_eq_fderiv_of_differentiableAt
      ((hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt two_ne_zero)
  rw [eqOn_pderivX_of_isOpen hΩ heqY hp,
    pderivX_eq_fderiv_of_differentiableAt hclm_y.differentiableAt, hclm_y.fderiv,
    eqOn_pderivY_of_isOpen hΩ heqX hp,
    pderivY_eq_fderiv_of_differentiableAt hclm_x.differentiableAt, hclm_x.fderiv]
  exact (hfat.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma pderivX_comm_iterate_pderivY {j m : ℕ} (hj : 1 + j ≤ m) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) :
    Set.EqOn (pderivX (pderivY^[j] f)) (pderivY^[j] (pderivX f)) Ω := by
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro p hp; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hs : ContDiffOn ℝ (2 : ℕ) (pderivY^[j] f) Ω :=
      (contDiffOn_iterate_pderivY (by omega) hΩ hf).of_le (by norm_cast; omega)
    rw [pderivX_pderivY_comm_single hΩ hs hp]
    exact eqOn_pderivY_of_isOpen hΩ (ih (by omega)) hp

private lemma iterate_pderivX_comm_iterate_pderivY {i j m : ℕ} (hij : i + j ≤ m)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) :
    Set.EqOn (pderivX^[i] (pderivY^[j] f)) (pderivY^[j] (pderivX^[i] f)) Ω := by
  induction i with
  | zero => intro _ _; rfl
  | succ i ih =>
    intro p hp; rw [Function.iterate_succ_apply']
    rw [eqOn_pderivX_of_isOpen hΩ (ih (by omega)) hp,
      pderivX_comm_iterate_pderivY (by omega) hΩ (contDiffOn_iterate_pderivX (by omega) hΩ hf) hp,
      ← Function.iterate_succ_apply' pderivX i f]

/-- Clairaut–Schwarz mixed-partial commutation: if `f` is `C^m` on an open set `Ω` and `i + j ≤ m`,
differentiating `j` times in `y` then `i` times in `x` equals differentiating `i` times in `x`
then `j` times in `y` at every `p ∈ Ω`. -/
theorem partialDeriv2D_comm_iteratedDeriv {i j m : ℕ} (hij : i + j ≤ m) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialDeriv2D i j f p =
      iteratedDeriv j (fun y ↦ iteratedDeriv i (fun x ↦ f (x, y)) p.1) p.2 := by
  rw [partialDeriv2D_eq_iterate, iteratedDeriv_comm_eq_iterate]
  exact iterate_pderivX_comm_iterate_pderivY hij hΩ hf hp

/-- Composition law for mixed partial derivatives: if `f` is `C^m` on an open set `Ω` and
`i₁ + i₂ + (j₁ + j₂) ≤ m`, then applying `partialDeriv2D i₁ j₁` to `partialDeriv2D i₂ j₂ f`
equals `partialDeriv2D (i₁ + i₂) (j₁ + j₂) f` at every `p ∈ Ω`. -/
theorem partialDeriv2D_comp {i₁ j₁ i₂ j₂ m : ℕ} (hij : i₁ + i₂ + (j₁ + j₂) ≤ m)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialDeriv2D i₁ j₁ (partialDeriv2D i₂ j₂ f) p =
      partialDeriv2D (i₁ + i₂) (j₁ + j₂) f p := by
  rw [partialDeriv2D_eq_iterate, partialDeriv2D_eq_iterate, partialDeriv2D_eq_iterate]
  have hh := contDiffOn_iterate_pderivY (j := j₂) (m := m) (by omega) hΩ hf
  have hcomm := (iterate_pderivX_comm_iterate_pderivY (i := i₂) (j := j₁) (by omega) hΩ hh).symm
  rw [eqOn_iterate_pderivX_of_isOpen hΩ i₁ hcomm hp,
    ← Function.iterate_add_apply, ← Function.iterate_add_apply]

/-- Additivity of `partialDeriv2D` for `C^m` functions on an open set `Ω` when `i + j ≤ m`. -/
theorem partialDeriv2D_add {i j m : ℕ} (hij : i + j ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) (hg : ContDiffOn ℝ (m : ℕ) g Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialDeriv2D i j (fun q ↦ f q + g q) p =
      partialDeriv2D i j f p + partialDeriv2D i j g p := by
  rw [partialDeriv2D_def, partialDeriv2D_def, partialDeriv2D_def]
  have hmem_x : {x : ℝ | (x, p.2) ∈ Ω} ∈ 𝓝 p.1 :=
    (hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
  have hev : (fun x ↦ iteratedDeriv j (fun y ↦ f (x, y) + g (x, y)) p.2) =ᶠ[𝓝 p.1]
      fun x ↦ iteratedDeriv j (fun y ↦ f (x, y)) p.2 +
        iteratedDeriv j (fun y ↦ g (x, y)) p.2 := by
    filter_upwards [hmem_x] with x hx
    have hemb : ContDiff ℝ (j : ℕ) (fun y : ℝ ↦ (x, y)) := contDiff_const.prodMk contDiff_id
    have hj_le : (j : ℕ∞ω) ≤ (m : ℕ∞ω) := by norm_cast; omega
    exact iteratedDeriv_fun_add
      (((hf.contDiffAt (hΩ.mem_nhds hx)).of_le hj_le).comp p.2 hemb.contDiffAt)
      (((hg.contDiffAt (hΩ.mem_nhds hx)).of_le hj_le).comp p.2 hemb.contDiffAt)
  rw [hev.iteratedDeriv_eq i]
  have hemb_x : ContDiff ℝ (i : ℕ) (fun x : ℝ ↦ (x, p.2)) := contDiff_id.prodMk contDiff_const
  have hi_le : (i : ℕ∞ω) ≤ ((m - (0 + j) : ℕ) : ℕ∞ω) := by norm_cast; omega
  have hslice : ∀ {h : ℝ × ℝ → ℝ}, ContDiffOn ℝ (m : ℕ) h Ω →
      ContDiffAt ℝ i (fun x ↦ iteratedDeriv j (fun y ↦ h (x, y)) p.2) p.1 := fun hh ↦ by
    have hc := (contDiffOn_partialDeriv2D (i := 0) (j := j) (by omega) hΩ hh).contDiffAt
      (hΩ.mem_nhds hp)
    simpa [Function.comp_def, partialDeriv2D_snd_eq] using
      (hc.of_le hi_le).comp p.1 hemb_x.contDiffAt
  exact iteratedDeriv_fun_add (hslice hf) (hslice hg)

/-- Subtraction linearity of `partialDeriv2D` for `C^m` functions on an open set `Ω` when
`i + j ≤ m`. -/
theorem partialDeriv2D_sub {i j m : ℕ} (hij : i + j ≤ m) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) (hg : ContDiffOn ℝ (m : ℕ) g Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialDeriv2D i j (fun q ↦ f q - g q) p =
      partialDeriv2D i j f p - partialDeriv2D i j g p := by
  rw [show (fun q ↦ f q - g q) = fun q ↦ f q + -g q from funext fun q ↦ sub_eq_add_neg (f q) (g q),
    partialDeriv2D_add hij hΩ hf hg.neg hp, partialDeriv2D_neg, sub_eq_add_neg]

/-! ### Part 2: Formal polynomial bridge (`MvPolynomial (Fin 2) ℝ`) -/

/-- Evaluation of a bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` at `p : ℝ × ℝ`. -/
def evalBivarPoly (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![p.1, p.2] P

theorem evalBivarPoly_def (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    evalBivarPoly P p = MvPolynomial.eval ![p.1, p.2] P := by rfl

@[simp, grind =] theorem evalBivarPoly_C (c : ℝ) (p : ℝ × ℝ) :
    evalBivarPoly (MvPolynomial.C c) p = c := by rw [evalBivarPoly_def, MvPolynomial.eval_C]

@[simp, grind =] theorem evalBivarPoly_zero (p : ℝ × ℝ) : evalBivarPoly 0 p = 0 := by
  rw [evalBivarPoly_def, map_zero]

@[simp, grind =] theorem evalBivarPoly_one (p : ℝ × ℝ) : evalBivarPoly 1 p = 1 := by
  rw [evalBivarPoly_def, map_one]

@[simp, grind =] theorem evalBivarPoly_X_zero (p : ℝ × ℝ) :
    evalBivarPoly (MvPolynomial.X 0) p = p.1 := by
  rw [evalBivarPoly_def, MvPolynomial.eval_X, Matrix.cons_val_zero]

@[simp, grind =] theorem evalBivarPoly_X_one (p : ℝ × ℝ) :
    evalBivarPoly (MvPolynomial.X 1) p = p.2 := by
  rw [evalBivarPoly_def, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

@[simp, grind =] theorem evalBivarPoly_add (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    evalBivarPoly (P + Q) p = evalBivarPoly P p + evalBivarPoly Q p := by
  rw [evalBivarPoly_def, evalBivarPoly_def, evalBivarPoly_def, map_add]

@[simp, grind =] theorem evalBivarPoly_mul (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    evalBivarPoly (P * Q) p = evalBivarPoly P p * evalBivarPoly Q p := by
  rw [evalBivarPoly_def, evalBivarPoly_def, evalBivarPoly_def, map_mul]

/-- Every bivariate polynomial evaluation `evalBivarPoly P` is smooth (`ContDiff ℝ m` for all
`m : ℕ∞ω`). -/
theorem contDiff_evalBivarPoly (P : MvPolynomial (Fin 2) ℝ) {m : ℕ∞ω} :
    ContDiff ℝ m (evalBivarPoly P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show evalBivarPoly (MvPolynomial.C a) = fun _ ↦ a from funext fun _ ↦ by simp]
    exact contDiff_const
  | add P Q hP hQ =>
    rw [show evalBivarPoly (P + Q) = fun p ↦ evalBivarPoly P p + evalBivarPoly Q p from
      funext fun _ ↦ by simp]
    exact hP.add hQ
  | mul_X P idx hP =>
    have hidx : idx = 0 ∨ idx = 1 := by fin_cases idx <;> simp
    rcases hidx with rfl | rfl
    · rw [show evalBivarPoly (P * MvPolynomial.X 0) = fun p ↦ evalBivarPoly P p * p.1 from
        funext fun _ ↦ by simp]
      exact hP.mul contDiff_fst
    · rw [show evalBivarPoly (P * MvPolynomial.X 1) = fun p ↦ evalBivarPoly P p * p.2 from
        funext fun _ ↦ by simp]
      exact hP.mul contDiff_snd

/-- Continuity of `evalBivarPoly P` on `ℝ × ℝ`. -/
theorem continuous_evalBivarPoly (P : MvPolynomial (Fin 2) ℝ) : Continuous (evalBivarPoly P) :=
  (contDiff_evalBivarPoly P (m := (0 : ℕ))).continuous

private lemma hasDerivAt_evalBivarPoly_fst (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun x ↦ evalBivarPoly P (x, p.2)) (pderivX (evalBivarPoly P) p) p.1 :=
  (((contDiff_evalBivarPoly P (m := (1 : ℕ))).comp
    (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1).hasDerivAt

private lemma hasDerivAt_evalBivarPoly_snd (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun y ↦ evalBivarPoly P (p.1, y)) (pderivY (evalBivarPoly P) p) p.2 :=
  (((contDiff_evalBivarPoly P (m := (1 : ℕ))).comp
    (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero p.2).hasDerivAt

private lemma pderivX_evalBivarPoly (P : MvPolynomial (Fin 2) ℝ) :
    pderivX (evalBivarPoly P) = evalBivarPoly (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => ext p; simp [pderivX]
  | add P Q hP hQ =>
    ext p; simp only [pderivX, evalBivarPoly_add, map_add]
    rw [← congrFun hP p, ← congrFun hQ p]
    exact ((hasDerivAt_evalBivarPoly_fst P p).add (hasDerivAt_evalBivarPoly_fst Q p)).deriv
  | mul_X P idx hP =>
    ext p; have hdP := congrFun hP p ▸ hasDerivAt_evalBivarPoly_fst P p
    have hidx : idx = 0 ∨ idx = 1 := by fin_cases idx <;> simp
    rcases hidx with rfl | rfl
    · simp only [pderivX, evalBivarPoly_mul, evalBivarPoly_X_zero, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, mul_one, evalBivarPoly_add]
      simpa only [mul_one, Prod.mk.eta] using (hdP.fun_mul (hasDerivAt_id' p.1)).deriv
    · simp only [pderivX, evalBivarPoly_mul, evalBivarPoly_X_one, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero]
      exact (hdP.mul_const p.2).deriv

private lemma pderivY_evalBivarPoly (P : MvPolynomial (Fin 2) ℝ) :
    pderivY (evalBivarPoly P) = evalBivarPoly (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => ext p; simp [pderivY]
  | add P Q hP hQ =>
    ext p; simp only [pderivY, evalBivarPoly_add, map_add]
    rw [← congrFun hP p, ← congrFun hQ p]
    exact ((hasDerivAt_evalBivarPoly_snd P p).add (hasDerivAt_evalBivarPoly_snd Q p)).deriv
  | mul_X P idx hP =>
    ext p; have hdP := congrFun hP p ▸ hasDerivAt_evalBivarPoly_snd P p
    have hidx : idx = 0 ∨ idx = 1 := by fin_cases idx <;> simp
    rcases hidx with rfl | rfl
    · simp only [pderivY, evalBivarPoly_mul, evalBivarPoly_X_zero, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero]
      exact (hdP.mul_const p.1).deriv
    · simp only [pderivY, evalBivarPoly_mul, evalBivarPoly_X_one, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, mul_one, evalBivarPoly_add]
      simpa only [mul_one, Prod.mk.eta] using (hdP.fun_mul (hasDerivAt_id' p.2)).deriv

private lemma iterate_pderivX_evalBivarPoly (i : ℕ) (P : MvPolynomial (Fin 2) ℝ) :
    pderivX^[i] (evalBivarPoly P) = evalBivarPoly ((MvPolynomial.pderiv 0)^[i] P) := by
  induction i generalizing P with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pderivX_evalBivarPoly, ih]

private lemma iterate_pderivY_evalBivarPoly (j : ℕ) (P : MvPolynomial (Fin 2) ℝ) :
    pderivY^[j] (evalBivarPoly P) = evalBivarPoly ((MvPolynomial.pderiv 1)^[j] P) := by
  induction j generalizing P with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pderivY_evalBivarPoly, ih]

/-- Compatibility between analytic `partialDeriv2D` and formal algebraic `MvPolynomial.pderiv` on
`MvPolynomial (Fin 2) ℝ`. -/
theorem partialDeriv2D_evalBivarPoly (i j : ℕ) (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    partialDeriv2D i j (evalBivarPoly P) p =
      evalBivarPoly ((MvPolynomial.pderiv 0)^[i] ((MvPolynomial.pderiv 1)^[j] P)) p := by
  rw [partialDeriv2D_eq_iterate, iterate_pderivY_evalBivarPoly, iterate_pderivX_evalBivarPoly]

private lemma exists_coeff_ne_zero_of_iterate_pderiv {idx : Fin 2} (k : ℕ)
    {Q : MvPolynomial (Fin 2) ℝ} {m : Fin 2 →₀ ℕ}
    (hm : ((MvPolynomial.pderiv idx)^[k] Q).coeff m ≠ 0) :
    ∃ m' : Fin 2 →₀ ℕ, Q.coeff m' ≠ 0 ∧ m'.sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + k := by
  induction k generalizing Q m with
  | zero => exact ⟨m, hm, by omega⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv] at hm
    obtain ⟨m₂, hm₂, hdeg₂⟩ := ih (left_ne_zero_of_mul hm)
    refine ⟨m₂, hm₂, ?_⟩
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      at hdeg₂
    omega

/-- Vanishing of partial derivatives above total degree: if `P.totalDegree < i + j`, then
`partialDeriv2D i j (evalBivarPoly P) p = 0` at every `p : ℝ × ℝ`. -/
theorem partialDeriv2D_evalBivarPoly_eq_zero_of_lt {i j : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.totalDegree < i + j) (p : ℝ × ℝ) :
    partialDeriv2D i j (evalBivarPoly P) p = 0 := by
  rw [partialDeriv2D_evalBivarPoly]
  suffices hzero : (MvPolynomial.pderiv 0)^[i] ((MvPolynomial.pderiv 1)^[j] P) = 0 by
    rw [hzero, evalBivarPoly_zero]
  ext m; rw [show (0 : MvPolynomial (Fin 2) ℝ).coeff m = 0 by simp]
  by_contra hne
  obtain ⟨m₁, hm₁, hdeg₁⟩ := exists_coeff_ne_zero_of_iterate_pderiv i hne
  obtain ⟨m₂, hm₂, hdeg₂⟩ := exists_coeff_ne_zero_of_iterate_pderiv j hm₁
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm₂)
  omega

/-! ### Part 3: Directional differentials, Taylor polynomials, and Courant–John remainder -/

/-- `k`-th directional differential `(h.1 ∂_x + h.2 ∂_y)^k f(p)` of `f : ℝ × ℝ → ℝ` at `p` along
displacement `h = (h.1, h.2) : ℝ × ℝ`. -/
def dirDiff2D (k : ℕ) (f : ℝ × ℝ → ℝ) (p h : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℝ) * h.1 ^ (k - j) * h.2 ^ j * partialDeriv2D (k - j) j f p

theorem dirDiff2D_def (k : ℕ) (f : ℝ × ℝ → ℝ) (p h : ℝ × ℝ) :
    dirDiff2D k f p h = ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * h.1 ^ (k - j) * h.2 ^ j * partialDeriv2D (k - j) j f p := by rfl

/-- Order-`0` directional differential equals `f p`. -/
@[simp, grind =] theorem dirDiff2D_zero (f : ℝ × ℝ → ℝ) (p h : ℝ × ℝ) :
    dirDiff2D 0 f p h = f p := by rw [dirDiff2D_def]; simp

/-- Order-`1` directional differential `h.1 * f^(1,0)(p) + h.2 * f^(0,1)(p)`. -/
theorem dirDiff2D_one (f : ℝ × ℝ → ℝ) (p h : ℝ × ℝ) :
    dirDiff2D 1 f p h = h.1 * partialDeriv2D 1 0 f p + h.2 * partialDeriv2D 0 1 f p := by
  rw [dirDiff2D_def, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- For `1 ≤ k`, `dirDiff2D k f p 0 = 0` unconditionally. -/
theorem dirDiff2D_zero_right {k : ℕ} (hk : 1 ≤ k) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dirDiff2D k f p 0 = 0 := by
  rw [dirDiff2D_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [zero_pow (show k ≠ 0 by omega)]
  · simp [zero_pow hj0]

/-- Magnitude bound on `dirDiff2D k f p h` when `|h.1| ≤ r` and `|h.2| ≤ r` (`0 ≤ r`). -/
theorem abs_dirDiff2D_le_of_abs_le {k : ℕ} {f : ℝ × ℝ → ℝ} {p h : ℝ × ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hx : |h.1| ≤ r) (hy : |h.2| ≤ r) :
    |dirDiff2D k f p h| ≤
      r ^ k * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * |partialDeriv2D (k - j) j f p| := by
  rw [dirDiff2D_def, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (0 : ℝ) ≤ (Nat.choose k j : ℝ) := Nat.cast_nonneg _
  have hpow1 : |h.1 ^ (k - j)| ≤ r ^ (k - j) :=
    abs_pow h.1 (k - j) ▸ pow_le_pow_left₀ (abs_nonneg h.1) hx (k - j)
  have hpow2 : |h.2 ^ j| ≤ r ^ j := abs_pow h.2 j ▸ pow_le_pow_left₀ (abs_nonneg h.2) hy j
  have hprod : |h.1 ^ (k - j)| * |h.2 ^ j| ≤ r ^ k := by
    calc |h.1 ^ (k - j)| * |h.2 ^ j| ≤ r ^ (k - j) * r ^ j :=
          mul_le_mul hpow1 hpow2 (abs_nonneg _) (pow_nonneg hr _)
      _ = r ^ k := by rw [← pow_add, Nat.sub_add_cancel hj_le]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hchoose,
    show (Nat.choose k j : ℝ) * |h.1 ^ (k - j)| * |h.2 ^ j| * |partialDeriv2D (k - j) j f p| =
      (|h.1 ^ (k - j)| * |h.2 ^ j|) * ((Nat.choose k j : ℝ) * |partialDeriv2D (k - j) j f p|)
      by ring]
  exact mul_le_mul_of_nonneg_right hprod (mul_nonneg hchoose (abs_nonneg _))

private lemma hasDerivAt_segment_single {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g Ω) {u h : ℝ × ℝ} {t₀ : ℝ}
    (ht₀ : u + t₀ • h ∈ Ω) :
    HasDerivAt (fun t : ℝ ↦ g (u + t • h))
      (h.1 * pderivX g (u + t₀ • h) + h.2 * pderivY g (u + t₀ • h)) t₀ := by
  have hg_diff : DifferentiableAt ℝ g (u + t₀ • h) :=
    (hg.contDiffAt (hΩ.mem_nhds ht₀)).differentiableAt one_ne_zero
  have hseg : HasDerivAt (fun t : ℝ ↦ u + t • h) h t₀ := by
    simpa only [one_smul] using ((hasDerivAt_id' t₀).smul_const h).const_add u
  set L := fderiv ℝ g (u + t₀ • h)
  have hcomp := hg_diff.hasFDerivAt.comp_hasDerivAt t₀ hseg
  have hlin : L h = h.1 * pderivX g (u + t₀ • h) + h.2 * pderivY g (u + t₀ • h) := by
    rw [pderivX_eq_fderiv_of_differentiableAt hg_diff,
      pderivY_eq_fderiv_of_differentiableAt hg_diff]
    change L h = h.1 * L (1, 0) + h.2 * L (0, 1)
    conv_lhs => rw [show h = h.1 • ((1, 0) : ℝ × ℝ) + h.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rwa [hlin] at hcomp

/-- Segment chain rule: for `f` of class `C^k` on an open set `Ω ⊆ ℝ × ℝ` and `u + t₀ • h ∈ Ω`,
the `k`-th univariate derivative of `t ↦ f (u + t • h)` at `t₀` equals
`dirDiff2D k f (u + t₀ • h) h`. -/
theorem iteratedDeriv_segment_eq_dirDiff2D {k : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (k : ℕ) f Ω) {u h : ℝ × ℝ} {t₀ : ℝ}
    (ht₀ : u + t₀ • h ∈ Ω) :
    iteratedDeriv k (fun t : ℝ ↦ f (u + t • h)) t₀ = dirDiff2D k f (u + t₀ • h) h := by
  induction k generalizing t₀ with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hmem : {t : ℝ | u + t • h ∈ Ω} ∈ 𝓝 t₀ :=
      (hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds ht₀
    have hev : (iteratedDeriv k fun t : ℝ ↦ f (u + t • h)) =ᶠ[𝓝 t₀]
        fun t ↦ dirDiff2D k f (u + t • h) h :=
      Filter.eventually_of_mem hmem fun _ ht ↦ ih (hf.of_le (by norm_cast; omega)) ht
    rw [hev.deriv_eq]
    have hsum_deriv : HasDerivAt (fun t : ℝ ↦ dirDiff2D k f (u + t • h) h)
        (∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℝ) * h.1 ^ (k - j) * h.2 ^ j) *
          (h.1 * partialDeriv2D (k - j + 1) j f (u + t₀ • h) +
            h.2 * partialDeriv2D (k - j) (j + 1) f (u + t₀ • h))) t₀ := by
      rw [funext fun t ↦ dirDiff2D_def k f (u + t • h) h]
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hgj : ContDiffOn ℝ (1 : ℕ) (partialDeriv2D (k - j) j f) Ω := by
        simpa [show k + 1 - (k - j + j) = 1 by omega] using
          contDiffOn_partialDeriv2D (i := k - j) (j := j) (m := k + 1) (by omega) hΩ hf
      have hstep := hasDerivAt_segment_single hΩ hgj ht₀
      have hpx : pderivX (partialDeriv2D (k - j) j f) (u + t₀ • h) =
          partialDeriv2D (k - j + 1) j f (u + t₀ • h) := by
        simpa [partialDeriv2D_one_zero, pderivX, Nat.add_comm 1 (k - j)] using
          partialDeriv2D_comp (i₁ := 1) (j₁ := 0) (i₂ := k - j) (j₂ := j) (by omega) hΩ hf ht₀
      have hpy : pderivY (partialDeriv2D (k - j) j f) (u + t₀ • h) =
          partialDeriv2D (k - j) (j + 1) f (u + t₀ • h) := by
        simpa [partialDeriv2D_zero_one, pderivY, Nat.add_comm 1 j] using
          partialDeriv2D_comp (i₁ := 0) (j₁ := 1) (i₂ := k - j) (j₂ := j) (by omega) hΩ hf ht₀
      rw [hpx, hpy] at hstep
      simpa only [mul_assoc] using hstep.const_mul ((Nat.choose k j : ℝ) * h.1 ^ (k - j) * h.2 ^ j)
    rw [hsum_deriv.deriv, dirDiff2D_def]
    set q := u + t₀ • h
    have hsplit : (∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℝ) * h.1 ^ (k - j) * h.2 ^ j) *
          (h.1 * partialDeriv2D (k - j + 1) j f q + h.2 * partialDeriv2D (k - j) (j + 1) f q)) =
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * h.1 ^ (k + 1 - j) * h.2 ^ j * partialDeriv2D (k + 1 - j) j f q) +
        (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * h.1 ^ (k - j) * h.2 ^ (j + 1) *
          partialDeriv2D (k - j) (j + 1) f q) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k - j + 1 = k + 1 - j := by omega
      rw [hsub, show h.1 ^ (k + 1 - j) = h.1 ^ (k - j) * h.1 by rw [← hsub, pow_succ],
        pow_succ h.2 j]; ring
    rw [hsplit,
      Finset.sum_range_succ' (fun j ↦ (Nat.choose k j : ℝ) * h.1 ^ (k + 1 - j) * h.2 ^ j *
        partialDeriv2D (k + 1 - j) j f q),
      Finset.sum_range_succ (fun j ↦ (Nat.choose k j : ℝ) * h.1 ^ (k - j) * h.2 ^ (j + 1) *
        partialDeriv2D (k - j) (j + 1) f q),
      Finset.sum_range_succ' (fun j ↦ (Nat.choose (k + 1) j : ℝ) * h.1 ^ (k + 1 - j) *
        h.2 ^ j * partialDeriv2D (k + 1 - j) j f q),
      Finset.sum_range_succ (fun j ↦ (Nat.choose (k + 1) (j + 1) : ℝ) *
        h.1 ^ (k + 1 - (j + 1)) * h.2 ^ (j + 1) * partialDeriv2D (k + 1 - (j + 1)) (j + 1) f q)]
    have hmid : (∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ℝ) * h.1 ^ (k + 1 - (j + 1)) *
          h.2 ^ (j + 1) * partialDeriv2D (k + 1 - (j + 1)) (j + 1) f q) +
        (∑ j ∈ Finset.range k, (Nat.choose k j : ℝ) * h.1 ^ (k - j) * h.2 ^ (j + 1) *
          partialDeriv2D (k - j) (j + 1) f q) =
        ∑ j ∈ Finset.range k, (Nat.choose (k + 1) (j + 1) : ℝ) * h.1 ^ (k + 1 - (j + 1)) *
          h.2 ^ (j + 1) * partialDeriv2D (k + 1 - (j + 1)) (j + 1) f q := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
      Nat.sub_self, pow_zero, one_mul, mul_one]
    linarith [hmid]

/-- Centered `n`-th degree bivariate Taylor polynomial of `f : ℝ × ℝ → ℝ` about `u` evaluated at
`p : ℝ × ℝ`. -/
def taylorPoly2D (n : ℕ) (f : ℝ × ℝ → ℝ) (u p : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹) * dirDiff2D k f u (p - u)

theorem taylorPoly2D_def (n : ℕ) (f : ℝ × ℝ → ℝ) (u p : ℝ × ℝ) :
    taylorPoly2D n f u p =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹) * dirDiff2D k f u (p - u) := by rfl

/-- Order-`0` bivariate Taylor polynomial equals the constant `f u`. -/
@[simp, grind =] theorem taylorPoly2D_zero (f : ℝ × ℝ → ℝ) (u p : ℝ × ℝ) :
    taylorPoly2D 0 f u p = f u := by rw [taylorPoly2D_def]; simp

/-- Evaluating `taylorPoly2D n f u` at the expansion center `u` yields `f u`. -/
@[simp, grind =] theorem taylorPoly2D_self (n : ℕ) (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    taylorPoly2D n f u u = f u := by
  rw [taylorPoly2D_def, Finset.sum_range_succ', sub_self, Finset.sum_eq_zero fun k _ ↦ by
    rw [dirDiff2D_zero_right (Nat.succ_le_succ (Nat.zero_le k)), mul_zero] ]
  simp

/-- Explicit formula for the linear bivariate Taylor polynomial `taylorPoly2D 1 f u p`. -/
theorem taylorPoly2D_one (f : ℝ × ℝ → ℝ) (u p : ℝ × ℝ) :
    taylorPoly2D 1 f u p =
      f u + (p.1 - u.1) * partialDeriv2D 1 0 f u + (p.2 - u.2) * partialDeriv2D 0 1 f u := by
  rw [taylorPoly2D_def, Finset.sum_range_succ, Finset.sum_range_one, dirDiff2D_zero, dirDiff2D_one]
  simp [add_assoc]

/-- Smoothness of `p ↦ taylorPoly2D n f u p` holds unconditionally for any function `f`. -/
theorem contDiff_taylorPoly2D (n : ℕ) (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) {m : ℕ∞ω} :
    ContDiff ℝ m (taylorPoly2D n f u) := by
  have hfn : taylorPoly2D n f u = fun p : ℝ × ℝ ↦
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹) * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (p.1 - u.1) ^ (k - j) * (p.2 - u.2) ^ j *
          partialDeriv2D (k - j) j f u := funext fun p ↦ by simp [taylorPoly2D_def, dirDiff2D_def]
  rw [hfn]
  refine ContDiff.sum fun k _ ↦ contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
  exact ((contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow (k - j))).mul
    ((contDiff_snd.sub contDiff_const).pow j)).mul contDiff_const

/-- Continuity of `p ↦ taylorPoly2D n f u p` holds unconditionally for any function `f`. -/
theorem continuous_taylorPoly2D (n : ℕ) (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    Continuous (taylorPoly2D n f u) :=
  (contDiff_taylorPoly2D n f u (m := (0 : ℕ))).continuous

/-- Courant–John Bivariate Taylor Theorem with Lagrange Remainder: if `Ω ⊆ ℝ × ℝ` is open,
`s ⊆ Ω` is convex, `f` is `C^(n + 1)` on `Ω`, and `u, p ∈ s`, then there exists `θ ∈ (0, 1)`
such that
`f p = taylorPoly2D n f u p + ((n + 1)!)⁻¹ * dirDiff2D (n + 1) f (u + θ • (p - u)) (p - u)`. -/
theorem exists_bivariate_taylor_lagrange_remainder {n : ℕ} {Ω s : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hs : Convex ℝ s) (hsΩ : s ⊆ Ω) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f Ω) {u p : ℝ × ℝ} (hu : u ∈ s) (hp : p ∈ s) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f p = taylorPoly2D n f u p +
        ((Nat.factorial (n + 1) : ℝ)⁻¹) * dirDiff2D (n + 1) f (u + θ • (p - u)) (p - u) := by
  let g : ℝ → ℝ := fun t ↦ f (u + t • (p - u))
  let U : Set ℝ := {t : ℝ | u + t • (p - u) ∈ Ω}
  have hseg : ContDiff ℝ (n + 1 : ℕ) (fun t : ℝ ↦ u + t • (p - u)) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hU_open : IsOpen U := hΩ.preimage hseg.continuous
  have hIcc_U : Set.Icc (0 : ℝ) 1 ⊆ U := fun t ht ↦
    hsΩ ((show (1 - t) • u + t • p = u + t • (p - u) by module) ▸
      hs hu hp (by linarith [ht.2]) ht.1 (by ring))
  have hg_U : ContDiffOn ℝ (n + 1 : ℕ) g U := hf.comp hseg.contDiffOn (fun _ ht ↦ ht)
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  obtain ⟨θ, hθ_mem, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g)
    (x₀ := 0) (x := 1) (n := n) zero_ne_one (huIcc ▸ hg_U.mono hIcc_U)
  rw [Set.uIoo_of_le zero_le_one] at hθ_mem
  refine ⟨θ, hθ_mem, ?_⟩
  have htaylor_eq : taylorWithinEval g n (Set.uIcc 0 1) 0 1 = taylorPoly2D n f u p := by
    rw [taylor_within_apply, taylorPoly2D_def, huIcc]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := by have := Finset.mem_range.mp hk; omega
    have hg_at0 : ContDiffAt ℝ (k : ℕ) g 0 :=
      (hg_U.contDiffAt (hU_open.mem_nhds (hIcc_U ⟨le_rfl, zero_le_one⟩))).of_le (by norm_cast)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hg_at0
      ⟨le_rfl, zero_le_one⟩,
      show iteratedDeriv k g 0 = dirDiff2D k f u (p - u) by
        simpa [g] using iteratedDeriv_segment_eq_dirDiff2D hΩ (hf.of_le (by norm_cast))
          (u := u) (h := p - u) (t₀ := 0) (by simpa using hsΩ hu),
      sub_zero, one_pow, mul_one, smul_eq_mul]
  have hchainθ : iteratedDeriv (n + 1) g θ = dirDiff2D (n + 1) f (u + θ • (p - u)) (p - u) :=
    iteratedDeriv_segment_eq_dirDiff2D hΩ hf (hIcc_U ⟨hθ_mem.1.le, hθ_mem.2.le⟩)
  rw [show g 1 = f p by simp [g], htaylor_eq, hchainθ, sub_zero, one_pow, mul_one,
    div_eq_inv_mul] at hlag
  linarith

/-- Split `(m, n)` bivariate Taylor expansion on a closed 2D box `B : Box2D` about its midpoint
`B.mid`: if `1 ≤ m ≤ n`, `Ω` is open with `B.toSet ⊆ Ω`, `f` is `C^n` on `Ω`, and `p ∈ B.toSet`,
then there exists `ξ ∈ B.toSet` such that `f p` splits into `taylorPoly2D (m - 1) f B.mid p`,
the intermediate centered differentials `m ≤ k < n`, and the level-`n` Lagrange remainder at `ξ`. -/
theorem exists_bivariate_taylor_split_on_box {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {B : Box2D} (hBΩ : B.toSet ⊆ Ω)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n : ℕ) f Ω) {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    ∃ ξ ∈ B.toSet,
      f p = taylorPoly2D (m - 1) f B.mid p +
        (∑ k ∈ Finset.Ico m n, ((k.factorial : ℝ)⁻¹) * dirDiff2D k f B.mid (p - B.mid)) +
        ((n.factorial : ℝ)⁻¹) * dirDiff2D n f ξ (p - B.mid) := by
  have hn1 : (n - 1) + 1 = n := by omega
  have hf' : ContDiffOn ℝ ((n - 1) + 1 : ℕ) f Ω := by simpa [hn1] using hf
  obtain ⟨θ, hθ, hrem⟩ :=
    exists_bivariate_taylor_lagrange_remainder hΩ B.convex_toSet hBΩ hf' B.mem_mid hp
  refine ⟨B.mid + θ • (p - B.mid), ?_, ?_⟩
  · exact (show (1 - θ) • B.mid + θ • p = B.mid + θ • (p - B.mid) by module) ▸
      B.convex_toSet B.mem_mid hp (by linarith [hθ.2]) hθ.1.le (by ring)
  · rw [hn1] at hrem
    have hsplit : taylorPoly2D (n - 1) f B.mid p = taylorPoly2D (m - 1) f B.mid p +
        ∑ k ∈ Finset.Ico m n, ((k.factorial : ℝ)⁻¹) * dirDiff2D k f B.mid (p - B.mid) := by
      rw [taylorPoly2D_def, taylorPoly2D_def, hn1, show m - 1 + 1 = m by omega,
        ← Finset.sum_range_add_sum_Ico _ hmn]
    linarith [hrem, hsplit]

/-! ### Part 4: Concrete non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: the `(1, 1)` mixed partial derivative of `(x, y) ↦ x^2 * y` at `(3, 5)`
equals `6`. -/
theorem partialDeriv2D_sq_mul_witness :
    partialDeriv2D 1 1 (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2) (3, 5) = 6 := by
  rw [partialDeriv2D_mul_sep 1 1 (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y) (3, 5),
    iteratedDeriv_pow, iteratedDeriv_one, deriv_id'']
  norm_num

/-- Non-vacuity witness for polynomial partial-derivative vanishing above total degree: for
`P = X_0^2 X_1 + X_1^3` of total degree `3`, every order-`(2, 2)` mixed partial derivative
vanishes identically. -/
theorem partialDeriv2D_cubic_poly_vanish_witness (p : ℝ × ℝ) :
    partialDeriv2D 2 2
      (evalBivarPoly (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 3)) p = 0 := by
  refine partialDeriv2D_evalBivarPoly_eq_zero_of_lt ?_ p
  have hd1 :
      (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 3 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by simp
    have h1 := MvPolynomial.totalDegree_X (R := ℝ) (1 : Fin 2)
    omega
  have hd2 : (MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 3 := by simp
  have hd := le_trans (MvPolynomial.totalDegree_add
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (MvPolynomial.X 1 ^ 3))
    (max_le hd1 hd2)
  omega

/-- Exactness witness: the centered quadratic bivariate Taylor polynomial of
`(x, y) ↦ x^2 + x * y` about `(1, 2)` reproduces `p.1 ^ 2 + p.1 * p.2` identically for every
`p : ℝ × ℝ`. -/
theorem taylorPoly2D_quad_exact_witness (p : ℝ × ℝ) :
    taylorPoly2D 2 (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.1 * q.2) (1, 2) p = p.1 ^ 2 + p.1 * p.2 := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1
  have heval : (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.1 * q.2) = evalBivarPoly P :=
    funext fun q ↦ by simp [P, sq]
  have hdeg : P.totalDegree < 3 := by
    have hd1 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by simp
    have hd2 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
    have hd : P.totalDegree ≤ 2 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le hd1 hd2)
    omega
  obtain ⟨θ, _, hrem⟩ := exists_bivariate_taylor_lagrange_remainder (n := 2) isOpen_univ
    convex_univ (Set.Subset.refl _) (contDiff_evalBivarPoly P (m := (3 : ℕ))).contDiffOn
    (Set.mem_univ (1, 2)) (Set.mem_univ p)
  have hrem0 : dirDiff2D 3 (evalBivarPoly P) ((1, 2) + θ • (p - (1, 2))) (p - (1, 2)) = 0 := by
    rw [dirDiff2D_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [partialDeriv2D_evalBivarPoly_eq_zero_of_lt (P := P) (i := 3 - j) (j := j) (by omega),
      mul_zero]
  rw [hrem0, mul_zero, add_zero, ← heval] at hrem
  exact hrem.symm

end

end NumericalAnalysis
