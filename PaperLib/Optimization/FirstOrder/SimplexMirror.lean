module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Simplex Mirror Potentials, Essential Smoothness, Three-Point Inequality, and Trajectory Bounds

This module develops the finite-dimensional simplex mirror-map theory on `A → ℝ` for a finite
nonempty index type `A`:

1. **Canonical domains, `ℓ₁` / `ℓ_∞` dual norms, and essential smoothness**: the unit hypercube
   `Optimization.simplexUnitHypercube A = [0, 1]^A` containing
   `{p : A → ℝ | ProbabilityTheory.IsProbDist p}`, the `ℓ₁` vector norm `Optimization.l1VecNorm`,
   coordinate vertices `Optimization.simplexUnitVec`, the gradient sup-norm
   `Optimization.gradInfNorm` equivalent to `‖fderiv ℝ f p‖`, the essential smoothness predicate
   `Optimization.IsSimplexMirror`, intrinsic/topological interior coincidence, Bregman
   nonnegativity, and the uniform simplex potential bound `Optimization.simplexMirrorBound`.
2. **Bregman mirror subproblem, interior preservation, and three-point inequality**: the mirror
   proximal objective `Optimization.simplexMirrorObj` and minimizer predicate
   `Optimization.IsSimplexMirrorStep`, existence of a minimizer on the compact simplex via lower
   semicontinuity, forced interiority of every minimizer by boundary-steepness contradiction, and
   the simplex three-point descent inequality
   (`Optimization.IsSimplexMirror.IsSimplexMirrorStep.three_point_le`).
3. **`ℓ₁` strong convexity, uniqueness, and vertex-divergence local Lipschitz bound**: `ℓ₁` strong
   convexity `Optimization.IsSimplexStrongConvex`, quadratic Bregman lower bound, uniqueness of the
   mirror step, and the local Lipschitz bound controlled by vertex Bregman divergences
   (`Optimization.IsSimplexMirror.abs_sub_le_of_bregmanDivergence_vertex_le`).
4. **Concrete witnesses**: positive witness `Optimization.halfSqNormMirror` satisfying
   `IsSimplexMirror` and `(Fintype.card A : ℝ)⁻¹`-strong convexity, and negative boundary-flatness
   counterexample `Optimization.not_isSimplexMirror_zero_sub_nonneg` on `Fin 2`.

## Main declarations

- `Optimization.simplexUnitHypercube`, `_def`, `mem_simplexUnitHypercube_iff`,
  `convex_simplexUnitHypercube`, `isProbDist_subset_simplexUnitHypercube`,
  `interior_simplexUnitHypercube_nonempty`.
- `Optimization.l1VecNorm`, `_def`, `_eq_norm_toLp`, `_nonneg`, `_zero`, `_neg`, `_sub_comm`,
  `_add_le`, `_eq_zero_iff`, `_of_isProbDist`, `abs_sum_mul_le_l1VecNorm_mul_norm`,
  `abs_sum_sub_mul_le_l1VecNorm_mul_norm`.
- `Optimization.simplexUnitVec`, `_def`, `_apply_self`, `_apply_ne`, `_eq_pi_single`,
  `isProbDist_simplexUnitVec`, `sum_smul_simplexUnitVec`.
- `Optimization.gradInfNorm`, `_def`, `_nonneg`, `_le_norm_fderiv`,
  `norm_fderiv_le_card_mul_gradInfNorm`, `tendsto_gradInfNorm_iff_tendsto_norm_fderiv`.
- `Optimization.IsSimplexMirror`, `isSimplexMirror_{def,iff,iff_gradInfNorm}`,
  `IsSimplexMirror.{convex_effDom,convexOn_toReal,continuousOn_toReal_interior}`,
  `IsSimplexMirror.{intrinsicInterior_effDom_eq_interior,mem_effDom_of_isProbDist}`,
  `IsSimplexMirror.{bregmanDivergence_nonneg,mirrorBound_nonneg,abs_toReal_le_mirrorBound}`,
  `Optimization.simplexMirrorBound`, `simplexMirrorBound_def`.
- `Optimization.simplexMirrorObj`, `_def`, `isMaxOn_neg_simplexMirrorObj_iff`,
  `Optimization.IsSimplexMirrorStep`, `isSimplexMirrorStep_{def,iff,iff_isMaxOn}`,
  `IsSimplexMirror.exists_isSimplexMirrorStep`,
  `IsSimplexMirror.IsSimplexMirrorStep.{mem_interior_effDom,three_point_le}`.
- `Optimization.IsSimplexStrongConvex`, `isSimplexStrongConvex_{def,iff}`,
  `IsSimplexStrongConvex.bregmanDivergence_ge`, `IsSimplexMirrorStep.eq_of_isSimplexStrongConvex`,
  `IsSimplexMirror.{toReal,abs}_sub_le_of_bregmanDivergence_vertex_le`.
- `Optimization.halfSqNormMirror`, `_def`, `toReal_halfSqNormMirror`,
  `isSimplexMirror_halfSqNormMirror`, `isSimplexStrongConvex_halfSqNormMirror`,
  `not_isSimplexMirror_zero_sub_nonneg`.

## References

* Qipei Chen, Wenye Li, Yule Sun, Ke Wei, *Fast Regularized Policy Mirror Descent with One-Step
  TD Updates*, arXiv:2609.39837 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Metric ProbabilityTheory Set
open scoped Topology

namespace Optimization

/-! ### 1. Hypercube Domain, Norms, and Coordinate Vertices -/

section DomainAndNorms

/-- The closed unit hypercube `[0, 1]^A` in `A → ℝ`. -/
def simplexUnitHypercube (A : Type*) : Set (A → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `Optimization.simplexUnitHypercube`. -/
theorem simplexUnitHypercube_def (A : Type*) : simplexUnitHypercube A =
    Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by unfold simplexUnitHypercube; rfl

/-- Membership characterization for `Optimization.simplexUnitHypercube`. -/
@[simp, grind =]
theorem mem_simplexUnitHypercube_iff {A : Type*} {p : A → ℝ} :
    p ∈ simplexUnitHypercube A ↔ ∀ a : A, p a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [simplexUnitHypercube_def, Set.mem_pi]; simp only [Set.mem_univ, forall_true_left]

/-- The unit hypercube `simplexUnitHypercube A` is convex over `ℝ`. -/
theorem convex_simplexUnitHypercube (A : Type*) : Convex ℝ (simplexUnitHypercube A) := by
  rw [simplexUnitHypercube_def]; exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1

/-- Every finite probability distribution `IsProbDist p` belongs to `simplexUnitHypercube A`. -/
theorem isProbDist_subset_simplexUnitHypercube (A : Type*) [Fintype A] :
    {p : A → ℝ | IsProbDist p} ⊆ simplexUnitHypercube A :=
  fun _ hp ↦ mem_simplexUnitHypercube_iff.mpr fun a ↦ hp.mem_Icc a

/-- On any finite type `A`, the unit hypercube `simplexUnitHypercube A` has nonempty interior. -/
theorem interior_simplexUnitHypercube_nonempty (A : Type*) [Finite A] :
    (interior (simplexUnitHypercube A)).Nonempty := by
  refine ⟨fun _ ↦ (1 / 2 : ℝ), ?_⟩
  rw [simplexUnitHypercube_def, interior_pi_set Set.finite_univ]
  simp only [Set.mem_pi, Set.mem_univ, interior_Icc, Set.mem_Ioo, forall_true_left]
  intro _; norm_num

/-- The `ℓ₁` vector norm `∑ a, |v a|` on `A → ℝ` for a finite index type `A`. -/
def l1VecNorm {A : Type*} [Fintype A] (v : A → ℝ) : ℝ := ∑ a : A, |v a|

/-- Definitional unfolding of `Optimization.l1VecNorm`. -/
theorem l1VecNorm_def {A : Type*} [Fintype A] (v : A → ℝ) : l1VecNorm v = ∑ a : A, |v a| := by
  unfold l1VecNorm; rfl

/-- Bridge between `Optimization.l1VecNorm` and the `PiLp 1` norm of `WithLp.toLp 1 v`. -/
theorem l1VecNorm_eq_norm_toLp {A : Type*} [Fintype A] (v : A → ℝ) :
    l1VecNorm v = ‖WithLp.toLp 1 v‖ := by
  rw [PiLp.norm_eq_of_L1, l1VecNorm_def]
  exact Finset.sum_congr rfl fun a _ ↦ (Real.norm_eq_abs _).symm

/-- Nonnegativity of `Optimization.l1VecNorm`. -/
theorem l1VecNorm_nonneg {A : Type*} [Fintype A] (v : A → ℝ) : 0 ≤ l1VecNorm v := by
  rw [l1VecNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Evaluation of `Optimization.l1VecNorm` at zero. -/
@[simp, grind =]
theorem l1VecNorm_zero (A : Type*) [Fintype A] : l1VecNorm (0 : A → ℝ) = 0 := by
  simp [l1VecNorm_def]

/-- Symmetry of `Optimization.l1VecNorm` under negation. -/
@[simp, grind =]
theorem l1VecNorm_neg {A : Type*} [Fintype A] (v : A → ℝ) : l1VecNorm (-v) = l1VecNorm v := by
  simp [l1VecNorm_def]

/-- Symmetry of `l1VecNorm (u - v)`. -/
theorem l1VecNorm_sub_comm {A : Type*} [Fintype A] (u v : A → ℝ) :
    l1VecNorm (u - v) = l1VecNorm (v - u) := by rw [← l1VecNorm_neg (u - v), neg_sub]

/-- Triangle inequality for `Optimization.l1VecNorm`. -/
theorem l1VecNorm_add_le {A : Type*} [Fintype A] (u v : A → ℝ) :
    l1VecNorm (u + v) ≤ l1VecNorm u + l1VecNorm v := by
  simp only [l1VecNorm_eq_norm_toLp, WithLp.toLp_add]; exact norm_add_le _ _

/-- Definiteness of `Optimization.l1VecNorm`. -/
@[simp, grind =]
theorem l1VecNorm_eq_zero_iff {A : Type*} [Fintype A] {v : A → ℝ} :
    l1VecNorm v = 0 ↔ v = 0 := by rw [l1VecNorm_eq_norm_toLp, norm_eq_zero, WithLp.toLp_eq_zero]

/-- Any probability distribution `IsProbDist p` has unit `ℓ₁` norm. -/
theorem l1VecNorm_of_isProbDist {A : Type*} [Fintype A] {p : A → ℝ} (hp : IsProbDist p) :
    l1VecNorm p = 1 := by
  rw [l1VecNorm_def]
  exact (Finset.sum_congr rfl fun a _ ↦ abs_of_nonneg (hp.nonneg a)).trans hp.sum_eq_one

/-- `ℓ₁`/`ℓ_∞` Hölder inequality on `A → ℝ`: `|∑ a, u a * v a| ≤ l1VecNorm u * ‖v‖`. -/
theorem abs_sum_mul_le_l1VecNorm_mul_norm {A : Type*} [Fintype A] (u v : A → ℝ) :
    |∑ a : A, u a * v a| ≤ l1VecNorm u * ‖v‖ := by
  calc |∑ a : A, u a * v a| ≤ ∑ a : A, |u a * v a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : A, |u a| * ‖v‖ := Finset.sum_le_sum fun a _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v a) (abs_nonneg _)
    _ = l1VecNorm u * ‖v‖ := by rw [← Finset.sum_mul, l1VecNorm_def]

/-- `ℓ₁`/`ℓ_∞` Hölder bound for difference pairings:
`|∑ a, (p a - q a) * Q a| ≤ l1VecNorm (p - q) * ‖Q‖`. -/
theorem abs_sum_sub_mul_le_l1VecNorm_mul_norm {A : Type*} [Fintype A] (p q Q : A → ℝ) :
    |∑ a : A, (p a - q a) * Q a| ≤ l1VecNorm (p - q) * ‖Q‖ := by
  simpa only [Pi.sub_apply] using abs_sum_mul_le_l1VecNorm_mul_norm (p - q) Q

/-- The standard vertex distribution `e_a : A → ℝ` placing mass `1` on `a : A` and `0`
elsewhere (requiring no explicit `[DecidableEq A]` typeclass). -/
noncomputable def simplexUnitVec {A : Type*} (a : A) : A → ℝ := by
  classical exact fun b ↦ if b = a then 1 else 0

/-- Definitional unfolding of `Optimization.simplexUnitVec`. -/
theorem simplexUnitVec_def {A : Type*} (a : A) :
    simplexUnitVec a = (by classical exact fun b ↦ if b = a then (1 : ℝ) else 0) := by
  unfold simplexUnitVec; rfl

/-- Evaluation of `simplexUnitVec a` at `a`. -/
@[simp, grind =]
theorem simplexUnitVec_apply_self {A : Type*} (a : A) : simplexUnitVec a a = 1 := by
  classical simp [simplexUnitVec_def]

/-- Evaluation of `simplexUnitVec a` at `b ≠ a`. -/
@[simp, grind =]
theorem simplexUnitVec_apply_ne {A : Type*} {a b : A} (hba : b ≠ a) : simplexUnitVec a b = 0 := by
  classical simp [simplexUnitVec_def, hba]

/-- Under `[DecidableEq A]`, `simplexUnitVec a` coincides with `Pi.single a (1 : ℝ)`. -/
theorem simplexUnitVec_eq_pi_single {A : Type*} [DecidableEq A] (a : A) :
    simplexUnitVec a = Pi.single a (1 : ℝ) := by ext b; by_cases h : b = a <;> simp [h]

/-- Every vertex `simplexUnitVec a` is a finite probability distribution. -/
theorem isProbDist_simplexUnitVec {A : Type*} [Fintype A] (a : A) :
    IsProbDist (simplexUnitVec a) := by
  classical simpa only [simplexUnitVec_eq_pi_single] using isProbDist_pi_single a

/-- Decomposition of any vector `v : A → ℝ` as `∑ a, v a • simplexUnitVec a`. -/
theorem sum_smul_simplexUnitVec {A : Type*} [Fintype A] (v : A → ℝ) :
    ∑ a : A, v a • simplexUnitVec a = v := by
  ext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b (fun a _ ha ↦ by simp [ha.symm]) (by simp),
    simplexUnitVec_apply_self, mul_one]

/-- The `ℓ_∞` norm of the Fréchet derivative of `f : (A → ℝ) → ℝ` at `p`, defined as
`max_a |fderiv ℝ f p (simplexUnitVec a)|`. -/
noncomputable def gradInfNorm {A : Type*} [Fintype A] [Nonempty A]
    (f : (A → ℝ) → ℝ) (p : A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a ↦ |fderiv ℝ f p (simplexUnitVec a)|

/-- Definitional unfolding of `Optimization.gradInfNorm`. -/
theorem gradInfNorm_def {A : Type*} [Fintype A] [Nonempty A] (f : (A → ℝ) → ℝ) (p : A → ℝ) :
    gradInfNorm f p = Finset.univ.sup' Finset.univ_nonempty fun a ↦
      |fderiv ℝ f p (simplexUnitVec a)| := by unfold gradInfNorm; rfl

/-- Nonnegativity of `Optimization.gradInfNorm`. -/
theorem gradInfNorm_nonneg {A : Type*} [Fintype A] [Nonempty A] (f : (A → ℝ) → ℝ) (p : A → ℝ) :
    0 ≤ gradInfNorm f p := by
  obtain ⟨a⟩ := ‹Nonempty A›; rw [gradInfNorm_def]
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun b ↦ |fderiv ℝ f p (simplexUnitVec b)|) (Finset.mem_univ a))

private lemma norm_simplexUnitVec {A : Type*} [Fintype A] (a : A) : ‖simplexUnitVec a‖ = 1 := by
  rw [Pi.norm_def]
  have h1 : Finset.univ.sup (fun b ↦ ‖simplexUnitVec a b‖₊) = (1 : NNReal) := by
    refine le_antisymm (Finset.sup_le fun b _ ↦ by by_cases h : b = a <;> simp [h]) ?_
    exact (by simp : ‖simplexUnitVec a a‖₊ = (1 : NNReal)) ▸
      Finset.le_sup (f := fun b ↦ ‖simplexUnitVec a b‖₊) (Finset.mem_univ a)
  rw [h1, NNReal.coe_one]

/-- Comparison `gradInfNorm f p ≤ ‖fderiv ℝ f p‖`. -/
theorem gradInfNorm_le_norm_fderiv {A : Type*} [Fintype A] [Nonempty A]
    (f : (A → ℝ) → ℝ) (p : A → ℝ) : gradInfNorm f p ≤ ‖fderiv ℝ f p‖ := by
  rw [gradInfNorm_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
  simpa only [Real.norm_eq_abs, norm_simplexUnitVec, mul_one] using
    (fderiv ℝ f p).le_opNorm (simplexUnitVec a)

/-- Dual comparison `‖fderiv ℝ f p‖ ≤ (Fintype.card A : ℝ) * gradInfNorm f p`. -/
theorem norm_fderiv_le_card_mul_gradInfNorm {A : Type*} [Fintype A] [Nonempty A]
    (f : (A → ℝ) → ℝ) (p : A → ℝ) :
    ‖fderiv ℝ f p‖ ≤ (Fintype.card A : ℝ) * gradInfNorm f p := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Nat.cast_nonneg _) (gradInfNorm_nonneg f p)) fun v ↦ ?_
  have hmap : fderiv ℝ f p v = ∑ a : A, fderiv ℝ f p (simplexUnitVec a) * v a := by
    conv_lhs => rw [← sum_smul_simplexUnitVec v]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [Real.norm_eq_abs, hmap]
  refine (abs_sum_mul_le_l1VecNorm_mul_norm _ v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  rw [l1VecNorm_def]
  calc ∑ a : A, |fderiv ℝ f p (simplexUnitVec a)|
      ≤ ∑ _a : A, gradInfNorm f p := Finset.sum_le_sum fun a _ ↦ by
          rw [gradInfNorm_def]
          exact Finset.le_sup' (fun b ↦ |fderiv ℝ f p (simplexUnitVec b)|) (Finset.mem_univ a)
    _ = (Fintype.card A : ℝ) * gradInfNorm f p := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Along any sequence `u : ℕ → (A → ℝ)`, `gradInfNorm f (u n) → +∞` if and only if
`‖fderiv ℝ f (u n)‖ → +∞`. -/
theorem tendsto_gradInfNorm_iff_tendsto_norm_fderiv {A : Type*} [Fintype A] [Nonempty A]
    (f : (A → ℝ) → ℝ) (u : ℕ → (A → ℝ)) :
    Tendsto (fun n ↦ gradInfNorm f (u n)) atTop atTop ↔
      Tendsto (fun n ↦ ‖fderiv ℝ f (u n)‖) atTop atTop := by
  constructor
  · exact fun hinf ↦ tendsto_atTop_mono (fun n ↦ gradInfNorm_le_norm_fderiv f (u n)) hinf
  · intro hnorm; rw [tendsto_atTop_atTop] at hnorm ⊢; intro b
    have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨N, hN⟩ := hnorm ((Fintype.card A : ℝ) * max b 0)
    exact ⟨N, fun n hn ↦ (le_max_left b 0).trans <|
      (mul_le_mul_iff_right₀ hcard).mp ((hN n hn).trans (norm_fderiv_le_card_mul_gradInfNorm f _))⟩

end DomainAndNorms

/-! ### 2. Essentially Smooth Simplex Mirror Maps and Uniform Potential Bound -/

section MirrorPredicate

/-- An extended-real potential `h : (A → ℝ) → EReal` is a **simplex mirror map** if:
1. `h` never takes the value `⊥`;
2. `h` is lower semicontinuous on `A → ℝ`;
3. the epigraph `{(p, t) | h p ≤ t}` is convex over `ℝ`;
4. the effective domain `dom(h) = {z | h z ≠ ⊤}` contains the unit hypercube `[0, 1]^A`;
5. `z ↦ (h z).toReal` is Fréchet differentiable at every point of `interior (dom h)`;
6. `‖fderiv ℝ (fun z ↦ (h z).toReal) (u n)‖ → +∞` whenever `u n ∈ interior (dom h)` converges to
   `p ∈ frontier (dom h)`. -/
def IsSimplexMirror {A : Type*} [Fintype A] (h : (A → ℝ) → EReal) : Prop :=
  (∀ p, h p ≠ ⊥) ∧ LowerSemicontinuous h ∧
    Convex ℝ {p : (A → ℝ) × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
    simplexUnitHypercube A ⊆ {z | h z ≠ ⊤} ∧
    (∀ p ∈ interior {z | h z ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (h z).toReal) p) ∧
    (∀ p ∈ frontier {z | h z ≠ ⊤}, ∀ u : ℕ → (A → ℝ), (∀ n, u n ∈ interior {z | h z ≠ ⊤}) →
      Tendsto u atTop (𝓝 p) →
      Tendsto (fun n ↦ ‖fderiv ℝ (fun z ↦ (h z).toReal) (u n)‖) atTop atTop)

/-- Definitional unfolding of `Optimization.IsSimplexMirror`. -/
theorem isSimplexMirror_def {A : Type*} [Fintype A] (h : (A → ℝ) → EReal) :
    IsSimplexMirror h =
      ((∀ p, h p ≠ ⊥) ∧ LowerSemicontinuous h ∧
        Convex ℝ {p : (A → ℝ) × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
        simplexUnitHypercube A ⊆ {z | h z ≠ ⊤} ∧
        (∀ p ∈ interior {z | h z ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (h z).toReal) p) ∧
        (∀ p ∈ frontier {z | h z ≠ ⊤}, ∀ u : ℕ → (A → ℝ), (∀ n, u n ∈ interior {z | h z ≠ ⊤}) →
          Tendsto u atTop (𝓝 p) →
          Tendsto (fun n ↦ ‖fderiv ℝ (fun z ↦ (h z).toReal) (u n)‖) atTop atTop)) := by
  unfold IsSimplexMirror; rfl

/-- Logical characterization of `Optimization.IsSimplexMirror`. -/
@[simp, grind =]
theorem isSimplexMirror_iff {A : Type*} [Fintype A] {h : (A → ℝ) → EReal} :
    IsSimplexMirror h ↔
      (∀ p, h p ≠ ⊥) ∧ LowerSemicontinuous h ∧
        Convex ℝ {p : (A → ℝ) × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
        simplexUnitHypercube A ⊆ {z | h z ≠ ⊤} ∧
        (∀ p ∈ interior {z | h z ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (h z).toReal) p) ∧
        (∀ p ∈ frontier {z | h z ≠ ⊤}, ∀ u : ℕ → (A → ℝ), (∀ n, u n ∈ interior {z | h z ≠ ⊤}) →
          Tendsto u atTop (𝓝 p) →
          Tendsto (fun n ↦ ‖fderiv ℝ (fun z ↦ (h z).toReal) (u n)‖) atTop atTop) := by
  unfold IsSimplexMirror; rfl

/-- Equivalent formulation of `Optimization.IsSimplexMirror` using the gradient sup-norm
`Optimization.gradInfNorm` in the boundary-steepness condition. -/
theorem isSimplexMirror_iff_gradInfNorm {A : Type*} [Fintype A] [Nonempty A]
    {h : (A → ℝ) → EReal} :
    IsSimplexMirror h ↔
      (∀ p, h p ≠ ⊥) ∧ LowerSemicontinuous h ∧
        Convex ℝ {p : (A → ℝ) × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
        simplexUnitHypercube A ⊆ {z | h z ≠ ⊤} ∧
        (∀ p ∈ interior {z | h z ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (h z).toReal) p) ∧
        (∀ p ∈ frontier {z | h z ≠ ⊤}, ∀ u : ℕ → (A → ℝ), (∀ n, u n ∈ interior {z | h z ≠ ⊤}) →
          Tendsto u atTop (𝓝 p) →
          Tendsto (fun n ↦ gradInfNorm (fun z ↦ (h z).toReal) (u n)) atTop atTop) := by
  rw [isSimplexMirror_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun _ _ ↦ forall_congr' fun u ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
        (tendsto_gradInfNorm_iff_tendsto_norm_fderiv (fun z ↦ (h z).toReal) u).symm

/-- Uniform supremum bound `sup_{p ∈ Δ(A)} |(h p).toReal|` of a simplex mirror potential on the
standard simplex. -/
noncomputable def simplexMirrorBound {A : Type*} [Fintype A] (h : (A → ℝ) → EReal) : ℝ :=
  sSup ((fun p ↦ |(h p).toReal|) '' {p : A → ℝ | IsProbDist p})

/-- Definitional unfolding of `Optimization.simplexMirrorBound`. -/
theorem simplexMirrorBound_def {A : Type*} [Fintype A] (h : (A → ℝ) → EReal) :
    simplexMirrorBound h = sSup ((fun p ↦ |(h p).toReal|) '' {p : A → ℝ | IsProbDist p}) := by
  unfold simplexMirrorBound; rfl

section MirrorProperties

variable {A : Type*} [Fintype A] {h : (A → ℝ) → EReal}

/-- Non-bottom property of a simplex mirror potential. -/
theorem IsSimplexMirror.ne_bot (hh : IsSimplexMirror h) (p : A → ℝ) : h p ≠ ⊥ :=
  (isSimplexMirror_iff.mp hh).1 p

/-- Lower semicontinuity of a simplex mirror potential. -/
theorem IsSimplexMirror.lowerSemicontinuous (hh : IsSimplexMirror h) : LowerSemicontinuous h :=
  (isSimplexMirror_iff.mp hh).2.1

/-- Convexity of the epigraph of a simplex mirror potential. -/
theorem IsSimplexMirror.convex_epigraph (hh : IsSimplexMirror h) :
    Convex ℝ {p : (A → ℝ) × ℝ | h p.1 ≤ (p.2 : EReal)} := (isSimplexMirror_iff.mp hh).2.2.1

/-- Containment of the unit hypercube in the effective domain of a simplex mirror potential. -/
theorem IsSimplexMirror.simplexUnitHypercube_subset_effDom (hh : IsSimplexMirror h) :
    simplexUnitHypercube A ⊆ {z | h z ≠ ⊤} := (isSimplexMirror_iff.mp hh).2.2.2.1

/-- Fréchet differentiability of `(h ·).toReal` on `interior {z | h z ≠ ⊤}`. -/
theorem IsSimplexMirror.differentiableAt_toReal (hh : IsSimplexMirror h) {p : A → ℝ}
    (hp : p ∈ interior {z | h z ≠ ⊤}) : DifferentiableAt ℝ (fun z ↦ (h z).toReal) p :=
  (isSimplexMirror_iff.mp hh).2.2.2.2.1 p hp

/-- Boundary-steepness property of a simplex mirror potential. -/
theorem IsSimplexMirror.tendsto_norm_fderiv_atTop (hh : IsSimplexMirror h) {p : A → ℝ}
    (hp : p ∈ frontier {z | h z ≠ ⊤}) {u : ℕ → (A → ℝ)}
    (hu : ∀ n, u n ∈ interior {z | h z ≠ ⊤}) (hlim : Tendsto u atTop (𝓝 p)) :
    Tendsto (fun n ↦ ‖fderiv ℝ (fun z ↦ (h z).toReal) (u n)‖) atTop atTop :=
  (isSimplexMirror_iff.mp hh).2.2.2.2.2 p hp u hu hlim

/-- Convexity of the effective domain `{z | h z ≠ ⊤}` of a simplex mirror potential. -/
theorem IsSimplexMirror.convex_effDom (hh : IsSimplexMirror h) : Convex ℝ {z | h z ≠ ⊤} :=
  TauCeti.convex_setOf_ne_top hh.convex_epigraph

/-- Convexity of `z ↦ (h z).toReal` on the effective domain `{z | h z ≠ ⊤}`. -/
theorem IsSimplexMirror.convexOn_toReal (hh : IsSimplexMirror h) :
    ConvexOn ℝ {z | h z ≠ ⊤} (fun z ↦ (h z).toReal) :=
  TauCeti.convexOn_toReal hh.convex_epigraph hh.ne_bot

/-- Continuity of `z ↦ (h z).toReal` on `interior {z | h z ≠ ⊤}`. -/
theorem IsSimplexMirror.continuousOn_toReal_interior (hh : IsSimplexMirror h) :
    ContinuousOn (fun z ↦ (h z).toReal) (interior {z | h z ≠ ⊤}) :=
  hh.convexOn_toReal.continuousOn_interior

/-- Because `simplexUnitHypercube A ⊆ {z | h z ≠ ⊤}` has nonempty interior, the intrinsic interior
and topological interior of `{z | h z ≠ ⊤}` coincide. -/
theorem IsSimplexMirror.intrinsicInterior_effDom_eq_interior (hh : IsSimplexMirror h) :
    intrinsicInterior ℝ {z | h z ≠ ⊤} = interior {z | h z ≠ ⊤} := by
  have hne_int : (interior {z | h z ≠ ⊤}).Nonempty :=
    (interior_simplexUnitHypercube_nonempty A).mono
      (interior_mono hh.simplexUnitHypercube_subset_effDom)
  have hspan : affineSpan ℝ {z | h z ≠ ⊤} = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hne_int.mono (interior_mono (subset_convexHull ℝ _)))
  ext x; rw [mem_intrinsicInterior]; constructor
  · rintro ⟨y, hy, rfl⟩
    rcases mem_interior.mp hy with ⟨U, hUD, hUopen, hxU⟩
    rcases isOpen_induced_iff.mp hUopen with ⟨V, hVopen, rfl⟩
    exact mem_interior.mpr ⟨V, fun z hz ↦
      hUD (show (⟨z, by rw [hspan]; trivial⟩ : affineSpan ℝ {z | h z ≠ ⊤}) ∈ (↑) ⁻¹' V from hz),
      hVopen, hxU⟩
  · intro hx; rcases mem_interior.mp hx with ⟨V, hVD, hVopen, hxV⟩
    refine ⟨⟨x, by rw [hspan]; trivial⟩, mem_interior.mpr ?_, rfl⟩
    exact ⟨((↑) : affineSpan ℝ {z | h z ≠ ⊤} → A → ℝ) ⁻¹' V, fun _ hz ↦ hVD hz,
      hVopen.preimage continuous_subtypeVal, hxV⟩

/-- Every finite probability distribution `IsProbDist p` lies in the effective domain of a simplex
mirror potential. -/
theorem IsSimplexMirror.mem_effDom_of_isProbDist (hh : IsSimplexMirror h) {p : A → ℝ}
    (hp : IsProbDist p) : h p ≠ ⊤ :=
  hh.simplexUnitHypercube_subset_effDom (isProbDist_subset_simplexUnitHypercube A hp)

/-- Nonnegativity of the Bregman divergence generated by `z ↦ (h z).toReal` on `{z | h z ≠ ⊤}`
anchored at `q ∈ interior {z | h z ≠ ⊤}`. -/
theorem IsSimplexMirror.bregmanDivergence_nonneg (hh : IsSimplexMirror h) {p q : A → ℝ}
    (hp : h p ≠ ⊤) (hq : q ∈ interior {z | h z ≠ ⊤}) :
    0 ≤ bregmanDivergence (fun z ↦ (h z).toReal) p q := by
  have htan := (strongConvexOn_zero.mpr hh.convexOn_toReal).add_add_le_of_hasFDerivWithinAt
    (interior_subset hq) hp (hh.differentiableAt_toReal hq).hasFDerivAt.hasFDerivWithinAt
  rw [bregmanDivergence_def]; linarith

private lemma lowerSemicontinuousOn_toReal_of_ne_bot {E : Type*} [TopologicalSpace E]
    {f : E → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) :
    LowerSemicontinuousOn (fun x ↦ (f x).toReal) {x | f x ≠ ⊤} := by
  intro x hx y hy
  have hx_lt : (y : EReal) < f x := by
    rw [← EReal.coe_toReal hx (hbot x), EReal.coe_lt_coe_iff]; exact hy
  filter_upwards [nhdsWithin_le_nhds (hf x y hx_lt), self_mem_nhdsWithin] with z hz₁ hz₂
  change (y : EReal) < f z at hz₁
  rw [← EReal.coe_toReal hz₂ (hbot z), EReal.coe_lt_coe_iff] at hz₁; exact hz₁

private lemma lowerSemicontinuousOn_toReal_isProbDist (hh : IsSimplexMirror h) :
    LowerSemicontinuousOn (fun z ↦ (h z).toReal) {p : A → ℝ | IsProbDist p} :=
  (lowerSemicontinuousOn_toReal_of_ne_bot hh.lowerSemicontinuous hh.ne_bot).mono
    fun _ hp ↦ hh.mem_effDom_of_isProbDist hp

/-- Nonnegativity of `Optimization.simplexMirrorBound h` for any simplex mirror potential `h`. -/
theorem IsSimplexMirror.mirrorBound_nonneg (_hh : IsSimplexMirror h) :
    0 ≤ simplexMirrorBound h := by
  rw [simplexMirrorBound_def]; exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- Uniform bound `|(h p).toReal| ≤ simplexMirrorBound h` for every `IsProbDist p` under
`IsSimplexMirror h`. -/
theorem IsSimplexMirror.abs_toReal_le_mirrorBound [Nonempty A] (hh : IsSimplexMirror h)
    {p : A → ℝ} (hp : IsProbDist p) : |(h p).toReal| ≤ simplexMirrorBound h := by
  rw [simplexMirrorBound_def]; refine le_csSup ?_ ⟨p, hp, rfl⟩
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨pMin, _, hmin⟩ := (lowerSemicontinuousOn_toReal_isProbDist hh).exists_isMinOn
    ⟨simplexUnitVec a₀, isProbDist_simplexUnitVec a₀⟩
    PaperLib.Optimization.SimplexMixture.isCompact_isProbDist
  let M_hi : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a ↦ (h (simplexUnitVec a)).toReal
  refine ⟨max (-(h pMin).toReal) M_hi, ?_⟩; rintro _ ⟨q, hq, rfl⟩
  have hlo : (h pMin).toReal ≤ (h q).toReal := hmin hq
  have hconv := hh.convexOn_toReal.map_sum_le (fun a _ ↦ hq.nonneg a) hq.sum_eq_one
    fun a _ ↦ hh.mem_effDom_of_isProbDist (isProbDist_simplexUnitVec a)
  rw [sum_smul_simplexUnitVec q] at hconv
  have hhi : (h q).toReal ≤ M_hi := hconv.trans <| by
    calc ∑ a : A, q a • (h (simplexUnitVec a)).toReal
        = ∑ a : A, q a * (h (simplexUnitVec a)).toReal := by simp only [smul_eq_mul]
      _ ≤ ∑ a : A, q a * M_hi := Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun b ↦ (h (simplexUnitVec b)).toReal) (Finset.mem_univ a)) (hq.nonneg a)
      _ = (∑ a : A, q a) * M_hi := (Finset.sum_mul Finset.univ q M_hi).symm
      _ = M_hi := by rw [hq.sum_eq_one, one_mul]
  exact abs_le.mpr ⟨by linarith [le_max_left (-(h pMin).toReal) M_hi], hhi.trans (le_max_right _ _)⟩

end MirrorProperties

end MirrorPredicate

/-! ### 3. Mirror Subproblem, Interior Preservation, and Three-Point Inequality -/

section MirrorSubproblem

/-- The convex minimization objective for a regularized simplex mirror proximal step:
`p ↦ -(∑ a, p a * g a) + τ * (h p).toReal + η⁻¹ * bregmanDivergence (fun z ↦ (h z).toReal) p q`. -/
noncomputable def simplexMirrorObj {A : Type*} [Fintype A] (h : (A → ℝ) → EReal)
    (g : A → ℝ) (τ η : ℝ) (q p : A → ℝ) : ℝ :=
  -(∑ a : A, p a * g a) + τ * (h p).toReal +
    η⁻¹ * bregmanDivergence (fun z ↦ (h z).toReal) p q

/-- Definitional unfolding of `Optimization.simplexMirrorObj`. -/
theorem simplexMirrorObj_def {A : Type*} [Fintype A] (h : (A → ℝ) → EReal)
    (g : A → ℝ) (τ η : ℝ) (q p : A → ℝ) :
    simplexMirrorObj h g τ η q p = -(∑ a : A, p a * g a) + τ * (h p).toReal +
      η⁻¹ * bregmanDivergence (fun z ↦ (h z).toReal) p q := by unfold simplexMirrorObj; rfl

/-- Equivalence between maximizing `⟨p, g⟩ - τ h(p) - η⁻¹ D_h(p || q)` and minimizing
`Optimization.simplexMirrorObj`. -/
theorem isMaxOn_neg_simplexMirrorObj_iff {A : Type*} [Fintype A] (h : (A → ℝ) → EReal)
    (g : A → ℝ) (τ η : ℝ) (q pStar : A → ℝ) :
    IsMaxOn (fun p ↦ (∑ a : A, p a * g a) - τ * (h p).toReal -
        η⁻¹ * bregmanDivergence (fun z ↦ (h z).toReal) p q)
      {p : A → ℝ | IsProbDist p} pStar ↔
      IsMinOn (simplexMirrorObj h g τ η q) {p : A → ℝ | IsProbDist p} pStar := by
  simp only [isMaxOn_iff, isMinOn_iff, simplexMirrorObj_def]
  exact ⟨fun hmax p hp ↦ by linarith [hmax p hp], fun hmin p hp ↦ by linarith [hmin p hp]⟩

/-- Predicate asserting that `pStar` is a probability distribution minimizing
`Optimization.simplexMirrorObj h g τ η q` over `{p : A → ℝ | IsProbDist p}`. -/
def IsSimplexMirrorStep {A : Type*} [Fintype A] (h : (A → ℝ) → EReal)
    (g : A → ℝ) (τ η : ℝ) (q pStar : A → ℝ) : Prop :=
  IsProbDist pStar ∧ IsMinOn (simplexMirrorObj h g τ η q) {p : A → ℝ | IsProbDist p} pStar

/-- Definitional unfolding of `Optimization.IsSimplexMirrorStep`. -/
theorem isSimplexMirrorStep_def {A : Type*} [Fintype A] (h : (A → ℝ) → EReal)
    (g : A → ℝ) (τ η : ℝ) (q pStar : A → ℝ) :
    IsSimplexMirrorStep h g τ η q pStar = (IsProbDist pStar ∧
      IsMinOn (simplexMirrorObj h g τ η q) {p : A → ℝ | IsProbDist p} pStar) := by
  unfold IsSimplexMirrorStep; rfl

/-- Logical characterization of `Optimization.IsSimplexMirrorStep`. -/
@[simp, grind =]
theorem isSimplexMirrorStep_iff {A : Type*} [Fintype A] {h : (A → ℝ) → EReal}
    {g : A → ℝ} {τ η : ℝ} {q pStar : A → ℝ} :
    IsSimplexMirrorStep h g τ η q pStar ↔ IsProbDist pStar ∧
      IsMinOn (simplexMirrorObj h g τ η q) {p : A → ℝ | IsProbDist p} pStar := by
  unfold IsSimplexMirrorStep; rfl

/-- Maximization form of `Optimization.IsSimplexMirrorStep` for mirror-ascent updates maximizing
`⟨p, g⟩ - τ h(p) - η⁻¹ D_h(p || q)`. -/
theorem isSimplexMirrorStep_iff_isMaxOn {A : Type*} [Fintype A] {h : (A → ℝ) → EReal}
    {g : A → ℝ} {τ η : ℝ} {q pStar : A → ℝ} :
    IsSimplexMirrorStep h g τ η q pStar ↔
      IsProbDist pStar ∧
        IsMaxOn (fun p ↦ (∑ a : A, p a * g a) - τ * (h p).toReal -
            η⁻¹ * bregmanDivergence (fun z ↦ (h z).toReal) p q)
          {p : A → ℝ | IsProbDist p} pStar := by
  rw [isSimplexMirrorStep_iff, isMaxOn_neg_simplexMirrorObj_iff]

section SubproblemHelpers

private lemma simplexMirrorObj_eq_affine {A : Type*} [Fintype A] (h : (A → ℝ) → EReal)
    (g : A → ℝ) (τ η : ℝ) (q p : A → ℝ) :
    simplexMirrorObj h g τ η q p = (τ + η⁻¹) * (h p).toReal +
      (-(∑ a : A, p a * g a) - η⁻¹ * fderiv ℝ (fun z ↦ (h z).toReal) q p +
        η⁻¹ * (fderiv ℝ (fun z ↦ (h z).toReal) q q - (h q).toReal)) := by
  rw [simplexMirrorObj_def, bregmanDivergence_def, map_sub]; ring

private lemma continuous_linear_perturbation {A : Type*} [Fintype A] (g : A → ℝ) (η : ℝ)
    (hReal : (A → ℝ) → ℝ) (q : A → ℝ) : Continuous (fun p : A → ℝ ↦
      -(∑ a : A, p a * g a) - η⁻¹ * fderiv ℝ hReal q p +
        η⁻¹ * (fderiv ℝ hReal q q - hReal q)) := by fun_prop

private lemma lsc_toReal_mul_plus_continuous {A : Type*} {f : (A → ℝ) → ℝ}
    (c : ℝ) (hc : 0 ≤ c) {s : Set (A → ℝ)} (hf : LowerSemicontinuousOn f s) {φ : (A → ℝ) → ℝ}
    (hφ : Continuous φ) : LowerSemicontinuousOn (fun p ↦ c * f p + φ p) s := by
  have h1 : LowerSemicontinuousOn (fun p ↦ c * f p) s := by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simpa only [zero_mul] using continuousOn_const.lowerSemicontinuousOn
    · intro x hx r hr
      filter_upwards [hf x hx (r / c) ((div_lt_iff₀ hc_pos).mpr (by linarith))] with z hz
      exact lt_of_lt_of_eq ((div_lt_iff₀ hc_pos).mp (by exact hz)) (mul_comm _ _)
  exact h1.add hφ.continuousOn.lowerSemicontinuousOn

private noncomputable def linearSumCLM {A : Type*} [Fintype A] (g : A → ℝ) : (A → ℝ) →L[ℝ] ℝ :=
  ∑ a : A, (g a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A ↦ ℝ) a

private lemma linearSumCLM_apply {A : Type*} [Fintype A] (g v : A → ℝ) :
    linearSumCLM g v = ∑ a : A, v a * g a := by
  simp only [linearSumCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

end SubproblemHelpers

section SubproblemTheorems

variable {A : Type*} [Fintype A] {h : (A → ℝ) → EReal}

private lemma convexOn_simplexMirrorObj (hh : IsSimplexMirror h) (g : A → ℝ)
    {τ η : ℝ} (_hτ : 0 ≤ τ) (hη : 0 < η) (q : A → ℝ) :
    ConvexOn ℝ {z | h z ≠ ⊤} (simplexMirrorObj h g τ η q) := by
  let L : (A → ℝ) →ₗ[ℝ] ℝ :=
    (-linearSumCLM g - η⁻¹ • fderiv ℝ (fun z ↦ (h z).toReal) q).toLinearMap
  have hlin : ConvexOn ℝ {z | h z ≠ ⊤}
      (fun p ↦ L p + η⁻¹ * (fderiv ℝ (fun z ↦ (h z).toReal) q q - (h q).toReal)) :=
    (L.convexOn hh.convex_effDom).add (convexOn_const _ hh.convex_effDom)
  convert (hh.convexOn_toReal.smul (show 0 ≤ τ + η⁻¹ by positivity)).add hlin using 1
  ext p; simp only [Pi.add_apply, smul_eq_mul, simplexMirrorObj_eq_affine, L,
    ContinuousLinearMap.coe_coe, sub_apply, neg_apply, smul_apply, linearSumCLM_apply]

private lemma hasFDerivAt_simplexMirrorObj (hh : IsSimplexMirror h) (g : A → ℝ)
    (τ η : ℝ) (q : A → ℝ) {p : A → ℝ} (hp : p ∈ interior {z | h z ≠ ⊤}) :
    HasFDerivAt (simplexMirrorObj h g τ η q) (-(linearSumCLM g) +
      (τ + η⁻¹) • fderiv ℝ (fun z ↦ (h z).toReal) p -
        η⁻¹ • fderiv ℝ (fun z ↦ (h z).toReal) q) p := by
  have h1 := (-(linearSumCLM g)).hasFDerivAt.fun_add
    ((hh.differentiableAt_toReal hp).hasFDerivAt.const_mul (τ + η⁻¹))
  have h2 := (h1.fun_sub (η⁻¹ • fderiv ℝ (fun z ↦ (h z).toReal) q).hasFDerivAt).add_const
    (η⁻¹ * (fderiv ℝ (fun z ↦ (h z).toReal) q q - (h q).toReal))
  convert h2 using 1
  ext z; rw [simplexMirrorObj_eq_affine]
  simp only [neg_apply, smul_apply, smul_eq_mul, linearSumCLM_apply]; ring

/-- Existence of a minimizer `pStar` satisfying `IsSimplexMirrorStep h g τ η q pStar` for any
simplex mirror potential `h`, `0 ≤ τ`, and `0 < η`. -/
theorem IsSimplexMirror.exists_isSimplexMirrorStep [Nonempty A] (hh : IsSimplexMirror h)
    (g : A → ℝ) {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) (q : A → ℝ) :
    ∃ pStar : A → ℝ, IsSimplexMirrorStep h g τ η q pStar := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h_lsc := lsc_toReal_mul_plus_continuous (τ + η⁻¹) (by positivity)
    (lowerSemicontinuousOn_toReal_isProbDist hh)
    (continuous_linear_perturbation g η (fun z ↦ (h z).toReal) q)
  have heq : (fun p ↦ (τ + η⁻¹) * (h p).toReal +
      (-(∑ a : A, p a * g a) - η⁻¹ * fderiv ℝ (fun z ↦ (h z).toReal) q p +
        η⁻¹ * (fderiv ℝ (fun z ↦ (h z).toReal) q q - (h q).toReal))) =
      simplexMirrorObj h g τ η q := by ext p; exact (simplexMirrorObj_eq_affine h g τ η q p).symm
  obtain ⟨pStar, hpStar, hmin⟩ := (heq ▸ h_lsc).exists_isMinOn
    ⟨simplexUnitVec a₀, isProbDist_simplexUnitVec a₀⟩
    PaperLib.Optimization.SimplexMixture.isCompact_isProbDist
  exact ⟨pStar, hpStar, hmin⟩

private lemma tendsto_inv_add_two_real :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Interior preservation of the mirror step**: for a simplex mirror potential `h`, `0 ≤ τ`,
`0 < η`, and an anchor `q ∈ {p | IsProbDist p} ∩ interior {z | h z ≠ ⊤}`, every minimizer `pStar`
of `simplexMirrorObj h g τ η q` over the simplex lies in `interior {z | h z ≠ ⊤}`. -/
theorem IsSimplexMirror.IsSimplexMirrorStep.mem_interior_effDom [Nonempty A]
    (hh : IsSimplexMirror h)
    {g : A → ℝ} {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) {q pStar : A → ℝ}
    (hq_std : IsProbDist q) (hq : q ∈ interior {z | h z ≠ ⊤})
    (hstep : IsSimplexMirrorStep h g τ η q pStar) :
    pStar ∈ interior {z | h z ≠ ⊤} := by
  by_contra hp_not
  have hp_dom : pStar ∈ {z | h z ≠ ⊤} := hh.mem_effDom_of_isProbDist hstep.1
  let D : Set (A → ℝ) := {z | h z ≠ ⊤}; let hReal : (A → ℝ) → ℝ := fun z ↦ (h z).toReal
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹; let u : ℕ → A → ℝ := fun n ↦ pStar + t n • (q - pStar)
  have ht_pos (n : ℕ) : 0 < t n := inv_pos.mpr (by positivity)
  have ht_le_one (n : ℕ) : t n ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hu_int (n : ℕ) : u n ∈ interior D :=
    hh.convex_effDom.add_smul_sub_mem_interior hp_dom hq ⟨ht_pos n, ht_le_one n⟩
  have hu_std (n : ℕ) : IsProbDist (u n) := by
    rw [show u n = (1 - t n) • pStar + t n • q by ext a; simp [u]; ring]
    exact PaperLib.Optimization.SimplexMixture.convex_isProbDist hstep.1 hq_std
      (sub_nonneg.mpr (ht_le_one n)) (ht_pos n).le (sub_add_cancel 1 (t n))
  have hu_lim : Tendsto u atTop (𝓝 pStar) := by
    simpa [u] using tendsto_const_nhds.add (tendsto_inv_add_two_real.smul_const (q - pStar))
  have hp_fr : pStar ∈ frontier D :=
    ⟨mem_closure_of_tendsto hu_lim (Eventually.of_forall fun n ↦ interior_subset (hu_int n)),
      hp_not⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hcb_int : closedBall q (r / 2) ⊆ interior D := (Metric.closedBall_subset_ball
    (half_lt_self hr_pos)).trans (interior_maximal hr_ball isOpen_ball)
  obtain ⟨M_hi, hM_hi⟩ :=
    (isCompact_closedBall q (r / 2)).bddAbove_image (hh.continuousOn_toReal_interior.mono hcb_int)
  have hcoeff : 0 < τ + η⁻¹ := by positivity
  let C_dir : ℝ :=
    (τ + η⁻¹)⁻¹ * (linearSumCLM g (q - pStar) + η⁻¹ * fderiv ℝ hReal q (q - pStar))
  have hdir_ge (n : ℕ) : C_dir ≤ fderiv ℝ hReal (u n) (q - pStar) := by
    let F' := -(linearSumCLM g) + (τ + η⁻¹) • fderiv ℝ hReal (u n) - η⁻¹ • fderiv ℝ hReal q
    have htan := (strongConvexOn_zero.mpr (convexOn_simplexMirrorObj hh g hτ hη q))
      |>.add_add_le_of_hasFDerivWithinAt (interior_subset (hu_int n)) hp_dom
        (hasFDerivAt_simplexMirrorObj hh g τ η q (hu_int n)).hasFDerivWithinAt
    rw [show pStar - u n = -(t n • (q - pStar)) by ext a; simp [u],
      map_neg, map_smul, smul_eq_mul] at htan
    have htan' : simplexMirrorObj h g τ η q (u n) + -(t n * F' (q - pStar)) ≤
        simplexMirrorObj h g τ η q pStar := by
      simpa only [F', hReal, zero_div, zero_mul, add_zero] using htan
    have hmin_u : simplexMirrorObj h g τ η q pStar ≤ simplexMirrorObj h g τ η q (u n) :=
      hstep.2 (hu_std n)
    have hF'_ge : 0 ≤ F' (q - pStar) := nonneg_of_mul_nonneg_right (by linarith) (ht_pos n)
    simp only [F', sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul] at hF'_ge
    simpa only [C_dir, ← mul_assoc, inv_mul_cancel₀ hcoeff.ne', one_mul] using
      mul_le_mul_of_nonneg_left
        (by linarith : linearSumCLM g (q - pStar) + η⁻¹ * fderiv ℝ hReal q (q - pStar) ≤
          (τ + η⁻¹) * fderiv ℝ hReal (u n) (q - pStar)) (inv_nonneg.mpr hcoeff.le)
  have hlo_un (n : ℕ) : hReal q - |fderiv ℝ hReal q (pStar - q)| ≤ hReal (u n) := by
    have htan := (strongConvexOn_zero.mpr hh.convexOn_toReal).add_add_le_of_hasFDerivWithinAt
      (interior_subset hq) (interior_subset (hu_int n))
      (hh.differentiableAt_toReal hq).hasFDerivAt.hasFDerivWithinAt
    rw [show u n - q = (1 - t n) • (pStar - q) by ext a; simp [u]; ring,
      map_smul, smul_eq_mul] at htan
    simp only [zero_div, zero_mul, add_zero] at htan
    nlinarith [sub_nonneg.mpr (ht_le_one n), show 1 - t n ≤ 1 by linarith [ht_pos n],
      abs_nonneg (fderiv ℝ hReal q (pStar - q)), neg_abs_le (fderiv ℝ hReal q (pStar - q))]
  let B₀ : ℝ := M_hi - (hReal q - |fderiv ℝ hReal q (pStar - q)|) - min C_dir 0
  have hderiv_ball (n : ℕ) {z : A → ℝ} (hz : z ∈ closedBall q (r / 2)) :
      fderiv ℝ hReal (u n) (z - q) ≤ B₀ := by
    have htan := (strongConvexOn_zero.mpr hh.convexOn_toReal).add_add_le_of_hasFDerivWithinAt
      (interior_subset (hu_int n)) (interior_subset (hcb_int hz))
      (hh.differentiableAt_toReal (hu_int n)).hasFDerivAt.hasFDerivWithinAt
    rw [show z - u n = (1 - t n) • (q - pStar) + (z - q) by ext a; simp [u]; ring,
      map_add, map_smul, smul_eq_mul] at htan
    simp only [zero_div, zero_mul, add_zero] at htan
    have h1 := mul_le_mul_of_nonneg_left ((min_le_left C_dir 0).trans (hdir_ge n))
      (sub_nonneg.mpr (ht_le_one n))
    have hterm : min C_dir 0 ≤ (1 - t n) * fderiv ℝ hReal (u n) (q - pStar) := by
      nlinarith [min_le_right C_dir 0, show 1 - t n ≤ 1 by linarith [ht_pos n]]
    linarith [hM_hi ⟨z, hz, rfl⟩, hlo_un n]
  have hgrad_bd (n : ℕ) : gradInfNorm hReal (u n) ≤ (r / 2)⁻¹ * max B₀ 0 := by
    rw [gradInfNorm_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    have hz_step (c : ℝ) (hc : |c| ≤ r / 2) :
        c * fderiv ℝ hReal (u n) (simplexUnitVec a) ≤ max B₀ 0 := by
      have hz_mem : q + c • simplexUnitVec a ∈ closedBall q (r / 2) := by
        simpa [mem_closedBall, dist_eq_norm, norm_smul, Real.norm_eq_abs, norm_simplexUnitVec]
      simpa [add_sub_cancel_left, map_smul, smul_eq_mul] using
        (hderiv_ball n hz_mem).trans (le_max_left B₀ 0)
    have hpos := hz_step (r / 2) (by rw [abs_of_pos hr2_pos])
    have hneg := hz_step (-(r / 2)) (by rw [abs_neg, abs_of_pos hr2_pos])
    have habs : (r / 2) * |fderiv ℝ hReal (u n) (simplexUnitVec a)| ≤ max B₀ 0 := by
      rw [← abs_of_pos hr2_pos, ← abs_mul]; exact abs_le.mpr ⟨by linarith, hpos⟩
    simpa only [← mul_assoc, inv_mul_cancel₀ hr2_pos.ne', one_mul] using
      mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hr2_pos.le)
  have hlim_inf := (tendsto_gradInfNorm_iff_tendsto_norm_fderiv hReal u).mpr
    (hh.tendsto_norm_fderiv_atTop hp_fr hu_int hu_lim)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hlim_inf ((r / 2)⁻¹ * max B₀ 0 + 1))
  linarith [hN N le_rfl, hgrad_bd N]

/-- **Simplex mirror three-point inequality**: for a simplex mirror potential `h`, `0 ≤ τ`,
`0 < η`, `q ∈ {p | IsProbDist p} ∩ interior {z | h z ≠ ⊤}`, and any minimizer `pStar` satisfying
`IsSimplexMirrorStep h g τ η q pStar`, every `p : A → ℝ` with `IsProbDist p` satisfies
`η⁻¹ * (D_h(pStar || q) + (1 + η * τ) * D_h(p || pStar) - D_h(p || q)) ≤
  ∑ a, (pStar a - p a) * g a - τ * ((h pStar).toReal - (h p).toReal)`. -/
theorem IsSimplexMirror.IsSimplexMirrorStep.three_point_le [Nonempty A] (hh : IsSimplexMirror h)
    {g : A → ℝ} {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 < η) {q pStar : A → ℝ}
    (hq_std : IsProbDist q) (hq : q ∈ interior {z | h z ≠ ⊤})
    (hstep : IsSimplexMirrorStep h g τ η q pStar) {p : A → ℝ} (hp : IsProbDist p) :
    η⁻¹ * (bregmanDivergence (fun z ↦ (h z).toReal) pStar q +
        (1 + η * τ) * bregmanDivergence (fun z ↦ (h z).toReal) p pStar -
        bregmanDivergence (fun z ↦ (h z).toReal) p q) ≤
      (∑ a : A, (pStar a - p a) * g a) - τ * ((h pStar).toReal - (h p).toReal) := by
  let hReal : (A → ℝ) → ℝ := fun z ↦ (h z).toReal; let F := simplexMirrorObj h g τ η q
  let F' := -(linearSumCLM g) + (τ + η⁻¹) • fderiv ℝ hReal pStar - η⁻¹ • fderiv ℝ hReal q
  have hpStar_int : pStar ∈ interior {z | h z ≠ ⊤} :=
    IsSimplexMirror.IsSimplexMirrorStep.mem_interior_effDom hh hτ hη hq_std hq hstep
  have hg : HasDerivWithinAt (fun t : ℝ ↦ F (pStar + t • (p - pStar)))
      (F' (p - pStar)) (Ioi (0 : ℝ)) (0 : ℝ) :=
    ((hasFDerivAt_simplexMirrorObj hh g τ η q hpStar_int).hasLineDerivAt (p - pStar)
      : HasDerivAt (fun t : ℝ ↦ F (pStar + t • (p - pStar)))
        (F' (p - pStar)) (0 : ℝ)).hasDerivWithinAt
  have hnonneg :
      ∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ slope (fun s : ℝ ↦ F (pStar + s • (p - pStar))) 0 s := by
    refine mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ ?_
    have hmem : IsProbDist (pStar + s • (p - pStar)) := by
      rw [show pStar + s • (p - pStar) = (1 - s) • pStar + s • p by ext a; simp; ring]
      exact PaperLib.Optimization.SimplexMixture.convex_isProbDist hstep.1 hp
        (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
    simp only [slope_def_field, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr (hstep.2 hmem)) hs.1.le
  have hvi := ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hg) hnonneg
  have h3 : (fderiv ℝ hReal pStar - fderiv ℝ hReal q) (p - pStar) =
      bregmanDivergence hReal p q - bregmanDivergence hReal p pStar -
        bregmanDivergence hReal pStar q := by
    linarith [bregmanDivergence_three_point hReal p pStar q]
  have htau_bd : τ * fderiv ℝ hReal pStar (p - pStar) =
      τ * (hReal p - hReal pStar - bregmanDivergence hReal p pStar) := by
    rw [bregmanDivergence_def]; ring
  have hF'_eval : F' (p - pStar) = (∑ a : A, (pStar a - p a) * g a) +
      τ * fderiv ℝ hReal pStar (p - pStar) +
        η⁻¹ * ((fderiv ℝ hReal pStar - fderiv ℝ hReal q) (p - pStar)) := by
    simp only [F', sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul, linearSumCLM_apply,
      Pi.sub_apply]
    rw [show (∑ a : A, (pStar a - p a) * g a) = -(∑ a : A, (p a - pStar a) * g a) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring]; ring
  rw [hF'_eval, htau_bd, h3] at hvi
  have hid : η⁻¹ * (bregmanDivergence hReal pStar q +
      (1 + η * τ) * bregmanDivergence hReal p pStar - bregmanDivergence hReal p q) =
      τ * bregmanDivergence hReal p pStar - η⁻¹ * (bregmanDivergence hReal p q -
        bregmanDivergence hReal p pStar - bregmanDivergence hReal pStar q) := by
    field_simp [hη.ne']; ring
  linarith

end SubproblemTheorems

end MirrorSubproblem

/-! ### 4. `ℓ₁` Strong Convexity, Uniqueness, and Vertex-Divergence Local Lipschitz Bound -/

section StrongConvexAndLipschitz

/-- `IsSimplexStrongConvex h lam` asserts that `lam > 0` and `p ↦ (h p).toReal` is
`lam`-strongly convex on `{p : A → ℝ | IsProbDist p}` wrt the `ℓ₁` norm (`PiLp 1`). -/
def IsSimplexStrongConvex {A : Type*} [Fintype A] (h : (A → ℝ) → EReal) (lam : ℝ) : Prop :=
  0 < lam ∧ StrongConvexOn (WithLp.toLp 1 '' {p : A → ℝ | IsProbDist p}) lam
    fun p : PiLp 1 (fun _ : A ↦ ℝ) ↦ (h (WithLp.ofLp p)).toReal

/-- Definitional unfolding of `Optimization.IsSimplexStrongConvex`. -/
theorem isSimplexStrongConvex_def {A : Type*} [Fintype A] (h : (A → ℝ) → EReal) (lam : ℝ) :
    IsSimplexStrongConvex h lam = (0 < lam ∧ StrongConvexOn
      (WithLp.toLp 1 '' {p : A → ℝ | IsProbDist p}) lam
        fun p : PiLp 1 (fun _ : A ↦ ℝ) ↦ (h (WithLp.ofLp p)).toReal) := by
  unfold IsSimplexStrongConvex; rfl

/-- Coordinate `ℓ₁` strong convexity characterization of `Optimization.IsSimplexStrongConvex` on
`{p : A → ℝ | IsProbDist p}`. -/
theorem isSimplexStrongConvex_iff {A : Type*} [Fintype A] {h : (A → ℝ) → EReal} {lam : ℝ} :
    IsSimplexStrongConvex h lam ↔ 0 < lam ∧ ∀ p : A → ℝ, IsProbDist p → ∀ q : A → ℝ, IsProbDist q →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → (h (a • p + b • q)).toReal ≤
        a * (h p).toReal + b * (h q).toReal - a * b * (lam / 2 * l1VecNorm (p - q) ^ 2) := by
  have hcomb (a b : ℝ) (p q : A → ℝ) :
      WithLp.ofLp (a • WithLp.toLp 1 p + b • WithLp.toLp 1 q) = a • p + b • q := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add, WithLp.ofLp_toLp]
  have hdiff (p q : A → ℝ) : ‖WithLp.toLp 1 p - WithLp.toLp 1 q‖ = l1VecNorm (p - q) := by
    rw [← WithLp.toLp_sub, ← l1VecNorm_eq_norm_toLp]
  have hS_conv : Convex ℝ (WithLp.toLp 1 '' {p : A → ℝ | IsProbDist p}) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    exact ⟨a • p + b • q, PaperLib.Optimization.SimplexMixture.convex_isProbDist hp hq ha hb hab, by
      rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]⟩
  rw [isSimplexStrongConvex_def]; constructor
  · rintro ⟨hlam, _, hsc⟩; refine ⟨hlam, fun p hp q hq a b ha hb hab ↦ ?_⟩
    simpa only [hcomb, hdiff, WithLp.ofLp_toLp, smul_eq_mul] using
      hsc ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ha hb hab
  · rintro ⟨hlam, hsc⟩; refine ⟨hlam, hS_conv, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    simpa only [hcomb, hdiff, WithLp.ofLp_toLp, smul_eq_mul] using hsc p hp q hq a b ha hb hab

/-- Quadratic `ℓ₁` lower bound on the Bregman divergence of a `lam`-strongly convex simplex mirror
potential: `(lam / 2) * l1VecNorm (p - q) ^ 2 ≤ bregmanDivergence (fun z ↦ (h z).toReal) p q`. -/
theorem IsSimplexStrongConvex.bregmanDivergence_ge {A : Type*} [Fintype A]
    {h : (A → ℝ) → EReal} {lam : ℝ} (hsc : IsSimplexStrongConvex h lam) (hh : IsSimplexMirror h)
    {p q : A → ℝ} (hp : IsProbDist p) (hq_std : IsProbDist q)
    (hq : q ∈ interior {z | h z ≠ ⊤}) :
    lam / 2 * l1VecNorm (p - q) ^ 2 ≤ bregmanDivergence (fun z ↦ (h z).toReal) p q := by
  let hReal : (A → ℝ) → ℝ := fun z ↦ (h z).toReal; let φ : ℝ → ℝ := fun t ↦ hReal (q + t • (p - q))
  have hderiv : HasDerivWithinAt φ (fderiv ℝ hReal q (p - q)) (Ioi 0) 0 :=
    ((hh.differentiableAt_toReal hq).hasFDerivAt.hasLineDerivAt (p - q)).hasDerivWithinAt
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
      slope φ 0 t ≤ hReal p - hReal q - (1 - t) * (lam / 2 * l1VecNorm (p - q) ^ 2) := by
    intro t ht
    have hsc_t := (isSimplexStrongConvex_iff.mp hsc).2 q hq_std p hp (1 - t) t
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • q + t • p = q + t • (p - q) by ext a; simp; ring,
      l1VecNorm_sub_comm q p] at hsc_t
    simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero]
    rw [div_le_iff₀ ht.1]; nlinarith
  have hlim : Tendsto (fun t : ℝ ↦ hReal p - hReal q - (1 - t) * (lam / 2 * l1VecNorm (p - q) ^ 2))
      (𝓝[>] 0) (𝓝 (hReal p - hReal q - (1 - 0) * (lam / 2 * l1VecNorm (p - q) ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hle := le_of_tendsto_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv)
    hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  rw [bregmanDivergence_def]; linarith

/-- Uniqueness of the simplex mirror proximal minimizer under `IsSimplexStrongConvex`. -/
theorem IsSimplexMirrorStep.eq_of_isSimplexStrongConvex {A : Type*} [Fintype A] [Nonempty A]
    {h : (A → ℝ) → EReal} {g : A → ℝ} {τ η : ℝ} {q p₁ p₂ : A → ℝ}
    (hstep₁ : IsSimplexMirrorStep h g τ η q p₁) (hstep₂ : IsSimplexMirrorStep h g τ η q p₂)
    (hh : IsSimplexMirror h) {lam : ℝ} (hsc : IsSimplexStrongConvex h lam)
    (hτ : 0 ≤ τ) (hη : 0 < η) (hq_std : IsProbDist q) (hq : q ∈ interior {z | h z ≠ ⊤}) :
    p₁ = p₂ := by
  have hp₁ := IsSimplexMirror.IsSimplexMirrorStep.mem_interior_effDom hh hτ hη hq_std hq hstep₁
  have hp₂ := IsSimplexMirror.IsSimplexMirrorStep.mem_interior_effDom hh hτ hη hq_std hq hstep₂
  have h3_1 := IsSimplexMirror.IsSimplexMirrorStep.three_point_le hh hτ hη hq_std hq hstep₁ hstep₂.1
  have h3_2 := IsSimplexMirror.IsSimplexMirrorStep.three_point_le hh hτ hη hq_std hq hstep₂ hstep₁.1
  have hD₁ := hsc.bregmanDivergence_ge hh hstep₂.1 hstep₁.1 hp₁
  have hD₂ := hsc.bregmanDivergence_ge hh hstep₁.1 hstep₂.1 hp₂
  rw [l1VecNorm_sub_comm p₂ p₁] at hD₁
  have hsum_g : (∑ a : A, (p₁ a - p₂ a) * g a) + ∑ a : A, (p₂ a - p₁ a) * g a = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun a _ ↦ by ring
  have hsum : η⁻¹ * (1 + η * τ) * (bregmanDivergence (fun z ↦ (h z).toReal) p₂ p₁ +
      bregmanDivergence (fun z ↦ (h z).toReal) p₁ p₂) ≤ 0 := by linarith
  have hD_le := nonpos_of_mul_nonpos_right hsum (by positivity : 0 < η⁻¹ * (1 + η * τ))
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hnorm_zero : l1VecNorm (p₁ - p₂) = 0 := by
    nlinarith [sq_nonneg (l1VecNorm (p₁ - p₂)), l1VecNorm_nonneg (p₁ - p₂),
      show l1VecNorm (p₁ - p₂) ^ 2 ≤ 0 by nlinarith]
  exact sub_eq_zero.mp (l1VecNorm_eq_zero_iff.mp hnorm_zero)

/-- One-sided vertex-divergence Lipschitz lower bound on the simplex: if `p₁ ∈ interior (dom h)`
has all vertex Bregman divergences `D_h(e_a || p₁) ≤ M`, then for any `p₂` on the simplex,
`(h p₁).toReal - (h p₂).toReal ≤ (simplexMirrorBound h + M / 2) * l1VecNorm (p₂ - p₁)`. -/
theorem IsSimplexMirror.toReal_sub_le_of_bregmanDivergence_vertex_le
    {A : Type*} [Fintype A] [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {p₁ p₂ : A → ℝ} (hp₁_std : IsProbDist p₁) (hp₁ : p₁ ∈ interior {z | h z ≠ ⊤})
    (hp₂_std : IsProbDist p₂) {M : ℝ}
    (hvert : ∀ a : A,
      bregmanDivergence (fun z ↦ (h z).toReal) (simplexUnitVec a) p₁ ≤ M) :
    (h p₁).toReal - (h p₂).toReal ≤ (simplexMirrorBound h + M / 2) * l1VecNorm (p₂ - p₁) := by
  let hReal : (A → ℝ) → ℝ := fun z ↦ (h z).toReal
  let g : A → ℝ := fun a ↦ fderiv ℝ hReal p₁ (simplexUnitVec a)
  let hi := Finset.univ.sup' Finset.univ_nonempty g
  let lo := Finset.univ.inf' Finset.univ_nonempty g
  let c : ℝ := (hi + lo) / 2
  have hdiff_g (a b : A) : g a - g b ≤ 2 * simplexMirrorBound h + M := by
    have hD (x : A) : bregmanDivergence hReal (simplexUnitVec x) p₁ =
        hReal (simplexUnitVec x) - hReal p₁ - (g x - fderiv ℝ hReal p₁ p₁) := by
      rw [bregmanDivergence_def, map_sub]
    linarith [hD a, hD b, hh.bregmanDivergence_nonneg
      (hh.mem_effDom_of_isProbDist (isProbDist_simplexUnitVec a)) hp₁, hvert b,
      abs_le.mp (hh.abs_toReal_le_mirrorBound (isProbDist_simplexUnitVec a)),
      abs_le.mp (hh.abs_toReal_le_mirrorBound (isProbDist_simplexUnitVec b))]
  obtain ⟨a_hi, -, ha_hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  obtain ⟨a_lo, -, ha_lo⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have hosc : hi - lo ≤ 2 * simplexMirrorBound h + M := by
    dsimp only [hi, lo]; rw [ha_hi, ha_lo]; exact hdiff_g a_hi a_lo
  have hcenter (a : A) : |g a - c| ≤ simplexMirrorBound h + M / 2 := by
    dsimp only [c]; exact abs_le.mpr ⟨by linarith [Finset.inf'_le g (Finset.mem_univ a)],
      by linarith [Finset.le_sup' g (Finset.mem_univ a)]⟩
  have htan := (strongConvexOn_zero.mpr hh.convexOn_toReal).add_add_le_of_hasFDerivWithinAt
    (interior_subset hp₁) (hh.mem_effDom_of_isProbDist hp₂_std)
    (hh.differentiableAt_toReal hp₁).hasFDerivAt.hasFDerivWithinAt
  have hlin : fderiv ℝ hReal p₁ (p₁ - p₂) = ∑ a : A, (p₁ a - p₂ a) * (g a - c) := by
    have h0 : ∑ a : A, (p₁ a - p₂ a) * c = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp₁_std.sum_eq_one, hp₂_std.sum_eq_one,
        sub_self, zero_mul]
    have h1 : fderiv ℝ hReal p₁ (p₁ - p₂) = ∑ a : A, (p₁ a - p₂ a) * g a := by
      conv_lhs => rw [← sum_smul_simplexUnitVec (p₁ - p₂)]
      simp only [map_sum, map_smul, smul_eq_mul, g, Pi.sub_apply]
    rw [h1, ← sub_zero (∑ a : A, (p₁ a - p₂ a) * g a), ← h0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hneg_tan : hReal p₁ - hReal p₂ ≤ fderiv ℝ hReal p₁ (p₁ - p₂) := by
    rw [show p₂ - p₁ = -(p₁ - p₂) by abel, map_neg] at htan; linarith
  have hbd : ∑ a : A, (p₁ a - p₂ a) * (g a - c) ≤
      (simplexMirrorBound h + M / 2) * l1VecNorm (p₂ - p₁) := by
    rw [← l1VecNorm_sub_comm p₁ p₂, l1VecNorm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    calc (p₁ a - p₂ a) * (g a - c) ≤ |(p₁ a - p₂ a) * (g a - c)| := le_abs_self _
      _ = |p₁ a - p₂ a| * |g a - c| := abs_mul _ _
      _ ≤ (simplexMirrorBound h + M / 2) * |(p₁ - p₂) a| := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hcenter a) (abs_nonneg _)
  linarith [hneg_tan, hlin, hbd]

/-- Symmetric vertex-divergence local Lipschitz bound: if `p₁, p₂` both lie in
`{p | IsProbDist p} ∩ interior (dom h)` with vertex Bregman divergences `≤ M`, then
`|(h p₂).toReal - (h p₁).toReal| ≤ (simplexMirrorBound h + M / 2) * l1VecNorm (p₂ - p₁)`. -/
theorem IsSimplexMirror.abs_sub_le_of_bregmanDivergence_vertex_le
    {A : Type*} [Fintype A] [Nonempty A] {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {p₁ p₂ : A → ℝ} (hp₁_std : IsProbDist p₁) (hp₁ : p₁ ∈ interior {z | h z ≠ ⊤})
    (hp₂_std : IsProbDist p₂) (hp₂ : p₂ ∈ interior {z | h z ≠ ⊤}) {M : ℝ}
    (hvert₁ : ∀ a : A, bregmanDivergence (fun z ↦ (h z).toReal) (simplexUnitVec a) p₁ ≤ M)
    (hvert₂ : ∀ a : A, bregmanDivergence (fun z ↦ (h z).toReal) (simplexUnitVec a) p₂ ≤ M) :
    |(h p₂).toReal - (h p₁).toReal| ≤ (simplexMirrorBound h + M / 2) * l1VecNorm (p₂ - p₁) := by
  have h1 := hh.toReal_sub_le_of_bregmanDivergence_vertex_le hp₁_std hp₁ hp₂_std hvert₁
  have h2 := hh.toReal_sub_le_of_bregmanDivergence_vertex_le hp₂_std hp₂ hp₁_std hvert₂
  rw [l1VecNorm_sub_comm p₁ p₂] at h2; exact abs_le.mpr ⟨by linarith, by linarith⟩

end StrongConvexAndLipschitz

/-! ### 5. Concrete Positive and Negative Simplex Mirror Witnesses -/

section Witnesses

/-- The quadratic mirror potential `p ↦ (1 / 2) * ∑ a, p a ^ 2` lifted to `EReal`. -/
noncomputable def halfSqNormMirror {A : Type*} [Fintype A] (p : A → ℝ) : EReal :=
  (((1 / 2 : ℝ) * ∑ a : A, p a ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `Optimization.halfSqNormMirror`. -/
theorem halfSqNormMirror_def {A : Type*} [Fintype A] (p : A → ℝ) : halfSqNormMirror p =
    (((1 / 2 : ℝ) * ∑ a : A, p a ^ 2 : ℝ) : EReal) := by unfold halfSqNormMirror; rfl

/-- Real evaluation of `Optimization.halfSqNormMirror`. -/
@[simp, grind =]
theorem toReal_halfSqNormMirror {A : Type*} [Fintype A] (p : A → ℝ) :
    (halfSqNormMirror p).toReal = (1 / 2 : ℝ) * ∑ a : A, p a ^ 2 := by
  rw [halfSqNormMirror_def, EReal.toReal_coe]

/-- The quadratic potential `Optimization.halfSqNormMirror` is a simplex mirror map on any
finite type `A`. -/
theorem isSimplexMirror_halfSqNormMirror (A : Type*) [Fintype A] :
    IsSimplexMirror (halfSqNormMirror (A := A)) := by
  have hdom : {z : A → ℝ | halfSqNormMirror z ≠ ⊤} = Set.univ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, halfSqNormMirror_def]
    exact EReal.coe_ne_top _
  have hconv : ConvexOn ℝ Set.univ (fun p : A → ℝ ↦ (1 / 2 : ℝ) * ∑ a : A, p a ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hpt (i : A) : (a * x i + b * y i) ^ 2 ≤ a * x i ^ 2 + b * y i ^ 2 := by
      have hid : a * x i ^ 2 + b * y i ^ 2 - (a * x i + b * y i) ^ 2 =
          (a + b) * (a * x i ^ 2 + b * y i ^ 2) - (a * x i + b * y i) ^ 2 := by rw [hab, one_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      at hsum ⊢; linarith
  refine ⟨fun _ ↦ by rw [halfSqNormMirror_def]; exact EReal.coe_ne_bot _,
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous, ?_,
    hdom ▸ Set.subset_univ _, fun p _ ↦ ?_, fun p hp ↦ ?_⟩
  · have hsub : {p : (A → ℝ) × ℝ | halfSqNormMirror p.1 ≤ (p.2 : EReal)} =
        {p : (A → ℝ) × ℝ | (1 / 2 : ℝ) * ∑ a : A, p.1 a ^ 2 ≤ p.2} := by
      ext p; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, halfSqNormMirror_def, EReal.coe_le_coe_iff]
    rw [hsub]; simpa only [Set.mem_univ, true_and] using hconv.convex_epigraph
  · simpa only [toReal_halfSqNormMirror] using
      (DifferentiableAt.fun_sum fun a _ ↦ (differentiableAt_apply a p).fun_pow 2).const_mul _
  · rw [hdom, frontier_univ] at hp; exact hp.elim

/-- On a finite nonempty type `A`, `Optimization.halfSqNormMirror` is `(Fintype.card A : ℝ)⁻¹`-
strongly convex with respect to the `ℓ₁` norm on `{p : A → ℝ | IsProbDist p}`. -/
theorem isSimplexStrongConvex_halfSqNormMirror (A : Type*) [Fintype A] [Nonempty A] :
    IsSimplexStrongConvex (halfSqNormMirror (A := A)) (1 / (Fintype.card A : ℝ)) := by
  rw [isSimplexStrongConvex_iff]
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨one_div_pos.mpr hcard_pos, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [toReal_halfSqNormMirror, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcs : l1VecNorm (p - q) ^ 2 ≤ (Fintype.card A : ℝ) * ∑ i : A, (p i - q i) ^ 2 := by
    rw [l1VecNorm_def]; simp only [Pi.sub_apply]
    simpa only [Finset.card_univ, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset A)) (f := fun i ↦ |p i - q i|))
  have hdiv : (1 / (Fintype.card A : ℝ)) / 2 * l1VecNorm (p - q) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : A, (p i - q i) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hcard_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul, ← one_div] at hmul; linarith
  have hid : (1 / 2 : ℝ) * ∑ i : A, (a * p i + b * q i) ^ 2 =
      a * ((1 / 2 : ℝ) * ∑ i : A, p i ^ 2) + b * ((1 / 2 : ℝ) * ∑ i : A, q i ^ 2) -
        a * b * ((1 / 2 : ℝ) * ∑ i : A, (p i - q i) ^ 2) := by
    have hpt (i : A) :
        (a * p i + b * q i) ^ 2 = a * p i ^ 2 + b * q i ^ 2 - a * b * (p i - q i) ^ 2 := by
      have hid1 : (a * p i + b * q i) ^ 2 + a * b * (p i - q i) ^ 2 =
          (a + b) * (a * p i ^ 2 + b * q i ^ 2) := by ring
      rw [hab, one_mul] at hid1; linarith
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hid]; nlinarith [mul_nonneg ha hb]

/-- **Sharpness counterexample**: the indicator potential of `[0, ∞)²` on `Fin 2 → ℝ` satisfies
convexity, lower semicontinuity, and hypercube containment, yet fails `IsSimplexMirror` because
its gradient stays `0` along interior sequences approaching the boundary `(0, 1)`. -/
theorem not_isSimplexMirror_zero_sub_nonneg :
    ¬ IsSimplexMirror (fun p : Fin 2 → ℝ ↦
      by classical exact if ∀ a : Fin 2, 0 ≤ p a then (0 : EReal) else ⊤) := by
  classical
  let h₀ : (Fin 2 → ℝ) → EReal :=
    fun p ↦ by classical exact if ∀ a : Fin 2, 0 ≤ p a then (0 : EReal) else ⊤
  intro (hh : IsSimplexMirror h₀)
  let D : Set (Fin 2 → ℝ) := {z | h₀ z ≠ ⊤}
  have hD_eq : D = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ici (0 : ℝ) := by
    ext z; simp only [D, h₀, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ici,
      true_implies, ne_eq, ite_eq_right_iff, EReal.zero_ne_top, imp_false, not_not]
  have hD_int : interior D = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ) := by
    rw [hD_eq, interior_pi_set Set.finite_univ]; simp_rw [interior_Ici]
  let p₀ : Fin 2 → ℝ := fun a ↦ if a = 0 then 0 else 1
  let u : ℕ → Fin 2 → ℝ := fun n a ↦ if a = 0 then ((n : ℝ) + 2)⁻¹ else 1
  have hp₀_fr : p₀ ∈ frontier D := by
    refine ⟨subset_closure (by rw [hD_eq]; intro a _; fin_cases a <;> norm_num [p₀]), ?_⟩
    rw [hD_int]; intro hp₀_i; have h0 := hp₀_i 0 (Set.mem_univ 0); simp [p₀] at h0
  have hu_int (n : ℕ) : u n ∈ interior D := by
    rw [hD_int]; intro a _; fin_cases a
    · simp only [u, Set.mem_Ioi]; positivity
    · norm_num [u]
  have hu_lim : Tendsto u atTop (𝓝 p₀) := by
    rw [tendsto_pi_nhds]; intro a
    fin_cases a <;> [exact tendsto_inv_add_two_real; exact tendsto_const_nhds]
  have hfderiv_zero (n : ℕ) : fderiv ℝ (fun z ↦ (h₀ z).toReal) (u n) = 0 := by
    have hev : (fun z ↦ (h₀ z).toReal) =ᶠ[𝓝 (u n)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_interior.mem_nhds (hu_int n)] with z hz
      have hhz : ∀ a : Fin 2, 0 ≤ z a := by simpa [D, h₀] using interior_subset hz
      change (if ∀ a : Fin 2, 0 ≤ z a then (0 : EReal) else ⊤).toReal = 0
      rw [ite_eq_left hhz, EReal.toReal_zero]
    exact ((hasFDerivAt_const (0 : ℝ) (u n)).congr_of_eventuallyEq hev).fderiv
  have hlim_inf := hh.tendsto_norm_fderiv_atTop hp₀_fr hu_int hu_lim
  simp_rw [hfderiv_zero, norm_zero] at hlim_inf
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hlim_inf 1); linarith [hN N le_rfl]

end Witnesses

end Optimization
