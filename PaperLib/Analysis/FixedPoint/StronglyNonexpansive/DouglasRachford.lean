module

public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Defs
public import PaperLib.Optimization.GameTheory.InverseVariationalInequality

/-!
# The $r$-Set Douglas–Rachford Operator

This module defines the Hilbert-space reflection across a nonempty closed convex subset, the
$r$-set composite reflection $\mathcal{V}_{\{C_i\}_{i=1}^r}$, and the $r$-set Douglas–Rachford
operator $\mathcal{T}_{\{C_i\}_{i=1}^r} = \frac{1}{2}(\mathrm{Id} +
\mathcal{V}_{\{C_i\}_{i=1}^r})$, establishes that $\mathcal{T}_{\{C_i\}_{i=1}^r}$ is firmly
nonexpansive, $(1/2)$-averaged, and strongly nonexpansive, proves Censor–Mansour's fixed-point
characterization under nonempty interior $\mathrm{int}\bigl(\bigcap_{i=1}^r C_i\bigr) \ne
\emptyset$, and supplies concrete witnesses on $\mathbb{R}^2$.

## Main definitions

- `PaperLib.StronglyNonexpansive.hilbertReflection`: reflection
  $\mathcal{R}_C = 2 P_C - \mathrm{Id}$ across a nonempty closed convex set $C$.
- `PaperLib.StronglyNonexpansive.compositeReflection`: composite reflection
  $\mathcal{V}_{\{C_i\}_{i=1}^r} = \mathcal{R}_{C_{r-1}} \circ \dots \circ \mathcal{R}_{C_0}$.
- `PaperLib.StronglyNonexpansive.rSetDouglasRachford`: $r$-set Douglas–Rachford operator
  $\mathcal{T}_{\{C_i\}_{i=1}^r} = \frac{1}{2}(\mathrm{Id} + \mathcal{V}_{\{C_i\}_{i=1}^r})$.

## Main results

- `PaperLib.StronglyNonexpansive.hilbertReflection_def`,
  `PaperLib.StronglyNonexpansive.hilbertReflection_apply`,
  `PaperLib.StronglyNonexpansive.hilbertReflection_eq_self`,
  `PaperLib.StronglyNonexpansive.lipschitzWith_one_hilbertReflection`: pointwise API and
  $1$-Lipschitz continuity of Hilbert reflections.
- `PaperLib.StronglyNonexpansive.compositeReflection_def`,
  `PaperLib.StronglyNonexpansive.compositeReflection_zero`,
  `PaperLib.StronglyNonexpansive.compositeReflection_succ_last`,
  `PaperLib.StronglyNonexpansive.lipschitzWith_one_compositeReflection`: recursive API and
  $1$-Lipschitz continuity of composite reflections.
- `PaperLib.StronglyNonexpansive.rSetDouglasRachford_def`,
  `PaperLib.StronglyNonexpansive.rSetDouglasRachford_apply`,
  `PaperLib.StronglyNonexpansive.isFirmlyNonexpansive_rSetDouglasRachford`,
  `PaperLib.StronglyNonexpansive.isAveraged_one_half_rSetDouglasRachford`,
  `PaperLib.StronglyNonexpansive.isStronglyNonexpansive_rSetDouglasRachford`: pointwise API,
  firm nonexpansiveness, $(1/2)$-averagedness, and strong nonexpansiveness of
  $\mathcal{T}_{\{C_i\}_{i=1}^r}$.
- `PaperLib.StronglyNonexpansive.fixedPoints_rSetDouglasRachford_eq_compositeReflection`,
  `PaperLib.StronglyNonexpansive.iInter_subset_fixedPoints_rSetDouglasRachford`,
  `PaperLib.StronglyNonexpansive.fixedPoints_rSetDouglasRachford_eq_iInter`: Censor–Mansour
  fixed-point identity $\mathrm{Fix}(\mathcal{T}_{\{C_i\}}) = \bigcap_i C_i$ whenever
  $\mathrm{int}\bigl(\bigcap_i C_i\bigr) \ne \emptyset$.
- `PaperLib.StronglyNonexpansive.fixedPoints_rSetDouglasRachford_shiftedBalls`,
  `PaperLib.StronglyNonexpansive.fixedPoints_rSetDouglasRachford_duplicateSubspace`: positive and
  sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer, Cham, 2017. DOI: 10.1007/978-3-319-48311-5.
- A. Cegielski, *Iterative Methods for Fixed Point Problems in Hilbert Spaces*, Springer, 2012.
  DOI: 10.1007/978-3-642-30901-4.
- H. H. Bauschke, S. M. Moffat, and X. Wang, *Firmly Nonexpansive Mappings and Maximally Monotone
  Operators: Correspondence and Duality*, Set-Valued and Variational Analysis 20 (2011), no. 1,
  131–153. DOI: 10.1007/s11228-011-0187-7.
- J. M. Borwein and M. K. Tam, *A Cyclic Douglas–Rachford Iteration Scheme*, Journal of
  Optimization Theory and Applications 160 (2013), no. 1, 1–29.
  DOI: 10.1007/s10957-013-0381-x.
- H. Phan, *Linear convergence of the Douglas–Rachford method for two closed sets*, Optimization,
  2015. DOI: 10.1080/02331934.2015.1051532.
* Kay Barshad, Aviv Gibali, Simeon Reich, *Unrestricted Douglas-Rachford algorithms for solving
  convex feasibility problems in Hilbert space*, arXiv:2204.00275 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.StronglyNonexpansive

open scoped InnerProductSpace

section RSetDouglasRachford

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The reflection $\mathcal{R}_C := 2 P_C - \mathrm{Id}$ with respect to a nonempty closed
convex subset $C \subseteq E$. -/
@[expose] noncomputable def hilbertReflection (C : Set E) (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) : E → E :=
  krasnoselskiiAvg 2 (GameTheory.hilbertProjection C hne hcl.isComplete hconv)

/-- Definitional equality for `hilbertReflection`. -/
theorem hilbertReflection_def (C : Set E) (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) :
    hilbertReflection C hne hcl hconv =
      krasnoselskiiAvg 2 (GameTheory.hilbertProjection C hne hcl.isComplete hconv) :=
  rfl

/-- Pointwise formula for `hilbertReflection`: $\mathcal{R}_C(x) = 2 P_C(x) - x$. -/
@[simp, grind =]
theorem hilbertReflection_apply (C : Set E) (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) (x : E) :
    hilbertReflection C hne hcl hconv x =
      (2 : ℝ) • GameTheory.hilbertProjection C hne hcl.isComplete hconv x - x := by
  rw [hilbertReflection_def, krasnoselskiiAvg_apply]
  module

/-- A point in $C$ is fixed by `hilbertReflection C`. -/
theorem hilbertReflection_eq_self (C : Set E) (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) {x : E} (hx : x ∈ C) :
    hilbertReflection C hne hcl hconv x = x := by
  rw [hilbertReflection_apply, GameTheory.hilbertProjection_eq_self hne hcl.isComplete hconv hx]
  module

/-- Every reflection $\mathcal{R}_C$ across a nonempty closed convex set is $1$-Lipschitz. -/
theorem lipschitzWith_one_hilbertReflection (C : Set E) (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) :
    LipschitzWith 1 (hilbertReflection C hne hcl hconv) := by
  have hfirm : IsFirmlyNonexpansive (GameTheory.hilbertProjection C hne hcl.isComplete hconv) :=
    GameTheory.isFirmlyNonexpansive_hilbertProjection C hne hcl.isComplete hconv
  have heq : hilbertReflection C hne hcl hconv =
      fun x ↦ (2 : ℝ) • GameTheory.hilbertProjection C hne hcl.isComplete hconv x - x :=
    funext (hilbertReflection_apply C hne hcl hconv)
  rw [heq]
  exact isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp hfirm

/-- The composite reflection operator $\mathcal{V}_{\{C_i\}_{i=0}^{r-1}} :=
\mathcal{R}_{C_{r-1}} \circ \dots \circ \mathcal{R}_{C_0}$ for a finite family of nonempty closed
convex sets. -/
@[expose] noncomputable def compositeReflection (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    E → E :=
  finComp r (fun i ↦ hilbertReflection (C i) (hne i) (hcl i) (hconv i))

/-- Definitional equality for `compositeReflection`. -/
theorem compositeReflection_def (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    compositeReflection r C hne hcl hconv =
      finComp r (fun i ↦ hilbertReflection (C i) (hne i) (hcl i) (hconv i)) :=
  rfl

/-- Empty composite reflection is the identity operator. -/
@[simp, grind =]
theorem compositeReflection_zero (C : Fin 0 → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    compositeReflection 0 C hne hcl hconv = id :=
  rfl

/-- Recursive step for `compositeReflection` on `Fin (r + 1)`. -/
@[simp, grind =]
theorem compositeReflection_succ_last (r : ℕ) (C : Fin (r + 1) → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    compositeReflection (r + 1) C hne hcl hconv =
      hilbertReflection (C (Fin.last r)) (hne (Fin.last r)) (hcl (Fin.last r))
          (hconv (Fin.last r)) ∘
        compositeReflection r (fun i ↦ C i.castSucc) (fun i ↦ hne i.castSucc)
          (fun i ↦ hcl i.castSucc) (fun i ↦ hconv i.castSucc) :=
  rfl

/-- Every composite reflection $\mathcal{V}_{\{C_i\}}$ is $1$-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_compositeReflection (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    LipschitzWith 1 (compositeReflection r C hne hcl hconv) :=
  lipschitzWith_one_finComp r _ fun i ↦
    lipschitzWith_one_hilbertReflection (C i) (hne i) (hcl i) (hconv i)

/-- The $r$-set Douglas–Rachford operator $\mathcal{T}_{\{C_i\}} :=
\frac{1}{2}(\mathrm{Id} + \mathcal{V}_{\{C_i\}})$. -/
@[expose] noncomputable def rSetDouglasRachford (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    E → E :=
  fun x ↦ (1 / 2 : ℝ) • (x + compositeReflection r C hne hcl hconv x)

/-- Definitional equality for `rSetDouglasRachford`. -/
theorem rSetDouglasRachford_def (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    rSetDouglasRachford r C hne hcl hconv =
      fun x ↦ (1 / 2 : ℝ) • (x + compositeReflection r C hne hcl hconv x) :=
  rfl

/-- Pointwise formula for `rSetDouglasRachford`. -/
@[grind =]
theorem rSetDouglasRachford_apply (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (x : E) :
    rSetDouglasRachford r C hne hcl hconv x =
      (1 / 2 : ℝ) • (x + compositeReflection r C hne hcl hconv x) :=
  rfl

/-- The $r$-set Douglas–Rachford operator is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_rSetDouglasRachford (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    IsFirmlyNonexpansive (rSetDouglasRachford r C hne hcl hconv) := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
  have heq : (fun x ↦ (2 : ℝ) • rSetDouglasRachford r C hne hcl hconv x - x) =
      compositeReflection r C hne hcl hconv := by
    ext x
    rw [rSetDouglasRachford_apply]
    module
  rw [heq]
  exact lipschitzWith_one_compositeReflection r C hne hcl hconv

/-- The $r$-set Douglas–Rachford operator is $(1/2)$-averaged. -/
theorem isAveraged_one_half_rSetDouglasRachford (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    IsAveraged (1 / 2 : ℝ) (rSetDouglasRachford r C hne hcl hconv) :=
  isFirmlyNonexpansive_iff_isAveraged_one_half.mp
    (isFirmlyNonexpansive_rSetDouglasRachford r C hne hcl hconv)

/-- The $r$-set Douglas–Rachford operator is strongly nonexpansive. -/
theorem isStronglyNonexpansive_rSetDouglasRachford (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    IsStronglyNonexpansive (rSetDouglasRachford r C hne hcl hconv) :=
  IsAveraged.isStronglyNonexpansive (isAveraged_one_half_rSetDouglasRachford r C hne hcl hconv)

/-- Fixed points of $\mathcal{T}_{\{C_i\}}$ coincide with fixed points of
$\mathcal{V}_{\{C_i\}}$. -/
theorem fixedPoints_rSetDouglasRachford_eq_compositeReflection (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    Function.fixedPoints (rSetDouglasRachford r C hne hcl hconv) =
      Function.fixedPoints (compositeReflection r C hne hcl hconv) := by
  ext x
  simp only [Function.mem_fixedPoints_iff, rSetDouglasRachford_apply]
  constructor
  · intro h
    have h2 : x + compositeReflection r C hne hcl hconv x = (2 : ℝ) • x := by
      have h' := congrArg (fun u : E ↦ (2 : ℝ) • u) h
      simpa only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using h'
    have hsub : compositeReflection r C hne hcl hconv x - x = 0 := by
      rw [← sub_eq_zero] at h2
      calc compositeReflection r C hne hcl hconv x - x
          = x + compositeReflection r C hne hcl hconv x - (2 : ℝ) • x := by module
        _ = 0 := h2
    exact sub_eq_zero.mp hsub
  · intro h
    rw [h, ← two_smul ℝ x, smul_smul]
    norm_num

/-- Every common point $z \in \bigcap_i C_i$ is a fixed point of $\mathcal{T}_{\{C_i\}}$. -/
theorem iInter_subset_fixedPoints_rSetDouglasRachford (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    (⋂ i : Fin r, C i) ⊆ Function.fixedPoints (rSetDouglasRachford r C hne hcl hconv) := by
  rw [fixedPoints_rSetDouglasRachford_eq_compositeReflection]
  intro x hx
  rw [Set.mem_iInter] at hx
  refine iInter_fixedPoints_subset_fixedPoints_finComp r _ ?_
  rw [Set.mem_iInter]
  intro i
  exact hilbertReflection_eq_self (C i) (hne i) (hcl i) (hconv i) (hx i)

private lemma hilbertReflection_ball_descent {C : Set E} (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : Convex ℝ C) {a : E} {ε : ℝ} (hε : 0 < ε) (hball : Metric.closedBall a ε ⊆ C)
    (y : E) :
    4 * ε * ‖y - GameTheory.hilbertProjection C hne hcl.isComplete hconv y‖ ≤
      ‖y - a‖ ^ 2 - ‖hilbertReflection C hne hcl hconv y - a‖ ^ 2 := by
  set p := GameTheory.hilbertProjection C hne hcl.isComplete hconv y
  have hid : ‖y - a‖ ^ 2 - ‖hilbertReflection C hne hcl hconv y - a‖ ^ 2 =
      4 * ⟪y - p, p - a⟫_ℝ := by
    have h1 : y - a = (p - a) + (y - p) := by abel
    have h2 : hilbertReflection C hne hcl hconv y - a = (p - a) - (y - p) := by
      rw [hilbertReflection_apply]
      module
    rw [h1, h2, norm_add_sq_real (p - a) (y - p), norm_sub_sq_real (p - a) (y - p),
      real_inner_comm (p - a) (y - p)]
    ring
  rw [hid]
  by_cases hyp : y = p
  · rw [hyp, sub_self, norm_zero, mul_zero, inner_zero_left, mul_zero]
  · have hpos : 0 < ‖y - p‖ := norm_sub_pos_iff.mpr hyp
    let w : E := a + (ε / ‖y - p‖) • (y - p)
    have hw_ball : w ∈ Metric.closedBall a ε := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hwa : w - a = (ε / ‖y - p‖) • (y - p) := by dsimp [w]; abel
      rw [hwa, norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    have hw_mem : w ∈ C := hball hw_ball
    have hvi : ⟪y - p, w - p⟫_ℝ ≤ 0 :=
      GameTheory.inner_hilbertProjection_le_zero hne hcl.isComplete hconv y hw_mem
    have hpa : p - a = (w - a) - (w - p) := by abel
    have hwa : w - a = (ε / ‖y - p‖) • (y - p) := by dsimp [w]; abel
    have hinner : ⟪y - p, w - a⟫_ℝ = ε * ‖y - p‖ := by
      rw [hwa, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    have hge : ε * ‖y - p‖ ≤ ⟪y - p, p - a⟫_ℝ := by
      rw [hpa, inner_sub_right, hinner]
      linarith
    linarith

private lemma compositeReflection_ball_descent (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    {a : E} {ε : ℝ} (hε : 0 < ε) (hball : Metric.closedBall a ε ⊆ ⋂ i : Fin r, C i)
    (z : E) :
    ‖compositeReflection r C hne hcl hconv z - a‖ ^ 2 ≤ ‖z - a‖ ^ 2 ∧
      (compositeReflection r C hne hcl hconv z = z → z ∈ ⋂ i : Fin r, C i) := by
  induction r with
  | zero =>
    refine ⟨le_rfl, fun _ ↦ Set.mem_iInter.mpr fun i ↦ i.elim0⟩
  | succ r ih =>
    have hball_prev : Metric.closedBall a ε ⊆ ⋂ i : Fin r, C i.castSucc := fun y hy ↦
      Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp (hball hy) i.castSucc
    have hball_last : Metric.closedBall a ε ⊆ C (Fin.last r) := fun y hy ↦
      Set.mem_iInter.mp (hball hy) (Fin.last r)
    obtain ⟨ih_norm, ih_fix⟩ := ih (fun i ↦ C i.castSucc) (fun i ↦ hne i.castSucc)
      (fun i ↦ hcl i.castSucc) (fun i ↦ hconv i.castSucc) hball_prev
    set u := compositeReflection r (fun i ↦ C i.castSucc) (fun i ↦ hne i.castSucc)
      (fun i ↦ hcl i.castSucc) (fun i ↦ hconv i.castSucc) z
    have hstep := hilbertReflection_ball_descent (hne (Fin.last r)) (hcl (Fin.last r))
      (hconv (Fin.last r)) hε hball_last u
    have hnonneg : 0 ≤ 4 * ε *
        ‖u - GameTheory.hilbertProjection (C (Fin.last r)) (hne (Fin.last r))
          (hcl (Fin.last r)).isComplete (hconv (Fin.last r)) u‖ := by
      positivity
    have hnorm_succ : ‖compositeReflection (r + 1) C hne hcl hconv z - a‖ ^ 2 ≤ ‖z - a‖ ^ 2 := by
      rw [compositeReflection_succ_last, Function.comp_apply]
      linarith
    refine ⟨hnorm_succ, fun hfix ↦ ?_⟩
    rw [compositeReflection_succ_last, Function.comp_apply] at hfix
    change hilbertReflection (C (Fin.last r)) (hne (Fin.last r)) (hcl (Fin.last r))
      (hconv (Fin.last r)) u = z at hfix
    have hle0 : 4 * ε *
        ‖u - GameTheory.hilbertProjection (C (Fin.last r)) (hne (Fin.last r))
          (hcl (Fin.last r)).isComplete (hconv (Fin.last r)) u‖ ≤ 0 := by
      rw [hfix] at hstep
      linarith
    have hnorm0 : ‖u - GameTheory.hilbertProjection (C (Fin.last r)) (hne (Fin.last r))
        (hcl (Fin.last r)).isComplete (hconv (Fin.last r)) u‖ ≤ 0 :=
      nonpos_of_mul_nonpos_right hle0 (by linarith)
    have hup : u = GameTheory.hilbertProjection (C (Fin.last r)) (hne (Fin.last r))
        (hcl (Fin.last r)).isComplete (hconv (Fin.last r)) u :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
    have hu_mem : u ∈ C (Fin.last r) := by
      rw [hup]
      exact GameTheory.hilbertProjection_mem _ _ _ _ _
    have hu_refl : hilbertReflection (C (Fin.last r)) (hne (Fin.last r)) (hcl (Fin.last r))
        (hconv (Fin.last r)) u = u :=
      hilbertReflection_eq_self _ _ _ _ hu_mem
    have huz : u = z := by rw [← hu_refl, hfix]
    have hz_prev : z ∈ ⋂ i : Fin r, C i.castSucc := ih_fix huz
    rw [Set.mem_iInter] at hz_prev ⊢
    refine Fin.lastCases ?_ hz_prev
    rwa [← huz]

/-- **Censor–Mansour fixed-point identity**: if a finite family $\{C_i\}_{i=0}^{r-1}$ of nonempty
closed convex subsets of a real Hilbert space satisfies $\mathrm{int}\bigl(\bigcap_{i} C_i\bigr)
\ne \emptyset$, then $\mathrm{Fix}(\mathcal{T}_{\{C_i\}}) = \bigcap_i C_i$. -/
theorem fixedPoints_rSetDouglasRachford_eq_iInter (r : ℕ) (C : Fin r → Set E)
    (hne : ∀ i, (C i).Nonempty) (hcl : ∀ i, IsClosed (C i)) (hconv : ∀ i, Convex ℝ (C i))
    (hint : (interior (⋂ i : Fin r, C i)).Nonempty) :
    Function.fixedPoints (rSetDouglasRachford r C hne hcl hconv) = ⋂ i : Fin r, C i := by
  refine subset_antisymm ?_ (iInter_subset_fixedPoints_rSetDouglasRachford r C hne hcl hconv)
  intro z hz
  rw [fixedPoints_rSetDouglasRachford_eq_compositeReflection] at hz
  obtain ⟨a, ha⟩ := hint
  obtain ⟨ε, hε, hball_open⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  have hball : Metric.closedBall a (ε / 2) ⊆ ⋂ i : Fin r, C i :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball_open.trans interior_subset)
  exact (compositeReflection_ball_descent r C hne hcl hconv (half_pos hε) hball z).2 hz.eq

end RSetDouglasRachford

/-! ### Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section DouglasRachfordWitnesses

/-- Two shifted unit closed balls in $\mathbb{R}^2$ have nonempty interior intersection and yield
$\mathrm{Fix}(\mathcal{T}_{\{C_0, C_1\}}) = C_0 \cap C_1$. -/
theorem fixedPoints_rSetDouglasRachford_shiftedBalls :
    let E := EuclideanSpace ℝ (Fin 2)
    let C : Fin 2 → Set E :=
      ![Metric.closedBall 0 2, Metric.closedBall (EuclideanSpace.single 0 1) 2]
    Function.fixedPoints (rSetDouglasRachford 2 C
      (fun i ↦ by
        fin_cases i
        · exact ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
        · exact ⟨EuclideanSpace.single 0 1, Metric.mem_closedBall_self (by norm_num)⟩)
      (fun i ↦ by fin_cases i <;> exact Metric.isClosed_closedBall)
      (fun i ↦ by fin_cases i <;> exact convex_closedBall _ _)) =
      ⋂ i : Fin 2, C i := by
  intro E C
  refine fixedPoints_rSetDouglasRachford_eq_iInter 2 C _ _ _ ?_
  refine ⟨0, mem_interior.mpr ⟨Metric.ball (0 : E) (1 / 2), fun x hx ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [Set.mem_iInter]
  intro i
  fin_cases i
  · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith)
  · refine Metric.mem_closedBall.mpr ?_
    have hsingle : ‖(EuclideanSpace.single 0 1 : E)‖ = 1 := by simp
    calc dist x (EuclideanSpace.single 0 1)
        = ‖x - EuclideanSpace.single 0 1‖ := dist_eq_norm _ _
      _ ≤ ‖x‖ + ‖(EuclideanSpace.single 0 1 : E)‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith

/-- Sharpness witness: when $C_0 = C_1 = \{0\} \times \mathbb{R} \subseteq \mathbb{R}^2$ (empty
interior intersection), the $2$-set Douglas–Rachford operator equals $\mathrm{Id}$ on all of
$\mathbb{R}^2$ and hence has strictly larger fixed-point set than $C_0 \cap C_1$. -/
theorem fixedPoints_rSetDouglasRachford_duplicateSubspace :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E →L[ℝ] ℝ := EuclideanSpace.proj 0
    let L : Set E := (LinearMap.ker f.toLinearMap : Set E)
    let hne : L.Nonempty := ⟨0, Submodule.zero_mem _⟩
    let hcl : IsClosed L := isClosed_singleton.preimage f.continuous
    let hconv : Convex ℝ L := (LinearMap.ker f.toLinearMap).convex
    Function.fixedPoints (rSetDouglasRachford 2 (fun _ ↦ L) (fun _ ↦ hne) (fun _ ↦ hcl)
      (fun _ ↦ hconv)) = Set.univ ∧
      (⋂ _ : Fin 2, L) ≠ Set.univ := by
  intro E f L hne hcl hconv
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Function.mem_fixedPoints_iff, Set.mem_univ, iff_true]
    rw [rSetDouglasRachford_apply]
    simp only [compositeReflection_succ_last, compositeReflection_zero, Function.comp_id,
      Function.comp_apply]
    set p := GameTheory.hilbertProjection L hne hcl.isComplete hconv x
    have hp_mem : p ∈ L := GameTheory.hilbertProjection_mem L hne hcl.isComplete hconv x
    have hRp : GameTheory.hilbertProjection L hne hcl.isComplete hconv ((2 : ℝ) • p - x) = p := by
      symm
      rw [GameTheory.eq_hilbertProjection_iff hne hcl.isComplete hconv]
      refine ⟨hp_mem, fun y hy ↦ ?_⟩
      have hsub : ((2 : ℝ) • p - x) - p = -(x - p) := by module
      have horth : ∀ z ∈ L, inner ℝ (x - p) z = 0 := by
        intro z hz
        have h1 := GameTheory.inner_hilbertProjection_le_zero hne hcl.isComplete hconv x
          (Submodule.add_mem _ hp_mem hz)
        have h2 := GameTheory.inner_hilbertProjection_le_zero hne hcl.isComplete hconv x
          (Submodule.sub_mem _ hp_mem hz)
        have h1' : inner ℝ (x - p) z ≤ 0 := by
          change inner ℝ (x - p) (p + z - p) ≤ 0 at h1
          simpa [add_sub_cancel_left] using h1
        have h2' : 0 ≤ inner ℝ (x - p) z := by
          change inner ℝ (x - p) (p - z - p) ≤ 0 at h2
          rw [show p - z - p = -z by abel, inner_neg_right] at h2
          linarith
        linarith
      have hneg : inner ℝ (x - p) (y - p) = 0 :=
        horth (y - p) (Submodule.sub_mem _ hy hp_mem)
      rw [hsub, inner_neg_left, hneg, neg_zero]
    rw [hilbertReflection_apply, hilbertReflection_apply, hRp]
    module
  · intro heq
    have hmem : (EuclideanSpace.single 0 1 : E) ∈ ⋂ _ : Fin 2, L := by
      rw [heq]; exact Set.mem_univ _
    have h0 : f (EuclideanSpace.single 0 1) = 0 := Set.mem_iInter.mp hmem 0
    change (EuclideanSpace.single 0 (1 : ℝ) : E) 0 = 0 at h0
    simp at h0

end DouglasRachfordWitnesses

end PaperLib.StronglyNonexpansive
