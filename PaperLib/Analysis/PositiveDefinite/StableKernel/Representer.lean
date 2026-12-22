module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.EReal.Operations

/-!
# Generalized Representer Theorem in Real Inner Product Spaces

This module formalizes the generalized Representer Theorem of Schölkopf, Herbrich, and Smola and
Dinuzzo and Schölkopf for regularized optimization problems over a real inner product space $H$
(including every real Hilbert space), together with its finite-dimensional membership criterion
under strict monotonicity, constrained real-valued specializations, and concrete witnesses.

Given sample feature vectors $w_0, \dots, w_{n-1} \in H$, an empirical data term
$e : \mathbb{R}^n \to [-\infty, +\infty]$, and a regularizer $\kappa : \mathbb{R} \to \mathbb{R}$
that is monotonically nondecreasing on $[0, \infty)$, every global minimizer $u_0 \in H$ of
$$
  u \longmapsto e\bigl(\langle u, w_0 \rangle_{\mathbb{R}}, \dots,
    \langle u, w_{n-1} \rangle_{\mathbb{R}}\bigr) + \kappa(\|u\|)
$$
projects via orthogonal projection onto $S := \mathrm{span}_{\mathbb{R}}\{w_0, \dots, w_{n-1}\}$
to a global minimizer $u^* \in S$ achieving the same inner products and no larger norm. When
$\kappa$ is strictly increasing on $[0, \infty)$ and $e(\langle u_0, w_i \rangle_i)$ is finite
(neither $-\infty$ nor $+\infty$ in `EReal`; or $\neq +\infty$ in `WithTop ℝ`), every global
minimizer already lies in $S$.

## Main declarations

- `RKHS.representer_theorem`: Existence of a global minimizer in
  `Submodule.span ℝ (Set.range w)` for extended-real objectives with `MonotoneOn κ {r | 0 ≤ r}`.
- `RKHS.mem_span_of_isMinOn_strictMono`: Membership `u₀ ∈ Submodule.span ℝ (Set.range w)` of any
  global minimizer when `StrictMonoOn κ {r | 0 ≤ r}` and the data term at `u₀` is finite
  (`≠ ⊥` and `≠ ⊤`).
- `RKHS.mem_span_of_isMinOn_withTop_strictMono`: Membership `u₀ ∈ Submodule.span ℝ (Set.range w)`
  for `WithTop ℝ`-valued (`ℝ ∪ {+∞}`) objectives under `StrictMonoOn κ {r | 0 ≤ r}` and `≠ ⊤`.
- `RKHS.starProjection_isMinOn_on`: Explicit orthogonal projection witness on
  `{u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C}` under `MonotoneOn κ {r | 0 ≤ r}`.
- `RKHS.representer_theorem_on`: Pure `ℝ`-valued constrained specialization over
  `{u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C}` under `MonotoneOn κ {r | 0 ≤ r}`.
- `RKHS.mem_span_of_isMinOn_on_strictMono`: Membership `u₀ ∈ Submodule.span ℝ (Set.range w)` for
  constrained `ℝ`-valued minimizers under `StrictMonoOn κ {r | 0 ≤ r}`.
- `RKHS.exists_representer_witness_finTwo`: Explicit two-dimensional Euclidean witness on
  `EuclideanSpace ℝ (Fin 2)` with unique minimizer `(3 / 2, 0)` in `Submodule.span ℝ (Set.range w)`
  and vanishing second coordinate.
- `RKHS.exists_not_representer_of_not_monotoneOn`: Sharpness counterexample showing failure of the
  representer conclusion when `κ` is not monotone on `[0, ∞)`.
- `RKHS.exists_not_mem_span_of_eval_eq_bot`: Sharpness counterexample showing failure of
  `u₀ ∈ Submodule.span ℝ (Set.range w)` over `EReal` when the data loss takes value `⊥`.

## References

* Mohammad Khosravi, Roy S. Smith, *Regularized Identification with Internal Positivity
  Side-Information*, arXiv:2111.00407 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace RKHS

section Representer

private lemma inner_starProjection_eq_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (u : H) {v : H} (hv : v ∈ S) :
    ⟪S.starProjection u, v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hsub : ⟪u - S.starProjection u, v⟫_ℝ = 0 :=
    S.starProjection_inner_eq_zero u v hv
  rw [inner_sub_left, sub_eq_zero] at hsub
  exact hsub.symm

private lemma starProjection_objective_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (w : Fin n → H) (e : (Fin n → ℝ) → EReal)
    (κ : ℝ → ℝ) (hκ : MonotoneOn κ {r : ℝ | 0 ≤ r}) (u₀ : H) :
    let S := Submodule.span ℝ (Set.range w)
    have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range w)
    have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
    e (fun i ↦ ⟪S.starProjection u₀, w i⟫_ℝ) + ((κ ‖S.starProjection u₀‖ : ℝ) : EReal) ≤
      e (fun i ↦ ⟪u₀, w i⟫_ℝ) + ((κ ‖u₀‖ : ℝ) : EReal) := by
  intro S _ _
  have hinner : (fun i ↦ ⟪S.starProjection u₀, w i⟫_ℝ) = (fun i ↦ ⟪u₀, w i⟫_ℝ) := by
    ext i
    exact inner_starProjection_eq_of_mem S u₀ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hinner]
  have hκ_le : κ ‖S.starProjection u₀‖ ≤ κ ‖u₀‖ :=
    hκ (norm_nonneg _) (norm_nonneg _) (S.norm_starProjection_apply_le u₀)
  gcongr

/-- **Generalized Representer Theorem** (Schölkopf–Herbrich–Smola / Dinuzzo–Schölkopf):
for any finite family `w : Fin n → H` in a real inner product space `H`, extended-real empirical
loss `e : (Fin n → ℝ) → EReal`, and regularizer `κ : ℝ → ℝ` monotonically nondecreasing on
`[0, ∞)`, if `u₀ : H` globally minimizes `u ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖`, then there exists
a global minimizer `u_star ∈ Submodule.span ℝ (Set.range w)`. -/
theorem representer_theorem
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (w : Fin n → H) (e : (Fin n → ℝ) → EReal) (κ : ℝ → ℝ)
    (hκ : MonotoneOn κ {r : ℝ | 0 ≤ r}) {u₀ : H}
    (hu₀ : IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + ((κ ‖u‖ : ℝ) : EReal))
      Set.univ u₀) :
    ∃ u_star ∈ Submodule.span ℝ (Set.range w),
      IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + ((κ ‖u‖ : ℝ) : EReal))
        Set.univ u_star := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range w)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range w)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  refine ⟨S.starProjection u₀, S.starProjection_apply_mem u₀, ?_⟩
  rw [isMinOn_iff] at hu₀ ⊢
  intro u hu
  exact (starProjection_objective_le w e κ hκ u₀).trans (hu₀ u hu)

/-- Under strict monotonicity of `κ` on `[0, ∞)` and finiteness (`≠ ⊥` and `≠ ⊤`) of the data
loss at `u₀`, every global minimizer `u₀` of the regularized objective lies in
`Submodule.span ℝ (Set.range w)` itself. -/
theorem mem_span_of_isMinOn_strictMono
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (w : Fin n → H) (e : (Fin n → ℝ) → EReal) (κ : ℝ → ℝ)
    (hκ : StrictMonoOn κ {r : ℝ | 0 ≤ r}) {u₀ : H}
    (he_bot : e (fun i ↦ ⟪u₀, w i⟫_ℝ) ≠ ⊥)
    (he_top : e (fun i ↦ ⟪u₀, w i⟫_ℝ) ≠ ⊤)
    (hu₀ : IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + ((κ ‖u‖ : ℝ) : EReal))
      Set.univ u₀) :
    u₀ ∈ Submodule.span ℝ (Set.range w) := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range w)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range w)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let u_star : H := S.starProjection u₀
  have hinner : (fun i ↦ ⟪u_star, w i⟫_ℝ) = (fun i ↦ ⟪u₀, w i⟫_ℝ) := by
    ext i
    exact inner_starProjection_eq_of_mem S u₀ (Submodule.subset_span ⟨i, rfl⟩)
  rw [isMinOn_iff] at hu₀
  have hmin :
      e (fun i ↦ ⟪u₀, w i⟫_ℝ) + ((κ ‖u₀‖ : ℝ) : EReal) ≤
        e (fun i ↦ ⟪u₀, w i⟫_ℝ) + ((κ ‖u_star‖ : ℝ) : EReal) := by
    have hle := hu₀ u_star (Set.mem_univ u_star)
    rwa [hinner] at hle
  lift e (fun i ↦ ⟪u₀, w i⟫_ℝ) to ℝ using ⟨he_top, he_bot⟩ with r₀
  have hκ_le : κ ‖u₀‖ ≤ κ ‖u_star‖ := by
    have hcoe : ((r₀ + κ ‖u₀‖ : ℝ) : EReal) ≤ ((r₀ + κ ‖u_star‖ : ℝ) : EReal) := by
      simpa only [EReal.coe_add] using hmin
    exact (add_le_add_iff_left r₀).mp (EReal.coe_le_coe_iff.mp hcoe)
  have hnorm_le : ‖u_star‖ ≤ ‖u₀‖ := S.norm_starProjection_apply_le u₀
  have hnorm_eq : ‖u_star‖ = ‖u₀‖ := by
    by_contra hne
    have hlt : ‖u_star‖ < ‖u₀‖ := lt_of_le_of_ne hnorm_le hne
    exact absurd (hκ (norm_nonneg u_star) (norm_nonneg u₀) hlt) (not_lt.mpr hκ_le)
  have hpyth : ‖u₀‖ ^ 2 = ‖u_star‖ ^ 2 + ‖u₀ - u_star‖ ^ 2 := by
    simpa [u_star, S.starProjection_orthogonal_val u₀] using
      S.norm_sq_eq_add_norm_sq_starProjection u₀
  rw [hnorm_eq] at hpyth
  have hdiff_sq : ‖u₀ - u_star‖ ^ 2 = 0 := by linarith
  have hdiff_zero : u₀ - u_star = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  rw [sub_eq_zero.mp hdiff_zero]
  exact S.starProjection_apply_mem u₀

private noncomputable def withTopToEReal : WithTop ℝ → EReal :=
  WithTop.recTopCoe ⊤ Real.toEReal

@[simp]
private lemma withTopToEReal_top : withTopToEReal ⊤ = ⊤ := rfl

@[simp]
private lemma withTopToEReal_coe (r : ℝ) : withTopToEReal (r : WithTop ℝ) = (r : EReal) := rfl

/-- `WithTop ℝ`-valued (`ℝ ∪ {+∞}`) version of strict-monotonicity subspace membership, where
only finiteness `≠ ⊤` at `u₀` is needed since `WithTop ℝ` has no `⊥` element. -/
theorem mem_span_of_isMinOn_withTop_strictMono
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (w : Fin n → H) (e : (Fin n → ℝ) → WithTop ℝ) (κ : ℝ → ℝ)
    (hκ : StrictMonoOn κ {r : ℝ | 0 ≤ r}) {u₀ : H}
    (he_top : e (fun i ↦ ⟪u₀, w i⟫_ℝ) ≠ ⊤)
    (hu₀ : IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + (κ ‖u‖ : WithTop ℝ))
      Set.univ u₀) :
    u₀ ∈ Submodule.span ℝ (Set.range w) := by
  generalize hx₀ : e (fun i ↦ ⟪u₀, w i⟫_ℝ) = x₀
  induction x₀ using WithTop.recTopCoe with
  | top => exact False.elim (he_top hx₀)
  | coe r₀ =>
    let e' : (Fin n → ℝ) → EReal := fun x ↦ withTopToEReal (e x)
    have hbot : e' (fun i ↦ ⟪u₀, w i⟫_ℝ) ≠ ⊥ := by simp [e', hx₀]
    have htop : e' (fun i ↦ ⟪u₀, w i⟫_ℝ) ≠ ⊤ := by simp [e', hx₀]
    refine mem_span_of_isMinOn_strictMono w e' κ hκ hbot htop ?_
    rw [isMinOn_iff] at hu₀ ⊢
    intro u hu
    have hle := hu₀ u hu
    rw [hx₀] at hle
    dsimp only [e']
    rw [hx₀, withTopToEReal_coe]
    generalize hxu : e (fun i ↦ ⟪u, w i⟫_ℝ) = xu
    induction xu using WithTop.recTopCoe with
    | top => simp
    | coe ru =>
      rw [hxu] at hle
      simp only [withTopToEReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simpa [← WithTop.coe_add] using hle

/-- Explicit orthogonal projection witness on `{u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C}` under
`MonotoneOn κ {r | 0 ≤ r}`. -/
theorem starProjection_isMinOn_on
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (w : Fin n → H) [(Submodule.span ℝ (Set.range w)).HasOrthogonalProjection]
    (e : (Fin n → ℝ) → ℝ) (C : Set (Fin n → ℝ))
    (κ : ℝ → ℝ) (hκ : MonotoneOn κ {r : ℝ | 0 ≤ r}) {u₀ : H}
    (hu₀_mem : u₀ ∈ {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C})
    (hu₀_min : IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖)
      {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C} u₀) :
    let S := Submodule.span ℝ (Set.range w)
    S.starProjection u₀ ∈ S ∧
      S.starProjection u₀ ∈ {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C} ∧
      IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖)
        {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C} (S.starProjection u₀) := by
  intro S
  have hinner : (fun i ↦ ⟪S.starProjection u₀, w i⟫_ℝ) = (fun i ↦ ⟪u₀, w i⟫_ℝ) := by
    ext i
    exact inner_starProjection_eq_of_mem S u₀ (Submodule.subset_span ⟨i, rfl⟩)
  have hu₀C : (fun i ↦ ⟪u₀, w i⟫_ℝ) ∈ C := hu₀_mem
  have hstarC : S.starProjection u₀ ∈ {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C} := by
    change (fun i ↦ ⟪S.starProjection u₀, w i⟫_ℝ) ∈ C
    rwa [hinner]
  refine ⟨S.starProjection_apply_mem u₀, hstarC, ?_⟩
  rw [isMinOn_iff] at hu₀_min ⊢
  intro u huC
  have hle : e (fun i ↦ ⟪u₀, w i⟫_ℝ) + κ ‖u₀‖ ≤ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖ :=
    hu₀_min u huC
  have hκ_le : κ ‖S.starProjection u₀‖ ≤ κ ‖u₀‖ :=
    hκ (norm_nonneg _) (norm_nonneg _) (S.norm_starProjection_apply_le u₀)
  rw [hinner]
  linarith

/-- Pure `ℝ`-valued constrained specialization of the generalized Representer Theorem: if `u₀`
minimizes `u ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖` over `{u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C}`,
where `κ` is monotonically nondecreasing on `[0, ∞)`, then there exists a feasible minimizer
`u_star ∈ Submodule.span ℝ (Set.range w)`. -/
theorem representer_theorem_on
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (w : Fin n → H) (e : (Fin n → ℝ) → ℝ) (C : Set (Fin n → ℝ))
    (κ : ℝ → ℝ) (hκ : MonotoneOn κ {r : ℝ | 0 ≤ r}) {u₀ : H}
    (hu₀_mem : u₀ ∈ {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C})
    (hu₀_min : IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖)
      {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C} u₀) :
    ∃ u_star ∈ Submodule.span ℝ (Set.range w),
      u_star ∈ {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C} ∧
      IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖)
        {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C} u_star := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range w)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range w)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  exact ⟨S.starProjection u₀, starProjection_isMinOn_on w e C κ hκ hu₀_mem hu₀_min⟩

/-- Constrained `ℝ`-valued membership theorem: if `κ` is strictly increasing on `[0, ∞)` and `u₀`
minimizes `u ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖` over `{u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C}`,
then `u₀ ∈ Submodule.span ℝ (Set.range w)`. -/
theorem mem_span_of_isMinOn_on_strictMono
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (w : Fin n → H) (e : (Fin n → ℝ) → ℝ) (C : Set (Fin n → ℝ))
    (κ : ℝ → ℝ) (hκ : StrictMonoOn κ {r : ℝ | 0 ≤ r}) {u₀ : H}
    (hu₀_mem : u₀ ∈ {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C})
    (hu₀_min : IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖)
      {u : H | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C} u₀) :
    u₀ ∈ Submodule.span ℝ (Set.range w) := by
  classical
  let e' : (Fin n → ℝ) → EReal := fun x ↦ if x ∈ C then (e x : EReal) else ⊤
  have hu₀C : (fun i ↦ ⟪u₀, w i⟫_ℝ) ∈ C := hu₀_mem
  have hbot : e' (fun i ↦ ⟪u₀, w i⟫_ℝ) ≠ ⊥ := by simp [e', hu₀C]
  have htop : e' (fun i ↦ ⟪u₀, w i⟫_ℝ) ≠ ⊤ := by simp [e', hu₀C]
  refine mem_span_of_isMinOn_strictMono w e' κ hκ hbot htop ?_
  rw [isMinOn_iff] at hu₀_min ⊢
  intro u _
  by_cases huC : (fun i ↦ ⟪u, w i⟫_ℝ) ∈ C
  · have hle := hu₀_min u huC
    simp only [e', hu₀C, huC, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hle
  · simp [e', huC]

end Representer

section Witnesses

private lemma finTwo_obj_eq (u : EuclideanSpace ℝ (Fin 2)) :
    (⟪u, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ - 3) ^ 2 + ‖u‖ ^ 2 =
      2 * (u 0 - 3 / 2) ^ 2 + 9 / 2 + u 1 ^ 2 := by
  have hinner : ⟪u, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = u 0 := by
    simp [EuclideanSpace.inner_single_right]
  have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hinner, hnorm]
  ring

/-- Concrete two-dimensional Euclidean witness on `EuclideanSpace ℝ (Fin 2)` with
`w 0 = EuclideanSpace.single 0 1`, `e x = (x 0 - 3) ^ 2`, and `κ r = r ^ 2`: the unique global
minimizer is `(3 / 2, 0)`, which lies in `Submodule.span ℝ (Set.range w)` and has vanishing second
coordinate. -/
theorem exists_representer_witness_finTwo :
    let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    let e : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0 - 3) ^ 2
    let κ : ℝ → ℝ := fun r ↦ r ^ 2
    ∃ u_star : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖)
        Set.univ u_star ∧
      (∀ u : EuclideanSpace ℝ (Fin 2),
        IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖)
          Set.univ u → u = u_star) ∧
      u_star ∈ Submodule.span ℝ (Set.range w) ∧
      u_star 1 = 0 := by
  intro w e κ
  let u_star : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 / 2 : ℝ)
  have hu_star_0 : u_star 0 = 3 / 2 := by simp [u_star]
  have hu_star_1 : u_star 1 = 0 := by simp [u_star]
  have hmin :
      IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖)
        Set.univ u_star := by
    rw [isMinOn_iff]
    intro u _
    dsimp only [w, e, κ]
    rw [finTwo_obj_eq u_star, finTwo_obj_eq u, hu_star_0, hu_star_1]
    have h1 : 0 ≤ (u 0 - 3 / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ u 1 ^ 2 := sq_nonneg _
    linarith
  have huniq :
      ∀ u : EuclideanSpace ℝ (Fin 2),
        IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖)
          Set.univ u → u = u_star := by
    intro u hu
    rw [isMinOn_iff] at hu
    have hle := hu u_star (Set.mem_univ u_star)
    dsimp only [w, e, κ] at hle
    rw [finTwo_obj_eq u, finTwo_obj_eq u_star, hu_star_0, hu_star_1] at hle
    have h0 : u 0 = 3 / 2 := by nlinarith [sq_nonneg (u 0 - 3 / 2), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0 - 3 / 2), sq_nonneg (u 1)]
    ext i
    fin_cases i
    · exact h0.trans hu_star_0.symm
    · exact h1.trans hu_star_1.symm
  have hκ_strict : StrictMonoOn κ {r : ℝ | 0 ≤ r} := by
    intro a ha b _ hab
    exact sq_lt_sq' (by linarith [Set.mem_ofPred_eq.mp ha]) hab
  have hspan : u_star ∈ Submodule.span ℝ (Set.range w) := by
    have hmin_on :
        IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + κ ‖u‖)
          {u : EuclideanSpace ℝ (Fin 2) | (fun i ↦ ⟪u, w i⟫_ℝ) ∈ Set.univ} u_star := by
      simpa using hmin
    exact mem_span_of_isMinOn_on_strictMono w e Set.univ κ hκ_strict (Set.mem_univ _) hmin_on
  exact ⟨u_star, hmin, huniq, hspan, hu_star_1⟩

/-- Sharpness counterexample for monotonicity: when `κ r = (r - 1) ^ 2` (which is not
monotone on `[0, ∞)`), `u₀ = (0, 1)` globally minimizes `(u 0) ^ 2 + (‖u‖ - 1) ^ 2` on
`EuclideanSpace ℝ (Fin 2)` with value `0`, whereas every element of `Submodule.span ℝ (Set.range w)`
has objective value at least `1 / 2`, so no minimizer lies in the span. -/
theorem exists_not_representer_of_not_monotoneOn :
    let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    let e : (Fin 1 → ℝ) → EReal := fun x ↦ ((x 0 ^ 2 : ℝ) : EReal)
    let κ : ℝ → ℝ := fun r ↦ (r - 1) ^ 2
    ∃ u₀ : EuclideanSpace ℝ (Fin 2),
      IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + ((κ ‖u‖ : ℝ) : EReal))
        Set.univ u₀ ∧
      ∀ u ∈ Submodule.span ℝ (Set.range w),
        ¬ IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦
            e (fun i ↦ ⟪u, w i⟫_ℝ) + ((κ ‖u‖ : ℝ) : EReal))
          Set.univ u := by
  intro w e κ
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hu₀_0 : u₀ 0 = 0 := by simp [u₀]
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  have hu₀_min :
      IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + ((κ ‖u‖ : ℝ) : EReal))
        Set.univ u₀ := by
    rw [isMinOn_iff]
    intro u _
    have hinner : ⟪u, w 0⟫_ℝ = u 0 := by simp [w, EuclideanSpace.inner_single_right]
    have hinner₀ : ⟪u₀, w 0⟫_ℝ = 0 := by
      simp [w, EuclideanSpace.inner_single_right, hu₀_0]
    dsimp only [e, κ]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hinner, hinner₀, hu₀_norm]
    nlinarith [sq_nonneg (u 0), sq_nonneg (‖u‖ - 1)]
  refine ⟨u₀, hu₀_min, fun u hu_span hu_min ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu_span
  have hsum_eq : ∑ i : Fin 1, c i • w i = EuclideanSpace.single 0 (c 0) := by
    ext j
    fin_cases j <;> simp [w]
  rw [isMinOn_iff] at hu_min
  have hle := hu_min u₀ (Set.mem_univ u₀)
  have hinner_s : ⟪∑ i : Fin 1, c i • w i, w 0⟫_ℝ = c 0 := by
    rw [hsum_eq]
    simp [w, EuclideanSpace.inner_single_right]
  have hnorm_s : ‖∑ i : Fin 1, c i • w i‖ = |c 0| := by
    rw [hsum_eq]
    simp [Real.norm_eq_abs]
  have hinner₀ : ⟪u₀, w 0⟫_ℝ = 0 := by
    simp [w, EuclideanSpace.inner_single_right, hu₀_0]
  dsimp only [e, κ] at hle
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hinner_s, hnorm_s, hinner₀,
    hu₀_norm] at hle
  have hsq : c 0 ^ 2 = |c 0| ^ 2 := (sq_abs (c 0)).symm
  nlinarith [sq_nonneg (|c 0| - 1 / 2)]

/-- Sharpness counterexample for `≠ ⊥` in `mem_span_of_isMinOn_strictMono`: over `EReal`, when
`e ≡ ⊥` and `κ r = r` (which is strictly increasing on `[0, ∞)`), `u₀ = (0, 1)` minimizes the
objective globally with `e (...) ≠ ⊤`, yet `u₀ ∉ Submodule.span ℝ (Set.range w)`. -/
theorem exists_not_mem_span_of_eval_eq_bot :
    let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    let e : (Fin 1 → ℝ) → EReal := fun _ ↦ ⊥
    let κ : ℝ → ℝ := id
    ∃ u₀ : EuclideanSpace ℝ (Fin 2),
      StrictMonoOn κ {r : ℝ | 0 ≤ r} ∧
      e (fun i ↦ ⟪u₀, w i⟫_ℝ) ≠ ⊤ ∧
      IsMinOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + ((κ ‖u‖ : ℝ) : EReal))
        Set.univ u₀ ∧
      u₀ ∉ Submodule.span ℝ (Set.range w) := by
  intro w e κ
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  refine ⟨u₀, fun _ _ _ _ hab ↦ hab, by simp [e], ?_, ?_⟩
  · rw [isMinOn_iff]
    intro u _
    simp [e]
  · intro hu₀_span
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu₀_span
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp [w, u₀] at h1

end Witnesses

end RKHS
