module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Poincaré–Miranda and Temam's Acute-Angle Zero Theorem

Building on Brouwer's fixed-point theorem on nonempty compact convex subsets of finite-dimensional
real normed spaces, this module establishes the Poincaré–Miranda zero theorem on symmetric unit
hypercubes $[-1, 1]^d$ and Temam's acute-angle zero theorem together with its coercive quadratic
lower-bound corollary on closed balls in finite-dimensional real inner product spaces.

## Main declarations

- `unitCube`, `isCompact_unitCube`, `convex_unitCube`, `exists_zero_poincare_miranda_unitCube`:
  the symmetric unit hypercube $[-1, 1]^d$ and the Poincaré–Miranda zero theorem.
- `exists_zero_of_inner_pos_on_sphere_of_continuousOn`, `exists_zero_of_inner_pos_on_sphere`,
  `exists_zero_of_exists_radius_inner_pos_on_sphere`, `zeroOfInnerPosOnSphere`,
  `exists_zero_of_quadratic_inner_lower_bound`: Temam's acute-angle zero theorem, canonical witness
  selector, and coercive quadratic lower-bound zero theorem on closed balls.

## References

* Natasha S. Sharma, Giordano Tierra, *Unconditionally Energy Stable Second Order Numerical
  Scheme for a Microemulsion model*, arXiv:2503.23516 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

section SymmetricUnitCube

/-- The symmetric unit hypercube $[-1, 1]^d$ in $\mathrm{Fin}(d) \to \mathbb{R}$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  {y | ∀ i : Fin d, -1 ≤ y i ∧ y i ≤ 1}

/-- Unfolding identity for the symmetric unit hypercube `unitCube d`. -/
lemma unitCube_def (d : ℕ) :
    unitCube d = {y | ∀ i : Fin d, -1 ≤ y i ∧ y i ≤ 1} :=
  rfl

/-- A point $y : \mathrm{Fin}(d) \to \mathbb{R}$ belongs to `unitCube d` if and only if
$-1 \le y_i \le 1$ for every coordinate $i \in \mathrm{Fin}(d)$. -/
@[simp, grind =]
lemma mem_unitCube {d : ℕ} {y : Fin d → ℝ} :
    y ∈ unitCube d ↔ ∀ i : Fin d, -1 ≤ y i ∧ y i ≤ 1 :=
  Iff.rfl

/-- The origin $0$ belongs to `unitCube d`. -/
lemma zero_mem_unitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCube d :=
  fun _ ↦ ⟨by norm_num, zero_le_one⟩

/-- The symmetric unit hypercube `unitCube d` is nonempty. -/
lemma unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, zero_mem_unitCube d⟩

/-- For every dimension $d \in \mathbb{N}$, there exists a point belonging to `unitCube d`. -/
lemma exists_mem_unitCube (d : ℕ) : ∃ y : Fin d → ℝ, y ∈ unitCube d :=
  unitCube_nonempty d

/-- In any positive dimension $d > 0$, there exists a point in $\mathrm{Fin}(d) \to \mathbb{R}$
lying outside `unitCube d`. -/
lemma exists_notMem_unitCube {d : ℕ} (hd : 0 < d) : ∃ y : Fin d → ℝ, y ∉ unitCube d := by
  refine ⟨fun _ ↦ 2, fun h ↦ ?_⟩
  have h0 := (mem_unitCube.mp h ⟨0, hd⟩).2
  norm_num at h0

/-- In dimension $2$, the constant vector $(2, 2)$ does not belong to `unitCube 2`. -/
lemma two_notMem_unitCube_two : (fun _ : Fin 2 ↦ (2 : ℝ)) ∉ unitCube 2 := by
  intro h
  have h0 := (mem_unitCube.mp h 0).2
  norm_num at h0

/-- The symmetric unit hypercube `unitCube d` is compact. -/
lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have heq : unitCube d = Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) :=
    Set.ext fun y ↦
      ⟨fun hy i _ ↦ mem_unitCube.mp hy i, fun hy ↦ mem_unitCube.mpr fun i ↦ hy i trivial⟩
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The symmetric unit hypercube `unitCube d` is convex. -/
lemma convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab i
  rw [mem_unitCube] at hx hy
  refine ⟨?_, ?_⟩
  · calc
      -1 = a * (-1) + b * (-1) := by linarith
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha)
          (mul_le_mul_of_nonneg_left (hy i).1 hb)
  · calc
      a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
          (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = 1 := by linarith

/-- **Poincaré–Miranda Theorem on the Unit Hypercube**: let $F : (\mathrm{Fin}(d) \to \mathbb{R})
\to (\mathrm{Fin}(d) \to \mathbb{R})$ be continuous on `unitCube d` such that for every
$y \in \mathrm{unitCube}(d)$ and $i : \mathrm{Fin}(d)$, $y_i = -1 \implies F(y)_i \le 0$ and
$y_i = 1 \implies 0 \le F(y)_i$. Then there exists $y^* \in \mathrm{unitCube}(d)$ with
$F(y^*) = 0$. -/
theorem exists_zero_poincare_miranda_unitCube {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    (hF_cont : ContinuousOn F (unitCube d))
    (hlo : ∀ y ∈ unitCube d, ∀ i : Fin d, y i = -1 → F y i ≤ 0)
    (hhi : ∀ y ∈ unitCube d, ∀ i : Fin d, y i = 1 → 0 ≤ F y i) :
    ∃ yStar ∈ unitCube d, F yStar = 0 := by
  set f : (Fin d → ℝ) → (Fin d → ℝ) := fun y i ↦ max (-1) (min 1 (y i - F y i))
  have hf_cont : ContinuousOn f (unitCube d) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hsub : ContinuousOn (fun y : Fin d → ℝ ↦ y i - F y i) (unitCube d) :=
      (continuous_apply i).continuousOn.sub ((continuous_apply i).comp_continuousOn hF_cont)
    exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hsub
  have hf_maps : Set.MapsTo f (unitCube d) (unitCube d) := fun _ _ _ ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left 1 _)⟩
  obtain ⟨yStar, hyStar, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_unitCube d) (convex_unitCube d) (unitCube_nonempty d) hf_cont hf_maps
  refine ⟨yStar, hyStar, funext fun i ↦ ?_⟩
  rw [Pi.zero_apply]
  have heq : max (-1) (min 1 (yStar i - F yStar i)) = yStar i := congrFun hfix.eq i
  have hlo_i := hlo yStar hyStar i
  have hhi_i := hhi yStar hyStar i
  have hy_i := (mem_unitCube.mp hyStar) i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin_ge : -1 ≤ min 1 (yStar i - F yStar i) := le_min (by norm_num) (by linarith)
    rw [max_eq_right hmin_ge] at heq
    have ht1 : yStar i = 1 := by
      rcases min_cases 1 (yStar i - F yStar i) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
    exact not_le_of_gt hlt (hhi_i ht1)
  · have hmin : min 1 (yStar i - F yStar i) = yStar i - F yStar i := min_eq_right (by linarith)
    rw [hmin] at heq
    have ht_neg1 : yStar i = -1 := by
      rcases max_cases (-1) (yStar i - F yStar i) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith
    exact not_le_of_gt hgt (hlo_i ht_neg1)

/-- Concrete two-dimensional non-vacuity witness for `exists_zero_poincare_miranda_unitCube` on
`unitCube 2` with a coupled affine operator having no zero at the origin. -/
lemma exists_zero_poincare_miranda_unitCube_two :
    ∃ yStar ∈ unitCube 2,
      (fun y : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then y 0 - (1 / 2 : ℝ) * y 1 else y 1 + (1 / 2 : ℝ) * y 0 - 1 / 4) yStar = 0 := by
  let F : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y i ↦
    if i = 0 then y 0 - (1 / 2 : ℝ) * y 1 else y 1 + (1 / 2 : ℝ) * y 0 - 1 / 4
  have hcont : Continuous F := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = 0
    · simp only [F, hi, ↓reduceIte]
      fun_prop
    · simp only [F, hi, ↓reduceIte]
      fun_prop
  refine exists_zero_poincare_miranda_unitCube hcont.continuousOn ?_ ?_
  · intro y hy i hyi
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at hyi ⊢
      linarith [(hy 1).1, (hy 1).2]
    · simp only [hi, ↓reduceIte]
      have hi1 : i = 1 := by omega
      rw [hi1] at hyi
      linarith [(hy 0).1, (hy 0).2]
  · intro y hy i hyi
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at hyi ⊢
      linarith [(hy 1).1, (hy 1).2]
    · simp only [hi, ↓reduceIte]
      have hi1 : i = 1 := by omega
      rw [hi1] at hyi
      linarith [(hy 0).1, (hy 0).2]

end SymmetricUnitCube

section NegSmulDivNorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Continuity of the normalized radial reflection $-(k / \|P(\xi)\|) P(\xi)$ on the closed ball
$\overline{B}(0, k)$ when $P : X \to X$ has no zeros there. -/
lemma continuousOn_neg_smul_div_norm {P : X → X} {k : ℝ}
    (hP : ContinuousOn P (Metric.closedBall 0 k))
    (hno_zero : ∀ ξ ∈ Metric.closedBall (0 : X) k, P ξ ≠ 0) :
    ContinuousOn (fun ξ ↦ -((k / ‖P ξ‖) • P ξ)) (Metric.closedBall 0 k) := by
  have hnorm_ne : ∀ ξ ∈ Metric.closedBall (0 : X) k, ‖P ξ‖ ≠ 0 :=
    fun ξ hξ ↦ norm_ne_zero_iff.mpr (hno_zero ξ hξ)
  refine ContinuousOn.neg (ContinuousOn.smul ?_ hP)
  exact continuousOn_const.div (continuous_norm.comp_continuousOn hP) hnorm_ne

/-- For $k > 0$ and $P(\xi) \ne 0$, the vector $-(k / \|P(\xi)\|) P(\xi)$ has norm $k$. -/
lemma norm_neg_smul_div_norm {P : X → X} {k : ℝ} (hk : 0 < k) {ξ : X} (hP : P ξ ≠ 0) :
    ‖-((k / ‖P ξ‖) • P ξ)‖ = k := by
  have hpos : 0 < ‖P ξ‖ := norm_pos_iff.mpr hP
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hk, abs_of_pos hpos,
    div_mul_cancel₀ k (ne_of_gt hpos)]

end NegSmulDivNorm

section TemamAcuteAngleZero

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Temam's Acute-Angle Zero Theorem on Closed Balls**: let $X$ be a finite-dimensional real
inner product space, $k > 0$, and $P : X \to X$ be continuous on the closed ball $\|\xi\| \le k$.
If $\langle P(\xi), \xi \rangle_{\mathbb{R}} > 0$ for all $\xi \in X$ with $\|\xi\| = k$, then
there exists $\xi \in X$ with $\|\xi\| \le k$ such that $P(\xi) = 0$. -/
theorem exists_zero_of_inner_pos_on_sphere_of_continuousOn {P : X → X} {k : ℝ} (hk : 0 < k)
    (hP : ContinuousOn P (Metric.closedBall 0 k))
    (hpos : ∀ ξ : X, ‖ξ‖ = k → 0 < inner ℝ (P ξ) ξ) :
    ∃ ξ : X, ‖ξ‖ ≤ k ∧ P ξ = 0 := by
  by_contra hnot
  push Not at hnot
  have hno_zero : ∀ ξ ∈ Metric.closedBall (0 : X) k, P ξ ≠ 0 := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    exact hnot ξ hξ
  have hT_cont := continuousOn_neg_smul_div_norm hP hno_zero
  have hT_maps : Set.MapsTo (fun ξ ↦ -((k / ‖P ξ‖) • P ξ))
      (Metric.closedBall (0 : X) k) (Metric.closedBall (0 : X) k) := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg_smul_div_norm hk (hno_zero ξ hξ)]
  obtain ⟨ξ₀, hξ₀_mem, hT_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_closedBall (0 : X) k) (convex_closedBall (0 : X) k)
    (Metric.nonempty_closedBall.mpr hk.le) hT_cont hT_maps
  have hξ₀_norm : ‖ξ₀‖ = k := by
    rw [← hT_fix.eq]
    exact norm_neg_smul_div_norm hk (hno_zero ξ₀ hξ₀_mem)
  have hP_pos : 0 < ‖P ξ₀‖ := norm_pos_iff.mpr (hno_zero ξ₀ hξ₀_mem)
  have hinner_pos : 0 < inner ℝ (P ξ₀) ξ₀ := hpos ξ₀ hξ₀_norm
  have hinner_eq : inner ℝ (-((k / ‖P ξ₀‖) • P ξ₀)) ξ₀ = inner ℝ ξ₀ ξ₀ :=
    congrArg (fun u ↦ inner ℝ u ξ₀) hT_fix.eq
  rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ₀_norm] at hinner_eq
  have hprod_pos : 0 < (k / ‖P ξ₀‖) * inner ℝ (P ξ₀) ξ₀ :=
    mul_pos (div_pos hk hP_pos) hinner_pos
  have hsq_pos : 0 < k ^ 2 := sq_pos_of_pos hk
  linarith

/-- **Temam's Acute-Angle Zero Theorem**: let $X$ be a finite-dimensional real inner product space
and let $P : X \to X$ be a continuous mapping such that for some $k > 0$,
$\langle P(\xi), \xi \rangle_{\mathbb{R}} > 0$ for all $\xi \in X$ with $\|\xi\| = k$. Then there
exists $\xi \in X$ with $\|\xi\| \le k$ such that $P(\xi) = 0$. -/
theorem exists_zero_of_inner_pos_on_sphere {P : X → X} (hP : Continuous P)
    {k : ℝ} (hk : 0 < k) (hpos : ∀ ξ : X, ‖ξ‖ = k → 0 < inner ℝ (P ξ) ξ) :
    ∃ ξ : X, ‖ξ‖ ≤ k ∧ P ξ = 0 :=
  exists_zero_of_inner_pos_on_sphere_of_continuousOn hk hP.continuousOn hpos

/-- Existential-radius formulation of Temam's acute-angle zero theorem: if
$\exists k > 0,\; \forall \xi \in X \text{ with } \|\xi\| = k,\; \langle P(\xi), \xi
\rangle_{\mathbb{R}} > 0$, then there exist $k > 0$ and $\xi \in X$ with $\|\xi\| \le k$ and
$P(\xi) = 0$. -/
theorem exists_zero_of_exists_radius_inner_pos_on_sphere {P : X → X} (hP : Continuous P)
    (h : ∃ k > 0, ∀ ξ : X, ‖ξ‖ = k → 0 < inner ℝ (P ξ) ξ) :
    ∃ k > 0, ∃ ξ : X, ‖ξ‖ ≤ k ∧ P ξ = 0 := by
  rcases h with ⟨k, hk, hpos⟩
  exact ⟨k, hk, exists_zero_of_inner_pos_on_sphere hP hk hpos⟩

/-- Witness of a zero of $P : X \to X$ inside the closed ball of radius $k$, extracted from
`exists_zero_of_inner_pos_on_sphere`. -/
noncomputable def zeroOfInnerPosOnSphere {P : X → X} (hP : Continuous P)
    {k : ℝ} (hk : 0 < k) (hpos : ∀ ξ : X, ‖ξ‖ = k → 0 < inner ℝ (P ξ) ξ) : X :=
  Classical.choose (exists_zero_of_inner_pos_on_sphere hP hk hpos)

/-- Unfolding identity for `zeroOfInnerPosOnSphere`. -/
lemma zeroOfInnerPosOnSphere_def {P : X → X} (hP : Continuous P)
    {k : ℝ} (hk : 0 < k) (hpos : ∀ ξ : X, ‖ξ‖ = k → 0 < inner ℝ (P ξ) ξ) :
    zeroOfInnerPosOnSphere hP hk hpos =
      Classical.choose (exists_zero_of_inner_pos_on_sphere hP hk hpos) :=
  rfl

/-- The witness `zeroOfInnerPosOnSphere` has norm at most $k$. -/
theorem norm_zeroOfInnerPosOnSphere_le {P : X → X} (hP : Continuous P)
    {k : ℝ} (hk : 0 < k) (hpos : ∀ ξ : X, ‖ξ‖ = k → 0 < inner ℝ (P ξ) ξ) :
    ‖zeroOfInnerPosOnSphere hP hk hpos‖ ≤ k :=
  (Classical.choose_spec (exists_zero_of_inner_pos_on_sphere hP hk hpos)).1

/-- The witness `zeroOfInnerPosOnSphere` satisfies $P(\xi) = 0$. -/
theorem apply_zeroOfInnerPosOnSphere {P : X → X} (hP : Continuous P)
    {k : ℝ} (hk : 0 < k) (hpos : ∀ ξ : X, ‖ξ‖ = k → 0 < inner ℝ (P ξ) ξ) :
    P (zeroOfInnerPosOnSphere hP hk hpos) = 0 :=
  (Classical.choose_spec (exists_zero_of_inner_pos_on_sphere hP hk hpos)).2

/-- Coercive quadratic lower-bound corollary of Temam's acute-angle zero theorem (from an estimate
$\langle P(\xi), \xi \rangle_{\mathbb{R}} \ge c \|\xi\|^2 - b \|\xi\|$ with $c > 0$): for any
$k > \max(0, b / c)$, there exists $\xi \in X$ with $\|\xi\| \le k$ and $P(\xi) = 0$. -/
theorem exists_zero_of_quadratic_inner_lower_bound {P : X → X} (hP : Continuous P)
    {c b k : ℝ} (hc : 0 < c) (hk : max 0 (b / c) < k)
    (hcoercive : ∀ ξ : X, c * ‖ξ‖ ^ 2 - b * ‖ξ‖ ≤ inner ℝ (P ξ) ξ) :
    ∃ ξ : X, ‖ξ‖ ≤ k ∧ P ξ = 0 := by
  have hk_pos : 0 < k := lt_of_le_of_lt (le_max_left 0 (b / c)) hk
  have hbc_lt : b / c < k := lt_of_le_of_lt (le_max_right 0 (b / c)) hk
  have hb_lt : b < k * c := (div_lt_iff₀ hc).mp hbc_lt
  refine exists_zero_of_inner_pos_on_sphere hP hk_pos fun ξ hξ ↦ ?_
  have hlow := hcoercive ξ
  rw [hξ] at hlow
  have hpos : 0 < c * k ^ 2 - b * k := by
    calc
      0 < (k * c - b) * k := mul_pos (sub_pos.mpr hb_lt) hk_pos
      _ = c * k ^ 2 - b * k := by ring
  linarith

end TemamAcuteAngleZero

section TemamWitness

/-- Concrete two-dimensional non-vacuity witness on $\mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\,2)$ for `exists_zero_of_quadratic_inner_lower_bound`: for any nonzero shift
$v_0 \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$, the continuous map
$\xi \mapsto \xi - v_0$ satisfies the coercive quadratic lower bound with $c = 1$ and $b = \|v_0\|$
and admits a zero inside the closed ball of radius $\|v_0\| + 1$. -/
lemma exists_zero_of_quadratic_inner_lower_bound_two_dim
    (v₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ≤ ‖v₀‖ + 1 ∧ ξ - v₀ = 0 := by
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ - v₀) :=
    continuous_id.sub continuous_const
  have hk : max 0 (‖v₀‖ / 1) < ‖v₀‖ + 1 := by
    rw [div_one, max_eq_right (norm_nonneg v₀)]
    linarith
  refine exists_zero_of_quadratic_inner_lower_bound hcont zero_lt_one hk fun ξ ↦ ?_
  rw [inner_sub_left, real_inner_self_eq_norm_sq, one_mul]
  linarith [real_inner_le_norm v₀ ξ]

end TemamWitness
