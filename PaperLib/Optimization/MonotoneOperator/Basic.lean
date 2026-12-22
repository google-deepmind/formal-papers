module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Monotone Operators on Real Seminormed and Normed Spaces

This module defines monotone, strictly monotone, hemicontinuous, bounded, coercive, and
almost coercive nonlinear operators $T : B \to B^*$ on a real seminormed space $B$, together with
unfolding characterizations, dot-notation properties, algebraic and continuous-linear closure
lemmas, and concrete Hilbert and Euclidean witnesses.

## Main declarations

- `MonotoneOperator.IsMonotone`, `MonotoneOperator.isMonotone_def`,
  `MonotoneOperator.isMonotone_iff`: monotonicity of $T : B \to B^*$.
- `MonotoneOperator.IsStrictlyMonotone`, `MonotoneOperator.isStrictlyMonotone_def`,
  `MonotoneOperator.isStrictlyMonotone_iff`,
  `MonotoneOperator.IsStrictlyMonotone.isMonotone`,
  `MonotoneOperator.IsStrictlyMonotone.eq_of_eq`: strict monotonicity and injectivity.
- `MonotoneOperator.IsHemicontinuous`, `MonotoneOperator.isHemicontinuous_def`,
  `MonotoneOperator.isHemicontinuous_iff`, `MonotoneOperator.IsHemicontinuous.of_continuous`,
  `MonotoneOperator.isHemicontinuous_iff_tendsto_nhds_zero`,
  `MonotoneOperator.isHemicontinuous_iff_tendsto_nhdsGT_zero`: radial continuity along affine
  lines.
- `MonotoneOperator.IsBoundedOperator`, `MonotoneOperator.isBoundedOperator_def`,
  `MonotoneOperator.isBoundedOperator_iff`,
  `MonotoneOperator.isBoundedOperator_iff_exists_norm_le`,
  `MonotoneOperator.isBoundedOperator_iff_isBounded_image`,
  `MonotoneOperator.IsBoundedOperator.isBounded_image`,
  `MonotoneOperator.IsBoundedOperator.image_closedBall`: boundedness on norm balls and bounded sets.
- `MonotoneOperator.IsCoercive`, `MonotoneOperator.isCoercive_def`,
  `MonotoneOperator.isCoercive_iff`, `MonotoneOperator.IsCoercive.exists_pos_forall_le`,
  `MonotoneOperator.IsCoercive.exists_pos_forall_pos`,
  `MonotoneOperator.IsCoercive.isAlmostCoercive`: coercivity along the cobounded filter and
  implication of almost coercivity.
- `MonotoneOperator.IsAlmostCoercive`, `MonotoneOperator.isAlmostCoercive_def`,
  `MonotoneOperator.isAlmostCoercive_iff`: almost coercivity relative to a target functional
  $\Gamma \in B^*$.
- Closure under zero, addition, scaling, constant dual translation, continuous linear
  perturbation, and continuous linear pullback (`IsMonotone.add`, `IsMonotone.smul`,
  `IsMonotone.sub_const`, `IsMonotone.add_continuousLinearMap`,
  `IsMonotone.comp_continuousLinearMap`, and counterparts for strict monotonicity,
  hemicontinuity, boundedness, and coercivity).
- Positive Riesz-pairing witnesses on real inner product spaces and `EuclideanSpace ℝ (Fin n)`
  (`MonotoneOperator.isStrictlyMonotone_euclideanToDual`,
  `MonotoneOperator.isCoercive_euclideanToDual`) and sharpness witnesses for the zero operator
  (`MonotoneOperator.not_isStrictlyMonotone_zero`,
  `MonotoneOperator.exists_euclidean_isMonotone_not_isStrictlyMonotone`).

## References

* David Cruz-Uribe, Michael Penrod, Scott Rodney, *Poincaré Inequalities and Neumann Problems
  for the Variable Exponent Setting*, arXiv:2108.09514 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology

namespace MonotoneOperator

section Definitions

variable {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]

/-- An operator $T : B \to B^*$ on a real seminormed space is **monotone** if
$\langle T u - T v, u - v \rangle \ge 0$ for all $u, v \in B$. -/
@[expose] def IsMonotone (T : B → StrongDual ℝ B) : Prop :=
  ∀ u v : B, 0 ≤ (T u - T v) (u - v)

/-- Definitional unfolding of `IsMonotone`. -/
lemma isMonotone_def (T : B → StrongDual ℝ B) :
    IsMonotone T ↔ ∀ u v : B, 0 ≤ (T u - T v) (u - v) :=
  Iff.rfl

/-- Characterization of `IsMonotone` by nonnegativity of the monotone pairing. -/
@[simp, grind =]
lemma isMonotone_iff {T : B → StrongDual ℝ B} :
    IsMonotone T ↔ ∀ u v : B, 0 ≤ (T u - T v) (u - v) :=
  Iff.rfl

/-- An operator $T : B \to B^*$ on a real seminormed space is **strictly monotone** if
$\langle T u - T v, u - v \rangle > 0$ for all distinct $u, v \in B$. -/
@[expose] def IsStrictlyMonotone (T : B → StrongDual ℝ B) : Prop :=
  ∀ ⦃u v : B⦄, u ≠ v → 0 < (T u - T v) (u - v)

/-- Definitional unfolding of `IsStrictlyMonotone`. -/
lemma isStrictlyMonotone_def (T : B → StrongDual ℝ B) :
    IsStrictlyMonotone T ↔ ∀ ⦃u v : B⦄, u ≠ v → 0 < (T u - T v) (u - v) :=
  Iff.rfl

/-- Characterization of `IsStrictlyMonotone` by strict positivity off the diagonal. -/
@[simp, grind =]
lemma isStrictlyMonotone_iff {T : B → StrongDual ℝ B} :
    IsStrictlyMonotone T ↔ ∀ ⦃u v : B⦄, u ≠ v → 0 < (T u - T v) (u - v) :=
  Iff.rfl

/-- An operator $T : B \to B^*$ is **hemicontinuous** if for every $u, v \in B$, the scalar
function $t \mapsto \langle T(u + t v), v \rangle$ is continuous on $\mathbb{R}$. -/
@[expose] def IsHemicontinuous (T : B → StrongDual ℝ B) : Prop :=
  ∀ u v : B, Continuous (fun t : ℝ ↦ T (u + t • v) v)

/-- Definitional unfolding of `IsHemicontinuous`. -/
lemma isHemicontinuous_def (T : B → StrongDual ℝ B) :
    IsHemicontinuous T ↔ ∀ u v : B, Continuous (fun t : ℝ ↦ T (u + t • v) v) :=
  Iff.rfl

/-- Characterization of `IsHemicontinuous` via directional scalar continuity. -/
@[simp, grind =]
lemma isHemicontinuous_iff {T : B → StrongDual ℝ B} :
    IsHemicontinuous T ↔ ∀ u v : B, Continuous (fun t : ℝ ↦ T (u + t • v) v) :=
  Iff.rfl

/-- An operator $T : B \to B^*$ is **bounded** if it maps every closed ball
$\overline{B}(0, r)$ ($r \ge 0$) to a norm-bounded subset of $B^*$. -/
@[expose] def IsBoundedOperator (T : B → StrongDual ℝ B) : Prop :=
  ∀ r : ℝ, 0 ≤ r → BddAbove (Set.range fun u : Metric.closedBall (0 : B) r ↦ ‖T u.val‖)

/-- Definitional unfolding of `IsBoundedOperator`. -/
lemma isBoundedOperator_def (T : B → StrongDual ℝ B) :
    IsBoundedOperator T ↔
      ∀ r : ℝ, 0 ≤ r → BddAbove (Set.range fun u : Metric.closedBall (0 : B) r ↦ ‖T u.val‖) :=
  Iff.rfl

/-- Characterization of `IsBoundedOperator` by boundedness on closed balls. -/
@[simp, grind =]
lemma isBoundedOperator_iff {T : B → StrongDual ℝ B} :
    IsBoundedOperator T ↔
      ∀ r : ℝ, 0 ≤ r → BddAbove (Set.range fun u : Metric.closedBall (0 : B) r ↦ ‖T u.val‖) :=
  Iff.rfl

/-- An operator $T : B \to B^*$ is **coercive** if
$\langle T u, u \rangle / \|u\| \to +\infty$ as $\|u\| \to \infty$ (along `Bornology.cobounded`). -/
@[expose] def IsCoercive (T : B → StrongDual ℝ B) : Prop :=
  Filter.Tendsto (fun u : B ↦ T u u / ‖u‖) (Bornology.cobounded B) Filter.atTop

/-- Definitional unfolding of `IsCoercive`. -/
lemma isCoercive_def (T : B → StrongDual ℝ B) :
    IsCoercive T ↔
      Filter.Tendsto (fun u : B ↦ T u u / ‖u‖) (Bornology.cobounded B) Filter.atTop :=
  Iff.rfl

/-- Characterization of `IsCoercive` via the cobounded filter limit. -/
@[simp, grind =]
lemma isCoercive_iff {T : B → StrongDual ℝ B} :
    IsCoercive T ↔
      Filter.Tendsto (fun u : B ↦ T u u / ‖u‖) (Bornology.cobounded B) Filter.atTop :=
  Iff.rfl

/-- An operator $T : B \to B^*$ is **almost coercive** relative to $\Gamma \in B^*$ if there
exists $R > 0$ such that $\langle \Gamma, u \rangle < \langle T u, u \rangle$ whenever
$\|u\| > R$. -/
@[expose] def IsAlmostCoercive (T : B → StrongDual ℝ B) (Γ : StrongDual ℝ B) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ u : B, R < ‖u‖ → Γ u < T u u

/-- Definitional unfolding of `IsAlmostCoercive`. -/
lemma isAlmostCoercive_def (T : B → StrongDual ℝ B) (Γ : StrongDual ℝ B) :
    IsAlmostCoercive T Γ ↔ ∃ R : ℝ, 0 < R ∧ ∀ u : B, R < ‖u‖ → Γ u < T u u :=
  Iff.rfl

/-- Characterization of `IsAlmostCoercive` by strict domination outside an open ball. -/
@[simp, grind =]
lemma isAlmostCoercive_iff {T : B → StrongDual ℝ B} {Γ : StrongDual ℝ B} :
    IsAlmostCoercive T Γ ↔ ∃ R : ℝ, 0 < R ∧ ∀ u : B, R < ‖u‖ → Γ u < T u u :=
  Iff.rfl

end Definitions

section DotHelpers

variable {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]

/-- Monotonicity pairing inequality for `IsMonotone`. -/
lemma IsMonotone.sub_nonneg {T : B → StrongDual ℝ B} (hT : IsMonotone T) (u v : B) :
    0 ≤ (T u - T v) (u - v) :=
  (isMonotone_iff.mp hT) u v

/-- Ordering form $\langle T v, u - v \rangle \le \langle T u, u - v \rangle$ of monotonicity. -/
lemma IsMonotone.le {T : B → StrongDual ℝ B} (hT : IsMonotone T) (u v : B) :
    T v (u - v) ≤ T u (u - v) :=
  _root_.sub_nonneg.mp (hT.sub_nonneg u v)

/-- Strict monotonicity pairing inequality for distinct points. -/
lemma IsStrictlyMonotone.sub_pos {T : B → StrongDual ℝ B} (hT : IsStrictlyMonotone T)
    {u v : B} (huv : u ≠ v) : 0 < (T u - T v) (u - v) :=
  (isStrictlyMonotone_iff.mp hT) huv

/-- Strict ordering form $\langle T v, u - v \rangle < \langle T u, u - v \rangle$. -/
lemma IsStrictlyMonotone.lt {T : B → StrongDual ℝ B} (hT : IsStrictlyMonotone T)
    {u v : B} (huv : u ≠ v) : T v (u - v) < T u (u - v) :=
  _root_.sub_pos.mp (hT.sub_pos huv)

/-- Every strictly monotone operator is monotone. -/
theorem IsStrictlyMonotone.isMonotone {T : B → StrongDual ℝ B} (hT : IsStrictlyMonotone T) :
    IsMonotone T := by
  rw [isMonotone_iff]
  intro u v
  rcases eq_or_ne u v with rfl | huv
  · simp
  · exact (hT.sub_pos huv).le

/-- A strictly monotone operator is injective: $T u = T v \implies u = v$. -/
theorem IsStrictlyMonotone.eq_of_eq {T : B → StrongDual ℝ B} (hT : IsStrictlyMonotone T)
    {u v : B} (huv : T u = T v) : u = v := by
  by_contra hne
  have hpos : 0 < (T u - T v) (u - v) := hT.sub_pos hne
  rw [huv, sub_self, zero_apply] at hpos
  exact lt_irrefl 0 hpos

/-- Injectivity of a strictly monotone operator. -/
theorem IsStrictlyMonotone.injective {T : B → StrongDual ℝ B} (hT : IsStrictlyMonotone T) :
    Function.Injective T :=
  fun _ _ h ↦ hT.eq_of_eq h

/-- Directional scalar continuity for a hemicontinuous operator. -/
lemma IsHemicontinuous.continuous {T : B → StrongDual ℝ B} (hT : IsHemicontinuous T) (u v : B) :
    Continuous (fun t : ℝ ↦ T (u + t • v) v) :=
  (isHemicontinuous_iff.mp hT) u v

/-- Every norm-continuous dual operator $T : B \to B^*$ is hemicontinuous. -/
lemma IsHemicontinuous.of_continuous {T : B → StrongDual ℝ B} (hT : Continuous T) :
    IsHemicontinuous T := fun u v ↦
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    (hT.comp (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : ℝ ↦ u + t • v))

/-- Hemicontinuity is equivalent to continuity at $t = 0$ along every ray $t \mapsto u + t v$. -/
theorem isHemicontinuous_iff_tendsto_nhds_zero {T : B → StrongDual ℝ B} :
    IsHemicontinuous T ↔
      ∀ u v : B, Filter.Tendsto (fun t : ℝ ↦ T (u + t • v) v) (𝓝 0) (𝓝 (T u v)) := by
  refine ⟨fun h u v ↦ by simpa using ((h u v).continuousAt (x := 0)).tendsto, fun h u v ↦ ?_⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  have h1 := h (u + t₀ • v) v
  have h2 : Filter.Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
    simpa using (continuous_sub_right t₀).tendsto t₀
  simpa [ContinuousAt, Function.comp_def, add_assoc, ← add_smul, sub_add_cancel] using h1.comp h2

/-- Hemicontinuity is equivalent to right-continuity at $t = 0$ along every ray
$t \mapsto u + t v$. -/
theorem isHemicontinuous_iff_tendsto_nhdsGT_zero {T : B → StrongDual ℝ B} :
    IsHemicontinuous T ↔
      ∀ u v : B, Filter.Tendsto (fun t : ℝ ↦ T (u + t • v) v) (𝓝[>] 0) (𝓝 (T u v)) := by
  rw [isHemicontinuous_iff_tendsto_nhds_zero]
  refine ⟨fun h u v ↦ (h u v).mono_left nhdsWithin_le_nhds, fun h u v ↦ ?_⟩
  have hneg_map : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht ↦ neg_pos.mpr ht⟩
  have hleft : Filter.Tendsto (fun t : ℝ ↦ T (u + t • v) v) (𝓝[<] 0) (𝓝 (T u v)) := by
    have hneg := (h u (-v)).comp hneg_map
    have hfun : (fun t : ℝ ↦ T (u + -t • (-v)) (-v)) = fun t : ℝ ↦ -T (u + t • v) v := by
      ext t; simp [neg_smul, map_neg]
    rw [Function.comp_def, hfun, map_neg] at hneg
    simpa using hneg.neg
  have hcont : ContinuousAt (fun t : ℝ ↦ T (u + t • v) v) 0 :=
    (continuousAt_iff_continuous_left'_right'
      (f := fun t : ℝ ↦ T (u + t • v) v) (a := 0)).mpr
      ⟨by simpa [ContinuousWithinAt] using hleft, by simpa [ContinuousWithinAt] using h u v⟩
  simpa using hcont.tendsto

/-- Characterization of `IsBoundedOperator` in terms of explicit nonnegative norm bounds on
closed balls. -/
lemma isBoundedOperator_iff_exists_norm_le {T : B → StrongDual ℝ B} :
    IsBoundedOperator T ↔
      ∀ r : ℝ, 0 ≤ r → ∃ M : ℝ, 0 ≤ M ∧ ∀ u : B, ‖u‖ ≤ r → ‖T u‖ ≤ M := by
  rw [isBoundedOperator_iff]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨M₀, hM₀⟩ := h r hr
    refine ⟨max M₀ 0, le_max_right M₀ 0, fun u hu ↦ ?_⟩
    have hu_mem : u ∈ Metric.closedBall (0 : B) r := mem_closedBall_zero_iff.mpr hu
    exact (hM₀ ⟨⟨u, hu_mem⟩, rfl⟩).trans (le_max_left M₀ 0)
  · obtain ⟨M, -, hM⟩ := h r hr
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    exact hM u (mem_closedBall_zero_iff.mp hu)

/-- Explicit nonnegative norm bound on closed balls for a bounded operator. -/
lemma IsBoundedOperator.exists_norm_le {T : B → StrongDual ℝ B} (hT : IsBoundedOperator T)
    {r : ℝ} (hr : 0 ≤ r) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : B, ‖u‖ ≤ r → ‖T u‖ ≤ M :=
  isBoundedOperator_iff_exists_norm_le.mp hT r hr

/-- Characterization of `IsBoundedOperator` by preserving `Bornology.IsBounded` under image. -/
theorem isBoundedOperator_iff_isBounded_image {T : B → StrongDual ℝ B} :
    IsBoundedOperator T ↔ ∀ s : Set B, Bornology.IsBounded s → Bornology.IsBounded (T '' s) := by
  rw [isBoundedOperator_iff_exists_norm_le]
  refine ⟨fun h s hs ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hs
    obtain ⟨M, -, hM⟩ := h (max r 0) (le_max_right r 0)
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hM u ((hr u hu).trans (le_max_left r 0))
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (h _ Metric.isBounded_closedBall)
    refine ⟨max M 0, le_max_right M 0, fun u hu ↦ ?_⟩
    exact (hM (T u) ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩).trans (le_max_left M 0)

/-- A bounded operator maps every norm-bounded set in $B$ to a norm-bounded set in $B^*$. -/
theorem IsBoundedOperator.isBounded_image {T : B → StrongDual ℝ B} (hT : IsBoundedOperator T)
    {s : Set B} (hs : Bornology.IsBounded s) : Bornology.IsBounded (T '' s) :=
  isBoundedOperator_iff_isBounded_image.mp hT s hs

/-- A bounded operator maps every closed ball $\overline{B}(0, r)$ to a bounded subset of
$B^*$. -/
theorem IsBoundedOperator.image_closedBall {T : B → StrongDual ℝ B} (hT : IsBoundedOperator T)
    (r : ℝ) : Bornology.IsBounded (T '' Metric.closedBall (0 : B) r) :=
  hT.isBounded_image Metric.isBounded_closedBall

/-- For any coercive operator $T : B \to B^*$ and threshold $M \in \mathbb{R}$, there exists
$R > 0$ such that $\langle T u, u \rangle / \|u\| \ge M$ whenever $\|u\| \ge R$. -/
theorem IsCoercive.exists_pos_forall_le {T : B → StrongDual ℝ B} (hT : IsCoercive T) (M : ℝ) :
    ∃ R > 0, ∀ u : B, R ≤ ‖u‖ → M ≤ T u u / ‖u‖ := by
  rw [isCoercive_iff] at hT
  obtain ⟨R₀, -, hR₀⟩ := (Filter.hasBasis_cobounded_norm (E := B)).eventually_iff.mp
    (hT.eventually_ge_atTop M)
  exact ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1),
    fun u hu ↦ hR₀ ((le_max_left R₀ 1).trans hu)⟩

/-- Every coercive operator $T : B \to B^*$ satisfies $\langle T u, u \rangle > 0$ outside some
closed ball $\overline{B}(0, R)$ with $R > 0$. -/
theorem IsCoercive.exists_pos_forall_pos {T : B → StrongDual ℝ B} (hT : IsCoercive T) :
    ∃ R > 0, ∀ u : B, R ≤ ‖u‖ → 0 < T u u := by
  obtain ⟨R, hR, hle⟩ := hT.exists_pos_forall_le 1
  refine ⟨R, hR, fun u hu ↦ ?_⟩
  have hnorm : 0 < ‖u‖ := lt_of_lt_of_le hR hu
  have hdiv : 1 ≤ T u u / ‖u‖ := hle u hu
  rw [one_le_div hnorm] at hdiv
  exact lt_of_lt_of_le hnorm hdiv

/-- Every coercive operator is almost coercive relative to every $\Gamma \in B^*$. -/
theorem IsCoercive.isAlmostCoercive {T : B → StrongDual ℝ B} (hT : IsCoercive T)
    (Γ : StrongDual ℝ B) : IsAlmostCoercive T Γ := by
  rw [isAlmostCoercive_iff]
  obtain ⟨R, hR, hR₀⟩ := hT.exists_pos_forall_le (‖Γ‖ + 1)
  refine ⟨R, hR, fun u hu ↦ ?_⟩
  have hu_pos : 0 < ‖u‖ := lt_trans hR hu
  have hmul : (‖Γ‖ + 1) * ‖u‖ ≤ T u u := (le_div_iff₀ hu_pos).mp (hR₀ u hu.le)
  have hΓ : Γ u ≤ ‖Γ‖ * ‖u‖ := (Real.le_norm_self (Γ u)).trans (Γ.le_opNorm u)
  have hlt : ‖Γ‖ * ‖u‖ < (‖Γ‖ + 1) * ‖u‖ := by nlinarith
  exact lt_of_lt_of_le (lt_of_le_of_lt hΓ hlt) hmul

end DotHelpers

section ClosureProperties

variable {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]

/-- The zero operator is monotone. -/
lemma isMonotone_zero : IsMonotone (0 : B → StrongDual ℝ B) := by
  rw [isMonotone_iff]
  intro u v
  simp

/-- The zero operator is hemicontinuous. -/
lemma isHemicontinuous_zero : IsHemicontinuous (0 : B → StrongDual ℝ B) := by
  rw [isHemicontinuous_iff]
  intro u v
  simpa using continuous_const

/-- The zero operator is bounded. -/
lemma isBoundedOperator_zero : IsBoundedOperator (0 : B → StrongDual ℝ B) := by
  rw [isBoundedOperator_iff_exists_norm_le]
  intro r _
  exact ⟨0, le_rfl, fun u _ ↦ by simp⟩

/-- The sum of two monotone operators is monotone. -/
lemma IsMonotone.add {T₁ T₂ : B → StrongDual ℝ B}
    (h₁ : IsMonotone T₁) (h₂ : IsMonotone T₂) : IsMonotone (T₁ + T₂) := by
  rw [isMonotone_iff]
  intro u v
  have hsub : ((T₁ + T₂) u - (T₁ + T₂) v) (u - v) =
      (T₁ u - T₁ v) (u - v) + (T₂ u - T₂ v) (u - v) := by
    simp only [Pi.add_apply, sub_apply, add_apply]
    ring
  rw [hsub]
  exact add_nonneg (h₁.sub_nonneg u v) (h₂.sub_nonneg u v)

/-- The sum of a strictly monotone operator and a monotone operator is strictly monotone. -/
lemma IsStrictlyMonotone.add_left {T₁ T₂ : B → StrongDual ℝ B}
    (h₁ : IsStrictlyMonotone T₁) (h₂ : IsMonotone T₂) : IsStrictlyMonotone (T₁ + T₂) := by
  rw [isStrictlyMonotone_iff]
  intro u v huv
  have hsub : ((T₁ + T₂) u - (T₁ + T₂) v) (u - v) =
      (T₁ u - T₁ v) (u - v) + (T₂ u - T₂ v) (u - v) := by
    simp only [Pi.add_apply, sub_apply, add_apply]
    ring
  rw [hsub]
  exact add_pos_of_pos_of_nonneg (h₁.sub_pos huv) (h₂.sub_nonneg u v)

/-- The sum of a monotone operator and a strictly monotone operator is strictly monotone. -/
lemma IsStrictlyMonotone.add_right {T₁ T₂ : B → StrongDual ℝ B}
    (h₁ : IsMonotone T₁) (h₂ : IsStrictlyMonotone T₂) : IsStrictlyMonotone (T₁ + T₂) := by
  rw [add_comm]
  exact h₂.add_left h₁

/-- The sum of two hemicontinuous operators is hemicontinuous. -/
lemma IsHemicontinuous.add {T₁ T₂ : B → StrongDual ℝ B}
    (h₁ : IsHemicontinuous T₁) (h₂ : IsHemicontinuous T₂) : IsHemicontinuous (T₁ + T₂) := by
  rw [isHemicontinuous_iff]
  intro u v
  have hc₁ := h₁.continuous u v
  have hc₂ := h₂.continuous u v
  simp only [Pi.add_apply, add_apply]
  exact continuous_add.comp₂ hc₁ hc₂

/-- The sum of two bounded operators is bounded. -/
lemma IsBoundedOperator.add {T₁ T₂ : B → StrongDual ℝ B}
    (h₁ : IsBoundedOperator T₁) (h₂ : IsBoundedOperator T₂) : IsBoundedOperator (T₁ + T₂) := by
  rw [isBoundedOperator_iff_exists_norm_le]
  intro r hr
  obtain ⟨M₁, hM₁, hb₁⟩ := h₁.exists_norm_le hr
  obtain ⟨M₂, hM₂, hb₂⟩ := h₂.exists_norm_le hr
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun u hu ↦ ?_⟩
  exact (norm_add_le (T₁ u) (T₂ u)).trans (add_le_add (hb₁ u hu) (hb₂ u hu))

/-- The sum of two coercive operators is coercive. -/
lemma IsCoercive.add {T₁ T₂ : B → StrongDual ℝ B}
    (h₁ : IsCoercive T₁) (h₂ : IsCoercive T₂) : IsCoercive (T₁ + T₂) := by
  rw [isCoercive_iff] at h₁ h₂ ⊢
  have hfun : (fun u : B ↦ (T₁ + T₂) u u / ‖u‖) =
      (fun u : B ↦ T₁ u u / ‖u‖ + T₂ u u / ‖u‖) := by
    ext u
    simp [add_div]
  rw [hfun]
  exact Filter.Tendsto.atTop_add_atTop h₁ h₂

/-- Adding a monotone operator preserves coercivity. -/
lemma IsCoercive.add_isMonotone {T₁ T₂ : B → StrongDual ℝ B}
    (h₁ : IsCoercive T₁) (h₂ : IsMonotone T₂) : IsCoercive (T₁ + T₂) := by
  rw [isCoercive_iff] at h₁ ⊢
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨R₀, -, hR₀⟩ := (Filter.hasBasis_cobounded_norm (E := B)).eventually_iff.mp
    (h₁.eventually_ge_atTop (b + ‖T₂ 0‖))
  refine (Filter.hasBasis_cobounded_norm (E := B)).eventually_iff.mpr
    ⟨max R₀ 1, trivial, fun u hu ↦ ?_⟩
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hu)
  have hu_ge : R₀ ≤ ‖u‖ := (le_max_left R₀ 1).trans hu
  have hmono0 : 0 ≤ (T₂ u - T₂ 0) (u - 0) := h₂.sub_nonneg u 0
  rw [sub_zero, sub_apply, _root_.sub_nonneg] at hmono0
  have hneg : -(‖T₂ 0‖ * ‖u‖) ≤ T₂ 0 u := by
    have hle : -T₂ 0 u ≤ ‖T₂ 0‖ * ‖u‖ :=
      (Real.le_norm_self (-T₂ 0 u)).trans (by simpa using (T₂ 0).le_opNorm u)
    linarith
  have hT₂ : -(‖T₂ 0‖ * ‖u‖) ≤ T₂ u u := hneg.trans hmono0
  have hdiv₂ : -‖T₂ 0‖ ≤ T₂ u u / ‖u‖ := by
    rw [le_div_iff₀ hu_pos]
    linarith
  have hdiv₁ : b + ‖T₂ 0‖ ≤ T₁ u u / ‖u‖ := hR₀ hu_ge
  have hsum : (T₁ + T₂) u u / ‖u‖ = T₁ u u / ‖u‖ + T₂ u u / ‖u‖ := by
    simp [add_div]
  linarith

/-- Nonnegative scalar multiplication preserves monotonicity. -/
lemma IsMonotone.smul {T : B → StrongDual ℝ B} {c : ℝ} (hc : 0 ≤ c) (hT : IsMonotone T) :
    IsMonotone (c • T) := by
  rw [isMonotone_iff]
  intro u v
  have hsub : ((c • T) u - (c • T) v) (u - v) = c * (T u - T v) (u - v) := by
    simp only [Pi.smul_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [hsub]
  exact mul_nonneg hc (hT.sub_nonneg u v)

/-- Positive scalar multiplication preserves strict monotonicity. -/
lemma IsStrictlyMonotone.smul {T : B → StrongDual ℝ B} {c : ℝ} (hc : 0 < c)
    (hT : IsStrictlyMonotone T) : IsStrictlyMonotone (c • T) := by
  rw [isStrictlyMonotone_iff]
  intro u v huv
  have hsub : ((c • T) u - (c • T) v) (u - v) = c * (T u - T v) (u - v) := by
    simp only [Pi.smul_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [hsub]
  exact mul_pos hc (hT.sub_pos huv)

/-- Scalar multiplication preserves hemicontinuity. -/
lemma IsHemicontinuous.smul {T : B → StrongDual ℝ B} (c : ℝ) (hT : IsHemicontinuous T) :
    IsHemicontinuous (c • T) := by
  rw [isHemicontinuous_iff]
  intro u v
  have hc := hT.continuous u v
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  exact hc.const_mul c

/-- Scalar multiplication preserves boundedness of operators. -/
lemma IsBoundedOperator.smul {T : B → StrongDual ℝ B} (c : ℝ) (hT : IsBoundedOperator T) :
    IsBoundedOperator (c • T) := by
  rw [isBoundedOperator_iff_exists_norm_le]
  intro r hr
  obtain ⟨M, hM, hb⟩ := hT.exists_norm_le hr
  refine ⟨|c| * M, mul_nonneg (abs_nonneg c) hM, fun u hu ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb u hu) (abs_nonneg c)

/-- Positive scalar multiplication preserves coercivity. -/
lemma IsCoercive.smul {T : B → StrongDual ℝ B} {c : ℝ} (hc : 0 < c) (hT : IsCoercive T) :
    IsCoercive (c • T) := by
  rw [isCoercive_iff] at hT ⊢
  have hfun : (fun u : B ↦ (c • T) u u / ‖u‖) = (fun u : B ↦ c * (T u u / ‖u‖)) := by
    ext u
    simp [mul_div_assoc]
  rw [hfun]
  exact Filter.Tendsto.const_mul_atTop hc hT

/-- Positive scalar multiplication scales almost coercivity. -/
lemma IsAlmostCoercive.smul {T : B → StrongDual ℝ B} {Γ : StrongDual ℝ B} {c : ℝ}
    (hc : 0 < c) (hT : IsAlmostCoercive T Γ) : IsAlmostCoercive (c • T) (c • Γ) := by
  rw [isAlmostCoercive_iff] at hT ⊢
  obtain ⟨R, hR, hgt⟩ := hT
  refine ⟨R, hR, fun u hu ↦ ?_⟩
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  exact mul_lt_mul_of_pos_left (hgt u hu) hc

/-- Subtracting a fixed dual functional preserves monotonicity. -/
lemma IsMonotone.sub_const (T : B → StrongDual ℝ B) (Γ : StrongDual ℝ B)
    (hT : IsMonotone T) : IsMonotone (fun u ↦ T u - Γ) := by
  rw [isMonotone_iff]
  intro u v
  have hsub : ((T u - Γ) - (T v - Γ)) (u - v) = (T u - T v) (u - v) := by
    simp
  rw [hsub]
  exact hT.sub_nonneg u v

/-- Subtracting a fixed dual functional preserves strict monotonicity. -/
lemma IsStrictlyMonotone.sub_const (T : B → StrongDual ℝ B) (Γ : StrongDual ℝ B)
    (hT : IsStrictlyMonotone T) : IsStrictlyMonotone (fun u ↦ T u - Γ) := by
  rw [isStrictlyMonotone_iff]
  intro u v huv
  have hsub : ((T u - Γ) - (T v - Γ)) (u - v) = (T u - T v) (u - v) := by
    simp
  rw [hsub]
  exact hT.sub_pos huv

/-- Subtracting a fixed dual functional preserves hemicontinuity. -/
lemma IsHemicontinuous.sub_const (T : B → StrongDual ℝ B) (Γ : StrongDual ℝ B)
    (hT : IsHemicontinuous T) : IsHemicontinuous (fun u ↦ T u - Γ) := by
  rw [isHemicontinuous_iff]
  intro u v
  have hc := hT.continuous u v
  simp only [sub_apply]
  exact continuous_sub.comp₂ hc continuous_const

/-- Subtracting a fixed dual functional preserves boundedness. -/
lemma IsBoundedOperator.sub_const (T : B → StrongDual ℝ B) (Γ : StrongDual ℝ B)
    (hT : IsBoundedOperator T) : IsBoundedOperator (fun u ↦ T u - Γ) := by
  rw [isBoundedOperator_iff_exists_norm_le]
  intro r hr
  obtain ⟨M, hM, hb⟩ := hT.exists_norm_le hr
  refine ⟨M + ‖Γ‖, add_nonneg hM (norm_nonneg Γ), fun u hu ↦ ?_⟩
  exact (norm_sub_le (T u) Γ).trans (by gcongr; exact hb u hu)

/-- Subtracting a fixed dual functional preserves coercivity. -/
lemma IsCoercive.sub_const (T : B → StrongDual ℝ B) (Γ : StrongDual ℝ B)
    (hT : IsCoercive T) : IsCoercive (fun u ↦ T u - Γ) := by
  rw [isCoercive_iff] at hT ⊢
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨R₀, -, hR₀⟩ := (Filter.hasBasis_cobounded_norm (E := B)).eventually_iff.mp
    (hT.eventually_ge_atTop (b + ‖Γ‖))
  refine (Filter.hasBasis_cobounded_norm (E := B)).eventually_iff.mpr
    ⟨max R₀ 1, trivial, fun u hu ↦ ?_⟩
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hu)
  have hu_ge : R₀ ≤ ‖u‖ := (le_max_left R₀ 1).trans hu
  have hΓ : Γ u ≤ ‖Γ‖ * ‖u‖ := (Real.le_norm_self (Γ u)).trans (Γ.le_opNorm u)
  have hdiv_Γ : Γ u / ‖u‖ ≤ ‖Γ‖ := (div_le_iff₀ hu_pos).mpr hΓ
  have hdiv_T : b + ‖Γ‖ ≤ T u u / ‖u‖ := hR₀ hu_ge
  have hsub : (T u - Γ) u / ‖u‖ = T u u / ‖u‖ - Γ u / ‖u‖ := by
    simp [sub_div]
  linarith

/-- Almost coercivity relative to $\Gamma$ is equivalent to almost coercivity of $T - \Gamma$
relative to $0$. -/
lemma isAlmostCoercive_iff_sub_const (T : B → StrongDual ℝ B) (Γ : StrongDual ℝ B) :
    IsAlmostCoercive T Γ ↔ IsAlmostCoercive (fun u ↦ T u - Γ) 0 := by
  simp [isAlmostCoercive_iff, _root_.sub_pos]

/-- Every continuous linear operator $A : B \to B^*$ is hemicontinuous. -/
lemma isHemicontinuous_continuousLinearMap (A : B →L[ℝ] StrongDual ℝ B) :
    IsHemicontinuous A := by
  rw [isHemicontinuous_iff]
  intro u v
  have hfun : (fun t : ℝ ↦ A (u + t • v) v) = (fun t : ℝ ↦ A u v + t * A v v) := by
    ext t
    simp [map_add, map_smul, smul_eq_mul]
  rw [hfun]
  fun_prop

/-- Every continuous linear operator $A : B \to B^*$ is bounded. -/
lemma isBoundedOperator_continuousLinearMap (A : B →L[ℝ] StrongDual ℝ B) :
    IsBoundedOperator A := by
  rw [isBoundedOperator_iff_exists_norm_le]
  intro r hr
  refine ⟨‖A‖ * r, mul_nonneg (norm_nonneg A) hr, fun u hu ↦ ?_⟩
  exact (A.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg A))

/-- A continuous linear operator $A : B \to B^*$ is monotone if and only if
$\langle A u, u \rangle \ge 0$ for all $u \in B$. -/
lemma isMonotone_continuousLinearMap_iff (A : B →L[ℝ] StrongDual ℝ B) :
    IsMonotone A ↔ ∀ u : B, 0 ≤ A u u := by
  rw [isMonotone_iff]
  refine ⟨fun h u ↦ ?_, fun h u v ↦ ?_⟩
  · simpa using h u 0
  · have hsub : (A u - A v) (u - v) = A (u - v) (u - v) := by
      rw [← map_sub]
    rw [hsub]
    exact h (u - v)

/-- A continuous linear operator $A : B \to B^*$ is strictly monotone if and only if
$\langle A u, u \rangle > 0$ for all nonzero $u \in B$. -/
lemma isStrictlyMonotone_continuousLinearMap_iff (A : B →L[ℝ] StrongDual ℝ B) :
    IsStrictlyMonotone A ↔ ∀ u : B, u ≠ 0 → 0 < A u u := by
  rw [isStrictlyMonotone_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u v huv ↦ ?_⟩
  · simpa using h hu
  · have hsub : (A u - A v) (u - v) = A (u - v) (u - v) := by
      rw [← map_sub]
    rw [hsub]
    exact h (u - v) (sub_ne_zero.mpr huv)

/-- Perturbing a monotone operator by a positive-semidefinite continuous linear operator preserves
monotonicity. -/
lemma IsMonotone.add_continuousLinearMap {T : B → StrongDual ℝ B} (hT : IsMonotone T)
    (A : B →L[ℝ] StrongDual ℝ B) (hA : ∀ u : B, 0 ≤ A u u) :
    IsMonotone (T + ⇑A) :=
  hT.add ((isMonotone_continuousLinearMap_iff A).mpr hA)

/-- Perturbing a strictly monotone operator by a positive-semidefinite continuous linear operator
preserves strict monotonicity. -/
lemma IsStrictlyMonotone.add_continuousLinearMap {T : B → StrongDual ℝ B}
    (hT : IsStrictlyMonotone T) (A : B →L[ℝ] StrongDual ℝ B) (hA : ∀ u : B, 0 ≤ A u u) :
    IsStrictlyMonotone (T + ⇑A) :=
  hT.add_left ((isMonotone_continuousLinearMap_iff A).mpr hA)

/-- Perturbing a hemicontinuous operator by a continuous linear operator preserves
hemicontinuity. -/
lemma IsHemicontinuous.add_continuousLinearMap {T : B → StrongDual ℝ B}
    (hT : IsHemicontinuous T) (A : B →L[ℝ] StrongDual ℝ B) :
    IsHemicontinuous (T + ⇑A) :=
  hT.add (isHemicontinuous_continuousLinearMap A)

/-- Perturbing a bounded operator by a continuous linear operator preserves boundedness. -/
lemma IsBoundedOperator.add_continuousLinearMap {T : B → StrongDual ℝ B}
    (hT : IsBoundedOperator T) (A : B →L[ℝ] StrongDual ℝ B) :
    IsBoundedOperator (T + ⇑A) :=
  hT.add (isBoundedOperator_continuousLinearMap A)

/-- Perturbing a coercive operator by a positive-semidefinite continuous linear operator preserves
coercivity. -/
lemma IsCoercive.add_continuousLinearMap {T : B → StrongDual ℝ B} (hT : IsCoercive T)
    (A : B →L[ℝ] StrongDual ℝ B) (hA : ∀ u : B, 0 ≤ A u u) :
    IsCoercive (T + ⇑A) :=
  hT.add_isMonotone ((isMonotone_continuousLinearMap_iff A).mpr hA)

/-- Pullback of a monotone operator along a continuous linear map $L : E \to B$ is monotone. -/
lemma IsMonotone.comp_continuousLinearMap {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {T : B → StrongDual ℝ B} (hT : IsMonotone T) (L : E →L[ℝ] B) :
    IsMonotone (fun u : E ↦ (T (L u)).comp L) := by
  rw [isMonotone_iff]
  intro u v
  have hsub : ((T (L u)).comp L - (T (L v)).comp L) (u - v) =
      (T (L u) - T (L v)) (L u - L v) := by
    simp [map_sub]
  rw [hsub]
  exact hT.sub_nonneg (L u) (L v)

/-- Pullback of a hemicontinuous operator along a continuous linear map $L : E \to B$ is
hemicontinuous. -/
lemma IsHemicontinuous.comp_continuousLinearMap {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {T : B → StrongDual ℝ B} (hT : IsHemicontinuous T) (L : E →L[ℝ] B) :
    IsHemicontinuous (fun u : E ↦ (T (L u)).comp L) := by
  rw [isHemicontinuous_iff]
  intro u v
  have hfun : (fun t : ℝ ↦ ((T (L (u + t • v))).comp L) v) =
      (fun t : ℝ ↦ T (L u + t • L v) (L v)) := by
    ext t
    simp [map_add, map_smul]
  rw [hfun]
  exact hT.continuous (L u) (L v)

/-- Pullback of a bounded operator along a continuous linear map $L : E \to B$ is bounded. -/
lemma IsBoundedOperator.comp_continuousLinearMap {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {T : B → StrongDual ℝ B} (hT : IsBoundedOperator T) (L : E →L[ℝ] B) :
    IsBoundedOperator (fun u : E ↦ (T (L u)).comp L) := by
  rw [isBoundedOperator_iff_exists_norm_le]
  intro r hr
  obtain ⟨M, hM, hb⟩ := hT.exists_norm_le (mul_nonneg (norm_nonneg L) hr)
  refine ⟨M * ‖L‖, mul_nonneg hM (norm_nonneg L), fun u hu ↦ ?_⟩
  have hLu : ‖L u‖ ≤ ‖L‖ * r :=
    (L.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg L))
  have hcomp : ‖(T (L u)).comp L‖ ≤ ‖T (L u)‖ * ‖L‖ := (T (L u)).opNorm_comp_le L
  exact hcomp.trans (mul_le_mul_of_nonneg_right (hb (L u) hLu) (norm_nonneg L))

end ClosureProperties

section ConcreteWitnesses

/-- The Riesz pairing map $u \mapsto \langle u, \cdot \rangle$ on any real inner product space is
strictly monotone. -/
theorem isStrictlyMonotone_toDualMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsStrictlyMonotone (InnerProductSpace.toDualMap ℝ E : E → StrongDual ℝ E) := by
  rw [isStrictlyMonotone_iff]
  intro u v huv
  have hsub : ((InnerProductSpace.toDualMap ℝ E u - InnerProductSpace.toDualMap ℝ E v) (u - v)) =
      ‖u - v‖ ^ 2 := by
    simp only [sub_apply, InnerProductSpace.toDualMap_apply_apply]
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hsub]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv))

/-- The Riesz pairing map $u \mapsto \langle u, \cdot \rangle$ on any real inner product space is
monotone. -/
theorem isMonotone_toDualMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsMonotone (InnerProductSpace.toDualMap ℝ E : E → StrongDual ℝ E) :=
  (isStrictlyMonotone_toDualMap (E := E)).isMonotone

/-- The Riesz pairing map $u \mapsto \langle u, \cdot \rangle$ on any real inner product space is
hemicontinuous. -/
theorem isHemicontinuous_toDualMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsHemicontinuous (InnerProductSpace.toDualMap ℝ E : E → StrongDual ℝ E) :=
  isHemicontinuous_continuousLinearMap (innerSL ℝ : E →L[ℝ] StrongDual ℝ E)

/-- The Riesz pairing map $u \mapsto \langle u, \cdot \rangle$ on any real inner product space is
bounded. -/
theorem isBoundedOperator_toDualMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsBoundedOperator (InnerProductSpace.toDualMap ℝ E : E → StrongDual ℝ E) :=
  isBoundedOperator_continuousLinearMap (innerSL ℝ : E →L[ℝ] StrongDual ℝ E)

/-- The Riesz pairing map $u \mapsto \langle u, \cdot \rangle$ on any real inner product space is
coercive. -/
theorem isCoercive_toDualMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsCoercive (InnerProductSpace.toDualMap ℝ E : E → StrongDual ℝ E) := by
  rw [isCoercive_iff]
  rw [Filter.tendsto_atTop]
  intro b
  refine (Filter.hasBasis_cobounded_norm (E := E)).eventually_iff.mpr
    ⟨max b 1, trivial, fun u hu ↦ ?_⟩
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one ((le_max_right b 1).trans hu)
  have hu_ge : b ≤ ‖u‖ := (le_max_left b 1).trans hu
  have hval : (InnerProductSpace.toDualMap ℝ E u u) / ‖u‖ = ‖u‖ := by
    rw [InnerProductSpace.toDualMap_apply_apply, real_inner_self_eq_norm_sq, sq,
      mul_div_cancel_right₀ _ hu_pos.ne']
  rw [hval]
  exact hu_ge

/-- The Riesz pairing map $u \mapsto \langle u, \cdot \rangle$ on any real inner product space is
almost coercive relative to every functional $\Gamma \in E^*$. -/
theorem isAlmostCoercive_toDualMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Γ : StrongDual ℝ E) :
    IsAlmostCoercive (InnerProductSpace.toDualMap ℝ E : E → StrongDual ℝ E) Γ :=
  (isCoercive_toDualMap (E := E)).isAlmostCoercive Γ

/-- On `EuclideanSpace ℝ (Fin n)`, the Riesz isomorphism `InnerProductSpace.toDual` is strictly
monotone. -/
theorem isStrictlyMonotone_euclideanToDual (n : ℕ) :
    IsStrictlyMonotone
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :=
  isStrictlyMonotone_toDualMap

/-- On `EuclideanSpace ℝ (Fin n)`, the Riesz isomorphism `InnerProductSpace.toDual` is
monotone. -/
theorem isMonotone_euclideanToDual (n : ℕ) :
    IsMonotone
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :=
  isMonotone_toDualMap

/-- On `EuclideanSpace ℝ (Fin n)`, the Riesz isomorphism `InnerProductSpace.toDual` is
hemicontinuous. -/
theorem isHemicontinuous_euclideanToDual (n : ℕ) :
    IsHemicontinuous
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :=
  isHemicontinuous_toDualMap

/-- On `EuclideanSpace ℝ (Fin n)`, the Riesz isomorphism `InnerProductSpace.toDual` is
bounded. -/
theorem isBoundedOperator_euclideanToDual (n : ℕ) :
    IsBoundedOperator
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :=
  isBoundedOperator_toDualMap

/-- On `EuclideanSpace ℝ (Fin n)`, the Riesz isomorphism `InnerProductSpace.toDual` is
coercive. -/
theorem isCoercive_euclideanToDual (n : ℕ) :
    IsCoercive
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) → StrongDual ℝ (EuclideanSpace ℝ (Fin n))) :=
  isCoercive_toDualMap

/-- Sharpness witness: on any nontrivial real seminormed space, the zero operator fails strict
monotonicity. -/
theorem not_isStrictlyMonotone_zero {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    [Nontrivial B] : ¬ IsStrictlyMonotone (0 : B → StrongDual ℝ B) := by
  rw [isStrictlyMonotone_iff]
  push Not
  obtain ⟨u, v, huv⟩ := exists_pair_ne B
  exact ⟨u, v, huv, by simp⟩

/-- Sharpness witness: on any nontrivial real seminormed space, the zero operator maps distinct
points to the same functional. -/
theorem exists_ne_and_zero_eq_zero {B : Type*} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    [Nontrivial B] :
    ∃ u v : B, u ≠ v ∧ (0 : B → StrongDual ℝ B) u = (0 : B → StrongDual ℝ B) v := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne B
  exact ⟨u, v, huv, rfl⟩

/-- Concrete sharpness witness on `EuclideanSpace ℝ (Fin (n + 1))`: the zero operator is monotone,
hemicontinuous, and bounded, yet fails strict monotonicity and injectivity. -/
theorem exists_euclidean_isMonotone_not_isStrictlyMonotone (n : ℕ) :
    ∃ T : EuclideanSpace ℝ (Fin (n + 1)) → StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      IsMonotone T ∧ IsHemicontinuous T ∧ IsBoundedOperator T ∧
        ¬ IsStrictlyMonotone T ∧ ¬ Function.Injective T := by
  refine ⟨0, isMonotone_zero, isHemicontinuous_zero, isBoundedOperator_zero,
    not_isStrictlyMonotone_zero, fun hinj ↦ ?_⟩
  obtain ⟨u, v, huv, heq⟩ :=
    exists_ne_and_zero_eq_zero (B := EuclideanSpace ℝ (Fin (n + 1)))
  exact huv (hinj heq)

end ConcreteWitnesses

end MonotoneOperator
