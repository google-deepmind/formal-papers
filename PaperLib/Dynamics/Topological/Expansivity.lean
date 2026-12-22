module

public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Expansivity, Uniform Expansivity, and Symbolic Shift Realizations

This module develops positive expansivity and two-sided expansivity for discrete-time dynamical
systems on pseudometric and uniform spaces, proves conjugacy invariance, iterate-power invariance,
and periodic-point finiteness on compact pseudometric spaces, and realizes the canonical one-sided
and two-sided full symbolic shifts over arbitrary alphabets.

## Main declarations

- `Dynamics.homeomorph_pow_eq_iterate`, `Dynamics.homeomorph_zpow_natCast_eq_iterate`,
  `Dynamics.homeomorph_symm_zpow_apply`, `Dynamics.homeomorph_zpow_add_apply`,
  `Dynamics.semiconj_homeomorph_zpow`, `Dynamics.homeomorph_zpow_fixed_of_fixed`,
  `Dynamics.homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt`: group-power, integer-iterate,
  semiconjugacy, fixed-point, and periodic-point reduction lemmas for self-homeomorphisms.
- `Dynamics.IsPositivelyExpansiveWith`, `Dynamics.IsPositivelyExpansive`: metric positive
  expansivity of `f : X → X` on a pseudometric space.
- `Dynamics.IsTwoSidedExpansiveWith`, `Dynamics.IsTwoSidedExpansive`: metric two-sided expansivity
  of `f : X ≃ₜ X` on a pseudometric space.
- `Dynamics.IsUniformPositivelyExpansiveWith`, `Dynamics.IsUniformPositivelyExpansive`,
  `Dynamics.IsUniformTwoSidedExpansiveWith`, `Dynamics.IsUniformTwoSidedExpansive`: entourage
  formulations of positive and two-sided expansivity on uniform spaces.
- `Dynamics.isPositivelyExpansive_iff_isUniformPositivelyExpansive`,
  `Dynamics.isTwoSidedExpansive_iff_isUniformTwoSidedExpansive`: equivalence of metric and uniform
  expansivity on pseudometric spaces.
- `Dynamics.isUniformPositivelyExpansive_iff_of_uniformEquiv`,
  `Dynamics.isUniformTwoSidedExpansive_iff_of_uniformEquiv`,
  `Dynamics.isPositivelyExpansive_iff_of_homeomorph_compactSpace`,
  `Dynamics.isTwoSidedExpansive_iff_of_homeomorph_compactSpace`: conjugacy invariance under uniform
  isomorphisms and compact-space homeomorphisms.
- `Dynamics.isUniformPositivelyExpansive_iterate_iff`,
  `Dynamics.isPositivelyExpansive_iterate_iff_of_compactSpace`,
  `Dynamics.isUniformTwoSidedExpansive_pow_iff`,
  `Dynamics.isTwoSidedExpansive_pow_iff_of_compactSpace`: invariance under positive iterate powers.
- `Dynamics.IsPositivelyExpansive.finite_isPeriodicPt`,
  `Dynamics.IsTwoSidedExpansive.finite_isPeriodicPt`: finiteness of fixed-period points on compact
  pseudometric spaces.
- `Dynamics.oneSidedShift`, `Dynamics.oneSidedShiftMetricSpace`,
  `Dynamics.lipschitzWith_oneSidedShift`, `Dynamics.isPositivelyExpansiveWith_oneSidedShift`,
  `Dynamics.oneSidedShiftPeriodicEquiv`, `Dynamics.card_isPeriodicPt_oneSidedShift`: one-sided full
  shift realization, `2`-Lipschitz bound, positive expansivity, and periodic-point classification.
- `Dynamics.twoSidedShift`, `Dynamics.intNatEquiv`, `Dynamics.twoSidedShiftMetricSpace`,
  `Dynamics.isTwoSidedExpansiveWith_twoSidedShift`,
  `Dynamics.not_isUniformPositivelyExpansive_twoSidedShift`,
  `Dynamics.not_isPositivelyExpansive_twoSidedShift`: two-sided full shift realization separating
  two-sided expansivity from positive expansivity on every nontrivial alphabet.

## References

* Zhengyu Yin, *Finite type as fundamental objects even non-single-valued and non-continuous*,
  arXiv:2412.11675 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section HomeomorphPowHelpers

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The `n`-th natural power of a self-homeomorphism `f : X ≃ₜ X` acts as the `n`-fold iterate
`(⇑f)^[n]`. -/
theorem homeomorph_pow_eq_iterate (f : X ≃ₜ X) (n : ℕ) (x : X) : (f ^ n) x = (⇑f)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Homeomorph.mul_apply, ih, Function.iterate_succ_apply']

/-- The nonnegative integer power `f ^ (n : ℤ)` of a self-homeomorphism acts as the `n`-fold
iterate `(⇑f)^[n]`. -/
theorem homeomorph_zpow_natCast_eq_iterate (f : X ≃ₜ X) (n : ℕ) (x : X) :
    (f ^ (n : ℤ)) x = (⇑f)^[n] x := by
  rw [zpow_natCast, homeomorph_pow_eq_iterate]

/-- Taking an integer power of `f.symm` agrees pointwise with the negated integer power of `f`. -/
theorem homeomorph_symm_zpow_apply (f : X ≃ₜ X) (n : ℤ) (x : X) :
    (f.symm ^ n) x = (f ^ (-n)) x := by
  have hinv : f.symm = f⁻¹ := rfl
  rw [hinv, inv_zpow, ← zpow_neg]

/-- Integer powers of a self-homeomorphism compose additively pointwise:
`(f ^ (m + n)) x = (f ^ m) ((f ^ n) x)`. -/
theorem homeomorph_zpow_add_apply (f : X ≃ₜ X) (m n : ℤ) (x : X) :
    (f ^ (m + n)) x = (f ^ m) ((f ^ n) x) := by
  rw [zpow_add, Homeomorph.mul_apply]

private lemma homeomorph_pow_zpow_apply (f : X ≃ₜ X) (k : ℕ) (q : ℤ) (x : X) :
    ((f ^ k) ^ q) x = (f ^ ((k : ℤ) * q)) x := by
  rw [← zpow_natCast, ← zpow_mul]

private lemma int_toNat_emod_lt_and_eq {k : ℕ} (hk : 0 < k) (n : ℤ) :
    (n % (k : ℤ)).toNat < k ∧ n = ((n % (k : ℤ)).toNat : ℤ) + (k : ℤ) * (n / (k : ℤ)) := by
  have hk_pos : (0 : ℤ) < k := Nat.cast_pos.mpr hk
  have hr_nonneg : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n hk_pos.ne'
  have hr_lt_int : n % (k : ℤ) < k := Int.emod_lt_of_pos n hk_pos
  have hr_cast : ((n % (k : ℤ)).toNat : ℤ) = n % (k : ℤ) := Int.toNat_of_nonneg hr_nonneg
  refine ⟨by omega, ?_⟩
  rw [hr_cast, Int.emod_add_mul_ediv]

/-- Semiconjugacy between self-homeomorphisms extends to all integer powers `f ^ n` and `g ^ n`. -/
theorem semiconj_homeomorph_zpow {e : X ≃ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y}
    (hconj : Function.Semiconj e f g) (n : ℤ) : Function.Semiconj e ⇑(f ^ n) ⇑(g ^ n) := fun x ↦ by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact hconj.iterate_right m x
  | negSucc m =>
    have hneg : Int.negSucc m = - ((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
    exact (hconj.inverses_right f.right_inv g.left_inv).iterate_right (m + 1) x

/-- Every integer power of a self-homeomorphism `g : X ≃ₜ X` fixes every fixed point of `g`. -/
theorem homeomorph_zpow_fixed_of_fixed {g : X ≃ₜ X} {x : X} (hx : g x = x) (q : ℤ) :
    (g ^ q) x = x := by
  have hsymm : g.symm x = x := g.injective (by rw [g.apply_symm_apply, hx])
  cases q with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate]
    exact Function.IsFixedPt.iterate hx m
  | negSucc m =>
    have hneg : Int.negSucc m = - ((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate]
    exact Function.IsFixedPt.iterate hsymm (m + 1)

/-- On a periodic point `x` of positive period `p` for `f : X ≃ₜ X`, every integer power `(f ^ n) x`
reduces to the forward iterate `(⇑f)^[(n % (p : ℤ)).toNat] x`. -/
theorem homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt {f : X ≃ₜ X} {p : ℕ} (hp : 0 < p)
    {x : X} (hx : Function.IsPeriodicPt (⇑f) p x) (n : ℤ) :
    (f ^ n) x = (⇑f)^[(n % (p : ℤ)).toNat] x := by
  obtain ⟨_, hn_eq⟩ := int_toNat_emod_lt_and_eq hp n
  have hfp : (f ^ p) x = x := (homeomorph_pow_eq_iterate f p x).trans hx.eq
  conv_lhs => rw [hn_eq]
  rw [homeomorph_zpow_add_apply, ← homeomorph_pow_zpow_apply,
    homeomorph_zpow_fixed_of_fixed hfp (n / (p : ℤ)), homeomorph_zpow_natCast_eq_iterate]

end HomeomorphPowHelpers

/-! ### Metric and uniform expansivity definitions -/

section MetricExpansivityDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Metric positive expansivity with constant `c`: `0 < c` and any two points whose forward orbits
stay within distance `c` for all `n : ℕ` coincide. -/
def IsPositivelyExpansiveWith (c : ℝ) (f : X → X) : Prop :=
  0 < c ∧ ∀ ⦃x y : X⦄, (∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ c) → x = y

/-- Definitional unfolding of `IsPositivelyExpansiveWith`. -/
lemma isPositivelyExpansiveWith_def (c : ℝ) (f : X → X) :
    IsPositivelyExpansiveWith c f =
      (0 < c ∧ ∀ ⦃x y : X⦄, (∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ c) → x = y) := rfl

/-- Characterization of metric positive expansivity with constant `c`. -/
@[simp, grind =]
lemma isPositivelyExpansiveWith_iff {c : ℝ} {f : X → X} :
    IsPositivelyExpansiveWith c f ↔
      0 < c ∧ ∀ ⦃x y : X⦄, (∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ c) → x = y := Iff.rfl

/-- Contrapositive characterization of `Dynamics.IsPositivelyExpansiveWith`: distinct points
separate strictly beyond `c` at some forward iterate `n : ℕ`. -/
lemma isPositivelyExpansiveWith_iff_exists_gt {c : ℝ} {f : X → X} :
    IsPositivelyExpansiveWith c f ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ n : ℕ, c < dist (f^[n] x) (f^[n] y) := by
  refine and_congr_right' ⟨fun h x y hne ↦ ?_, fun h x y hle ↦ ?_⟩
  · by_contra! hle; exact hne (h hle)
  · by_contra hne; obtain ⟨n, hn⟩ := h hne; exact not_lt_of_ge (hle n) hn

/-- Metric positive expansivity of `f : X → X`: existence of an expansivity constant `c > 0`. -/
def IsPositivelyExpansive (f : X → X) : Prop := ∃ c : ℝ, IsPositivelyExpansiveWith c f

/-- Definitional unfolding of `IsPositivelyExpansive`. -/
lemma isPositivelyExpansive_def (f : X → X) :
    IsPositivelyExpansive f = ∃ c : ℝ, IsPositivelyExpansiveWith c f := rfl

/-- Characterization of metric positive expansivity. -/
@[simp, grind =]
lemma isPositivelyExpansive_iff {f : X → X} :
    IsPositivelyExpansive f ↔ ∃ c : ℝ, IsPositivelyExpansiveWith c f := Iff.rfl

/-- Metric two-sided expansivity of `f : X ≃ₜ X` with constant `c`: `0 < c` and any two points whose
full integer orbits stay within distance `c` for all `n : ℤ` coincide. -/
def IsTwoSidedExpansiveWith (c : ℝ) (f : X ≃ₜ X) : Prop :=
  0 < c ∧ ∀ ⦃x y : X⦄, (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ c) → x = y

/-- Definitional unfolding of `IsTwoSidedExpansiveWith`. -/
lemma isTwoSidedExpansiveWith_def (c : ℝ) (f : X ≃ₜ X) :
    IsTwoSidedExpansiveWith c f =
      (0 < c ∧ ∀ ⦃x y : X⦄, (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ c) → x = y) := rfl

/-- Characterization of metric two-sided expansivity with constant `c`. -/
@[simp, grind =]
lemma isTwoSidedExpansiveWith_iff {c : ℝ} {f : X ≃ₜ X} :
    IsTwoSidedExpansiveWith c f ↔
      0 < c ∧ ∀ ⦃x y : X⦄, (∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ c) → x = y := Iff.rfl

/-- Contrapositive characterization of `Dynamics.IsTwoSidedExpansiveWith`: distinct points separate
strictly beyond `c` at some integer iterate `n : ℤ`. -/
lemma isTwoSidedExpansiveWith_iff_exists_gt {c : ℝ} {f : X ≃ₜ X} :
    IsTwoSidedExpansiveWith c f ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y → ∃ n : ℤ, c < dist ((f ^ n) x) ((f ^ n) y) := by
  refine and_congr_right' ⟨fun h x y hne ↦ ?_, fun h x y hle ↦ ?_⟩
  · by_contra! hle; exact hne (h hle)
  · by_contra hne; obtain ⟨n, hn⟩ := h hne; exact not_lt_of_ge (hle n) hn

/-- Metric two-sided expansivity of `f : X ≃ₜ X`: existence of an expansivity constant `c > 0`. -/
def IsTwoSidedExpansive (f : X ≃ₜ X) : Prop := ∃ c : ℝ, IsTwoSidedExpansiveWith c f

/-- Definitional unfolding of `IsTwoSidedExpansive`. -/
lemma isTwoSidedExpansive_def (f : X ≃ₜ X) :
    IsTwoSidedExpansive f = ∃ c : ℝ, IsTwoSidedExpansiveWith c f := rfl

/-- Characterization of metric two-sided expansivity. -/
@[simp, grind =]
lemma isTwoSidedExpansive_iff {f : X ≃ₜ X} :
    IsTwoSidedExpansive f ↔ ∃ c : ℝ, IsTwoSidedExpansiveWith c f := Iff.rfl

end MetricExpansivityDefs

section UniformExpansivityDefs

variable {X : Type*} [UniformSpace X]

/-- Uniform positive expansivity of `f : X → X` with entourage `V ∈ uniformity X`: forward orbits
remaining inside `V` for all `n : ℕ` force equality of initial points. -/
def IsUniformPositivelyExpansiveWith (V : Set (X × X)) (f : X → X) : Prop :=
  V ∈ uniformity X ∧ ∀ ⦃x y : X⦄, (∀ n : ℕ, (f^[n] x, f^[n] y) ∈ V) → x = y

/-- Definitional unfolding of `IsUniformPositivelyExpansiveWith`. -/
lemma isUniformPositivelyExpansiveWith_def (V : Set (X × X)) (f : X → X) :
    IsUniformPositivelyExpansiveWith V f =
      (V ∈ uniformity X ∧ ∀ ⦃x y : X⦄, (∀ n : ℕ, (f^[n] x, f^[n] y) ∈ V) → x = y) := rfl

/-- Characterization of uniform positive expansivity with entourage `V`. -/
@[simp, grind =]
lemma isUniformPositivelyExpansiveWith_iff {V : Set (X × X)} {f : X → X} :
    IsUniformPositivelyExpansiveWith V f ↔
      V ∈ uniformity X ∧ ∀ ⦃x y : X⦄, (∀ n : ℕ, (f^[n] x, f^[n] y) ∈ V) → x = y := Iff.rfl

/-- Uniform positive expansivity of `f : X → X`: existence of an expansive entourage
`V ∈ uniformity X`. -/
def IsUniformPositivelyExpansive (f : X → X) : Prop :=
  ∃ V : Set (X × X), IsUniformPositivelyExpansiveWith V f

/-- Definitional unfolding of `IsUniformPositivelyExpansive`. -/
lemma isUniformPositivelyExpansive_def (f : X → X) :
    IsUniformPositivelyExpansive f = ∃ V : Set (X × X), IsUniformPositivelyExpansiveWith V f := rfl

/-- Characterization of uniform positive expansivity. -/
@[simp, grind =]
lemma isUniformPositivelyExpansive_iff {f : X → X} :
    IsUniformPositivelyExpansive f ↔ ∃ V : Set (X × X), IsUniformPositivelyExpansiveWith V f :=
  Iff.rfl

/-- Uniform two-sided expansivity of `f : X ≃ₜ X` with entourage `V ∈ uniformity X`: full integer
orbits remaining inside `V` for all `n : ℤ` force equality of initial points. -/
def IsUniformTwoSidedExpansiveWith (V : Set (X × X)) (f : X ≃ₜ X) : Prop :=
  V ∈ uniformity X ∧ ∀ ⦃x y : X⦄, (∀ n : ℤ, ((f ^ n) x, (f ^ n) y) ∈ V) → x = y

/-- Definitional unfolding of `IsUniformTwoSidedExpansiveWith`. -/
lemma isUniformTwoSidedExpansiveWith_def (V : Set (X × X)) (f : X ≃ₜ X) :
    IsUniformTwoSidedExpansiveWith V f =
      (V ∈ uniformity X ∧ ∀ ⦃x y : X⦄, (∀ n : ℤ, ((f ^ n) x, (f ^ n) y) ∈ V) → x = y) := rfl

/-- Characterization of uniform two-sided expansivity with entourage `V`. -/
@[simp, grind =]
lemma isUniformTwoSidedExpansiveWith_iff {V : Set (X × X)} {f : X ≃ₜ X} :
    IsUniformTwoSidedExpansiveWith V f ↔
      V ∈ uniformity X ∧ ∀ ⦃x y : X⦄, (∀ n : ℤ, ((f ^ n) x, (f ^ n) y) ∈ V) → x = y := Iff.rfl

/-- Uniform two-sided expansivity of `f : X ≃ₜ X`: existence of a two-sided expansive entourage
`V ∈ uniformity X`. -/
def IsUniformTwoSidedExpansive (f : X ≃ₜ X) : Prop :=
  ∃ V : Set (X × X), IsUniformTwoSidedExpansiveWith V f

/-- Definitional unfolding of `IsUniformTwoSidedExpansive`. -/
lemma isUniformTwoSidedExpansive_def (f : X ≃ₜ X) :
    IsUniformTwoSidedExpansive f = ∃ V : Set (X × X), IsUniformTwoSidedExpansiveWith V f := rfl

/-- Characterization of uniform two-sided expansivity. -/
@[simp, grind =]
lemma isUniformTwoSidedExpansive_iff {f : X ≃ₜ X} :
    IsUniformTwoSidedExpansive f ↔ ∃ V : Set (X × X), IsUniformTwoSidedExpansiveWith V f :=
  Iff.rfl

end UniformExpansivityDefs

/-! ### Metric-uniform equivalence, forward-to-two-sided bridge, and inversion symmetry -/

section MetricUniformBridge

variable {X : Type*} [PseudoMetricSpace X]

private lemma metric_expansive_iff_uniform_expansive {ι : Type*} (F : ι → X → X) :
    (∃ c : ℝ, 0 < c ∧ ∀ ⦃x y : X⦄, (∀ n : ι, dist (F n x) (F n y) ≤ c) → x = y) ↔
      ∃ V : Set (X × X), V ∈ uniformity X ∧
        ∀ ⦃x y : X⦄, (∀ n : ι, (F n x, F n y) ∈ V) → x = y := by
  refine ⟨fun ⟨c, hc, hexp⟩ ↦ ?_, fun ⟨V, hV, hexp⟩ ↦ ?_⟩
  · exact ⟨{p : X × X | dist p.1 p.2 ≤ c},
      Metric.mem_uniformity_dist.mpr ⟨c, hc, fun {_ _} hlt ↦ le_of_lt hlt⟩, fun _ _ h ↦ hexp h⟩
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hV
    exact ⟨ε / 2, half_pos hε,
      fun _ _ h ↦ hexp fun n ↦ hsub (lt_of_le_of_lt (h n) (half_lt_self hε))⟩

/-- On any pseudometric space, metric positive expansivity is equivalent to uniform positive
expansivity for the induced uniformity. -/
theorem isPositivelyExpansive_iff_isUniformPositivelyExpansive {f : X → X} :
    IsPositivelyExpansive f ↔ IsUniformPositivelyExpansive f :=
  metric_expansive_iff_uniform_expansive fun n : ℕ ↦ f^[n]

/-- On any pseudometric space, metric two-sided expansivity of a homeomorphism is equivalent to
uniform two-sided expansivity for the induced uniformity. -/
theorem isTwoSidedExpansive_iff_isUniformTwoSidedExpansive {f : X ≃ₜ X} :
    IsTwoSidedExpansive f ↔ IsUniformTwoSidedExpansive f :=
  metric_expansive_iff_uniform_expansive fun n : ℤ ↦ ⇑(f ^ n)

/-- Positive expansivity of `⇑f` with constant `c` implies two-sided expansivity of `f : X ≃ₜ X`
with the same constant `c`. -/
theorem IsPositivelyExpansiveWith.isTwoSidedExpansiveWith {c : ℝ} {f : X ≃ₜ X}
    (h : IsPositivelyExpansiveWith c ⇑f) : IsTwoSidedExpansiveWith c f := by
  refine ⟨h.1, fun x y hxy ↦ h.2 fun n ↦ ?_⟩
  rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_natCast_eq_iterate]
  exact hxy (n : ℤ)

/-- Positive expansivity of `⇑f` implies two-sided expansivity of `f : X ≃ₜ X`. -/
theorem IsPositivelyExpansive.isTwoSidedExpansive {f : X ≃ₜ X}
    (h : IsPositivelyExpansive ⇑f) : IsTwoSidedExpansive f :=
  let ⟨c, hc⟩ := h; ⟨c, hc.isTwoSidedExpansiveWith⟩

private lemma isTwoSidedExpansiveWith_symm_of {c : ℝ} {f : X ≃ₜ X}
    (h : IsTwoSidedExpansiveWith c f) : IsTwoSidedExpansiveWith c f.symm := by
  refine ⟨h.1, fun x y hxy ↦ h.2 fun n ↦ ?_⟩
  have hneg := hxy (-n)
  rwa [homeomorph_symm_zpow_apply, homeomorph_symm_zpow_apply, neg_neg] at hneg

/-- Two-sided expansivity with constant `c` is invariant under inversion `f.symm`. -/
theorem isTwoSidedExpansiveWith_symm_iff {c : ℝ} {f : X ≃ₜ X} :
    IsTwoSidedExpansiveWith c f.symm ↔ IsTwoSidedExpansiveWith c f :=
  ⟨fun h ↦ isTwoSidedExpansiveWith_symm_of h, isTwoSidedExpansiveWith_symm_of⟩

/-- Two-sided expansivity is invariant under inversion `f.symm`. -/
theorem isTwoSidedExpansive_symm_iff {f : X ≃ₜ X} :
    IsTwoSidedExpansive f.symm ↔ IsTwoSidedExpansive f :=
  exists_congr fun _ ↦ isTwoSidedExpansiveWith_symm_iff

end MetricUniformBridge

/-! ### Conjugacy invariance under `UniformEquiv` and compact `Homeomorph` -/

section UniformConjugacy

variable {X Y : Type*} [UniformSpace X] [UniformSpace Y]

private lemma uniformEquiv_semiconj_symm {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) : Function.Semiconj e.symm g f := fun y ↦
  e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])

private lemma isUniformPositivelyExpansive_of_uniformEquiv_right {e : X ≃ᵤ Y} {f : X → X}
    {g : Y → Y} (hconj : Function.Semiconj e f g) (hg : IsUniformPositivelyExpansive g) :
    IsUniformPositivelyExpansive f := by
  obtain ⟨W, hW, hexp⟩ := hg
  refine ⟨Prod.map e e ⁻¹' W, e.uniformContinuous hW, fun x y hxy ↦ e.injective (hexp fun n ↦ ?_)⟩
  have hn := hxy n
  simp only [Set.mem_preimage, Prod.map_apply] at hn
  rwa [hconj.iterate_right n x, hconj.iterate_right n y] at hn

/-- Uniform positive expansivity is preserved under conjugacy by a uniform isomorphism `e : X ≃ᵤ Y`.
-/
theorem isUniformPositivelyExpansive_iff_of_uniformEquiv {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) :
    IsUniformPositivelyExpansive f ↔ IsUniformPositivelyExpansive g :=
  ⟨isUniformPositivelyExpansive_of_uniformEquiv_right (uniformEquiv_semiconj_symm hconj),
    isUniformPositivelyExpansive_of_uniformEquiv_right hconj⟩

private lemma isUniformTwoSidedExpansive_of_uniformEquiv_right {e : X ≃ᵤ Y} {f : X ≃ₜ X}
    {g : Y ≃ₜ Y} (hconj : Function.Semiconj e f g) (hg : IsUniformTwoSidedExpansive g) :
    IsUniformTwoSidedExpansive f := by
  obtain ⟨W, hW, hexp⟩ := hg
  refine ⟨Prod.map e e ⁻¹' W, e.uniformContinuous hW, fun x y hxy ↦ e.injective (hexp fun n ↦ ?_)⟩
  have hn := hxy n
  simp only [Set.mem_preimage, Prod.map_apply] at hn
  have hz := semiconj_homeomorph_zpow (e := e.toEquiv) hconj n
  have hzx : e ((f ^ n) x) = (g ^ n) (e x) := hz x
  have hzy : e ((f ^ n) y) = (g ^ n) (e y) := hz y
  rwa [hzx, hzy] at hn

/-- Uniform two-sided expansivity is preserved under conjugacy by a uniform isomorphism
`e : X ≃ᵤ Y`. -/
theorem isUniformTwoSidedExpansive_iff_of_uniformEquiv {e : X ≃ᵤ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y}
    (hconj : Function.Semiconj e f g) :
    IsUniformTwoSidedExpansive f ↔ IsUniformTwoSidedExpansive g :=
  ⟨isUniformTwoSidedExpansive_of_uniformEquiv_right (e := e.symm)
      (uniformEquiv_semiconj_symm hconj),
    isUniformTwoSidedExpansive_of_uniformEquiv_right hconj⟩

end UniformConjugacy

section CompactConjugacy

variable {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y]

private def homeomorphToUniformEquivOfCompact (h : X ≃ₜ Y) : X ≃ᵤ Y where
  toEquiv := h.toEquiv
  uniformContinuous_toFun := CompactSpace.uniformContinuous_of_continuous h.continuous
  uniformContinuous_invFun := CompactSpace.uniformContinuous_of_continuous h.symm.continuous

/-- On compact pseudometric spaces, metric positive expansivity is invariant under conjugacy by a
homeomorphism `h : X ≃ₜ Y`. -/
theorem isPositivelyExpansive_iff_of_homeomorph_compactSpace {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) :
    IsPositivelyExpansive f ↔ IsPositivelyExpansive g := by
  rw [isPositivelyExpansive_iff_isUniformPositivelyExpansive,
    isPositivelyExpansive_iff_isUniformPositivelyExpansive]
  exact isUniformPositivelyExpansive_iff_of_uniformEquiv
    (e := homeomorphToUniformEquivOfCompact h) hconj

/-- On compact pseudometric spaces, metric two-sided expansivity is invariant under conjugacy by a
homeomorphism `h : X ≃ₜ Y`. -/
theorem isTwoSidedExpansive_iff_of_homeomorph_compactSpace {h : X ≃ₜ Y} {f : X ≃ₜ X} {g : Y ≃ₜ Y}
    (hconj : Function.Semiconj h f g) :
    IsTwoSidedExpansive f ↔ IsTwoSidedExpansive g := by
  rw [isTwoSidedExpansive_iff_isUniformTwoSidedExpansive,
    isTwoSidedExpansive_iff_isUniformTwoSidedExpansive]
  exact isUniformTwoSidedExpansive_iff_of_uniformEquiv
    (e := homeomorphToUniformEquivOfCompact h) hconj

end CompactConjugacy

/-! ### Iterate and power invariance -/

section UniformIteratePower

variable {X : Type*} [UniformSpace X]

/-- If an iterate `f^[k]` is uniformly positively expansive, then `f` is uniformly positively
expansive. -/
theorem IsUniformPositivelyExpansive.of_iterate {f : X → X} {k : ℕ}
    (h : IsUniformPositivelyExpansive (f^[k])) : IsUniformPositivelyExpansive f := by
  obtain ⟨V, hV, hexp⟩ := h
  refine ⟨V, hV, fun x y hxy ↦ hexp fun n ↦ ?_⟩
  rw [← Function.iterate_mul]
  exact hxy (k * n)

/-- If `f : X → X` is uniformly continuous and uniformly positively expansive, then `f^[k]` is
uniformly positively expansive for every `k > 0`. -/
theorem IsUniformPositivelyExpansive.iterate {f : X → X} {k : ℕ} (hk : 0 < k)
    (huc : UniformContinuous f) (h : IsUniformPositivelyExpansive f) :
    IsUniformPositivelyExpansive (f^[k]) := by
  obtain ⟨V, hV, hexp⟩ := h
  let W : Set (X × X) := ⋂ r ∈ Finset.range k, Prod.map (f^[r]) (f^[r]) ⁻¹' V
  have hW : W ∈ uniformity X :=
    (Filter.biInter_finset_mem (Finset.range k)).mpr fun r _ ↦
      (UniformContinuous.iterate f r huc) hV
  refine ⟨W, hW, fun x y hxy ↦ hexp fun n ↦ ?_⟩
  have hmem := hxy (n / k)
  simp only [W, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Prod.map_apply] at hmem
  have hstep := hmem (n % k) (Nat.mod_lt n hk)
  rwa [← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.mod_add_div] at hstep

/-- For a uniformly continuous map `f : X → X` and `0 < k`, `f^[k]` is uniformly positively
expansive if and only if `f` is uniformly positively expansive. -/
theorem isUniformPositivelyExpansive_iterate_iff {f : X → X} {k : ℕ} (hk : 0 < k)
    (huc : UniformContinuous f) :
    IsUniformPositivelyExpansive (f^[k]) ↔ IsUniformPositivelyExpansive f :=
  ⟨IsUniformPositivelyExpansive.of_iterate, IsUniformPositivelyExpansive.iterate hk huc⟩

/-- If a power `f ^ k` of `f : X ≃ₜ X` is uniformly two-sided expansive, then `f` is uniformly
two-sided expansive. -/
theorem IsUniformTwoSidedExpansive.of_pow {f : X ≃ₜ X} {k : ℕ}
    (h : IsUniformTwoSidedExpansive (f ^ k)) : IsUniformTwoSidedExpansive f := by
  obtain ⟨V, hV, hexp⟩ := h
  refine ⟨V, hV, fun x y hxy ↦ hexp fun q ↦ ?_⟩
  rw [homeomorph_pow_zpow_apply, homeomorph_pow_zpow_apply]
  exact hxy ((k : ℤ) * q)

/-- If `f : X ≃ₜ X` has uniformly continuous forward map and is uniformly two-sided expansive, then
`f ^ k` is uniformly two-sided expansive for every `k > 0`. -/
theorem IsUniformTwoSidedExpansive.pow {f : X ≃ₜ X} {k : ℕ} (hk : 0 < k)
    (hf : UniformContinuous f) (h : IsUniformTwoSidedExpansive f) :
    IsUniformTwoSidedExpansive (f ^ k) := by
  obtain ⟨V, hV, hexp⟩ := h
  let W : Set (X × X) := ⋂ r ∈ Finset.range k, Prod.map ((⇑f)^[r]) ((⇑f)^[r]) ⁻¹' V
  have hW : W ∈ uniformity X :=
    (Filter.biInter_finset_mem (Finset.range k)).mpr fun r _ ↦
      (UniformContinuous.iterate (⇑f) r hf) hV
  refine ⟨W, hW, fun x y hxy ↦ hexp fun n ↦ ?_⟩
  obtain ⟨hr_lt, hn_eq⟩ := int_toNat_emod_lt_and_eq hk n
  have hmem := hxy (n / (k : ℤ))
  simp only [W, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Prod.map_apply] at hmem
  have hstep := hmem (n % (k : ℤ)).toNat hr_lt
  rwa [homeomorph_pow_zpow_apply, homeomorph_pow_zpow_apply,
    ← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_natCast_eq_iterate,
    ← homeomorph_zpow_add_apply, ← homeomorph_zpow_add_apply, ← hn_eq] at hstep

/-- For `f : X ≃ₜ X` with uniformly continuous forward map and `0 < k`, `f ^ k` is uniformly
two-sided expansive if and only if `f` is uniformly two-sided expansive. -/
theorem isUniformTwoSidedExpansive_pow_iff {f : X ≃ₜ X} (hf : UniformContinuous f) {k : ℕ}
    (hk : 0 < k) :
    IsUniformTwoSidedExpansive (f ^ k) ↔ IsUniformTwoSidedExpansive f :=
  ⟨IsUniformTwoSidedExpansive.of_pow, IsUniformTwoSidedExpansive.pow hk hf⟩

end UniformIteratePower

/-! ### Compact iterate invariance and finiteness of fixed-period points -/

section CompactMetricProperties

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- On a compact pseudometric space, a continuous map `f : X → X` is positively expansive if and
only if `f^[k]` is positively expansive for `0 < k`. -/
theorem isPositivelyExpansive_iterate_iff_of_compactSpace {f : X → X} (hf : Continuous f) {k : ℕ}
    (hk : 0 < k) :
    IsPositivelyExpansive (f^[k]) ↔ IsPositivelyExpansive f := by
  rw [isPositivelyExpansive_iff_isUniformPositivelyExpansive,
    isPositivelyExpansive_iff_isUniformPositivelyExpansive]
  exact isUniformPositivelyExpansive_iterate_iff hk
    (CompactSpace.uniformContinuous_of_continuous hf)

/-- On a compact pseudometric space, a homeomorphism `f : X ≃ₜ X` is two-sided expansive if and only
if `f ^ k` is two-sided expansive for `0 < k`. -/
theorem isTwoSidedExpansive_pow_iff_of_compactSpace {f : X ≃ₜ X} {k : ℕ} (hk : 0 < k) :
    IsTwoSidedExpansive (f ^ k) ↔ IsTwoSidedExpansive f := by
  rw [isTwoSidedExpansive_iff_isUniformTwoSidedExpansive,
    isTwoSidedExpansive_iff_isUniformTwoSidedExpansive]
  exact isUniformTwoSidedExpansive_pow_iff
    (CompactSpace.uniformContinuous_of_continuous f.continuous) hk

private lemma exists_pos_forall_lt_dist_iterate_le {f : X → X} (hf : Continuous f) {c : ℝ}
    (hc : 0 < c) (p : ℕ) :
    ∃ δ > 0, ∀ ⦃x y : X⦄, dist x y < δ → ∀ r < p, dist (f^[r] x) (f^[r] y) ≤ c := by
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  have hV : {q : X × X | dist q.1 q.2 ≤ c} ∈ uniformity X :=
    Metric.mem_uniformity_dist.mpr ⟨c, hc, fun {_ _} hlt ↦ le_of_lt hlt⟩
  let W : Set (X × X) :=
    ⋂ r ∈ Finset.range p, Prod.map (f^[r]) (f^[r]) ⁻¹' {q : X × X | dist q.1 q.2 ≤ c}
  have hW : W ∈ uniformity X :=
    (Filter.biInter_finset_mem (Finset.range p)).mpr fun r _ ↦
      (UniformContinuous.iterate f r huc) hV
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.mp hW
  refine ⟨δ, hδ, fun x y hxy r hr ↦ ?_⟩
  have hmem := hsub hxy
  simp only [W, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Prod.map_apply,
    Set.mem_ofPred_eq] at hmem
  exact hmem r hr

private lemma finite_of_forall_dist_lt_imp_eq {S : Set X} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → x = y) : S.Finite := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Metric.ball z (δ / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hδ)⟩)
  have hmem : ∀ x : S, ∃ z : t, x.val ∈ Metric.ball z.val (δ / 2) := fun x ↦ by
    have hx := ht (Set.mem_univ x.val)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨z, hz, hball⟩ := hx
    exact ⟨⟨z, hz⟩, hball⟩
  choose g hg using hmem
  have hginj : Function.Injective g := fun x y hxy ↦ Subtype.ext <|
    hsep x.val x.property y.val y.property <| by
      have hx := Metric.mem_ball.mp (hg x)
      have hy := Metric.mem_ball.mp (hxy ▸ hg y)
      calc dist x.val y.val ≤ dist x.val (g x).val + dist y.val (g x).val :=
        dist_triangle_right _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add hx hy
        _ = δ := add_halves δ
  have : Finite S := Finite.of_injective g hginj
  exact Set.toFinite S

private lemma iterate_eq_iterate_mod_of_isPeriodicPt {α : Type*} {f : α → α} {p : ℕ} {x : α}
    (hx : Function.IsPeriodicPt f p x) (n : ℕ) : f^[n] x = f^[n % p] x := by
  conv_lhs => rw [← Nat.mod_add_div n p]
  rw [Function.iterate_add_apply, (hx.mul_const (n / p)).eq]

/-- On a compact pseudometric space, any continuous positively expansive self-map `f : X → X` has
only finitely many periodic points of any fixed positive period `p > 0`. -/
theorem IsPositivelyExpansive.finite_isPeriodicPt {f : X → X} (hf : Continuous f)
    (h : IsPositivelyExpansive f) {p : ℕ} (hp : 0 < p) :
    {x : X | Function.IsPeriodicPt f p x}.Finite := by
  obtain ⟨c, hc, hexp⟩ := h
  obtain ⟨δ, hδ, hstep⟩ := exists_pos_forall_lt_dist_iterate_le hf hc p
  refine finite_of_forall_dist_lt_imp_eq hδ fun x hx y hy hxy ↦ hexp fun n ↦ ?_
  rw [iterate_eq_iterate_mod_of_isPeriodicPt hx n, iterate_eq_iterate_mod_of_isPeriodicPt hy n]
  exact hstep hxy (n % p) (Nat.mod_lt n hp)

/-- On a compact pseudometric space, any two-sided expansive homeomorphism `f : X ≃ₜ X` has only
finitely many periodic points of any fixed positive period `p > 0`. -/
theorem IsTwoSidedExpansive.finite_isPeriodicPt {f : X ≃ₜ X} (h : IsTwoSidedExpansive f) {p : ℕ}
    (hp : 0 < p) :
    {x : X | Function.IsPeriodicPt (⇑f) p x}.Finite := by
  obtain ⟨c, hc, hexp⟩ := h
  obtain ⟨δ, hδ, hstep⟩ := exists_pos_forall_lt_dist_iterate_le f.continuous hc p
  refine finite_of_forall_dist_lt_imp_eq hδ fun x hx y hy hxy ↦ hexp fun n ↦ ?_
  rw [homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt hp hx n,
    homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt hp hy n]
  exact hstep hxy _ (int_toNat_emod_lt_and_eq hp n).1

end CompactMetricProperties

/-! ### One-sided full symbolic shift -/

section OneSidedShift

/-- The one-sided left shift `σ : (ℕ → A) → (ℕ → A)` sending `x` to `k ↦ x (k + 1)`. -/
def oneSidedShift {A : Type*} (x : ℕ → A) : ℕ → A := fun k ↦ x (k + 1)

/-- Definitional unfolding of `oneSidedShift`. -/
lemma oneSidedShift_def {A : Type*} (x : ℕ → A) : oneSidedShift x = fun k ↦ x (k + 1) := rfl

/-- Coordinatewise evaluation of `oneSidedShift`. -/
@[simp, grind =]
lemma oneSidedShift_apply {A : Type*} (x : ℕ → A) (k : ℕ) : oneSidedShift x k = x (k + 1) := rfl

/-- Coordinatewise evaluation of the `n`-th iterate of `oneSidedShift`. -/
@[simp]
lemma oneSidedShift_iterate_apply {A : Type*} (n : ℕ) (x : ℕ → A) (k : ℕ) :
    (oneSidedShift (A := A))^[n] x k = x (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', oneSidedShift_apply, ih]
    exact congrArg x (by omega)

/-- Continuity of `Dynamics.oneSidedShift` for the product topology on `ℕ → A`. -/
theorem continuous_oneSidedShift {A : Type*} [TopologicalSpace A] :
    Continuous (oneSidedShift (A := A)) :=
  continuous_pi fun k ↦ continuous_apply (k + 1)

/-- Standard combinatorial metric space on `ℕ → A` over a discrete alphabet `A`, with
`dist x y = (1 / 2) ^ PiNat.firstDiff x y` for `x ≠ y` and induced topology definitionally equal to
the product topology. -/
@[instance_reducible]
noncomputable def oneSidedShiftMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace (ℕ → A) :=
  PiNat.metricSpace

/-- Explicit equivalence between periodic points of `Dynamics.oneSidedShift` of positive period
`p > 0` and finite words `Fin p → A`. -/
def oneSidedShiftPeriodicEquiv (A : Type*) {p : ℕ} (hp : 0 < p) :
    {x : ℕ → A | Function.IsPeriodicPt oneSidedShift p x} ≃ (Fin p → A) where
  toFun x i := x.val i.val
  invFun w :=
    ⟨fun n ↦ w ⟨n % p, Nat.mod_lt n hp⟩, by
      funext k; rw [oneSidedShift_iterate_apply]
      exact congrArg w (Fin.ext (Nat.add_mod_right k p))⟩
  left_inv x := by
    apply Subtype.ext; funext n; dsimp only
    have hmul : x.val (n % p + p * (n / p)) = x.val (n % p) := by
      calc x.val (n % p + p * (n / p))
          = (oneSidedShift (A := A))^[p * (n / p)] x.val (n % p) :=
            (oneSidedShift_iterate_apply (p * (n / p)) x.val (n % p)).symm
        _ = x.val (n % p) := congrFun (x.property.mul_const (n / p)).eq (n % p)
    rw [← hmul, Nat.mod_add_div]
  right_inv w := funext fun i ↦ congrArg w (Fin.ext (Nat.mod_eq_of_lt i.isLt))

/-- Evaluation of `oneSidedShiftPeriodicEquiv` extracts the prefix word on `Fin p`. -/
@[simp, grind =]
lemma oneSidedShiftPeriodicEquiv_apply {A : Type*} {p : ℕ} (hp : 0 < p)
    (x : {x : ℕ → A | Function.IsPeriodicPt oneSidedShift p x}) (i : Fin p) :
    oneSidedShiftPeriodicEquiv A hp x i = x.val i.val := rfl

/-- Evaluation of `(oneSidedShiftPeriodicEquiv A hp).symm` repeats `w` periodically mod `p`. -/
@[simp, grind =]
lemma oneSidedShiftPeriodicEquiv_symm_apply {A : Type*} {p : ℕ} (hp : 0 < p) (w : Fin p → A)
    (n : ℕ) :
    ((oneSidedShiftPeriodicEquiv A hp).symm w : ℕ → A) n = w ⟨n % p, Nat.mod_lt n hp⟩ := rfl

/-- Over a finite alphabet `A`, the number of periodic points of `Dynamics.oneSidedShift` of
positive period `p > 0` equals `(Fintype.card A) ^ p`. -/
theorem card_isPeriodicPt_oneSidedShift (A : Type*) [Fintype A] {p : ℕ} (hp : 0 < p) :
    Nat.card {x : ℕ → A | Function.IsPeriodicPt (oneSidedShift (A := A)) p x} =
      Fintype.card A ^ p := by
  rw [Nat.card_congr (oneSidedShiftPeriodicEquiv A hp), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

end OneSidedShift

section OneSidedShiftMetric

variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]

attribute [local instance] oneSidedShiftMetricSpace

private lemma dist_eq_one_of_apply_zero_ne {x y : ℕ → A} (h0 : x 0 ≠ y 0) : dist x y = 1 := by
  have hne : x ≠ y := fun h ↦ h0 (congrFun h 0)
  have hfd : PiNat.firstDiff x y = 0 := by
    by_contra hpos
    exact h0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
  rw [PiNat.dist_eq_of_ne hne, hfd, pow_zero]

/-- With respect to `Dynamics.oneSidedShiftMetricSpace A`, `Dynamics.oneSidedShift` is
`2`-Lipschitz. -/
theorem lipschitzWith_oneSidedShift : LipschitzWith 2 (oneSidedShift (A := A)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rcases eq_or_ne (oneSidedShift x) (oneSidedShift y) with hshift | hshift
  · rw [hshift, dist_self]; positivity
  · have hxy : x ≠ y := fun h ↦ hshift (congrArg oneSidedShift h)
    have hdiff : x (PiNat.firstDiff (oneSidedShift x) (oneSidedShift y) + 1) ≠
        y (PiNat.firstDiff (oneSidedShift x) (oneSidedShift y) + 1) :=
      PiNat.apply_firstDiff_ne hshift
    have hfd_le : PiNat.firstDiff x y ≤
        PiNat.firstDiff (oneSidedShift x) (oneSidedShift y) + 1 := by
      by_contra! hlt; exact hdiff (PiNat.apply_eq_of_lt_firstDiff hlt)
    rw [PiNat.dist_eq_of_ne hshift, PiNat.dist_eq_of_ne hxy, NNReal.coe_ofNat]
    calc (1 / 2 : ℝ) ^ PiNat.firstDiff (oneSidedShift x) (oneSidedShift y)
        = 2 * (1 / 2 : ℝ) ^ (PiNat.firstDiff (oneSidedShift x) (oneSidedShift y) + 1) := by ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ PiNat.firstDiff x y :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) (by norm_num) hfd_le) (by positivity)

/-- With respect to `Dynamics.oneSidedShiftMetricSpace A`, `Dynamics.oneSidedShift` is positively
expansive with any constant `c ∈ Set.Ioo 0 1`. -/
theorem isPositivelyExpansiveWith_oneSidedShift_of_mem_Ioo {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    IsPositivelyExpansiveWith c (oneSidedShift (A := A)) := by
  refine ⟨hc.1, fun x y hxy ↦ funext fun n ↦ ?_⟩
  by_contra hne
  have h0 : (oneSidedShift (A := A))^[n] x 0 ≠ (oneSidedShift (A := A))^[n] y 0 := by
    simpa only [oneSidedShift_iterate_apply, zero_add] using hne
  linarith [dist_eq_one_of_apply_zero_ne A h0, hxy n, hc.2]

/-- With respect to `Dynamics.oneSidedShiftMetricSpace A`, `Dynamics.oneSidedShift` is positively
expansive with constant `1 / 2`. -/
theorem isPositivelyExpansiveWith_oneSidedShift :
    IsPositivelyExpansiveWith (1 / 2) (oneSidedShift (A := A)) :=
  isPositivelyExpansiveWith_oneSidedShift_of_mem_Ioo A ⟨by norm_num, by norm_num⟩

/-- With respect to `Dynamics.oneSidedShiftMetricSpace A`, `Dynamics.oneSidedShift` is positively
expansive. -/
theorem isPositivelyExpansive_oneSidedShift :
    IsPositivelyExpansive (oneSidedShift (A := A)) :=
  ⟨1 / 2, isPositivelyExpansiveWith_oneSidedShift A⟩

end OneSidedShiftMetric

/-! ### Two-sided full symbolic shift and separation from positive expansivity -/

section TwoSidedShift

/-- The two-sided shift homeomorphism `σ : (ℤ → A) ≃ₜ (ℤ → A)` sending `x` to `k ↦ x (k + 1)` with
inverse `k ↦ x (k - 1)`. -/
def twoSidedShift (A : Type*) [TopologicalSpace A] : (ℤ → A) ≃ₜ (ℤ → A) where
  toFun x k := x (k + 1)
  invFun x k := x (k - 1)
  left_inv x := funext fun k ↦ congrArg x (Int.sub_add_cancel k 1)
  right_inv x := funext fun k ↦ congrArg x (Int.add_sub_cancel k 1)
  continuous_toFun := continuous_pi fun k ↦ continuous_apply (k + 1)
  continuous_invFun := continuous_pi fun k ↦ continuous_apply (k - 1)

/-- Coordinatewise evaluation of `twoSidedShift`. -/
@[simp, grind =]
lemma twoSidedShift_apply {A : Type*} [TopologicalSpace A] (x : ℤ → A) (k : ℤ) :
    twoSidedShift A x k = x (k + 1) := rfl

/-- Coordinatewise evaluation of the inverse of `twoSidedShift`. -/
@[simp, grind =]
lemma twoSidedShift_symm_apply {A : Type*} [TopologicalSpace A] (x : ℤ → A) (k : ℤ) :
    (twoSidedShift A).symm x k = x (k - 1) := rfl

/-- Coordinatewise evaluation of the `n`-th forward iterate of `twoSidedShift`. -/
@[simp]
lemma twoSidedShift_iterate_apply {A : Type*} [TopologicalSpace A] (n : ℕ) (x : ℤ → A) (k : ℤ) :
    (⇑(twoSidedShift A))^[n] x k = x (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', twoSidedShift_apply, ih]
    exact congrArg x (by omega)

private lemma twoSidedShift_symm_iterate_apply {A : Type*} [TopologicalSpace A] (n : ℕ)
    (x : ℤ → A) (k : ℤ) :
    (⇑(twoSidedShift A).symm)^[n] x k = x (k - n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', twoSidedShift_symm_apply, ih]
    exact congrArg x (by omega)

/-- Coordinatewise evaluation of any integer power `twoSidedShift A ^ n`. -/
@[simp]
lemma twoSidedShift_zpow_apply {A : Type*} [TopologicalSpace A] (n : ℤ) (x : ℤ → A) (k : ℤ) :
    ((twoSidedShift A ^ n) x) k = x (k + n) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate, twoSidedShift_iterate_apply]
  | negSucc m =>
    have hneg : Int.negSucc m = - ((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
      twoSidedShift_symm_iterate_apply]
    exact congrArg x (by omega)

/-- Canonical explicit bijection `ℤ ≃ ℕ` fixing `0`, enumerating positive integers at odd indices
`2 * k + 1` and negative integers `-(k + 1)` at positive even indices `2 * k + 2`. -/
def intNatEquiv : ℤ ≃ ℕ where
  toFun
    | Int.ofNat 0 => 0
    | Int.ofNat (k + 1) => 2 * k + 1
    | Int.negSucc k => 2 * k + 2
  invFun
    | 0 => 0
    | n + 1 => if n % 2 = 0 then Int.ofNat (n / 2 + 1) else Int.negSucc (n / 2)
  left_inv z := by
    match z with
    | Int.ofNat 0 => rfl
    | Int.ofNat (k + 1) =>
      dsimp only
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      rw [ite_eq_left hmod, hdiv]
    | Int.negSucc k =>
      dsimp only
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [ite_eq_right hmod, hdiv]
  right_inv m := by
    match m with
    | 0 => rfl
    | n + 1 =>
      dsimp only
      by_cases h : n % 2 = 0
      · rw [ite_eq_left h]; dsimp only; omega
      · rw [ite_eq_right h]; dsimp only; omega

/-- `intNatEquiv` sends `0 : ℤ` to `0 : ℕ`. -/
@[simp, grind =] lemma intNatEquiv_zero : intNatEquiv 0 = 0 := rfl

/-- `intNatEquiv.symm` sends `0 : ℕ` to `0 : ℤ`. -/
@[simp, grind =] lemma intNatEquiv_symm_zero : intNatEquiv.symm 0 = 0 := rfl

/-- Combinatorial metric space on `ℤ → A` over a discrete alphabet `A`, pulled back from
`Dynamics.oneSidedShiftMetricSpace A` along `Dynamics.intNatEquiv` with induced topology
definitionally equal to the product topology. -/
@[instance_reducible]
noncomputable def twoSidedShiftMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace (ℤ → A) :=
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  ((Homeomorph.piCongrLeft (Y := fun _ : ℤ ↦ A) intNatEquiv.symm).symm).isEmbedding.comapMetricSpace
    _

end TwoSidedShift

section TwoSidedShiftMetric

variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A]

attribute [local instance] twoSidedShiftMetricSpace

/-- With respect to `Dynamics.twoSidedShiftMetricSpace A`, `Dynamics.twoSidedShift A` is two-sided
expansive with any constant `c ∈ Set.Ioo 0 1`. -/
theorem isTwoSidedExpansiveWith_twoSidedShift_of_mem_Ioo {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    IsTwoSidedExpansiveWith c (twoSidedShift A) := by
  refine ⟨hc.1, fun x y hxy ↦ funext fun n ↦ ?_⟩
  by_contra hne
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  have h0 : φ ((twoSidedShift A ^ n) x) 0 ≠ φ ((twoSidedShift A ^ n) y) 0 := by
    simpa only [φ, intNatEquiv_symm_zero, twoSidedShift_zpow_apply, zero_add] using hne
  have hd1 : dist ((twoSidedShift A ^ n) x) ((twoSidedShift A ^ n) y) = 1 :=
    dist_eq_one_of_apply_zero_ne A h0
  linarith [hxy n, hc.2]

/-- With respect to `Dynamics.twoSidedShiftMetricSpace A`, `Dynamics.twoSidedShift A` is two-sided
expansive with constant `1 / 2`. -/
theorem isTwoSidedExpansiveWith_twoSidedShift :
    IsTwoSidedExpansiveWith (1 / 2) (twoSidedShift A) :=
  isTwoSidedExpansiveWith_twoSidedShift_of_mem_Ioo A ⟨by norm_num, by norm_num⟩

/-- With respect to `Dynamics.twoSidedShiftMetricSpace A`, `Dynamics.twoSidedShift A` is two-sided
expansive. -/
theorem isTwoSidedExpansive_twoSidedShift :
    IsTwoSidedExpansive (twoSidedShift A) :=
  ⟨1 / 2, isTwoSidedExpansiveWith_twoSidedShift A⟩

end TwoSidedShiftMetric

/-! ### Failure of positive expansivity on `ℤ → A` and non-expansive witnesses on `ℝ` -/

section SeparationAndNegativeWitnesses

private lemma not_isUniformPositivelyExpansive_twoSidedShift_of_eq_piTopology {A : Type*}
    [TopologicalSpace A] [Nontrivial A] (u : UniformSpace (ℤ → A))
    (hu : u.toTopologicalSpace = Pi.topologicalSpace) :
    ¬ @IsUniformPositivelyExpansive (ℤ → A) u ⇑(twoSidedShift A) := by
  rintro ⟨V, hV, hexp⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let x : ℤ → A := fun _ ↦ a
  let ySeq : ℕ → (ℤ → A) := fun m ↦ Function.update x (- (m : ℤ)) b
  have htend : Filter.Tendsto ySeq Filter.atTop (@nhds (ℤ → A) Pi.topologicalSpace x) := by
    rw [tendsto_pi_nhds]; intro k; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ((-k).toNat + 1)] with m hm
    have hne : k ≠ - (m : ℤ) := by omega
    exact (Function.update_of_ne hne b x).symm
  have hnhds : {z : ℤ → A | (x, z) ∈ V} ∈ @nhds (ℤ → A) Pi.topologicalSpace x := by
    rw [← hu]; exact @mem_nhds_left (ℤ → A) u x V hV
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually hnhds)
  have hshift_x : ∀ n : ℕ, (⇑(twoSidedShift A))^[n] x = x := fun n ↦
    funext fun k ↦ twoSidedShift_iterate_apply n x k
  have hshift_y : ∀ n : ℕ, (⇑(twoSidedShift A))^[n] (ySeq M) = ySeq (M + n) := fun n ↦ by
    funext k; rw [twoSidedShift_iterate_apply]; dsimp only [ySeq, x]
    rcases eq_or_ne k (- ((M + n : ℕ) : ℤ)) with rfl | hk
    · have hk' : - ((M + n : ℕ) : ℤ) + (n : ℤ) = - (M : ℤ) := by omega
      rw [hk', Function.update_self, Function.update_self]
    · have hk' : k + (n : ℤ) ≠ - (M : ℤ) := by omega
      rw [Function.update_of_ne hk', Function.update_of_ne hk]
  have hxy : x = ySeq M := hexp fun n ↦ by
    rw [hshift_x n, hshift_y n]
    exact hM (M + n) (Nat.le_add_right M n)
  have hval := congrFun hxy (- (M : ℤ))
  dsimp only [x, ySeq] at hval
  rw [Function.update_self] at hval
  exact hab hval

/-- Over any nontrivial uniform alphabet `A`, `Dynamics.twoSidedShift A` is not uniformly
positively expansive with respect to the product uniformity on `ℤ → A`. -/
theorem not_isUniformPositivelyExpansive_twoSidedShift (A : Type*) [UniformSpace A]
    [Nontrivial A] :
    ¬ IsUniformPositivelyExpansive ⇑(twoSidedShift A) :=
  not_isUniformPositivelyExpansive_twoSidedShift_of_eq_piTopology
    (Pi.uniformSpace fun _ : ℤ ↦ A) rfl

section DiscreteSeparation

variable (A : Type*) [TopologicalSpace A] [DiscreteTopology A] [Nontrivial A]

attribute [local instance] twoSidedShiftMetricSpace

/-- Over any nontrivial discrete alphabet `A`, `Dynamics.twoSidedShift A` is not positively
expansive with respect to `Dynamics.twoSidedShiftMetricSpace A` (even though it is two-sided
expansive with constant `1 / 2`). -/
theorem not_isPositivelyExpansive_twoSidedShift :
    ¬ IsPositivelyExpansive ⇑(twoSidedShift A) := by
  rw [isPositivelyExpansive_iff_isUniformPositivelyExpansive]
  exact not_isUniformPositivelyExpansive_twoSidedShift_of_eq_piTopology
    (twoSidedShiftMetricSpace A).toUniformSpace rfl

end DiscreteSeparation

/-- The identity map on `ℝ` is not positively expansive. -/
theorem not_isPositivelyExpansive_id_real : ¬ IsPositivelyExpansive (id : ℝ → ℝ) := by
  rintro ⟨c, hc, hexp⟩
  have h0c : (0 : ℝ) = c := hexp fun n ↦ by
    rw [Function.iterate_id, id_eq, id_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hc]
  linarith

/-- The identity homeomorphism `Homeomorph.refl ℝ` on `ℝ` is not two-sided expansive. -/
theorem not_isTwoSidedExpansive_refl_real : ¬ IsTwoSidedExpansive (Homeomorph.refl ℝ) := by
  rintro ⟨c, hc, hexp⟩
  have hrefl : Homeomorph.refl ℝ = (1 : ℝ ≃ₜ ℝ) := rfl
  have h0c : (0 : ℝ) = c := hexp fun n ↦ by
    rw [hrefl, one_zpow, Homeomorph.one_apply, Homeomorph.one_apply, Real.dist_eq, zero_sub,
      abs_neg, abs_of_pos hc]
  linarith

end SeparationAndNegativeWitnesses

end Dynamics
