module

public import Mathlib.Analysis.Complex.Circle

/-!
# Circle-Homogeneous Additive Mappings on Complex Vector Spaces

Algebraic complex-linearity theory for **circle-homogeneous** mappings between arbitrary complex
vector spaces (with no norm, metric, or topological assumptions), following C. Park (2005). A
mapping `f : X → Y` between types carrying `ℂ`-scalar actions is circle-homogeneous
(`Complex.IsCircleHomogeneous f`) if `f (μ • x) = μ • f x` for every `x : X` and every scalar
`μ : ℂ` on the unit circle `‖μ‖ = 1`.

When `X` and `Y` are complex vector spaces and `f : X → Y` is both additive and circle-homogeneous:
1. every real scalar `r ∈ [-1, 1]` decomposes as `(μ₊ + μ₋) / 2` with
   `μ± = r ± I * √(1 - r ^ 2)` of unit modulus, yielding `f (r • x) = r • f x`;
2. Archimedean integer scaling upgrades homogeneity from `[-1, 1]` to all of `ℝ`;
3. writing `z = z.re + I * z.im` and applying circle-homogeneity at `I` gives full `ℂ`-linearity
   `f (z • x) = z • f x`.

Consequently, `f` is `ℂ`-linear if and only if `f (μ • x + y) = μ • f x + f y` for all `x, y : X`
and all `μ : ℂ` with `‖μ‖ = 1`. We package this criterion into bundled `LinearMap` constructors and
prove sharpness of both hypotheses via complex conjugation `starRingEnd ℂ` (additive and
`ℝ`-homogeneous, yet not circle-homogeneous) and the rational homogeneous map
`(z₁, z₂) ↦ z₂ ^ 2 / z₁` on `ℂ × ℂ` (`ℂ`-homogeneous, yet non-additive).

## Main declarations

- `Complex.IsCircleHomogeneous`, `Complex.isCircleHomogeneous_def`,
  `Complex.isCircleHomogeneous_iff`, `Complex.isCircleHomogeneous_iff_circle`,
  `Complex.isCircleHomogeneous_congr`, `Complex.IsCircleHomogeneous.comp`:
  definition and equivalence/composition API for circle-homogeneous mappings.
- `LinearMap.isCircleHomogeneous`, `IsLinearMap.isCircleHomogeneous`:
  every `ℂ`-linear map is circle-homogeneous.
- `Complex.IsCircleHomogeneous.map_real_smul`, `Complex.IsCircleHomogeneous.map_smul`,
  `Complex.IsCircleHomogeneous.isLinearMap`,
  `Complex.forall_norm_eq_one_map_smul_add_iff_isLinearMap`:
  Park's circle-homogeneity criterion for `ℂ`-linearity on general complex vector spaces.
- `LinearMap.ofAddCircle`, `AddMonoidHom.toComplexLinearOfCircle`, `LinearMap.ofCircleAdd`:
  bundled `X →ₗ[ℂ] Y` constructors from additivity and circle-homogeneity.
- `Complex.map_real_smul_conj`, `Complex.not_isCircleHomogeneous_conj`,
  `Complex.not_isLinearMap_conj`, `Complex.circleHomogeneousNonAdditive`,
  `Complex.map_smul_circleHomogeneousNonAdditive`,
  `Complex.isCircleHomogeneous_circleHomogeneousNonAdditive`,
  `Complex.not_additive_circleHomogeneousNonAdditive`,
  `Complex.not_isLinearMap_circleHomogeneousNonAdditive`:
  sharpness counterexamples separating additivity and circle-homogeneity.

## References

* Sajjad Khan, Choonkil Park, *Hyers-Ulam stability of homomorphisms and *-homomorphisms on
  Hilbert C*-modules*, arXiv:2503.18209 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

section SMul

variable {X Y : Type*} [SMul ℂ X] [SMul ℂ Y]

/-- A mapping `f : X → Y` between types equipped with `ℂ`-scalar actions is
**circle-homogeneous** if `f (μ • x) = μ • f x` for every `x : X` and every complex scalar
`μ : ℂ` of unit modulus (`‖μ‖ = 1`). -/
def IsCircleHomogeneous (f : X → Y) : Prop :=
  ∀ (x : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x) = μ • f x

/-- Definitional equality for `Complex.IsCircleHomogeneous`. -/
theorem isCircleHomogeneous_def (f : X → Y) :
    IsCircleHomogeneous f = ∀ (x : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x) = μ • f x :=
  rfl

/-- Characterization of `Complex.IsCircleHomogeneous` by homogeneity over scalars `μ : ℂ` with
`‖μ‖ = 1`. -/
@[simp, grind =]
theorem isCircleHomogeneous_iff {f : X → Y} :
    IsCircleHomogeneous f ↔ ∀ (x : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x) = μ • f x :=
  Iff.rfl

/-- Equivalence between `Complex.IsCircleHomogeneous` and homogeneity over the bundled unit circle
`Circle`. -/
theorem isCircleHomogeneous_iff_circle {f : X → Y} :
    IsCircleHomogeneous f ↔ ∀ (x : X) (μ : Circle), f ((μ : ℂ) • x) = (μ : ℂ) • f x := by
  constructor
  · intro hf x μ
    exact hf x (μ : ℂ) (Circle.norm_coe μ)
  · intro hf x μ hμ
    exact hf x ⟨μ, mem_sphere_zero_iff_norm.mpr hμ⟩

/-- Pointwise congruence for `Complex.IsCircleHomogeneous`. -/
theorem isCircleHomogeneous_congr {f g : X → Y} (h : ∀ x, f x = g x) :
    IsCircleHomogeneous f ↔ IsCircleHomogeneous g := by
  simp only [isCircleHomogeneous_iff, h]

/-- Composition of circle-homogeneous mappings is circle-homogeneous. -/
theorem IsCircleHomogeneous.comp {Z : Type*} [SMul ℂ Z] {g : Y → Z} {f : X → Y}
    (hg : IsCircleHomogeneous g) (hf : IsCircleHomogeneous f) :
    IsCircleHomogeneous (g ∘ f) := by
  intro x μ hμ
  simp only [Function.comp_apply, hf x μ hμ, hg (f x) μ hμ]

end SMul

end Complex

/-- Every mapping `f : X → Y` satisfying `IsLinearMap ℂ f` is circle-homogeneous. -/
theorem IsLinearMap.isCircleHomogeneous {X Y : Type*} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] {f : X → Y} (hf : IsLinearMap ℂ f) :
    Complex.IsCircleHomogeneous f :=
  fun x μ _ ↦ hf.map_smul μ x

namespace LinearMap

/-- Every `ℂ`-linear map `L : X →ₗ[ℂ] Y` is circle-homogeneous. -/
theorem isCircleHomogeneous {X Y : Type*} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] (L : X →ₗ[ℂ] Y) :
    Complex.IsCircleHomogeneous L :=
  fun x μ _ ↦ L.map_smul μ x

end LinearMap

namespace Complex

section ParkCriterion

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

private lemma isCircleHomogeneous_map_real_smul_of_abs_le_one {f : X → Y}
    (hf_circ : IsCircleHomogeneous f) (hf_add : ∀ x y : X, f (x + y) = f x + f y)
    {r : ℝ} (hr : |r| ≤ 1) (x : X) :
    f (r • x) = r • f x := by
  have h_sub_nonneg : 0 ≤ 1 - r ^ 2 := by
    nlinarith [abs_le.mp hr]
  set s : ℝ := √(1 - r ^ 2)
  have hs_sq : s * s = 1 - r ^ 2 := Real.mul_self_sqrt h_sub_nonneg
  let μ₁ : ℂ := ⟨r, s⟩
  let μ₂ : ℂ := ⟨r, -s⟩
  have hμ₁_norm : ‖μ₁‖ = 1 := by
    rw [norm_def, normSq_mk]
    have h1 : r * r + s * s = 1 := by linear_combination hs_sq
    rw [h1, Real.sqrt_one]
  have hμ₂_norm : ‖μ₂‖ = 1 := by
    rw [norm_def, normSq_mk]
    have h1 : r * r + -s * -s = 1 := by linear_combination hs_sq
    rw [h1, Real.sqrt_one]
  have hμ_sum : μ₁ + μ₂ = ((2 * r : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [add_re, ofReal_re, μ₁, μ₂]
      ring
    · simp [μ₁, μ₂]
  have h_lhs : f ((μ₁ + μ₂) • x) = (2 : ℝ) • f (r • x) := by
    have h2x : (μ₁ + μ₂) • x = r • x + r • x := by
      rw [hμ_sum, coe_smul, two_mul, add_smul]
    rw [h2x, hf_add, two_smul]
  have h_rhs : f ((μ₁ + μ₂) • x) = (2 : ℝ) • (r • f x) := by
    rw [add_smul, hf_add, hf_circ x μ₁ hμ₁_norm, hf_circ x μ₂ hμ₂_norm, ← add_smul,
      hμ_sum, coe_smul, mul_smul]
  have h_two : (2 : ℝ) • f (r • x) = (2 : ℝ) • (r • f x) := h_lhs.symm.trans h_rhs
  have h_half := congrArg ((2⁻¹ : ℝ) • ·) h_two
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using h_half

/-- **Park's circle-homogeneity lemma (real scalars)**: any additive circle-homogeneous mapping
`f : X → Y` between complex vector spaces commutes with real scalar multiplication. -/
theorem IsCircleHomogeneous.map_real_smul {f : X → Y} (hf_circ : IsCircleHomogeneous f)
    (hf_add : ∀ x y : X, f (x + y) = f x + f y) (r : ℝ) (x : X) :
    f (r • x) = r • f x := by
  let F : X →+ Y := AddMonoidHom.mk' f hf_add
  obtain ⟨N, hN⟩ := exists_nat_gt |r|
  have hN_pos : (0 : ℝ) < N := (abs_nonneg r).trans_lt hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hrN : |r / (N : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hN_pos, div_le_one hN_pos]
    exact hN.le
  have h_scaled : (N : ℝ) • ((r / (N : ℝ)) • x) = r • x := by
    rw [smul_smul, mul_div_cancel₀ r hN_ne]
  calc
    f (r • x) = F ((N : ℝ) • ((r / (N : ℝ)) • x)) := by rw [h_scaled]; rfl
    _ = F (N • ((r / (N : ℝ)) • x)) := by rw [Nat.cast_smul_eq_nsmul]
    _ = N • F ((r / (N : ℝ)) • x) := map_nsmul F N _
    _ = (N : ℝ) • f ((r / (N : ℝ)) • x) := by rw [Nat.cast_smul_eq_nsmul]; rfl
    _ = (N : ℝ) • ((r / (N : ℝ)) • f x) := by
        rw [isCircleHomogeneous_map_real_smul_of_abs_le_one hf_circ hf_add hrN x]
    _ = r • f x := by rw [smul_smul, mul_div_cancel₀ r hN_ne]

/-- **Park's circle-homogeneity lemma (complex scalars)**: any additive circle-homogeneous mapping
`f : X → Y` between complex vector spaces commutes with `ℂ`-scalar multiplication. -/
theorem IsCircleHomogeneous.map_smul {f : X → Y} (hf_circ : IsCircleHomogeneous f)
    (hf_add : ∀ x y : X, f (x + y) = f x + f y) (z : ℂ) (x : X) :
    f (z • x) = z • f x := by
  have hz : z = (z.re : ℂ) + I * (z.im : ℂ) := by
    linear_combination (re_add_im z).symm
  have hzx : z • x = z.re • x + I • (z.im • x) := by
    conv_lhs => rw [hz]
    rw [add_smul, mul_smul, coe_smul, coe_smul]
  rw [hzx, hf_add, hf_circ.map_real_smul hf_add z.re x,
    hf_circ (z.im • x) I norm_I, hf_circ.map_real_smul hf_add z.im x]
  conv_rhs => rw [hz]
  rw [add_smul, mul_smul, coe_smul, coe_smul]

/-- **Park's circle-homogeneity criterion**: any additive circle-homogeneous mapping `f : X → Y`
between complex vector spaces (with no topological assumptions) is `ℂ`-linear. -/
theorem IsCircleHomogeneous.isLinearMap {f : X → Y} (hf_circ : IsCircleHomogeneous f)
    (hf_add : ∀ x y : X, f (x + y) = f x + f y) :
    IsLinearMap ℂ f :=
  ⟨hf_add, hf_circ.map_smul hf_add⟩

/-- Combined functional-equation characterization of `ℂ`-linearity: a mapping `f : X → Y` between
complex vector spaces satisfies `f (μ • x + y) = μ • f x + f y` for all `x, y : X` and all `μ : ℂ`
with `‖μ‖ = 1` if and only if `f` is `ℂ`-linear. -/
theorem forall_norm_eq_one_map_smul_add_iff_isLinearMap {f : X → Y} :
    (∀ (x y : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x + y) = μ • f x + f y) ↔ IsLinearMap ℂ f := by
  constructor
  · intro hf
    have hf_add : ∀ x y : X, f (x + y) = f x + f y := by
      intro x y
      simpa only [one_smul] using hf x y 1 norm_one
    have hf0 : f 0 = 0 := (AddMonoidHom.mk' f hf_add).map_zero
    have hf_circ : IsCircleHomogeneous f := by
      intro x μ hμ
      simpa only [add_zero, hf0] using hf x 0 μ hμ
    exact hf_circ.isLinearMap hf_add
  · intro hL x y μ _
    rw [hL.map_add, hL.map_smul]

end ParkCriterion

end Complex

namespace LinearMap

section Bundled

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Construct a `ℂ`-linear map `X →ₗ[ℂ] Y` from an additive mapping `f : X → Y` that commutes with
scalar multiplication by every complex number of norm `1`. -/
def ofAddCircle (f : X → Y) (hf_add : ∀ x y : X, f (x + y) = f x + f y)
    (hf_circ : ∀ (x : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x) = μ • f x) : X →ₗ[ℂ] Y where
  toFun := f
  map_add' := hf_add
  map_smul' z x := by
    rw [RingHom.id_apply]
    exact (Complex.isCircleHomogeneous_iff.mpr hf_circ).map_smul hf_add z x

/-- Definitional equality for `LinearMap.ofAddCircle`. -/
theorem ofAddCircle_def (f : X → Y) (hf_add : ∀ x y : X, f (x + y) = f x + f y)
    (hf_circ : ∀ (x : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x) = μ • f x) :
    ofAddCircle f hf_add hf_circ =
      { toFun := f
        map_add' := hf_add
        map_smul' := fun z x ↦ by
          rw [RingHom.id_apply]
          exact (Complex.isCircleHomogeneous_iff.mpr hf_circ).map_smul hf_add z x } :=
  rfl

/-- Applying `LinearMap.ofAddCircle` evaluates the underlying function `f`. -/
@[simp, grind =]
theorem ofAddCircle_apply (f : X → Y) (hf_add : ∀ x y : X, f (x + y) = f x + f y)
    (hf_circ : ∀ (x : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x) = μ • f x) (x : X) :
    ofAddCircle f hf_add hf_circ x = f x :=
  rfl

/-- Coercing `LinearMap.ofAddCircle` to a function recovers `f`. -/
@[simp]
theorem coe_ofAddCircle (f : X → Y) (hf_add : ∀ x y : X, f (x + y) = f x + f y)
    (hf_circ : ∀ (x : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x) = μ • f x) :
    ⇑(ofAddCircle f hf_add hf_circ) = f :=
  rfl

/-- Construct a `ℂ`-linear map `X →ₗ[ℂ] Y` from the combined circle-linear functional equation
`f (μ • x + y) = μ • f x + f y` for all `x, y : X` and all `μ : ℂ` with `‖μ‖ = 1`. -/
def ofCircleAdd (f : X → Y)
    (hf : ∀ (x y : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x + y) = μ • f x + f y) : X →ₗ[ℂ] Y where
  toFun := f
  map_add' := (Complex.forall_norm_eq_one_map_smul_add_iff_isLinearMap.mp hf).map_add
  map_smul' z x := by
    rw [RingHom.id_apply]
    exact (Complex.forall_norm_eq_one_map_smul_add_iff_isLinearMap.mp hf).map_smul z x

/-- Definitional equality for `LinearMap.ofCircleAdd`. -/
theorem ofCircleAdd_def (f : X → Y)
    (hf : ∀ (x y : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x + y) = μ • f x + f y) :
    ofCircleAdd f hf =
      { toFun := f
        map_add' := (Complex.forall_norm_eq_one_map_smul_add_iff_isLinearMap.mp hf).map_add
        map_smul' := fun z x ↦ by
          rw [RingHom.id_apply]
          exact (Complex.forall_norm_eq_one_map_smul_add_iff_isLinearMap.mp hf).map_smul z x } :=
  rfl

/-- Applying `LinearMap.ofCircleAdd` evaluates the underlying function `f`. -/
@[simp, grind =]
theorem ofCircleAdd_apply (f : X → Y)
    (hf : ∀ (x y : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x + y) = μ • f x + f y) (x : X) :
    ofCircleAdd f hf x = f x :=
  rfl

/-- Coercing `LinearMap.ofCircleAdd` to a function recovers `f`. -/
@[simp]
theorem coe_ofCircleAdd (f : X → Y)
    (hf : ∀ (x y : X) (μ : ℂ), ‖μ‖ = 1 → f (μ • x + y) = μ • f x + f y) :
    ⇑(ofCircleAdd f hf) = f :=
  rfl

end Bundled

end LinearMap

namespace AddMonoidHom

section Bundled

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- Reinterpret an additive group homomorphism `f : X →+ Y` between complex vector spaces that is
circle-homogeneous as a `ℂ`-linear map `X →ₗ[ℂ] Y`. -/
def toComplexLinearOfCircle (f : X →+ Y) (hf_circ : Complex.IsCircleHomogeneous f) :
    X →ₗ[ℂ] Y :=
  LinearMap.ofAddCircle f f.map_add hf_circ

/-- Definitional equality for `AddMonoidHom.toComplexLinearOfCircle`. -/
theorem toComplexLinearOfCircle_def (f : X →+ Y) (hf_circ : Complex.IsCircleHomogeneous f) :
    f.toComplexLinearOfCircle hf_circ = LinearMap.ofAddCircle f f.map_add hf_circ :=
  rfl

/-- Applying `AddMonoidHom.toComplexLinearOfCircle` evaluates the additive homomorphism `f`. -/
@[simp, grind =]
theorem toComplexLinearOfCircle_apply (f : X →+ Y) (hf_circ : Complex.IsCircleHomogeneous f)
    (x : X) :
    f.toComplexLinearOfCircle hf_circ x = f x :=
  rfl

/-- Coercing `AddMonoidHom.toComplexLinearOfCircle` to a function recovers `⇑f`. -/
@[simp]
theorem coe_toComplexLinearOfCircle (f : X →+ Y) (hf_circ : Complex.IsCircleHomogeneous f) :
    ⇑(f.toComplexLinearOfCircle hf_circ) = f :=
  rfl

end Bundled

end AddMonoidHom

namespace Complex

section Sharpness

/-- Complex conjugation `starRingEnd ℂ` commutes with real scalar multiplication. -/
theorem map_real_smul_conj (r : ℝ) (z : ℂ) :
    (starRingEnd ℂ) (r • z) = r • (starRingEnd ℂ) z := by
  simp only [real_smul, map_mul, conj_ofReal]

/-- Complex conjugation `starRingEnd ℂ` is not circle-homogeneous (failing at `μ = I`), showing
that additivity and `ℝ`-linearity do not suffice for `Complex.IsCircleHomogeneous`. -/
theorem not_isCircleHomogeneous_conj : ¬ IsCircleHomogeneous (starRingEnd ℂ) := by
  intro h
  have hI := h 1 I norm_I
  simp only [smul_eq_mul, mul_one, map_one, conj_I] at hI
  have him := congrArg im hI
  simp only [neg_im, I_im] at him
  linarith

/-- Complex conjugation `starRingEnd ℂ` is not a `ℂ`-linear map. -/
theorem not_isLinearMap_conj : ¬ IsLinearMap ℂ (starRingEnd ℂ) :=
  fun h ↦ not_isCircleHomogeneous_conj h.isCircleHomogeneous

/-- Standard homogeneous degree-`1` non-additive mapping `(z₁, z₂) ↦ z₂ ^ 2 / z₁` (and `0` along
`z₁ = 0`) on `ℂ × ℂ`, witnessing that full `ℂ`-homogeneity (and hence circle-homogeneity) does not
imply additivity. -/
noncomputable def circleHomogeneousNonAdditive (p : ℂ × ℂ) : ℂ :=
  if p.1 = 0 then 0 else p.2 ^ 2 / p.1

/-- Definitional equality for `Complex.circleHomogeneousNonAdditive`. -/
theorem circleHomogeneousNonAdditive_def (p : ℂ × ℂ) :
    circleHomogeneousNonAdditive p = if p.1 = 0 then 0 else p.2 ^ 2 / p.1 :=
  rfl

/-- `Complex.circleHomogeneousNonAdditive` vanishes whenever the first coordinate is `0`. -/
@[simp, grind =]
theorem circleHomogeneousNonAdditive_zero_fst (z : ℂ) :
    circleHomogeneousNonAdditive (0, z) = 0 := by
  simp [circleHomogeneousNonAdditive]

/-- Evaluation of `Complex.circleHomogeneousNonAdditive` when the first coordinate is nonzero. -/
@[simp, grind =]
theorem circleHomogeneousNonAdditive_of_ne_zero {z₁ : ℂ} (hz₁ : z₁ ≠ 0) (z₂ : ℂ) :
    circleHomogeneousNonAdditive (z₁, z₂) = z₂ ^ 2 / z₁ := by
  simp [circleHomogeneousNonAdditive, hz₁]

/-- `Complex.circleHomogeneousNonAdditive` is homogeneous of degree `1` with respect to all complex
scalars `c : ℂ`. -/
@[simp, grind =]
theorem map_smul_circleHomogeneousNonAdditive (c : ℂ) (p : ℂ × ℂ) :
    circleHomogeneousNonAdditive (c • p) = c • circleHomogeneousNonAdditive p := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [circleHomogeneousNonAdditive]
  · rcases eq_or_ne p.1 0 with hp1 | hp1
    · simp [circleHomogeneousNonAdditive, hp1]
    · have hcp1 : c * p.1 ≠ 0 := mul_ne_zero hc hp1
      simp only [circleHomogeneousNonAdditive, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hcp1, hp1, ↓reduceIte]
      field_simp [hc, hp1]

/-- `Complex.circleHomogeneousNonAdditive` is circle-homogeneous on `ℂ × ℂ`. -/
theorem isCircleHomogeneous_circleHomogeneousNonAdditive :
    IsCircleHomogeneous circleHomogeneousNonAdditive :=
  fun p μ _ ↦ map_smul_circleHomogeneousNonAdditive μ p

/-- `Complex.circleHomogeneousNonAdditive` fails to be additive on `ℂ × ℂ`, showing that
circle-homogeneity alone does not imply additivity. -/
theorem not_additive_circleHomogeneousNonAdditive :
    ¬ ∀ p q : ℂ × ℂ,
      circleHomogeneousNonAdditive (p + q) =
        circleHomogeneousNonAdditive p + circleHomogeneousNonAdditive q := by
  intro h
  have h10 := h (1, 0) (0, 1)
  have h_eval :
      circleHomogeneousNonAdditive ((1, 0) + (0, 1)) = 1 ∧
        circleHomogeneousNonAdditive (1, 0) = 0 ∧
        circleHomogeneousNonAdditive (0, 1) = 0 := by
    refine ⟨?_, ?_, circleHomogeneousNonAdditive_zero_fst 1⟩
    · change circleHomogeneousNonAdditive (1 + 0, 0 + 1) = 1
      simp only [add_zero, zero_add, circleHomogeneousNonAdditive_of_ne_zero one_ne_zero,
        one_pow, div_one]
    · simp only [circleHomogeneousNonAdditive_of_ne_zero one_ne_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  rw [h_eval.1, h_eval.2.1, h_eval.2.2, add_zero] at h10
  exact one_ne_zero h10

/-- `Complex.circleHomogeneousNonAdditive` is not a `ℂ`-linear map. -/
theorem not_isLinearMap_circleHomogeneousNonAdditive :
    ¬ IsLinearMap ℂ circleHomogeneousNonAdditive :=
  fun h ↦ not_additive_circleHomogeneousNonAdditive h.map_add

end Sharpness

end Complex
