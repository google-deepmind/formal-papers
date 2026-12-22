module

public import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
# Multipliers of Scalar Reproducing Kernel Hilbert Spaces

This module develops the general theory of pointwise multipliers of a complex scalar reproducing
kernel Hilbert space `H` over a set `X`, built on Mathlib's `RKHS ℂ H X ℂ` interface:

- the multiplier predicate `RKHS.IsMultiplier` and its unital `ℂ`-algebra closure;
- automatic boundedness of the multiplication operator `RKHS.multiplierOp` on a complete scalar
  RKHS via the sequential closed graph theorem (`ContinuousLinearMap.ofSeqClosedGraph`), together
  with its algebraic homomorphism identities;
- the reproducing-kernel adjoint eigenvalue identity
  `(multiplierOp H hf).adjoint (kerFun H w 1) = (starRingEnd ℂ (f w)) • kerFun H w 1` and the
  resulting pointwise and uniform norm bounds `‖f w‖ ≤ ‖multiplierOp H hf‖`.

## Main declarations

- `RKHS.IsMultiplier`, `RKHS.isMultiplier_def`, `RKHS.isMultiplier_iff`,
  `RKHS.isMultiplier_const`, `RKHS.isMultiplier_zero`, `RKHS.isMultiplier_one`,
  `RKHS.IsMultiplier.add`, `RKHS.IsMultiplier.sub`, `RKHS.IsMultiplier.neg`,
  `RKHS.IsMultiplier.smul`, `RKHS.IsMultiplier.mul`, `RKHS.IsMultiplier.pow`,
  `RKHS.IsMultiplier.mem_of_exists_one`.
- `RKHS.multiplierLinearMap`, `RKHS.multiplierLinearMap_apply_eval`, `RKHS.multiplierOp`,
  `RKHS.multiplierOp_apply_eval`, `RKHS.multiplierOp_congr`, `RKHS.multiplierOp_const`,
  `RKHS.multiplierOp_zero`, `RKHS.multiplierOp_one`, `RKHS.multiplierOp_add`,
  `RKHS.multiplierOp_sub`, `RKHS.multiplierOp_neg`, `RKHS.multiplierOp_smul`,
  `RKHS.multiplierOp_mul`, `RKHS.multiplierOp_pow`.
- `RKHS.kerFun_ne_zero_of_exists_ne_zero`, `RKHS.adjoint_multiplierOp_kerFun`,
  `RKHS.norm_le_opNorm_multiplierOp`, `RKHS.norm_le_opNorm_multiplierOp_of_exists_ne_zero`,
  `RKHS.bddAbove_range_norm_of_isMultiplier`, `RKHS.sSup_range_norm_le_opNorm_multiplierOp`.

## References

* Jingbo Xia, Congquan Yan, Danjun Zhao, Jingming Zhu, *Roots and Logarithms of Multipliers*,
  arXiv:2405.14401 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Topology

namespace RKHS

section Multiplier

variable {X : Type*} (H : Type*)
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [RKHS ℂ H X ℂ]

/-- A function `f : X → ℂ` is a pointwise multiplier of a complex scalar reproducing kernel
Hilbert space `H` over `X` if `x ↦ f x * h x` belongs to `H` for every `h : H`. -/
def IsMultiplier (f : X → ℂ) : Prop :=
  ∀ h : H, ∃ g : H, ∀ x : X, g x = f x * h x

lemma isMultiplier_def (f : X → ℂ) :
    IsMultiplier H f = ∀ h : H, ∃ g : H, ∀ x : X, g x = f x * h x := by rfl

lemma isMultiplier_iff (f : X → ℂ) :
    IsMultiplier H f ↔ ∀ h : H, ∃ g : H, ∀ x : X, g x = f x * h x := by exact Iff.rfl

/-- Every constant complex-valued function is a multiplier of `H`. -/
lemma isMultiplier_const (c : ℂ) : IsMultiplier H (fun _ : X ↦ c) := fun h ↦
  ⟨c • h, fun x ↦ by simp⟩

/-- The zero function is a multiplier of `H`. -/
lemma isMultiplier_zero : IsMultiplier H (0 : X → ℂ) := fun _ ↦ ⟨0, fun x ↦ by simp⟩

/-- The constant function `1` is a multiplier of `H`. -/
lemma isMultiplier_one : IsMultiplier H (1 : X → ℂ) := fun h ↦ ⟨h, fun x ↦ by simp⟩

variable {H}

/-- The pointwise sum of two multipliers of `H` is a multiplier of `H`. -/
lemma IsMultiplier.add {f g : X → ℂ} (hf : IsMultiplier H f) (hg : IsMultiplier H g) :
    IsMultiplier H (f + g) := fun h ↦
  let ⟨h₁, hh₁⟩ := hf h; let ⟨h₂, hh₂⟩ := hg h
  ⟨h₁ + h₂, fun x ↦ by simp [hh₁ x, hh₂ x, add_mul]⟩

/-- The pointwise difference of two multipliers of `H` is a multiplier of `H`. -/
lemma IsMultiplier.sub {f g : X → ℂ} (hf : IsMultiplier H f) (hg : IsMultiplier H g) :
    IsMultiplier H (f - g) := fun h ↦
  let ⟨h₁, hh₁⟩ := hf h; let ⟨h₂, hh₂⟩ := hg h
  ⟨h₁ - h₂, fun x ↦ by simp [hh₁ x, hh₂ x, sub_mul]⟩

/-- The pointwise negation of a multiplier of `H` is a multiplier of `H`. -/
lemma IsMultiplier.neg {f : X → ℂ} (hf : IsMultiplier H f) :
    IsMultiplier H (-f) := fun h ↦
  let ⟨h₁, hh₁⟩ := hf h; ⟨-h₁, fun x ↦ by simp [hh₁ x]⟩

/-- A complex scalar multiple of a multiplier of `H` is a multiplier of `H`. -/
lemma IsMultiplier.smul {f : X → ℂ} (hf : IsMultiplier H f) (c : ℂ) :
    IsMultiplier H (c • f) := fun h ↦
  let ⟨h₁, hh₁⟩ := hf h; ⟨c • h₁, fun x ↦ by simp [hh₁ x, mul_assoc]⟩

/-- The pointwise product of two multipliers of `H` is a multiplier of `H`. -/
lemma IsMultiplier.mul {f g : X → ℂ} (hf : IsMultiplier H f) (hg : IsMultiplier H g) :
    IsMultiplier H (f * g) := fun h ↦
  let ⟨h₁, hh₁⟩ := hg h; let ⟨h₂, hh₂⟩ := hf h₁
  ⟨h₂, fun x ↦ by simp [hh₂ x, hh₁ x, mul_assoc]⟩

/-- Every natural power of a multiplier of `H` is a multiplier of `H`. -/
lemma IsMultiplier.pow {f : X → ℂ} (hf : IsMultiplier H f) (n : ℕ) :
    IsMultiplier H (f ^ n) := by
  induction n with
  | zero => exact isMultiplier_one H
  | succ n ih => rw [pow_succ]; exact ih.mul hf

/-- If the constant function `1` belongs to `H`, then every multiplier of `H` belongs to `H`. -/
lemma IsMultiplier.mem_of_exists_one {f : X → ℂ} (hf : IsMultiplier H f)
    (hu : ∃ u : H, ∀ x : X, u x = 1) : ∃ F : H, ∀ x : X, F x = f x :=
  let ⟨u, hu⟩ := hu; let ⟨F, hF⟩ := hf u; ⟨F, fun x ↦ by simp [hF x, hu x]⟩

variable (H) in
/-- The `ℂ`-linear multiplication map `h ↦ f * h` associated to a multiplier `f` of `H`. -/
noncomputable def multiplierLinearMap {f : X → ℂ} (hf : IsMultiplier H f) : H →ₗ[ℂ] H where
  toFun h := (hf h).choose
  map_add' h₁ h₂ := by
    ext x
    calc
      (hf (h₁ + h₂)).choose x = f x * (h₁ + h₂) x := (hf (h₁ + h₂)).choose_spec x
      _ = f x * h₁ x + f x * h₂ x := by simp [mul_add]
      _ = ((hf h₁).choose + (hf h₂).choose) x := by
        simp [(hf h₁).choose_spec x, (hf h₂).choose_spec x]
  map_smul' c h := by
    ext x
    calc
      (hf (c • h)).choose x = f x * (c • h) x := (hf (c • h)).choose_spec x
      _ = c * (f x * h x) := by simp [mul_left_comm]
      _ = (c • (hf h).choose) x := by simp [(hf h).choose_spec x]

@[simp, grind =]
lemma multiplierLinearMap_apply_eval {f : X → ℂ} (hf : IsMultiplier H f) (h : H) (x : X) :
    (multiplierLinearMap H hf h) x = f x * h x :=
  (hf h).choose_spec x

end Multiplier

section MultiplierOp

variable {X : Type*} (H : Type*)
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The bounded linear multiplication operator `h ↦ f * h` on a complete scalar RKHS `H`,
obtained from `multiplierLinearMap` via the sequential closed graph theorem. -/
noncomputable def multiplierOp {f : X → ℂ} (hf : IsMultiplier H f) : H →L[ℂ] H :=
  ContinuousLinearMap.ofSeqClosedGraph (g := multiplierLinearMap H hf) fun u h g hu hgu ↦ by
    ext x
    have h1 : Tendsto (fun n ↦ f x * u n x) atTop (𝓝 (f x * h x)) :=
      tendsto_const_nhds.mul (((continuous_eval_const (H := H) x).tendsto h).comp hu)
    have h2 : Tendsto (fun n ↦ (multiplierLinearMap H hf (u n)) x) atTop (𝓝 (g x)) :=
      ((continuous_eval_const (H := H) x).tendsto g).comp hgu
    have h2' : Tendsto (fun n ↦ f x * u n x) atTop (𝓝 (g x)) := by
      simpa only [multiplierLinearMap_apply_eval] using h2
    rw [multiplierLinearMap_apply_eval]
    exact tendsto_nhds_unique h2' h1

variable {H}

lemma multiplierOp_toLinearMap {f : X → ℂ} (hf : IsMultiplier H f) :
    (multiplierOp H hf : H →ₗ[ℂ] H) = multiplierLinearMap H hf := by rfl

lemma multiplierOp_apply {f : X → ℂ} (hf : IsMultiplier H f) (h : H) :
    multiplierOp H hf h = multiplierLinearMap H hf h := by rfl

@[simp, grind =]
lemma multiplierOp_apply_eval {f : X → ℂ} (hf : IsMultiplier H f) (h : H) (x : X) :
    (multiplierOp H hf h) x = f x * h x :=
  multiplierLinearMap_apply_eval hf h x

/-- Pointwise equal multipliers induce the same bounded multiplication operator on `H`. -/
lemma multiplierOp_congr {f g : X → ℂ} (hf : IsMultiplier H f) (hg : IsMultiplier H g)
    (hfg : ∀ x : X, f x = g x) : multiplierOp H hf = multiplierOp H hg := by
  ext h x; simp [hfg x]

variable (H) in
/-- Multiplication by a constant `c` equals `c • 1` on `H`. -/
lemma multiplierOp_const (c : ℂ) :
    multiplierOp H (isMultiplier_const H c) = c • (1 : H →L[ℂ] H) := by
  ext h x; simp

variable (H) in
/-- Multiplication by `0` is the zero operator on `H`. -/
lemma multiplierOp_zero : multiplierOp H (isMultiplier_zero H) = 0 := by
  ext h x; simp

variable (H) in
/-- Multiplication by `1` is the identity operator on `H`. -/
lemma multiplierOp_one : multiplierOp H (isMultiplier_one H) = 1 := by
  ext h x; simp

/-- Multiplication by a sum of multipliers equals the sum of the multiplication operators. -/
lemma multiplierOp_add {f g : X → ℂ} (hf : IsMultiplier H f) (hg : IsMultiplier H g) :
    multiplierOp H (hf.add hg) = multiplierOp H hf + multiplierOp H hg := by
  ext h x; simp [add_mul]

/-- Multiplication by a difference of multipliers equals the difference of the operators. -/
lemma multiplierOp_sub {f g : X → ℂ} (hf : IsMultiplier H f) (hg : IsMultiplier H g) :
    multiplierOp H (hf.sub hg) = multiplierOp H hf - multiplierOp H hg := by
  ext h x; simp [sub_mul]

/-- Multiplication by a negated multiplier equals the negation of the multiplication operator. -/
lemma multiplierOp_neg {f : X → ℂ} (hf : IsMultiplier H f) :
    multiplierOp H hf.neg = -multiplierOp H hf := by
  ext h x; simp

/-- Multiplication by a scalar multiple of a multiplier scales the multiplication operator. -/
lemma multiplierOp_smul {f : X → ℂ} (hf : IsMultiplier H f) (c : ℂ) :
    multiplierOp H (hf.smul c) = c • multiplierOp H hf := by
  ext h x; simp [mul_assoc]

/-- Multiplication by a product of multipliers is the product (composition) of the operators. -/
lemma multiplierOp_mul {f g : X → ℂ} (hf : IsMultiplier H f) (hg : IsMultiplier H g) :
    multiplierOp H (hf.mul hg) = multiplierOp H hf * multiplierOp H hg := by
  ext h x; simp [mul_assoc]

/-- Multiplication by the `n`-th power of a multiplier equals the `n`-th power of the operator. -/
lemma multiplierOp_pow {f : X → ℂ} (hf : IsMultiplier H f) (n : ℕ) :
    multiplierOp H (hf.pow n) = (multiplierOp H hf) ^ n := by
  induction n with
  | zero =>
    rw [multiplierOp_congr (hf.pow 0) (isMultiplier_one H) fun _ ↦ rfl, multiplierOp_one, pow_zero]
  | succ n ih =>
    rw [multiplierOp_congr (hf.pow (n + 1)) ((hf.pow n).mul hf) fun x ↦ by simp [pow_succ],
      multiplierOp_mul (hf.pow n) hf, ih, pow_succ]

/-- If some function in `H` does not vanish at `w`, then the reproducing kernel vector
`kerFun H w 1` is nonzero. -/
theorem kerFun_ne_zero_of_exists_ne_zero {w : X} (hw : ∃ h : H, h w ≠ 0) :
    kerFun H w 1 ≠ 0 := by
  obtain ⟨h, hh⟩ := hw
  intro hk
  have hinner : ⟪kerFun H w 1, h⟫_ℂ = h w := by simp
  rw [hk, inner_zero_left] at hinner
  exact hh hinner.symm

/-- Reproducing-kernel adjoint eigenvalue identity: for every multiplier `f` of `H` and every
point `w : X`, the reproducing kernel vector `kerFun H w 1` is an eigenvector of
`(multiplierOp H hf).adjoint` with eigenvalue `starRingEnd ℂ (f w)`. -/
theorem adjoint_multiplierOp_kerFun {f : X → ℂ} (hf : IsMultiplier H f) (w : X) :
    (multiplierOp H hf).adjoint (kerFun H w 1) = (starRingEnd ℂ (f w)) • kerFun H w 1 := by
  refine ext_inner_right ℂ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, kerFun_inner, kerFun_inner,
    multiplierOp_apply_eval]
  simp

/-- If the reproducing kernel vector `kerFun H w 1` is nonzero, then `‖f w‖` is bounded above by
the operator norm of `multiplierOp H hf`. -/
theorem norm_le_opNorm_multiplierOp {f : X → ℂ} (hf : IsMultiplier H f) {w : X}
    (hw : kerFun H w 1 ≠ 0) :
    ‖f w‖ ≤ ‖multiplierOp H hf‖ := by
  have hkpos : 0 < ‖kerFun H w 1‖ := norm_pos_iff.mpr hw
  refine le_of_mul_le_mul_right ?_ hkpos
  calc
    ‖f w‖ * ‖kerFun H w 1‖ = ‖starRingEnd ℂ (f w)‖ * ‖kerFun H w 1‖ := by simp
    _ = ‖(starRingEnd ℂ (f w)) • kerFun H w 1‖ := (norm_smul _ _).symm
    _ = ‖(multiplierOp H hf).adjoint (kerFun H w 1)‖ := by rw [adjoint_multiplierOp_kerFun]
    _ ≤ ‖(multiplierOp H hf).adjoint‖ * ‖kerFun H w 1‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖multiplierOp H hf‖ * ‖kerFun H w 1‖ := by simp

/-- If some function in `H` does not vanish at `w`, then `‖f w‖ ≤ ‖multiplierOp H hf‖`. -/
theorem norm_le_opNorm_multiplierOp_of_exists_ne_zero {f : X → ℂ} (hf : IsMultiplier H f)
    {w : X} (hw : ∃ h : H, h w ≠ 0) :
    ‖f w‖ ≤ ‖multiplierOp H hf‖ :=
  norm_le_opNorm_multiplierOp hf (kerFun_ne_zero_of_exists_ne_zero hw)

/-- If at every point of `X` some element of `H` does not vanish, then every multiplier `f` of `H`
is bounded on `X` with `‖f w‖ ≤ ‖multiplierOp H hf‖` for all `w : X`. -/
theorem bddAbove_range_norm_of_isMultiplier {f : X → ℂ} (hf : IsMultiplier H f)
    (hH : ∀ w : X, ∃ h : H, h w ≠ 0) :
    BddAbove (Set.range (fun w ↦ ‖f w‖)) ∧ ∀ w : X, ‖f w‖ ≤ ‖multiplierOp H hf‖ := by
  have hle : ∀ w : X, ‖f w‖ ≤ ‖multiplierOp H hf‖ :=
    fun w ↦ norm_le_opNorm_multiplierOp_of_exists_ne_zero hf (hH w)
  refine ⟨⟨‖multiplierOp H hf‖, ?_⟩, hle⟩
  rintro _ ⟨w, rfl⟩
  exact hle w

/-- If `X` is nonempty and at every point of `X` some element of `H` does not vanish, then the
supremum norm of a multiplier `f` is bounded above by `‖multiplierOp H hf‖`. -/
theorem sSup_range_norm_le_opNorm_multiplierOp [Nonempty X] {f : X → ℂ} (hf : IsMultiplier H f)
    (hH : ∀ w : X, ∃ h : H, h w ≠ 0) :
    sSup (Set.range (fun w ↦ ‖f w‖)) ≤ ‖multiplierOp H hf‖ := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨w, rfl⟩
  exact norm_le_opNorm_multiplierOp_of_exists_ne_zero hf (hH w)

end MultiplierOp

end RKHS
