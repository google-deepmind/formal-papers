module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Subadditive

/-!
# Quasimorphisms, Defect Seminorms, and Homogenization

Real-valued quasimorphisms on groups, defect seminorms, asymptotic homogenization via Fekete's
lemma, sharp defect bounds, and the canonical bounded/homogeneous direct-sum splitting.

## Main declarations

- `Group.IsQuasimorphismWith`, `Group.IsQuasimorphism`, `Group.quasimorphismDefect`,
  `Group.IsPowerHomogeneous`, `Group.IsHomogeneousQuasimorphism`, `Group.quasimorphismSubmodule`,
  `Group.homogeneousQuasimorphismSubmodule`, `Group.homogenizeQuasimorphism`,
  `Group.homogenizeLinearMap`, `Group.quasimorphismDirectSumEquiv`,
  `Group.quasimorphismDefect_homogenizeQuasimorphism_le`.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal lp Topology commutatorElement

namespace Group

section Basic

variable {G H : Type*} [Group G] [Group H]

/-- A function `f : G → ℝ` is a `D`-quasimorphism if `0 ≤ D` and `|f (g * h) - f g - f h| ≤ D` for
all `g, h : G`. -/
def IsQuasimorphismWith (D : ℝ) (f : G → ℝ) : Prop := 0 ≤ D ∧ ∀ g h : G, |f (g * h) - f g - f h| ≤ D

/-- Definitional unfolding of `IsQuasimorphismWith`. -/
theorem isQuasimorphismWith_def (D : ℝ) (f : G → ℝ) :
    IsQuasimorphismWith D f = (0 ≤ D ∧ ∀ g h : G, |f (g * h) - f g - f h| ≤ D) := rfl

/-- Characterization of `IsQuasimorphismWith D f` by nonnegativity of `D` and the uniform
coboundary defect bound. -/
@[simp, grind =] theorem isQuasimorphismWith_iff {D : ℝ} {f : G → ℝ} :
    IsQuasimorphismWith D f ↔ 0 ≤ D ∧ ∀ g h : G, |f (g * h) - f g - f h| ≤ D := Iff.rfl

/-- A function `f : G → ℝ` is a quasimorphism if it is a `D`-quasimorphism for some `D : ℝ`. -/
def IsQuasimorphism (f : G → ℝ) : Prop := ∃ D : ℝ, IsQuasimorphismWith D f

/-- Definitional unfolding of `IsQuasimorphism`. -/
theorem isQuasimorphism_def (f : G → ℝ) : IsQuasimorphism f = ∃ D : ℝ, IsQuasimorphismWith D f :=
  rfl

/-- Characterization of `IsQuasimorphism f` by the existence of a uniform nonnegative defect
bound. -/
@[simp, grind =] theorem isQuasimorphism_iff {f : G → ℝ} :
    IsQuasimorphism f ↔ ∃ D : ℝ, 0 ≤ D ∧ ∀ g h : G, |f (g * h) - f g - f h| ≤ D := Iff.rfl

/-- Every `D`-quasimorphism is a quasimorphism. -/
theorem IsQuasimorphismWith.isQuasimorphism {D : ℝ} {f : G → ℝ} (hf : IsQuasimorphismWith D f) :
    IsQuasimorphism f := ⟨D, hf⟩

/-- Monotonicity of `IsQuasimorphismWith` in the defect bound `D₁ ≤ D₂`. -/
theorem IsQuasimorphismWith.mono {D₁ D₂ : ℝ} {f : G → ℝ} (hf : IsQuasimorphismWith D₁ f)
    (hD : D₁ ≤ D₂) : IsQuasimorphismWith D₂ f :=
  ⟨hf.1.trans hD, fun g h ↦ (hf.2 g h).trans hD⟩

/-- The defect `def(f)` of `f : G → ℝ`, equal to `sup_{(g, h)} |f (g * h) - f g - f h|` when `f` is
a quasimorphism and `0` otherwise. -/
noncomputable def quasimorphismDefect (f : G → ℝ) : ℝ := by
  classical exact
    if IsQuasimorphism f then sSup (Set.range fun p : G × G ↦ |f (p.1 * p.2) - f p.1 - f p.2|)
    else 0

/-- Definitional unfolding of `quasimorphismDefect`. -/
theorem quasimorphismDefect_def (f : G → ℝ) :
    quasimorphismDefect f = by
      classical exact
        if IsQuasimorphism f then sSup (Set.range fun p : G × G ↦ |f (p.1 * p.2) - f p.1 - f p.2|)
        else 0 := rfl

/-- Outside `QM(G)`, `quasimorphismDefect f` evaluates to `0`. -/
theorem quasimorphismDefect_eq_zero_of_not_isQuasimorphism {f : G → ℝ} (hf : ¬IsQuasimorphism f) :
    quasimorphismDefect f = 0 := by
  classical rw [quasimorphismDefect_def, ite_eq_right_iff.mpr fun h ↦ (hf h).elim]

/-- Every quasimorphism `f` satisfies `|f (g * h) - f g - f h| ≤ quasimorphismDefect f`. -/
theorem IsQuasimorphism.abs_map_mul_sub_le {f : G → ℝ} (hf : IsQuasimorphism f) (g h : G) :
    |f (g * h) - f g - f h| ≤ quasimorphismDefect f := by
  classical rw [quasimorphismDefect_def, ite_eq_left_iff.mpr fun h' ↦ (h' hf).elim]
  obtain ⟨D, _, hD⟩ := hf
  exact le_csSup ⟨D, by rintro _ ⟨⟨x, y⟩, rfl⟩; exact hD x y⟩ ⟨(g, h), rfl⟩

/-- `quasimorphismDefect f` is nonnegative for every `f : G → ℝ`. -/
theorem quasimorphismDefect_nonneg (f : G → ℝ) : 0 ≤ quasimorphismDefect f := by
  by_cases hf : IsQuasimorphism f
  · exact (abs_nonneg _).trans (hf.abs_map_mul_sub_le 1 1)
  · rw [quasimorphismDefect_eq_zero_of_not_isQuasimorphism hf]

/-- Every quasimorphism `f` is a `(quasimorphismDefect f)`-quasimorphism. -/
theorem IsQuasimorphism.isQuasimorphismWith_quasimorphismDefect {f : G → ℝ}
    (hf : IsQuasimorphism f) : IsQuasimorphismWith (quasimorphismDefect f) f :=
  ⟨quasimorphismDefect_nonneg f, hf.abs_map_mul_sub_le⟩

/-- Least-upper-bound characterization of `quasimorphismDefect f` for `0 ≤ D`. -/
theorem IsQuasimorphism.quasimorphismDefect_le_iff {f : G → ℝ} (hf : IsQuasimorphism f) {D : ℝ}
    (hD : 0 ≤ D) : quasimorphismDefect f ≤ D ↔ IsQuasimorphismWith D f := by
  refine ⟨fun hle ↦ ⟨hD, fun g h ↦ (hf.abs_map_mul_sub_le g h).trans hle⟩, fun ⟨_, hbound⟩ ↦ ?_⟩
  classical rw [quasimorphismDefect_def, ite_eq_left_iff.mpr fun h ↦ (h hf).elim]
  exact csSup_le ⟨_, ⟨(1, 1), rfl⟩⟩ (by rintro _ ⟨⟨g, h⟩, rfl⟩; exact hbound g h)

/-- Least-upper-bound characterization of `quasimorphismDefect f` by pointwise coboundary bounds. -/
theorem quasimorphismDefect_le_iff {f : G → ℝ} (hf : IsQuasimorphism f) {C : ℝ} :
    quasimorphismDefect f ≤ C ↔ ∀ g h : G, |f (g * h) - f g - f h| ≤ C := by
  refine ⟨fun hle g h ↦ (hf.abs_map_mul_sub_le g h).trans hle, fun hbound ↦ ?_⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbound 1 1)
  exact (hf.quasimorphismDefect_le_iff hC).mpr ⟨hC, hbound⟩

/-- A function `f : G → ℝ` is a `0`-quasimorphism iff `f (g * h) = f g + f h` for all `g, h`. -/
theorem isQuasimorphismWith_zero_iff {f : G → ℝ} :
    IsQuasimorphismWith 0 f ↔ ∀ g h : G, f (g * h) = f g + f h := by
  simp only [isQuasimorphismWith_iff, le_refl, true_and, abs_nonpos_iff, sub_eq_zero]
  refine ⟨fun h g k ↦ ?_, fun h g k ↦ ?_⟩ <;> linarith [h g k]

/-- For `f ∈ QM(G)`, `quasimorphismDefect f = 0` iff `f (g * h) = f g + f h` for all `g, h`. -/
theorem IsQuasimorphism.quasimorphismDefect_eq_zero_iff {f : G → ℝ} (hf : IsQuasimorphism f) :
    quasimorphismDefect f = 0 ↔ ∀ g h : G, f (g * h) = f g + f h := by
  rw [le_antisymm_iff, and_iff_left (quasimorphismDefect_nonneg f),
    hf.quasimorphismDefect_le_iff le_rfl, isQuasimorphismWith_zero_iff]

/-- A function `f : G → ℝ` is power-homogeneous if `f (g ^ k) = k * f g` for all `g` and `k : ℤ`. -/
def IsPowerHomogeneous (f : G → ℝ) : Prop := ∀ (g : G) (k : ℤ), f (g ^ k) = (k : ℝ) * f g

/-- Definitional unfolding of `IsPowerHomogeneous`. -/
theorem isPowerHomogeneous_def (f : G → ℝ) :
    IsPowerHomogeneous f = ∀ (g : G) (k : ℤ), f (g ^ k) = (k : ℝ) * f g := rfl

/-- Characterization of `IsPowerHomogeneous f` by integer-power scaling `f (g ^ k) = k * f g`. -/
@[simp, grind =] theorem isPowerHomogeneous_iff {f : G → ℝ} :
    IsPowerHomogeneous f ↔ ∀ (g : G) (k : ℤ), f (g ^ k) = (k : ℝ) * f g := Iff.rfl

/-- Every power-homogeneous map sends `1` to `0`. -/
theorem IsPowerHomogeneous.map_one {f : G → ℝ} (hf : IsPowerHomogeneous f) : f 1 = 0 := by
  simpa using hf 1 0

/-- Every power-homogeneous map satisfies `f g⁻¹ = -f g`. -/
theorem IsPowerHomogeneous.map_inv {f : G → ℝ} (hf : IsPowerHomogeneous f) (g : G) :
    f g⁻¹ = -f g := by simpa using hf g (-1)

/-- Natural-power homogeneity `f (g ^ n) = n * f g` of a power-homogeneous map. -/
theorem IsPowerHomogeneous.map_pow {f : G → ℝ} (hf : IsPowerHomogeneous f) (g : G) (n : ℕ) :
    f (g ^ n) = (n : ℝ) * f g := by simpa using hf g n

/-- A homogeneous quasimorphism is a quasimorphism that is power-homogeneous. -/
def IsHomogeneousQuasimorphism (f : G → ℝ) : Prop := IsQuasimorphism f ∧ IsPowerHomogeneous f

/-- Definitional unfolding of `IsHomogeneousQuasimorphism`. -/
theorem isHomogeneousQuasimorphism_def (f : G → ℝ) :
    IsHomogeneousQuasimorphism f = (IsQuasimorphism f ∧ IsPowerHomogeneous f) := rfl

/-- Characterization of `IsHomogeneousQuasimorphism f` as being both a quasimorphism and
power-homogeneous. -/
@[simp, grind =] theorem isHomogeneousQuasimorphism_iff {f : G → ℝ} :
    IsHomogeneousQuasimorphism f ↔ IsQuasimorphism f ∧ IsPowerHomogeneous f := Iff.rfl

/-- Every additive homomorphism `Additive G →+ ℝ` defines a homogeneous `0`-quasimorphism of defect
`0`. -/
theorem isHomogeneousQuasimorphism_of_addMonoidHom (φ : Additive G →+ ℝ) :
    IsHomogeneousQuasimorphism (fun g : G ↦ φ (Additive.ofMul g)) ∧
      quasimorphismDefect (fun g : G ↦ φ (Additive.ofMul g)) = 0 := by
  have h0 : IsQuasimorphismWith 0 (fun g : G ↦ φ (Additive.ofMul g)) :=
    isQuasimorphismWith_zero_iff.mpr fun g h ↦ by simp [ofMul_mul]
  exact ⟨⟨h0.isQuasimorphism, fun g k ↦ by simp [ofMul_zpow]⟩,
    (h0.isQuasimorphism.quasimorphismDefect_eq_zero_iff).mpr (isQuasimorphismWith_zero_iff.mp h0)⟩

/-- Any function `f : G → ℝ` satisfying `f (g * h) = f g + f h` bundles into `Additive G →+ ℝ`. -/
def addMonoidHomOfMapMul (f : G → ℝ) (hf : ∀ g h : G, f (g * h) = f g + f h) :
    Additive G →+ ℝ where
  toFun x := f (Additive.toMul x)
  map_zero' := by have h1 := hf 1 1; rw [mul_one] at h1; change f 1 = 0; linarith
  map_add' x y := hf (Additive.toMul x) (Additive.toMul y)

/-- Evaluation of `addMonoidHomOfMapMul f hf` on `Additive.ofMul g`. -/
@[simp] theorem addMonoidHomOfMapMul_apply (f : G → ℝ) (hf : ∀ g h : G, f (g * h) = f g + f h)
    (g : G) : addMonoidHomOfMapMul f hf (Additive.ofMul g) = f g := rfl

/-- Every function `b : G → ℝ` uniformly bounded by `C ≥ 0` is a `(3 * C)`-quasimorphism. -/
theorem isQuasimorphismWith_of_bounded {b : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ g : G, |b g| ≤ C) : IsQuasimorphismWith (3 * C) b :=
  ⟨by positivity, fun g h ↦ (abs_sub _ _).trans
    ((add_le_add (abs_sub _ _) le_rfl).trans (by linarith [hb (g * h), hb g, hb h]))⟩

/-- Every function `b : G → ℝ` uniformly bounded by `C ≥ 0` has defect at most `3 * C`. -/
theorem quasimorphismDefect_le_three_mul_of_bounded {b : G → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ g : G, |b g| ≤ C) : quasimorphismDefect b ≤ 3 * C := by
  have hqm := isQuasimorphismWith_of_bounded hC hb
  exact (hqm.isQuasimorphism.quasimorphismDefect_le_iff (by positivity)).mpr hqm

/-- Every bounded function `b : G → ℝ` (`Memℓp b ∞`) is a quasimorphism. -/
theorem isQuasimorphism_of_memℓp_infty {b : G → ℝ} (hb : Memℓp b ∞) : IsQuasimorphism b :=
  let b' : ℓ^∞(G, ℝ) := ⟨b, hb⟩
  (isQuasimorphismWith_of_bounded (norm_nonneg b') fun g ↦ by
    simpa [b', Real.norm_eq_abs] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero b' g).isQuasimorphism

/-- Sum of a `D₁`-quasimorphism and a `D₂`-quasimorphism is a `(D₁ + D₂)`-quasimorphism. -/
theorem IsQuasimorphismWith.add {D₁ D₂ : ℝ} {f₁ f₂ : G → ℝ}
    (hf₁ : IsQuasimorphismWith D₁ f₁) (hf₂ : IsQuasimorphismWith D₂ f₂) :
    IsQuasimorphismWith (D₁ + D₂) (f₁ + f₂) := by
  refine ⟨add_nonneg hf₁.1 hf₂.1, fun g h ↦ ?_⟩
  have hsplit : (f₁ + f₂) (g * h) - (f₁ + f₂) g - (f₁ + f₂) h =
      (f₁ (g * h) - f₁ g - f₁ h) + (f₂ (g * h) - f₂ g - f₂ h) := by simp only [Pi.add_apply]; ring
  exact hsplit ▸ (abs_add_le _ _).trans (add_le_add (hf₁.2 g h) (hf₂.2 g h))

/-- Scalar multiple `c • f` of a `D`-quasimorphism is a `(|c| * D)`-quasimorphism. -/
theorem IsQuasimorphismWith.smul {D : ℝ} {f : G → ℝ} (c : ℝ) (hf : IsQuasimorphismWith D f) :
    IsQuasimorphismWith (|c| * D) (c • f) := by
  refine ⟨mul_nonneg (abs_nonneg c) hf.1, fun g h ↦ ?_⟩
  have heq : (c • f) (g * h) - (c • f) g - (c • f) h = c * (f (g * h) - f g - f h) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, abs_mul]; exact mul_le_mul_of_nonneg_left (hf.2 g h) (abs_nonneg c)

/-- Quasimorphisms are closed under pointwise addition. -/
theorem IsQuasimorphism.add {f₁ f₂ : G → ℝ} (hf₁ : IsQuasimorphism f₁)
    (hf₂ : IsQuasimorphism f₂) : IsQuasimorphism (f₁ + f₂) :=
  let ⟨_, h₁⟩ := hf₁; let ⟨_, h₂⟩ := hf₂; (h₁.add h₂).isQuasimorphism

/-- Quasimorphisms are closed under real scalar multiplication. -/
theorem IsQuasimorphism.smul {f : G → ℝ} (c : ℝ) (hf : IsQuasimorphism f) :
    IsQuasimorphism (c • f) := let ⟨_, h⟩ := hf; (h.smul c).isQuasimorphism

/-- Quasimorphisms are closed under negation. -/
theorem IsQuasimorphism.neg {f : G → ℝ} (hf : IsQuasimorphism f) : IsQuasimorphism (-f) := by
  simpa using hf.smul (-1)

/-- Quasimorphisms are closed under pointwise subtraction. -/
theorem IsQuasimorphism.sub {f₁ f₂ : G → ℝ} (hf₁ : IsQuasimorphism f₁)
    (hf₂ : IsQuasimorphism f₂) : IsQuasimorphism (f₁ - f₂) :=
  sub_eq_add_neg f₁ f₂ ▸ hf₁.add hf₂.neg

/-- Subadditivity of `quasimorphismDefect` on `QM(G)`. -/
theorem quasimorphismDefect_add_le {f₁ f₂ : G → ℝ} (hf₁ : IsQuasimorphism f₁)
    (hf₂ : IsQuasimorphism f₂) :
    quasimorphismDefect (f₁ + f₂) ≤ quasimorphismDefect f₁ + quasimorphismDefect f₂ :=
  ((hf₁.add hf₂).quasimorphismDefect_le_iff
    (add_nonneg (quasimorphismDefect_nonneg f₁) (quasimorphismDefect_nonneg f₂))).mpr
    (hf₁.isQuasimorphismWith_quasimorphismDefect.add hf₂.isQuasimorphismWith_quasimorphismDefect)

/-- Absolute homogeneity of `quasimorphismDefect` under real scalar multiplication. -/
theorem quasimorphismDefect_smul (c : ℝ) (f : G → ℝ) :
    quasimorphismDefect (c • f) = |c| * quasimorphismDefect f := by
  by_cases hc : c = 0
  · subst hc
    have h0 : IsQuasimorphismWith 0 (0 : G → ℝ) := isQuasimorphismWith_zero_iff.mpr (by simp)
    rw [zero_smul, abs_zero, zero_mul]
    exact (h0.isQuasimorphism.quasimorphismDefect_eq_zero_iff).mpr
      (isQuasimorphismWith_zero_iff.mp h0)
  · by_cases hf : IsQuasimorphism f
    · refine le_antisymm (((hf.smul c).quasimorphismDefect_le_iff
          (mul_nonneg (abs_nonneg c) (quasimorphismDefect_nonneg f))).mpr
          (hf.isQuasimorphismWith_quasimorphismDefect.smul c)) ?_
      have hinv := (((hf.smul c).smul c⁻¹).quasimorphismDefect_le_iff
        (mul_nonneg (abs_nonneg c⁻¹) (quasimorphismDefect_nonneg (c • f)))).mpr
        ((hf.smul c).isQuasimorphismWith_quasimorphismDefect.smul c⁻¹)
      rw [inv_smul_smul₀ hc, abs_inv] at hinv; have hpos : 0 < |c| := abs_pos.mpr hc
      exact (mul_le_mul_of_nonneg_left hinv hpos.le).trans_eq (mul_inv_cancel_left₀ hpos.ne' _)
    · have hcf : ¬IsQuasimorphism (c • f) := fun h ↦
        hf (by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹)
      rw [quasimorphismDefect_eq_zero_of_not_isQuasimorphism hf,
        quasimorphismDefect_eq_zero_of_not_isQuasimorphism hcf, mul_zero]

/-- Symmetry of `quasimorphismDefect` under negation: `quasimorphismDefect (-f) =
quasimorphismDefect f`. -/
@[simp, grind =] theorem quasimorphismDefect_neg (f : G → ℝ) :
    quasimorphismDefect (-f) = quasimorphismDefect f := by
  simpa using quasimorphismDefect_smul (-1) f

/-- Power-homogeneous maps are closed under pointwise addition. -/
theorem IsPowerHomogeneous.add {f₁ f₂ : G → ℝ} (hf₁ : IsPowerHomogeneous f₁)
    (hf₂ : IsPowerHomogeneous f₂) : IsPowerHomogeneous (f₁ + f₂) := fun g k ↦ by
  simp only [Pi.add_apply, hf₁ g k, hf₂ g k]; ring

/-- Power-homogeneous maps are closed under real scalar multiplication. -/
theorem IsPowerHomogeneous.smul {f : G → ℝ} (c : ℝ) (hf : IsPowerHomogeneous f) :
    IsPowerHomogeneous (c • f) := fun g k ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, hf g k]; ring

variable (G) in
/-- The `ℝ`-submodule `QM(G)` of real-valued quasimorphisms inside `G → ℝ`. -/
def quasimorphismSubmodule : Submodule ℝ (G → ℝ) where
  carrier := { f | IsQuasimorphism f }
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' hf₁ hf₂ := hf₁.add hf₂
  smul_mem' c _ hf := hf.smul c

/-- Membership in `quasimorphismSubmodule G` is equivalent to `IsQuasimorphism`. -/
@[simp, grind =] theorem mem_quasimorphismSubmodule_iff (f : G → ℝ) :
    f ∈ quasimorphismSubmodule G ↔ IsQuasimorphism f := Iff.rfl

variable (G) in
/-- The `ℝ`-submodule `HQM(G)` of homogeneous quasimorphisms inside `G → ℝ`. -/
def homogeneousQuasimorphismSubmodule : Submodule ℝ (G → ℝ) where
  carrier := { f | IsHomogeneousQuasimorphism f }
  zero_mem' := ⟨⟨0, le_rfl, by simp⟩, fun _ _ ↦ by simp⟩
  add_mem' hf₁ hf₂ := ⟨hf₁.1.add hf₂.1, hf₁.2.add hf₂.2⟩
  smul_mem' c _ hf := ⟨hf.1.smul c, hf.2.smul c⟩

/-- Membership in `homogeneousQuasimorphismSubmodule G` is equivalent to
`IsHomogeneousQuasimorphism`. -/
@[simp, grind =] theorem mem_homogeneousQuasimorphismSubmodule_iff (f : G → ℝ) :
    f ∈ homogeneousQuasimorphismSubmodule G ↔ IsHomogeneousQuasimorphism f := Iff.rfl

/-- Pulling back a `D`-quasimorphism along `α : H →* G` yields a `D`-quasimorphism on `H`. -/
theorem IsQuasimorphismWith.comp_monoidHom {D : ℝ} {f : G → ℝ} (hf : IsQuasimorphismWith D f)
    (α : H →* G) : IsQuasimorphismWith D (f ∘ α) :=
  ⟨hf.1, fun x y ↦ by simpa [Function.comp_apply, map_mul] using hf.2 (α x) (α y)⟩

/-- Pullback of a quasimorphism along `α : H →* G` is a quasimorphism on `H`. -/
theorem IsQuasimorphism.comp_monoidHom {f : G → ℝ} (hf : IsQuasimorphism f) (α : H →* G) :
    IsQuasimorphism (f ∘ α) := let ⟨_, hD⟩ := hf; (hD.comp_monoidHom α).isQuasimorphism

/-- Pullback along a group homomorphism does not increase the quasimorphism defect. -/
theorem quasimorphismDefect_comp_monoidHom_le {f : G → ℝ} (hf : IsQuasimorphism f) (α : H →* G) :
    quasimorphismDefect (f ∘ α) ≤ quasimorphismDefect f :=
  ((hf.comp_monoidHom α).quasimorphismDefect_le_iff (quasimorphismDefect_nonneg f)).mpr
    (hf.isQuasimorphismWith_quasimorphismDefect.comp_monoidHom α)

/-- Pullback along a surjective group homomorphism preserves the quasimorphism defect. -/
theorem quasimorphismDefect_comp_monoidHom_eq_of_surjective {f : G → ℝ}
    (α : H →* G) (hα : Function.Surjective α) :
    quasimorphismDefect (f ∘ α) = quasimorphismDefect f := by
  by_cases hf : IsQuasimorphism f
  · refine le_antisymm (quasimorphismDefect_comp_monoidHom_le hf α)
      ((hf.quasimorphismDefect_le_iff (quasimorphismDefect_nonneg (f ∘ α))).mpr
        ⟨quasimorphismDefect_nonneg (f ∘ α), fun g k ↦ ?_⟩)
    obtain ⟨x, rfl⟩ := hα g; obtain ⟨y, rfl⟩ := hα k
    simpa [Function.comp_apply, map_mul] using (hf.comp_monoidHom α).abs_map_mul_sub_le x y
  · have hfα : ¬IsQuasimorphism (f ∘ α) := fun ⟨D, hD0, hD⟩ ↦ hf ⟨D, hD0, fun g k ↦ by
      obtain ⟨x, rfl⟩ := hα g; obtain ⟨y, rfl⟩ := hα k
      simpa [Function.comp_apply, map_mul] using hD x y⟩
    rw [quasimorphismDefect_eq_zero_of_not_isQuasimorphism hf,
      quasimorphismDefect_eq_zero_of_not_isQuasimorphism hfα]

/-- Pullback of a homogeneous quasimorphism along `α : H →* G` is a homogeneous quasimorphism. -/
theorem IsHomogeneousQuasimorphism.comp_monoidHom {f : G → ℝ} (hf : IsHomogeneousQuasimorphism f)
    (α : H →* G) : IsHomogeneousQuasimorphism (f ∘ α) :=
  ⟨hf.1.comp_monoidHom α, fun x k ↦ by simpa [Function.comp_apply, map_zpow] using hf.2 (α x) k⟩

/-- For any `D`-quasimorphism `f`, `|f 1| ≤ D`. -/
theorem IsQuasimorphismWith.abs_map_one_le {D : ℝ} {f : G → ℝ} (hf : IsQuasimorphismWith D f) :
    |f 1| ≤ D := by have h1 := hf.2 1 1; rwa [mul_one, sub_self, zero_sub, abs_neg] at h1

/-- For any `D`-quasimorphism `f` and `g : G`, `|f g⁻¹ + f g| ≤ 2 * D`. -/
theorem IsQuasimorphismWith.abs_map_inv_add_le {D : ℝ} {f : G → ℝ}
    (hf : IsQuasimorphismWith D f) (g : G) : |f g⁻¹ + f g| ≤ 2 * D := by
  have h1 := hf.abs_map_one_le; have h2 := hf.2 g g⁻¹; rw [mul_inv_cancel] at h2
  have heq : f g⁻¹ + f g = f 1 - (f 1 - f g - f g⁻¹) := by ring
  exact heq ▸ (abs_sub _ _).trans (by linarith)

/-- Finite-product coboundary inequality: for `l ≠ []`,
`|f l.prod - (l.map f).sum| ≤ (l.length - 1) * D`. -/
theorem IsQuasimorphismWith.abs_map_list_prod_sub_sum_le {D : ℝ} {f : G → ℝ}
    (hf : IsQuasimorphismWith D f) {l : List G} (hl : l ≠ []) :
    |f l.prod - (l.map f).sum| ≤ (l.length - 1 : ℕ) * D := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      have hstep := hf.2 a (b :: t').prod; have hih := ih (List.cons_ne_nil b t')
      have heq : f (a :: b :: t').prod - ((a :: b :: t').map f).sum =
          (f (a * (b :: t').prod) - f a - f (b :: t').prod) +
            (f (b :: t').prod - ((b :: t').map f).sum) := by
        simp only [List.prod_cons, List.map_cons, List.sum_cons]; ring
      have hlen : ((a :: b :: t').length - 1 : ℕ) = ((b :: t').length - 1 : ℕ) + 1 := by simp
      rw [heq, hlen, Nat.cast_add, Nat.cast_one, add_one_mul]
      exact (abs_add_le _ _).trans (by linarith)

/-- Power coboundary bound: for `1 ≤ n`, `|f (g ^ n) - n * f g| ≤ (n - 1) * D`. -/
theorem IsQuasimorphismWith.abs_map_pow_sub_nsmul_le {D : ℝ} {f : G → ℝ}
    (hf : IsQuasimorphismWith D f) (g : G) {n : ℕ} (hn : 1 ≤ n) :
    |f (g ^ n) - (n : ℝ) * f g| ≤ (n - 1 : ℕ) * D := by
  have hl : List.replicate n g ≠ [] := by simp; omega
  simpa [List.prod_replicate, List.map_replicate, List.sum_replicate, nsmul_eq_mul] using
    hf.abs_map_list_prod_sub_sum_le hl

end Basic

section SeparationWitnesses

/-- The quadratic function `t ^ n ↦ n ^ 2` on `Multiplicative ℤ`. -/
def mulIntQuad (x : Multiplicative ℤ) : ℝ := ((Multiplicative.toAdd x : ℤ) : ℝ) ^ 2

/-- Evaluation of `mulIntQuad` on `Multiplicative.ofAdd n`. -/
@[simp] theorem mulIntQuad_ofAdd (n : ℤ) : mulIntQuad (Multiplicative.ofAdd n) = (n : ℝ) ^ 2 := rfl

/-- The sign indicator `t ^ n ↦ sgn(n)` on `Multiplicative ℤ`. -/
def mulIntSign (x : Multiplicative ℤ) : ℝ := (Int.sign (Multiplicative.toAdd x) : ℝ)

/-- Evaluation of `mulIntSign` on `Multiplicative.ofAdd n`. -/
@[simp] theorem mulIntSign_ofAdd (n : ℤ) :
    mulIntSign (Multiplicative.ofAdd n) = (Int.sign n : ℝ) := rfl

/-- On `Multiplicative ℤ`, `t ^ n ↦ n ^ 2` is not a quasimorphism. -/
theorem not_isQuasimorphism_mulIntQuad : ¬IsQuasimorphism mulIntQuad := by
  rintro ⟨D, _, hD⟩; obtain ⟨N, hN⟩ := exists_nat_gt D
  have hstep := hD (Multiplicative.ofAdd (N + 1 : ℤ)) (Multiplicative.ofAdd (N + 1 : ℤ))
  rw [← ofAdd_add, mulIntQuad_ofAdd, mulIntQuad_ofAdd] at hstep; push_cast at hstep
  have heq : (((N : ℝ) + 1 + ((N : ℝ) + 1)) ^ 2 - ((N : ℝ) + 1) ^ 2 - ((N : ℝ) + 1) ^ 2) =
      2 * ((N : ℝ) + 1) ^ 2 := by ring
  rw [heq, abs_of_nonneg (by positivity)] at hstep; nlinarith

/-- On `Multiplicative ℤ`, `t ^ n ↦ n ^ 2` is not a `D`-quasimorphism for any `D : ℝ`. -/
theorem not_isQuasimorphismWith_mulIntQuad (D : ℝ) : ¬IsQuasimorphismWith D mulIntQuad :=
  fun h ↦ not_isQuasimorphism_mulIntQuad h.isQuasimorphism

/-- On `Multiplicative ℤ`, `t ^ n ↦ sgn(n)` is a quasimorphism. -/
theorem isQuasimorphism_mulIntSign : IsQuasimorphism mulIntSign := by
  refine (isQuasimorphismWith_of_bounded (C := 1) zero_le_one fun x ↦ ?_).isQuasimorphism
  rcases lt_trichotomy (Multiplicative.toAdd x) 0 with hlt | heq | hgt
  · simp [mulIntSign, Int.sign_eq_neg_one_of_neg hlt]
  · simp [mulIntSign, heq]
  · simp [mulIntSign, Int.sign_eq_one_of_pos hgt]

/-- On `Multiplicative ℤ`, `t ^ n ↦ sgn(n)` is not power-homogeneous. -/
theorem not_isPowerHomogeneous_mulIntSign : ¬IsPowerHomogeneous mulIntSign := by
  intro h; have h2 := h (Multiplicative.ofAdd 1) 2
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one, mulIntSign_ofAdd, mulIntSign_ofAdd] at h2
  have hs2 : Int.sign (2 : ℤ) = 1 := rfl; have hs1 : Int.sign (1 : ℤ) = 1 := rfl
  rw [hs2, hs1] at h2; norm_num at h2

/-- On `Multiplicative ℤ`, `t ^ n ↦ sgn(n)` is not a homogeneous quasimorphism. -/
theorem not_isHomogeneousQuasimorphism_mulIntSign : ¬IsHomogeneousQuasimorphism mulIntSign :=
  fun h ↦ not_isPowerHomogeneous_mulIntSign h.2

/-- Nontrivial separating witnesses for `IsQuasimorphism` and `IsHomogeneousQuasimorphism`. -/
theorem exists_nontrivial_quasimorphism_witnesses :
    Nontrivial (Multiplicative ℤ) ∧
      (∃ f : Multiplicative ℤ → ℝ, ¬IsQuasimorphism f) ∧
      (∃ f : Multiplicative ℤ → ℝ, IsQuasimorphism f ∧ ¬IsPowerHomogeneous f) ∧
      (∃ f : Multiplicative ℤ → ℝ, IsHomogeneousQuasimorphism f ∧ f ≠ 0) :=
  ⟨inferInstance, ⟨mulIntQuad, not_isQuasimorphism_mulIntQuad⟩,
    ⟨mulIntSign, isQuasimorphism_mulIntSign, not_isPowerHomogeneous_mulIntSign⟩,
    ⟨fun x ↦ ((Multiplicative.toAdd x : ℤ) : ℝ),
      ⟨⟨0, le_rfl, fun x y ↦ by simp⟩, fun x k ↦ by simp⟩,
      fun h0 ↦ by have h1 := congrFun h0 (Multiplicative.ofAdd 1); simp at h1⟩⟩

end SeparationWitnesses

section Homogenization

variable {G : Type*} [Group G]

/-- The homogenization `f̄ : G → ℝ` defined as `lim_{n → ∞} f (g ^ n) / n` when `f` is a
quasimorphism and `0` otherwise. -/
noncomputable def homogenizeQuasimorphism (f : G → ℝ) (g : G) : ℝ := by
  classical exact if IsQuasimorphism f then limUnder atTop (fun n : ℕ ↦ f (g ^ n) / (n : ℝ)) else 0

/-- Definitional unfolding of `homogenizeQuasimorphism`. -/
theorem homogenizeQuasimorphism_def (f : G → ℝ) (g : G) :
    homogenizeQuasimorphism f g = by
      classical exact
        if IsQuasimorphism f then limUnder atTop (fun n : ℕ ↦ f (g ^ n) / (n : ℝ)) else 0 := rfl

/-- Outside `QM(G)`, `homogenizeQuasimorphism f` vanishes identically. -/
theorem homogenizeQuasimorphism_eq_zero_of_not_isQuasimorphism {f : G → ℝ}
    (hf : ¬IsQuasimorphism f) (g : G) : homogenizeQuasimorphism f g = 0 := by
  classical rw [homogenizeQuasimorphism_def, ite_eq_right_iff.mpr fun h ↦ (hf h).elim]

/-- For `f ∈ QM(G)` and `g : G`, `f (g ^ n) / n → homogenizeQuasimorphism f g` as `n → ∞`. -/
theorem IsQuasimorphism.tendsto_homogenizeQuasimorphism {f : G → ℝ} (hf : IsQuasimorphism f)
    (g : G) :
    Tendsto (fun n : ℕ ↦ f (g ^ n) / (n : ℝ)) atTop (𝓝 (homogenizeQuasimorphism f g)) := by
  let D := quasimorphismDefect f
  have hD : IsQuasimorphismWith D f := hf.isQuasimorphismWith_quasimorphismDefect
  let u : ℕ → ℝ := fun n ↦ f (g ^ n) + D
  have hsub : Subadditive u := fun m n ↦ by
    have hmul := hD.2 (g ^ m) (g ^ n); rw [← pow_add] at hmul
    dsimp only [u]; linarith [(le_abs_self _).trans hmul]
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) := by
    refine ⟨min 0 (f g - D), ?_⟩; rintro _ ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hpow := hD.abs_map_pow_sub_nsmul_le g (Nat.one_le_iff_ne_zero.mpr hn)
      have hlow : (n : ℝ) * f g - ((n - 1 : ℕ) : ℝ) * D ≤ f (g ^ n) := by
        linarith [neg_abs_le (f (g ^ n) - (n : ℝ) * f g)]
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one] at hlow
      refine (min_le_right 0 (f g - D)).trans ((le_div_iff₀ hn_pos).mpr ?_)
      dsimp only [u]; have := hD.1; nlinarith
  have hdiff := (hsub.tendsto_lim hbdd).sub
    ((tendsto_const_nhds (x := D)).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hdiff
  have hL : Tendsto (fun n : ℕ ↦ f (g ^ n) / (n : ℝ)) atTop (𝓝 hsub.lim) :=
    hdiff.congr' ((eventually_ne_atTop 0).mono fun n _ ↦ by dsimp only [u]; ring)
  classical
  rw [homogenizeQuasimorphism_def, ite_eq_left_iff.mpr fun h ↦ (h hf).elim, hL.limUnder_eq]
  exact hL

/-- Uniform defect approximation: `|f̄ g - f g| ≤ quasimorphismDefect f` for all `g : G`. -/
theorem IsQuasimorphism.abs_homogenizeQuasimorphism_sub_le {f : G → ℝ} (hf : IsQuasimorphism f)
    (g : G) : |homogenizeQuasimorphism f g - f g| ≤ quasimorphismDefect f := by
  refine le_of_tendsto (((hf.tendsto_homogenizeQuasimorphism g).sub tendsto_const_nhds).abs)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hpow := hf.isQuasimorphismWith_quasimorphismDefect.abs_map_pow_sub_nsmul_le g hn
  have hsub_eq : f (g ^ n) / (n : ℝ) - f g = (f (g ^ n) - (n : ℝ) * f g) / (n : ℝ) := by
    rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
  rw [hsub_eq, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos, mul_comm (quasimorphismDefect f)]
  exact hpow.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1)
    (quasimorphismDefect_nonneg f))

/-- The homogenization `homogenizeQuasimorphism f` of any quasimorphism is power-homogeneous. -/
theorem IsQuasimorphism.isPowerHomogeneous_homogenizeQuasimorphism {f : G → ℝ}
    (hf : IsQuasimorphism f) : IsPowerHomogeneous (homogenizeQuasimorphism f) := by
  have hnat : ∀ (x : G) (m : ℕ),
      homogenizeQuasimorphism f (x ^ m) = (m : ℝ) * homogenizeQuasimorphism f x := fun x m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [pow_zero, Nat.cast_zero, zero_mul]
      refine tendsto_nhds_unique (hf.tendsto_homogenizeQuasimorphism 1) ?_
      simpa only [one_pow] using
        (tendsto_const_nhds (x := f 1)).div_atTop tendsto_natCast_atTop_atTop
    · have hscale := ((hf.tendsto_homogenizeQuasimorphism x).comp
        (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm))
          tendsto_id)).const_mul (m : ℝ)
      refine tendsto_nhds_unique (hf.tendsto_homogenizeQuasimorphism (x ^ m))
        (hscale.congr' ((eventually_ne_atTop 0).mono fun n _ ↦ ?_))
      dsimp only [Function.comp_apply]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [← pow_mul, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hm0]
  have hinv : ∀ x : G, homogenizeQuasimorphism f x⁻¹ = -homogenizeQuasimorphism f x := fun x ↦ by
    have hD := hf.isQuasimorphismWith_quasimorphismDefect
    let twoD := 2 * quasimorphismDefect f
    have hsum_zero : Tendsto (fun n : ℕ ↦ f ((x⁻¹) ^ n) / (n : ℝ) + f (x ^ n) / (n : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        ((tendsto_const_nhds (x := twoD)).div_atTop tendsto_natCast_atTop_atTop)
      have hn_pos : 0 < (n : ℝ) := by positivity
      rw [Real.norm_eq_abs, ← add_div, inv_pow, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (hD.abs_map_inv_add_le (x ^ n)) hn_pos.le
    linarith [tendsto_nhds_unique ((hf.tendsto_homogenizeQuasimorphism x⁻¹).add
      (hf.tendsto_homogenizeQuasimorphism x)) hsum_zero]
  intro g k; cases k with
  | ofNat m => simpa using hnat g m
  | negSucc m => rw [zpow_negSucc, hinv, hnat g (m + 1), Int.cast_negSucc]; push_cast; ring

/-- The homogenization `f̄` of any quasimorphism `f` is a homogeneous quasimorphism. -/
theorem IsQuasimorphism.isHomogeneousQuasimorphism_homogenizeQuasimorphism {f : G → ℝ}
    (hf : IsQuasimorphism f) : IsHomogeneousQuasimorphism (homogenizeQuasimorphism f) := by
  have hD0 : 0 ≤ quasimorphismDefect f := quasimorphismDefect_nonneg f
  refine ⟨⟨4 * quasimorphismDefect f, by positivity, fun x y ↦ ?_⟩,
    hf.isPowerHomogeneous_homogenizeQuasimorphism⟩
  have heq : homogenizeQuasimorphism f (x * y) - homogenizeQuasimorphism f x -
      homogenizeQuasimorphism f y =
      ((homogenizeQuasimorphism f (x * y) - f (x * y)) + (f (x * y) - f x - f y) -
        (homogenizeQuasimorphism f x - f x)) - (homogenizeQuasimorphism f y - f y) := by ring
  rw [heq]
  linarith [hf.abs_homogenizeQuasimorphism_sub_le (x * y), hf.abs_homogenizeQuasimorphism_sub_le x,
    hf.abs_homogenizeQuasimorphism_sub_le y, hf.abs_map_mul_sub_le x y,
    abs_sub ((homogenizeQuasimorphism f (x * y) - f (x * y)) + (f (x * y) - f x - f y) -
      (homogenizeQuasimorphism f x - f x)) (homogenizeQuasimorphism f y - f y),
    abs_sub ((homogenizeQuasimorphism f (x * y) - f (x * y)) + (f (x * y) - f x - f y))
      (homogenizeQuasimorphism f x - f x),
    abs_add_le (homogenizeQuasimorphism f (x * y) - f (x * y)) (f (x * y) - f x - f y)]

private lemma eq_of_forall_pow_abs_le {c B : ℝ} (h : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * |c| ≤ B) :
    c = 0 := by
  have htend : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      ((tendsto_const_nhds (x := B)).div_atTop tendsto_natCast_atTop_atTop)
    have hn_pos : 0 < (n : ℝ) := by positivity
    rw [Real.norm_eq_abs, le_div_iff₀ hn_pos, mul_comm]; exact h n hn
  exact tendsto_nhds_unique tendsto_const_nhds htend

/-- Uniqueness of homogenization: for `f ∈ QM(G)` and `φ ∈ HQM(G)`, `φ - f` is bounded iff
`φ = homogenizeQuasimorphism f`. -/
theorem IsQuasimorphism.exists_abs_sub_le_iff_eq_homogenizeQuasimorphism {f φ : G → ℝ}
    (hf : IsQuasimorphism f) (hφ : IsHomogeneousQuasimorphism φ) :
    (∃ C : ℝ, ∀ g : G, |φ g - f g| ≤ C) ↔ φ = homogenizeQuasimorphism f := by
  refine ⟨fun ⟨C, hC⟩ ↦ funext fun g ↦ sub_eq_zero.mp ?_,
    fun h ↦ h ▸ ⟨_, hf.abs_homogenizeQuasimorphism_sub_le⟩⟩
  refine eq_of_forall_pow_abs_le (B := C + quasimorphismDefect f) fun n _ ↦ ?_
  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
  have heq : (n : ℝ) * (φ g - homogenizeQuasimorphism f g) =
      (φ (g ^ n) - f (g ^ n)) - (homogenizeQuasimorphism f (g ^ n) - f (g ^ n)) := by
    rw [hφ.2.map_pow, hf.isPowerHomogeneous_homogenizeQuasimorphism.map_pow]; ring
  rw [← abs_of_nonneg hn_nonneg, ← abs_mul, heq]
  exact (abs_sub _ _).trans (add_le_add (hC (g ^ n)) (hf.abs_homogenizeQuasimorphism_sub_le _))

/-- Every homogeneous quasimorphism is invariant under conjugation. -/
theorem IsHomogeneousQuasimorphism.map_conj {φ : G → ℝ} (hφ : IsHomogeneousQuasimorphism φ)
    (x g : G) : φ (x * g * x⁻¹) = φ g := by
  refine sub_eq_zero.mp (eq_of_forall_pow_abs_le (B := 2 * quasimorphismDefect φ) fun n _ ↦ ?_)
  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
  have hconj_pow : [x, g ^ n, x⁻¹].prod = (x * g * x⁻¹) ^ n := by
    rw [conj_pow, List.prod_cons, List.prod_cons, List.prod_singleton, mul_assoc]
  have hlist := hφ.1.isQuasimorphismWith_quasimorphismDefect.abs_map_list_prod_sub_sum_le
    (l := [x, g ^ n, x⁻¹]) (by simp)
  rw [hconj_pow] at hlist
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_cons, List.length_nil, Nat.add_sub_cancel] at hlist
  rw [hφ.2.map_pow (x * g * x⁻¹) n, hφ.2.map_pow g n, hφ.2.map_inv x] at hlist
  have heq : (n : ℝ) * φ (x * g * x⁻¹) - (φ x + ((n : ℝ) * φ g + -φ x)) =
      (n : ℝ) * (φ (x * g * x⁻¹) - φ g) := by ring
  have h2 : ((2 : ℕ) : ℝ) * quasimorphismDefect φ = 2 * quasimorphismDefect φ := by norm_num
  rw [heq, h2, abs_mul, abs_of_nonneg hn_nonneg] at hlist; exact hlist

/-- Every homogeneous quasimorphism vanishes when `g ^ m = 1` for `1 ≤ m`. -/
theorem IsHomogeneousQuasimorphism.map_eq_zero_of_pow_eq_one {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) {g : G} {m : ℕ} (hm : 1 ≤ m) (hg : g ^ m = 1) :
    φ g = 0 := by
  have h1 : (m : ℝ) * φ g = 0 := by rw [← hφ.2.map_pow, hg, hφ.2.map_one]
  exact (mul_eq_zero.mp h1).resolve_left (by positivity)

/-- Every homogeneous quasimorphism vanishes on elements of finite order. -/
theorem IsHomogeneousQuasimorphism.map_eq_zero_of_isOfFinOrder {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) {g : G} (hg : IsOfFinOrder g) : φ g = 0 :=
  let ⟨_, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp hg; hφ.map_eq_zero_of_pow_eq_one hm hgm

/-- Every homogeneous quasimorphism is additive on commuting pairs. -/
theorem IsHomogeneousQuasimorphism.map_mul_of_commute {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) {x y : G} (hxy : Commute x y) :
    φ (x * y) = φ x + φ y := by
  suffices φ (x * y) - φ x - φ y = 0 by linarith
  refine eq_of_forall_pow_abs_le (B := quasimorphismDefect φ) fun n _ ↦ ?_
  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
  have hstep := hφ.1.abs_map_mul_sub_le (x ^ n) (y ^ n)
  rw [← hxy.mul_pow, hφ.2.map_pow, hφ.2.map_pow, hφ.2.map_pow] at hstep
  have heq : (n : ℝ) * φ (x * y) - (n : ℝ) * φ x - (n : ℝ) * φ y =
      (n : ℝ) * (φ (x * y) - φ x - φ y) := by ring
  rwa [heq, abs_mul, abs_of_nonneg hn_nonneg] at hstep

/-- Single-commutator defect bound: `|φ ⁅x, y⁆| ≤ quasimorphismDefect φ`. -/
theorem IsHomogeneousQuasimorphism.abs_map_commutatorElement_le {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) (x y : G) : |φ ⁅x, y⁆| ≤ quasimorphismDefect φ := by
  have hconj : φ (y * x⁻¹ * y⁻¹) = -φ x := by rw [hφ.map_conj y x⁻¹, hφ.2.map_inv]
  have hstep := hφ.1.abs_map_mul_sub_le x (y * x⁻¹ * y⁻¹)
  have hcomm : x * (y * x⁻¹ * y⁻¹) = ⁅x, y⁆ := by rw [commutatorElement_def]; group
  rw [hcomm, hconj] at hstep; simpa [sub_neg_eq_add] using hstep

private def conjFactors : ℕ → G → List G
  | 0, _ => [1]
  | m + 1, y => (conjFactors m (y ^ 2)).flatMap fun z ↦ [z, z * y]

private lemma conjFactors_spec (m : ℕ) (x y : G) :
    (conjFactors m y).length = 2 ^ m ∧
      (x * y) ^ (2 ^ m) = ((conjFactors m y).map fun z ↦ z * x * z⁻¹).prod * y ^ (2 ^ m) := by
  induction m generalizing x y with
  | zero => simp [conjFactors]
  | succ m ih =>
    obtain ⟨hlen, hprod⟩ := ih (x * (y * x * y⁻¹)) (y ^ 2)
    refine ⟨?_, ?_⟩
    · rw [conjFactors, List.length_flatMap]
      have hmap_len : ((conjFactors m (y ^ 2)).map fun a ↦ [a, a * y].length) =
          List.replicate (conjFactors m (y ^ 2)).length 2 := by
        change ((conjFactors m (y ^ 2)).map fun _ ↦ 2) = _; exact List.map_const'
      rw [hmap_len, hlen, List.sum_replicate, smul_eq_mul, pow_succ', mul_comm]
    · have hstep : (x * y) ^ (2 ^ (m + 1)) = (x * (y * x * y⁻¹) * y ^ 2) ^ (2 ^ m) := by
        rw [pow_succ', pow_mul]; congr 1; rw [sq, sq]; group
      have hy : (y ^ 2) ^ (2 ^ m) = y ^ (2 ^ (m + 1)) := by rw [← pow_mul, ← pow_succ']
      have hmap : (((conjFactors (m + 1) y).map fun z ↦ z * x * z⁻¹)).prod =
          (((conjFactors m (y ^ 2)).map fun z ↦ z * (x * (y * x * y⁻¹)) * z⁻¹)).prod := by
        rw [conjFactors]; generalize conjFactors m (y ^ 2) = zs
        induction zs with
        | nil => rfl
        | cons z zs ihz =>
          simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one, ihz]
          congr 1; group
      rw [hstep, hprod, hmap, hy]

omit [Group G] in
private lemma abs_sum_map_sub_nsmul_le {l : List G} {f : G → ℝ} {v D : ℝ}
    (h : ∀ c ∈ l, |f c - v| ≤ D) : |(l.map f).sum - (l.length : ℝ) * v| ≤ (l.length : ℝ) * D := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a List.mem_cons_self; have ht := ih (fun c hc ↦ h c (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have heq : f a + (t.map f).sum - ((t.length : ℝ) + 1) * v =
        (f a - v) + ((t.map f).sum - (t.length : ℝ) * v) := by ring
    exact heq ▸ (abs_add_le _ _).trans (by linarith)

/-- Sharp homogenization defect bound: `def(f̄) ≤ 2 * def(f)` for every `f : G → ℝ`. -/
theorem quasimorphismDefect_homogenizeQuasimorphism_le (f : G → ℝ) :
    quasimorphismDefect (homogenizeQuasimorphism f) ≤ 2 * quasimorphismDefect f := by
  by_cases hf : IsQuasimorphism f
  · let D := quasimorphismDefect f
    have hD0 : 0 ≤ D := quasimorphismDefect_nonneg f
    have hD := hf.isQuasimorphismWith_quasimorphismDefect
    have hφ := hf.isHomogeneousQuasimorphism_homogenizeQuasimorphism
    refine (hφ.1.quasimorphismDefect_le_iff (by positivity)).mpr ⟨by positivity, fun x y ↦ ?_⟩
    have hsubseq : ∀ g : G, Tendsto (fun m : ℕ ↦ f (g ^ (2 ^ m)) / ((2 ^ m : ℕ) : ℝ)) atTop
        (𝓝 (homogenizeQuasimorphism f g)) := fun g ↦
      (hf.tendsto_homogenizeQuasimorphism g).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine le_of_tendsto ((((hsubseq (x * y)).sub tendsto_const_nhds).sub (hsubseq y)).abs)
      (Eventually.of_forall fun m ↦ ?_)
    obtain ⟨hl_len, hl_prod⟩ := conjFactors_spec m x y
    let l := (conjFactors m y).map fun z ↦ z * x * z⁻¹
    have hll : l.length = 2 ^ m := by simp [l, hl_len]
    have hpos : 0 < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hlist := hD.abs_map_list_prod_sub_sum_le (l := l ++ [y ^ (2 ^ m)]) (by simp)
    simp only [List.prod_append, List.prod_singleton, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, List.length_append, List.length_singleton,
      Nat.add_sub_cancel, hll] at hlist
    rw [show l.prod * y ^ 2 ^ m = (x * y) ^ 2 ^ m from hl_prod.symm] at hlist
    have hsum_bound := abs_sum_map_sub_nsmul_le (l := l) (f := f)
      (v := homogenizeQuasimorphism f x) (D := D) fun c hc ↦ by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hc
        rw [← hφ.map_conj z x, abs_sub_comm]
        exact hf.abs_homogenizeQuasimorphism_sub_le (z * x * z⁻¹)
    rw [hll] at hsum_bound
    have htotal : |f ((x * y) ^ (2 ^ m)) - ((2 ^ m : ℕ) : ℝ) * homogenizeQuasimorphism f x -
        f (y ^ (2 ^ m))| ≤ 2 * D * ((2 ^ m : ℕ) : ℝ) := by
      have heq : f ((x * y) ^ (2 ^ m)) - ((2 ^ m : ℕ) : ℝ) * homogenizeQuasimorphism f x -
          f (y ^ (2 ^ m)) = (f ((x * y) ^ (2 ^ m)) - ((l.map f).sum + f (y ^ (2 ^ m)))) +
            ((l.map f).sum - ((2 ^ m : ℕ) : ℝ) * homogenizeQuasimorphism f x) := by ring
      exact heq ▸ (abs_add_le _ _).trans (by linarith)
    have hsub_eq : f ((x * y) ^ (2 ^ m)) / ((2 ^ m : ℕ) : ℝ) - homogenizeQuasimorphism f x -
        f (y ^ (2 ^ m)) / ((2 ^ m : ℕ) : ℝ) =
        (f ((x * y) ^ (2 ^ m)) - ((2 ^ m : ℕ) : ℝ) * homogenizeQuasimorphism f x -
          f (y ^ (2 ^ m))) / ((2 ^ m : ℕ) : ℝ) := by field_simp [hpos.ne']
    rwa [hsub_eq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  · have h0 : homogenizeQuasimorphism f = 0 :=
      funext (homogenizeQuasimorphism_eq_zero_of_not_isQuasimorphism hf)
    rw [h0, quasimorphismDefect_eq_zero_of_not_isQuasimorphism hf, mul_zero]
    exact ((quasimorphismSubmodule G).zero_mem.quasimorphismDefect_eq_zero_iff.mpr
      fun _ _ ↦ by simp).le

/-- Idempotence of homogenization on homogeneous quasimorphisms. -/
theorem IsHomogeneousQuasimorphism.homogenizeQuasimorphism_eq {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) : homogenizeQuasimorphism φ = φ :=
  ((hφ.1.exists_abs_sub_le_iff_eq_homogenizeQuasimorphism hφ).mp ⟨0, fun _ ↦ by simp⟩).symm

/-- Additivity of `homogenizeQuasimorphism` on `QM(G)`. -/
theorem homogenizeQuasimorphism_add {f₁ f₂ : G → ℝ} (hf₁ : IsQuasimorphism f₁)
    (hf₂ : IsQuasimorphism f₂) :
    homogenizeQuasimorphism (f₁ + f₂) =
      homogenizeQuasimorphism f₁ + homogenizeQuasimorphism f₂ := by
  ext g
  exact tendsto_nhds_unique ((hf₁.add hf₂).tendsto_homogenizeQuasimorphism g)
    (((hf₁.tendsto_homogenizeQuasimorphism g).add
      (hf₂.tendsto_homogenizeQuasimorphism g)).congr fun _ ↦ by simp [add_div])

/-- Real scalar homogeneity of `homogenizeQuasimorphism` for all `f : G → ℝ`. -/
theorem homogenizeQuasimorphism_smul (c : ℝ) (f : G → ℝ) :
    homogenizeQuasimorphism (c • f) = c • homogenizeQuasimorphism f := by
  by_cases hc : c = 0
  · subst hc; ext g; simp only [zero_smul, Pi.zero_apply]
    exact congrFun (homogeneousQuasimorphismSubmodule G).zero_mem.homogenizeQuasimorphism_eq g
  · by_cases hf : IsQuasimorphism f
    · ext g
      exact tendsto_nhds_unique ((hf.smul c).tendsto_homogenizeQuasimorphism g)
        (((hf.tendsto_homogenizeQuasimorphism g).const_mul c).congr fun _ ↦ by simp [mul_div_assoc])
    · have hcf : ¬IsQuasimorphism (c • f) := fun h ↦
        hf (by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹)
      ext g
      simp [homogenizeQuasimorphism_eq_zero_of_not_isQuasimorphism hf,
        homogenizeQuasimorphism_eq_zero_of_not_isQuasimorphism hcf]

variable (G) in
/-- Homogenization bundled as an `ℝ`-linear projection `QM(G) →ₗ[ℝ] HQM(G)`. -/
noncomputable def homogenizeLinearMap :
    quasimorphismSubmodule G →ₗ[ℝ] homogeneousQuasimorphismSubmodule G where
  toFun f := ⟨homogenizeQuasimorphism f.val,
    f.property.isHomogeneousQuasimorphism_homogenizeQuasimorphism⟩
  map_add' f₁ f₂ := Subtype.ext (homogenizeQuasimorphism_add f₁.property f₂.property)
  map_smul' c f := Subtype.ext (homogenizeQuasimorphism_smul c f.val)

/-- Coercing `homogenizeLinearMap G f` to `G → ℝ` yields `homogenizeQuasimorphism f.1`. -/
@[simp] theorem coe_homogenizeLinearMap_apply (f : quasimorphismSubmodule G) :
    ((homogenizeLinearMap G f : homogeneousQuasimorphismSubmodule G) : G → ℝ) =
      homogenizeQuasimorphism f.val := rfl

/-- `homogenizeLinearMap G` acts as the identity on homogeneous quasimorphisms. -/
@[simp] theorem homogenizeLinearMap_apply_inclusion (φ : homogeneousQuasimorphismSubmodule G) :
    homogenizeLinearMap G ⟨φ.val, φ.property.1⟩ = φ :=
      Subtype.ext φ.property.homogenizeQuasimorphism_eq

/-- For `f ∈ QM(G)`, `homogenizeQuasimorphism f = 0` iff `f` is bounded (`Memℓp f ∞`). -/
theorem IsQuasimorphism.homogenizeQuasimorphism_eq_zero_iff_memℓp_infty {f : G → ℝ}
    (hf : IsQuasimorphism f) : homogenizeQuasimorphism f = 0 ↔ Memℓp f ∞ := by
  refine ⟨fun h0 ↦ memℓp_infty ⟨quasimorphismDefect f, ?_⟩, fun hb ↦ ?_⟩
  · rintro _ ⟨g, rfl⟩
    have hsub := hf.abs_homogenizeQuasimorphism_sub_le g
    rwa [h0, Pi.zero_apply, zero_sub, abs_neg, ← Real.norm_eq_abs] at hsub
  · let b' : ℓ^∞(G, ℝ) := ⟨f, hb⟩
    refine ((hf.exists_abs_sub_le_iff_eq_homogenizeQuasimorphism
      (homogeneousQuasimorphismSubmodule G).zero_mem).mp ⟨‖b'‖, fun g ↦ ?_⟩).symm
    simpa [b', Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero b' g

/-- The kernel of `homogenizeLinearMap G` is precisely `ℓ^∞(G, ℝ)`. -/
theorem mem_ker_homogenizeLinearMap_iff (f : quasimorphismSubmodule G) :
    f ∈ LinearMap.ker (homogenizeLinearMap G) ↔ Memℓp f.val ∞ :=
  (LinearMap.mem_ker.trans Subtype.ext_iff).trans
    f.property.homogenizeQuasimorphism_eq_zero_iff_memℓp_infty

/-- For `f ∈ QM(G)`, `f - homogenizeQuasimorphism f` is bounded (`Memℓp · ∞`). -/
theorem IsQuasimorphism.memℓp_sub_homogenizeQuasimorphism {f : G → ℝ} (hf : IsQuasimorphism f) :
    Memℓp (f - homogenizeQuasimorphism f) ∞ :=
  memℓp_infty ⟨quasimorphismDefect f, by
    rintro _ ⟨g, rfl⟩
    simpa [Real.norm_eq_abs, abs_sub_comm] using hf.abs_homogenizeQuasimorphism_sub_le g⟩

variable (G) in
/-- Canonical choice-free `ℝ`-linear direct-sum decomposition
`QM(G) ≃ₗ[ℝ] ℓ^∞(G, ℝ) × HQM(G)` sending `f ↦ (f - f̄, f̄)` with inverse `(b, φ) ↦ b + φ`. -/
noncomputable def quasimorphismDirectSumEquiv :
    quasimorphismSubmodule G ≃ₗ[ℝ] ℓ^∞(G, ℝ) × homogeneousQuasimorphismSubmodule G where
  toFun f :=
    (⟨f.val - homogenizeQuasimorphism f.val, f.property.memℓp_sub_homogenizeQuasimorphism⟩,
      homogenizeLinearMap G f)
  map_add' f₁ f₂ := by
    refine Prod.ext (lp.ext ?_) (map_add (homogenizeLinearMap G) f₁ f₂); ext g
    have hadd := congrFun (homogenizeQuasimorphism_add f₁.property f₂.property) g
    change (f₁.val g + f₂.val g) - homogenizeQuasimorphism (f₁.val + f₂.val) g =
      (f₁.val g - homogenizeQuasimorphism f₁.val g) + (f₂.val g - homogenizeQuasimorphism f₂.val g)
    rw [hadd, Pi.add_apply]; ring
  map_smul' c f := by
    refine Prod.ext (lp.ext ?_) (map_smul (homogenizeLinearMap G) c f); ext g
    have hsmul := congrFun (homogenizeQuasimorphism_smul c f.val) g
    change c * f.val g - homogenizeQuasimorphism (c • f.val) g =
      c * (f.val g - homogenizeQuasimorphism f.val g)
    rw [hsmul, Pi.smul_apply, smul_eq_mul]; ring
  invFun p := ⟨(p.1 : G →
    ℝ) + p.2.val, (isQuasimorphism_of_memℓp_infty (lp.memℓp p.1)).add p.2.property.1⟩
  left_inv f := by ext g; simp
  right_inv p := by
    have hb_qm : IsQuasimorphism (p.1 : G → ℝ) := isQuasimorphism_of_memℓp_infty (lp.memℓp p.1)
    have hb_hom : homogenizeQuasimorphism (p.1 : G → ℝ) = 0 :=
      hb_qm.homogenizeQuasimorphism_eq_zero_iff_memℓp_infty.mpr (lp.memℓp p.1)
    have hsum_hom : homogenizeQuasimorphism ((p.1 : G → ℝ) + p.2.val) = p.2.val := by
      rw [homogenizeQuasimorphism_add hb_qm p.2.property.1, hb_hom,
        p.2.property.homogenizeQuasimorphism_eq,
        zero_add]
    exact Prod.ext (lp.ext (by ext g; simp [hsum_hom])) (Subtype.ext hsum_hom)

/-- The bounded component of `quasimorphismDirectSumEquiv G f` evaluates to `f g - f̄ g`. -/
@[simp] theorem fst_quasimorphismDirectSumEquiv_apply (f : quasimorphismSubmodule G) (g : G) :
    (quasimorphismDirectSumEquiv G f).1 g = f.val g - homogenizeQuasimorphism f.val g := rfl

/-- The homogeneous component of `quasimorphismDirectSumEquiv G f` is
`homogenizeLinearMap G f`. -/
@[simp] theorem snd_quasimorphismDirectSumEquiv_apply (f : quasimorphismSubmodule G) :
    (quasimorphismDirectSumEquiv G f).2 = homogenizeLinearMap G f := rfl

/-- The underlying function of `(quasimorphismDirectSumEquiv G).symm p` is `p.1 + p.2`. -/
@[simp] theorem coe_quasimorphismDirectSumEquiv_symm_apply
    (p : ℓ^∞(G, ℝ) × homogeneousQuasimorphismSubmodule G) :
    ((quasimorphismDirectSumEquiv G).symm p : G → ℝ) = (p.1 : G → ℝ) + p.2.val := rfl

end Homogenization

section AbelianRigidity

variable {A : Type*} [CommGroup A]

/-- On an abelian group, every homogeneous quasimorphism satisfies `φ (x * y) = φ x + φ y`. -/
theorem IsHomogeneousQuasimorphism.map_mul_of_commGroup {φ : A → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) (x y : A) : φ (x * y) = φ x + φ y :=
  hφ.map_mul_of_commute (Commute.all x y)

/-- On an abelian group, every homogeneous quasimorphism has defect `0`. -/
theorem IsHomogeneousQuasimorphism.quasimorphismDefect_eq_zero_of_commGroup {φ : A → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) : quasimorphismDefect φ = 0 :=
  hφ.1.quasimorphismDefect_eq_zero_iff.mpr hφ.map_mul_of_commGroup

end AbelianRigidity

end Group
