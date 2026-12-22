/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Pointwise Open Maps and Openness of Algebra Multiplication

This module develops general Layer 3 theory for pointwise openness of maps (`IsOpenMapAt`) and
openness of the multiplication map `(a, b) ↦ a * b` in topological and normed algebras.

## Main declarations

* `IsOpenMapAt`: pointwise openness of `f : X → Y` at `x : X`, defined via
  `𝓝 (f x) ≤ Filter.map f (𝓝 x)`.
* `isOpenMapAt_def`, `isOpenMapAt_iff_nhds_le`, `isOpenMapAt_iff_forall_mem_nhds`,
  `isOpenMap_iff_forall_isOpenMapAt`, `IsOpenMap.isOpenMapAt`, `IsOpenMapAt.comp`,
  `Homeomorph.isOpenMapAt_comp_left`, `Homeomorph.isOpenMapAt_comp_right`,
  `Homeomorph.isOpenMapAt_iff`, `ContinuousLinearEquiv.isOpenMapAt_comp_left`,
  `ContinuousLinearEquiv.isOpenMapAt_comp_right`, `LinearIsometryEquiv.isOpenMapAt_comp_left`,
  `LinearIsometryEquiv.isOpenMapAt_comp_right`: basic neighborhood, composition, and topological
  and linear equivalence APIs for `IsOpenMapAt`.
* `isOpenMapAt_iff_ball`, `isOpenMapAt_prod_iff`, `isOpenMapAt_prod_iff_ball`,
  `isOpenMapAt_mul_iff`, `isOpenMapAt_mul_iff_ball`: neighborhood, metric-ball, product, and
  pointwise set-product characterizations of `IsOpenMapAt`.
* `mul_symm_eq_zero_of_isOpenMapAt_mul`, `not_isOpenMapAt_mul_of_mul_eq_zero_of_mul_ne_zero`,
  `not_isOpenMap_mul_of_exists_mul_eq_zero_mul_ne_zero`: direct-finiteness
  (`IsDedekindFiniteMonoid`) obstruction to open multiplication in Hausdorff topological algebras
  over nontrivially normed fields.
* `Matrix.exists_mul_eq_zero_and_mul_ne_zero`, `Matrix.not_isOpenMapAt_mul_single`,
  `Matrix.not_isOpenMap_mul`, `Matrix.not_isOpenMap_mul_fin`,
  `Matrix.not_isOpenMap_mul_complex`, `Matrix.not_isOpenMap_mul_fin_complex`,
  `Matrix.not_isOpenMap_mul_fin_two_complex`: non-openness of multiplication in matrix algebras of
  size at least `2` over nontrivial stably finite Hausdorff topological algebras.
* `NormedField.isOpenMapAt_mul`, `NormedField.isOpenMap_mul`, `Complex.isOpenMapAt_mul`,
  `isOpenMap_mul_complex`: positive openness of multiplication on nontrivially normed fields and
  `ℂ`.

## References

* Felipe I. Flores, *The convolution product is generally not an open map*, arXiv:2610.38722
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise

/-! ### Pointwise openness of maps -/

section TopologicalSpace

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

/-- A map `f : X → Y` between topological spaces is **open at `x : X`** if every neighborhood of `x`
maps to a neighborhood of `f x`, i.e., `𝓝 (f x) ≤ Filter.map f (𝓝 x)`. -/
def IsOpenMapAt (f : X → Y) (x : X) : Prop :=
  𝓝 (f x) ≤ map f (𝓝 x)

theorem isOpenMapAt_def {f : X → Y} {x : X} :
    IsOpenMapAt f x = (𝓝 (f x) ≤ map f (𝓝 x)) :=
  rfl

@[grind =]
theorem isOpenMapAt_iff_nhds_le {f : X → Y} {x : X} :
    IsOpenMapAt f x ↔ 𝓝 (f x) ≤ map f (𝓝 x) :=
  Iff.rfl

/-- A map `f` is open at `x` if and only if the image of every neighborhood of `x` is a
neighborhood of `f x`. -/
theorem isOpenMapAt_iff_forall_mem_nhds {f : X → Y} {x : X} :
    IsOpenMapAt f x ↔ ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x) := by
  rw [isOpenMapAt_iff_nhds_le]
  refine ⟨fun h U hU ↦ h (image_mem_map hU), fun h V hV ↦ ?_⟩
  exact mem_of_superset (h _ (mem_map.mp hV)) (image_preimage_subset f V)

/-- A map `f` is globally open if and only if `f` is open at every point `x`. -/
theorem isOpenMap_iff_forall_isOpenMapAt {f : X → Y} :
    IsOpenMap f ↔ ∀ x, IsOpenMapAt f x :=
  isOpenMap_iff_nhds_le

/-- Every globally open map is pointwise open at every point. -/
theorem IsOpenMap.isOpenMapAt {f : X → Y} (hf : IsOpenMap f) (x : X) :
    IsOpenMapAt f x :=
  hf.nhds_le x

namespace IsOpenMapAt

/-- The identity map is open at every point. -/
protected theorem id (x : X) : IsOpenMapAt (@id X) x :=
  IsOpenMap.id.isOpenMapAt x

/-- If `f` is open at `x`, the image of every neighborhood of `x` is a neighborhood of `f x`. -/
theorem image_mem_nhds {f : X → Y} {x : X} (hf : IsOpenMapAt f x) {U : Set X} (hU : U ∈ 𝓝 x) :
    f '' U ∈ 𝓝 (f x) :=
  isOpenMapAt_iff_forall_mem_nhds.mp hf U hU

/-- If `f` is both continuous and open at `x`, then `Filter.map f (𝓝 x) = 𝓝 (f x)`. -/
theorem map_nhds_eq {f : X → Y} {x : X} (hf : IsOpenMapAt f x) (hcont : ContinuousAt f x) :
    map f (𝓝 x) = 𝓝 (f x) :=
  le_antisymm hcont hf

/-- Pointwise openness is closed under composition. -/
theorem comp {g : Y → Z} {f : X → Y} {x : X} (hg : IsOpenMapAt g (f x)) (hf : IsOpenMapAt f x) :
    IsOpenMapAt (g ∘ f) x := by
  rw [isOpenMapAt_iff_nhds_le, ← map_map]
  exact hg.trans (map_mono hf)

end IsOpenMapAt

/-- Post-composing with an open embedding preserves `IsOpenMapAt`. -/
theorem Topology.IsOpenEmbedding.isOpenMapAt_comp_left {g : Y → Z} (hg : IsOpenEmbedding g)
    {f : X → Y} {x : X} :
    IsOpenMapAt (g ∘ f) x ↔ IsOpenMapAt f x := by
  rw [isOpenMapAt_iff_nhds_le, isOpenMapAt_iff_nhds_le, Function.comp_apply, ← hg.map_nhds_eq,
    ← map_map, map_le_map_iff hg.injective]

/-- Every open embedding is pointwise open at every point. -/
theorem Topology.IsOpenEmbedding.isOpenMapAt {f : X → Y} (hf : IsOpenEmbedding f) (x : X) :
    IsOpenMapAt f x :=
  hf.isOpenMap.isOpenMapAt x

/-- Every homeomorphism is pointwise open at every point. -/
theorem Homeomorph.isOpenMapAt (e : X ≃ₜ Y) (x : X) : IsOpenMapAt e x :=
  e.isOpenMap.isOpenMapAt x

/-- Post-composing with a homeomorphism preserves `IsOpenMapAt`. -/
@[simp]
theorem Homeomorph.isOpenMapAt_comp_left (e : Y ≃ₜ Z) {f : X → Y} {x : X} :
    IsOpenMapAt (e ∘ f) x ↔ IsOpenMapAt f x :=
  e.isOpenEmbedding.isOpenMapAt_comp_left

/-- Pre-composing with a homeomorphism transforms `IsOpenMapAt` via `e x`. -/
@[simp]
theorem Homeomorph.isOpenMapAt_comp_right (e : X ≃ₜ Y) {g : Y → Z} {x : X} :
    IsOpenMapAt (g ∘ e) x ↔ IsOpenMapAt g (e x) := by
  rw [isOpenMapAt_iff_nhds_le, isOpenMapAt_iff_nhds_le, Function.comp_apply, ← map_map,
    e.map_nhds_eq]

/-- Conjugating a map by homeomorphisms preserves `IsOpenMapAt`. -/
theorem Homeomorph.isOpenMapAt_iff (e₁ : X ≃ₜ Y) (e₂ : Z ≃ₜ W) {f : Y → Z} {x : X} :
    IsOpenMapAt (e₂ ∘ f ∘ e₁) x ↔ IsOpenMapAt f (e₁ x) := by
  rw [Homeomorph.isOpenMapAt_comp_left, Homeomorph.isOpenMapAt_comp_right]

/-- For a binary map `f : X × Y → Z`, pointwise openness at `(x, y)` is equivalent to every pair of
neighborhoods `U ∈ 𝓝 x` and `V ∈ 𝓝 y` having `Set.image2 (Function.curry f) U V ∈ 𝓝 (f (x, y))`. -/
theorem isOpenMapAt_prod_iff {f : X × Y → Z} {x : X} {y : Y} :
    IsOpenMapAt f (x, y) ↔
      ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 y, image2 (Function.curry f) U V ∈ 𝓝 (f (x, y)) := by
  rw [isOpenMapAt_iff_forall_mem_nhds]
  refine ⟨fun h U hU V hV ↦ ?_, fun h S hS ↦ ?_⟩
  · rw [← image_prod]
    exact h (U ×ˢ V) (prod_mem_nhds hU hV)
  · obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hS
    refine mem_of_superset (h U hU V hV) ?_
    rw [← image_prod]
    exact image_mono hUV

end TopologicalSpace

/-! ### Continuous linear and linear isometric equivalence invariance -/

section LinearEquiv

variable {𝕜₁ 𝕜₂ : Type*} [Semiring 𝕜₁] [Semiring 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} {σ' : 𝕜₂ →+* 𝕜₁}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜₁ E]
  {F : Type*} [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜₂ F]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every continuous linear equivalence is pointwise open at every point. -/
theorem ContinuousLinearEquiv.isOpenMapAt (e : E ≃SL[σ] F) (x : E) : IsOpenMapAt e x :=
  e.toHomeomorph.isOpenMapAt x

/-- Post-composing with a continuous linear equivalence preserves `IsOpenMapAt`. -/
@[simp]
theorem ContinuousLinearEquiv.isOpenMapAt_comp_left (e : E ≃SL[σ] F) {f : X → E} {x : X} :
    IsOpenMapAt (e ∘ f) x ↔ IsOpenMapAt f x :=
  e.toHomeomorph.isOpenMapAt_comp_left

/-- Pre-composing with a continuous linear equivalence transforms `IsOpenMapAt` via `e x`. -/
@[simp]
theorem ContinuousLinearEquiv.isOpenMapAt_comp_right (e : E ≃SL[σ] F) {g : F → Y} {x : E} :
    IsOpenMapAt (g ∘ e) x ↔ IsOpenMapAt g (e x) :=
  e.toHomeomorph.isOpenMapAt_comp_right

end LinearEquiv

section LinearIsometryEquiv

variable {𝕜₁ 𝕜₂ : Type*} [Semiring 𝕜₁] [Semiring 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} {σ' : 𝕜₂ →+* 𝕜₁}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {E : Type*} [SeminormedAddCommGroup E] [Module 𝕜₁ E]
  {F : Type*} [SeminormedAddCommGroup F] [Module 𝕜₂ F]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every linear isometric equivalence is pointwise open at every point. -/
theorem LinearIsometryEquiv.isOpenMapAt (e : E ≃ₛₗᵢ[σ] F) (x : E) : IsOpenMapAt e x :=
  e.toHomeomorph.isOpenMapAt x

/-- Post-composing with a linear isometric equivalence preserves `IsOpenMapAt`. -/
@[simp]
theorem LinearIsometryEquiv.isOpenMapAt_comp_left (e : E ≃ₛₗᵢ[σ] F) {f : X → E} {x : X} :
    IsOpenMapAt (e ∘ f) x ↔ IsOpenMapAt f x :=
  e.toHomeomorph.isOpenMapAt_comp_left

/-- Pre-composing with a linear isometric equivalence transforms `IsOpenMapAt` via `e x`. -/
@[simp]
theorem LinearIsometryEquiv.isOpenMapAt_comp_right (e : E ≃ₛₗᵢ[σ] F) {g : F → Y} {x : E} :
    IsOpenMapAt (g ∘ e) x ↔ IsOpenMapAt g (e x) :=
  e.toHomeomorph.isOpenMapAt_comp_right

end LinearIsometryEquiv

/-! ### Pseudo-metric and multiplication characterizations -/

section PseudoMetricSpace

/-- On a pseudo-metric domain, `f` is open at `x` if and only if the image of every open ball
`Metric.ball x r` (`r > 0`) is a neighborhood of `f x`. -/
theorem isOpenMapAt_iff_ball {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} :
    IsOpenMapAt f x ↔ ∀ r > 0, f '' ball x r ∈ 𝓝 (f x) := by
  rw [isOpenMapAt_iff_forall_mem_nhds]
  refine ⟨fun h r hr ↦ h _ (ball_mem_nhds x hr), fun h U hU ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  exact mem_of_superset (h r hr) (image_mono hsub)

/-- For a binary map on a product of pseudo-metric spaces, openness at `(x, y)` is equivalent to
`Set.image2 (Function.curry f) (Metric.ball x r) (Metric.ball y s) ∈ 𝓝 (f (x, y))` for all
`r > 0` and `s > 0`. -/
theorem isOpenMapAt_prod_iff_ball {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [TopologicalSpace Z] {f : X × Y → Z} {x : X} {y : Y} :
    IsOpenMapAt f (x, y) ↔
      ∀ r > 0, ∀ s > 0, image2 (Function.curry f) (ball x r) (ball y s) ∈ 𝓝 (f (x, y)) := by
  rw [isOpenMapAt_prod_iff]
  refine ⟨fun h r hr s hs ↦ h _ (ball_mem_nhds x hr) _ (ball_mem_nhds y hs),
    fun h U hU V hV ↦ ?_⟩
  obtain ⟨r, hr, hUr⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s, hs, hVs⟩ := Metric.mem_nhds_iff.mp hV
  exact mem_of_superset (h r hr s hs) (image2_subset hUr hVs)

/-- Pointwise openness of multiplication `(p.1 * p.2)` at `(a, b)` is equivalent to the pointwise
set product `U * V` being a neighborhood of `a * b` for all `U ∈ 𝓝 a` and `V ∈ 𝓝 b`. -/
theorem isOpenMapAt_mul_iff {A : Type*} [TopologicalSpace A] [Mul A] {a b : A} :
    IsOpenMapAt (fun p : A × A ↦ p.1 * p.2) (a, b) ↔
      ∀ U ∈ 𝓝 a, ∀ V ∈ 𝓝 b, U * V ∈ 𝓝 (a * b) :=
  isOpenMapAt_prod_iff

/-- On a pseudo-metric space with multiplication, openness of `(p.1 * p.2)` at `(a, b)` is
equivalent to `Metric.ball a r * Metric.ball b s ∈ 𝓝 (a * b)` for all `r > 0` and `s > 0`. -/
theorem isOpenMapAt_mul_iff_ball {A : Type*} [PseudoMetricSpace A] [Mul A] {a b : A} :
    IsOpenMapAt (fun p : A × A ↦ p.1 * p.2) (a, b) ↔
      ∀ r > 0, ∀ s > 0, ball a r * ball b s ∈ 𝓝 (a * b) :=
  isOpenMapAt_prod_iff_ball

end PseudoMetricSpace

/-! ### Direct finiteness obstruction to open multiplication -/

section DedekindFinite

/-- In a directly finite (`IsDedekindFiniteMonoid`) Hausdorff topological algebra over a
nontrivially normed field `𝕜`, zero products are reversible at every point where multiplication is
pointwise open: if `a * b = 0` and `(x, y) ↦ x * y` is open at `(a, b)`, then `b * a = 0`. -/
theorem mul_symm_eq_zero_of_isOpenMapAt_mul (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {A : Type*} [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [T2Space A]
    [ContinuousMul A] [ContinuousSMul 𝕜 A] [IsDedekindFiniteMonoid A]
    {a b : A} (hab : a * b = 0)
    (hopen : IsOpenMapAt (fun p : A × A ↦ p.1 * p.2) (a, b)) :
    b * a = 0 := by
  by_contra hba
  have h0ba : (0 : A) ≠ b * a := Ne.symm hba
  obtain ⟨W₀, W₁, hW₀, hW₁, h0W₀, hbaW₁, hdisj⟩ := t2_separation h0ba
  have hswap : Continuous (fun p : A × A ↦ p.2 * p.1) := continuous_snd.mul continuous_fst
  have hmem_prod : (fun p : A × A ↦ p.2 * p.1) ⁻¹' W₁ ∈ 𝓝 (a, b) :=
    hswap.continuousAt (hW₁.mem_nhds hbaW₁)
  obtain ⟨U, hU, V, hV, hUV_sub⟩ := mem_nhds_prod_iff.mp hmem_prod
  have hUV_nhds : U * V ∈ 𝓝 (0 : A) := by
    simpa [hab] using isOpenMapAt_mul_iff.mp hopen U hU V hV
  have hinter : U * V ∩ W₀ ∈ 𝓝 (0 : A) := Filter.inter_mem hUV_nhds (hW₀.mem_nhds h0W₀)
  have hsmul : Continuous (fun c : 𝕜 ↦ c • (1 : A)) := continuous_id.smul continuous_const
  have hsmul_nhds : (fun c : 𝕜 ↦ c • (1 : A)) ⁻¹' (U * V ∩ W₀) ∈ 𝓝 (0 : 𝕜) := by
    apply hsmul.continuousAt
    simpa using hinter
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hsmul_nhds
  obtain ⟨c, hc_pos, hc_lt⟩ := NormedField.exists_norm_lt 𝕜 hr
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hc_mem : c • (1 : A) ∈ U * V ∩ W₀ := by
    apply hball
    simpa [dist_zero_right] using hc_lt
  obtain ⟨hUV_mem, hcW₀⟩ := hc_mem
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_mul.mp hUV_mem
  have hxy_one : x * (c⁻¹ • y) = 1 := by
    rw [mul_smul_comm, hxy, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hyx_one : (c⁻¹ • y) * x = 1 := mul_eq_one_symm hxy_one
  have hyx_eq : y * x = c • (1 : A) := by
    calc
      y * x = c • (c⁻¹ • (y * x)) := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      _ = c • ((c⁻¹ • y) * x) := by rw [smul_mul_assoc]
      _ = c • (1 : A) := by rw [hyx_one]
  have hyxW₁ : y * x ∈ W₁ := hUV_sub (Set.mk_mem_prod hx hy)
  have hyxW₀ : y * x ∈ W₀ := hyx_eq ▸ hcW₀
  exact Set.disjoint_left.mp hdisj hyxW₀ hyxW₁

/-- Contrapositive of `mul_symm_eq_zero_of_isOpenMapAt_mul`: if `a * b = 0` and `b * a ≠ 0` in a
directly finite Hausdorff topological `𝕜`-algebra, then multiplication is not open at `(a, b)`. -/
theorem not_isOpenMapAt_mul_of_mul_eq_zero_of_mul_ne_zero (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {A : Type*} [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [T2Space A]
    [ContinuousMul A] [ContinuousSMul 𝕜 A] [IsDedekindFiniteMonoid A]
    {a b : A} (hab : a * b = 0) (hba : b * a ≠ 0) :
    ¬ IsOpenMapAt (fun p : A × A ↦ p.1 * p.2) (a, b) :=
  fun hopen ↦ hba (mul_symm_eq_zero_of_isOpenMapAt_mul 𝕜 hab hopen)

/-- If a directly finite Hausdorff topological `𝕜`-algebra contains elements `a, b` with
`a * b = 0` and `b * a ≠ 0`, then multiplication `(x, y) ↦ x * y` is not an open map. -/
theorem not_isOpenMap_mul_of_exists_mul_eq_zero_mul_ne_zero (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
    [TopologicalSpace A] [T2Space A] [ContinuousMul A] [ContinuousSMul 𝕜 A]
    [IsDedekindFiniteMonoid A] (h : ∃ a b : A, a * b = 0 ∧ b * a ≠ 0) :
    ¬ IsOpenMap (fun p : A × A ↦ p.1 * p.2) := by
  obtain ⟨a, b, hab, hba⟩ := h
  intro hopen
  exact not_isOpenMapAt_mul_of_mul_eq_zero_of_mul_ne_zero 𝕜 hab hba (hopen.isOpenMapAt (a, b))

end DedekindFinite

/-! ### Non-openness of multiplication in matrix algebras of size at least 2 -/

namespace Matrix

/-- Over any nontrivial semiring `R` and finite index type `n` with `2 ≤ Fintype.card n`, there
exist elementary matrices `a, b : Matrix n n R` such that `a * b = 0` and `b * a ≠ 0`. -/
theorem exists_mul_eq_zero_and_mul_ne_zero {n R : Type*} [Fintype n]
    [Semiring R] [Nontrivial R] (hn : 2 ≤ Fintype.card n) :
    ∃ a b : Matrix n n R, a * b = 0 ∧ b * a ≠ 0 := by
  classical
  have hone : 1 < Fintype.card n := by omega
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hone
  refine ⟨single i i 1, single j i 1, single_mul_single_of_ne (1 : R) i i j hij 1, ?_⟩
  rw [single_mul_single_same, mul_one]
  intro hzero
  exact one_ne_zero (α := R) (by simpa using congr($hzero j i))

/-- For distinct indices `i ≠ j` in a finite index type `n` and a nontrivial stably finite
Hausdorff topological `𝕜`-algebra `R`, matrix multiplication on `Matrix n n R` fails to be open at
`(Matrix.single i i 1, Matrix.single j i 1)`. -/
theorem not_isOpenMapAt_mul_single (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [Algebra 𝕜 R]
    [TopologicalSpace R] [T2Space R] [ContinuousAdd R] [ContinuousMul R] [ContinuousSMul 𝕜 R]
    [Nontrivial R] [IsStablyFiniteRing R] {i j : n} (hij : i ≠ j) :
    ¬ IsOpenMapAt (fun p : Matrix n n R × Matrix n n R ↦ p.1 * p.2)
        (single i i 1, single j i 1) := by
  apply not_isOpenMapAt_mul_of_mul_eq_zero_of_mul_ne_zero 𝕜
  · exact single_mul_single_of_ne (1 : R) i i j hij (1 : R)
  · rw [single_mul_single_same, mul_one]
    intro hzero
    exact one_ne_zero (α := R) (by simpa using congr($hzero j i))

/-- Over any nontrivial stably finite Hausdorff topological `𝕜`-algebra `R` (where `𝕜` is a
nontrivially normed field), multiplication on `Matrix n n R` is not an open map whenever
`2 ≤ Fintype.card n`. -/
theorem not_isOpenMap_mul (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {n R : Type*} [Fintype n] [Ring R] [Algebra 𝕜 R]
    [TopologicalSpace R] [T2Space R] [ContinuousAdd R] [ContinuousMul R] [ContinuousSMul 𝕜 R]
    [Nontrivial R] [IsStablyFiniteRing R] (hn : 2 ≤ Fintype.card n) :
    ¬ IsOpenMap (fun p : Matrix n n R × Matrix n n R ↦ p.1 * p.2) := by
  classical
  exact
    not_isOpenMap_mul_of_exists_mul_eq_zero_mul_ne_zero 𝕜 (exists_mul_eq_zero_and_mul_ne_zero hn)

/-- Over any nontrivial stably finite Hausdorff topological `𝕜`-algebra `R`, multiplication on
`Matrix (Fin d) (Fin d) R` is not an open map whenever `2 ≤ d`. -/
theorem not_isOpenMap_mul_fin (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {R : Type*} [Ring R] [Algebra 𝕜 R]
    [TopologicalSpace R] [T2Space R] [ContinuousAdd R] [ContinuousMul R] [ContinuousSMul 𝕜 R]
    [Nontrivial R] [IsStablyFiniteRing R] {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsOpenMap (fun p : Matrix (Fin d) (Fin d) R × Matrix (Fin d) (Fin d) R ↦ p.1 * p.2) :=
  not_isOpenMap_mul 𝕜 (by simpa using hd)

/-- Multiplication on `Matrix n n ℂ` is not an open map whenever `2 ≤ Fintype.card n`. -/
theorem not_isOpenMap_mul_complex {n : Type*} [Fintype n] (hn : 2 ≤ Fintype.card n) :
    ¬ IsOpenMap (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ p.1 * p.2) :=
  not_isOpenMap_mul ℂ hn

/-- Multiplication on `Matrix (Fin d) (Fin d) ℂ` is not an open map whenever `2 ≤ d`. -/
theorem not_isOpenMap_mul_fin_complex {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsOpenMap (fun p : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦ p.1 * p.2) :=
  not_isOpenMap_mul_fin ℂ hd

/-- Concrete `[Nontrivial]` negative witness: multiplication on `Matrix (Fin 2) (Fin 2) ℂ` is not
an open map. -/
theorem not_isOpenMap_mul_fin_two_complex :
    ¬ IsOpenMap (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦ p.1 * p.2) :=
  not_isOpenMap_mul_fin_complex (le_refl 2)

end Matrix

/-! ### Positive openness of multiplication on nontrivially normed fields -/

namespace NormedField

/-- On any nontrivially normed field `𝕜`, multiplication `(x, y) ↦ x * y` is pointwise open at
every pair `(a, b) : 𝕜 × 𝕜`. -/
theorem isOpenMapAt_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] (a b : 𝕜) :
    IsOpenMapAt (fun p : 𝕜 × 𝕜 ↦ p.1 * p.2) (a, b) := by
  rw [isOpenMapAt_mul_iff_ball]
  intro r hr s hs
  by_cases hb : b ≠ 0
  · have hrad : 0 < r * ‖b‖ := mul_pos hr (norm_pos_iff.mpr hb)
    refine mem_of_superset (ball_mem_nhds (a * b) hrad) ?_
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    refine ⟨z * b⁻¹, ?_, b, mem_ball_self hs, inv_mul_cancel_right₀ hb z⟩
    rw [mem_ball, dist_eq_norm]
    have hsub : z * b⁻¹ - a = (z - a * b) * b⁻¹ := by
      rw [sub_mul, mul_inv_cancel_right₀ hb]
    rw [hsub, norm_mul, norm_inv]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hb)).mpr hz
  · push Not at hb
    subst hb
    by_cases ha : a ≠ 0
    · have hrad : 0 < ‖a‖ * s := mul_pos (norm_pos_iff.mpr ha) hs
      refine mem_of_superset (ball_mem_nhds (a * 0) hrad) ?_
      intro z hz
      rw [mul_zero, mem_ball, dist_zero_right] at hz
      refine ⟨a, mem_ball_self hr, a⁻¹ * z, ?_, mul_inv_cancel_left₀ ha z⟩
      rw [mem_ball, dist_zero_right, norm_mul, norm_inv, inv_mul_eq_div]
      exact (div_lt_iff₀' (norm_pos_iff.mpr ha)).mpr hz
    · push Not at ha
      subst ha
      obtain ⟨c, hc_pos, hc_lt⟩ := NormedField.exists_norm_lt 𝕜 hr
      have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
      have hrad : 0 < ‖c‖ * s := mul_pos hc_pos hs
      refine mem_of_superset (ball_mem_nhds (0 * 0) hrad) ?_
      intro z hz
      rw [mul_zero, mem_ball, dist_zero_right] at hz
      refine ⟨c, ?_, c⁻¹ * z, ?_, mul_inv_cancel_left₀ hc_ne z⟩
      · simpa [mem_ball, dist_zero_right] using hc_lt
      · rw [mem_ball, dist_zero_right, norm_mul, norm_inv, inv_mul_eq_div]
        exact (div_lt_iff₀' hc_pos).mpr hz

/-- On any nontrivially normed field `𝕜`, multiplication `(x, y) ↦ x * y` is an open map. -/
theorem isOpenMap_mul (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    IsOpenMap (fun p : 𝕜 × 𝕜 ↦ p.1 * p.2) :=
  isOpenMap_iff_forall_isOpenMapAt.mpr fun p ↦ isOpenMapAt_mul p.1 p.2

end NormedField

namespace Complex

/-- Multiplication on `ℂ` is pointwise open at every pair `(z, w) : ℂ × ℂ`. -/
theorem isOpenMapAt_mul (z w : ℂ) : IsOpenMapAt (fun p : ℂ × ℂ ↦ p.1 * p.2) (z, w) :=
  NormedField.isOpenMapAt_mul z w

end Complex

/-- Concrete `[Nontrivial]` positive witness: multiplication `(z, w) ↦ z * w` on `ℂ` is an open
map. -/
theorem isOpenMap_mul_complex : IsOpenMap (fun p : ℂ × ℂ ↦ p.1 * p.2) :=
  NormedField.isOpenMap_mul ℂ
