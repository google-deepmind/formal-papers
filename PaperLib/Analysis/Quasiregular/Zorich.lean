module

public import PaperLib.Analysis.Quasiregular.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spatial Zorich Maps: Reflection Group, Beam Folding, and Strong Automorphy

This module constructs spatial Zorich maps $\mathcal{Z}_h : \mathbb{R}^3 \to
\mathbb{R}^3 \setminus \{0\}$ from an orientation-preserving bi-Lipschitz hemisphere map
$h : [-1, 1]^2 \to S^2_+$ with $h(0, 0) = (0, 0, 1)$ (`ZorichBaseMap`), following S. Rickman
(*Quasiregular Mappings*, Springer 1993, I.3.3) and T. Iwaniec and G. Martin (*Geometric Function
Theory and Non-linear Analysis*, Oxford Univ. Press 2001, §6.5.4).

We define the horizontal odd-plane reflections `zorichReflect`, the even-reflection automorphism
group `zorichGroup`, the $1$-Lipschitz triangle wave `zorichFold1D` and checkerboard parity
`zorichParity`, and the spatial Zorich map `zorichMap h`. We establish beam evaluations, odd-plane
reflection symmetry, strong automorphy with respect to `zorichGroup`, horizontal periods
$(4, 0, 0)$ and $(0, 4, 0)$, and surjectivity onto $\mathbb{R}^3 \setminus \{0\}$. Regularity,
openness, local Lipschitz lifting, and analytic quasiregularity are established in
`PaperLib.Analysis.Quasiregular.ZorichRegularity`, and uniformly quasiregular power maps are
developed in `PaperLib.Analysis.Quasiregular.ZorichPower`.

## Main declarations

- `MeasureTheory.zorichReflect`, `MeasureTheory.zorichGroup`: horizontal affine reflections and the
  even-reflection Zorich automorphism group on $\mathbb{R}^3$.
- `MeasureTheory.zorichSquare`, `MeasureTheory.upperHemisphere`, `MeasureTheory.equatorCircle`,
  `MeasureTheory.det3`, `MeasureTheory.reflectZ`, `MeasureTheory.ZorichBaseMap`: geometric carriers
  and orientation-preserving bi-Lipschitz hemisphere base maps.
- `MeasureTheory.zorichBeamIdx`, `MeasureTheory.zorichFold1D`, `MeasureTheory.zorichParity`,
  `MeasureTheory.zorichFold2D`, `MeasureTheory.zorichUnit`, `MeasureTheory.zorichMap`,
  `MeasureTheory.zorichDilatation`, `MeasureTheory.zorichPowerDilatation`,
  `MeasureTheory.zorichBranchSet`: 1D/2D beam folding, the spatial Zorich map $\mathcal{Z}_h$,
  dilatation constants, and branch set.
- `MeasureTheory.zorichMap_eq_on_beam`, `MeasureTheory.norm_zorichMap`,
  `MeasureTheory.zorichMap_ne_zero`, `MeasureTheory.zorichMap_zaxis`,
  `MeasureTheory.zorichMap_add_z`, `MeasureTheory.zorichMap_reflect_odd`,
  `MeasureTheory.zorichMap_comp_zorichGroup`, `MeasureTheory.zorichMap_eq_iff_exists_zorichGroup`,
  `MeasureTheory.zorichMap_periodic_x`, `MeasureTheory.zorichMap_periodic_y`,
  `MeasureTheory.surjOn_zorichMap`: strong automorphy, symmetries, and surjectivity onto
  $\mathbb{R}^3 \setminus \{0\}$.

## References

* Jack Burkart, Alastair N. Fletcher, Daniel A. Nicks, *Interpolating quasiregular power
  mappings*, arXiv:2411.10190 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Module Set Topology
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma neg_one_zpow_sq (k : ℤ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul]
  simpa [mul_comm] using (Even.neg_one_zpow (n := 2 * k) ⟨k, by ring⟩ : (-1 : ℝ) ^ (2 * k) = 1)

private lemma abs_neg_one_zpow (k : ℤ) : |(-1 : ℝ) ^ k| = 1 := by
  rw [abs_zpow, abs_neg, abs_one, one_zpow]

private lemma neg_one_zpow_add_one (k : ℤ) : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one]

private lemma neg_one_zpow_add_two (k : ℤ) : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

private lemma neg_one_zpow_odd_sub {n : ℤ} (hn : Odd n) (k : ℤ) :
    (-1 : ℝ) ^ (n - k) = -((-1 : ℝ) ^ k) := by
  obtain ⟨q, rfl⟩ := hn
  have h1 : (2 * q + 1 - k : ℤ) = (2 * (q - k) + 1) + k := by ring
  rw [h1, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), Odd.neg_one_zpow ⟨q - k, rfl⟩, neg_one_mul]

private lemma det_diag_fin3 {T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (d : Fin 3 → ℝ) (hT : ∀ (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), T x i = d i * x i) :
    T.det = d 0 * d 1 * d 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change (T (EuclideanSpace.basisFun (Fin 3) ℝ j)) i = _
    rw [hT, EuclideanSpace.basisFun_apply]
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, Fin.prod_univ_three]

end Helpers

section ZorichGroup

/-- Affine reflection of $\mathbb{R}^3$ across the vertical plane $\{x_i = a\}$ ($i \in \{0, 1\}$),
mapping $x_i \mapsto 2a - x_i$ and fixing the other two coordinates. -/
noncomputable def zorichReflect (i : Fin 2) (a : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  AffineIsometryEquiv.mk'
    (fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ if j = i.castSucc then 2 * a - x j else x j)
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ if j = i.castSucc then -x j else x j
      invFun := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ if j = i.castSucc then -x j else x j
      left_inv := fun x ↦ by ext j; by_cases hj : j = i.castSucc <;> simp [hj]
      right_inv := fun x ↦ by ext j; by_cases hj : j = i.castSucc <;> simp [hj]
      map_add' := fun x y ↦ by ext j; by_cases hj : j = i.castSucc <;> simp [hj]; ring
      map_smul' := fun c x ↦ by ext j; by_cases hj : j = i.castSucc <;> simp [hj]
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = i.castSucc <;> simp [hj] }
    0 fun x ↦ by
      ext j
      change (if j = i.castSucc then 2 * a - x j else x j) =
        (if j = i.castSucc then -(x j - 0) else x j - 0) +
          (if j = i.castSucc then 2 * a - 0 else 0)
      by_cases hj : j = i.castSucc <;> simp [hj]; ring

/-- Coordinate formula for `MeasureTheory.zorichReflect`. -/
@[simp] lemma zorichReflect_apply (i : Fin 2) (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    zorichReflect i a x j = if j = i.castSucc then 2 * a - x j else x j := rfl

/-- Every horizontal reflection `MeasureTheory.zorichReflect i a` is an involution. -/
theorem zorichReflect_involutive (i : Fin 2) (a : ℝ) :
    Function.Involutive (zorichReflect i a) := fun x ↦ by
  ext j
  by_cases hj : j = i.castSucc <;> simp [hj]

/-- Every horizontal reflection `MeasureTheory.zorichReflect i a` is its own inverse. -/
@[simp] theorem zorichReflect_symm (i : Fin 2) (a : ℝ) :
    (zorichReflect i a).symm = zorichReflect i a :=
  AffineIsometryEquiv.ext fun x ↦
    (zorichReflect i a).symm_apply_eq.mpr (zorichReflect_involutive i a x).symm

/-- Every horizontal reflection preserves the third coordinate $x_3$. -/
theorem zorichReflect_z (i : Fin 2) (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    zorichReflect i a x 2 = x 2 := by
  rw [zorichReflect_apply]
  have hne : (2 : Fin 3) ≠ i.castSucc := by fin_cases i <;> decide
  simp [hne]

/-- Scaling intertwines horizontal reflections:
$d \cdot R_{\{x_i = a\}}(x) = R_{\{x_i = da\}}(d \cdot x)$. -/
theorem smul_zorichReflect (i : Fin 2) (d a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    d • zorichReflect i a x = zorichReflect i (d * a) (d • x) := by
  ext j
  change d * zorichReflect i a x j = zorichReflect i (d * a) (d • x) j
  by_cases hj : j = i.castSucc
  · simp only [zorichReflect_apply, hj, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]; ring
  · simp [hj]

/-- The Zorich automorphism group $G \le \mathrm{Isom}(\mathbb{R}^3)$, generated by products of two
horizontal reflections across odd-integer coordinate planes $\{x_i = m\}$ and $\{x_j = n\}$. -/
noncomputable def zorichGroup :
    Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  Subgroup.closure
    {R | ∃ (i j : Fin 2) (m n : ℤ), Odd m ∧ Odd n ∧ R = zorichReflect i m * zorichReflect j n}

/-- Every product of two odd-plane horizontal reflections lies in `MeasureTheory.zorichGroup`. -/
theorem mem_zorichGroup_mul_reflect {i j : Fin 2} {m n : ℤ} (hm : Odd m) (hn : Odd n) :
    zorichReflect i m * zorichReflect j n ∈ zorichGroup :=
  Subgroup.subset_closure ⟨i, j, m, n, hm, hn, rfl⟩

/-- Horizontal translation by $(4, 0, 0)$ belongs to `MeasureTheory.zorichGroup`. -/
theorem mem_zorichGroup_translate_x :
    AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![4, 0, 0]) ∈
      zorichGroup := by
  have heq :
      AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![4, 0, 0]) =
        zorichReflect 0 (1 : ℤ) * zorichReflect 0 (-1 : ℤ) := by
    ext x j
    fin_cases j <;> simp [AffineIsometryEquiv.coe_mul]; ring
  rw [heq]
  exact mem_zorichGroup_mul_reflect (by decide : Odd (1 : ℤ)) (by decide : Odd (-1 : ℤ))

/-- Horizontal translation by $(0, 4, 0)$ belongs to `MeasureTheory.zorichGroup`. -/
theorem mem_zorichGroup_translate_y :
    AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![0, 4, 0]) ∈
      zorichGroup := by
  have heq :
      AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![0, 4, 0]) =
        zorichReflect 1 (1 : ℤ) * zorichReflect 1 (-1 : ℤ) := by
    ext x j
    fin_cases j <;> simp [AffineIsometryEquiv.coe_mul]; ring
  rw [heq]
  exact mem_zorichGroup_mul_reflect (by decide : Odd (1 : ℤ)) (by decide : Odd (-1 : ℤ))

/-- Every element of `MeasureTheory.zorichGroup` preserves the vertical coordinate $x_3$. -/
theorem zorichGroup_third_eq {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : R ∈ zorichGroup) (x : EuclideanSpace ℝ (Fin 3)) : R x 2 = x 2 := by
  induction hR using Subgroup.closure_induction generalizing x with
  | mem _ h =>
    rcases h with ⟨i, j, m, n, _, _, rfl⟩
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, zorichReflect_z]
  | one => rfl
  | mul R₁ R₂ _ _ ih₁ ih₂ =>
    simp [AffineIsometryEquiv.coe_mul, ih₁, ih₂]
  | inv R _ ih =>
    have h := ih (R⁻¹ x)
    simpa using h.symm

/-- Every element of `MeasureTheory.zorichGroup` is orientation-preserving ($\det = 1$). -/
theorem zorichGroup_det_eq_one {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : R ∈ zorichGroup) :
    (R.linearIsometryEquiv.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det = 1 := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hlin : ∀ (S : E ≃ᵃⁱ[ℝ] E) (x : E), S.linearIsometryEquiv x = S x - S 0 := fun S x ↦ by
    simpa [vsub_eq_sub] using S.map_vsub x 0
  induction hR using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨i, j, m, n, _, _, rfl⟩
    let s : Fin 3 → ℝ := fun k ↦
      (if k = i.castSucc then (-1 : ℝ) else 1) * (if k = j.castSucc then (-1 : ℝ) else 1)
    have hd := det_diag_fin3
      (T := ((zorichReflect i m * zorichReflect j n).linearIsometryEquiv.toLinearEquiv :
        E →ₗ[ℝ] E)) s fun x k ↦ by
        change ((zorichReflect i m * zorichReflect j n).linearIsometryEquiv x) k = s k * x k
        rw [hlin]
        change (zorichReflect i m (zorichReflect j n x) -
          zorichReflect i m (zorichReflect j n 0)) k = s k * x k
        simp only [s, PiLp.sub_apply, zorichReflect_apply]
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
    rw [hd]
    fin_cases i <;> fin_cases j <;> simp [s]
  | one =>
    change (LinearMap.id : E →ₗ[ℝ] E).det = 1
    exact LinearMap.det_id
  | mul R₁ R₂ _ _ ih₁ ih₂ =>
    have hcomp :
        ((R₁ * R₂).linearIsometryEquiv.toLinearEquiv : E →ₗ[ℝ] E) =
          (R₁.linearIsometryEquiv.toLinearEquiv : E →ₗ[ℝ] E).comp
            (R₂.linearIsometryEquiv.toLinearEquiv : E →ₗ[ℝ] E) := by
      refine LinearMap.ext fun x ↦ ?_
      change (R₁ * R₂).linearIsometryEquiv x = R₁.linearIsometryEquiv (R₂.linearIsometryEquiv x)
      rw [hlin (R₁ * R₂), hlin R₂]
      simpa [vsub_eq_sub] using (R₁.map_vsub (R₂ x) (R₂ 0)).symm
    rw [hcomp, LinearMap.det_comp, ih₁, ih₂, mul_one]
  | inv R _ ih =>
    have hinv :
        ((R⁻¹).linearIsometryEquiv.toLinearEquiv : E →ₗ[ℝ] E).comp
          (R.linearIsometryEquiv.toLinearEquiv : E →ₗ[ℝ] E) = LinearMap.id := by
      refine LinearMap.ext fun x ↦ ?_
      change R⁻¹.linearIsometryEquiv (R.linearIsometryEquiv x) = x
      rw [hlin R]
      have h2 := R⁻¹.map_vsub (R x) (R 0)
      simpa [vsub_eq_sub, AffineIsometryEquiv.coe_inv] using h2
    have hmul := congrArg LinearMap.det hinv
    rw [LinearMap.det_comp, LinearMap.det_id, ih, mul_one] at hmul
    exact hmul

/-- Every element of `MeasureTheory.zorichGroup` commutes with vertical translation. -/
theorem zorichGroup_add_z {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : R ∈ zorichGroup) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    R (x + WithLp.toLp 2 ![0, 0, t]) = R x + WithLp.toLp 2 ![0, 0, t] := by
  induction hR using Subgroup.closure_induction generalizing x with
  | mem _ h =>
    rcases h with ⟨i, j, m, n, _, _, rfl⟩
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [AffineIsometryEquiv.coe_mul]
  | one => rfl
  | mul R₁ R₂ _ _ ih₁ ih₂ =>
    simp [AffineIsometryEquiv.coe_mul, ih₁, ih₂]
  | inv R _ ih =>
    apply R.injective
    have h := ih (R⁻¹ x)
    simpa using h.symm

/-- Conjugation by an odd integer dilation maps `MeasureTheory.zorichGroup` into itself:
for odd $d \in \mathbb{Z}$ and $R \in G$, there exists $R' \in G$ with
$d \cdot R(x) = R'(d \cdot x)$. -/
theorem zorichGroup_conj_odd_smul {d : ℤ} (hd : Odd d)
    {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)} (hR : R ∈ zorichGroup) :
    ∃ R' ∈ zorichGroup, ∀ x : EuclideanSpace ℝ (Fin 3), (d : ℝ) • R x = R' ((d : ℝ) • x) := by
  induction hR using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨i, j, m, n, hm, hn, rfl⟩
    refine ⟨zorichReflect i (d * m : ℤ) * zorichReflect j (d * n : ℤ),
      mem_zorichGroup_mul_reflect (hd.mul hm) (hd.mul hn), fun x ↦ ?_⟩
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, Int.cast_mul, smul_zorichReflect]
  | one =>
    exact ⟨1, one_mem _, fun _ ↦ rfl⟩
  | mul R₁ R₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨R₁', hR₁', h₁⟩
    rcases ih₂ with ⟨R₂', hR₂', h₂⟩
    exact ⟨R₁' * R₂', mul_mem hR₁' hR₂', fun x ↦ by
      simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, h₁, h₂]⟩
  | inv R _ ih =>
    rcases ih with ⟨R', hR', h⟩
    refine ⟨R'⁻¹, inv_mem hR', fun x ↦ ?_⟩
    apply R'.injective
    have hx := h (R⁻¹ x)
    simp only [AffineIsometryEquiv.coe_inv, AffineIsometryEquiv.apply_symm_apply] at hx ⊢
    exact hx.symm

/-- Natural-number corollary of `MeasureTheory.zorichGroup_conj_odd_smul`. -/
theorem zorichGroup_conj_odd_nat_smul {d : ℕ} (hd : Odd d)
    {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)} (hR : R ∈ zorichGroup) :
    ∃ R' ∈ zorichGroup, ∀ x : EuclideanSpace ℝ (Fin 3), (d : ℝ) • R x = R' ((d : ℝ) • x) := by
  have hd' : Odd (d : ℤ) := by obtain ⟨k, rfl⟩ := hd; exact ⟨k, by push_cast; ring⟩
  simpa using zorichGroup_conj_odd_smul (d := (d : ℤ)) hd' hR

end ZorichGroup

section ZorichFoldingAndBaseMap

/-- The fundamental closed square $[-1, 1]^2 \subseteq \mathbb{R}^2$. -/
def zorichSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Icc (-1 : ℝ) 1 ∧ u 1 ∈ Icc (-1 : ℝ) 1}

/-- The closed upper unit hemisphere
$S^2_+ = \{y \in \mathbb{R}^3 \mid \lVert y \rVert = 1,\; y_3 \ge 0\}$. -/
def upperHemisphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ‖y‖ = 1 ∧ 0 ≤ y 2}

/-- The unit equator
$S^1 \times \{0\} = \{y \in \mathbb{R}^3 \mid \lVert y \rVert = 1,\; y_3 = 0\}$. -/
def equatorCircle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ‖y‖ = 1 ∧ y 2 = 0}

/-- The $3 \times 3$ determinant with columns `a`, `b`, `c` in $\mathbb{R}^3$. -/
def det3 (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Defining formula for `det3`. -/
lemma det3_def (a b c : EuclideanSpace ℝ (Fin 3)) :
    det3 a b c = a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := rfl

/-- Reflection across the horizontal plane $\{y_3 = 0\}$ in $\mathbb{R}^3$. -/
noncomputable def reflectZ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := WithLp.toLp 2 ![y 0, y 1, -y 2]
  invFun y := WithLp.toLp 2 ![y 0, y 1, -y 2]
  left_inv y := by ext j; fin_cases j <;> simp
  right_inv y := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> simp; ring
  map_smul' c x := by ext j; fin_cases j <;> simp
  norm_map' y := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three]

/-- Coordinate formula for `MeasureTheory.reflectZ`. -/
@[simp] lemma reflectZ_apply (y : EuclideanSpace ℝ (Fin 3)) :
    reflectZ y = WithLp.toLp 2 ![y 0, y 1, -y 2] := rfl

/-- `MeasureTheory.reflectZ` is an involution. -/
theorem reflectZ_involutive : Function.Involutive reflectZ := fun y ↦ by
  ext j; fin_cases j <;> simp

private lemma det_fin3_eq_det3 (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    T.det = det3 (T (EuclideanSpace.single 0 1)) (T (EuclideanSpace.single 1 1))
      (T (EuclideanSpace.single 2 1)) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hcol : ∀ (i j : Fin 3),
      LinearMap.toMatrix b b T i j = T (EuclideanSpace.single j 1) i := fun i j ↦ by
    rw [LinearMap.toMatrix_apply]
    have hb : b j = EuclideanSpace.single j 1 := by
      ext k; fin_cases j <;> fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
    rw [hb]
    rfl
  simp only [hcol, det3]
  ring

/-- Interior of the fundamental Zorich square `zorichSquare` is $(-1, 1)^2$. -/
lemma interior_zorichSquare :
    interior zorichSquare = {u : EuclideanSpace ℝ (Fin 2) | u 0 ∈ Ioo (-1 : ℝ) 1 ∧
      u 1 ∈ Ioo (-1 : ℝ) 1} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {u | u 0 ∈ Ioo (-1 : ℝ) 1 ∧ u 1 ∈ Ioo (-1 : ℝ) 1}
  have hS_open : IsOpen S :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hS_sub : S ⊆ zorichSquare := fun u hu ↦ ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
  refine Subset.antisymm ?_ (interior_maximal hS_sub hS_open)
  intro u hu
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  have hmem : ∀ (i : Fin 2) (s : ℝ), |s| < r → u + s • EuclideanSpace.single i 1 ∈ zorichSquare :=
    fun i s hs ↦ interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      simpa using hs))
  have hrp : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; linarith
  have hrm : |-(r / 2)| < r := by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith
  have h0p : u 0 + r / 2 ≤ 1 := by simpa using (hmem 0 (r / 2) hrp).1.2
  have h0m : -1 ≤ u 0 - r / 2 := by simpa [sub_eq_add_neg] using (hmem 0 (-(r / 2)) hrm).1.1
  have h1p : u 1 + r / 2 ≤ 1 := by simpa using (hmem 1 (r / 2) hrp).2.2
  have h1m : -1 ≤ u 1 - r / 2 := by simpa [sub_eq_add_neg] using (hmem 1 (-(r / 2)) hrm).2.1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- An orientation-preserving bi-Lipschitz bijection $h : [-1, 1]^2 \to S^2_+$ sending
$(0, 0) \mapsto (0, 0, 1)$, serving as the base map of a spatial Zorich map. -/
structure ZorichBaseMap where
  /-- The underlying map $\mathbb{R}^2 \to \mathbb{R}^3$. -/
  toFun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)
  /-- Bijectivity from `zorichSquare` onto `upperHemisphere`. -/
  bijOn : Set.BijOn toFun zorichSquare upperHemisphere
  /-- Normalization $h(0, 0) = (0, 0, 1)$. -/
  map_zero : toFun 0 = WithLp.toLp 2 ![0, 0, 1]
  /-- Positive lower bi-Lipschitz constant. -/
  bilipConst : ℝ
  /-- Positivity of `bilipConst`. -/
  bilipConst_pos : 0 < bilipConst
  /-- Positive upper Lipschitz constant. -/
  lipConst : ℝ
  /-- Positivity of `lipConst`. -/
  lipConst_pos : 0 < lipConst
  /-- Bi-Lipschitz distortion bounds on `zorichSquare`. -/
  biLipschitz : ∀ u ∈ zorichSquare, ∀ v ∈ zorichSquare,
    bilipConst * dist u v ≤ dist (toFun u) (toFun v) ∧
      dist (toFun u) (toFun v) ≤ lipConst * dist u v
  /-- Boundary characterization: $h(u)_3 = 0$ iff $u \in \partial([-1, 1]^2)$. -/
  equator_iff : ∀ u ∈ zorichSquare, (toFun u) 2 = 0 ↔ max |u 0| |u 1| = 1
  /-- Positive orientation almost everywhere on the interior of `zorichSquare`. -/
  orient_pos : ∀ᵐ u ∂(volume.restrict (interior zorichSquare)),
    0 ≤ det3 (fderiv ℝ toFun u (EuclideanSpace.single 0 1))
      (fderiv ℝ toFun u (EuclideanSpace.single 1 1)) (toFun u)

/-- Coercion of `MeasureTheory.ZorichBaseMap` to a function $\mathbb{R}^2 \to \mathbb{R}^3$. -/
instance : CoeFun ZorichBaseMap
    (fun _ ↦ EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) where
  coe := ZorichBaseMap.toFun

namespace ZorichBaseMap

variable (h : ZorichBaseMap)

/-- Inverse of `h` on `upperHemisphere` with values in `zorichSquare`. -/
noncomputable def invFun : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
  Function.invFunOn h zorichSquare

/-- Every point of `zorichSquare` maps to a unit vector. -/
theorem norm_apply {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ zorichSquare) : ‖h u‖ = 1 :=
  (h.bijOn.mapsTo hu).1

/-- Every point of `zorichSquare` maps to a vector with nonnegative third coordinate. -/
theorem third_nonneg {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ zorichSquare) : 0 ≤ (h u) 2 :=
  (h.bijOn.mapsTo hu).2

/-- `h.invFun` maps `upperHemisphere` into `zorichSquare`. -/
theorem invFun_mem {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ upperHemisphere) :
    h.invFun y ∈ zorichSquare :=
  h.bijOn.surjOn.mapsTo_invFunOn hy

/-- Left inverse identity `h.invFun (h u) = u` on `zorichSquare`. -/
theorem invFun_left {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ zorichSquare) :
    h.invFun (h u) = u :=
  h.bijOn.invOn_invFunOn.1 hu

/-- Right inverse identity `h (h.invFun y) = y` on `upperHemisphere`. -/
theorem invFun_right {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ upperHemisphere) :
    h (h.invFun y) = y :=
  h.bijOn.invOn_invFunOn.2 hy

/-- Lipschitz bound for `h.invFun` on `upperHemisphere`. -/
theorem dist_invFun_le {y₁ y₂ : EuclideanSpace ℝ (Fin 3)}
    (hy₁ : y₁ ∈ upperHemisphere) (hy₂ : y₂ ∈ upperHemisphere) :
    dist (h.invFun y₁) (h.invFun y₂) ≤ h.bilipConst⁻¹ * dist y₁ y₂ := by
  have hle := (h.biLipschitz _ (h.invFun_mem hy₁) _ (h.invFun_mem hy₂)).1
  rw [h.invFun_right hy₁, h.invFun_right hy₂] at hle
  calc dist (h.invFun y₁) (h.invFun y₂)
      = h.bilipConst⁻¹ * (h.bilipConst * dist (h.invFun y₁) (h.invFun y₂)) := by
        rw [inv_mul_cancel_left₀ h.bilipConst_pos.ne']
    _ ≤ h.bilipConst⁻¹ * dist y₁ y₂ :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h.bilipConst_pos.le)

/-- `h` is Lipschitz on `zorichSquare`. -/
theorem lipschitzOnWith :
    LipschitzOnWith ⟨h.lipConst, h.lipConst_pos.le⟩ h zorichSquare :=
  lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ (h.biLipschitz u hu v hv).2

/-- `h` is continuous on `zorichSquare`. -/
theorem continuousOn : ContinuousOn h zorichSquare :=
  h.lipschitzOnWith.continuousOn

/-- `h.invFun` is continuous on `upperHemisphere`. -/
theorem continuousOn_invFun : ContinuousOn h.invFun upperHemisphere :=
  (lipschitzOnWith_iff_dist_le_mul.mpr fun _ hy₁ _ hy₂ ↦
    h.dist_invFun_le hy₁ hy₂ : LipschitzOnWith
      ⟨h.bilipConst⁻¹, inv_nonneg.mpr h.bilipConst_pos.le⟩ h.invFun upperHemisphere).continuousOn

end ZorichBaseMap

/-- One-dimensional beam index $\lfloor (t + 1) / 2 \rfloor \in \mathbb{Z}$. -/
noncomputable def zorichBeamIdx (t : ℝ) : ℤ :=
  ⌊(t + 1) / 2⌋

/-- Defining formula for `zorichBeamIdx`. -/
lemma zorichBeamIdx_def (t : ℝ) : zorichBeamIdx t = ⌊(t + 1) / 2⌋ := rfl

/-- One-dimensional $4$-periodic triangle-wave folding of $\mathbb{R}$ onto $[-1, 1]$. -/
noncomputable def zorichFold1D (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ zorichBeamIdx t * (t - 2 * (zorichBeamIdx t : ℝ))

/-- Defining formula for `zorichFold1D`. -/
lemma zorichFold1D_def (t : ℝ) :
    zorichFold1D t = (-1 : ℝ) ^ zorichBeamIdx t * (t - 2 * (zorichBeamIdx t : ℝ)) := rfl

/-- Half-open interval bounds $2 k(t) - 1 \le t < 2 k(t) + 1$ for `zorichBeamIdx`. -/
lemma zorichBeamIdx_bounds (t : ℝ) :
    2 * (zorichBeamIdx t : ℝ) - 1 ≤ t ∧ t < 2 * (zorichBeamIdx t : ℝ) + 1 := by
  have h1 : (zorichBeamIdx t : ℝ) ≤ (t + 1) / 2 := Int.floor_le _
  have h2 : (t + 1) / 2 < (zorichBeamIdx t : ℝ) + 1 := Int.lt_floor_add_one _
  exact ⟨by linarith, by linarith⟩

/-- Explicit closed-interval formula for `zorichFold1D` on $[2k - 1, 2k + 1]$. -/
lemma zorichFold1D_of_mem_Icc {k : ℤ} {t : ℝ}
    (ht : t ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1)) :
    zorichFold1D t = (-1 : ℝ) ^ k * (t - 2 * (k : ℝ)) := by
  rcases ht.2.lt_or_eq with hlt | rfl
  · have hidx : zorichBeamIdx t = k :=
      Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith⟩
    rw [zorichFold1D, hidx]
  · have hidx : zorichBeamIdx (2 * (k : ℝ) + 1) = k + 1 := by
      rw [zorichBeamIdx]
      have : (2 * (k : ℝ) + 1 + 1) / 2 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.floor_intCast]
    rw [zorichFold1D, hidx, neg_one_zpow_add_one]
    push_cast; ring

/-- `zorichFold1D` takes values in $[-1, 1]$. -/
theorem zorichFold1D_mem_Icc (t : ℝ) : zorichFold1D t ∈ Icc (-1 : ℝ) 1 := by
  have ⟨h1, h2⟩ := zorichBeamIdx_bounds t
  have habs : |zorichFold1D t| ≤ 1 := by
    rw [zorichFold1D, abs_mul, abs_neg_one_zpow, one_mul, abs_le]
    exact ⟨by linarith, by linarith⟩
  exact abs_le.mp habs

/-- `zorichFold1D` is the identity on $[-1, 1]$. -/
theorem zorichFold1D_eq_self {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : zorichFold1D t = t := by
  have h := zorichFold1D_of_mem_Icc (k := 0) (by simpa using ht)
  simpa using h

/-- `zorichFold1D` is invariant under reflection across every odd integer $n \in \mathbb{Z}$. -/
theorem zorichFold1D_reflect {n : ℤ} (hn : Odd n) (t : ℝ) :
    zorichFold1D (2 * (n : ℝ) - t) = zorichFold1D t := by
  set k := zorichBeamIdx t
  have ⟨h1, h2⟩ := zorichBeamIdx_bounds t
  have hs : 2 * (n : ℝ) - t ∈ Icc (2 * ((n - k : ℤ) : ℝ) - 1) (2 * ((n - k : ℤ) : ℝ) + 1) := by
    push_cast; exact ⟨by linarith, by linarith⟩
  rw [zorichFold1D_of_mem_Icc hs, neg_one_zpow_odd_sub hn k, zorichFold1D]
  push_cast; ring

/-- `zorichFold1D` is $4$-periodic. -/
theorem zorichFold1D_add_four (t : ℝ) : zorichFold1D (t + 4) = zorichFold1D t := by
  have hidx : zorichBeamIdx (t + 4) = zorichBeamIdx t + 2 := by
    rw [zorichBeamIdx, zorichBeamIdx]
    have : (t + 4 + 1) / 2 = (t + 1) / 2 + (2 : ℤ) := by norm_num; ring
    rw [this, Int.floor_add_intCast]
  rw [zorichFold1D, zorichFold1D, hidx, neg_one_zpow_add_two]
  push_cast; ring

private lemma abs_zorichFold1D_sub_le_of_le {s t : ℝ} (hst : s ≤ t) :
    |zorichFold1D s - zorichFold1D t| ≤ t - s := by
  have hkm : zorichBeamIdx s ≤ zorichBeamIdx t := Int.floor_mono (by linarith)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hkm)
  have hdiff : zorichBeamIdx t = zorichBeamIdx s + n := by omega
  clear hkm hn
  induction n generalizing s with
  | zero =>
    have hidx : zorichBeamIdx t = zorichBeamIdx s := by omega
    rw [zorichFold1D, zorichFold1D, hidx, ← mul_sub, abs_mul, abs_neg_one_zpow, one_mul]
    have : s - 2 * (zorichBeamIdx s : ℝ) - (t - 2 * (zorichBeamIdx s : ℝ)) = -(t - s) := by ring
    rw [this, abs_neg, abs_of_nonneg (sub_nonneg.mpr hst)]
  | succ n ih =>
    set k := zorichBeamIdx s
    set c : ℝ := 2 * (k : ℝ) + 1
    have hsc : s ≤ c := (zorichBeamIdx_bounds s).2.le
    have hct : c ≤ t := by
      have ht1 := (zorichBeamIdx_bounds t).1
      have hk1 : ((k + 1 : ℤ) : ℝ) ≤ (zorichBeamIdx t : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ zorichBeamIdx t)
      push_cast at hk1
      linarith
    have hidx_c : zorichBeamIdx c = k + 1 := by
      rw [zorichBeamIdx]
      have : (c + 1) / 2 = ((k + 1 : ℤ) : ℝ) := by simp only [c]; push_cast; ring
      rw [this, Int.floor_intCast]
    have h1 : |zorichFold1D s - zorichFold1D c| ≤ c - s := by
      rw [zorichFold1D_of_mem_Icc (k := k) ⟨(zorichBeamIdx_bounds s).1, hsc⟩,
        zorichFold1D_of_mem_Icc (k := k) ⟨by linarith, le_rfl⟩, ← mul_sub, abs_mul,
        abs_neg_one_zpow, one_mul]
      have : s - 2 * (k : ℝ) - (c - 2 * (k : ℝ)) = -(c - s) := by ring
      rw [this, abs_neg, abs_of_nonneg (sub_nonneg.mpr hsc)]
    have h2 : |zorichFold1D c - zorichFold1D t| ≤ t - c := ih hct (by omega)
    calc |zorichFold1D s - zorichFold1D t|
        = |(zorichFold1D s - zorichFold1D c) + (zorichFold1D c - zorichFold1D t)| := by ring_nf
      _ ≤ |zorichFold1D s - zorichFold1D c| + |zorichFold1D c - zorichFold1D t| := abs_add_le _ _
      _ ≤ (c - s) + (t - c) := add_le_add h1 h2
      _ = t - s := by ring

/-- `zorichFold1D` is globally $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_zorichFold1D : LipschitzWith 1 zorichFold1D := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total s t with hst | hts
  · exact (abs_zorichFold1D_sub_le_of_le hst).trans
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)])
  · rw [abs_sub_comm]
    exact (abs_zorichFold1D_sub_le_of_le hts).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hts)])

/-- Checkerboard beam sign parity
$(-1)^{\lfloor (x_1 + 1)/2 \rfloor + \lfloor (x_2 + 1)/2 \rfloor}$. -/
noncomputable def zorichParity (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (-1 : ℝ) ^ (zorichBeamIdx (x 0) + zorichBeamIdx (x 1))

/-- Defining formula for `zorichParity`. -/
lemma zorichParity_def (x : EuclideanSpace ℝ (Fin 3)) :
    zorichParity x = (-1 : ℝ) ^ (zorichBeamIdx (x 0) + zorichBeamIdx (x 1)) := rfl

/-- Horizontal beam folding $\mathbb{R}^3 \to [-1, 1]^2$. -/
noncomputable def zorichFold2D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![zorichFold1D (x 0), zorichFold1D (x 1)]

/-- Defining formula for `zorichFold2D`. -/
lemma zorichFold2D_def (x : EuclideanSpace ℝ (Fin 3)) :
    zorichFold2D x = WithLp.toLp 2 ![zorichFold1D (x 0), zorichFold1D (x 1)] := rfl

/-- `zorichFold2D` maps $\mathbb{R}^3$ into `zorichSquare`. -/
lemma zorichFold2D_mem (x : EuclideanSpace ℝ (Fin 3)) :
    zorichFold2D x ∈ zorichSquare :=
  ⟨zorichFold1D_mem_Icc (x 0), zorichFold1D_mem_Icc (x 1)⟩

/-- `zorichFold2D` is $1$-Lipschitz. -/
lemma dist_zorichFold2D_le (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (zorichFold2D x) (zorichFold2D y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fin2,
    norm_sq_fin3]
  have h0 : (zorichFold1D (x 0) - zorichFold1D (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
    rw [← sq_abs, ← sq_abs (x 0 - y 0)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.dist_eq] using lipschitzWith_zorichFold1D.dist_le_mul (x 0) (y 0)) 2
  have h1 : (zorichFold1D (x 1) - zorichFold1D (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
    rw [← sq_abs, ← sq_abs (x 1 - y 1)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.dist_eq] using lipschitzWith_zorichFold1D.dist_le_mul (x 1) (y 1)) 2
  have h2 : 0 ≤ (x 2 - y 2) ^ 2 := sq_nonneg _
  change (zorichFold1D (x 0) - zorichFold1D (y 0)) ^ 2 +
    (zorichFold1D (x 1) - zorichFold1D (y 1)) ^ 2 ≤
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2
  linarith

/-- The spatial Zorich map $\mathcal{Z}_h : \mathbb{R}^3 \to \mathbb{R}^3 \setminus \{0\}$
associated with a base map `h : ZorichBaseMap`. -/
noncomputable def zorichMap (h : ZorichBaseMap) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.exp (x 2) • WithLp.toLp 2
    ![h (zorichFold2D x) 0, h (zorichFold2D x) 1, zorichParity x * h (zorichFold2D x) 2]

/-- Defining formula for `zorichMap`. -/
lemma zorichMap_def (h : ZorichBaseMap) (x : EuclideanSpace ℝ (Fin 3)) :
    zorichMap h x = Real.exp (x 2) • WithLp.toLp 2
      ![h (zorichFold2D x) 0, h (zorichFold2D x) 1, zorichParity x * h (zorichFold2D x) 2] := rfl

/-- Explicit dilatation constant of `zorichMap h`, depending only on `h.lipConst` and
`h.bilipConst`. -/
noncomputable def zorichDilatation (h : ZorichBaseMap) : ℝ :=
  (max (Real.sqrt (h.lipConst ^ 2 + 1)) (min (h.bilipConst / Real.sqrt 2) 1)⁻¹) ^ 4

/-- Defining formula for `zorichDilatation`. -/
lemma zorichDilatation_def (h : ZorichBaseMap) :
    zorichDilatation h =
      (max (Real.sqrt (h.lipConst ^ 2 + 1)) (min (h.bilipConst / Real.sqrt 2) 1)⁻¹) ^ 4 := rfl

/-- Explicit dilatation constant of `zorichPowerMap h d`, independent of the odd degree `d`. -/
noncomputable def zorichPowerDilatation (h : ZorichBaseMap) : ℝ :=
  zorichDilatation h ^ 2

/-- Defining formula for `zorichPowerDilatation`. -/
lemma zorichPowerDilatation_def (h : ZorichBaseMap) :
    zorichPowerDilatation h = zorichDilatation h ^ 2 := rfl

/-- Branch set $\mathcal{B}(\mathcal{Z}) = \{(m, n, x_3) \mid m, n \in 2\mathbb{Z}+1,\; x_3 \in
\mathbb{R}\}$ of a Zorich map. -/
def zorichBranchSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (∃ m : ℤ, Odd m ∧ x 0 = m) ∧ (∃ n : ℤ, Odd n ∧ x 1 = n)}

/-- Membership characterization for `zorichBranchSet`. -/
lemma mem_zorichBranchSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ zorichBranchSet ↔ (∃ m : ℤ, Odd m ∧ x 0 = m) ∧ (∃ n : ℤ, Odd n ∧ x 1 = n) := Iff.rfl

end ZorichFoldingAndBaseMap

section ZorichMapBasic

variable (h : ZorichBaseMap)

/-- Unit-sphere direction part $e^{-x_3} \mathcal{Z}_h(x)$ of `zorichMap h`. -/
noncomputable def zorichUnit (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![h (zorichFold2D x) 0, h (zorichFold2D x) 1, zorichParity x * h (zorichFold2D x) 2]

/-- Defining formula for `zorichUnit`. -/
lemma zorichUnit_def (x : EuclideanSpace ℝ (Fin 3)) :
    zorichUnit h x = WithLp.toLp 2
      ![h (zorichFold2D x) 0, h (zorichFold2D x) 1, zorichParity x * h (zorichFold2D x) 2] := rfl

/-- Factoring `zorichMap h x` as $e^{x_3}$ times `zorichUnit h x`. -/
lemma zorichMap_eq_exp_smul_unit (x : EuclideanSpace ℝ (Fin 3)) :
    zorichMap h x = Real.exp (x 2) • zorichUnit h x := rfl

/-- `zorichUnit h x` always has Euclidean norm $1$. -/
lemma norm_zorichUnit (x : EuclideanSpace ℝ (Fin 3)) : ‖zorichUnit h x‖ = 1 := by
  have hn := h.norm_apply (zorichFold2D_mem x)
  have hsq : ‖zorichUnit h x‖ ^ 2 = 1 := by
    rw [norm_sq_fin3]
    change h (zorichFold2D x) 0 ^ 2 + h (zorichFold2D x) 1 ^ 2 +
      (zorichParity x * h (zorichFold2D x) 2) ^ 2 = 1
    rw [mul_pow, zorichParity, neg_one_zpow_sq, one_mul, ← norm_sq_fin3, hn, one_pow]
  nlinarith [norm_nonneg (zorichUnit h x)]

/-- Explicit beam-sign formula for `zorichUnit h x` on the closed beam
$[2 k_0 - 1, 2 k_0 + 1] \times [2 k_1 - 1, 2 k_1 + 1] \times \mathbb{R}$. -/
lemma zorichUnit_of_mem_beam {k₀ k₁ : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x 0 ∈ Icc (2 * (k₀ : ℝ) - 1) (2 * (k₀ : ℝ) + 1))
    (hx₁ : x 1 ∈ Icc (2 * (k₁ : ℝ) - 1) (2 * (k₁ : ℝ) + 1)) :
    zorichUnit h x =
      WithLp.toLp 2 ![h (zorichFold2D x) 0, h (zorichFold2D x) 1,
        (-1 : ℝ) ^ (k₀ + k₁) * h (zorichFold2D x) 2] := by
  ext j
  fin_cases j
  · rfl
  · rfl
  · change zorichParity x * h (zorichFold2D x) 2 =
      (-1 : ℝ) ^ (k₀ + k₁) * h (zorichFold2D x) 2
    by_cases h0 : zorichBeamIdx (x 0) = k₀ ∧ zorichBeamIdx (x 1) = k₁
    · rw [zorichParity, h0.1, h0.2]
    · have hbd : max |zorichFold2D x 0| |zorichFold2D x 1| = 1 := by
        have hm0 : |zorichFold2D x 0| ≤ 1 := abs_le.mpr (zorichFold1D_mem_Icc (x 0))
        have hm1 : |zorichFold2D x 1| ≤ 1 := abs_le.mpr (zorichFold1D_mem_Icc (x 1))
        rcases lt_or_eq_of_le hx₀.2 with hlt0 | heq0
        · have hk0 : zorichBeamIdx (x 0) = k₀ :=
            Int.floor_eq_iff.mpr ⟨by linarith [hx₀.1], by linarith⟩
          rcases lt_or_eq_of_le hx₁.2 with hlt1 | heq1
          · exact absurd ⟨hk0, Int.floor_eq_iff.mpr ⟨by linarith [hx₁.1], by linarith⟩⟩ h0
          · have hf1 : |zorichFold2D x 1| = 1 := by
              change |zorichFold1D (x 1)| = 1
              rw [heq1, zorichFold1D_of_mem_Icc ⟨by linarith, le_rfl⟩, abs_mul,
                abs_neg_one_zpow, one_mul]
              norm_num
            exact le_antisymm (max_le hm0 hm1) (hf1 ▸ le_max_right _ _)
        · have hf0 : |zorichFold2D x 0| = 1 := by
            change |zorichFold1D (x 0)| = 1
            rw [heq0, zorichFold1D_of_mem_Icc ⟨by linarith, le_rfl⟩, abs_mul,
              abs_neg_one_zpow, one_mul]
            norm_num
          exact le_antisymm (max_le hm0 hm1) (hf0 ▸ le_max_left _ _)
      have hz0 : h (zorichFold2D x) 2 = 0 :=
        (h.equator_iff _ (zorichFold2D_mem x)).mpr hbd
      simp [hz0]

/-- On the fundamental beam $[-1, 1]^2 \times \mathbb{R}$,
$\mathcal{Z}_h(x_1, x_2, x_3) = e^{x_3} h(x_1, x_2)$. -/
theorem zorichMap_eq_on_beam {x : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x 0 ∈ Icc (-1 : ℝ) 1) (hx₁ : x 1 ∈ Icc (-1 : ℝ) 1) :
    zorichMap h x = Real.exp (x 2) • h (WithLp.toLp 2 ![x 0, x 1]) := by
  have hu := zorichUnit_of_mem_beam h (k₀ := 0) (k₁ := 0) (by simpa using hx₀)
    (by simpa using hx₁)
  have hf : zorichFold2D x = WithLp.toLp 2 ![x 0, x 1] := by
    ext j; fin_cases j <;> simp [zorichFold2D, zorichFold1D_eq_self, hx₀, hx₁]
  rw [zorichMap_eq_exp_smul_unit, hu, hf]
  congr 1
  ext j; fin_cases j <;> simp

/-- Norm identity $\lVert \mathcal{Z}_h(x) \rVert = e^{x_3}$. -/
@[simp] theorem norm_zorichMap (x : EuclideanSpace ℝ (Fin 3)) :
    ‖zorichMap h x‖ = Real.exp (x 2) := by
  rw [zorichMap_eq_exp_smul_unit, norm_smul, norm_zorichUnit, mul_one, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- A Zorich map never vanishes on $\mathbb{R}^3$. -/
theorem zorichMap_ne_zero (x : EuclideanSpace ℝ (Fin 3)) : zorichMap h x ≠ 0 := by
  intro h0
  have := norm_zorichMap h x
  rw [h0, norm_zero] at this
  exact (Real.exp_pos (x 2)).ne this

/-- Image of the vertical axis: $\mathcal{Z}_h(0, 0, t) = (0, 0, e^t)$. -/
theorem zorichMap_zaxis (t : ℝ) :
    zorichMap h (WithLp.toLp 2 ![0, 0, t]) = WithLp.toLp 2 ![0, 0, Real.exp t] := by
  rw [zorichMap_eq_on_beam h (by simp) (by simp)]
  have h0 : (WithLp.toLp 2 ![(WithLp.toLp 2 ![0, 0, t] : EuclideanSpace ℝ (Fin 3)) 0,
      (WithLp.toLp 2 ![0, 0, t] : EuclideanSpace ℝ (Fin 3)) 1]) = 0 := by
    ext j; fin_cases j <;> simp
  rw [h0, h.map_zero]
  ext j; fin_cases j <;> simp

/-- Vertical translation scales `zorichMap` by $e^t$. -/
theorem zorichMap_add_z (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    zorichMap h (x + WithLp.toLp 2 ![0, 0, t]) = Real.exp t • zorichMap h x := by
  have hf : zorichFold2D (x + WithLp.toLp 2 ![0, 0, t]) = zorichFold2D x := by
    ext j; fin_cases j <;> simp [zorichFold2D]
  have hp : zorichParity (x + WithLp.toLp 2 ![0, 0, t]) = zorichParity x := by
    simp [zorichParity]
  have hz : (x + WithLp.toLp 2 ![0, 0, t]) 2 = x 2 + t := by simp
  rw [zorichMap, hz, Real.exp_add, mul_comm (Real.exp (x 2)) (Real.exp t), mul_smul, hf, hp]
  rfl

/-- Reflecting across any odd-integer vertical coordinate plane conjugates `zorichMap` by
`reflectZ`. -/
theorem zorichMap_reflect_odd (i : Fin 2) {n : ℤ} (hn : Odd n) (x : EuclideanSpace ℝ (Fin 3)) :
    zorichMap h (zorichReflect i n x) = reflectZ (zorichMap h x) := by
  set k₀ := zorichBeamIdx (x 0)
  set k₁ := zorichBeamIdx (x 1)
  have ⟨hx0a, hx0b⟩ := zorichBeamIdx_bounds (x 0)
  have ⟨hx1a, hx1b⟩ := zorichBeamIdx_bounds (x 1)
  have hfold : zorichFold2D (zorichReflect i n x) = zorichFold2D x := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [zorichFold2D, zorichFold1D_reflect hn]
  rw [zorichMap_eq_exp_smul_unit, zorichReflect_z, zorichMap_eq_exp_smul_unit, map_smul]
  congr 1
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have hr0 : (zorichReflect 0 n x) 0 ∈
        Icc (2 * ((n - k₀ : ℤ) : ℝ) - 1) (2 * ((n - k₀ : ℤ) : ℝ) + 1) := by
      simp only [zorichReflect_apply, Fin.castSucc_zero, ↓reduceIte]
      push_cast; exact ⟨by linarith, by linarith⟩
    have hr1 : (zorichReflect 0 n x) 1 ∈ Icc (2 * (k₁ : ℝ) - 1) (2 * (k₁ : ℝ) + 1) := by
      rw [zorichReflect_apply]; simp only [show (1 : Fin 3) ≠ Fin.castSucc 0 by decide, ↓reduceIte]
      exact ⟨hx1a, hx1b.le⟩
    rw [zorichUnit_of_mem_beam h hr0 hr1,
      zorichUnit_of_mem_beam h ⟨hx0a, hx0b.le⟩ ⟨hx1a, hx1b.le⟩, hfold]
    ext j; fin_cases j
    · simp
    · simp
    · simp only [reflectZ_apply, Matrix.cons_val]
      have hp : (-1 : ℝ) ^ (n - k₀ + k₁) = -((-1 : ℝ) ^ (k₀ + k₁)) := by
        rw [zpow_add₀ (by norm_num), neg_one_zpow_odd_sub hn k₀, neg_mul,
          ← zpow_add₀ (by norm_num)]
      rw [hp, neg_mul]
  · have hr0 : (zorichReflect 1 n x) 0 ∈ Icc (2 * (k₀ : ℝ) - 1) (2 * (k₀ : ℝ) + 1) := by
      rw [zorichReflect_apply]; simp only [show (0 : Fin 3) ≠ Fin.castSucc 1 by decide, ↓reduceIte]
      exact ⟨hx0a, hx0b.le⟩
    have hr1 : (zorichReflect 1 n x) 1 ∈
        Icc (2 * ((n - k₁ : ℤ) : ℝ) - 1) (2 * ((n - k₁ : ℤ) : ℝ) + 1) := by
      have : (zorichReflect 1 n x) 1 = 2 * (n : ℝ) - x 1 := by simp [zorichReflect_apply]
      rw [this]; push_cast; exact ⟨by linarith, by linarith⟩
    rw [zorichUnit_of_mem_beam h hr0 hr1,
      zorichUnit_of_mem_beam h ⟨hx0a, hx0b.le⟩ ⟨hx1a, hx1b.le⟩, hfold]
    ext j; fin_cases j
    · simp
    · simp
    · simp only [reflectZ_apply, Matrix.cons_val]
      have hp : (-1 : ℝ) ^ (k₀ + (n - k₁)) = -((-1 : ℝ) ^ (k₀ + k₁)) := by
        rw [zpow_add₀ (by norm_num), neg_one_zpow_odd_sub hn k₁, mul_neg,
          ← zpow_add₀ (by norm_num)]
      rw [hp, neg_mul]

/-- Automorphy: `zorichMap h` is invariant under every $R \in \text{zorichGroup}$. -/
theorem zorichMap_comp_zorichGroup {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : R ∈ zorichGroup) (x : EuclideanSpace ℝ (Fin 3)) :
    zorichMap h (R x) = zorichMap h x := by
  induction hR using Subgroup.closure_induction generalizing x with
  | mem _ hm =>
    rcases hm with ⟨i, j, m, n, hm_odd, hn_odd, rfl⟩
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, zorichMap_reflect_odd h _ hm_odd,
      zorichMap_reflect_odd h _ hn_odd]
    exact reflectZ_involutive _
  | one => rfl
  | mul R₁ R₂ _ _ ih₁ ih₂ =>
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, ih₁, ih₂]
  | inv R _ ih =>
    have := ih (R⁻¹ x)
    simpa using this.symm

private lemma exists_reflect_shift_two (i : Fin 2) (q : ℤ) :
    ∃ R ∈ zorichGroup, ∀ x : EuclideanSpace ℝ (Fin 3),
      R x = WithLp.toLp 2 fun j : Fin 3 ↦
        if j = i.castSucc then x j + 4 * (q : ℝ) else x j := by
  have hstep : ∀ (a b : ℤ) (ha : Odd a) (hb : Odd b) (s : ℝ)
      (hs : 2 * (a : ℝ) - (2 * (b : ℝ) - 0) = s) (c : ℝ)
      {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)} (hR : R ∈ zorichGroup)
      (hRc : ∀ x : EuclideanSpace ℝ (Fin 3),
        R x = WithLp.toLp 2 fun j ↦ if j = i.castSucc then x j + c else x j),
      ∃ R' ∈ zorichGroup, ∀ x : EuclideanSpace ℝ (Fin 3),
        R' x = WithLp.toLp 2 fun j ↦ if j = i.castSucc then x j + (c + s) else x j := by
    intro a b ha hb s hs c R hR hRc
    refine ⟨(zorichReflect i a * zorichReflect i b) * R,
      mul_mem (mem_zorichGroup_mul_reflect ha hb) hR, fun x ↦ ?_⟩
    ext j; simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply]
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) (hRc x)
    by_cases hj : j = i.castSucc
    · subst hj; simp only [↓reduceIte, zorichReflect_apply] at hk ⊢; linarith
    · simp [hj, hk]
  have h1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  have hm1 : Odd (-1 : ℤ) := ⟨-1, by ring⟩
  induction q using Int.induction_on with
  | zero => exact ⟨1, one_mem _, fun x ↦ by ext j; by_cases hj : j = i.castSucc <;> simp [hj]⟩
  | succ k ih =>
    rcases ih with ⟨R, hR, hRk⟩
    obtain ⟨R', hR', hR'k⟩ := hstep 1 (-1) h1 hm1 4 (by norm_num) (4 * (k : ℝ)) hR hRk
    exact ⟨R', hR', fun x ↦ (hR'k x).trans (by congr 1; funext j; push_cast; ring_nf)⟩
  | pred k ih =>
    rcases ih with ⟨R, hR, hRk⟩
    obtain ⟨R', hR', hR'k⟩ := hstep (-1) 1 hm1 h1 (-4) (by norm_num) (4 * ((-↑k : ℤ) : ℝ)) hR hRk
    exact ⟨R', hR', fun x ↦ (hR'k x).trans (by congr 1; funext j; push_cast; ring_nf)⟩

private lemma exists_zorichGroup_to_beam_or_adj (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ R ∈ zorichGroup,
      (R x 0 ∈ Icc (-1 : ℝ) 1 ∧ R x 1 ∈ Icc (-1 : ℝ) 1 ∧
        zorichParity x = 1 ∧ zorichFold2D (R x) = zorichFold2D x) ∨
      ((zorichReflect 0 (1 : ℤ) (R x)) 0 ∈ Icc (-1 : ℝ) 1 ∧
        (zorichReflect 0 (1 : ℤ) (R x)) 1 ∈ Icc (-1 : ℝ) 1 ∧
        zorichParity x = -1 ∧ zorichFold2D (zorichReflect 0 (1 : ℤ) (R x)) = zorichFold2D x) := by
  have h1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  set k₀ := zorichBeamIdx (x 0); set k₁ := zorichBeamIdx (x 1)
  have ⟨hx0a, hx0b⟩ := zorichBeamIdx_bounds (x 0)
  have ⟨hx1a, hx1b⟩ := zorichBeamIdx_bounds (x 1)
  obtain ⟨R₀, hR₀, hR₀_eq⟩ := exists_reflect_shift_two 0 (-(k₀ / 2))
  obtain ⟨R₁, hR₁, hR₁_eq⟩ := exists_reflect_shift_two 1 (-(k₁ / 2))
  let T := R₁ * R₀; have hT : T ∈ zorichGroup := mul_mem hR₁ hR₀
  set r₀ : ℤ := k₀ % 2; set r₁ : ℤ := k₁ % 2
  have hk₀_div : k₀ = 2 * (k₀ / 2) + r₀ := by omega
  have hk₁_div : k₁ = 2 * (k₁ / 2) + r₁ := by omega
  have hTx0 : T x 0 = x 0 - 4 * ((k₀ / 2 : ℤ) : ℝ) := by
    simp only [T, AffineIsometryEquiv.coe_mul, Function.comp_apply, hR₁_eq, hR₀_eq]
    simp only [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, ↓reduceIte]; push_cast; ring
  have hTx1 : T x 1 = x 1 - 4 * ((k₁ / 2 : ℤ) : ℝ) := by
    simp only [T, AffineIsometryEquiv.coe_mul, Function.comp_apply, hR₁_eq, hR₀_eq]
    simp only [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, ↓reduceIte]; push_cast; ring
  have hIdx0 : zorichBeamIdx (T x 0) = r₀ := Int.floor_eq_iff.mpr ⟨by
    rw [hTx0]; have := congrArg (Int.cast (R := ℝ)) hk₀_div; push_cast at this; linarith, by
    rw [hTx0]; have := congrArg (Int.cast (R := ℝ)) hk₀_div; push_cast at this; linarith⟩
  have hIdx1 : zorichBeamIdx (T x 1) = r₁ := Int.floor_eq_iff.mpr ⟨by
    rw [hTx1]; have := congrArg (Int.cast (R := ℝ)) hk₁_div; push_cast at this; linarith, by
    rw [hTx1]; have := congrArg (Int.cast (R := ℝ)) hk₁_div; push_cast at this; linarith⟩
  have hParT : zorichParity (T x) = zorichParity x := by
    have h2 : (-1 : ℝ) ^ (2 * (k₀ / 2 + k₁ / 2)) = 1 :=
      Even.neg_one_zpow ⟨k₀ / 2 + k₁ / 2, by ring⟩
    rw [zorichParity, zorichParity, hIdx0, hIdx1,
      show k₀ + k₁ = (r₀ + r₁) + 2 * (k₀ / 2 + k₁ / 2) by omega,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) (r₀ + r₁), h2, mul_one]
  have hFold1 : ∀ (k r : ℤ) (t s : ℝ), k = 2 * (k / 2) + r → zorichBeamIdx s = r →
      zorichBeamIdx t = k → s = t - 4 * ((k / 2 : ℤ) : ℝ) → zorichFold1D s = zorichFold1D t := by
    intro k r t s hk hs ht hst
    rw [zorichFold1D, zorichFold1D, hs, ht, hst]
    have hp : (-1 : ℝ) ^ (2 * (k / 2)) = 1 := Even.neg_one_zpow ⟨k / 2, by ring⟩
    have h2 : (-1 : ℝ) ^ r = (-1 : ℝ) ^ k := by
      rw [hk, add_comm, zpow_add₀ (by norm_num), hp, mul_one]
    rw [h2]; congr 1; have := congrArg (Int.cast (R := ℝ)) hk; push_cast at this; linarith
  have hFoldT0 : zorichFold1D (T x 0) = zorichFold1D (x 0) :=
    hFold1 k₀ r₀ (x 0) (T x 0) hk₀_div hIdx0 rfl hTx0
  have hFoldT1 : zorichFold1D (T x 1) = zorichFold1D (x 1) :=
    hFold1 k₁ r₁ (x 1) (T x 1) hk₁_div hIdx1 rfl hTx1
  have href1 : ∀ s : ℝ, zorichFold1D (2 - s) = zorichFold1D s := by
    simpa using zorichFold1D_reflect h1
  have hTx0_b := zorichBeamIdx_bounds (T x 0); rw [hIdx0] at hTx0_b
  have hTx1_b := zorichBeamIdx_bounds (T x 1); rw [hIdx1] at hTx1_b
  let S := zorichReflect 0 (1 : ℤ) * zorichReflect 1 (1 : ℤ)
  have hS : S ∈ zorichGroup := mem_zorichGroup_mul_reflect (i := 0) (j := 1) h1 h1
  have hr₀_cases : r₀ = 0 ∨ r₀ = 1 := Int.emod_two_eq_zero_or_one k₀
  have hr₁_cases : r₁ = 0 ∨ r₁ = 1 := Int.emod_two_eq_zero_or_one k₁
  rcases hr₀_cases with hr₀ | hr₀ <;> rcases hr₁_cases with hr₁ | hr₁
  · refine ⟨T, hT, .inl ⟨?_, ?_, by rw [← hParT, zorichParity, hIdx0, hIdx1, hr₀, hr₁]; norm_num,
      by ext j; fin_cases j <;> simp [zorichFold2D, hFoldT0, hFoldT1]⟩⟩ <;>
      (rw [hr₀] at hTx0_b; rw [hr₁] at hTx1_b; push_cast at hTx0_b hTx1_b; constructor <;> linarith)
  · refine ⟨S * T, mul_mem hS hT, .inr ⟨?_, ?_,
      by rw [← hParT, zorichParity, hIdx0, hIdx1, hr₀, hr₁]; norm_num, ?_⟩⟩
    · change (zorichReflect 0 (1 : ℤ) (zorichReflect 0 (1 : ℤ) (zorichReflect 1 (1 : ℤ) (T x)))) 0
        ∈ Icc (-1) 1
      rw [zorichReflect_involutive, show (zorichReflect 1 (1 : ℤ) (T x)) 0 = T x 0 by simp]
      rw [hr₀] at hTx0_b; push_cast at hTx0_b; exact ⟨by linarith, by linarith⟩
    · change (zorichReflect 0 (1 : ℤ) (zorichReflect 0 (1 : ℤ) (zorichReflect 1 (1 : ℤ) (T x)))) 1
        ∈ Icc (-1) 1
      rw [zorichReflect_involutive, show (zorichReflect 1 (1 : ℤ) (T x)) 1 = 2 - T x 1 by simp]
      rw [hr₁] at hTx1_b; push_cast at hTx1_b; exact ⟨by linarith, by linarith⟩
    · change zorichFold2D
        (zorichReflect 0 (1 : ℤ) (zorichReflect 0 (1 : ℤ) (zorichReflect 1 (1 : ℤ) (T x)))) = _
      rw [zorichReflect_involutive]
      ext j; fin_cases j <;> simp [zorichFold2D, href1, hFoldT0, hFoldT1]
  · refine ⟨T, hT, .inr ⟨?_, ?_,
      by rw [← hParT, zorichParity, hIdx0, hIdx1, hr₀, hr₁]; norm_num,
      by ext j; fin_cases j <;> simp [zorichFold2D, href1, hFoldT0, hFoldT1]⟩⟩
    · rw [show (zorichReflect 0 (1 : ℤ) (T x)) 0 = 2 - T x 0 by simp]
      rw [hr₀] at hTx0_b; push_cast at hTx0_b; exact ⟨by linarith, by linarith⟩
    · rw [show (zorichReflect 0 (1 : ℤ) (T x)) 1 = T x 1 by simp]
      rw [hr₁] at hTx1_b; push_cast at hTx1_b; exact ⟨by linarith, by linarith⟩
  · refine ⟨S * T, mul_mem hS hT, .inl ⟨?_, ?_,
      by rw [← hParT, zorichParity, hIdx0, hIdx1, hr₀, hr₁]; norm_num,
      by ext j; fin_cases j <;> simp [S, AffineIsometryEquiv.coe_mul, zorichFold2D, href1,
        hFoldT0, hFoldT1]⟩⟩
    · rw [show ((S * T) x) 0 = 2 - T x 0 by simp [S, AffineIsometryEquiv.coe_mul]]
      rw [hr₀] at hTx0_b; push_cast at hTx0_b; exact ⟨by linarith, by linarith⟩
    · rw [show ((S * T) x) 1 = 2 - T x 1 by simp [S, AffineIsometryEquiv.coe_mul]]
      rw [hr₁] at hTx1_b; push_cast at hTx1_b; exact ⟨by linarith, by linarith⟩

private lemma exists_zorichGroup_on_equator {u : EuclideanSpace ℝ (Fin 2)}
    (_hu : u ∈ zorichSquare) (hmax : max |u 0| |u 1| = 1) (t : ℝ) :
    ∃ Q ∈ zorichGroup,
      zorichReflect 0 (1 : ℤ) (WithLp.toLp 2 ![u 0, u 1, t]) =
        Q (WithLp.toLp 2 ![u 0, u 1, t]) := by
  have h1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  have hneg1 : Odd (-1 : ℤ) := ⟨-1, by ring⟩
  rcases max_choice |u 0| |u 1| with hm0 | hm1
  · rw [hm0] at hmax
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hu0 | hu0
    · exact ⟨1, one_mem _, by ext j; fin_cases j <;> simp [zorichReflect_apply, hu0]; norm_num⟩
    · exact ⟨zorichReflect 0 (1 : ℤ) * zorichReflect 0 (-1 : ℤ),
        mem_zorichGroup_mul_reflect (i := 0) (j := 0) h1 hneg1,
        by ext j; fin_cases j <;> simp [AffineIsometryEquiv.coe_mul, hu0]; norm_num⟩
  · rw [hm1] at hmax
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hu1 | hu1
    · exact ⟨zorichReflect 0 (1 : ℤ) * zorichReflect 1 (1 : ℤ),
        mem_zorichGroup_mul_reflect (i := 0) (j := 1) h1 h1,
        by ext j; fin_cases j <;> simp [AffineIsometryEquiv.coe_mul, hu1]; norm_num⟩
    · exact ⟨zorichReflect 0 (1 : ℤ) * zorichReflect 1 (-1 : ℤ),
        mem_zorichGroup_mul_reflect (i := 0) (j := 1) h1 hneg1,
        by ext j; fin_cases j <;> simp [AffineIsometryEquiv.coe_mul, hu1]; norm_num⟩

/-- Strong automorphy: $\mathcal{Z}_h(a) = \mathcal{Z}_h(b)$ if and only if $a = R(b)$ for some
$R \in \text{zorichGroup}$. -/
theorem zorichMap_eq_iff_exists_zorichGroup {a b : EuclideanSpace ℝ (Fin 3)} :
    zorichMap h a = zorichMap h b ↔ ∃ R ∈ zorichGroup, a = R b := by
  refine ⟨fun hab ↦ ?_, fun ⟨R, hR, heq⟩ ↦ heq ▸ zorichMap_comp_zorichGroup h hR b⟩
  suffices hmain : ∀ c d : EuclideanSpace ℝ (Fin 3), zorichMap h c = zorichMap h d →
      (∃ R ∈ zorichGroup, R c 0 ∈ Icc (-1 : ℝ) 1 ∧ R c 1 ∈ Icc (-1 : ℝ) 1 ∧
        zorichParity c = 1 ∧ zorichFold2D (R c) = zorichFold2D c) →
      ∃ R ∈ zorichGroup, c = R d by
    obtain ⟨Ra, hRa, ha_cases⟩ := exists_zorichGroup_to_beam_or_adj a
    rcases ha_cases with ha1 | ⟨ha0, ha1, hpa, hfa⟩
    · exact hmain a b hab ⟨Ra, hRa, ha1⟩
    · obtain ⟨Rb, hRb, hb_cases⟩ := exists_zorichGroup_to_beam_or_adj b
      rcases hb_cases with hb1 | ⟨hb0, hb1, _, hfb⟩
      · obtain ⟨R, hR, hba⟩ := hmain b a hab.symm ⟨Rb, hRb, hb1⟩
        exact ⟨R⁻¹, inv_mem hR, by rw [hba]; simp⟩
      · have hz : a 2 = b 2 :=
          Real.exp_injective (by rw [← norm_zorichMap h a, ← norm_zorichMap h b, hab])
        have hunit : zorichUnit h a = zorichUnit h b :=
          smul_right_injective _ (Real.exp_pos (a 2)).ne'
            (by simpa [zorichMap_eq_exp_smul_unit, hz] using hab)
        have hu2_par : zorichParity a * h (zorichFold2D a) 2 =
            zorichParity b * h (zorichFold2D b) 2 := by
          simpa [zorichUnit] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hunit
        have hu2 : h (zorichFold2D a) 2 = h (zorichFold2D b) 2 := by
          have := congrArg abs hu2_par
          simp only [abs_mul, zorichParity, abs_neg_one_zpow, one_mul] at this
          rwa [abs_of_nonneg (h.third_nonneg (zorichFold2D_mem a)),
            abs_of_nonneg (h.third_nonneg (zorichFold2D_mem b))] at this
        have hheq : h (zorichFold2D a) = h (zorichFold2D b) := by
          ext j; fin_cases j
          · simpa [zorichUnit] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hunit
          · simpa [zorichUnit] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hunit
          · exact hu2
        have hfold_eq := h.bijOn.injOn (zorichFold2D_mem a) (zorichFold2D_mem b) hheq
        set wa := zorichReflect 0 (1 : ℤ) (Ra a)
        set wb := zorichReflect 0 (1 : ℤ) (Rb b)
        have hw_eq : wa = wb := by
          ext j; fin_cases j
          · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0)
              ((hfa.trans hfold_eq).trans hfb.symm)
            simp only [zorichFold2D, WithLp.ofLp_toLp, Matrix.cons_val_zero,
              zorichFold1D_eq_self ha0, zorichFold1D_eq_self hb0] at h0
            exact h0
          · have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1)
              ((hfa.trans hfold_eq).trans hfb.symm)
            simp only [zorichFold2D, WithLp.ofLp_toLp, Matrix.cons_val_one,
              Matrix.cons_val_zero, zorichFold1D_eq_self ha1, zorichFold1D_eq_self hb1] at h1
            exact h1
          · simp [wa, wb, zorichGroup_third_eq hRa, zorichGroup_third_eq hRb, hz]
        have hReq : Ra a = Rb b := (zorichReflect 0 (1 : ℤ)).injective hw_eq
        exact ⟨Ra⁻¹ * Rb, mul_mem (inv_mem hRa) hRb,
          Ra.injective (by simpa [AffineIsometryEquiv.coe_mul] using hReq)⟩
  intro c d hcd ⟨Rc, hRc, hc0, hc1, hpc, hfc⟩
  have hz : c 2 = d 2 :=
    Real.exp_injective (by rw [← norm_zorichMap h c, ← norm_zorichMap h d, hcd])
  have hunit : zorichUnit h c = zorichUnit h d :=
    smul_right_injective _ (Real.exp_pos (c 2)).ne'
      (by simpa [zorichMap_eq_exp_smul_unit, hz] using hcd)
  have hu2_par : zorichParity c * h (zorichFold2D c) 2 =
      zorichParity d * h (zorichFold2D d) 2 := by
    simpa [zorichUnit] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hunit
  have hu2 : h (zorichFold2D c) 2 = h (zorichFold2D d) 2 := by
    have := congrArg abs hu2_par
    simp only [abs_mul, zorichParity, abs_neg_one_zpow, one_mul] at this
    rwa [abs_of_nonneg (h.third_nonneg (zorichFold2D_mem c)),
      abs_of_nonneg (h.third_nonneg (zorichFold2D_mem d))] at this
  have hheq : h (zorichFold2D c) = h (zorichFold2D d) := by
    ext j; fin_cases j
    · simpa [zorichUnit] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hunit
    · simpa [zorichUnit] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hunit
    · exact hu2
  have hfold_eq := h.bijOn.injOn (zorichFold2D_mem c) (zorichFold2D_mem d) hheq
  obtain ⟨Rd, hRd, ⟨hd0, hd1, _, hfd⟩ | ⟨hd0, hd1, hpd, hfd⟩⟩ := exists_zorichGroup_to_beam_or_adj d
  · have hReq : Rc c = Rd d := by
      ext j; fin_cases j
      · simpa [zorichFold2D, zorichFold1D_eq_self hc0, zorichFold1D_eq_self hd0] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) ((hfc.trans hfold_eq).trans hfd.symm)
      · simpa [zorichFold2D, zorichFold1D_eq_self hc1, zorichFold1D_eq_self hd1] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) ((hfc.trans hfold_eq).trans hfd.symm)
      · simp [zorichGroup_third_eq hRc, zorichGroup_third_eq hRd, hz]
    exact ⟨Rc⁻¹ * Rd, mul_mem (inv_mem hRc) hRd,
      Rc.injective (by simpa [AffineIsometryEquiv.coe_mul] using hReq)⟩
  · rw [hpc, hpd, hu2] at hu2_par
    have hz_eq : h (zorichFold2D d) 2 = 0 := by linarith
    have hmax := (h.equator_iff _ (zorichFold2D_mem d)).mp hz_eq
    set w := zorichReflect 0 (1 : ℤ) (Rd d)
    have hw_eq : w = WithLp.toLp 2 ![zorichFold2D d 0, zorichFold2D d 1, d 2] := by
      ext j; fin_cases j
      · simpa [zorichFold2D, zorichFold1D_eq_self hd0] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hfd
      · simpa [zorichFold2D, zorichFold1D_eq_self hd1] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hfd
      · simp [w, zorichGroup_third_eq hRd]
    obtain ⟨Q, hQ, hQ_eq⟩ := exists_zorichGroup_on_equator (zorichFold2D_mem d) hmax (d 2)
    have hw_Rc : Rc c = w := by
      ext j; fin_cases j
      · simpa [zorichFold2D, zorichFold1D_eq_self hc0, zorichFold1D_eq_self hd0] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) ((hfc.trans hfold_eq).trans hfd.symm)
      · simpa [zorichFold2D, zorichFold1D_eq_self hc1, zorichFold1D_eq_self hd1] using
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) ((hfc.trans hfold_eq).trans hfd.symm)
      · simp [w, zorichGroup_third_eq hRc, zorichGroup_third_eq hRd, hz]
    have hRd_w : Rd d = zorichReflect 0 (1 : ℤ) w := (zorichReflect_involutive 0 (1 : ℤ) _).symm
    have hRd_Q : w = Q⁻¹ (Rd d) := Q.injective (by
      simp only [AffineIsometryEquiv.coe_inv, AffineIsometryEquiv.apply_symm_apply]
      rw [hRd_w, hw_eq, hQ_eq])
    refine ⟨Rc⁻¹ * (Q⁻¹ * Rd), mul_mem (inv_mem hRc) (mul_mem (inv_mem hQ) hRd), ?_⟩
    apply Rc.injective
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, AffineIsometryEquiv.coe_inv,
      AffineIsometryEquiv.apply_symm_apply]
    rw [hw_Rc, hRd_Q]; rfl

/-- Horizontal periodicity of `zorichMap h` with period $(4, 0, 0)$. -/
theorem zorichMap_periodic_x (x : EuclideanSpace ℝ (Fin 3)) :
    zorichMap h (x + WithLp.toLp 2 ![4, 0, 0]) = zorichMap h x := by
  have heq : x + WithLp.toLp 2 ![4, 0, 0] =
      AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![4, 0, 0]) x := by
    simp [vadd_eq_add, add_comm]
  rw [heq]
  exact zorichMap_comp_zorichGroup h mem_zorichGroup_translate_x x

/-- Horizontal periodicity of `zorichMap h` with period $(0, 4, 0)$. -/
theorem zorichMap_periodic_y (x : EuclideanSpace ℝ (Fin 3)) :
    zorichMap h (x + WithLp.toLp 2 ![0, 4, 0]) = zorichMap h x := by
  have heq : x + WithLp.toLp 2 ![0, 4, 0] =
      AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![0, 4, 0]) x := by
    simp [vadd_eq_add, add_comm]
  rw [heq]
  exact zorichMap_comp_zorichGroup h mem_zorichGroup_translate_y x

/-- Surjectivity onto $\mathbb{R}^3 \setminus \{0\}$: every nonzero vector in $\mathbb{R}^3$ lies in
the range of `zorichMap h`. -/
theorem surjOn_zorichMap {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    ∃ x : EuclideanSpace ℝ (Fin 3), zorichMap h x = y := by
  have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set w : EuclideanSpace ℝ (Fin 3) := ‖y‖⁻¹ • y
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hny_pos, inv_mul_cancel₀ hny_pos.ne']
  by_cases hw2 : 0 ≤ w 2
  · have hw_mem : w ∈ upperHemisphere := ⟨hw_norm, hw2⟩
    let u := h.invFun w
    have hu_mem : u ∈ zorichSquare := h.invFun_mem hw_mem
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![u 0, u 1, Real.log ‖y‖]
    refine ⟨x, ?_⟩
    have hu_eq : WithLp.toLp 2 ![x 0, x 1] = u := by ext j; fin_cases j <;> rfl
    rw [zorichMap_eq_on_beam h hu_mem.1 hu_mem.2, hu_eq, h.invFun_right hw_mem]
    change Real.exp (Real.log ‖y‖) • (‖y‖⁻¹ • y) = y
    rw [Real.exp_log hny_pos, smul_inv_smul₀ hny_pos.ne']
  · push Not at hw2
    have hrz_mem : reflectZ w ∈ upperHemisphere := ⟨by rw [reflectZ.norm_map, hw_norm], by
      simp only [reflectZ_apply, Matrix.cons_val]; linarith⟩
    let u := h.invFun (reflectZ w)
    have hu_mem : u ∈ zorichSquare := h.invFun_mem hrz_mem
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![u 0, u 1, Real.log ‖y‖]
    refine ⟨zorichReflect 0 (1 : ℤ) x₀, ?_⟩
    rw [zorichMap_reflect_odd h 0 (by decide : Odd (1 : ℤ))]
    have hu_eq : WithLp.toLp 2 ![x₀ 0, x₀ 1] = u := by ext j; fin_cases j <;> rfl
    rw [zorichMap_eq_on_beam h hu_mem.1 hu_mem.2, hu_eq, h.invFun_right hrz_mem, map_smul,
      reflectZ_involutive]
    change Real.exp (Real.log ‖y‖) • (‖y‖⁻¹ • y) = y
    rw [Real.exp_log hny_pos, smul_inv_smul₀ hny_pos.ne']

end ZorichMapBasic

end MeasureTheory
