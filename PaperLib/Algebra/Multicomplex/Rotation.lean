module

public import PaperLib.Algebra.Multicomplex.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Multicomplex Euclidean Geometry, L1 Banach Exponential, and Simple Rotations

This module develops standard-basis coordinates, the Euclidean inner product and norm, the
`L¹`-normed Banach algebra `Multicomplex.WithL1Norm`, and the exponential and abelian simple
rotation product theory in `Multicomplex R n` and `Multicomplex ℝ n` (Price 1991, *An
Introduction to Multicomplex Spaces and Functions*; Luna-Elizarraras, Shapiro, Struppa, and Vajiac
2015).

## Main declarations

- `Multicomplex.coord`, `Multicomplex.repr_eq_sum`, `Multicomplex.ext_coord`,
  `Multicomplex.prodUnit_mul_prodUnit`: coordinates and composite-unit product law.
- `Multicomplex.toEuclidean`, `Multicomplex.inner`, `Multicomplex.euclidNormSq`: Euclidean
  identification, inner product, and squared norm.
- `Multicomplex.WithL1Norm`, `Multicomplex.exp_smul_unit`: `L¹` Banach algebra and unit Euler
  identity for `NormedSpace.exp`.
- `Multicomplex.expUnit`, `Multicomplex.rotProd`, `Multicomplex.rotProd_exp_sum`,
  `Multicomplex.coord_rotProd`, `Multicomplex.rotProd_eq_cos_add_sum`: simple rotations, rotation
  products, coordinate formula, and partial factorization theorem.
- `Multicomplex.inner_rotProd`, `Multicomplex.norm_toEuclidean_rotProd`,
  `Multicomplex.euclidNormSq_rotProd`, `Multicomplex.fundamentalDomain`,
  `Multicomplex.rotProd_injOn`, `Multicomplex.exists_fundamental_rotProd`: inner product, unit
  norm, and fundamental-domain bijectivity.
- `Multicomplex.bicomplex_rotProd_witness`, `Multicomplex.rotProd_sharpness_witness`: bicomplex
  and boundary-sharpness witnesses.

## References

* Daniel Livschitz, Weiqing Gu, *The LG Fibration*, arXiv:2212.02029 (2022) (source licensed
  under CC BY 4.0).
-/

public section

universe u

namespace Multicomplex

section Coordinates

variable {R : Type u} [CommRing R]

private lemma finset_castSuccEmb_not_mem_last (n : ℕ) (s : Finset (Fin n)) :
    Fin.last n ∉ s.map Fin.castSuccEmb := by simp [Finset.mem_map, Fin.castSucc_ne_last]

private lemma insert_last_ne_map_castSucc {n : ℕ} (t s : Finset (Fin n)) :
    insert (Fin.last n) (t.map Fin.castSuccEmb) ≠ s.map Fin.castSuccEmb :=
  fun h ↦ finset_castSuccEmb_not_mem_last n s (h ▸ Finset.mem_insert_self _ _)

/-- Coordinate of `x : Multicomplex R n` along `prodUnit R n s`. -/
noncomputable def coord {n : ℕ} (x : Multicomplex R n) (s : Finset (Fin n)) : R :=
  (standardBasis R n).repr x s

/-- Definition of `coord` via `standardBasis`. -/
theorem coord_def {n : ℕ} (x : Multicomplex R n) (s : Finset (Fin n)) :
    coord x s = (standardBasis R n).repr x s := by rw [coord]

@[simp] theorem coord_zero {n : ℕ} (s : Finset (Fin n)) :
    coord (0 : Multicomplex R n) s = 0 := by simp [coord_def]

@[simp] theorem coord_add {n : ℕ} (x y : Multicomplex R n) (s : Finset (Fin n)) :
    coord (x + y) s = coord x s + coord y s := by simp [coord_def]

@[simp] theorem coord_smul {n : ℕ} (r : R) (x : Multicomplex R n) (s : Finset (Fin n)) :
    coord (r • x) s = r * coord x s := by simp [coord_def, smul_eq_mul]

@[simp] theorem coord_sum {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Multicomplex R n)
    (s : Finset (Fin n)) : coord (∑ i ∈ S, f i) s = ∑ i ∈ S, coord (f i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coord_add, ih]

@[simp] theorem coord_prodUnit {n : ℕ} (t s : Finset (Fin n)) :
    coord (prodUnit R n t) s = if t = s then 1 else 0 := by
  rw [coord_def, ← standardBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

@[simp] theorem coord_one {n : ℕ} (s : Finset (Fin n)) :
    coord (1 : Multicomplex R n) s = if s = ∅ then 1 else 0 := by
  rw [← prodUnit_empty n, coord_prodUnit]; simp only [eq_comm]

@[simp] theorem coord_algebraMap {n : ℕ} (r : R) (s : Finset (Fin n)) :
    coord (algebraMap R (Multicomplex R n) r) s = if s = ∅ then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, coord_smul, coord_one]; split_ifs <;> simp

@[simp] theorem coord_unit {n : ℕ} (k : Fin n) (s : Finset (Fin n)) :
    coord (unit R n k) s = if s = {k} then 1 else 0 := by
  rw [← prodUnit_singleton n k, coord_prodUnit]; simp only [eq_comm]

/-- Expansion of `x : Multicomplex R n` in the standard basis of composite imaginary units. -/
theorem repr_eq_sum {n : ℕ} (x : Multicomplex R n) :
    x = ∑ s : Finset (Fin n), coord x s • prodUnit R n s := by
  conv_lhs => rw [← (standardBasis R n).sum_repr x]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [coord_def, standardBasis_apply]

/-- Coordinate extensionality in `Multicomplex R n`. -/
theorem ext_coord {n : ℕ} {x y : Multicomplex R n}
    (h : ∀ s : Finset (Fin n), coord x s = coord y s) : x = y := by
  rw [repr_eq_sum x, repr_eq_sum y]; exact Finset.sum_congr rfl fun s _ ↦ by rw [h s]

private lemma mkSucc_eq_sum_coord {n : ℕ} (η₁ η₂ : Multicomplex R n) :
    mkSucc η₁ η₂ =
      ∑ t : Finset (Fin n), coord η₁ t • prodUnit R (n + 1) (t.map Fin.castSuccEmb) +
        ∑ t : Finset (Fin n),
          coord η₂ t • prodUnit R (n + 1) (insert (Fin.last n) (t.map Fin.castSuccEmb)) := by
  rw [mkSucc_eq_add]; conv_lhs => rw [repr_eq_sum η₁, repr_eq_sum η₂]
  simp only [map_sum, map_smul, Finset.mul_sum, Algebra.mul_smul_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun t _ ↦ by
    first | rw [prodUnit_castSucc] | rw [prodUnit_insert_last]

@[simp] theorem coord_mkSucc_map_castSucc {n : ℕ} (η₁ η₂ : Multicomplex R n)
    (s : Finset (Fin n)) : coord (mkSucc η₁ η₂) (s.map Fin.castSuccEmb) = coord η₁ s := by
  rw [mkSucc_eq_sum_coord, coord_add, coord_sum, coord_sum,
    Finset.sum_eq_single s (fun t _ hts ↦ by simp [(Finset.map_injective Fin.castSuccEmb).ne hts])
      (fun hs ↦ False.elim (hs (Finset.mem_univ s))),
    Finset.sum_eq_zero fun t _ ↦ by simp [insert_last_ne_map_castSucc t s]]
  simp

@[simp] theorem coord_mkSucc_insert_last {n : ℕ} (η₁ η₂ : Multicomplex R n)
    (s : Finset (Fin n)) :
    coord (mkSucc η₁ η₂) (insert (Fin.last n) (s.map Fin.castSuccEmb)) = coord η₂ s := by
  rw [mkSucc_eq_sum_coord, coord_add, coord_sum, coord_sum,
    Finset.sum_eq_zero fun t _ ↦ by simp [(insert_last_ne_map_castSucc s t).symm],
    Finset.sum_eq_single s (fun t _ hts ↦ by
      have hne : insert (Fin.last n) (t.map Fin.castSuccEmb) ≠
          insert (Fin.last n) (s.map Fin.castSuccEmb) := fun h ↦ hts <| by
        ext j; simpa [Fin.castSucc_ne_last] using Finset.ext_iff.mp h j.castSucc
      simp [hne]) (fun hs ↦ False.elim (hs (Finset.mem_univ s)))]
  simp

@[simp] theorem coord_reSucc {n : ℕ} (x : Multicomplex R (n + 1)) (s : Finset (Fin n)) :
    coord x.reSucc s = coord x (s.map Fin.castSuccEmb) := by
  rw [← coord_mkSucc_map_castSucc x.reSucc x.imSucc s, mkSucc_reSucc_imSucc]

@[simp] theorem coord_imSucc {n : ℕ} (x : Multicomplex R (n + 1)) (s : Finset (Fin n)) :
    coord x.imSucc s = coord x (insert (Fin.last n) (s.map Fin.castSuccEmb)) := by
  rw [← coord_mkSucc_insert_last x.reSucc x.imSucc s, mkSucc_reSucc_imSucc]

/-- Multiplication of two composite imaginary units:
`prodUnit R n s * prodUnit R n t = (-1 : R) ^ (s ∩ t).card • prodUnit R n (symmDiff s t)`. -/
theorem prodUnit_mul_prodUnit (n : ℕ) (s t : Finset (Fin n)) :
    prodUnit R n s * prodUnit R n t =
      (-1 : R) ^ (s ∩ t).card • prodUnit R n (symmDiff s t) := by
  induction s using Finset.induction_on with
  | empty => rw [← Finset.bot_eq_empty, bot_symmDiff]; simp
  | @insert a s ha ih =>
    rw [prodUnit_def, Finset.prod_insert ha, ← prodUnit_def, mul_assoc, ih, Algebra.mul_smul_comm]
    by_cases hat : a ∈ t
    · have hm : a ∈ symmDiff s t := Finset.mem_symmDiff.mpr (Or.inr ⟨hat, ha⟩)
      have hs : symmDiff (insert a s) t = (symmDiff s t).erase a := by
        ext x; by_cases hxa : x = a <;> simp [Finset.mem_symmDiff, hxa, ha, hat]
      have hi : insert a s ∩ t = insert a (s ∩ t) := by
        ext x; by_cases hxa : x = a <;> simp [hxa, hat]
      rw [hi, Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_inter.mp h).1),
        hs, pow_succ, mul_smul]
      congr 1
      rw [prodUnit_def, ← Finset.mul_prod_erase (symmDiff s t) (unit R n) hm, ← mul_assoc,
        unit_mul_unit, neg_one_mul, neg_one_smul, ← prodUnit_def]
    · have hs : symmDiff (insert a s) t = insert a (symmDiff s t) := by
        ext x; by_cases hxa : x = a <;> simp [Finset.mem_symmDiff, hxa, ha, hat]
      have hi : insert a s ∩ t = s ∩ t := by
        ext x; by_cases hxa : x = a <;> simp [hxa, hat]
      rw [hi, hs, prodUnit_def, prodUnit_def,
        Finset.prod_insert (by simp [Finset.mem_symmDiff, ha, hat])]

end Coordinates

section Euclidean

open scoped InnerProductSpace

/-- Canonical `ℝ`-linear equivalence identifying `Multicomplex ℝ n` with
`EuclideanSpace ℝ (Finset (Fin n))` via standard-basis coordinates. -/
noncomputable def toEuclidean (n : ℕ) :
    Multicomplex ℝ n ≃ₗ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  (standardBasis ℝ n).equivFun.trans
    (EuclideanSpace.equiv (Finset (Fin n)) ℝ).symm.toLinearEquiv

/-- Definition of `toEuclidean` in terms of `standardBasis` and `EuclideanSpace.equiv`. -/
theorem toEuclidean_def (n : ℕ) :
    toEuclidean n = (standardBasis ℝ n).equivFun.trans
      (EuclideanSpace.equiv (Finset (Fin n)) ℝ).symm.toLinearEquiv := by rw [toEuclidean]

@[simp] theorem toEuclidean_apply (n : ℕ) (x : Multicomplex ℝ n) (s : Finset (Fin n)) :
    toEuclidean n x s = coord x s := by rw [toEuclidean_def]; rfl

/-- Inverse of `toEuclidean n` reconstructs the linear combination of composite units. -/
theorem toEuclidean_symm_apply (n : ℕ) (v : EuclideanSpace ℝ (Finset (Fin n))) :
    (toEuclidean n).symm v = ∑ s : Finset (Fin n), v s • prodUnit ℝ n s := by
  apply ext_coord; intro s
  rw [← toEuclidean_apply, LinearEquiv.apply_symm_apply, coord_sum,
    Finset.sum_eq_single s (fun _ _ h ↦ by simp [h]) (fun h ↦ False.elim (h (Finset.mem_univ s)))]
  simp

/-- Standard Euclidean inner product on `Multicomplex ℝ n`. -/
noncomputable def inner {n : ℕ} (x y : Multicomplex ℝ n) : ℝ :=
  ⟪toEuclidean n x, toEuclidean n y⟫_ℝ

/-- Definition of `Multicomplex.inner` via `toEuclidean`. -/
theorem inner_def {n : ℕ} (x y : Multicomplex ℝ n) :
    inner x y = ⟪toEuclidean n x, toEuclidean n y⟫_ℝ := by rw [inner]

/-- Coordinate sum formula for `Multicomplex.inner`. -/
theorem inner_eq_sum {n : ℕ} (x y : Multicomplex ℝ n) :
    inner x y = ∑ s : Finset (Fin n), coord x s * coord y s := by
  rw [inner_def, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Symmetry of `Multicomplex.inner`. -/
theorem inner_symm {n : ℕ} (x y : Multicomplex ℝ n) : inner x y = inner y x := real_inner_comm _ _

/-- Nonnegativity of the self inner product `inner x x`. -/
theorem inner_self_nonneg {n : ℕ} (x : Multicomplex ℝ n) : 0 ≤ inner x x :=
  real_inner_self_nonneg

@[simp] theorem inner_smul_left {n : ℕ} (r : ℝ) (x y : Multicomplex ℝ n) :
    inner (r • x) y = r * inner x y := by simp [inner_def, real_inner_smul_left]

@[simp] theorem inner_smul_right {n : ℕ} (r : ℝ) (x y : Multicomplex ℝ n) :
    inner x (r • y) = r * inner x y := by simp [inner_def, real_inner_smul_right]

theorem inner_self_eq_zero {n : ℕ} {x : Multicomplex ℝ n} : inner x x = 0 ↔ x = 0 := by
  rw [inner_def, _root_.inner_self_eq_zero, (toEuclidean n).map_eq_zero_iff]

@[simp] theorem inner_prodUnit (n : ℕ) (s t : Finset (Fin n)) :
    inner (prodUnit ℝ n s) (prodUnit ℝ n t) = if s = t then 1 else 0 := by
  rw [inner_eq_sum, Finset.sum_eq_single s (fun _ _ h ↦ by simp [h.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ s)))]
  simp [eq_comm]

private lemma sum_finset_succ_eq {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Finset (Fin (n + 1)) → α) :
    ∑ t : Finset (Fin (n + 1)), f t =
      ∑ s : Finset (Fin n), f (s.map Fin.castSuccEmb) +
        ∑ s : Finset (Fin n), f (insert (Fin.last n) (s.map Fin.castSuccEmb)) := by
  rw [← Equiv.sum_comp (finsetSuccEquiv n).symm f, Fintype.sum_sum_type]; rfl

/-- Step orthogonality of `Multicomplex.inner` under `mkSucc`. -/
theorem inner_mkSucc {n : ℕ} (a₁ b₁ a₂ b₂ : Multicomplex ℝ n) :
    inner (mkSucc a₁ b₁) (mkSucc a₂ b₂) = inner a₁ a₂ + inner b₁ b₂ := by
  rw [inner_eq_sum, sum_finset_succ_eq]
  simp only [coord_mkSucc_map_castSucc, coord_mkSucc_insert_last, inner_eq_sum]

/-- Squared Euclidean norm on `Multicomplex ℝ n`. -/
noncomputable def euclidNormSq {n : ℕ} (x : Multicomplex ℝ n) : ℝ := ‖toEuclidean n x‖ ^ 2

/-- Definition of `euclidNormSq` via `toEuclidean`. -/
theorem euclidNormSq_def {n : ℕ} (x : Multicomplex ℝ n) :
    euclidNormSq x = ‖toEuclidean n x‖ ^ 2 := by rw [euclidNormSq]

/-- Coordinate sum formula for `euclidNormSq`. -/
theorem euclidNormSq_eq_sum {n : ℕ} (x : Multicomplex ℝ n) :
    euclidNormSq x = ∑ s : Finset (Fin n), coord x s ^ 2 := by
  rw [euclidNormSq_def, EuclideanSpace.real_norm_sq_eq]; simp

/-- Identity relating `euclidNormSq` and the self inner product. -/
theorem euclidNormSq_eq_inner {n : ℕ} (x : Multicomplex ℝ n) : euclidNormSq x = inner x x := by
  rw [euclidNormSq_def, inner_def, real_inner_self_eq_norm_sq]

@[simp] theorem euclidNormSq_smul {n : ℕ} (r : ℝ) (x : Multicomplex ℝ n) :
    euclidNormSq (r • x) = r ^ 2 * euclidNormSq x := by
  rw [euclidNormSq_eq_inner, inner_smul_left, inner_smul_right, ← euclidNormSq_eq_inner]; ring

theorem euclidNormSq_mkSucc {n : ℕ} (a b : Multicomplex ℝ n) :
    euclidNormSq (mkSucc a b) = euclidNormSq a + euclidNormSq b := by
  rw [euclidNormSq_eq_inner, inner_mkSucc, ← euclidNormSq_eq_inner, ← euclidNormSq_eq_inner]

end Euclidean

section L1Banach

/-- Type wrapper equipping `Multicomplex ℝ n` with the submultiplicative `L¹` norm
`‖x‖ = ∑ s, |coord x.toMulticomplex s|` for Banach-algebra calculus and exponentials. -/
@[ext]
structure WithL1Norm (n : ℕ) where
  /-- Constructor wrapping a real multicomplex element in `WithL1Norm`. -/
  ofMulticomplex ::
  /-- Underlying real multicomplex element. -/
  toMulticomplex : Multicomplex ℝ n

@[simp] theorem WithL1Norm.toMulticomplex_ofMulticomplex {n : ℕ} (x : Multicomplex ℝ n) :
    (WithL1Norm.ofMulticomplex x).toMulticomplex = x := rfl

@[simp] theorem WithL1Norm.ofMulticomplex_toMulticomplex {n : ℕ} (x : WithL1Norm n) :
    WithL1Norm.ofMulticomplex x.toMulticomplex = x := rfl

namespace WithL1Norm

noncomputable instance instNorm (n : ℕ) : Norm (WithL1Norm n) where
  norm x := ∑ s : Finset (Fin n), |coord x.toMulticomplex s|

/-- Formula for the `L¹` norm on `WithL1Norm n`. -/
theorem norm_def (n : ℕ) (x : WithL1Norm n) :
    ‖x‖ = ∑ s : Finset (Fin n), |coord x.toMulticomplex s| := rfl

private theorem norm_sum_le_aux {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Multicomplex ℝ n) :
    ‖ofMulticomplex (∑ i ∈ s, f i)‖ ≤ ∑ i ∈ s, ‖ofMulticomplex (f i)‖ := by
  simp_rw [norm_def, coord_sum]
  calc ∑ t : Finset (Fin n), |∑ i ∈ s, coord (f i) t|
      ≤ ∑ t : Finset (Fin n), ∑ i ∈ s, |coord (f i) t| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, ∑ t : Finset (Fin n), |coord (f i) t| := Finset.sum_comm

private theorem norm_smul_prodUnit (n : ℕ) (r : ℝ) (t : Finset (Fin n)) :
    ‖ofMulticomplex (r • prodUnit ℝ n t)‖ = |r| := by
  rw [norm_def, Finset.sum_eq_single t (fun _ _ h ↦ by simp [h.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ t)))]
  simp

noncomputable instance instCommRing (n : ℕ) : CommRing (WithL1Norm n) :=
  let _ : Zero (WithL1Norm n) := ⟨⟨0⟩⟩
  let _ : One (WithL1Norm n) := ⟨⟨1⟩⟩
  let _ : Add (WithL1Norm n) := ⟨fun x y ↦ ⟨x.toMulticomplex + y.toMulticomplex⟩⟩
  let _ : Mul (WithL1Norm n) := ⟨fun x y ↦ ⟨x.toMulticomplex * y.toMulticomplex⟩⟩
  let _ : Neg (WithL1Norm n) := ⟨fun x ↦ ⟨-x.toMulticomplex⟩⟩
  let _ : Sub (WithL1Norm n) := ⟨fun x y ↦ ⟨x.toMulticomplex - y.toMulticomplex⟩⟩
  let _ : SMul ℕ (WithL1Norm n) := ⟨fun k x ↦ ⟨k • x.toMulticomplex⟩⟩
  let _ : SMul ℤ (WithL1Norm n) := ⟨fun k x ↦ ⟨k • x.toMulticomplex⟩⟩
  let _ : Pow (WithL1Norm n) ℕ := ⟨fun x k ↦ ⟨x.toMulticomplex ^ k⟩⟩
  let _ : NatCast (WithL1Norm n) := ⟨fun k ↦ ⟨k⟩⟩
  let _ : IntCast (WithL1Norm n) := ⟨fun k ↦ ⟨k⟩⟩
  Function.Injective.commRing toMulticomplex (fun _ _ h ↦ by ext1; exact h)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

noncomputable instance instNormedCommRing (n : ℕ) : NormedCommRing (WithL1Norm n) :=
  let _ : SMul ℝ (WithL1Norm n) := ⟨fun r x ↦ ⟨r • x.toMulticomplex⟩⟩
  let _ : Module ℝ (WithL1Norm n) := Function.Injective.module ℝ
    ⟨⟨toMulticomplex, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ h ↦ by ext1; exact h) (fun _ _ ↦ rfl)
  let core : NormedSpace.Core ℝ (WithL1Norm n) :=
    { norm_nonneg := fun x ↦ by rw [norm_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      norm_smul := fun r x ↦ by
        simp only [norm_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by
          change |coord (r • x.toMulticomplex) s| = |r| * |coord x.toMulticomplex s|
          rw [coord_smul, abs_mul]
      norm_triangle := fun x y ↦ by
        simp only [norm_def, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun s _ ↦ by
          change |coord (x.toMulticomplex + y.toMulticomplex) s| ≤ _
          rw [coord_add]; exact abs_add_le _ _
      norm_eq_zero_iff := fun x ↦ by
        rw [norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
        refine ⟨fun h ↦ by
          ext1; change x.toMulticomplex = 0
          exact ext_coord fun s ↦ by simpa using h s (Finset.mem_univ s),
          fun h s _ ↦ by subst h; change |coord (0 : Multicomplex ℝ n) s| = 0; simp⟩ }
  { instCommRing n, NormedAddCommGroup.ofCore core with
    norm_mul_le := fun x y ↦ by
      have hexp : x.toMulticomplex * y.toMulticomplex =
          ∑ s : Finset (Fin n), ∑ t : Finset (Fin n),
            (coord x.toMulticomplex s * coord y.toMulticomplex t * (-1 : ℝ) ^ (s ∩ t).card) •
              prodUnit ℝ n (symmDiff s t) := by
        conv_lhs => rw [repr_eq_sum x.toMulticomplex, repr_eq_sum y.toMulticomplex]
        simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          prodUnit_mul_prodUnit, smul_smul]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by
          congr 1; ring
      change ‖ofMulticomplex (x.toMulticomplex * y.toMulticomplex)‖ ≤ ‖x‖ * ‖y‖
      rw [hexp]
      refine (norm_sum_le_aux _ _).trans ?_
      have hterm : ∀ s : Finset (Fin n),
          ‖ofMulticomplex (∑ t : Finset (Fin n), (coord x.toMulticomplex s *
            coord y.toMulticomplex t * (-1 : ℝ) ^ (s ∩ t).card) •
            prodUnit ℝ n (symmDiff s t))‖ ≤ |coord x.toMulticomplex s| * ‖y‖ := fun s ↦
        (norm_sum_le_aux _ _).trans <| by
          simp_rw [norm_smul_prodUnit, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            ← Finset.mul_sum, ← norm_def n y]
          exact le_rfl
      exact (Finset.sum_le_sum fun s _ ↦ hterm s).trans_eq
        (by rw [← Finset.sum_mul, ← norm_def n x]) }

noncomputable instance instNormOneClass (n : ℕ) : NormOneClass (WithL1Norm n) where
  norm_one := by
    change ‖ofMulticomplex (1 : Multicomplex ℝ n)‖ = 1
    rw [← prodUnit_empty n, ← one_smul ℝ (prodUnit ℝ n ∅), norm_smul_prodUnit, abs_one]

noncomputable instance instNormedAlgebraReal (n : ℕ) : NormedAlgebra ℝ (WithL1Norm n) where
  smul r x := ⟨r • x.toMulticomplex⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap ℝ (Multicomplex ℝ n) r⟩
      map_one' := by ext1; exact map_one _
      map_mul' := fun _ _ ↦ by ext1; exact map_mul _ _ _
      map_zero' := by ext1; exact map_zero _
      map_add' := fun _ _ ↦ by ext1; exact map_add _ _ _ }
  commutes' _ x := by ext1; exact Algebra.commutes _ x.toMulticomplex
  smul_def' _ x := by ext1; exact Algebra.smul_def _ x.toMulticomplex
  norm_smul_le r x := by
    simp only [norm_def, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun s _ ↦ by
      change |coord (r • x.toMulticomplex) s| = |r| * |coord x.toMulticomplex s|
      rw [coord_smul, abs_mul]).le

noncomputable instance instNormedAlgebraRat (n : ℕ) : NormedAlgebra ℚ (WithL1Norm n) :=
  NormedAlgebra.restrictScalars ℚ ℝ (WithL1Norm n)

@[simp] theorem toMulticomplex_zero {n : ℕ} : (0 : WithL1Norm n).toMulticomplex = 0 := rfl

@[simp] theorem toMulticomplex_one {n : ℕ} : (1 : WithL1Norm n).toMulticomplex = 1 := rfl

@[simp] theorem toMulticomplex_add {n : ℕ} (x y : WithL1Norm n) :
    (x + y).toMulticomplex = x.toMulticomplex + y.toMulticomplex := rfl

@[simp] theorem toMulticomplex_mul {n : ℕ} (x y : WithL1Norm n) :
    (x * y).toMulticomplex = x.toMulticomplex * y.toMulticomplex := rfl

@[simp] theorem toMulticomplex_smul {n : ℕ} (r : ℝ) (x : WithL1Norm n) :
    (r • x).toMulticomplex = r • x.toMulticomplex := rfl

@[simp] theorem toMulticomplex_algebraMap {n : ℕ} (r : ℝ) :
    (algebraMap ℝ (WithL1Norm n) r).toMulticomplex = algebraMap ℝ (Multicomplex ℝ n) r := rfl

/-- Canonical `ℝ`-algebra isomorphism between `WithL1Norm n` and `Multicomplex ℝ n`. -/
noncomputable def equivMulticomplex (n : ℕ) : WithL1Norm n ≃ₐ[ℝ] Multicomplex ℝ n where
  toFun := toMulticomplex
  invFun := ofMulticomplex
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toMulticomplex_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → WithL1Norm n) :
    (∏ i ∈ s, f i).toMulticomplex = ∏ i ∈ s, (f i).toMulticomplex :=
  map_prod (equivMulticomplex n) f s

noncomputable instance instModuleFinite (n : ℕ) : Module.Finite ℝ (WithL1Norm n) :=
  Module.Finite.equiv (equivMulticomplex n).symm.toLinearEquiv

noncomputable instance instCompleteSpace (n : ℕ) : CompleteSpace (WithL1Norm n) :=
  FiniteDimensional.completeSpace ℝ (WithL1Norm n)

/-- `‖(1 : WithL1Norm n)‖ = 1` for every dimension `n : ℕ` (including `n = 0`). -/
theorem norm_one_eq (n : ℕ) : ‖(1 : WithL1Norm n)‖ = 1 := norm_one

end WithL1Norm

private lemma alg_unit_mul_aux {n : ℕ} (a b c d : ℝ) {u : Multicomplex ℝ n} (hu : u * u = -1) :
    (algebraMap ℝ (Multicomplex ℝ n) a + b • u) * (algebraMap ℝ (Multicomplex ℝ n) c + d • u) =
      algebraMap ℝ (Multicomplex ℝ n) (a * c - b * d) + (a * d + b * c) • u := by
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, hu, smul_neg, smul_smul, sub_smul, add_smul]
  rw [mul_comm c a, mul_comm d a, mul_comm c b, mul_comm d b, sub_eq_add_neg]; abel

private noncomputable def complexToWithL1Hom (n : ℕ) (k : Fin n) : ℂ →ₐ[ℝ] WithL1Norm n where
  toFun z := WithL1Norm.ofMulticomplex (algebraMap ℝ (Multicomplex ℝ n) z.re + z.im • unit ℝ n k)
  map_one' := by ext1; simp
  map_mul' z w := by
    ext1; simp only [WithL1Norm.toMulticomplex_mul, Complex.mul_re, Complex.mul_im]
    exact (alg_unit_mul_aux z.re z.im w.re w.im (unit_mul_unit n k)).symm
  map_zero' := by ext1; simp
  map_add' z w := by
    ext1; simp only [WithL1Norm.toMulticomplex_add, Complex.add_re, Complex.add_im, map_add,
      add_smul]; abel
  commutes' _ := by ext1; simp

/-- Euler formula in `WithL1Norm n`: `exp (θ • i_{k+1}) = cos θ + sin θ • i_{k+1}`. -/
theorem exp_smul_unit (n : ℕ) (k : Fin n) (θ : ℝ) :
    NormedSpace.exp (WithL1Norm.ofMulticomplex (θ • unit ℝ n k)) =
      WithL1Norm.ofMulticomplex
        (algebraMap ℝ (Multicomplex ℝ n) (Real.cos θ) + Real.sin θ • unit ℝ n k) := by
  let φ := complexToWithL1Hom n k
  have harg : φ ((θ : ℂ) * Complex.I) = WithL1Norm.ofMulticomplex (θ • unit ℝ n k) := by
    ext1; simp [φ, complexToWithL1Hom]
  have hmap := NormedSpace.map_exp φ φ.toLinearMap.continuous_of_finiteDimensional
    ((θ : ℂ) * Complex.I)
  rw [harg, ← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I] at hmap
  rw [← hmap]; ext1
  simp [φ, complexToWithL1Hom, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

end L1Banach

section Rotations

/-- Simple multicomplex rotation factor `expUnit n k θ = cos θ + sin θ • unit ℝ n k`. -/
noncomputable def expUnit (n : ℕ) (k : Fin n) (θ : ℝ) : Multicomplex ℝ n :=
  algebraMap ℝ (Multicomplex ℝ n) (Real.cos θ) + Real.sin θ • unit ℝ n k

/-- Explicit formula for `expUnit`. -/
theorem expUnit_def (n : ℕ) (k : Fin n) (θ : ℝ) :
    expUnit n k θ = algebraMap ℝ (Multicomplex ℝ n) (Real.cos θ) + Real.sin θ • unit ℝ n k := by
  rw [expUnit]

@[simp] theorem expUnit_zero (n : ℕ) (k : Fin n) : expUnit n k 0 = 1 := by simp [expUnit_def]

@[simp] theorem expUnit_pi (n : ℕ) (k : Fin n) : expUnit n k Real.pi = -1 := by simp [expUnit_def]

/-- Multiplicative addition law for `expUnit`. -/
theorem expUnit_add (n : ℕ) (k : Fin n) (α β : ℝ) :
    expUnit n k (α + β) = expUnit n k α * expUnit n k β := by
  rw [expUnit_def, expUnit_def, expUnit_def, Real.cos_add, Real.sin_add,
    add_comm (Real.sin α * Real.cos β),
    ← alg_unit_mul_aux (Real.cos α) (Real.sin α) (Real.cos β) (Real.sin β) (unit_mul_unit n k)]

/-- Negating the angle negates the imaginary component of `expUnit`. -/
theorem expUnit_neg (n : ℕ) (k : Fin n) (θ : ℝ) :
    expUnit n k (-θ) =
      algebraMap ℝ (Multicomplex ℝ n) (Real.cos θ) - Real.sin θ • unit ℝ n k := by
  rw [expUnit_def, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]

/-- Product of `expUnit n k θ` and `expUnit n k (-θ)` is `1`. -/
theorem expUnit_mul_neg (n : ℕ) (k : Fin n) (θ : ℝ) :
    expUnit n k θ * expUnit n k (-θ) = 1 := by
  rw [← expUnit_add, add_neg_cancel, expUnit_zero]

/-- Identification of `expUnit` with `NormedSpace.exp` inside `WithL1Norm n`. -/
theorem WithL1Norm.ofMulticomplex_expUnit (n : ℕ) (k : Fin n) (θ : ℝ) :
    WithL1Norm.ofMulticomplex (expUnit n k θ) =
      NormedSpace.exp (WithL1Norm.ofMulticomplex (θ • unit ℝ n k)) := by
  rw [exp_smul_unit, expUnit_def]

@[simp] theorem expUnit_castSucc (n : ℕ) (k : Fin n) (θ : ℝ) :
    expUnit (n + 1) k.castSucc θ = stepHom ℝ n (expUnit n k θ) := by
  rw [expUnit_def, expUnit_def, map_add, map_smul, AlgHom.commutes, unit_castSucc]

@[simp] theorem expUnit_last (n : ℕ) (θ : ℝ) :
    expUnit (n + 1) (Fin.last n) θ =
      mkSucc (algebraMap ℝ (Multicomplex ℝ n) (Real.cos θ))
        (algebraMap ℝ (Multicomplex ℝ n) (Real.sin θ)) := by
  rw [expUnit_def, unit_last, mkSucc_eq_add]
  simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, mul_smul_comm, mul_one]

theorem coord_expUnit (n : ℕ) (k : Fin n) (θ : ℝ) (s : Finset (Fin n)) :
    coord (expUnit n k θ) s =
      if s = ∅ then Real.cos θ else if s = {k} then Real.sin θ else 0 := by
  rw [expUnit_def, coord_add, coord_algebraMap, coord_smul, coord_unit]
  split_ifs with h1 h2
  · subst h1; exact absurd h2.symm (Finset.singleton_nonempty k).ne_empty
  all_goals simp

/-- Product of `n` simple multicomplex rotations parameterized by `θ : Fin n → ℝ`. -/
noncomputable def rotProd (n : ℕ) (θ : Fin n → ℝ) : Multicomplex ℝ n :=
  ∏ k : Fin n, expUnit n k (θ k)

/-- Explicit product definition of `rotProd`. -/
theorem rotProd_def (n : ℕ) (θ : Fin n → ℝ) :
    rotProd n θ = ∏ k : Fin n, expUnit n k (θ k) := by rw [rotProd]

/-- In dimension `0`, the empty rotation product equals `1`. -/
@[simp] theorem rotProd_zero_dim (θ : Fin 0 → ℝ) : rotProd 0 θ = 1 := by
  rw [rotProd_def, Finset.univ_eq_empty, Finset.prod_empty]

/-- Inductive decomposition of `rotProd (n + 1)` via `mkSucc` and the last angle. -/
theorem rotProd_succ (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    rotProd (n + 1) θ =
      mkSucc (Real.cos (θ (Fin.last n)) • rotProd n (fun k ↦ θ k.castSucc))
        (Real.sin (θ (Fin.last n)) • rotProd n (fun k ↦ θ k.castSucc)) := by
  rw [rotProd_def, Fin.prod_univ_castSucc]
  have hpref : (∏ k : Fin n, expUnit (n + 1) k.castSucc (θ k.castSucc)) =
      stepHom ℝ n (rotProd n (fun k ↦ θ k.castSucc)) := by
    rw [rotProd_def, map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ expUnit_castSucc n k (θ k.castSucc)
  rw [hpref, expUnit_last]; ext <;> simp [Algebra.commutes, Algebra.smul_def]

@[simp] theorem reSucc_rotProd (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    (rotProd (n + 1) θ).reSucc = Real.cos (θ (Fin.last n)) • rotProd n (fun k ↦ θ k.castSucc) :=
  by rw [rotProd_succ, reSucc_mkSucc]

@[simp] theorem imSucc_rotProd (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    (rotProd (n + 1) θ).imSucc = Real.sin (θ (Fin.last n)) • rotProd n (fun k ↦ θ k.castSucc) :=
  by rw [rotProd_succ, imSucc_mkSucc]

@[simp] theorem rotProd_zero (n : ℕ) : rotProd n 0 = 1 := by simp [rotProd_def]

/-- Exponential-of-sum representation of `rotProd n θ` in `WithL1Norm n`. -/
theorem rotProd_exp_sum (n : ℕ) (θ : Fin n → ℝ) :
    WithL1Norm.ofMulticomplex (rotProd n θ) =
      NormedSpace.exp (WithL1Norm.ofMulticomplex (∑ k : Fin n, θ k • unit ℝ n k)) := by
  have hsum : WithL1Norm.ofMulticomplex (∑ k : Fin n, θ k • unit ℝ n k) =
      ∑ k : Fin n, WithL1Norm.ofMulticomplex (θ k • unit ℝ n k) :=
    map_sum (WithL1Norm.equivMulticomplex n).symm (fun k ↦ θ k • unit ℝ n k) Finset.univ
  rw [hsum, NormedSpace.exp_sum]
  ext1; rw [WithL1Norm.toMulticomplex_prod, WithL1Norm.toMulticomplex_ofMulticomplex, rotProd_def]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [← WithL1Norm.ofMulticomplex_expUnit, WithL1Norm.toMulticomplex_ofMulticomplex]

/-- Standard-basis coordinates of `rotProd n θ` are products of sines on `s` and cosines on
`sᶜ`. -/
theorem coord_rotProd (n : ℕ) (θ : Fin n → ℝ) (s : Finset (Fin n)) :
    coord (rotProd n θ) s = (∏ k ∈ s, Real.sin (θ k)) * (∏ k ∈ sᶜ, Real.cos (θ k)) := by
  induction n with
  | zero => obtain rfl : s = ∅ := Subsingleton.elim s ∅; simp
  | succ n ih =>
    let θ' : Fin n → ℝ := fun j ↦ θ j.castSucc
    let s' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ s
    by_cases hlast : Fin.last n ∈ s
    · have hs : s = insert (Fin.last n) (s'.map Fin.castSuccEmb) := by
        ext k; exact Fin.lastCases (by simp [hlast])
          (fun j ↦ by simp [s', Fin.castSucc_ne_last, Fin.castSucc_inj]) k
      have hsc : sᶜ = (s'ᶜ).map Fin.castSuccEmb := by
        ext k; exact Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [s', Fin.castSucc_inj]) k
      conv_lhs => rw [hs, ← coord_imSucc, imSucc_rotProd, coord_smul, ih θ' s']
      conv_rhs => rw [hsc, hs, Finset.prod_insert (finset_castSuccEmb_not_mem_last n s'),
        Finset.prod_map, Finset.prod_map]
      simp [θ', mul_assoc]
    · have hs : s = s'.map Fin.castSuccEmb := by
        ext k; exact Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [s', Fin.castSucc_inj]) k
      have hsc : sᶜ = insert (Fin.last n) ((s'ᶜ).map Fin.castSuccEmb) := by
        ext k; exact Fin.lastCases (by simp [hlast])
          (fun j ↦ by simp [s', Fin.castSucc_ne_last, Fin.castSucc_inj]) k
      conv_lhs => rw [hs, ← coord_reSucc, reSucc_rotProd, coord_smul, ih θ' s']
      conv_rhs => rw [hsc, hs, Finset.prod_map,
        Finset.prod_insert (finset_castSuccEmb_not_mem_last n s'ᶜ), Finset.prod_map]
      simp [θ']; ring

private lemma finset_Iio_last (n : ℕ) :
    Finset.Iio (Fin.last n) = Finset.univ.map Fin.castSuccEmb := by
  ext k; exact Fin.lastCases (by simp) (fun j ↦ by simp) k

private lemma finset_Iio_castSucc (n : ℕ) (j : Fin n) :
    Finset.Iio j.castSucc = (Finset.Iio j).map Fin.castSuccEmb := by
  ext k; exact Fin.lastCases (by simp) (fun m ↦ by simp [Fin.castSucc_lt_castSucc_iff]) k

private lemma finset_Ioi_castSucc (n : ℕ) (j : Fin n) :
    Finset.Ioi j.castSucc = insert (Fin.last n) ((Finset.Ioi j).map Fin.castSuccEmb) := by
  ext k; exact Fin.lastCases (by simp [Fin.castSucc_lt_last])
    (fun m ↦ by simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, Fin.le_last]) k

/-- Partial factorization theorem for simple multicomplex rotation products. -/
theorem rotProd_eq_cos_add_sum (n : ℕ) (θ : Fin n → ℝ) :
    rotProd n θ =
      algebraMap ℝ (Multicomplex ℝ n) (∏ k : Fin n, Real.cos (θ k)) +
        ∑ k : Fin n, unit ℝ n k *
          ((Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) •
            ∏ m ∈ Finset.Iio k, expUnit n m (θ m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let θ' : Fin n → ℝ := fun j ↦ θ j.castSucc
    rw [rotProd_succ, mkSucc_eq_add, Fin.sum_univ_castSucc]
    have hcos : algebraMap ℝ (Multicomplex ℝ (n + 1)) (∏ k : Fin (n + 1), Real.cos (θ k)) =
        Real.cos (θ (Fin.last n)) •
          stepHom ℝ n (algebraMap ℝ (Multicomplex ℝ n) (∏ j : Fin n, Real.cos (θ' j))) := by
      rw [Fin.prod_univ_castSucc, mul_comm, AlgHom.commutes, map_mul, Algebra.smul_def]
    have hlast : unit ℝ (n + 1) (Fin.last n) *
        ((Real.sin (θ (Fin.last n)) * ∏ ℓ ∈ Finset.Ioi (Fin.last n), Real.cos (θ ℓ)) •
          ∏ m ∈ Finset.Iio (Fin.last n), expUnit (n + 1) m (θ m)) =
        omegaSucc ℝ n * stepHom ℝ n (Real.sin (θ (Fin.last n)) • rotProd n θ') := by
      have hIoi : Finset.Ioi (Fin.last n) = ∅ := by ext k; simp [Fin.not_lt.mpr (Fin.le_last k)]
      have hIio : ∏ m ∈ Finset.Iio (Fin.last n), expUnit (n + 1) m (θ m) =
          stepHom ℝ n (rotProd n θ') := by
        rw [finset_Iio_last, Finset.prod_map, rotProd_def, map_prod]
        exact Finset.prod_congr rfl fun j _ ↦ expUnit_castSucc n j (θ' j)
      rw [unit_last, hIoi, Finset.prod_empty, mul_one, hIio, map_smul]
    have hsum : ∑ j : Fin n, unit ℝ (n + 1) j.castSucc *
        ((Real.sin (θ' j) * ∏ ℓ ∈ Finset.Ioi j.castSucc, Real.cos (θ ℓ)) •
          ∏ m ∈ Finset.Iio j.castSucc, expUnit (n + 1) m (θ m)) =
        Real.cos (θ (Fin.last n)) • stepHom ℝ n (∑ j : Fin n, unit ℝ n j *
          ((Real.sin (θ' j) * ∏ ℓ ∈ Finset.Ioi j, Real.cos (θ' ℓ)) •
            ∏ m ∈ Finset.Iio j, expUnit n m (θ' m))) := by
      rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hIoi : ∏ ℓ ∈ Finset.Ioi j.castSucc, Real.cos (θ ℓ) =
          Real.cos (θ (Fin.last n)) * ∏ ℓ ∈ Finset.Ioi j, Real.cos (θ' ℓ) := by
        rw [finset_Ioi_castSucc, Finset.prod_insert (finset_castSuccEmb_not_mem_last n _),
          Finset.prod_map]; rfl
      have hIio : ∏ m ∈ Finset.Iio j.castSucc, expUnit (n + 1) m (θ m) =
          stepHom ℝ n (∏ m ∈ Finset.Iio j, expUnit n m (θ' m)) := by
        rw [finset_Iio_castSucc, Finset.prod_map, map_prod]
        exact Finset.prod_congr rfl fun m _ ↦ expUnit_castSucc n m (θ' m)
      rw [unit_castSucc, hIoi, hIio, map_mul, map_smul, Algebra.mul_smul_comm,
        Algebra.mul_smul_comm, smul_smul]; congr 1; ring
    rw [hlast, ← add_assoc, hsum, hcos, ← smul_add, ← map_add, ← ih θ', ← map_smul]

/-- Euclidean inner product of two simple rotation products `rotProd n α` and `rotProd n β`. -/
theorem inner_rotProd (n : ℕ) (α β : Fin n → ℝ) :
    inner (rotProd n α) (rotProd n β) = ∏ k : Fin n, Real.cos (α k - β k) := by
  induction n with
  | zero =>
    simp only [rotProd_zero_dim, Finset.univ_eq_empty, Finset.prod_empty]
    rw [← prodUnit_empty 0, inner_prodUnit]; simp
  | succ n ih =>
    rw [rotProd_succ, rotProd_succ, inner_mkSucc, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, ih (fun j ↦ α j.castSucc) (fun j ↦ β j.castSucc),
      Fin.prod_univ_castSucc, Real.cos_sub]; ring

/-- Every simple rotation product has squared Euclidean norm `1`. -/
theorem euclidNormSq_rotProd (n : ℕ) (θ : Fin n → ℝ) :
    euclidNormSq (rotProd n θ) = 1 := by
  rw [euclidNormSq_eq_inner, inner_rotProd]; simp

/-- Every simple rotation product lies on the unit Euclidean sphere. -/
theorem norm_toEuclidean_rotProd (n : ℕ) (θ : Fin n → ℝ) :
    ‖toEuclidean n (rotProd n θ)‖ = 1 := by
  have hsq : ‖toEuclidean n (rotProd n θ)‖ ^ 2 = 1 := by
    rw [← euclidNormSq_def, euclidNormSq_rotProd]
  nlinarith [norm_nonneg (toEuclidean n (rotProd n θ))]

/-- Fundamental domain `[0, 2π) × [0, π)^{n-1}` for multicomplex rotation angle tuples. -/
def fundamentalDomain (n : ℕ) : Set (Fin n → ℝ) :=
  {θ : Fin n → ℝ |
    (∀ h0 : 0 < n, θ ⟨0, h0⟩ ∈ Set.Ico 0 (2 * Real.pi)) ∧
      ∀ k : Fin n, 0 < k.val → θ k ∈ Set.Ico 0 Real.pi}

@[simp] theorem mem_fundamentalDomain_iff (n : ℕ) (θ : Fin n → ℝ) :
    θ ∈ fundamentalDomain n ↔
      (∀ h0 : 0 < n, θ ⟨0, h0⟩ ∈ Set.Ico 0 (2 * Real.pi)) ∧
        ∀ k : Fin n, 0 < k.val → θ k ∈ Set.Ico 0 Real.pi := by
  rw [fundamentalDomain]; rfl

private lemma eq_of_cos_sin_mem_Ico {a b : ℝ}
    (ha : a ∈ Set.Ico 0 (2 * Real.pi)) (hb : b ∈ Set.Ico 0 (2 * Real.pi))
    (hcos : Real.cos a = Real.cos b) (hsin : Real.sin a = Real.sin b) : a = b := by
  have hexp : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hm_real : a = b + (m : ℝ) * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im] using congrArg Complex.im hm
  have hm0 : m = 0 := by
    have : m < 1 := by exact_mod_cast (by nlinarith [Real.two_pi_pos, ha.2, hb.1] : (m : ℝ) < 1)
    have : (-1 : ℤ) < m := by
      exact_mod_cast (by nlinarith [Real.two_pi_pos, ha.1, hb.2] : (-1 : ℝ) < (m : ℝ))
    omega
  rw [hm0] at hm_real; simpa using hm_real

private lemma mem_fundamentalDomain_init {n : ℕ} {θ : Fin (n + 1) → ℝ}
    (hθ : θ ∈ fundamentalDomain (n + 1)) :
    (fun k : Fin n ↦ θ k.castSucc) ∈ fundamentalDomain n := by
  rw [mem_fundamentalDomain_iff] at hθ ⊢
  exact ⟨fun _ ↦ hθ.1 (Nat.zero_lt_succ n), fun k hk ↦ hθ.2 k.castSucc hk⟩

private lemma eq_zero_of_sin_eq_zero_mem_Ico {a : ℝ}
    (ha : a ∈ Set.Ico 0 Real.pi) (hsin : Real.sin a = 0) : a = 0 := by
  by_contra ha0
  exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne ha.1 (Ne.symm ha0)) ha.2).ne' hsin

/-- Injectivity of `rotProd n` on the fundamental domain `[0, 2π) × [0, π)^{n-1}`. -/
theorem rotProd_injOn (n : ℕ) : Set.InjOn (rotProd n) (fundamentalDomain n) := by
  induction n with
  | zero => intro α _ β _ _; exact Subsingleton.elim α β
  | succ n ih =>
    cases n with
    | zero =>
      intro α hα β hβ heq; rw [mem_fundamentalDomain_iff] at hα hβ
      have hre := congrArg (fun x ↦ equivZero ℝ x.reSucc) heq
      have him := congrArg (fun x ↦ equivZero ℝ x.imSucc) heq
      simp only [reSucc_rotProd, imSucc_rotProd, rotProd_zero_dim, Algebra.smul_def, mul_one,
        equivZero_apply, Fin.last_zero] at hre him
      have ha0 := eq_of_cos_sin_mem_Ico (hα.1 (Nat.zero_lt_succ 0)) (hβ.1 (Nat.zero_lt_succ 0))
        hre him
      ext i; exact (Fin.eq_zero i).symm ▸ ha0
    | succ m =>
      intro α hα β hβ heq
      let n := m + 1
      let α' : Fin n → ℝ := fun k ↦ α k.castSucc
      let β' : Fin n → ℝ := fun k ↦ β k.castSucc
      have hα' := mem_fundamentalDomain_init hα
      have hβ' := mem_fundamentalDomain_init hβ
      have hre : Real.cos (α (Fin.last n)) • rotProd n α' =
          Real.cos (β (Fin.last n)) • rotProd n β' := by simpa using congrArg reSucc heq
      have him : Real.sin (α (Fin.last n)) • rotProd n α' =
          Real.sin (β (Fin.last n)) • rotProd n β' := by simpa using congrArg imSucc heq
      have ha := (mem_fundamentalDomain_iff (n + 1) α).mp hα |>.2 (Fin.last n) (Nat.zero_lt_succ m)
      have hb := (mem_fundamentalDomain_iff (n + 1) β).mp hβ |>.2 (Fin.last n) (Nat.zero_lt_succ m)
      have hsin_sq : Real.sin (α (Fin.last n)) ^ 2 = Real.sin (β (Fin.last n)) ^ 2 := by
        simpa [euclidNormSq_smul, euclidNormSq_rotProd] using congrArg euclidNormSq him
      have hsin : Real.sin (α (Fin.last n)) = Real.sin (β (Fin.last n)) := by
        nlinarith [sq_nonneg (Real.sin (α (Fin.last n)) - Real.sin (β (Fin.last n))),
          Real.sin_nonneg_of_mem_Icc ⟨ha.1, ha.2.le⟩, Real.sin_nonneg_of_mem_Icc ⟨hb.1, hb.2.le⟩]
      have hpair : α (Fin.last n) = β (Fin.last n) ∧ α' = β' := by
        by_cases h0 : Real.sin (α (Fin.last n)) = 0
        · have ha0 := eq_zero_of_sin_eq_zero_mem_Ico ha h0
          have hb0 := eq_zero_of_sin_eq_zero_mem_Ico hb (hsin.symm.trans h0)
          rw [ha0, hb0, Real.cos_zero, one_smul, one_smul] at hre
          exact ⟨ha0.trans hb0.symm, ih hα' hβ' hre⟩
        · have hrot : rotProd n α' = rotProd n β' :=
            smul_right_injective (Multicomplex ℝ n) h0 (hsin ▸ him)
          have hcos : Real.cos (α (Fin.last n)) = Real.cos (β (Fin.last n)) := by
            have := congrArg (fun x ↦ inner x (rotProd n β')) (hrot ▸ hre)
            simpa [inner_smul_left, ← euclidNormSq_eq_inner, euclidNormSq_rotProd] using this
          exact ⟨Real.injOn_cos ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ hcos, ih hα' hβ' hrot⟩
      ext k; exact Fin.lastCases hpair.1 (fun j ↦ congrFun hpair.2 j) k

private lemma prod_zpow_neg_one_smul {n : ℕ} {ι : Type*} (s : Finset ι) (e : ι → ℤ)
    (f : ι → Multicomplex ℝ n) :
    (∏ i ∈ s, ((-1 : ℝ) ^ e i) • f i) = ((-1 : ℝ) ^ ∑ i ∈ s, e i) • ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]

private lemma sub_floor_mul_mem_Ico {x p : ℝ} (hp : 0 < p) :
    x - (⌊x / p⌋ : ℤ) * p ∈ Set.Ico 0 p :=
  ⟨sub_nonneg.mpr ((le_div_iff₀ hp).mp (Int.floor_le (x / p))),
    by linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))]⟩

/-- Every simple multicomplex rotation product admits a representative in `fundamentalDomain n`. -/
theorem exists_fundamental_rotProd (n : ℕ) (θ : Fin n → ℝ) :
    ∃ θ' ∈ fundamentalDomain n, rotProd n θ' = rotProd n θ := by
  cases n with
  | zero => exact ⟨θ, by simp, rfl⟩
  | succ m =>
    let n := m + 1
    let shift : Fin n → ℤ := fun k ↦ ⌊θ k / Real.pi⌋
    let M : ℤ := ∑ k ∈ Finset.univ.erase (0 : Fin n), shift k
    let q : ℤ := ⌊(θ 0 + (M : ℝ) * Real.pi) / (2 * Real.pi)⌋
    let θ' : Fin n → ℝ := fun k ↦
      if k = 0 then (θ 0 + (M : ℝ) * Real.pi) - (q : ℝ) * (2 * Real.pi)
      else θ k - (shift k : ℝ) * Real.pi
    refine ⟨θ', ?_, ?_⟩
    · rw [mem_fundamentalDomain_iff]
      refine ⟨fun _ ↦ by simpa [θ'] using sub_floor_mul_mem_Ico Real.two_pi_pos,
        fun k hk ↦ by
          have hk0 : k ≠ 0 := Fin.ne_of_val_ne (Nat.ne_of_gt hk)
          simpa [θ', hk0] using sub_floor_mul_mem_Ico Real.pi_pos⟩
    · rw [rotProd_def, rotProd_def,
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ expUnit n k (θ' k)) (Finset.mem_univ 0),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ expUnit n k (θ k)) (Finset.mem_univ 0)]
      have h0 : expUnit n 0 (θ' 0) = ((-1 : ℝ) ^ M) • expUnit n 0 (θ 0) := by
        simp only [θ', ↓reduceIte, expUnit_def, Real.cos_sub_int_mul_two_pi,
          Real.sin_sub_int_mul_two_pi, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi,
          Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
      have hrest : (∏ k ∈ Finset.univ.erase (0 : Fin n), expUnit n k (θ' k)) =
          ((-1 : ℝ) ^ M) • ∏ k ∈ Finset.univ.erase (0 : Fin n), expUnit n k (θ k) := by
        rw [← prod_zpow_neg_one_smul]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        simp only [θ', hk0, ↓reduceIte, expUnit_def, Real.cos_sub_int_mul_pi,
          Real.sin_sub_int_mul_pi, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
      rw [h0, hrest, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← mul_zpow]
      norm_num

/-- Unique fundamental-domain representative of every simple rotation product. -/
theorem existsUnique_fundamental_rotProd (n : ℕ) (θ : Fin n → ℝ) :
    ∃! θ', θ' ∈ fundamentalDomain n ∧ rotProd n θ' = rotProd n θ := by
  obtain ⟨θ', hmem, heq⟩ := exists_fundamental_rotProd n θ
  exact ⟨θ', ⟨hmem, heq⟩, fun _ ⟨hmem'', heq''⟩ ↦
    rotProd_injOn n hmem'' hmem (heq''.trans heq.symm)⟩

end Rotations

section Witnesses

/-- Concrete bicomplex rotation witness (`n = 2`): unit norm, coordinate evaluation, inner
product of distinct angle pairs, fundamental-domain membership, and Banach exponential link. -/
theorem bicomplex_rotProd_witness :
    let α : Fin 2 → ℝ := ![Real.pi / 3, Real.pi / 6]
    let β : Fin 2 → ℝ := ![Real.pi / 6, Real.pi / 3]
    α ∈ fundamentalDomain 2 ∧ euclidNormSq (rotProd 2 α) = 1 ∧
      ‖toEuclidean 2 (rotProd 2 α)‖ = 1 ∧
      coord (rotProd 2 α) {0, 1} = Real.sin (Real.pi / 3) * Real.sin (Real.pi / 6) ∧
      inner (rotProd 2 α) (rotProd 2 β) = Real.cos (Real.pi / 6) ^ 2 ∧
      WithL1Norm.ofMulticomplex (rotProd 2 α) =
        NormedSpace.exp (WithL1Norm.ofMulticomplex (∑ k : Fin 2, α k • unit ℝ 2 k)) := by
  intro α β
  refine ⟨?_, euclidNormSq_rotProd 2 α, norm_toEuclidean_rotProd 2 α, ?_, ?_, rotProd_exp_sum 2 α⟩
  · rw [mem_fundamentalDomain_iff]
    refine ⟨fun _ ↦ by simp [α]; constructor <;> linarith [Real.pi_pos], fun k hk ↦ ?_⟩
    fin_cases k
    · simp at hk
    · simp only [α, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor <;> linarith [Real.pi_pos]
  · rw [coord_rotProd, show ({0, 1} : Finset (Fin 2))ᶜ = ∅ by decide, Finset.prod_empty, mul_one,
      Finset.prod_pair (by decide)]; rfl
  · rw [inner_rotProd, Fin.prod_univ_two, show α 0 - β 0 = Real.pi / 6 by simp [α, β]; ring,
      show α 1 - β 1 = -(Real.pi / 6) by simp [α, β]; ring, Real.cos_neg, sq]

/-- Sharpness witness for `fundamentalDomain 2`: `θ₁ = π` violates injectivity since
`rotProd 2 ![0, π] = rotProd 2 ![π, 0] = -1` while `![0, π] ∉ fundamentalDomain 2`. -/
theorem rotProd_sharpness_witness :
    rotProd 2 ![0, Real.pi] = rotProd 2 ![Real.pi, 0] ∧ ![0, Real.pi] ≠ ![Real.pi, 0] ∧
      ![Real.pi, 0] ∈ fundamentalDomain 2 ∧ ![0, Real.pi] ∉ fundamentalDomain 2 := by
  refine ⟨by simp [rotProd_def, Fin.prod_univ_two], fun h ↦ Real.pi_ne_zero
    (by simpa using (congrFun h 0).symm), ?_, ?_⟩
  · rw [mem_fundamentalDomain_iff]
    refine ⟨fun _ ↦ ?_, fun k hk ↦ ?_⟩
    · change Real.pi ∈ Set.Ico 0 (2 * Real.pi)
      exact ⟨Real.pi_nonneg, by linarith [Real.pi_pos]⟩
    · fin_cases k
      · simp at hk
      · change (0 : ℝ) ∈ Set.Ico 0 Real.pi
        exact ⟨le_rfl, Real.pi_pos⟩
  · intro h
    have h1 := (mem_fundamentalDomain_iff 2 _).mp h |>.2 1 (by decide)
    simp at h1

end Witnesses

end Multicomplex
