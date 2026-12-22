module

public import PaperLib.Analysis.CStarCategory.Basic

import Mathlib.Algebra.Order.Star.Unitization
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Intrinsic Additive Hull of a $C^*$-Category

This module constructs the intrinsic additive hull `A.additiveHull` of a (possibly non-unital)
complex $C^*$-category `A`, proves that the singleton inclusion `A.toAdditiveHull` is full,
faithful, and isometric, develops finite $*$-direct sums (`CStarCategory.IsDirectSum`) with
automatic pairwise orthogonality and uniqueness up to unitary isomorphism, and proves the universal
property (`CStarFunctor.liftAdditiveHull`) extending any $C^*$-functor into a unital $C^*$-category
with finite $*$-direct sums uniquely up to natural unitary isomorphism
(`CStarFunctor.liftAdditiveHullChangeSumIso`), together with `[Nontrivial]` witnesses.

## Main declarations
* `CStarCategory.AdditiveHullHom`, `CStarCategory.additiveHull`,
  `CStarCategory.instHasIdentitiesAdditiveHull`, `CStarCategory.additiveHull_isUnital_iff`
* `CStarCategory.toAdditiveHull`, `CStarCategory.toAdditiveHull_isFaithful`,
  `CStarCategory.toAdditiveHull_isFull`, `CStarCategory.toAdditiveHull_norm_map`
* `CStarCategory.IsDirectSum`, `CStarCategory.starHom_comp_eq_zero_of_sum_comp_starHom_eq_idObj`,
  `CStarCategory.directSumUnitaryIso`, `CStarCategory.AdditiveHull.isDirectSum_inSingleton`
* `CStarFunctor.liftAdditiveHull`, `CStarFunctor.liftAdditiveHullUnitaryIso`,
  `CStarFunctor.liftAdditiveHull_unique`, `CStarFunctor.liftAdditiveHullChangeSumIso`,
  `CStarFunctor.liftAdditiveHull_changeSum_naturality`
* `CStarCategory.isDirectSum_inSingleton_complex_witness`,
  `CStarCategory.not_isDirectSum_zero_complex_witness`,
  `CStarCategory.not_isUnital_additiveHull_zeroAtInfty_nat`

## References

* Arthur Pander Maat, *An Eilenberg-Watts Theorem and Morita localization for Hilbert modules
  over $C^*$-categories*, arXiv:2305.10859 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped NNReal
universe u v u₁ v₁ u₂ v₂

namespace CStarCategory

@[simp] lemma sum_comp {B : CStarCategory.{u, v}} {x y z : B.Obj} {ι : Type*} (s : Finset ι)
    (f : ι → B.Hom y z) (g : B.Hom x y) : B.comp (∑ k ∈ s, f k) g = ∑ k ∈ s, B.comp (f k) g := by
  change B.compCLM (∑ k ∈ s, f k) g = ∑ k ∈ s, B.compCLM (f k) g; rw [map_sum, sum_apply]
@[simp] lemma comp_sum {B : CStarCategory.{u, v}} {x y z : B.Obj} {ι : Type*} (s : Finset ι)
    (f : B.Hom y z) (g : ι → B.Hom x y) : B.comp f (∑ k ∈ s, g k) = ∑ k ∈ s, B.comp f (g k) :=
  map_sum (B.compCLM (x := x) (y := y) (z := z) f) g s
@[simp] lemma starHom_sum {B : CStarCategory.{u, v}} {x y : B.Obj} {ι : Type*} (s : Finset ι)
    (f : ι → B.Hom x y) : B.starHom (∑ k ∈ s, f k) = ∑ k ∈ s, B.starHom (f k) :=
  map_sum ({ toFun := B.starHom, map_zero' := B.starHom_zero, map_add' := B.starHom_add } :
    B.Hom x y →+ B.Hom y x) f s

/-! ### Morphisms in the intrinsic additive hull -/

/-- A morphism `xs → ys` in the intrinsic additive hull of `A`, given by a matrix whose
`(j, i)`-entry belongs to `A.Hom (xs.get i) (ys.get j)`. -/
@[ext]
structure AdditiveHullHom (A : CStarCategory.{u, v}) (xs ys : List A.Obj) : Type v where
  /-- Matrix entry from `xs.get i` to `ys.get j`. -/
  entry : ∀ (j : Fin ys.length) (i : Fin xs.length), A.Hom (xs.get i) (ys.get j)

namespace AdditiveHullHom
section Algebraic
variable {A : CStarCategory.{u, v}} {xs ys zs ws : List A.Obj}

/-- Zero matrix morphism in `AdditiveHullHom A xs ys`. -/
instance : Zero (AdditiveHullHom A xs ys) := ⟨⟨fun _ _ ↦ 0⟩⟩
/-- Entrywise addition on `AdditiveHullHom A xs ys`. -/
instance : Add (AdditiveHullHom A xs ys) := ⟨fun f g ↦ ⟨fun j i ↦ f.entry j i + g.entry j i⟩⟩
/-- Entrywise negation on `AdditiveHullHom A xs ys`. -/
instance : Neg (AdditiveHullHom A xs ys) := ⟨fun f ↦ ⟨fun j i ↦ -f.entry j i⟩⟩
/-- Entrywise complex scalar multiplication on `AdditiveHullHom A xs ys`. -/
instance : SMul ℂ (AdditiveHullHom A xs ys) := ⟨fun c f ↦ ⟨fun j i ↦ c • f.entry j i⟩⟩

/-- Entrywise additive commutative group structure on `AdditiveHullHom A xs ys`. -/
instance instAddCommGroup : AddCommGroup (AdditiveHullHom A xs ys) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

/-- Entrywise complex vector space structure on `AdditiveHullHom A xs ys`. -/
instance instModule : Module ℂ (AdditiveHullHom A xs ys) where
  one_smul _ := by ext; exact one_smul ℂ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℂ _

@[simp, grind =] lemma zero_entry (j : Fin ys.length) (i : Fin xs.length) :
    (0 : AdditiveHullHom A xs ys).entry j i = 0 := rfl
@[simp, grind =] lemma add_entry (f g : AdditiveHullHom A xs ys) (j : Fin ys.length)
    (i : Fin xs.length) : (f + g).entry j i = f.entry j i + g.entry j i := rfl
@[simp, grind =] lemma neg_entry (f : AdditiveHullHom A xs ys) (j : Fin ys.length)
    (i : Fin xs.length) : (-f).entry j i = -f.entry j i := rfl
@[simp, grind =] lemma smul_entry (c : ℂ) (f : AdditiveHullHom A xs ys) (j : Fin ys.length)
    (i : Fin xs.length) : (c • f).entry j i = c • f.entry j i := rfl

variable (A) in
/-- Matrix composition of morphisms in `A.additiveHull`. -/
def comp (g : AdditiveHullHom A ys zs) (f : AdditiveHullHom A xs ys) : AdditiveHullHom A xs zs :=
  ⟨fun k i ↦ ∑ j : Fin ys.length, A.comp (g.entry k j) (f.entry j i)⟩
@[simp, grind =] lemma comp_entry (g : AdditiveHullHom A ys zs) (f : AdditiveHullHom A xs ys)
    (k : Fin zs.length) (i : Fin xs.length) :
    (comp A g f).entry k i = ∑ j : Fin ys.length, A.comp (g.entry k j) (f.entry j i) := rfl

variable (A) in
/-- Conjugate-transpose involution on morphisms in `A.additiveHull`. -/
def starHom (f : AdditiveHullHom A xs ys) : AdditiveHullHom A ys xs :=
  ⟨fun i j ↦ A.starHom (f.entry j i)⟩
@[simp, grind =] lemma starHom_entry (f : AdditiveHullHom A xs ys) (i : Fin xs.length)
    (j : Fin ys.length) : (starHom A f).entry i j = A.starHom (f.entry j i) := rfl

lemma comp_assoc (h : AdditiveHullHom A zs ws) (g : AdditiveHullHom A ys zs)
    (f : AdditiveHullHom A xs ys) : comp A (comp A h g) f = comp A h (comp A g f) := by
  ext l i; simp only [comp_entry, sum_comp, comp_sum, A.comp_assoc]; exact Finset.sum_comm
lemma add_comp (g₁ g₂ : AdditiveHullHom A ys zs) (f : AdditiveHullHom A xs ys) :
    comp A (g₁ + g₂) f = comp A g₁ f + comp A g₂ f := by
  ext; simp [A.add_comp, Finset.sum_add_distrib]
lemma comp_add (g : AdditiveHullHom A ys zs) (f₁ f₂ : AdditiveHullHom A xs ys) :
    comp A g (f₁ + f₂) = comp A g f₁ + comp A g f₂ := by
  ext; simp [A.comp_add, Finset.sum_add_distrib]
lemma smul_comp (c : ℂ) (g : AdditiveHullHom A ys zs) (f : AdditiveHullHom A xs ys) :
    comp A (c • g) f = c • comp A g f := by ext; simp [A.smul_comp, Finset.smul_sum]
lemma comp_smul (c : ℂ) (g : AdditiveHullHom A ys zs) (f : AdditiveHullHom A xs ys) :
    comp A g (c • f) = c • comp A g f := by ext; simp [A.comp_smul, Finset.smul_sum]
lemma starHom_involutive (f : AdditiveHullHom A xs ys) : starHom A (starHom A f) = f := by ext; simp
lemma starHom_add (f g : AdditiveHullHom A xs ys) :
    starHom A (f + g) = starHom A f + starHom A g := by ext; simp
lemma starHom_smul (c : ℂ) (f : AdditiveHullHom A xs ys) :
    starHom A (c • f) = star c • starHom A f := by ext; simp
lemma starHom_comp (g : AdditiveHullHom A ys zs) (f : AdditiveHullHom A xs ys) :
    starHom A (comp A g f) = comp A (starHom A f) (starHom A g) := by ext; simp [starHom_sum]
end Algebraic

/-! ### Column pairing, Cauchy–Schwarz, and operator norm -/

section Norm
variable (A : CStarCategory.{u, v})

/-- The `A.Hom w w`-valued pairing on columns `b c : ∀ i : Fin xs.length, A.Hom w (xs.get i)`. -/
noncomputable def colInner {w : A.Obj} {xs : List A.Obj}
    (b c : ∀ i : Fin xs.length, A.Hom w (xs.get i)) : A.Hom w w :=
  ∑ i : Fin xs.length, A.comp (A.starHom (b i)) (c i)
/-- The column norm `√‖colInner A b b‖`. -/
noncomputable def colNorm {w : A.Obj} {xs : List A.Obj}
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) : ℝ := √‖colInner A b b‖
/-- Left action of a matrix `f : AdditiveHullHom A xs ys` on a column `b`. -/
noncomputable def mulCol {w : A.Obj} {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys)
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) : ∀ j : Fin ys.length, A.Hom w (ys.get j) :=
  fun j ↦ ∑ i : Fin xs.length, A.comp (f.entry j i) (b i)

variable {A}

private lemma colInner_self_nonneg {w : A.Obj} {xs : List A.Obj}
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) : 0 ≤ colInner A b b :=
  Finset.sum_nonneg fun i _ ↦ A.star_comp_self_nonneg (b i)
private lemma colInner_self_eq_zero_iff {w : A.Obj} {xs : List A.Obj}
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) : colInner A b b = 0 ↔ b = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [colInner, h]⟩
  change b i = 0; rw [← A.star_comp_self_eq_zero_iff]
  exact le_antisymm ((Finset.single_le_sum (fun j _ ↦ A.star_comp_self_nonneg (b j))
    (Finset.mem_univ i)).trans_eq h) (A.star_comp_self_nonneg (b i))
private lemma colNorm_nonneg {w : A.Obj} {xs : List A.Obj}
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) : 0 ≤ colNorm A b := Real.sqrt_nonneg _
private lemma colNorm_sq {w : A.Obj} {xs : List A.Obj}
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) : colNorm A b ^ 2 = ‖colInner A b b‖ :=
  Real.sq_sqrt (norm_nonneg _)
private lemma colNorm_eq_zero_iff {w : A.Obj} {xs : List A.Obj}
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) : colNorm A b = 0 ↔ b = 0 := by
  rw [colNorm, Real.sqrt_eq_zero (norm_nonneg _), norm_eq_zero, colInner_self_eq_zero_iff]
private lemma colNorm_zero {w : A.Obj} {xs : List A.Obj} :
    colNorm A (0 : ∀ i : Fin xs.length, A.Hom w (xs.get i)) = 0 := by simp [colNorm, colInner]
private lemma colNorm_smul {w : A.Obj} {xs : List A.Obj} (r : ℂ)
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) : colNorm A (r • b) = ‖r‖ * colNorm A b := by
  have h : colInner A (r • b) (r • b) = (star r * r) • colInner A b b := by
    simp [colInner, A.smul_comp, A.comp_smul, Finset.smul_sum, smul_smul]
  rw [colNorm, h, norm_smul, norm_mul, norm_star, ← sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]; rfl
private lemma norm_entry_le_colNorm {w : A.Obj} {xs : List A.Obj}
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) (i : Fin xs.length) : ‖b i‖ ≤ colNorm A b := by
  rw [← sq_le_sq₀ (norm_nonneg _) (colNorm_nonneg _), colNorm_sq, ← A.norm_star_comp_self]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (Finset.single_le_sum (fun j _ ↦ A.star_comp_self_nonneg (b j)) (Finset.mem_univ i))
    (A.star_comp_self_nonneg _)
private lemma norm_colInner_le {w : A.Obj} {xs : List A.Obj}
    (b c : ∀ i : Fin xs.length, A.Hom w (xs.get i)) :
    ‖colInner A b c‖ ≤ colNorm A b * colNorm A c := by
  by_cases hb : b = 0
  · simp [colInner, hb, colNorm_zero]
  have hbpos : 0 < ‖colInner A b b‖ := norm_pos_iff.mpr (mt (colInner_self_eq_zero_iff b).mp hb)
  let a : A.Hom w w := colInner A b c; let t : ℝ := ‖colInner A b b‖
  let d : ∀ i : Fin xs.length, A.Hom w (xs.get i) := fun i ↦ A.comp (b i) a - (t : ℂ) • c i
  have hd0 : 0 ≤ colInner A d d := colInner_self_nonneg d
  have hba : ∀ y, colInner A (fun i ↦ A.comp (b i) a) y = A.comp (A.starHom a) (colInner A b y) :=
    fun y ↦ by simp [colInner, comp_sum, A.comp_assoc]
  have hyb : ∀ y, colInner A y (fun i ↦ A.comp (b i) a) = A.comp (colInner A y b) a :=
    fun y ↦ by simp [colInner, sum_comp, A.comp_assoc]
  have hd_eq : colInner A d d = A.comp (A.starHom a) (A.comp (colInner A b b) a) -
      t • A.comp (A.starHom a) a - t • A.comp (A.starHom a) a + (t ^ 2) • colInner A c c := by
    have hbb : colInner A (fun i ↦ A.comp (b i) a) (fun i ↦ A.comp (b i) a) =
        A.comp (A.starHom a) (A.comp (colInner A b b) a) := by rw [hba, hyb]
    have hbc : colInner A (fun i ↦ A.comp (b i) a) c = A.comp (A.starHom a) a := by rw [hba]
    have hcb : colInner A c (fun i ↦ A.comp (b i) a) = A.comp (A.starHom a) a := by
      rw [hyb]; simp [a, colInner, starHom_sum]
    have h_sub : ∀ x₁ x₂ y₁ y₂ : ∀ i, A.Hom w (xs.get i), colInner A (x₁ - x₂) (y₁ - y₂) =
        colInner A x₁ y₁ - colInner A x₁ y₂ - colInner A x₂ y₁ + colInner A x₂ y₂ :=
      fun _ _ _ _ ↦ by simp [colInner, A.sub_comp, A.comp_sub, Finset.sum_sub_distrib]; abel
    have h_l : ∀ (r : ℝ) (x y : ∀ i, A.Hom w (xs.get i)),
        colInner A ((r : ℂ) • x) y = r • colInner A x y := fun _ _ _ ↦ by
      simp [colInner, Pi.smul_apply, A.starHom_smul, Complex.conj_ofReal, A.smul_comp,
        Finset.smul_sum, ← Complex.coe_smul]
    have h_r : ∀ (r : ℝ) (x y : ∀ i, A.Hom w (xs.get i)),
        colInner A x ((r : ℂ) • y) = r • colInner A x y := fun _ _ _ ↦ by
      simp [colInner, Pi.smul_apply, A.comp_smul, Finset.smul_sum, ← Complex.coe_smul]
    change colInner A ((fun i ↦ A.comp (b i) a) - (t : ℂ) • c)
      ((fun i ↦ A.comp (b i) a) - (t : ℂ) • c) = _
    rw [h_sub, h_l, h_r, h_r, h_l, smul_smul, sq, hbb, hbc, hcb]
  have hconj : A.comp (A.starHom a) (A.comp (colInner A b b) a) ≤ t • A.comp (A.starHom a) a := by
    rw [← A.comp_assoc]; simpa [t, BanachStarCategory.end_mul_def, BanachStarCategory.end_star_def]
      using CStarAlgebra.star_left_conjugate_le_norm_smul a (colInner A b b)
        (IsSelfAdjoint.of_nonneg (colInner_self_nonneg b))
  have hineq : t • A.comp (A.starHom a) a ≤ (t ^ 2) • colInner A c c := by
    rw [hd_eq] at hd0; rw [← sub_nonneg]
    calc (0 : A.Hom w w) ≤ _ := hd0
      _ ≤ t • A.comp (A.starHom a) a - t • A.comp (A.starHom a) a -
            t • A.comp (A.starHom a) a + (t ^ 2) • colInner A c c := by gcongr
      _ = (t ^ 2) • colInner A c c - t • A.comp (A.starHom a) a := by abel
  have hmul : A.comp (A.starHom a) a ≤ t • colInner A c c := by
    rw [sq, mul_smul] at hineq; exact (smul_le_smul_iff_of_pos_left hbpos).mp hineq
  have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hmul (A.star_comp_self_nonneg a)
  rw [A.norm_star_comp_self, norm_smul, Real.norm_of_nonneg hbpos.le] at hnorm
  rwa [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (colNorm_nonneg _) (colNorm_nonneg _)),
    mul_pow, colNorm_sq, colNorm_sq]
private lemma colNorm_add_le {w : A.Obj} {xs : List A.Obj}
    (b c : ∀ i : Fin xs.length, A.Hom w (xs.get i)) :
    colNorm A (b + c) ≤ colNorm A b + colNorm A c := by
  rw [← sq_le_sq₀ (colNorm_nonneg _) (add_nonneg (colNorm_nonneg _) (colNorm_nonneg _)), colNorm_sq]
  have hci : colInner A (b + c) (b + c) =
      colInner A b b + colInner A b c + (colInner A c b + colInner A c c) := by
    simp [colInner, A.add_comp, A.comp_add, Finset.sum_add_distrib]
  rw [hci]
  calc ‖colInner A b b + colInner A b c + (colInner A c b + colInner A c c)‖
      ≤ ‖colInner A b b‖ + ‖colInner A b c‖ + (‖colInner A c b‖ + ‖colInner A c c‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ colNorm A b ^ 2 + colNorm A b * colNorm A c +
          (colNorm A c * colNorm A b + colNorm A c ^ 2) := by
        rw [colNorm_sq, colNorm_sq]; gcongr <;> exact norm_colInner_le _ _
    _ = (colNorm A b + colNorm A c) ^ 2 := by ring
private lemma colInner_mulCol {w : A.Obj} {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys)
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) (c : ∀ j : Fin ys.length, A.Hom w (ys.get j)) :
    colInner A (mulCol A f b) c = colInner A b (mulCol A (starHom A f) c) := by
  simp only [colInner, mulCol, starHom_sum, sum_comp, comp_sum, A.starHom_comp, starHom_entry,
    A.comp_assoc]; exact Finset.sum_comm
private lemma mulCol_comp {w : A.Obj} {xs ys zs : List A.Obj}
    (g : AdditiveHullHom A ys zs) (f : AdditiveHullHom A xs ys)
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) :
    mulCol A (comp A g f) b = mulCol A g (mulCol A f b) := by
  ext k; simp only [mulCol, comp_entry, sum_comp, comp_sum, A.comp_assoc]; exact Finset.sum_comm
private lemma colNorm_mulCol_le_sum {w : A.Obj} {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys)
    (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) (hb : colNorm A b ≤ 1) :
    colNorm A (mulCol A f b) ≤ ∑ j : Fin ys.length, ∑ i : Fin xs.length, ‖f.entry j i‖ := by
  have hj_le : ∀ j : Fin ys.length, ‖mulCol A f b j‖ ≤ ∑ i : Fin xs.length, ‖f.entry j i‖ :=
    fun j ↦ (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ (A.norm_comp_le _ _).trans <| by
      simpa using mul_le_mul_of_nonneg_left ((norm_entry_le_colNorm b i).trans hb) (norm_nonneg _)
  rw [← sq_le_sq₀ (colNorm_nonneg (mulCol A f b))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), colNorm_sq]
  calc ‖colInner A (mulCol A f b) (mulCol A f b)‖
      ≤ ∑ j : Fin ys.length, ‖mulCol A f b j‖ ^ 2 := by
        rw [colInner]; simpa [A.norm_star_comp_self] using norm_sum_le (s := Finset.univ)
          fun j : Fin ys.length ↦ A.comp (A.starHom (mulCol A f b j)) (mulCol A f b j)
    _ ≤ ∑ j : Fin ys.length, (∑ i : Fin xs.length, ‖f.entry j i‖) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hj_le j) 2
    _ ≤ (∑ j : Fin ys.length, ∑ i : Fin xs.length, ‖f.entry j i‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Column-pairing operator norm on `AdditiveHullHom A xs ys`. -/
noncomputable instance instNorm {xs ys : List A.Obj} : Norm (AdditiveHullHom A xs ys) where
  norm f := ↑(⨆ (w : A.Obj)
    (b : { b : ∀ i : Fin xs.length, A.Hom w (xs.get i) // colNorm A b ≤ 1 }),
    (colNorm A (mulCol A f b.val)).toNNReal)
lemma norm_def {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) :
    ‖f‖ = ↑(⨆ (w : A.Obj) (b : { b : ∀ i : Fin xs.length, A.Hom w (xs.get i) // colNorm A b ≤ 1 }),
      (colNorm A (mulCol A f b.val)).toNNReal) := rfl
private lemma bddAbove_inner {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) (w : A.Obj) :
    BddAbove (Set.range fun b : { b : ∀ i, A.Hom w (xs.get i) // colNorm A b ≤ 1 } ↦
      (colNorm A (mulCol A f b.val)).toNNReal) :=
  ⟨(∑ j, ∑ i, ‖f.entry j i‖).toNNReal,
    fun _ ⟨b, hb⟩ ↦ hb ▸ Real.toNNReal_le_toNNReal (colNorm_mulCol_le_sum f b.val b.property)⟩
private lemma bddAbove_outer {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) :
    BddAbove (Set.range fun w : A.Obj ↦
      ⨆ (b : { b : ∀ i, A.Hom w (xs.get i) // colNorm A b ≤ 1 }),
        (colNorm A (mulCol A f b.val)).toNNReal) :=
  ⟨(∑ j, ∑ i, ‖f.entry j i‖).toNNReal, by
    rintro _ ⟨w, rfl⟩; exact ciSup_le' fun b ↦
      Real.toNNReal_le_toNNReal (colNorm_mulCol_le_sum f b.val b.property)⟩
private lemma norm_nonneg' {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) : 0 ≤ ‖f‖ :=
  NNReal.coe_nonneg _
private lemma colNorm_mulCol_le_norm {w : A.Obj} {xs ys : List A.Obj}
    (f : AdditiveHullHom A xs ys) (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)) :
    colNorm A (mulCol A f b) ≤ ‖f‖ * colNorm A b := by
  by_cases hb : b = 0
  · subst hb
    have h0 : mulCol A f (0 : ∀ i : Fin xs.length, A.Hom w (xs.get i)) = 0 := by ext; simp [mulCol]
    rw [h0, colNorm_zero, colNorm_zero, mul_zero]
  have hbn : 0 < colNorm A b :=
    lt_of_le_of_ne (colNorm_nonneg _) (Ne.symm (mt (colNorm_eq_zero_iff b).mp hb))
  let b' : ∀ i : Fin xs.length, A.Hom w (xs.get i) := ((colNorm A b)⁻¹ : ℂ) • b
  have hb' : colNorm A b' ≤ 1 := by
    rw [colNorm_smul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hbn.le), inv_mul_cancel₀ hbn.ne']
  have hle : colNorm A (mulCol A f b') ≤ ‖f‖ := by
    rw [norm_def, ← Real.coe_toNNReal (colNorm A (mulCol A f b')) (colNorm_nonneg _),
      NNReal.coe_le_coe]
    exact (le_csSup (bddAbove_inner f w) ⟨⟨b', hb'⟩, rfl⟩).trans
      (le_csSup (bddAbove_outer f) ⟨w, rfl⟩)
  have hmul : mulCol A f b' = ((colNorm A b)⁻¹ : ℂ) • mulCol A f b := by
    ext j; simp [b', mulCol, A.comp_smul, Finset.smul_sum]
  rw [hmul, colNorm_smul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hbn.le), inv_mul_le_iff₀ hbn] at hle
  simpa [mul_comm] using hle

lemma norm_le_of_forall_colNorm_le {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ (w : A.Obj) (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)),
      colNorm A b ≤ 1 → colNorm A (mulCol A f b) ≤ C) : ‖f‖ ≤ C := by
  rw [norm_def, ← Real.coe_toNNReal C hC, NNReal.coe_le_coe]
  exact ciSup₂_le' fun w b ↦ Real.toNNReal_le_toNNReal (h w b.val b.property)
lemma norm_le_sum_norm_entry {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) :
    ‖f‖ ≤ ∑ j : Fin ys.length, ∑ i : Fin xs.length, ‖f.entry j i‖ :=
  norm_le_of_forall_colNorm_le f
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun _ b hb ↦ colNorm_mulCol_le_sum f b hb
lemma norm_entry_le {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys)
    (j : Fin ys.length) (i : Fin xs.length) : ‖f.entry j i‖ ≤ ‖f‖ := by
  by_cases ha : f.entry j i = 0
  · rw [ha, norm_zero]; exact norm_nonneg' f
  have han : 0 < ‖f.entry j i‖ := norm_pos_iff.mpr ha
  classical
  let b : ∀ k : Fin xs.length, A.Hom (ys.get j) (xs.get k) := fun k ↦
    if hk : k = i then hk ▸ ((‖f.entry j i‖⁻¹ : ℂ) • A.starHom (f.entry j i)) else 0
  have hb_norm : colNorm A b = 1 := by
    have hci : colInner A b b =
        ((‖f.entry j i‖⁻¹ : ℂ) ^ 2) • A.comp (f.entry j i) (A.starHom (f.entry j i)) := by
      rw [colInner, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki ↦ by
        simp [b, hki]]
      simp [b, A.smul_comp, A.comp_smul, smul_smul, sq]
    rw [colNorm, hci, norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg han.le,
      A.norm_comp_star_self, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos han).ne', Real.sqrt_one]
  have hcol_j : mulCol A f b j =
      (‖f.entry j i‖⁻¹ : ℂ) • A.comp (f.entry j i) (A.starHom (f.entry j i)) := by
    rw [mulCol, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki ↦ by simp [b, hki]]
    simp [b, A.comp_smul]
  have hnorm_j : ‖mulCol A f b j‖ = ‖f.entry j i‖ := by
    rw [hcol_j, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg han.le,
      A.norm_comp_star_self, sq, ← mul_assoc, inv_mul_cancel₀ han.ne', one_mul]
  calc ‖f.entry j i‖ = ‖mulCol A f b j‖ := hnorm_j.symm
    _ ≤ colNorm A (mulCol A f b) := norm_entry_le_colNorm (mulCol A f b) j
    _ ≤ ‖f‖ * colNorm A b := colNorm_mulCol_le_norm f b
    _ = ‖f‖ := by rw [hb_norm, mul_one]
lemma norm_comp_le {xs ys zs : List A.Obj}
    (g : AdditiveHullHom A ys zs) (f : AdditiveHullHom A xs ys) : ‖comp A g f‖ ≤ ‖g‖ * ‖f‖ := by
  refine norm_le_of_forall_colNorm_le (comp A g f)
    (mul_nonneg (norm_nonneg' g) (norm_nonneg' f)) fun w b hb ↦ ?_
  rw [mulCol_comp]
  exact (colNorm_mulCol_le_norm g _).trans ((mul_le_mul_of_nonneg_left
    (colNorm_mulCol_le_norm f b) (norm_nonneg' g)).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg' f) hb) (norm_nonneg' g)))
private lemma sq_norm_le_norm_star_comp_self {xs ys : List A.Obj}
    (f : AdditiveHullHom A xs ys) : ‖f‖ ^ 2 ≤ ‖comp A (starHom A f) f‖ := by
  rw [← Real.sqrt_le_sqrt_iff (norm_nonneg' _), Real.sqrt_sq (norm_nonneg' _)]
  refine norm_le_of_forall_colNorm_le f (Real.sqrt_nonneg _) fun w b hb ↦ ?_
  rw [← Real.sqrt_sq (colNorm_nonneg (mulCol A f b))]; refine Real.sqrt_le_sqrt ?_
  rw [colNorm_sq, colInner_mulCol, ← mulCol_comp]
  calc ‖colInner A b (mulCol A (comp A (starHom A f) f) b)‖
      ≤ colNorm A b * colNorm A (mulCol A (comp A (starHom A f) f) b) := norm_colInner_le _ _
    _ ≤ colNorm A b * (‖comp A (starHom A f) f‖ * colNorm A b) :=
        mul_le_mul_of_nonneg_left (colNorm_mulCol_le_norm _ b) (colNorm_nonneg _)
    _ ≤ 1 * (‖comp A (starHom A f) f‖ * 1) :=
        mul_le_mul hb (mul_le_mul_of_nonneg_left hb (norm_nonneg' _))
          (mul_nonneg (norm_nonneg' _) (colNorm_nonneg _)) zero_le_one
    _ = ‖comp A (starHom A f) f‖ := by ring
lemma norm_star_comp_self {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) :
    ‖comp A (starHom A f) f‖ = ‖f‖ ^ 2 := by
  have hstar_le : ∀ {us vs : List A.Obj} (g : AdditiveHullHom A us vs), ‖g‖ ≤ ‖starHom A g‖ :=
    fun g ↦ by
      by_cases hg : ‖g‖ = 0
      · simpa [hg] using norm_nonneg' _
      have hsq : ‖g‖ * ‖g‖ ≤ ‖comp A (starHom A g) g‖ := by
        simpa [sq] using sq_norm_le_norm_star_comp_self g
      exact le_of_mul_le_mul_right (hsq.trans (norm_comp_le (starHom A g) g))
        (lt_of_le_of_ne (norm_nonneg' _) (Ne.symm hg))
  have hstar_eq : ‖starHom A f‖ = ‖f‖ :=
    le_antisymm (by simpa [starHom_involutive] using hstar_le (starHom A f)) (hstar_le f)
  exact le_antisymm ((norm_comp_le (starHom A f) f).trans_eq (by rw [hstar_eq, sq]))
    (sq_norm_le_norm_star_comp_self f)

/-- `NormedSpace.Core` data on `AdditiveHullHom A xs ys` for the column-pairing operator norm. -/
lemma normedSpaceCore (xs ys : List A.Obj) : NormedSpace.Core ℂ (AdditiveHullHom A xs ys) where
  norm_nonneg := norm_nonneg'
  norm_smul c f := by
    by_cases hc : c = 0
    · subst hc; simp [norm_def, colNorm, colInner, mulCol]
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hmul : ∀ {w : A.Obj} (b : ∀ i : Fin xs.length, A.Hom w (xs.get i)),
        mulCol A (c • f) b = c • mulCol A f b := fun _ ↦ by
      ext j; simp [mulCol, A.smul_comp, Finset.smul_sum]
    refine le_antisymm (norm_le_of_forall_colNorm_le (c • f)
      (mul_nonneg hcpos.le (norm_nonneg' _)) fun w b hb ↦ ?_) ?_
    · rw [hmul, colNorm_smul]; exact mul_le_mul_of_nonneg_left ((colNorm_mulCol_le_norm f b).trans
        (mul_le_of_le_one_right (norm_nonneg' _) hb)) hcpos.le
    · rw [← le_inv_mul_iff₀ hcpos]
      refine norm_le_of_forall_colNorm_le f
        (mul_nonneg (inv_nonneg.mpr hcpos.le) (norm_nonneg' _)) fun w b hb ↦ ?_
      have hsm := (colNorm_mulCol_le_norm (c • f) b).trans
        (mul_le_of_le_one_right (norm_nonneg' _) hb)
      rwa [hmul, colNorm_smul, ← le_inv_mul_iff₀ hcpos] at hsm
  norm_triangle f g := norm_le_of_forall_colNorm_le (f + g)
    (add_nonneg (norm_nonneg' _) (norm_nonneg' _)) fun w b hb ↦ by
      rw [show mulCol A (f + g) b = mulCol A f b + mulCol A g b from by
        ext j; simp [mulCol, A.add_comp, Finset.sum_add_distrib]]
      exact (colNorm_add_le _ _).trans (add_le_add
        ((colNorm_mulCol_le_norm f b).trans (mul_le_of_le_one_right (norm_nonneg' _) hb))
        ((colNorm_mulCol_le_norm g b).trans (mul_le_of_le_one_right (norm_nonneg' _) hb)))
  norm_eq_zero_iff f := ⟨fun h ↦ by
    ext j i; rw [zero_entry, ← norm_eq_zero]
    exact le_antisymm ((norm_entry_le f j i).trans_eq h) (norm_nonneg _),
    fun h ↦ h ▸ le_antisymm (by simpa using norm_le_sum_norm_entry (0 : AdditiveHullHom A xs ys))
      (norm_nonneg' _)⟩

/-- Normed additive commutative group structure on `AdditiveHullHom A xs ys`. -/
noncomputable instance instNormedAddCommGroup (xs ys : List A.Obj) :
    NormedAddCommGroup (AdditiveHullHom A xs ys) :=
  fast_instance% NormedAddCommGroup.ofCore (normedSpaceCore xs ys)
/-- Complex normed vector space structure on `AdditiveHullHom A xs ys`. -/
noncomputable instance instNormedSpace (xs ys : List A.Obj) :
    NormedSpace ℂ (AdditiveHullHom A xs ys) :=
  fast_instance% NormedSpace.ofCore (normedSpaceCore xs ys)
@[simp, grind =] lemma sub_entry {xs ys : List A.Obj} (f g : AdditiveHullHom A xs ys)
    (j : Fin ys.length) (i : Fin xs.length) : (f - g).entry j i = f.entry j i - g.entry j i := by
  rw [sub_eq_add_neg, add_entry, neg_entry, sub_eq_add_neg]
@[simp, grind =] lemma sum_entry {xs ys : List A.Obj} {ι : Type*} (s : Finset ι)
    (f : ι → AdditiveHullHom A xs ys) (j : Fin ys.length) (i : Fin xs.length) :
    (∑ k ∈ s, f k).entry j i = ∑ k ∈ s, (f k).entry j i := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Completeness of `AdditiveHullHom A xs ys` under the column-pairing operator norm. -/
noncomputable instance instCompleteSpace (xs ys : List A.Obj) :
    CompleteSpace (AdditiveHullHom A xs ys) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  have hentry : ∀ j i, ∃ l : A.Hom (xs.get i) (ys.get j),
      Filter.Tendsto (fun n ↦ (F n).entry j i) Filter.atTop (nhds l) := fun j i ↦
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF ε hε; refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn; rw [dist_eq_norm] at hmn ⊢; rw [← sub_entry]
      exact (norm_entry_le (F m - F n) j i).trans_lt hmn)
  choose l hl using hentry
  refine ⟨⟨l⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / ((ys.length * xs.length : ℕ) + 1)
  have hbound : ∀ (j : Fin ys.length) (i : Fin xs.length),
      ∃ N : ℕ, ∀ n ≥ N, ‖(F n).entry j i - l j i‖ < δ := fun j i ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hl j i) δ (div_pos hε (by positivity))
    exact ⟨N, fun n hn ↦ by have hn' := hN n hn; rwa [dist_eq_norm] at hn'⟩
  choose N hN using hbound
  refine ⟨Finset.univ.sup fun p : Fin ys.length × Fin xs.length ↦ N p.1 p.2, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine (by have h0 := norm_le_sum_norm_entry (F n - ⟨l⟩); simp_rw [sub_entry] at h0; exact h0 :
    ‖F n - ⟨l⟩‖ ≤ ∑ j, ∑ i, ‖(F n).entry j i - l j i‖).trans_lt ?_
  calc ∑ j : Fin ys.length, ∑ i : Fin xs.length, ‖(F n).entry j i - l j i‖
      ≤ ∑ _ : Fin ys.length, ∑ _ : Fin xs.length, δ :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ (hN j i n
          ((Finset.le_sup (f := fun p : Fin ys.length × Fin xs.length ↦ N p.1 p.2)
            (Finset.mem_univ (j, i))).trans hn)).le
    _ = ((ys.length * xs.length : ℕ) : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ < ((ys.length * xs.length : ℕ) + 1 : ℝ) * δ := by
        have : 0 < δ := div_pos hε (by positivity); gcongr; linarith
    _ = ε := by simp only [δ, Nat.cast_mul]; rw [mul_div_cancel₀ _ (by positivity)]
end Norm

/-! ### Block embeddings -/

section Embed
variable {A : CStarCategory.{u, v}}

/-- Transport a morphism across object equalities. -/
def castHom {x x' y y' : A.Obj} (hx : x = x') (hy : y = y') (a : A.Hom x y) : A.Hom x' y' :=
  hx ▸ hy ▸ a
@[simp] lemma castHom_rfl {x y : A.Obj} (a : A.Hom x y) : castHom rfl rfl a = a := rfl
@[simp] lemma castHom_zero {x x' y y' : A.Obj} (hx : x = x') (hy : y = y') :
    castHom hx hy (0 : A.Hom x y) = 0 := by subst hx hy; rfl
@[simp] lemma castHom_add {x x' y y' : A.Obj} (hx : x = x') (hy : y = y') (a b : A.Hom x y) :
    castHom hx hy (a + b) = castHom hx hy a + castHom hx hy b := by subst hx hy; rfl
@[simp] lemma castHom_smul {x x' y y' : A.Obj} (hx : x = x') (hy : y = y')
    (c : ℂ) (a : A.Hom x y) : castHom hx hy (c • a) = c • castHom hx hy a := by subst hx hy; rfl
@[simp] lemma castHom_starHom {x x' y y' : A.Obj} (hx : x = x') (hy : y = y') (a : A.Hom x y) :
    A.starHom (castHom hx hy a) = castHom hy hx (A.starHom a) := by subst hx hy; rfl
@[simp] lemma castHom_comp {x x' y y' z z' : A.Obj} (hx : x = x') (hy : y = y') (hz : z = z')
    (f : A.Hom y z) (g : A.Hom x y) :
    A.comp (castHom hy hz f) (castHom hx hy g) = castHom hx hz (A.comp f g) := by
  subst hx hy hz; rfl
private lemma castHom_inj {x x' y y' : A.Obj} (hx : x = x') (hy : y = y')
    {a b : A.Hom x y} (h : castHom hx hy a = castHom hx hy b) : a = b := by subst hx hy; exact h

section EmbedFixed
variable {xs ys zs ws : List A.Obj}
  (embX : Fin xs.length ↪ Fin zs.length) (hX : ∀ i, zs.get (embX i) = xs.get i)
  (embY : Fin ys.length ↪ Fin ws.length) (hY : ∀ j, ws.get (embY j) = ys.get j)

/-- Embed `f : AdditiveHullHom A xs ys` into `AdditiveHullHom A zs ws` along index injections
`embX : Fin xs.length ↪ Fin zs.length` and `embY : Fin ys.length ↪ Fin ws.length` preserving
objects, padding missing entries with `0`. -/
noncomputable def embedHom (f : AdditiveHullHom A xs ys) : AdditiveHullHom A zs ws := by
  classical exact ⟨fun l k ↦ if hl : ∃ j : Fin ys.length, embY j = l then
    if hk : ∃ i : Fin xs.length, embX i = k then
      castHom ((hX hk.choose).symm.trans (congrArg zs.get hk.choose_spec))
        ((hY hl.choose).symm.trans (congrArg ws.get hl.choose_spec)) (f.entry hl.choose hk.choose)
    else 0 else 0⟩
lemma embedHom_apply (f : AdditiveHullHom A xs ys) (j : Fin ys.length) (i : Fin xs.length) :
    (embedHom embX hX embY hY f).entry (embY j) (embX i) =
      castHom (hX i).symm (hY j).symm (f.entry j i) := by
  classical
  change (if hl : ∃ j', embY j' = embY j then
      if hk : ∃ i', embX i' = embX i then _ else 0 else 0) = _
  split_ifs with hl hk
  · generalize_proofs h1 h2; revert h1 h2
    rw [embY.injective hl.choose_spec, embX.injective hk.choose_spec]; intro _ _; rfl
  · exact absurd ⟨i, rfl⟩ hk
  · exact absurd ⟨j, rfl⟩ hl
lemma embedHom_apply_of_not_mem_left (f : AdditiveHullHom A xs ys)
    {l : Fin ws.length} (k : Fin zs.length) (hl : ¬ ∃ j : Fin ys.length, embY j = l) :
    (embedHom embX hX embY hY f).entry l k = 0 := by classical simp [embedHom, hl]
lemma embedHom_apply_of_not_mem_right (f : AdditiveHullHom A xs ys)
    (l : Fin ws.length) {k : Fin zs.length} (hk : ¬ ∃ i : Fin xs.length, embX i = k) :
    (embedHom embX hX embY hY f).entry l k = 0 := by
  classical by_cases hl : ∃ j : Fin ys.length, embY j = l <;> simp [embedHom, hl, hk]
private lemma ext_embedHom {M₁ M₂ : AdditiveHullHom A zs ws}
    (himg : ∀ j i, M₁.entry (embY j) (embX i) = M₂.entry (embY j) (embX i))
    (hnl : ∀ {l} k, (¬ ∃ j, embY j = l) → M₁.entry l k = M₂.entry l k)
    (hnr : ∀ l {k}, (¬ ∃ i, embX i = k) → M₁.entry l k = M₂.entry l k) : M₁ = M₂ := by
  ext l k; rcases Classical.em (∃ j, embY j = l) with ⟨j, rfl⟩ | hl
  · rcases Classical.em (∃ i, embX i = k) with ⟨i, rfl⟩ | hk
    · exact himg j i
    · exact hnr _ hk
  · exact hnl k hl
lemma embedHom_injective : Function.Injective (embedHom (A := A) embX hX embY hY) := by
  intro f g hfg; ext j i
  have h := congrArg (fun M : AdditiveHullHom A zs ws ↦ M.entry (embY j) (embX i)) hfg
  rw [embedHom_apply, embedHom_apply] at h; exact castHom_inj _ _ h
lemma embedHom_zero : embedHom embX hX embY hY (0 : AdditiveHullHom A xs ys) = 0 :=
  ext_embedHom embX embY (fun j i ↦ by simp [embedHom_apply])
    (fun k hl ↦ by simp [embedHom_apply_of_not_mem_left _ _ _ _ _ k hl])
    (fun l _ hk ↦ by simp [embedHom_apply_of_not_mem_right _ _ _ _ _ l hk])
lemma embedHom_add (f g : AdditiveHullHom A xs ys) :
    embedHom embX hX embY hY (f + g) = embedHom embX hX embY hY f + embedHom embX hX embY hY g :=
  ext_embedHom embX embY (fun j i ↦ by simp [embedHom_apply])
    (fun k hl ↦ by simp [embedHom_apply_of_not_mem_left _ _ _ _ _ k hl])
    (fun l _ hk ↦ by simp [embedHom_apply_of_not_mem_right _ _ _ _ _ l hk])
lemma embedHom_smul (c : ℂ) (f : AdditiveHullHom A xs ys) :
    embedHom embX hX embY hY (c • f) = c • embedHom embX hX embY hY f :=
  ext_embedHom embX embY (fun j i ↦ by simp [embedHom_apply])
    (fun k hl ↦ by simp [embedHom_apply_of_not_mem_left _ _ _ _ _ k hl])
    (fun l _ hk ↦ by simp [embedHom_apply_of_not_mem_right _ _ _ _ _ l hk])
lemma embedHom_starHom (f : AdditiveHullHom A xs ys) :
    starHom A (embedHom embX hX embY hY f) = embedHom embY hY embX hX (starHom A f) :=
  ext_embedHom embY embX (fun i j ↦ by simp [embedHom_apply])
    (fun l hk ↦ by simp [embedHom_apply_of_not_mem_right _ _ _ _ _ l hk,
      embedHom_apply_of_not_mem_left _ _ _ _ _ l hk])
    (fun k _ hl ↦ by simp [embedHom_apply_of_not_mem_left _ _ _ _ _ k hl,
      embedHom_apply_of_not_mem_right _ _ _ _ _ k hl])
end EmbedFixed

lemma embedHom_comp {xs ys zs us vs ws : List A.Obj}
    (embX : Fin xs.length ↪ Fin us.length) (hX : ∀ i, us.get (embX i) = xs.get i)
    (embY : Fin ys.length ↪ Fin vs.length) (hY : ∀ j, vs.get (embY j) = ys.get j)
    (embZ : Fin zs.length ↪ Fin ws.length) (hZ : ∀ k, ws.get (embZ k) = zs.get k)
    (g : AdditiveHullHom A ys zs) (f : AdditiveHullHom A xs ys) :
    comp A (embedHom embY hY embZ hZ g) (embedHom embX hX embY hY f) =
      embedHom embX hX embZ hZ (comp A g f) := by
  classical
  refine ext_embedHom embX embZ (fun r i ↦ ?_) (fun k hl ↦ ?_) (fun l _ hk ↦ ?_)
  · simp only [comp_entry]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ ∃ j, embY j = m)]
    have hzero : ∑ m ∈ Finset.univ.filter (fun m ↦ ¬ ∃ j, embY j = m),
        A.comp ((embedHom embY hY embZ hZ g).entry (embZ r) m)
          ((embedHom embX hX embY hY f).entry m (embX i)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [embedHom_apply_of_not_mem_left _ _ _ _ _ _ (Finset.mem_filter.mp hm).2, A.comp_zero]
    rw [hzero, add_zero, show (Finset.univ.filter fun m ↦ ∃ j : Fin ys.length, embY j = m) =
      Finset.univ.image embY from by ext m; simp,
      Finset.sum_image (fun _ _ _ _ h ↦ embY.injective h)]
    have hsum_cast : ∀ {x x' y y' : A.Obj} (hx : x = x') (hy : y = y') {ι : Type} (s : Finset ι)
        (h : ι → A.Hom x y), (∑ k ∈ s, castHom hx hy (h k)) = castHom hx hy (∑ k ∈ s, h k) := by
      intro _ _ _ _ hx hy _ s _; subst hx hy; rfl
    simp [embedHom_apply, hsum_cast]
  · simp only [comp_entry, embedHom_apply_of_not_mem_left _ _ _ _ _ k hl]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [embedHom_apply_of_not_mem_left _ _ _ _ _ m hl, A.zero_comp]
  · simp only [comp_entry, embedHom_apply_of_not_mem_right _ _ _ _ _ l hk]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [embedHom_apply_of_not_mem_right _ _ _ _ _ m hk, A.comp_zero]

/-- Diagonal identity matrix in `AdditiveHullHom A xs xs` when `A` is unital. -/
noncomputable def idHom [A.HasIdentities] (xs : List A.Obj) : AdditiveHullHom A xs xs :=
  ⟨fun j i ↦ @dite _ (i = j) (Classical.propDecidable _)
    (fun h ↦ h ▸ A.idObj (xs.get i)) (fun _ ↦ 0)⟩
@[simp, grind =] lemma idHom_entry [A.HasIdentities] (xs : List A.Obj) (j i : Fin xs.length) :
    (idHom (A := A) xs).entry j i = @dite _ (i = j) (Classical.propDecidable _)
      (fun h ↦ h ▸ A.idObj (xs.get i)) (fun _ ↦ 0) := rfl
lemma idHom_comp [A.HasIdentities] {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) :
    comp A (idHom ys) f = f := by
  classical ext j i
  rw [comp_entry, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hkj ↦ by
    simp [idHom_entry, hkj]]
  simp [idHom_entry]
lemma comp_idHom [A.HasIdentities] {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) :
    comp A f (idHom xs) = f := by
  classical ext j i
  rw [comp_entry, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki ↦ by
    simp [idHom_entry, Ne.symm hki]]
  simp [idHom_entry]
lemma starHom_idHom [A.HasIdentities] (xs : List A.Obj) :
    starHom A (idHom (A := A) xs) = idHom xs := by
  classical ext j i; rw [starHom_entry, idHom_entry, idHom_entry]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]
end Embed
end AdditiveHullHom

/-! ### Intrinsic additive hull `CStarCategory` -/

section AdditiveHullCategory
open AdditiveHullHom

/-- The Banach $*$-category underlying the intrinsic additive hull of `A`. -/
noncomputable def additiveHullBanach (A : CStarCategory.{u, v}) : BanachStarCategory.{u, v} where
  Obj := List A.Obj
  Hom xs ys := AdditiveHullHom A xs ys
  comp g f := comp A g f
  comp_assoc h g f := comp_assoc h g f
  add_comp g₁ g₂ f := add_comp g₁ g₂ f
  comp_add g f₁ f₂ := comp_add g f₁ f₂
  smul_comp c g f := smul_comp c g f
  comp_smul c g f := comp_smul c g f
  norm_comp_le g f := norm_comp_le g f
  starHom f := starHom A f
  starHom_involutive f := starHom_involutive f
  starHom_add f g := starHom_add f g
  starHom_smul c f := starHom_smul c f
  starHom_comp g f := starHom_comp g f

/-- Index embedding of `xs` into the left block of `xs ++ ys`. -/
def appendLeftEmb {α : Type u} (xs ys : List α) : Fin xs.length ↪ Fin (xs ++ ys).length :=
  ⟨fun i ↦ Fin.cast List.length_append.symm (Fin.castAdd ys.length i),
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
/-- Index embedding of `ys` into the right block of `xs ++ ys`. -/
def appendRightEmb {α : Type u} (xs ys : List α) : Fin ys.length ↪ Fin (xs ++ ys).length :=
  ⟨fun j ↦ Fin.cast List.length_append.symm (Fin.natAdd xs.length j),
    fun _ _ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; simp only [Fin.val_cast, Fin.val_natAdd] at hv; omega)⟩
@[simp] lemma appendLeftEmb_val {α : Type u} (xs ys : List α) (i : Fin xs.length) :
    (appendLeftEmb xs ys i).val = i.val := rfl
@[simp] lemma appendRightEmb_val {α : Type u} (xs ys : List α) (j : Fin ys.length) :
    (appendRightEmb xs ys j).val = xs.length + j.val := rfl
lemma appendLeftEmb_get {α : Type u} (xs ys : List α) (i : Fin xs.length) :
    (xs ++ ys).get (appendLeftEmb xs ys i) = xs.get i := List.getElem_append_left i.isLt
lemma appendRightEmb_get {α : Type u} (xs ys : List α) (j : Fin ys.length) :
    (xs ++ ys).get (appendRightEmb xs ys j) = ys.get j := by
  change (xs ++ ys)[(appendRightEmb xs ys j).val] = ys[j.val]; simp
private lemma appendLeftEmb_ne_appendRightEmb {α : Type u} (xs ys : List α)
    (i : Fin xs.length) (j : Fin ys.length) : appendLeftEmb xs ys i ≠ appendRightEmb xs ys j := by
  intro h; have hv := congrArg Fin.val h
  simp only [appendLeftEmb_val, appendRightEmb_val] at hv; omega
private lemma append_cases {α : Type u} (xs ys : List α) (k : Fin (xs ++ ys).length) :
    (∃ m : Fin xs.length, appendLeftEmb xs ys m = k) ∨
      (∃ n : Fin ys.length, appendRightEmb xs ys n = k) := by
  by_cases hk : k.val < xs.length
  · exact Or.inl ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
  · have hlen : k.val < xs.length + ys.length := by simpa [List.length_append] using k.isLt
    exact Or.inr ⟨⟨k.val - xs.length, by omega⟩, Fin.ext (by simp only [appendRightEmb_val]; omega)⟩

open scoped ComplexOrder in
/-- The intrinsic additive hull `A.additiveHull` of a $C^*$-category `A`. Objects are finite lists
of objects of `A`, morphisms are matrices of morphisms in `A`, and the norm is the column-pairing
operator norm. -/
noncomputable def additiveHull (A : CStarCategory.{u, v}) : CStarCategory.{u, v} :=
  ofSpectrumNonneg (additiveHullBanach A) (fun f ↦ AdditiveHullHom.norm_star_comp_self f)
    (fun {xs ys} f ↦ by
      intro _ _ z hz
      let xs' : List A.Obj := xs; let ys' : List A.Obj := ys
      let f' : AdditiveHullHom A xs' ys' := f; let zs : (additiveHullBanach A).Obj := xs' ++ ys'
      let _ : CStarRing ((additiveHullBanach A).Hom zs zs) :=
        { norm_mul_self_le := fun g ↦ le_of_eq ((sq ‖g‖).symm.trans
            (AdditiveHullHom.norm_star_comp_self (A := A) (xs := zs) (ys := zs) g).symm) }
      let _ : NonUnitalCStarAlgebra ((additiveHullBanach A).Hom zs zs) := {}
      let _ : PartialOrder ((additiveHullBanach A).Hom xs xs) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing ((additiveHullBanach A).Hom xs xs) :=
        CStarAlgebra.spectralOrderedRing _
      let _ : PartialOrder ((additiveHullBanach A).Hom zs zs) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing ((additiveHullBanach A).Hom zs zs) :=
        CStarAlgebra.spectralOrderedRing _
      let inl : (additiveHullBanach A).Hom xs xs →⋆ₙₐ[ℂ] (additiveHullBanach A).Hom zs zs :=
        { toFun := embedHom (appendLeftEmb xs' ys') (appendLeftEmb_get xs' ys')
            (appendLeftEmb xs' ys') (appendLeftEmb_get xs' ys')
          map_zero' := embedHom_zero _ _ _ _, map_add' := embedHom_add _ _ _ _
          map_smul' := embedHom_smul _ _ _ _
          map_mul' := fun g₁ g₂ ↦ (embedHom_comp _ _ _ _ _ _ g₁ g₂).symm
          map_star' := fun g ↦ (embedHom_starHom _ _ _ _ g).symm }
      let Mf : (additiveHullBanach A).Hom zs zs :=
        embedHom (appendLeftEmb xs' ys') (appendLeftEmb_get xs' ys')
          (appendRightEmb xs' ys') (appendRightEmb_get xs' ys') f'
      let ff : (additiveHullBanach A).Hom xs xs :=
        (additiveHullBanach A).comp ((additiveHullBanach A).starHom f) f
      have h_eq : inl ff = star Mf * Mf := by
        change embedHom (appendLeftEmb xs' ys') (appendLeftEmb_get xs' ys')
          (appendLeftEmb xs' ys') (appendLeftEmb_get xs' ys') (comp A (starHom A f') f') =
          comp A (starHom A Mf) Mf
        rw [← embedHom_comp (appendLeftEmb xs' ys') (appendLeftEmb_get xs' ys')
          (appendRightEmb xs' ys') (appendRightEmb_get xs' ys')
          (appendLeftEmb xs' ys') (appendLeftEmb_get xs' ys') (starHom A f') f',
          ← embedHom_starHom]
      have hinj : Function.Injective inl := embedHom_injective (appendLeftEmb xs' ys')
        (appendLeftEmb_get xs' ys') (appendLeftEmb xs' ys') (appendLeftEmb_get xs' ys')
      have h_pos_xs : 0 ≤ ff := (NonUnitalStarAlgHom.map_le_map_iff inl hinj).mp
        (by rw [map_zero, h_eq]; exact star_mul_self_nonneg Mf)
      have hpos_u : 0 ≤ (ff : Unitization ℂ ((additiveHullBanach A).Hom xs xs)) :=
        (Unitization.inr_nonneg_iff ℂ).mpr h_pos_xs
      have hre : z = (z.re : ℂ) := (IsSelfAdjoint.of_nonneg hpos_u).mem_spectrum_eq_re hz
      have hz_re : z.re ∈ spectrum ℝ (ff : Unitization ℂ ((additiveHullBanach A).Hom xs xs)) := by
        rw [← spectrum.algebraMap_mem_iff ℂ]; exact hre ▸ hz
      exact ⟨z.re, spectrum_nonneg_of_nonneg hpos_u hz_re, hre.symm⟩)
@[simp, grind =] lemma additiveHull_obj (A : CStarCategory.{u, v}) :
    A.additiveHull.Obj = List A.Obj := rfl
@[simp, grind =] lemma additiveHull_hom (A : CStarCategory.{u, v}) (xs ys : List A.Obj) :
    A.additiveHull.Hom xs ys = AdditiveHullHom A xs ys := rfl
@[simp, grind =] lemma additiveHull_comp (A : CStarCategory.{u, v}) {xs ys zs : List A.Obj}
    (g : AdditiveHullHom A ys zs) (f : AdditiveHullHom A xs ys) :
    A.additiveHull.comp g f = comp A g f := rfl
@[simp, grind =] lemma additiveHull_starHom (A : CStarCategory.{u, v}) {xs ys : List A.Obj}
    (f : AdditiveHullHom A xs ys) : A.additiveHull.starHom f = starHom A f := rfl
/-- When `A` is unital, its additive hull `A.additiveHull` is also unital. -/
noncomputable instance instHasIdentitiesAdditiveHull (A : CStarCategory.{u, v})
    [A.HasIdentities] : A.additiveHull.HasIdentities where
  idObj xs := idHom xs
  idObj_comp {xs ys} f := idHom_comp (A := A) (xs := xs) (ys := ys) f
  comp_idObj {xs ys} f := comp_idHom (A := A) (xs := xs) (ys := ys) f
@[simp, grind =] lemma additiveHull_idObj (A : CStarCategory.{u, v}) [A.HasIdentities]
    (xs : List A.Obj) : (A.additiveHull.idObj xs : AdditiveHullHom A xs xs) = idHom xs := rfl
/-- Morphisms in `A.additiveHull` out of the empty list form a zero space. -/
theorem additiveHull_subsingleton_of_nil_left (A : CStarCategory.{u, v}) (ys : List A.Obj) :
    Subsingleton (A.additiveHull.Hom [] ys) :=
  ⟨fun f g ↦ AdditiveHullHom.ext (x := f) (y := g) (funext fun _ ↦ funext fun i ↦ Fin.elim0 i)⟩
/-- Morphisms in `A.additiveHull` into the empty list form a zero space. -/
theorem additiveHull_subsingleton_of_nil_right (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    Subsingleton (A.additiveHull.Hom xs []) :=
  ⟨fun f g ↦ AdditiveHullHom.ext (x := f) (y := g) (funext fun j ↦ Fin.elim0 j)⟩
/-- Canonical full, faithful, isometric singleton inclusion `A ↪ A.additiveHull` sending `x`
to `[x]` and `a : A.Hom x y` to the `1 × 1` matrix `[a]`. -/
noncomputable def toAdditiveHull (A : CStarCategory.{u, v}) : CStarFunctor A A.additiveHull where
  obj x := [x]
  map {x y} a := ⟨fun j i ↦ castHom (by simp [Fin.eq_zero i]) (by simp [Fin.eq_zero j]) a⟩
  map_add f g := by change AdditiveHullHom.mk _ = _ + _; ext j i; simp
  map_smul c f := by change AdditiveHullHom.mk _ = c • _; ext j i; simp
  map_comp {x y z} f g := by
    change AdditiveHullHom.mk _ = comp A (AdditiveHullHom.mk _) (AdditiveHullHom.mk _)
    ext k i; rw [Fin.eq_zero k, Fin.eq_zero i]; simp only [comp_entry]
    rw [show (Finset.univ : Finset (Fin 1)) = {0} from by ext m; simp [Fin.eq_zero m],
      Finset.sum_singleton]; rfl
  map_starHom f := by change AdditiveHullHom.mk _ = starHom A _; ext i j; simp
@[simp, grind =] lemma toAdditiveHull_obj (A : CStarCategory.{u, v}) (x : A.Obj) :
    A.toAdditiveHull.obj x = [x] := rfl
@[simp, grind =] lemma toAdditiveHull_map_entry (A : CStarCategory.{u, v}) {x y : A.Obj}
    (a : A.Hom x y) (j : Fin ([y] : List A.Obj).length) (i : Fin ([x] : List A.Obj).length) :
    (A.toAdditiveHull.map a : AdditiveHullHom A [x] [y]).entry j i =
      castHom (by simp [Fin.eq_zero i]) (by simp [Fin.eq_zero j]) a := rfl
/-- The singleton inclusion `A.toAdditiveHull` is faithful. -/
theorem toAdditiveHull_isFaithful (A : CStarCategory.{u, v}) : A.toAdditiveHull.IsFaithful :=
  fun x y _ _ hfg ↦ by simpa using congrArg (fun M : AdditiveHullHom A [x] [y] ↦ M.entry 0 0) hfg
/-- The singleton inclusion `A.toAdditiveHull` is full. -/
theorem toAdditiveHull_isFull (A : CStarCategory.{u, v}) : A.toAdditiveHull.IsFull :=
  fun x y M ↦
    let M' : AdditiveHullHom A [x] [y] := M
    ⟨M'.entry 0 0, by
      change AdditiveHullHom.mk _ = M'; ext j i; rw [Fin.eq_zero j, Fin.eq_zero i]; rfl⟩
/-- The singleton inclusion `A.toAdditiveHull` is isometric on every morphism space. -/
theorem toAdditiveHull_norm_map (A : CStarCategory.{u, v}) {x y : A.Obj} (a : A.Hom x y) :
    ‖A.toAdditiveHull.map a‖ = ‖a‖ :=
  A.toAdditiveHull.norm_map_eq_of_faithful A.toAdditiveHull_isFaithful a
/-- When `A` is unital, `A.toAdditiveHull` is a unital $C^*$-functor. -/
theorem toAdditiveHull_isUnitalFunctor (A : CStarCategory.{u, v}) [A.HasIdentities] :
    A.toAdditiveHull.IsUnitalFunctor := fun x ↦ by
  change AdditiveHullHom.mk _ = idHom [x]
  ext j i; rw [Fin.eq_zero j, Fin.eq_zero i]; simp [idHom_entry]
end AdditiveHullCategory
/-- `A.additiveHull` is unital if and only if `A` is unital. -/
theorem additiveHull_isUnital_iff (A : CStarCategory.{u, v}) :
    A.additiveHull.IsUnital ↔ A.IsUnital := by
  refine ⟨fun ⟨hId⟩ ↦ A.isUnital_iff_exists.mpr ?_, fun ⟨_⟩ ↦ ⟨inferInstance⟩⟩
  let idf : ∀ x : A.Obj, A.Hom x x := fun x ↦ (hId.idObj [x] : AdditiveHullHom A [x] [x]).entry 0 0
  have hid_eq : ∀ x : A.Obj, A.toAdditiveHull.map (idf x) = hId.idObj [x] := fun x ↦ by
    let M : AdditiveHullHom A [x] [x] := hId.idObj [x]
    change AdditiveHullHom.mk _ = M; ext j i; rw [Fin.eq_zero j, Fin.eq_zero i]; rfl
  refine ⟨idf, fun {x y} f ↦ A.toAdditiveHull_isFaithful ?_,
    fun {x y} f ↦ A.toAdditiveHull_isFaithful ?_⟩
  · rw [A.toAdditiveHull.map_comp, hid_eq y]
    exact @HasIdentities.idObj_comp A.additiveHull hId [x] [y] (A.toAdditiveHull.map f)
  · rw [A.toAdditiveHull.map_comp, hid_eq x]
    exact @HasIdentities.comp_idObj A.additiveHull hId [x] [y] (A.toAdditiveHull.map f)

/-! ### Finite $*$-direct sums and universal property of the additive hull -/

section DirectSums
open AdditiveHullHom
lemma idHom_entry_self {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs : List A.Obj) (i : Fin xs.length) :
    (idHom xs).entry i i = A.idObj (xs.get i) := by simp [idHom_entry]
lemma idHom_entry_of_ne {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs : List A.Obj) {j i : Fin xs.length} (h : i ≠ j) :
    (idHom xs).entry j i = 0 := by simp [idHom_entry, h]
/-- Any finite family of isometries into `s` in a unital $C^*$-category `B` whose range projections
sum to `idObj s` is automatically pairwise orthogonal. -/
theorem starHom_comp_eq_zero_of_sum_comp_starHom_eq_idObj
    {B : CStarCategory.{u, v}} [B.HasIdentities] {n : ℕ} {x : Fin n → B.Obj} {s : B.Obj}
    {ι : ∀ i : Fin n, B.Hom (x i) s} (h_iso : ∀ i : Fin n, B.IsIsometry (ι i))
    (h_id : (∑ i : Fin n, B.comp (ι i) (B.starHom (ι i))) = B.idObj s)
    {i j : Fin n} (hij : i ≠ j) : B.comp (B.starHom (ι j)) (ι i) = 0 := by
  let u : ∀ k : Fin n, B.Hom (x i) (x k) := fun k ↦ B.comp (B.starHom (ι k)) (ι i)
  have hsum : (∑ k : Fin n, B.comp (B.starHom (u k)) (u k)) = B.idObj (x i) := by
    calc (∑ k : Fin n, B.comp (B.starHom (u k)) (u k))
        = B.comp (B.starHom (ι i))
            (B.comp (∑ k : Fin n, B.comp (ι k) (B.starHom (ι k))) (ι i)) := by
          rw [sum_comp, comp_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [u, B.starHom_comp, B.starHom_involutive, B.comp_assoc]
      _ = B.idObj (x i) := by rw [h_id, B.idObj_comp, (B.isIsometry_iff _).mp (h_iso i)]
  have hui : B.comp (B.starHom (u i)) (u i) = B.idObj (x i) := by
    simp only [u, (B.isIsometry_iff _).mp (h_iso i), B.starHom_idObj, B.idObj_comp]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hui] at hsum
  have herase : ∑ k ∈ Finset.univ.erase i, B.comp (B.starHom (u k)) (u k) = 0 :=
    add_left_cancel (hsum.trans (add_zero _).symm)
  have hj_le : B.comp (B.starHom (u j)) (u j) ≤ 0 :=
    (Finset.single_le_sum (fun k _ ↦ B.star_comp_self_nonneg (u k))
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).trans_eq herase
  exact B.star_comp_self_eq_zero_iff.mp (le_antisymm hj_le (B.star_comp_self_nonneg (u j)))
section IndexedDirectSum
variable {B : CStarCategory.{u, v}} [B.HasIdentities] {n : ℕ} {x : Fin n → B.Obj} {s₁ s₂ : B.Obj}
  {ι₁ : ∀ i : Fin n, B.Hom (x i) s₁} {ι₂ : ∀ i : Fin n, B.Hom (x i) s₂}
/-- Canonical unitary isomorphism `s₁ ≅ s₂` between any two `Fin n`-indexed $*$-direct sums of the
same family `x : Fin n → B.Obj` in a unital $C^*$-category `B`. -/
noncomputable def directSumUnitaryIso (h_iso₁ : ∀ i, B.IsIsometry (ι₁ i))
    (h_id₁ : (∑ i, B.comp (ι₁ i) (B.starHom (ι₁ i))) = B.idObj s₁)
    (h_iso₂ : ∀ i, B.IsIsometry (ι₂ i))
    (h_id₂ : (∑ i, B.comp (ι₂ i) (B.starHom (ι₂ i))) = B.idObj s₂) : B.UnitaryIso s₁ s₂ where
  hom := ∑ i, B.comp (ι₂ i) (B.starHom (ι₁ i))
  starHom_comp_hom := by
    rw [show B.starHom (∑ i, B.comp (ι₂ i) (B.starHom (ι₁ i))) =
        ∑ j, B.comp (ι₁ j) (B.starHom (ι₂ j)) from by simp [starHom_sum], comp_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h_id₁
    rw [sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun m _ hmi ↦ by
      rw [B.comp_assoc, ← B.comp_assoc (B.starHom (ι₂ m)) (ι₂ i),
        B.starHom_comp_eq_zero_of_sum_comp_starHom_eq_idObj h_iso₂ h_id₂ hmi.symm, B.zero_comp,
        B.comp_zero]]
    rw [B.comp_assoc, ← B.comp_assoc (B.starHom (ι₂ i)) (ι₂ i),
      (B.isIsometry_iff _).mp (h_iso₂ i), B.idObj_comp]
  hom_comp_starHom := by
    rw [show B.starHom (∑ i, B.comp (ι₂ i) (B.starHom (ι₁ i))) =
        ∑ j, B.comp (ι₁ j) (B.starHom (ι₂ j)) from by simp [starHom_sum], comp_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h_id₂
    rw [sum_comp, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun m _ hmj ↦ by
      rw [B.comp_assoc, ← B.comp_assoc (B.starHom (ι₁ m)) (ι₁ j),
        B.starHom_comp_eq_zero_of_sum_comp_starHom_eq_idObj h_iso₁ h_id₁ hmj.symm, B.zero_comp,
        B.comp_zero]]
    rw [B.comp_assoc, ← B.comp_assoc (B.starHom (ι₁ j)) (ι₁ j),
      (B.isIsometry_iff _).mp (h_iso₁ j), B.idObj_comp]
@[simp, grind =] lemma directSumUnitaryIso_hom {h_iso₁ : ∀ i, B.IsIsometry (ι₁ i)}
    {h_id₁ : (∑ i, B.comp (ι₁ i) (B.starHom (ι₁ i))) = B.idObj s₁}
    {h_iso₂ : ∀ i, B.IsIsometry (ι₂ i)}
    {h_id₂ : (∑ i, B.comp (ι₂ i) (B.starHom (ι₂ i))) = B.idObj s₂} :
    (B.directSumUnitaryIso h_iso₁ h_id₁ h_iso₂ h_id₂).hom =
      ∑ i, B.comp (ι₂ i) (B.starHom (ι₁ i)) := rfl
lemma directSumUnitaryIso_comp_inHom (h_iso₁ : ∀ i, B.IsIsometry (ι₁ i))
    (h_id₁ : (∑ i, B.comp (ι₁ i) (B.starHom (ι₁ i))) = B.idObj s₁)
    {h_iso₂ : ∀ i, B.IsIsometry (ι₂ i)}
    {h_id₂ : (∑ i, B.comp (ι₂ i) (B.starHom (ι₂ i))) = B.idObj s₂} (i : Fin n) :
    B.comp (B.directSumUnitaryIso h_iso₁ h_id₁ h_iso₂ h_id₂).hom (ι₁ i) = ι₂ i := by
  rw [directSumUnitaryIso_hom, sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    fun m _ hmi ↦ by rw [B.comp_assoc,
      B.starHom_comp_eq_zero_of_sum_comp_starHom_eq_idObj h_iso₁ h_id₁ hmi.symm, B.comp_zero]]
  rw [B.comp_assoc, (B.isIsometry_iff _).mp (h_iso₁ i), B.comp_idObj]
/-- Uniqueness of the morphism intertwining two `Fin n`-indexed $*$-direct-sum inclusion systems. -/
theorem eq_directSumUnitaryIso_hom {h_iso₁ : ∀ i, B.IsIsometry (ι₁ i)}
    (h_id₁ : (∑ i, B.comp (ι₁ i) (B.starHom (ι₁ i))) = B.idObj s₁)
    {h_iso₂ : ∀ i, B.IsIsometry (ι₂ i)}
    {h_id₂ : (∑ i, B.comp (ι₂ i) (B.starHom (ι₂ i))) = B.idObj s₂}
    {v : B.Hom s₁ s₂} (hv : ∀ i : Fin n, B.comp v (ι₁ i) = ι₂ i) :
    v = (B.directSumUnitaryIso h_iso₁ h_id₁ h_iso₂ h_id₂).hom := by
  calc v = B.comp v (B.idObj s₁) := (B.comp_idObj v).symm
    _ = B.comp v (∑ i, B.comp (ι₁ i) (B.starHom (ι₁ i))) := by rw [← h_id₁]
    _ = ∑ i, B.comp (ι₂ i) (B.starHom (ι₁ i)) := by
        rw [comp_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← B.comp_assoc, hv i]
end IndexedDirectSum
/-- Predicate asserting that `s` with structure maps `ι i : B.Hom (xs.get i) s` is a finite
$*$-direct sum of `xs` in a unital $C^*$-category `B`: every `ι i` is an isometry and
`∑ i, ι i ∘ (ι i)^* = idObj s`. -/
def IsDirectSum {B : CStarCategory.{u, v}} [B.HasIdentities] (xs : List B.Obj) (s : B.Obj)
    (ι : ∀ i : Fin xs.length, B.Hom (xs.get i) s) : Prop :=
  (∀ i : Fin xs.length, B.IsIsometry (ι i)) ∧
  (∑ i : Fin xs.length, B.comp (ι i) (B.starHom (ι i))) = B.idObj s
lemma isDirectSum_def {B : CStarCategory.{u, v}} [B.HasIdentities] (xs : List B.Obj) (s : B.Obj)
    (ι : ∀ i : Fin xs.length, B.Hom (xs.get i) s) :
    B.IsDirectSum xs s ι = ((∀ i, B.IsIsometry (ι i)) ∧
      (∑ i, B.comp (ι i) (B.starHom (ι i))) = B.idObj s) := rfl
@[simp, grind =] lemma isDirectSum_iff {B : CStarCategory.{u, v}} [B.HasIdentities]
    (xs : List B.Obj) (s : B.Obj) (ι : ∀ i : Fin xs.length, B.Hom (xs.get i) s) :
    B.IsDirectSum xs s ι ↔ (∀ i, B.IsIsometry (ι i)) ∧
      (∑ i, B.comp (ι i) (B.starHom (ι i))) = B.idObj s := Iff.rfl
/-- Structure maps of a finite $*$-direct sum are automatically pairwise orthogonal. -/
theorem IsDirectSum.starHom_comp_of_ne {B : CStarCategory.{u, v}} [B.HasIdentities]
    {xs : List B.Obj} {s : B.Obj} {ι : ∀ i : Fin xs.length, B.Hom (xs.get i) s}
    (h : B.IsDirectSum xs s ι) {i j : Fin xs.length} (hij : i ≠ j) :
    B.comp (B.starHom (ι j)) (ι i) = 0 :=
  B.starHom_comp_eq_zero_of_sum_comp_starHom_eq_idObj h.1 h.2 hij
/-- Equivalence of `IsDirectSum` with the three-condition formulation including pairwise
orthogonality. -/
theorem isDirectSum_iff_with_orth {B : CStarCategory.{u, v}} [B.HasIdentities]
    (xs : List B.Obj) (s : B.Obj) (ι : ∀ i : Fin xs.length, B.Hom (xs.get i) s) :
    B.IsDirectSum xs s ι ↔ (∀ i, B.IsIsometry (ι i)) ∧
      (∀ ⦃i j⦄, i ≠ j → B.comp (B.starHom (ι j)) (ι i) = 0) ∧
      (∑ i, B.comp (ι i) (B.starHom (ι i))) = B.idObj s :=
  ⟨fun h ↦ ⟨h.1, fun _ _ hij ↦ h.starHom_comp_of_ne hij, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
/-- Canonical unitary isomorphism `s₁ ≅ s₂` between any two finite $*$-direct sums `(s₁, ι₁)` and
`(s₂, ι₂)` of the same list `xs` in `B`. -/
noncomputable def IsDirectSum.unitaryIso {B : CStarCategory.{u, v}} [B.HasIdentities]
    {xs : List B.Obj} {s₁ s₂ : B.Obj} {ι₁ : ∀ i, B.Hom (xs.get i) s₁}
    {ι₂ : ∀ i, B.Hom (xs.get i) s₂} (h₁ : B.IsDirectSum xs s₁ ι₁) (h₂ : B.IsDirectSum xs s₂ ι₂) :
    B.UnitaryIso s₁ s₂ := B.directSumUnitaryIso h₁.1 h₁.2 h₂.1 h₂.2
@[simp] lemma IsDirectSum.unitaryIso_comp_inHom {B : CStarCategory.{u, v}} [B.HasIdentities]
    {xs : List B.Obj} {s₁ s₂ : B.Obj} {ι₁ : ∀ i, B.Hom (xs.get i) s₁}
    {ι₂ : ∀ i, B.Hom (xs.get i) s₂} (h₁ : B.IsDirectSum xs s₁ ι₁) (h₂ : B.IsDirectSum xs s₂ ι₂)
    (i : Fin xs.length) : B.comp (h₁.unitaryIso h₂).hom (ι₁ i) = ι₂ i :=
  B.directSumUnitaryIso_comp_inHom h₁.1 h₁.2 i
/-- Uniqueness of the comparison isomorphism between two finite $*$-direct sums. -/
theorem IsDirectSum.eq_unitaryIso_hom {B : CStarCategory.{u, v}} [B.HasIdentities]
    {xs : List B.Obj} {s₁ s₂ : B.Obj} {ι₁ : ∀ i, B.Hom (xs.get i) s₁}
    {ι₂ : ∀ i, B.Hom (xs.get i) s₂} (h₁ : B.IsDirectSum xs s₁ ι₁) (h₂ : B.IsDirectSum xs s₂ ι₂)
    {v : B.Hom s₁ s₂} (hv : ∀ i, B.comp v (ι₁ i) = ι₂ i) : v = (h₁.unitaryIso h₂).hom :=
  B.eq_directSumUnitaryIso_hom h₁.2 (h_iso₂ := h₂.1) (h_id₂ := h₂.2) hv
namespace AdditiveHull
/-- Canonical column inclusion `[xs.get i] → xs` in `A.additiveHull` when `A` is unital. -/
noncomputable def inSingleton {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs : List A.Obj) (i : Fin xs.length) : AdditiveHullHom A [xs.get i] xs :=
  ⟨fun j k ↦ @dite _ (i = j) (Classical.propDecidable _)
    (fun h ↦ castHom (by simp [Fin.eq_zero k]) (congrArg xs.get h) (A.idObj (xs.get i)))
    (fun _ ↦ 0)⟩
@[simp, grind =] lemma inSingleton_entry {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs : List A.Obj) (i j : Fin xs.length) (k : Fin ([xs.get i] : List A.Obj).length) :
    (inSingleton xs i).entry j k = @dite _ (i = j) (Classical.propDecidable _)
      (fun h ↦ castHom (by simp [Fin.eq_zero k]) (congrArg xs.get h) (A.idObj (xs.get i)))
      (fun _ ↦ 0) := rfl
private lemma comp_starHom_castHom_idObj {A : CStarCategory.{u, v}} [A.HasIdentities]
    {x y z : A.Obj} (hx : x = y) (hy : x = z) :
    A.comp (A.starHom (castHom hx hy (A.idObj x))) (castHom hx hy (A.idObj x)) = A.idObj y := by
  subst hx hy; rw [castHom_rfl, A.starHom_idObj, A.idObj_comp]
private lemma comp_castHom_idObj_starHom {A : CStarCategory.{u, v}} [A.HasIdentities]
    {x y z : A.Obj} (hx : x = y) (hy : x = z) :
    A.comp (castHom hx hy (A.idObj x)) (A.starHom (castHom hx hy (A.idObj x))) = A.idObj z := by
  subst hx hy; rw [castHom_rfl, A.starHom_idObj, A.idObj_comp]

/-- Each singleton column inclusion `inSingleton xs i` is an isometry in `A.additiveHull`. -/
theorem isIsometry_inSingleton {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs : List A.Obj) (i : Fin xs.length) : A.additiveHull.IsIsometry (inSingleton xs i) := by
  classical
  change comp A (starHom A (inSingleton xs i)) (inSingleton xs i) = idHom [xs.get i]
  ext k l; rw [Fin.eq_zero k, Fin.eq_zero l, comp_entry, idHom_entry_self,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by
      simp [inSingleton_entry, Ne.symm hji]]
  simp only [starHom_entry, inSingleton_entry, ↓reduceDIte]
  exact comp_starHom_castHom_idObj _ _
/-- Range projections of `inSingleton xs i` sum to `idHom xs`. -/
theorem sum_inSingleton_comp_starHom {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs : List A.Obj) :
    (∑ i : Fin xs.length, comp A (inSingleton xs i) (starHom A (inSingleton xs i))) = idHom xs := by
  classical
  have hu : ∀ x : A.Obj, (Finset.univ : Finset (Fin ([x] : List A.Obj).length)) = {0} :=
    fun _ ↦ by ext m; simp [Fin.eq_zero m]
  ext j i; rw [sum_entry, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun r _ hrj ↦ by
    rw [comp_entry]; exact Finset.sum_eq_zero fun m _ ↦ by
      rw [show (inSingleton xs r).entry j m = 0 from by simp [inSingleton_entry, hrj], A.zero_comp]]
  rw [comp_entry, hu, Finset.sum_singleton, starHom_entry]
  by_cases hij : i = j
  · subst hij; rw [idHom_entry_self]
    simp only [inSingleton_entry, ↓reduceDIte]; exact comp_castHom_idObj_starHom _ _
  · rw [idHom_entry_of_ne xs hij, show (inSingleton xs j).entry i 0 = 0 from by
      simp [inSingleton_entry, Ne.symm hij]; rfl, A.starHom_zero, A.comp_zero]

/-- Transport the source object list of an `AdditiveHullHom` along an equality. -/
def castSrc {A : CStarCategory.{u, v}} {xs xs' ys : List A.Obj} (h : xs = xs')
    (f : AdditiveHullHom A xs ys) : AdditiveHullHom A xs' ys := h ▸ f
/-- Canonical column inclusion `(xs.map (fun x ↦ [x])).get i → xs` in `A.additiveHull`. -/
noncomputable def inSingletonMap {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs : List A.Obj) (i : Fin (xs.map (fun x ↦ [x])).length) :
    AdditiveHullHom A ((xs.map (fun x ↦ [x])).get i) xs :=
  castSrc (by simp [List.get_eq_getElem]) (inSingleton xs (Fin.cast (List.length_map _) i))
private lemma isIsometry_castSrc {A : CStarCategory.{u, v}} [A.HasIdentities]
    {xs xs' ys : List A.Obj} (h : xs = xs') (f : AdditiveHullHom A xs ys) :
    A.additiveHull.IsIsometry (castSrc h f) ↔ A.additiveHull.IsIsometry f := by subst h; rfl
private lemma comp_castSrc_starHom {A : CStarCategory.{u, v}} {xs xs' ys : List A.Obj}
    (h : xs = xs') (f : AdditiveHullHom A xs ys) :
    comp A (castSrc h f) (starHom A (castSrc h f)) = comp A f (starHom A f) := by subst h; rfl

/-- Every list `xs` in `A.additiveHull` is the $*$-direct sum of its singletons `[xs.get i]`. -/
theorem isDirectSum_inSingleton {A : CStarCategory.{u, v}} [A.HasIdentities] (xs : List A.Obj) :
    A.additiveHull.IsDirectSum (xs.map (fun x ↦ [x])) xs (inSingletonMap xs) := by
  refine ⟨fun i ↦ (isIsometry_castSrc _ _).mpr (isIsometry_inSingleton xs _), ?_⟩
  change (∑ i : Fin (xs.map (fun x ↦ [x])).length,
    comp A (inSingletonMap xs i) (starHom A (inSingletonMap xs i))) = idHom xs
  simp only [inSingletonMap, comp_castSrc_starHom]
  let e : Fin (xs.map (fun x ↦ [x])).length ≃ Fin xs.length :=
    (Fin.castOrderIso (List.length_map (f := fun x ↦ [x]))).toEquiv
  exact (e.sum_comp fun j ↦ comp A (inSingleton xs j) (starHom A (inSingleton xs j))).trans
    (sum_inSingleton_comp_starHom xs)

lemma reflEmb_get {α : Type u} (xs : List α) (i : Fin xs.length) :
    xs.get ((Function.Embedding.refl (Fin xs.length)) i) = xs.get i := rfl
/-- Left inclusion `xs → xs ++ ys` for binary direct sums in `A.additiveHull`. -/
noncomputable def inLeft {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs ys : List A.Obj) : AdditiveHullHom A xs (xs ++ ys) :=
  embedHom (Function.Embedding.refl (Fin xs.length)) (reflEmb_get xs)
    (appendLeftEmb xs ys) (appendLeftEmb_get xs ys) (idHom xs)
/-- Right inclusion `ys → xs ++ ys` for binary direct sums in `A.additiveHull`. -/
noncomputable def inRight {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs ys : List A.Obj) : AdditiveHullHom A ys (xs ++ ys) :=
  embedHom (Function.Embedding.refl (Fin ys.length)) (reflEmb_get ys)
    (appendRightEmb xs ys) (appendRightEmb_get xs ys) (idHom ys)

/-- The left block inclusion `inLeft xs ys` is an isometry in `A.additiveHull`. -/
theorem isIsometry_inLeft {A : CStarCategory.{u, v}} [A.HasIdentities] (xs ys : List A.Obj) :
    A.additiveHull.IsIsometry (inLeft xs ys) := by
  change comp A (starHom A (inLeft xs ys)) (inLeft xs ys) = idHom xs
  rw [inLeft, embedHom_starHom, embedHom_comp, starHom_idHom, idHom_comp]
  ext j i; exact (embedHom_apply _ _ _ _ _ j i).trans (castHom_rfl _)
/-- The right block inclusion `inRight xs ys` is an isometry in `A.additiveHull`. -/
theorem isIsometry_inRight {A : CStarCategory.{u, v}} [A.HasIdentities] (xs ys : List A.Obj) :
    A.additiveHull.IsIsometry (inRight xs ys) := by
  change comp A (starHom A (inRight xs ys)) (inRight xs ys) = idHom ys
  rw [inRight, embedHom_starHom, embedHom_comp, starHom_idHom, idHom_comp]
  ext j i; exact (embedHom_apply _ _ _ _ _ j i).trans (castHom_rfl _)
/-- Orthogonality `(inRight xs ys)^* ∘ inLeft xs ys = 0` in `A.additiveHull`. -/
theorem starHom_inRight_comp_inLeft {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs ys : List A.Obj) : comp A (starHom A (inRight xs ys)) (inLeft xs ys) = 0 := by
  ext j i; rw [comp_entry, zero_entry]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [starHom_entry, inRight, inLeft]
  rcases append_cases xs ys k with ⟨m, rfl⟩ | ⟨n, rfl⟩
  · rw [embedHom_apply_of_not_mem_left _ _ _ _ _ _
      (fun ⟨n, hn⟩ ↦ appendLeftEmb_ne_appendRightEmb xs ys m n hn.symm),
      A.starHom_zero, A.zero_comp]
  · rw [embedHom_apply_of_not_mem_left _ _ _ _ _ _
      (fun ⟨m, hm⟩ ↦ appendLeftEmb_ne_appendRightEmb xs ys m n hm), A.comp_zero]
private lemma castHom_idObj_same {A : CStarCategory.{u, v}} [A.HasIdentities] {x y : A.Obj}
    (h : x = y) : castHom h h (A.idObj x) = A.idObj y := by subst h; rfl
/-- Partition of unity `inLeft ∘ inLeft^* + inRight ∘ inRight^* = idObj (xs ++ ys)` in
`A.additiveHull`. -/
theorem inLeft_comp_starHom_add_inRight {A : CStarCategory.{u, v}} [A.HasIdentities]
    (xs ys : List A.Obj) :
    comp A (inLeft xs ys) (starHom A (inLeft xs ys)) +
      comp A (inRight xs ys) (starHom A (inRight xs ys)) = idHom (xs ++ ys) := by
  have hl : comp A (inLeft xs ys) (starHom A (inLeft xs ys)) =
      embedHom (appendLeftEmb xs ys) (appendLeftEmb_get xs ys)
        (appendLeftEmb xs ys) (appendLeftEmb_get xs ys) (idHom xs) := by
    rw [inLeft, embedHom_starHom, embedHom_comp, starHom_idHom, idHom_comp]
  have hr : comp A (inRight xs ys) (starHom A (inRight xs ys)) =
      embedHom (appendRightEmb xs ys) (appendRightEmb_get xs ys)
        (appendRightEmb xs ys) (appendRightEmb_get xs ys) (idHom ys) := by
    rw [inRight, embedHom_starHom, embedHom_comp, starHom_idHom, idHom_comp]
  have hne := appendLeftEmb_ne_appendRightEmb xs ys
  rw [hl, hr]; ext j i; rw [add_entry]
  rcases append_cases xs ys j with ⟨mj, rfl⟩ | ⟨nj, rfl⟩ <;>
    rcases append_cases xs ys i with ⟨mi, rfl⟩ | ⟨ni, rfl⟩
  · rw [embedHom_apply, embedHom_apply_of_not_mem_left _ _ _ _ _ _ (fun ⟨n, hn⟩ ↦ hne mj n hn.symm),
      add_zero]
    by_cases h : mi = mj
    · subst h; rw [idHom_entry_self, idHom_entry_self]; exact castHom_idObj_same _
    · rw [idHom_entry_of_ne _ h,
        idHom_entry_of_ne _ (fun he ↦ h ((appendLeftEmb xs ys).injective he)), castHom_zero]
  · rw [embedHom_apply_of_not_mem_right _ _ _ _ _ _ (fun ⟨m, hm⟩ ↦ hne m ni hm),
      embedHom_apply_of_not_mem_left _ _ _ _ _ _ (fun ⟨n, hn⟩ ↦ hne mj n hn.symm), add_zero,
      idHom_entry_of_ne _ (hne mj ni).symm]
  · rw [embedHom_apply_of_not_mem_left _ _ _ _ _ _ (fun ⟨m, hm⟩ ↦ hne m nj hm),
      embedHom_apply_of_not_mem_right _ _ _ _ _ _ (fun ⟨n, hn⟩ ↦ hne mi n hn.symm), zero_add,
      idHom_entry_of_ne _ (hne mi nj)]
  · rw [embedHom_apply_of_not_mem_left _ _ _ _ _ _ (fun ⟨m, hm⟩ ↦ hne m nj hm),
      embedHom_apply, zero_add]
    by_cases h : ni = nj
    · subst h; rw [idHom_entry_self, idHom_entry_self]; exact castHom_idObj_same _
    · rw [idHom_entry_of_ne _ h,
        idHom_entry_of_ne _ (fun he ↦ h ((appendRightEmb xs ys).injective he)), castHom_zero]
end AdditiveHull
end DirectSums
end CStarCategory

namespace CStarFunctor
open CStarCategory
section LiftAdditiveHull

@[simp] lemma map_sum {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
    (F : CStarFunctor A B) {x y : A.Obj} {ι : Type*} (s : Finset ι) (f : ι → A.Hom x y) :
    F.map (∑ k ∈ s, f k) = ∑ k ∈ s, F.map (f k) := _root_.map_sum (F.mapCLM x y) f s

section FixedSum
variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}} (F : CStarFunctor A B)
  (sumObj : List A.Obj → B.Obj)
  (inHom : ∀ (xs : List A.Obj) (i : Fin xs.length), B.Hom (F.obj (xs.get i)) (sumObj xs))

/-- Block-matrix sum realizing the action of `liftAdditiveHull` on morphisms. -/
noncomputable def liftAdditiveHullMap {xs ys : List A.Obj}
    (f : AdditiveHullHom A xs ys) : B.Hom (sumObj xs) (sumObj ys) :=
  ∑ j : Fin ys.length, ∑ i : Fin xs.length,
    B.comp (inHom ys j) (B.comp (F.map (f.entry j i)) (B.starHom (inHom xs i)))

variable [B.HasIdentities]

/-- Universal property of `A.additiveHull`: any $C^*$-functor `F : CStarFunctor A B` into a unital
$C^*$-category `B` equipped with chosen objects `sumObj xs` and pairwise orthogonal isometric
inclusions `inHom xs i` extends canonically to a $C^*$-functor `A.additiveHull → B`. -/
noncomputable def liftAdditiveHull
    (h_iso : ∀ (xs : List A.Obj) (i : Fin xs.length), B.IsIsometry (inHom xs i))
    (h_orth : ∀ (xs : List A.Obj) ⦃i j : Fin xs.length⦄,
      i ≠ j → B.comp (B.starHom (inHom xs j)) (inHom xs i) = 0) :
    CStarFunctor A.additiveHull B where
  obj := sumObj
  map {xs ys} f := liftAdditiveHullMap F sumObj inHom (xs := xs) (ys := ys) f
  map_add {xs ys} f g := by
    let xs' : List A.Obj := xs; let ys' : List A.Obj := ys
    let f' : AdditiveHullHom A xs' ys' := f; let g' : AdditiveHullHom A xs' ys' := g
    change liftAdditiveHullMap F sumObj inHom (f' + g') =
      liftAdditiveHullMap F sumObj inHom f' + liftAdditiveHullMap F sumObj inHom g'
    simp [liftAdditiveHullMap, B.add_comp, B.comp_add, Finset.sum_add_distrib]
  map_smul {xs ys} c f := by
    let xs' : List A.Obj := xs; let ys' : List A.Obj := ys; let f' : AdditiveHullHom A xs' ys' := f
    change liftAdditiveHullMap F sumObj inHom (c • f') = c • liftAdditiveHullMap F sumObj inHom f'
    simp [liftAdditiveHullMap, B.smul_comp, B.comp_smul, Finset.smul_sum]
  map_comp {xs ys zs} g f := by
    classical
    let xs' : List A.Obj := xs; let ys' : List A.Obj := ys; let zs' : List A.Obj := zs
    let g' : AdditiveHullHom A ys' zs' := g; let f' : AdditiveHullHom A xs' ys' := f
    change liftAdditiveHullMap F sumObj inHom (AdditiveHullHom.comp A g' f') =
      B.comp (liftAdditiveHullMap F sumObj inHom g') (liftAdditiveHullMap F sumObj inHom f')
    dsimp only [liftAdditiveHullMap]
    rw [CStarCategory.sum_comp]; apply Finset.sum_congr rfl; intro k _
    simp_rw [AdditiveHullHom.comp_entry, F.map_sum, F.map_comp, CStarCategory.sum_comp,
      CStarCategory.comp_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    apply Finset.sum_congr rfl; intro j _
    have dinner : ∀ (j' : Fin ys'.length) (i : Fin xs'.length),
        B.comp (B.comp (inHom zs' k) (B.comp (F.map (g'.entry k j)) (B.starHom (inHom ys' j))))
          (B.comp (inHom ys' j') (B.comp (F.map (f'.entry j' i)) (B.starHom (inHom xs' i)))) =
          if j' = j then B.comp (inHom zs' k) (B.comp
            (B.comp (F.map (g'.entry k j)) (F.map (f'.entry j i))) (B.starHom (inHom xs' i)))
          else 0 := fun j' i ↦ by
      split_ifs with hjj
      · subst hjj; rw [B.comp_assoc, B.comp_assoc (F.map (g'.entry k j')),
          ← B.comp_assoc (B.starHom (inHom ys' j')) (inHom ys' j'),
          (B.isIsometry_iff _).mp (h_iso ys' j'), B.idObj_comp,
          ← B.comp_assoc (F.map (g'.entry k j'))]
      · rw [B.comp_assoc, B.comp_assoc (F.map (g'.entry k j)),
          ← B.comp_assoc (B.starHom (inHom ys' j)) (inHom ys' j'), h_orth ys' hjj,
          B.zero_comp, B.comp_zero, B.comp_zero]
    simp_rw [dinner]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]; simp
  map_starHom {xs ys} f := by
    let xs' : List A.Obj := xs; let ys' : List A.Obj := ys; let f' : AdditiveHullHom A xs' ys' := f
    change liftAdditiveHullMap F sumObj inHom (AdditiveHullHom.starHom A f') =
      B.starHom (liftAdditiveHullMap F sumObj inHom f')
    simp only [liftAdditiveHullMap, AdditiveHullHom.starHom_entry, F.map_starHom,
      CStarCategory.starHom_sum, B.starHom_comp, B.starHom_involutive, B.comp_assoc]
    exact Finset.sum_comm

/-- Canonical unitary isomorphism `F.obj x ≅ sumObj [x]` comparing `F` with `F.liftAdditiveHull`
composed with `A.toAdditiveHull`. -/
noncomputable def liftAdditiveHullUnitaryIso (h_iso : ∀ xs i, B.IsIsometry (inHom xs i))
    (h_id : ∀ xs, (∑ i, B.comp (inHom xs i) (B.starHom (inHom xs i))) = B.idObj (sumObj xs))
    (x : A.Obj) : B.UnitaryIso (F.obj x) (sumObj [x]) where
  hom := inHom [x] 0
  starHom_comp_hom := (B.isIsometry_iff _).mp (h_iso [x] 0)
  hom_comp_starHom := by
    have h := h_id [x]
    rwa [show (Finset.univ : Finset (Fin ([x] : List A.Obj).length)) = {0} from by
      ext m; simp [Fin.eq_zero m], Finset.sum_singleton] at h
@[simp, grind =] lemma liftAdditiveHullUnitaryIso_hom {h_iso : ∀ xs i, B.IsIsometry (inHom xs i)}
    {h_id : ∀ xs, (∑ i, B.comp (inHom xs i) (B.starHom (inHom xs i))) = B.idObj (sumObj xs)}
    (x : A.Obj) : (F.liftAdditiveHullUnitaryIso sumObj inHom h_iso h_id x).hom = inHom [x] 0 := rfl

section FixedSumLemmas
variable {h_iso : ∀ xs i, B.IsIsometry (inHom xs i)}
  {h_orth : ∀ xs ⦃i j⦄, i ≠ j → B.comp (B.starHom (inHom xs j)) (inHom xs i) = 0}

@[simp, grind =] lemma liftAdditiveHull_obj (xs : List A.Obj) :
    (F.liftAdditiveHull sumObj inHom h_iso h_orth).obj xs = sumObj xs := rfl
lemma liftAdditiveHull_map {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) :
    ((F.liftAdditiveHull sumObj inHom h_iso h_orth).map f : B.Hom (sumObj xs) (sumObj ys)) =
      ∑ j : Fin ys.length, ∑ i : Fin xs.length,
        B.comp (inHom ys j) (B.comp (F.map (f.entry j i)) (B.starHom (inHom xs i))) := rfl

/-- When `A` is unital, `F` is unital, and `inHom` satisfies the direct-sum partition of unity,
`F.liftAdditiveHull` is a unital $C^*$-functor. -/
theorem liftAdditiveHull_isUnitalFunctor [A.HasIdentities] (hF : F.IsUnitalFunctor)
    (h_id : ∀ xs, (∑ i, B.comp (inHom xs i) (B.starHom (inHom xs i))) = B.idObj (sumObj xs)) :
    (F.liftAdditiveHull sumObj inHom h_iso h_orth).IsUnitalFunctor := fun xs ↦ by
  let xs' : List A.Obj := xs
  have hj : ∀ j : Fin xs'.length,
      (∑ i : Fin xs'.length, B.comp (inHom xs' j)
        (B.comp (F.map ((AdditiveHullHom.idHom xs').entry j i)) (B.starHom (inHom xs' i)))) =
        B.comp (inHom xs' j) (B.starHom (inHom xs' j)) := fun j ↦ by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij ↦ by
      rw [idHom_entry_of_ne xs' hij, F.map_zero, B.zero_comp, B.comp_zero]]
    rw [idHom_entry_self, hF (xs'.get j), B.idObj_comp]
  change liftAdditiveHullMap F sumObj inHom (AdditiveHullHom.idHom xs') = B.idObj (sumObj xs')
  dsimp only [liftAdditiveHullMap]; simp_rw [hj]; exact h_id xs'

/-- Naturality of `liftAdditiveHullUnitaryIso`: `(liftAdditiveHull.comp A.toAdditiveHull)` agrees
with `F` up to conjugation by `inHom [x] 0`. -/
theorem liftAdditiveHull_comp_toAdditiveHull_naturality {x y : A.Obj} (a : A.Hom x y) :
    B.comp (((F.liftAdditiveHull sumObj inHom h_iso h_orth).map (A.toAdditiveHull.map a) :
        B.Hom (sumObj [x]) (sumObj [y]))) (inHom [x] 0) = B.comp (inHom [y] 0) (F.map a) := by
  let Ma : AdditiveHullHom A [x] [y] := A.toAdditiveHull.map a
  let ix : B.Hom (F.obj x) (sumObj [x]) := inHom [x] 0
  let iy : B.Hom (F.obj y) (sumObj [y]) := inHom [y] 0
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := by ext m; simp [Fin.eq_zero m]
  have hlhs : liftAdditiveHullMap F sumObj inHom (xs := [x]) (ys := [y]) Ma =
      B.comp iy (B.comp (F.map a) (B.starHom ix)) := by
    dsimp only [liftAdditiveHullMap]
    rw [show (Finset.univ : Finset (Fin ([y] : List A.Obj).length)) = {0} from hu,
      Finset.sum_singleton, Finset.sum_singleton]; rfl
  have hiso_x : B.comp (B.starHom ix) ix = B.idObj (F.obj x) :=
    (B.isIsometry_iff (inHom [x] 0)).mp (h_iso [x] 0)
  change B.comp (x := F.obj x) (y := sumObj [x]) (z := sumObj [y])
      (liftAdditiveHullMap F sumObj inHom (xs := [x]) (ys := [y]) Ma) ix =
    B.comp (x := F.obj x) (y := F.obj y) (z := sumObj [y]) iy (F.map a)
  rw [hlhs, B.comp_assoc, B.comp_assoc (F.map a), hiso_x, B.comp_idObj]

/-- Uniqueness of `F.liftAdditiveHull` for a fixed direct-sum system `(sumObj, inHom)`. -/
theorem liftAdditiveHull_unique
    (h_id : ∀ xs, (∑ i, B.comp (inHom xs i) (B.starHom (inHom xs i))) = B.idObj (sumObj xs))
    (G : CStarFunctor A.additiveHull B) (hG_obj : G.obj = sumObj)
    (hG_entry : ∀ {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys)
      (j : Fin ys.length) (i : Fin xs.length),
      B.comp (B.starHom (inHom ys j))
        (B.comp (AdditiveHullHom.castHom (hG_obj ▸ rfl) (hG_obj ▸ rfl) (G.map f)) (inHom xs i)) =
        F.map (f.entry j i)) :
    G = F.liftAdditiveHull sumObj inHom h_iso h_orth := by
  cases G with | mk gobj gmap gadd gsmul gcomp gstar =>
  dsimp at hG_obj; subst hG_obj
  have hmap_eq : (@gmap : ∀ {xs ys : A.additiveHull.Obj},
      A.additiveHull.Hom xs ys → B.Hom (gobj xs) (gobj ys)) =
      fun {xs ys} f ↦ liftAdditiveHullMap F gobj inHom (xs := xs) (ys := ys) f := by
    funext xs ys f
    let xs' : List A.Obj := xs; let ys' : List A.Obj := ys; let f' : AdditiveHullHom A xs' ys' := f
    change gmap f' = liftAdditiveHullMap F gobj inHom f'; dsimp only [liftAdditiveHullMap]
    calc gmap f' = B.comp (B.idObj (gobj ys')) (B.comp (gmap f') (B.idObj (gobj xs'))) := by simp
      _ = B.comp (∑ j : Fin ys'.length, B.comp (inHom ys' j) (B.starHom (inHom ys' j)))
            (B.comp (gmap f')
              (∑ i : Fin xs'.length, B.comp (inHom xs' i) (B.starHom (inHom xs' i)))) := by
            rw [← h_id ys', ← h_id xs']
      _ = ∑ j : Fin ys'.length, ∑ i : Fin xs'.length,
            B.comp (inHom ys' j) (B.comp (F.map (f'.entry j i)) (B.starHom (inHom xs' i))) := by
            rw [CStarCategory.sum_comp]; apply Finset.sum_congr rfl; intro j _
            rw [CStarCategory.comp_sum, CStarCategory.comp_sum]
            apply Finset.sum_congr rfl; intro i _
            have hent := hG_entry f' j i; simp only [AdditiveHullHom.castHom_rfl] at hent
            rw [← hent]; simp only [B.comp_assoc]
  exact CStarFunctor.ext rfl (heq_of_eq hmap_eq)
end FixedSumLemmas
end FixedSum

section ChangeSum
variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}} [B.HasIdentities]
  (F : CStarFunctor A B) (sumObj₁ : List A.Obj → B.Obj)
  (inHom₁ : ∀ (xs : List A.Obj) (i : Fin xs.length), B.Hom (F.obj (xs.get i)) (sumObj₁ xs))
  (sumObj₂ : List A.Obj → B.Obj)
  (inHom₂ : ∀ (xs : List A.Obj) (i : Fin xs.length), B.Hom (F.obj (xs.get i)) (sumObj₂ xs))

/-- Canonical natural unitary isomorphism `sumObj₁ xs ≅ sumObj₂ xs` comparing the additive-hull
extensions of `F` defined using any two direct-sum systems `(sumObj₁, inHom₁)` and
`(sumObj₂, inHom₂)`. -/
noncomputable def liftAdditiveHullChangeSumIso (h_iso₁ : ∀ xs i, B.IsIsometry (inHom₁ xs i))
    (h_id₁ : ∀ xs, (∑ i, B.comp (inHom₁ xs i) (B.starHom (inHom₁ xs i))) = B.idObj (sumObj₁ xs))
    (h_iso₂ : ∀ xs i, B.IsIsometry (inHom₂ xs i))
    (h_id₂ : ∀ xs, (∑ i, B.comp (inHom₂ xs i) (B.starHom (inHom₂ xs i))) = B.idObj (sumObj₂ xs))
    (xs : List A.Obj) : B.UnitaryIso (sumObj₁ xs) (sumObj₂ xs) :=
  B.directSumUnitaryIso (h_iso₁ xs) (h_id₁ xs) (h_iso₂ xs) (h_id₂ xs)

section ChangeSumLemmas
variable {h_iso₁ : ∀ xs i, B.IsIsometry (inHom₁ xs i)}
  {h_id₁ : ∀ xs, (∑ i, B.comp (inHom₁ xs i) (B.starHom (inHom₁ xs i))) = B.idObj (sumObj₁ xs)}
  {h_iso₂ : ∀ xs i, B.IsIsometry (inHom₂ xs i)}
  {h_id₂ : ∀ xs, (∑ i, B.comp (inHom₂ xs i) (B.starHom (inHom₂ xs i))) = B.idObj (sumObj₂ xs)}

@[simp, grind =] lemma liftAdditiveHullChangeSumIso_hom (xs : List A.Obj) :
    (F.liftAdditiveHullChangeSumIso sumObj₁ inHom₁ sumObj₂ inHom₂ h_iso₁ h_id₁ h_iso₂ h_id₂
      xs).hom = ∑ i : Fin xs.length, B.comp (inHom₂ xs i) (B.starHom (inHom₁ xs i)) := rfl
lemma liftAdditiveHullChangeSumIso_comp_inHom (xs : List A.Obj) (i : Fin xs.length) :
    B.comp (F.liftAdditiveHullChangeSumIso sumObj₁ inHom₁ sumObj₂ inHom₂ h_iso₁ h_id₁ h_iso₂ h_id₂
      xs).hom (inHom₁ xs i) = inHom₂ xs i :=
  B.directSumUnitaryIso_comp_inHom (h_iso₁ xs) (h_id₁ xs) i

/-- Uniqueness up to natural unitary isomorphism across direct-sum systems:
`liftAdditiveHullChangeSumIso` intertwines `F.liftAdditiveHull sumObj₁ inHom₁` and
`F.liftAdditiveHull sumObj₂ inHom₂` on every morphism `f` of `A.additiveHull`. -/
theorem liftAdditiveHull_changeSum_naturality
    {h_orth₁ : ∀ xs ⦃i j⦄, i ≠ j → B.comp (B.starHom (inHom₁ xs j)) (inHom₁ xs i) = 0}
    {h_orth₂ : ∀ xs ⦃i j⦄, i ≠ j → B.comp (B.starHom (inHom₂ xs j)) (inHom₂ xs i) = 0}
    {xs ys : List A.Obj} (f : AdditiveHullHom A xs ys) :
    B.comp (F.liftAdditiveHullChangeSumIso sumObj₁ inHom₁ sumObj₂ inHom₂ h_iso₁ h_id₁ h_iso₂ h_id₂
        ys).hom ((F.liftAdditiveHull sumObj₁ inHom₁ h_iso₁ h_orth₁).map f) =
      B.comp ((F.liftAdditiveHull sumObj₂ inHom₂ h_iso₂ h_orth₂).map f)
        (F.liftAdditiveHullChangeSumIso sumObj₁ inHom₁ sumObj₂ inHom₂ h_iso₁ h_id₁ h_iso₂ h_id₂
          xs).hom := by
  let u := F.liftAdditiveHullChangeSumIso sumObj₁ inHom₁ sumObj₂ inHom₂ h_iso₁ h_id₁ h_iso₂ h_id₂
  have h_star_u : ∀ i : Fin xs.length,
      B.comp (B.starHom (inHom₂ xs i)) (u xs).hom = B.starHom (inHom₁ xs i) := fun i ↦ by
    have hsymm : B.comp (B.starHom (u xs).hom) (inHom₂ xs i) = inHom₁ xs i := by
      rw [show B.starHom (u xs).hom = (F.liftAdditiveHullChangeSumIso sumObj₂ inHom₂ sumObj₁ inHom₁
        h_iso₂ h_id₂ h_iso₁ h_id₁ xs).hom from by simp [u, CStarCategory.starHom_sum]]
      exact F.liftAdditiveHullChangeSumIso_comp_inHom sumObj₂ inHom₂ sumObj₁ inHom₁ xs i
    simpa using congrArg B.starHom hsymm
  change B.comp (x := sumObj₁ xs) (y := sumObj₁ ys) (z := sumObj₂ ys) (u ys).hom
      (liftAdditiveHullMap F sumObj₁ inHom₁ f) =
    B.comp (x := sumObj₁ xs) (y := sumObj₂ xs) (z := sumObj₂ ys)
      (liftAdditiveHullMap F sumObj₂ inHom₂ f) (u xs).hom
  dsimp only [liftAdditiveHullMap]
  rw [CStarCategory.comp_sum, CStarCategory.sum_comp]; apply Finset.sum_congr rfl; intro j _
  rw [CStarCategory.comp_sum, CStarCategory.sum_comp]; apply Finset.sum_congr rfl; intro i _
  rw [← B.comp_assoc (u ys).hom,
    F.liftAdditiveHullChangeSumIso_comp_inHom sumObj₁ inHom₁ sumObj₂ inHom₂ ys j,
    B.comp_assoc (inHom₂ ys j), B.comp_assoc (F.map (f.entry j i)), h_star_u i]

/-- Uniqueness of the comparison unitary isomorphism: `liftAdditiveHullChangeSumIso` is the unique
morphism `sumObj₁ xs → sumObj₂ xs` intertwining `inHom₁ xs` and `inHom₂ xs`. -/
theorem liftAdditiveHull_changeSum_unique {xs : List A.Obj} {v : B.Hom (sumObj₁ xs) (sumObj₂ xs)}
    (hv : ∀ i : Fin xs.length, B.comp v (inHom₁ xs i) = inHom₂ xs i) :
    v = (F.liftAdditiveHullChangeSumIso sumObj₁ inHom₁ sumObj₂ inHom₂ h_iso₁ h_id₁ h_iso₂ h_id₂
      xs).hom :=
  B.eq_directSumUnitaryIso_hom (h_id₁ xs) (h_iso₂ := h_iso₂ xs) (h_id₂ := h_id₂ xs) hv
end ChangeSumLemmas
end ChangeSum
end LiftAdditiveHull
end CStarFunctor

/-! ### Non-vacuity witnesses -/

namespace CStarCategory
section Witnesses
open scoped ZeroAtInfty

/-- Positive `[Nontrivial]` non-vacuity witness: in `(ofCStarAlgebra ℂ).additiveHull`, `[u, u]` has
a nontrivial `2 × 2` endomorphism algebra and is the $*$-direct sum of its singletons. -/
theorem isDirectSum_inSingleton_complex_witness :
    let C := ofCStarAlgebra.{0, 0} ℂ
    let xs : List C.Obj := [PUnit.unit, PUnit.unit]
    Nontrivial (C.additiveHull.Hom xs xs) ∧
      C.additiveHull.IsDirectSum (xs.map (fun x ↦ [x])) xs (AdditiveHull.inSingletonMap xs) := by
  let C := ofCStarAlgebra.{0, 0} ℂ; let xs : List C.Obj := [PUnit.unit, PUnit.unit]
  refine ⟨⟨⟨AdditiveHullHom.idHom xs, (0 : AdditiveHullHom C xs xs), fun h ↦ ?_⟩⟩,
    AdditiveHull.isDirectSum_inSingleton xs⟩
  have h00 := congrArg (fun M : AdditiveHullHom C xs xs ↦ M.entry 0 0) h
  rw [idHom_entry_self, AdditiveHullHom.zero_entry] at h00
  exact one_ne_zero (show (1 : ℂ) = 0 from h00)

/-- Negative `[Nontrivial]` non-vacuity witness: on the same nontrivial `2 × 2` endomorphism
carrier in `(ofCStarAlgebra ℂ).additiveHull`, the zero family fails `IsDirectSum`. -/
theorem not_isDirectSum_zero_complex_witness :
    let C := ofCStarAlgebra.{0, 0} ℂ
    let xs : List C.Obj := [PUnit.unit, PUnit.unit]
    Nontrivial (C.additiveHull.Hom xs xs) ∧
      ¬ C.additiveHull.IsDirectSum (xs.map (fun x ↦ [x])) xs
        (fun i ↦ (0 : AdditiveHullHom C ((xs.map (fun x ↦ [x])).get i) xs)) := by
  refine ⟨isDirectSum_inSingleton_complex_witness.1, fun h ↦ ?_⟩
  let C := ofCStarAlgebra.{0, 0} ℂ; let xs : List C.Obj := [PUnit.unit, PUnit.unit]
  have h2 := h.2
  change (∑ i : Fin (xs.map (fun x ↦ [x])).length, AdditiveHullHom.comp C
    (0 : AdditiveHullHom C ((xs.map (fun x ↦ [x])).get i) xs)
    (AdditiveHullHom.starHom C 0)) = AdditiveHullHom.idHom xs at h2
  have h00 := congrArg (fun M : AdditiveHullHom C xs xs ↦ M.entry 0 0) h2
  rw [AdditiveHullHom.sum_entry, idHom_entry_self, Finset.sum_eq_zero fun _ _ ↦ by
    rw [AdditiveHullHom.comp_entry]; exact Finset.sum_eq_zero fun _ _ ↦
      by rw [AdditiveHullHom.zero_entry, C.zero_comp]] at h00
  exact zero_ne_one (show (0 : ℂ) = 1 from h00)

/-- Non-unital `[Nontrivial]` non-vacuity witness: `(ofCStarAlgebra C₀(ℕ, ℂ)).additiveHull` has
nontrivial `2 × 2` matrix morphism spaces while failing `IsUnital`. -/
theorem not_isUnital_additiveHull_zeroAtInfty_nat :
    let A₀ := ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)
    let xs : List A₀.Obj := [PUnit.unit, PUnit.unit]
    Nontrivial (A₀.additiveHull.Hom xs xs) ∧ ¬ A₀.additiveHull.IsUnital := by
  let A₀ := ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ); let xs : List A₀.Obj := [PUnit.unit, PUnit.unit]
  obtain ⟨⟨a, b, hab⟩⟩ := not_isUnital_ofCStarAlgebra_zeroAtInfty_nat.1
  refine ⟨⟨⟨⟨fun _ _ ↦ a⟩, ⟨fun _ _ ↦ b⟩, fun h ↦ hab ?_⟩⟩,
    mt (additiveHull_isUnital_iff A₀).mp not_isUnital_ofCStarAlgebra_zeroAtInfty_nat.2⟩
  exact congrArg (fun M : AdditiveHullHom A₀ xs xs ↦ M.entry 0 0) h
end Witnesses
end CStarCategory
