module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.Hom.PowersetCard
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Euclidean Dolbeault `(0, q)`-Forms, `∂̄`-Calculus, and Additive Compound Levi Curvature

Euclidean Dolbeault `(0, q)`-form calculus, uniform supremum and suboptimal Hölder `∂̄`-estimate
predicates, complex Hessian (`Complex.leviMatrix`), and `q`-th additive compound Levi curvature
machinery on `EuclideanSpace ℂ (Fin n)` built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers.

## Main declarations

* **Multi-indices & `∂̄`-calculus**: `Complex.emptyOrderEmb`, `Complex.singleOrderEmb`,
  `Complex.pairOrderEmb`, `Complex.removeOrderEmb`, `Complex.DolbeaultForm`, `Complex.dbarCoord`,
  `Complex.dbar0`, `Complex.dbar`, `Complex.dbar_dbar_eqOn_zero`, `Complex.dbar_dbar0_eqOn_zero`.
* **Norms, closed forms, solutions, and estimates**: `Complex.scalarSupNormOn`,
  `Complex.dolbeaultPointwiseNorm`, `Complex.dolbeaultSupNormOn`,
  `Complex.IsClosedDolbeaultFormOn`, `Complex.IsClosedDolbeaultFormOnClosure`,
  `Complex.IsDbar0SolutionOn`, `Complex.IsDbarSolutionOn`, `Complex.HasSupNormDbarEstimate`,
  `Complex.HasSuboptimalHolderDbarEstimate`,
  `Complex.hasSupNormDbarEstimate_of_hasSuboptimalHolderDbarEstimate`, `Complex.conjShearOneForm`,
  `Complex.not_isClosedDolbeaultFormOn_conjShearOneForm`,
  `Complex.not_exists_isDbar0SolutionOn_conjShearOneForm`.
* **Complex Hessian, compound curvature, and Loewner comparison**: `Complex.leviMatrix`,
  `Complex.isHermitian_leviMatrix`, `Complex.leviMatrix_add`, `Complex.leviMatrix_norm_sq`,
  `Complex.leviMatrix_const`, `Complex.posSemidef_leviMatrix_of_isPlurisubharmonicOn`,
  `Complex.additiveCompound`, `Complex.compoundCurvatureMatrix`,
  `Complex.isHermitian_compoundCurvatureMatrix`, `Complex.compoundCurvatureMatrix_add`,
  `Complex.posSemidef_compoundCurvatureMatrix_of_posSemidef`,
  `Complex.posDef_compoundCurvatureMatrix_of_posDef`, `Complex.IsCompoundPosDef`,
  `Complex.weightedCurvatureQuad`, `Complex.weightedL2Density`,
  `Complex.weightedCurvatureQuad_nonneg`, `Complex.weightedCurvatureQuad_add_psh_le`,
  `Complex.weightedCurvatureQuad_add_sum_psh_le`, `Complex.isCompoundPosDef_norm_sq_sub_one`,
  `Complex.not_isCompoundPosDef_zero`.
-/

@[expose] public section

open ComplexConjugate Filter Finset MeasureTheory Metric Set TauCeti
open scoped ComplexOrder ContDiff Matrix MatrixOrder Topology

namespace OrderEmbedding

/-- Computable decidable equality on strictly increasing multi-indices `Fin q ↪o Fin n`. -/
instance instDecidableEqFin (q n : ℕ) : DecidableEq (Fin q ↪o Fin n) :=
  fun f g ↦ decidable_of_iff (∀ i : Fin q, f i = g i)
    ⟨fun h ↦ DFunLike.ext f g h, fun h _ ↦ h ▸ rfl⟩

end OrderEmbedding

namespace Complex

/-! ### Multi-Index Order Embeddings `Fin q ↪o Fin n` -/

section OrderEmbeddings

/-- The unique order embedding `Fin 0 ↪o Fin n`. -/
def emptyOrderEmb (n : ℕ) : Fin 0 ↪o Fin n :=
  OrderEmbedding.ofStrictMono Fin.elim0 fun a ↦ Fin.elim0 a

/-- Explicit unfolding of `Complex.emptyOrderEmb`. -/
theorem emptyOrderEmb_def (n : ℕ) :
    emptyOrderEmb n = OrderEmbedding.ofStrictMono Fin.elim0 fun a ↦ Fin.elim0 a := rfl

/-- The singleton order embedding `Fin 1 ↪o Fin n` picking out coordinate `j`. -/
def singleOrderEmb {n : ℕ} (j : Fin n) : Fin 1 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun _ ↦ j) fun a b hab ↦ absurd hab (by omega)

/-- Explicit unfolding of `Complex.singleOrderEmb`. -/
theorem singleOrderEmb_def {n : ℕ} (j : Fin n) :
    singleOrderEmb j =
      OrderEmbedding.ofStrictMono (fun _ ↦ j) fun a b hab ↦ absurd hab (by omega) := rfl

/-- Evaluation of `Complex.singleOrderEmb j` at any `a : Fin 1`. -/
@[simp, grind =]
theorem singleOrderEmb_apply {n : ℕ} (j : Fin n) (a : Fin 1) : singleOrderEmb j a = j := rfl

/-- Every order embedding `I : Fin 1 ↪o Fin n` equals `Complex.singleOrderEmb (I 0)`. -/
@[simp, grind =]
theorem singleOrderEmb_apply_zero {n : ℕ} (I : Fin 1 ↪o Fin n) : singleOrderEmb (I 0) = I := by
  ext a; obtain rfl : a = 0 := Subsingleton.elim a 0; rfl

/-- `Complex.singleOrderEmb` is injective on `Fin n`. -/
theorem singleOrderEmb_injective (n : ℕ) : Function.Injective (singleOrderEmb (n := n)) :=
  fun _ _ h ↦ by simpa using DFunLike.congr_fun h 0

/-- The strictly increasing pair embedding `Fin 2 ↪o Fin n` sending `0 ↦ i` and `1 ↦ j`. -/
def pairOrderEmb {n : ℕ} {i j : Fin n} (hij : i < j) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun r ↦ if r = 0 then i else j) fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all

/-- Explicit unfolding of `Complex.pairOrderEmb`. -/
theorem pairOrderEmb_def {n : ℕ} {i j : Fin n} (hij : i < j) :
    pairOrderEmb hij = OrderEmbedding.ofStrictMono (fun r ↦ if r = 0 then i else j)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all) := rfl

/-- Evaluation of `Complex.pairOrderEmb` at `0`. -/
@[simp, grind =]
theorem pairOrderEmb_zero {n : ℕ} {i j : Fin n} (hij : i < j) : pairOrderEmb hij 0 = i := rfl

/-- Evaluation of `Complex.pairOrderEmb` at `1`. -/
@[simp, grind =]
theorem pairOrderEmb_one {n : ℕ} {i j : Fin n} (hij : i < j) : pairOrderEmb hij 1 = j := rfl

/-- Removing the `r`-th entry of `I : Fin (q + 1) ↪o Fin n` via `Fin.succAboveOrderEmb r`. -/
def removeOrderEmb {n q : ℕ} (I : Fin (q + 1) ↪o Fin n) (r : Fin (q + 1)) : Fin q ↪o Fin n :=
  (Fin.succAboveOrderEmb r).trans I

/-- Explicit unfolding of `Complex.removeOrderEmb`. -/
theorem removeOrderEmb_def {n q : ℕ} (I : Fin (q + 1) ↪o Fin n) (r : Fin (q + 1)) :
    removeOrderEmb I r = (Fin.succAboveOrderEmb r).trans I := rfl

/-- Entrywise evaluation of `Complex.removeOrderEmb`. -/
@[simp, grind =]
theorem removeOrderEmb_apply {n q : ℕ} (I : Fin (q + 1) ↪o Fin n) (r : Fin (q + 1)) (k : Fin q) :
    removeOrderEmb I r k = I (r.succAbove k) := rfl

/-- Removing index `0` from `pairOrderEmb hij` leaves `singleOrderEmb j`. -/
@[simp, grind =]
theorem removeOrderEmb_pairOrderEmb_zero {n : ℕ} {i j : Fin n} (hij : i < j) :
    removeOrderEmb (pairOrderEmb hij) 0 = singleOrderEmb j := by
  ext a; obtain rfl : a = 0 := Subsingleton.elim a 0; rfl

/-- Removing index `1` from `pairOrderEmb hij` leaves `singleOrderEmb i`. -/
@[simp, grind =]
theorem removeOrderEmb_pairOrderEmb_one {n : ℕ} {i j : Fin n} (hij : i < j) :
    removeOrderEmb (pairOrderEmb hij) 1 = singleOrderEmb i := by
  ext a; obtain rfl : a = 0 := Subsingleton.elim a 0; rfl

/-- Commutation of deleting two positions from a `(q + 2)`-tuple when `i ≤ j`. -/
theorem removeOrderEmb_removeOrderEmb_of_le {n q : ℕ} (K : Fin (q + 2) ↪o Fin n)
    {i j : Fin (q + 1)} (hij : i ≤ j) :
    removeOrderEmb (removeOrderEmb K j.succ) i =
      removeOrderEmb (removeOrderEmb K i.castSucc) j := by
  ext k; simp only [removeOrderEmb_apply]; congr 1; apply Fin.ext
  have hle : i.val ≤ j.val := hij
  simp only [Fin.succAbove]; split_ifs <;> simp_all [Fin.lt_def] <;> omega

/-- Two strictly increasing `(q + 1)`-tuples with equal removed `q`-tuple and deleted value agree,
along with the deletion position. -/
theorem eq_of_removeOrderEmb_eq_of_apply_eq {n q : ℕ} {I₁ I₂ : Fin (q + 1) ↪o Fin n}
    {r₁ r₂ : Fin (q + 1)} (hrem : removeOrderEmb I₁ r₁ = removeOrderEmb I₂ r₂)
    (hval : I₁ r₁ = I₂ r₂) : I₁ = I₂ ∧ r₁ = r₂ := by
  have hrange : Set.range I₁ = Set.range I₂ := by
    ext x; simp only [Set.mem_range]
    constructor <;> rintro ⟨k, rfl⟩
    · by_cases hk : k = r₁
      · exact ⟨r₂, hk ▸ hval.symm⟩
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
        exact ⟨r₂.succAbove m, by
          simpa [removeOrderEmb_apply] using (DFunLike.congr_fun hrem m).symm⟩
    · by_cases hk : k = r₂
      · exact ⟨r₁, hk ▸ hval⟩
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
        exact ⟨r₁.succAbove m, by simpa [removeOrderEmb_apply] using DFunLike.congr_fun hrem m⟩
  have hI : I₁ = I₂ := Set.powersetCard.ofFinEmbEquiv.injective <| Subtype.ext <| by
    ext x; change x ∈ Set.powersetCard.ofFinEmbEquiv I₁ ↔ x ∈ Set.powersetCard.ofFinEmbEquiv I₂
    simp only [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range, hrange]
  subst hI; exact ⟨rfl, I₁.injective hval⟩

/-- Removing distinct positions from the same `(q + 1)`-tuple never yields the same `q`-tuple. -/
theorem removeOrderEmb_eq_iff_eq {n q : ℕ} (I : Fin (q + 1) ↪o Fin n) (r s : Fin (q + 1)) :
    removeOrderEmb I r = removeOrderEmb I s ↔ r = s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  have hlt_ne : ∀ {a b : Fin (q + 1)}, a < b → removeOrderEmb I a ≠ removeOrderEmb I b := by
    intro a b hab heq
    let k : Fin q := ⟨a.val, by omega⟩
    have hstep : (a.succAbove k).val = (b.succAbove k).val :=
      congrArg Fin.val (I.injective (DFunLike.congr_fun heq k))
    have h1 : (a.succAbove k).val = a.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc a k (Fin.le_def.mpr le_rfl)]; rfl
    have h2 : (b.succAbove k).val = a.val := by
      rw [Fin.succAbove_of_castSucc_lt b k (Fin.lt_def.mpr hab)]; rfl
    omega
  exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ hlt_ne hlt h) (fun hgt ↦ hlt_ne hgt h.symm)

end OrderEmbeddings

/-! ### Euclidean Dolbeault `(0, q)`-Forms and the `∂̄`-Operator -/

section DolbeaultForms

/-- A Euclidean Dolbeault `(0, q)`-form on `ℂ^n` represented by its ordered multi-index
coefficient family `(Fin q ↪o Fin n) → EuclideanSpace ℂ (Fin n) → ℂ`. -/
abbrev DolbeaultForm (n q : ℕ) := (Fin q ↪o Fin n) → EuclideanSpace ℂ (Fin n) → ℂ

variable {n q : ℕ}

/-- Coordinate conjugate Wirtinger derivative `∂f / ∂(conj z_j)` on `EuclideanSpace ℂ (Fin n)`,
defined canonically via `TauCeti.conjWirtingerDeriv`. -/
noncomputable def dbarCoord (f : EuclideanSpace ℂ (Fin n) → ℂ) (j : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  TauCeti.conjWirtingerDeriv f z (EuclideanSpace.single j 1)

/-- Explicit unfolding of `Complex.dbarCoord`. -/
theorem dbarCoord_def (f : EuclideanSpace ℂ (Fin n) → ℂ) (j : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    dbarCoord f j z = TauCeti.conjWirtingerDeriv f z (EuclideanSpace.single j 1) := rfl

/-- The coordinate conjugate Wirtinger derivative of a constant function vanishes. -/
@[simp]
theorem dbarCoord_const (c : ℂ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    dbarCoord (fun _ ↦ c) j z = 0 := by simp [dbarCoord_def]

/-- The coordinate conjugate Wirtinger derivative of the zero function vanishes. -/
@[simp, grind =]
theorem dbarCoord_zero (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    dbarCoord (0 : EuclideanSpace ℂ (Fin n) → ℂ) j z = 0 := dbarCoord_const 0 j z

/-- Additivity of `Complex.dbarCoord` for real-differentiable functions at `z`. -/
theorem dbarCoord_add {f g : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dbarCoord (f + g) j z = dbarCoord f j z + dbarCoord g j z := by
  simp [dbarCoord_def, TauCeti.conjWirtingerDeriv_add hf hg]

/-- Complex scalar homogeneity of `Complex.dbarCoord`. -/
theorem dbarCoord_const_smul (c : ℂ) (f : EuclideanSpace ℂ (Fin n) → ℂ) (j : Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    dbarCoord (c • f) j z = c * dbarCoord f j z := by
  simp [dbarCoord_def, TauCeti.conjWirtingerDeriv_const_smul]

/-- Symmetry of second coordinate conjugate Wirtinger derivatives for `C²` functions. -/
theorem dbarCoord_comm {f : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hf : ContDiffAt ℝ 2 f z) (i j : Fin n) :
    dbarCoord (dbarCoord f i) j z = dbarCoord (dbarCoord f j) i z :=
  TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm hf
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Conjugate coordinate derivative `∂(conj z_k) / ∂(conj z_j) = δ_{j k}`. -/
theorem dbarCoord_conj_coord (k j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    dbarCoord (fun w : EuclideanSpace ℂ (Fin n) ↦ conj (w.ofLp k)) j z =
      if j = k then 1 else 0 := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((EuclideanSpace.proj k).restrictScalars ℝ)
  have hI : I • (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ (Fin n)) =
      EuclideanSpace.single j I := by ext m; simp [PiLp.single_apply]
  rw [dbarCoord_def, show (fun w : EuclideanSpace ℂ (Fin n) ↦ conj (w.ofLp k)) = L from rfl,
    TauCeti.conjWirtingerDeriv_apply, L.fderiv, hI]
  by_cases hjk : j = k
  · subst hjk; simp [L]; norm_num
  · simp [L, Ne.symm hjk, hjk]

/-- The scalar `∂̄_0` operator mapping `u : ℂ^n → ℂ` to the `(0, 1)`-form
`I ↦ z ↦ ∂u/∂(conj z_{I 0})`. -/
noncomputable def dbar0 (u : EuclideanSpace ℂ (Fin n) → ℂ) : DolbeaultForm n 1 :=
  fun I z ↦ dbarCoord u (I 0) z

/-- Explicit unfolding of `Complex.dbar0`. -/
theorem dbar0_def (u : EuclideanSpace ℂ (Fin n) → ℂ) :
    dbar0 u = fun I z ↦ dbarCoord u (I 0) z := rfl

/-- Evaluation of `Complex.dbar0` at a singleton multi-index `I` and point `z`. -/
@[simp, grind =]
theorem dbar0_apply (u : EuclideanSpace ℂ (Fin n) → ℂ) (I : Fin 1 ↪o Fin n)
    (z : EuclideanSpace ℂ (Fin n)) : dbar0 u I z = dbarCoord u (I 0) z := rfl

/-- `Complex.dbar0` maps the zero function to the zero `(0, 1)`-form. -/
@[simp, grind =]
theorem dbar0_zero : dbar0 (0 : EuclideanSpace ℂ (Fin n) → ℂ) = 0 := by ext I z; simp

/-- Pointwise additivity of `Complex.dbar0` for real-differentiable scalar functions at `z`. -/
theorem dbar0_add {u v : EuclideanSpace ℂ (Fin n) → ℂ} {z : EuclideanSpace ℂ (Fin n)}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (I : Fin 1 ↪o Fin n) :
    dbar0 (u + v) I z = dbar0 u I z + dbar0 v I z := dbarCoord_add hu hv (I 0)

/-- Complex scalar homogeneity of `Complex.dbar0`. -/
theorem dbar0_const_smul (c : ℂ) (u : EuclideanSpace ℂ (Fin n) → ℂ) (I : Fin 1 ↪o Fin n)
    (z : EuclideanSpace ℂ (Fin n)) : dbar0 (c • u) I z = c * dbar0 u I z :=
  dbarCoord_const_smul c u (I 0) z

/-- The exterior `∂̄`-operator mapping a `(0, q)`-form `f` to a `(0, q + 1)`-form via the
alternating sum `∑ r, (-1)^r * ∂(f (removeOrderEmb I r))/∂(conj z_{I r})`. -/
noncomputable def dbar (f : DolbeaultForm n q) : DolbeaultForm n (q + 1) :=
  fun I z ↦ ∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) * dbarCoord (f (removeOrderEmb I r)) (I r) z

/-- Explicit unfolding of `Complex.dbar`. -/
theorem dbar_def (f : DolbeaultForm n q) :
    dbar f = fun I z ↦
      ∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) * dbarCoord (f (removeOrderEmb I r)) (I r) z := rfl

/-- Evaluation of `Complex.dbar` at a `(q + 1)`-multi-index `I` and point `z`. -/
@[simp, grind =]
theorem dbar_apply (f : DolbeaultForm n q) (I : Fin (q + 1) ↪o Fin n)
    (z : EuclideanSpace ℂ (Fin n)) :
    dbar f I z =
      ∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) * dbarCoord (f (removeOrderEmb I r)) (I r) z := rfl

/-- `Complex.dbar` maps the zero `(0, q)`-form to the zero `(0, q + 1)`-form. -/
@[simp, grind =]
theorem dbar_zero : dbar (0 : DolbeaultForm n q) = 0 := by ext I z; simp [dbar_apply]

/-- Locality of `Complex.dbar`: forms whose coefficients agree near `z` have equal `dbar` at `z`.
-/
theorem dbar_congr_of_eventuallyEq {f g : DolbeaultForm n q} {z : EuclideanSpace ℂ (Fin n)}
    (hfg : ∀ J : Fin q ↪o Fin n, f J =ᶠ[𝓝 z] g J) (I : Fin (q + 1) ↪o Fin n) :
    dbar f I z = dbar g I z :=
  Finset.sum_congr rfl fun r _ ↦ by
    simp only [dbarCoord_def, (hfg (removeOrderEmb I r)).conjWirtingerDeriv_eq]

/-- Pointwise additivity of `Complex.dbar` for forms whose coefficients are real-differentiable
at `z`. -/
theorem dbar_add {f g : DolbeaultForm n q} {z : EuclideanSpace ℂ (Fin n)}
    (hf : ∀ J : Fin q ↪o Fin n, DifferentiableAt ℝ (f J) z)
    (hg : ∀ J : Fin q ↪o Fin n, DifferentiableAt ℝ (g J) z) (I : Fin (q + 1) ↪o Fin n) :
    dbar (f + g) I z = dbar f I z + dbar g I z := by
  simp only [dbar_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [dbarCoord_add (hf _) (hg _), mul_add]

/-- Complex scalar homogeneity of `Complex.dbar`. -/
theorem dbar_const_smul (c : ℂ) (f : DolbeaultForm n q) (I : Fin (q + 1) ↪o Fin n)
    (z : EuclideanSpace ℂ (Fin n)) : dbar (c • f) I z = c * dbar f I z := by
  simp only [dbar_apply, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [dbarCoord_const_smul]; ring

/-- On degree-`0` forms lifted from a scalar function `u`, `dbar` coincides with `dbar0 u`. -/
theorem dbar_zero_deg_eq_dbar0 (u : EuclideanSpace ℂ (Fin n) → ℂ) :
    dbar (fun _ : Fin 0 ↪o Fin n ↦ u) = dbar0 u := by ext I z; simp [dbar_apply, dbar0_apply]

/-- Explicit two-term formula for `dbar` of a `(0, 1)`-form on a strictly increasing pair `i < j`.
-/
theorem dbar_pairOrderEmb (f : DolbeaultForm n 1) {i j : Fin n} (hij : i < j)
    (z : EuclideanSpace ℂ (Fin n)) :
    dbar f (pairOrderEmb hij) z =
      dbarCoord (f (singleOrderEmb j)) i z - dbarCoord (f (singleOrderEmb i)) j z := by
  rw [dbar_apply, Fin.sum_univ_two]; simp [sub_eq_add_neg]

private lemma sum_fin_succ_pair_antisymm {q : ℕ} (F : Fin (q + 2) → Fin (q + 1) → ℂ)
    (hanti : ∀ i j : Fin (q + 1), i ≤ j → F j.succ i + F i.castSucc j = 0) :
    ∑ r : Fin (q + 2), ∑ s : Fin (q + 1), F r s = 0 := by
  classical
  have hsplit : ∀ r : Fin (q + 2), ∑ s : Fin (q + 1), F r s =
      (∑ s ∈ Finset.univ.filter (fun s : Fin (q + 1) ↦ s.castSucc < r), F r s) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin (q + 1) ↦ r ≤ s.castSucc), F r s) := fun r ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin (q + 1) ↦ s.castSucc < r)]
    congr 2; ext s; simp [not_lt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ r : Fin (q + 2),
      ∑ s ∈ Finset.univ.filter (fun s : Fin (q + 1) ↦ s.castSucc < r), F r s) =
      ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) ↦ i ≤ j), F j.succ i := by
    rw [Fin.sum_univ_succ,
      show Finset.univ.filter (fun s : Fin (q + 1) ↦ s.castSucc < (0 : Fin (q + 2))) = ∅ by
        ext s; simp,
      Finset.sum_empty, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr
      (by ext i; simp [Fin.castSucc_lt_succ_iff]) fun _ _ ↦ rfl
  have h2 : (∑ r : Fin (q + 2),
      ∑ s ∈ Finset.univ.filter (fun s : Fin (q + 1) ↦ r ≤ s.castSucc), F r s) =
      ∑ j : Fin (q + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 1) ↦ i ≤ j), F i.castSucc j := by
    rw [Fin.sum_univ_castSucc,
      show Finset.univ.filter (fun s : Fin (q + 1) ↦ Fin.last (q + 1) ≤ s.castSucc) = ∅ by
        ext s; simp [Fin.le_def]; omega,
      Finset.sum_empty, add_zero]
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp [Fin.castSucc_le_castSucc_iff]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i hi ↦ hanti i j (Finset.mem_filter.mp hi).2

/-- **Poincaré–Dolbeault identity $\bar\partial^2 = 0$**: for every `C²` Dolbeault `(0, q)`-form
`f` on an open set `D ⊆ ℂ^n`, `dbar (dbar f)` vanishes identically on `D`. -/
theorem dbar_dbar_eqOn_zero {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {f : DolbeaultForm n q} (hf : ∀ J : Fin q ↪o Fin n, ContDiffOn ℝ 2 (f J) D)
    (K : Fin (q + 2) ↪o Fin n) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ D) :
    dbar (dbar f) K z = 0 := by
  have hexpand : ∀ r : Fin (q + 2), dbarCoord (dbar f (removeOrderEmb K r)) (K r) z =
      ∑ s : Fin (q + 1), (-1 : ℂ) ^ (s : ℕ) *
        dbarCoord (dbarCoord (f (removeOrderEmb (removeOrderEmb K r) s))
          (removeOrderEmb K r s)) (K r) z := fun r ↦ by
    have hdiff : ∀ s : Fin (q + 1), DifferentiableAt ℝ (fun w ↦ (-1 : ℂ) ^ (s : ℕ) *
        dbarCoord (f (removeOrderEmb (removeOrderEmb K r) s)) (removeOrderEmb K r s) w) z :=
      fun s ↦ ((((hf _).contDiffAt (hD.mem_nhds hz)).conjWirtingerDeriv_apply
        (by norm_num) (EuclideanSpace.single _ 1)).differentiableAt one_ne_zero).const_mul _
    rw [dbarCoord_def,
      show dbar f (removeOrderEmb K r) = fun w ↦ ∑ s : Fin (q + 1), (-1 : ℂ) ^ (s : ℕ) *
        dbarCoord (f (removeOrderEmb (removeOrderEmb K r) s)) (removeOrderEmb K r s) w from rfl,
      TauCeti.conjWirtingerDeriv_fun_sum fun s _ ↦ hdiff s, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change TauCeti.conjWirtingerDeriv ((-1 : ℂ) ^ (s : ℕ) •
      dbarCoord (f (removeOrderEmb (removeOrderEmb K r) s)) (removeOrderEmb K r s)) z _ = _
    rw [TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul, dbarCoord_def]
  rw [dbar_apply]; simp_rw [hexpand, Finset.mul_sum]
  refine sum_fin_succ_pair_antisymm (fun r s ↦ (-1 : ℂ) ^ (r : ℕ) * ((-1 : ℂ) ^ (s : ℕ) *
      dbarCoord (dbarCoord (f (removeOrderEmb (removeOrderEmb K r) s))
        (removeOrderEmb K r s)) (K r) z)) fun i j hij ↦ ?_
  have h1 : removeOrderEmb K j.succ i = K i.castSucc := by
    simp [removeOrderEmb_apply, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hij)]
  have h2 : removeOrderEmb K i.castSucc j = K j.succ := by
    simp [removeOrderEmb_apply,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hij)]
  rw [removeOrderEmb_removeOrderEmb_of_le K hij, h1, h2,
    dbarCoord_comm ((hf _).contDiffAt (hD.mem_nhds hz)) (K i.castSucc) (K j.succ)]
  simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]; ring

/-- Scalar Poincaré–Dolbeault identity: `dbar (dbar0 u) = 0` on any open set `D` where `u` is
`C²`. -/
theorem dbar_dbar0_eqOn_zero {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {u : EuclideanSpace ℂ (Fin n) → ℂ} (hu : ContDiffOn ℝ 2 u D)
    (K : Fin 2 ↪o Fin n) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ D) :
    dbar (dbar0 u) K z = 0 := by
  rw [← dbar_zero_deg_eq_dbar0 u]; exact dbar_dbar_eqOn_zero hD (fun _ ↦ hu) K hz

end DolbeaultForms

/-! ### Supremum Norms, `∂̄`-Closedness, Solutions, and $L^\infty$ / Hölder Estimates -/

section NormsAndEstimates

/-- Supremum norm `sup_{z ∈ D} ‖u z‖` of a map `u : X → F` on a subset `D ⊆ X`. -/
noncomputable def scalarSupNormOn {X F : Type*} [SeminormedAddCommGroup F] (D : Set X)
    (u : X → F) : ℝ := sSup ((fun z ↦ ‖u z‖) '' D)

/-- Explicit unfolding of `Complex.scalarSupNormOn`. -/
theorem scalarSupNormOn_def {X F : Type*} [SeminormedAddCommGroup F] (D : Set X) (u : X → F) :
    scalarSupNormOn D u = sSup ((fun z ↦ ‖u z‖) '' D) := rfl

/-- The scalar supremum norm over the empty set is `0`. -/
@[simp, grind =]
theorem scalarSupNormOn_empty {X F : Type*} [SeminormedAddCommGroup F] (u : X → F) :
    scalarSupNormOn (∅ : Set X) u = 0 := by simp [scalarSupNormOn_def]

/-- The scalar supremum norm of the zero function on any set `D` is `0`. -/
@[simp, grind =]
theorem scalarSupNormOn_zero {X F : Type*} [SeminormedAddCommGroup F] (D : Set X) :
    scalarSupNormOn D (0 : X → F) = 0 :=
  D.eq_empty_or_nonempty.elim (fun h ↦ by simp [h])
    fun hne ↦ by simp [scalarSupNormOn_def, hne.image_const]

/-- Nonnegativity of `Complex.scalarSupNormOn`. -/
theorem scalarSupNormOn_nonneg {X F : Type*} [SeminormedAddCommGroup F] (D : Set X) (u : X → F) :
    0 ≤ scalarSupNormOn D u := Real.sSup_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ norm_nonneg (u z)

/-- Pointwise norm is bounded above by `Complex.scalarSupNormOn` when norms on `D` are bounded
above. -/
theorem norm_le_scalarSupNormOn {X F : Type*} [SeminormedAddCommGroup F] {D : Set X} {u : X → F}
    (hbdd : BddAbove ((fun z ↦ ‖u z‖) '' D)) {z : X} (hz : z ∈ D) :
    ‖u z‖ ≤ scalarSupNormOn D u := le_csSup hbdd ⟨z, hz, rfl⟩

/-- Upper bound for `Complex.scalarSupNormOn` from a nonnegative uniform bound on `D`. -/
theorem scalarSupNormOn_le {X F : Type*} [SeminormedAddCommGroup F] {D : Set X} {u : X → F}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ D, ‖u z‖ ≤ M) : scalarSupNormOn D u ≤ M :=
  D.eq_empty_or_nonempty.elim (fun h0 ↦ by simp [h0, hM])
    fun hne ↦ csSup_le (hne.image _) fun _ ⟨z, hz, hzr⟩ ↦ hzr ▸ h z hz

variable {n q : ℕ} {D Ω : Set (EuclideanSpace ℂ (Fin n))}

/-- Pointwise Euclidean `ℓ²` covector norm `(∑_I ‖f I z‖²)^{1/2}` of a Dolbeault `(0, q)`-form
`f` at `z ∈ ℂ^n`. -/
noncomputable def dolbeaultPointwiseNorm (f : DolbeaultForm n q)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ := Real.sqrt (∑ I : Fin q ↪o Fin n, ‖f I z‖ ^ 2)

/-- Explicit unfolding of `Complex.dolbeaultPointwiseNorm`. -/
theorem dolbeaultPointwiseNorm_def (f : DolbeaultForm n q) (z : EuclideanSpace ℂ (Fin n)) :
    dolbeaultPointwiseNorm f z = Real.sqrt (∑ I : Fin q ↪o Fin n, ‖f I z‖ ^ 2) := rfl

/-- The pointwise norm of the zero Dolbeault form vanishes. -/
@[simp, grind =]
theorem dolbeaultPointwiseNorm_zero (z : EuclideanSpace ℂ (Fin n)) :
    dolbeaultPointwiseNorm (0 : DolbeaultForm n q) z = 0 := by simp [dolbeaultPointwiseNorm_def]

/-- Nonnegativity of `Complex.dolbeaultPointwiseNorm`. -/
theorem dolbeaultPointwiseNorm_nonneg (f : DolbeaultForm n q) (z : EuclideanSpace ℂ (Fin n)) :
    0 ≤ dolbeaultPointwiseNorm f z := Real.sqrt_nonneg _

/-- Supremum norm `sup_{z ∈ D} (∑_I ‖f I z‖²)^{1/2}` of a Dolbeault `(0, q)`-form `f` on `D`. -/
noncomputable def dolbeaultSupNormOn (D : Set (EuclideanSpace ℂ (Fin n)))
    (f : DolbeaultForm n q) : ℝ := sSup ((fun z ↦ dolbeaultPointwiseNorm f z) '' D)

/-- Explicit unfolding of `Complex.dolbeaultSupNormOn`. -/
theorem dolbeaultSupNormOn_def (D : Set (EuclideanSpace ℂ (Fin n))) (f : DolbeaultForm n q) :
    dolbeaultSupNormOn D f = sSup ((fun z ↦ dolbeaultPointwiseNorm f z) '' D) := rfl

/-- The Dolbeault supremum norm over the empty set is `0`. -/
@[simp, grind =]
theorem dolbeaultSupNormOn_empty (f : DolbeaultForm n q) :
    dolbeaultSupNormOn (∅ : Set (EuclideanSpace ℂ (Fin n))) f = 0 := by
  simp [dolbeaultSupNormOn_def]

/-- The Dolbeault supremum norm of the zero form on any set `D` is `0`. -/
@[simp, grind =]
theorem dolbeaultSupNormOn_zero (D : Set (EuclideanSpace ℂ (Fin n))) :
    dolbeaultSupNormOn D (0 : DolbeaultForm n q) = 0 :=
  D.eq_empty_or_nonempty.elim (fun h ↦ by simp [h])
    fun hne ↦ by simp [dolbeaultSupNormOn_def, hne.image_const]

/-- Nonnegativity of `Complex.dolbeaultSupNormOn`. -/
theorem dolbeaultSupNormOn_nonneg (D : Set (EuclideanSpace ℂ (Fin n))) (f : DolbeaultForm n q) :
    0 ≤ dolbeaultSupNormOn D f :=
  Real.sSup_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ dolbeaultPointwiseNorm_nonneg f z

/-- Pointwise Dolbeault norm is bounded above by `Complex.dolbeaultSupNormOn` when pointwise norms
on `D` are bounded above. -/
theorem dolbeaultPointwiseNorm_le_dolbeaultSupNormOn {f : DolbeaultForm n q}
    (hbdd : BddAbove ((fun z ↦ dolbeaultPointwiseNorm f z) '' D))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ D) :
    dolbeaultPointwiseNorm f z ≤ dolbeaultSupNormOn D f := le_csSup hbdd ⟨z, hz, rfl⟩

/-- Upper bound for `Complex.dolbeaultSupNormOn` from a nonnegative uniform bound on `D`. -/
theorem dolbeaultSupNormOn_le {f : DolbeaultForm n q} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ D, dolbeaultPointwiseNorm f z ≤ M) : dolbeaultSupNormOn D f ≤ M :=
  D.eq_empty_or_nonempty.elim (fun h0 ↦ by simp [h0, hM])
    fun hne ↦ csSup_le (hne.image _) fun _ ⟨z, hz, hzr⟩ ↦ hzr ▸ h z hz

/-- A `(0, q)`-form `f` on `ℂ^n` is `C¹` `∂̄`-closed on `D` if every coefficient `f I` is `C¹`
over `ℝ` on `D` and `dbar f` vanishes pointwise on `D`. -/
def IsClosedDolbeaultFormOn (D : Set (EuclideanSpace ℂ (Fin n))) (f : DolbeaultForm n q) : Prop :=
  (∀ I : Fin q ↪o Fin n, ContDiffOn ℝ 1 (f I) D) ∧
    ∀ I : Fin (q + 1) ↪o Fin n, ∀ z ∈ D, dbar f I z = 0

/-- Explicit unfolding of `Complex.IsClosedDolbeaultFormOn`. -/
theorem isClosedDolbeaultFormOn_def (D : Set (EuclideanSpace ℂ (Fin n))) (f : DolbeaultForm n q) :
    IsClosedDolbeaultFormOn D f = ((∀ I : Fin q ↪o Fin n, ContDiffOn ℝ 1 (f I) D) ∧
      ∀ I : Fin (q + 1) ↪o Fin n, ∀ z ∈ D, dbar f I z = 0) := rfl

/-- Characterization of `Complex.IsClosedDolbeaultFormOn`. -/
@[simp, grind =]
theorem isClosedDolbeaultFormOn_iff {f : DolbeaultForm n q} :
    IsClosedDolbeaultFormOn D f ↔ (∀ I : Fin q ↪o Fin n, ContDiffOn ℝ 1 (f I) D) ∧
      ∀ I : Fin (q + 1) ↪o Fin n, ∀ z ∈ D, dbar f I z = 0 := Iff.rfl

/-- The zero `(0, q)`-form is `∂̄`-closed on every set `D`. -/
theorem isClosedDolbeaultFormOn_zero (D : Set (EuclideanSpace ℂ (Fin n))) :
    IsClosedDolbeaultFormOn D (0 : DolbeaultForm n q) :=
  ⟨fun _ ↦ contDiffOn_const, fun _ _ _ ↦ by simp⟩

/-- Restriction of a `∂̄`-closed form to a smaller set. -/
theorem IsClosedDolbeaultFormOn.mono {D₁ D₂ : Set (EuclideanSpace ℂ (Fin n))}
    {f : DolbeaultForm n q} (hf : IsClosedDolbeaultFormOn D₂ f) (hsub : D₁ ⊆ D₂) :
    IsClosedDolbeaultFormOn D₁ f := ⟨fun I ↦ (hf.1 I).mono hsub, fun I z hz ↦ hf.2 I z (hsub hz)⟩

/-- Sum of two `∂̄`-closed forms on an open set `D`. -/
theorem IsClosedDolbeaultFormOn.add (hD : IsOpen D) {f₁ f₂ : DolbeaultForm n q}
    (hf₁ : IsClosedDolbeaultFormOn D f₁) (hf₂ : IsClosedDolbeaultFormOn D f₂) :
    IsClosedDolbeaultFormOn D (f₁ + f₂) :=
  ⟨fun I ↦ (hf₁.1 I).add (hf₂.1 I), fun I z hz ↦ by
    rw [dbar_add (fun J ↦ ((hf₁.1 J).contDiffAt (hD.mem_nhds hz)).differentiableAt one_ne_zero)
      (fun J ↦ ((hf₂.1 J).contDiffAt (hD.mem_nhds hz)).differentiableAt one_ne_zero),
      hf₁.2 I z hz, hf₂.2 I z hz, add_zero]⟩

/-- Complex scalar multiple of a `∂̄`-closed form on `D`. -/
theorem IsClosedDolbeaultFormOn.const_smul {f : DolbeaultForm n q}
    (hf : IsClosedDolbeaultFormOn D f) (c : ℂ) : IsClosedDolbeaultFormOn D (c • f) :=
  ⟨fun I ↦ (hf.1 I).const_smul c, fun I z hz ↦ by rw [dbar_const_smul, hf.2 I z hz, mul_zero]⟩

/-- A `(0, q)`-form `f` on `ℂ^n` is `∂̄`-closed on `closure Ω` if there exists an open
neighborhood `W ⊇ closure Ω` on which `f` is `C¹` `∂̄`-closed. -/
def IsClosedDolbeaultFormOnClosure (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (f : DolbeaultForm n q) : Prop :=
  ∃ W : Set (EuclideanSpace ℂ (Fin n)), IsOpen W ∧ closure Ω ⊆ W ∧ IsClosedDolbeaultFormOn W f

/-- Explicit unfolding of `Complex.IsClosedDolbeaultFormOnClosure`. -/
theorem isClosedDolbeaultFormOnClosure_def (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (f : DolbeaultForm n q) :
    IsClosedDolbeaultFormOnClosure Ω f = (∃ W : Set (EuclideanSpace ℂ (Fin n)),
      IsOpen W ∧ closure Ω ⊆ W ∧ IsClosedDolbeaultFormOn W f) := rfl

/-- Characterization of `Complex.IsClosedDolbeaultFormOnClosure`. -/
@[simp, grind =]
theorem isClosedDolbeaultFormOnClosure_iff {f : DolbeaultForm n q} :
    IsClosedDolbeaultFormOnClosure Ω f ↔ ∃ W : Set (EuclideanSpace ℂ (Fin n)),
      IsOpen W ∧ closure Ω ⊆ W ∧ IsClosedDolbeaultFormOn W f := Iff.rfl

/-- A form `∂̄`-closed on `closure Ω` is in particular `∂̄`-closed on `Ω`. -/
theorem IsClosedDolbeaultFormOnClosure.toDomain {f : DolbeaultForm n q}
    (hf : IsClosedDolbeaultFormOnClosure Ω f) : IsClosedDolbeaultFormOn Ω f := by
  obtain ⟨W, _, hsub, hW⟩ := hf; exact hW.mono (subset_closure.trans hsub)

/-- On a bounded set `Ω`, a form `∂̄`-closed on `closure Ω` has bounded pointwise norms on
`closure Ω`. -/
theorem IsClosedDolbeaultFormOnClosure.bddAbove_closure (hΩ_bdd : Bornology.IsBounded Ω)
    {f : DolbeaultForm n q} (hf : IsClosedDolbeaultFormOnClosure Ω f) :
    BddAbove ((fun z ↦ dolbeaultPointwiseNorm f z) '' closure Ω) := by
  obtain ⟨W, _, hsub, hW⟩ := hf
  have hcont : ContinuousOn (dolbeaultPointwiseNorm f) (closure Ω) :=
    ContinuousOn.sqrt <| continuousOn_finsetSum Finset.univ fun I _ ↦
      (((hW.1 I).continuousOn.mono hsub).norm).pow 2
  exact (hΩ_bdd.isCompact_closure.image_of_continuousOn hcont).bddAbove

/-- The zero `(0, q)`-form is `∂̄`-closed on `closure Ω`. -/
theorem isClosedDolbeaultFormOnClosure_zero (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsClosedDolbeaultFormOnClosure Ω (0 : DolbeaultForm n q) :=
  ⟨univ, isOpen_univ, subset_univ _, isClosedDolbeaultFormOn_zero univ⟩

/-- Sum of two forms `∂̄`-closed on `closure Ω`. -/
theorem IsClosedDolbeaultFormOnClosure.add {f₁ f₂ : DolbeaultForm n q}
    (hf₁ : IsClosedDolbeaultFormOnClosure Ω f₁) (hf₂ : IsClosedDolbeaultFormOnClosure Ω f₂) :
    IsClosedDolbeaultFormOnClosure Ω (f₁ + f₂) := by
  obtain ⟨W₁, hW₁_open, hsub₁, hW₁⟩ := hf₁; obtain ⟨W₂, hW₂_open, hsub₂, hW₂⟩ := hf₂
  exact ⟨W₁ ∩ W₂, hW₁_open.inter hW₂_open, subset_inter hsub₁ hsub₂,
    (hW₁.mono inter_subset_left).add (hW₁_open.inter hW₂_open) (hW₂.mono inter_subset_right)⟩

/-- Complex scalar multiple of a form `∂̄`-closed on `closure Ω`. -/
theorem IsClosedDolbeaultFormOnClosure.const_smul {f : DolbeaultForm n q}
    (hf : IsClosedDolbeaultFormOnClosure Ω f) (c : ℂ) :
    IsClosedDolbeaultFormOnClosure Ω (c • f) := by
  obtain ⟨W, hW_open, hsub, hW⟩ := hf; exact ⟨W, hW_open, hsub, hW.const_smul c⟩

/-- Every globally `C²` scalar function `g : ℂ^n → ℂ` yields a `∂̄`-closed `(0, 1)`-form `dbar0 g`
on `closure Ω`. -/
theorem isClosedDolbeaultFormOnClosure_dbar0_of_contDiff (Ω : Set (EuclideanSpace ℂ (Fin n)))
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : ContDiff ℝ 2 g) :
    IsClosedDolbeaultFormOnClosure Ω (dbar0 g) :=
  ⟨univ, isOpen_univ, subset_univ _,
    fun I ↦ hg.contDiffOn.conjWirtingerDeriv_apply_of_isOpen isOpen_univ (by norm_num)
      (EuclideanSpace.single (I 0) 1),
    fun K z hz ↦ dbar_dbar0_eqOn_zero isOpen_univ hg.contDiffOn K hz⟩

/-- Non-constant positive witness for `IsClosedDolbeaultFormOnClosure` on `B(0, 1) ⊆ ℂ^{m+1}`. -/
theorem exists_nonconst_isClosedDolbeaultFormOnClosure (m : ℕ) :
    ∃ f : DolbeaultForm (m + 1) 1,
      IsClosedDolbeaultFormOnClosure (ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) f ∧
        f (singleOrderEmb 0) 0 ≠ 0 := by
  let g : EuclideanSpace ℂ (Fin (m + 1)) → ℂ := fun z ↦ conj (z.ofLp 0)
  have hg : ContDiff ℝ 2 g :=
    (Complex.conjCLE.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (0 : Fin (m + 1))).restrictScalars ℝ)).contDiff
  refine ⟨dbar0 g, isClosedDolbeaultFormOnClosure_dbar0_of_contDiff _ hg, ?_⟩
  simp [dbar0_apply, g, dbarCoord_conj_coord]

/-- A scalar function `u : ℂ^n → ℂ` solves `∂̄_0 u = f` on `Ω` if `u` is real-differentiable
on `Ω` and `dbar0 u I z = f I z` for all `I : Fin 1 ↪o Fin n` and `z ∈ Ω`. -/
def IsDbar0SolutionOn (Ω : Set (EuclideanSpace ℂ (Fin n))) (f : DolbeaultForm n 1)
    (u : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℝ u Ω ∧ ∀ I : Fin 1 ↪o Fin n, ∀ z ∈ Ω, dbar0 u I z = f I z

/-- Explicit unfolding of `Complex.IsDbar0SolutionOn`. -/
theorem isDbar0SolutionOn_def (Ω : Set (EuclideanSpace ℂ (Fin n))) (f : DolbeaultForm n 1)
    (u : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsDbar0SolutionOn Ω f u = (DifferentiableOn ℝ u Ω ∧
      ∀ I : Fin 1 ↪o Fin n, ∀ z ∈ Ω, dbar0 u I z = f I z) := rfl

/-- Characterization of `Complex.IsDbar0SolutionOn`. -/
@[simp, grind =]
theorem isDbar0SolutionOn_iff {f : DolbeaultForm n 1} {u : EuclideanSpace ℂ (Fin n) → ℂ} :
    IsDbar0SolutionOn Ω f u ↔ DifferentiableOn ℝ u Ω ∧
      ∀ I : Fin 1 ↪o Fin n, ∀ z ∈ Ω, dbar0 u I z = f I z := Iff.rfl

/-- The zero function solves `∂̄_0 u = 0` on every set `Ω`. -/
theorem isDbar0SolutionOn_zero (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsDbar0SolutionOn Ω 0 0 := ⟨differentiableOn_const 0, fun _ _ _ ↦ by simp⟩

/-- Every real-differentiable function `u` on `Ω` solves `∂̄_0 u = dbar0 u` on `Ω`. -/
theorem isDbar0SolutionOn_dbar0 {u : EuclideanSpace ℂ (Fin n) → ℂ} (hu : DifferentiableOn ℝ u Ω) :
    IsDbar0SolutionOn Ω (dbar0 u) u := ⟨hu, fun _ _ _ ↦ rfl⟩

/-- Additivity of `Complex.IsDbar0SolutionOn` on an open set `Ω`. -/
theorem IsDbar0SolutionOn.add (hΩ : IsOpen Ω) {f₁ f₂ : DolbeaultForm n 1}
    {u₁ u₂ : EuclideanSpace ℂ (Fin n) → ℂ} (h₁ : IsDbar0SolutionOn Ω f₁ u₁)
    (h₂ : IsDbar0SolutionOn Ω f₂ u₂) : IsDbar0SolutionOn Ω (f₁ + f₂) (u₁ + u₂) :=
  ⟨h₁.1.add h₂.1, fun I z hz ↦ by
    rw [dbar0_add (h₁.1.differentiableAt (hΩ.mem_nhds hz))
      (h₂.1.differentiableAt (hΩ.mem_nhds hz)), h₁.2 I z hz, h₂.2 I z hz]; rfl⟩

/-- Complex scalar homogeneity of `Complex.IsDbar0SolutionOn`. -/
theorem IsDbar0SolutionOn.const_smul {f : DolbeaultForm n 1} {u : EuclideanSpace ℂ (Fin n) → ℂ}
    (h : IsDbar0SolutionOn Ω f u) (c : ℂ) : IsDbar0SolutionOn Ω (c • f) (c • u) :=
  ⟨h.1.const_smul c, fun I z hz ↦ by rw [dbar0_const_smul, h.2 I z hz]; rfl⟩

/-- A `(0, q)`-form `u` solves `∂̄ u = v` on `D` if each coefficient `u I` is real-differentiable
on `D` and `dbar u I z = v I z` for all `I : Fin (q + 1) ↪o Fin n` and `z ∈ D`. -/
def IsDbarSolutionOn (D : Set (EuclideanSpace ℂ (Fin n))) (v : DolbeaultForm n (q + 1))
    (u : DolbeaultForm n q) : Prop :=
  (∀ I : Fin q ↪o Fin n, DifferentiableOn ℝ (u I) D) ∧
    ∀ I : Fin (q + 1) ↪o Fin n, ∀ z ∈ D, dbar u I z = v I z

/-- Explicit unfolding of `Complex.IsDbarSolutionOn`. -/
theorem isDbarSolutionOn_def (D : Set (EuclideanSpace ℂ (Fin n))) (v : DolbeaultForm n (q + 1))
    (u : DolbeaultForm n q) :
    IsDbarSolutionOn D v u = ((∀ I : Fin q ↪o Fin n, DifferentiableOn ℝ (u I) D) ∧
      ∀ I : Fin (q + 1) ↪o Fin n, ∀ z ∈ D, dbar u I z = v I z) := rfl

/-- Characterization of `Complex.IsDbarSolutionOn`. -/
@[simp, grind =]
theorem isDbarSolutionOn_iff {v : DolbeaultForm n (q + 1)} {u : DolbeaultForm n q} :
    IsDbarSolutionOn D v u ↔ (∀ I : Fin q ↪o Fin n, DifferentiableOn ℝ (u I) D) ∧
      ∀ I : Fin (q + 1) ↪o Fin n, ∀ z ∈ D, dbar u I z = v I z := Iff.rfl

/-- The zero `(0, q)`-form solves `∂̄ u = 0` on every set `D`. -/
theorem isDbarSolutionOn_zero (D : Set (EuclideanSpace ℂ (Fin n))) :
    IsDbarSolutionOn D (0 : DolbeaultForm n (q + 1)) (0 : DolbeaultForm n q) :=
  ⟨fun _ ↦ differentiableOn_const 0, fun _ _ _ ↦ by simp⟩

/-- Additivity of `Complex.IsDbarSolutionOn` on an open set `D`. -/
theorem IsDbarSolutionOn.add (hD : IsOpen D) {v₁ v₂ : DolbeaultForm n (q + 1)}
    {u₁ u₂ : DolbeaultForm n q} (h₁ : IsDbarSolutionOn D v₁ u₁) (h₂ : IsDbarSolutionOn D v₂ u₂) :
    IsDbarSolutionOn D (v₁ + v₂) (u₁ + u₂) :=
  ⟨fun I ↦ (h₁.1 I).add (h₂.1 I), fun I z hz ↦ by
    rw [dbar_add (fun J ↦ (h₁.1 J).differentiableAt (hD.mem_nhds hz))
      (fun J ↦ (h₂.1 J).differentiableAt (hD.mem_nhds hz)), h₁.2 I z hz, h₂.2 I z hz]; rfl⟩

/-- Complex scalar homogeneity of `Complex.IsDbarSolutionOn`. -/
theorem IsDbarSolutionOn.const_smul {v : DolbeaultForm n (q + 1)} {u : DolbeaultForm n q}
    (h : IsDbarSolutionOn D v u) (c : ℂ) : IsDbarSolutionOn D (c • v) (c • u) :=
  ⟨fun I ↦ (h.1 I).const_smul c, fun I z hz ↦ by rw [dbar_const_smul, h.2 I z hz]; rfl⟩

/-- Degree-`0` equivalence between `IsDbarSolutionOn` and `IsDbar0SolutionOn`. -/
theorem isDbarSolutionOn_zero_deg_iff_isDbar0SolutionOn {v : DolbeaultForm n 1}
    {u : EuclideanSpace ℂ (Fin n) → ℂ} :
    IsDbarSolutionOn D v (fun _ ↦ u) ↔ IsDbar0SolutionOn D v u := by
  simp only [isDbarSolutionOn_iff, isDbar0SolutionOn_iff, dbar_zero_deg_eq_dbar0]
  exact ⟨fun ⟨hd, hs⟩ ↦ ⟨hd (emptyOrderEmb n), hs⟩, fun ⟨hd, hs⟩ ↦ ⟨fun _ ↦ hd, hs⟩⟩

/-- Domain-level uniform $L^\infty$ `∂̄`-estimate on `Ω ⊆ ℂ^n`: there exists `C > 0`
(independent of `f`) such that every `∂̄`-closed `(0, 1)`-form `f` on `closure Ω` admits a
bounded solution `u` of `∂̄_0 u = f` on `Ω` with `‖u‖_{L^\infty(Ω)} ≤ C ‖f‖_{L^\infty(closure Ω)}`.
-/
def HasSupNormDbarEstimate (Ω : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : DolbeaultForm n 1, IsClosedDolbeaultFormOnClosure Ω f →
    ∃ u : EuclideanSpace ℂ (Fin n) → ℂ, IsDbar0SolutionOn Ω f u ∧
      BddAbove ((fun z ↦ ‖u z‖) '' Ω) ∧ scalarSupNormOn Ω u ≤ C * dolbeaultSupNormOn (closure Ω) f

/-- Explicit unfolding of `Complex.HasSupNormDbarEstimate`. -/
theorem hasSupNormDbarEstimate_def (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    HasSupNormDbarEstimate Ω = (∃ C : ℝ, 0 < C ∧
      ∀ f : DolbeaultForm n 1, IsClosedDolbeaultFormOnClosure Ω f →
        ∃ u : EuclideanSpace ℂ (Fin n) → ℂ, IsDbar0SolutionOn Ω f u ∧
          BddAbove ((fun z ↦ ‖u z‖) '' Ω) ∧
          scalarSupNormOn Ω u ≤ C * dolbeaultSupNormOn (closure Ω) f) := rfl

/-- Characterization of `Complex.HasSupNormDbarEstimate`. -/
@[simp, grind =]
theorem hasSupNormDbarEstimate_iff :
    HasSupNormDbarEstimate Ω ↔ ∃ C : ℝ, 0 < C ∧
      ∀ f : DolbeaultForm n 1, IsClosedDolbeaultFormOnClosure Ω f →
        ∃ u : EuclideanSpace ℂ (Fin n) → ℂ, IsDbar0SolutionOn Ω f u ∧
          BddAbove ((fun z ↦ ‖u z‖) '' Ω) ∧
          scalarSupNormOn Ω u ≤ C * dolbeaultSupNormOn (closure Ω) f := Iff.rfl

/-- Domain-level suboptimal `(1/Δ - δ)`-Hölder and $L^\infty$ `∂̄`-estimate on `Ω ⊆ ℂ^n` at
type parameter `Δ : ℝ`, formulated directly with `HolderOnWith`. -/
def HasSuboptimalHolderDbarEstimate (Ω : Set (EuclideanSpace ℂ (Fin n))) (Δ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ f : DolbeaultForm n 1, IsClosedDolbeaultFormOnClosure Ω f →
    ∃ u : EuclideanSpace ℂ (Fin n) → ℂ, IsDbar0SolutionOn Ω f u ∧
      BddAbove ((fun z ↦ ‖u z‖) '' Ω) ∧
      scalarSupNormOn Ω u ≤ C * dolbeaultSupNormOn (closure Ω) f ∧
      HolderOnWith (Real.toNNReal (C * dolbeaultSupNormOn (closure Ω) f))
        (Real.toNNReal (1 / Δ - δ)) u Ω

/-- Explicit unfolding of `Complex.HasSuboptimalHolderDbarEstimate`. -/
theorem hasSuboptimalHolderDbarEstimate_def (Ω : Set (EuclideanSpace ℂ (Fin n))) (Δ : ℝ) :
    HasSuboptimalHolderDbarEstimate Ω Δ = (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ f : DolbeaultForm n 1, IsClosedDolbeaultFormOnClosure Ω f →
        ∃ u : EuclideanSpace ℂ (Fin n) → ℂ, IsDbar0SolutionOn Ω f u ∧
          BddAbove ((fun z ↦ ‖u z‖) '' Ω) ∧
          scalarSupNormOn Ω u ≤ C * dolbeaultSupNormOn (closure Ω) f ∧
          HolderOnWith (Real.toNNReal (C * dolbeaultSupNormOn (closure Ω) f))
            (Real.toNNReal (1 / Δ - δ)) u Ω) := rfl

/-- Characterization of `Complex.HasSuboptimalHolderDbarEstimate`. -/
@[simp, grind =]
theorem hasSuboptimalHolderDbarEstimate_iff {Δ : ℝ} :
    HasSuboptimalHolderDbarEstimate Ω Δ ↔ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ f : DolbeaultForm n 1, IsClosedDolbeaultFormOnClosure Ω f →
        ∃ u : EuclideanSpace ℂ (Fin n) → ℂ, IsDbar0SolutionOn Ω f u ∧
          BddAbove ((fun z ↦ ‖u z‖) '' Ω) ∧
          scalarSupNormOn Ω u ≤ C * dolbeaultSupNormOn (closure Ω) f ∧
          HolderOnWith (Real.toNNReal (C * dolbeaultSupNormOn (closure Ω) f))
            (Real.toNNReal (1 / Δ - δ)) u Ω := Iff.rfl

/-- Specializing `HasSuboptimalHolderDbarEstimate` at `δ = 1` yields `HasSupNormDbarEstimate`. -/
theorem hasSupNormDbarEstimate_of_hasSuboptimalHolderDbarEstimate {Δ : ℝ}
    (h : HasSuboptimalHolderDbarEstimate Ω Δ) : HasSupNormDbarEstimate Ω := by
  obtain ⟨C, hC_pos, hC⟩ := h 1 zero_lt_one
  exact ⟨C, hC_pos, fun f hf ↦ by
    obtain ⟨u, hsol, hbdd, hsup, _⟩ := hC f hf; exact ⟨u, hsol, hbdd, hsup⟩⟩

/-- The smooth non-closed conjugate-shear `(0, 1)`-form `conj (z_1) d(conj z_0)` on `ℂ^{m+2}`. -/
noncomputable def conjShearOneForm (m : ℕ) : DolbeaultForm (m + 2) 1 :=
  fun I z ↦ if I 0 = 0 then conj (z.ofLp 1) else 0

/-- Explicit unfolding of `Complex.conjShearOneForm`. -/
theorem conjShearOneForm_def (m : ℕ) :
    conjShearOneForm m = fun I z ↦ if I 0 = 0 then conj (z.ofLp 1) else 0 := rfl

/-- Evaluation of `Complex.conjShearOneForm` at a singleton multi-index `I` and point `z`. -/
@[simp, grind =]
theorem conjShearOneForm_apply (m : ℕ) (I : Fin 1 ↪o Fin (m + 2))
    (z : EuclideanSpace ℂ (Fin (m + 2))) :
    conjShearOneForm m I z = if I 0 = 0 then conj (z.ofLp 1) else 0 := rfl

/-- The `(0, 1)`-component of `dbar (conjShearOneForm m)` is identically `-1`. -/
theorem dbar_conjShearOneForm_pair01 (m : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) :
    dbar (conjShearOneForm m) (pairOrderEmb (Fin.zero_lt_one : (0 : Fin (m + 2)) < 1)) z = -1 := by
  rw [dbar_pairOrderEmb,
    show conjShearOneForm m (singleOrderEmb (1 : Fin (m + 2))) = 0 by ext w; simp,
    show conjShearOneForm m (singleOrderEmb (0 : Fin (m + 2))) = fun w ↦ conj (w.ofLp 1) by
      ext w; simp,
    dbarCoord_zero, dbarCoord_conj_coord]
  simp

/-- Negative witness: `conjShearOneForm m` fails `IsClosedDolbeaultFormOn` on every nonempty
subset `D ⊆ ℂ^{m+2}`. -/
theorem not_isClosedDolbeaultFormOn_conjShearOneForm (m : ℕ)
    {D : Set (EuclideanSpace ℂ (Fin (m + 2)))} (hD : D.Nonempty) :
    ¬ IsClosedDolbeaultFormOn D (conjShearOneForm m) := by
  rintro ⟨_, hcl⟩; obtain ⟨z, hz⟩ := hD
  have h0 := hcl (pairOrderEmb (Fin.zero_lt_one : (0 : Fin (m + 2)) < 1)) z hz
  rw [dbar_conjShearOneForm_pair01] at h0; exact neg_ne_zero.mpr one_ne_zero h0

/-- Negative witness: `conjShearOneForm m` fails `IsClosedDolbeaultFormOnClosure` on every
nonempty subset `Ω ⊆ ℂ^{m+2}`. -/
theorem not_isClosedDolbeaultFormOnClosure_conjShearOneForm (m : ℕ)
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} (hΩ : Ω.Nonempty) :
    ¬ IsClosedDolbeaultFormOnClosure Ω (conjShearOneForm m) :=
  fun h ↦ not_isClosedDolbeaultFormOn_conjShearOneForm m hΩ h.toDomain

/-- Sharpness obstruction: on any nonempty open set `D ⊆ ℂ^{m+2}` (e.g. `ball 0 1`), there is no
`C²` scalar function `u` solving `∂̄_0 u = conjShearOneForm m` on `D`. -/
theorem not_exists_isDbar0SolutionOn_conjShearOneForm (m : ℕ)
    {D : Set (EuclideanSpace ℂ (Fin (m + 2)))} (hD_open : IsOpen D) (hD_ne : D.Nonempty) :
    ¬ ∃ u : EuclideanSpace ℂ (Fin (m + 2)) → ℂ,
      ContDiffOn ℝ 2 u D ∧ IsDbar0SolutionOn D (conjShearOneForm m) u := by
  rintro ⟨u, hu_c2, _, hu_sol⟩; obtain ⟨z, hz⟩ := hD_ne
  have hev : ∀ J : Fin 1 ↪o Fin (m + 2), dbar0 u J =ᶠ[𝓝 z] conjShearOneForm m J := fun J ↦
    Filter.eventuallyEq_of_mem (hD_open.mem_nhds hz) fun w hw ↦ hu_sol J w hw
  have hpair := dbar_congr_of_eventuallyEq hev
    (pairOrderEmb (Fin.zero_lt_one : (0 : Fin (m + 2)) < 1))
  rw [dbar_dbar0_eqOn_zero hD_open hu_c2 _ hz, dbar_conjShearOneForm_pair01] at hpair
  exact neg_ne_zero.mpr one_ne_zero hpair.symm

end NormsAndEstimates

/-! ### Complex Hessian (`leviMatrix`), Additive Compound Curvature, and Loewner Comparison -/

section LeviAndCompoundCurvature

variable {n q : ℕ} {D : Set (EuclideanSpace ℂ (Fin n))}

/-- The `n × n` complex Hessian (Levi) matrix of `φ : ℂ^n → ℝ` at `z`, defined via
`TauCeti.leviForm` so that `star u ⬝ᵥ (leviMatrix φ z *ᵥ v) = TauCeti.leviForm φ z u v`. -/
noncomputable def leviMatrix (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    TauCeti.leviForm φ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Explicit unfolding of `Complex.leviMatrix`. -/
theorem leviMatrix_def (φ : EuclideanSpace ℂ (Fin n) → ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    leviMatrix φ z = Matrix.of fun i j ↦
      TauCeti.leviForm φ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Entrywise evaluation of `Complex.leviMatrix`. -/
@[simp, grind =]
theorem leviMatrix_apply (φ : EuclideanSpace ℂ (Fin n) → ℝ) (z : EuclideanSpace ℂ (Fin n))
    (i j : Fin n) : leviMatrix φ z i j =
      TauCeti.leviForm φ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℂ (Fin n)) :
    v = ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℂ) := by
  ext k; simp [Pi.single_apply]

/-- Sesquilinear evaluation of `leviMatrix φ z` coincides with `TauCeti.leviForm φ z`. -/
theorem dotProduct_leviMatrix_mulVec (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (u v : Fin n → ℂ) :
    star u ⬝ᵥ (leviMatrix φ z *ᵥ v) =
      TauCeti.leviForm φ z (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  conv_rhs =>
    rw [euclideanSpace_eq_sum_single (WithLp.toLp 2 u),
      euclideanSpace_eq_sum_single (WithLp.toLp 2 v)]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, leviMatrix_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The complex Hessian `leviMatrix φ z` of any `C²` real function `φ` at `z` is Hermitian. -/
theorem isHermitian_leviMatrix {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hφ : ContDiffAt ℝ 2 φ z) : (leviMatrix φ z).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, leviMatrix_apply, RCLike.star_def]
  exact (TauCeti.isSymm_leviForm hφ).eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Additivity of `leviMatrix` on `C²` real-valued functions. -/
theorem leviMatrix_add {φ₁ φ₂ : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hφ₁ : ContDiffAt ℝ 2 φ₁ z) (hφ₂ : ContDiffAt ℝ 2 φ₂ z) :
    leviMatrix (φ₁ + φ₂) z = leviMatrix φ₁ z + leviMatrix φ₂ z := by
  ext i j; simp [leviMatrix_apply, TauCeti.leviForm_add hφ₁ hφ₂]

/-- The complex Hessian of a constant function vanishes identically. -/
@[simp]
theorem leviMatrix_const (c : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    leviMatrix (fun _ ↦ c) z = 0 := by
  ext i j; apply Complex.ext <;>
    simp [leviMatrix_apply]

/-- The complex Hessian of the zero function vanishes identically. -/
@[simp, grind =]
theorem leviMatrix_zero (z : EuclideanSpace ℂ (Fin n)) :
    leviMatrix (0 : EuclideanSpace ℂ (Fin n) → ℝ) z = 0 := leviMatrix_const 0 z

/-- The complex Hessian of `w ↦ ‖w‖²` on `ℂ^n` is the identity matrix `1`. -/
@[simp, grind =]
theorem leviMatrix_norm_sq (z : EuclideanSpace ℂ (Fin n)) :
    leviMatrix (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) z = 1 := by
  ext i j
  rw [leviMatrix_apply, TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply,
    EuclideanSpace.inner_single_left, PiLp.single_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

/-- The complex Hessian of `w ↦ ‖w‖² - c` on `ℂ^n` is the identity matrix `1`. -/
theorem leviMatrix_norm_sq_sub_const (c : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    leviMatrix (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 - c) z = 1 := by
  rw [show (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 - c) =
      (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) + fun _ ↦ -c by ext w; simp [sub_eq_add_neg],
    leviMatrix_add (contDiff_norm_sq ℂ).contDiffAt contDiffAt_const,
    leviMatrix_norm_sq, leviMatrix_const, add_zero]

/-- **Positive semidefiniteness of `leviMatrix` for `C²` plurisubharmonic functions**:
if `φ` is `C²` and plurisubharmonic on an open set `D ⊆ ℂ^n`, then `leviMatrix φ z` is
Hermitian positive semidefinite at every `z ∈ D`. -/
theorem posSemidef_leviMatrix_of_isPlurisubharmonicOn (hD : IsOpen D)
    {φ : EuclideanSpace ℂ (Fin n) → ℝ} (hφ_c2 : ContDiffOn ℝ 2 φ D)
    (hφ_psh : IsPlurisubharmonicOn (fun w ↦ (φ w : EReal)) D)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ D) : (leviMatrix φ z).PosSemidef := by
  have hre_nn := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hD hφ_c2).1 hφ_psh z hz
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_leviMatrix (hφ_c2.contDiffAt (hD.mem_nhds hz)), fun v ↦ ?_⟩
  rw [Complex.le_def, dotProduct_leviMatrix_mulVec]
  exact ⟨hre_nn (WithLp.toLp 2 v), by
    rw [TauCeti.leviForm_apply_self (hφ_c2.contDiffAt (hD.mem_nhds hz)) (WithLp.toLp 2 v)]; simp⟩

/-- The `q`-th additive compound (derivation) matrix induced by an `n × n` complex matrix `L`
on ordered `(0, q)`-multi-indices `Fin q ↪o Fin n`. -/
def additiveCompound (q : ℕ) (L : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin q ↪o Fin n) (Fin q ↪o Fin n) ℂ :=
  Matrix.of fun I J ↦ match q with
    | 0 => 0
    | _ + 1 => ∑ r : Fin _, ∑ s : Fin _,
      if removeOrderEmb I r = removeOrderEmb J s then
        (-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) * L (I r) (J s) else 0

/-- Explicit unfolding of `Complex.additiveCompound`. -/
theorem additiveCompound_def (q : ℕ) (L : Matrix (Fin n) (Fin n) ℂ) :
    additiveCompound q L = Matrix.of fun I J ↦ match q with
      | 0 => 0
      | _ + 1 => ∑ r : Fin _, ∑ s : Fin _,
        if removeOrderEmb I r = removeOrderEmb J s then
          (-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) * L (I r) (J s) else 0 := rfl

/-- The `0`-th additive compound matrix vanishes for every matrix `L`. -/
@[simp, grind =]
theorem additiveCompound_zero_deg (L : Matrix (Fin n) (Fin n) ℂ) :
    additiveCompound 0 L = 0 := by ext I J; rfl

/-- Entrywise formula for `Complex.additiveCompound (q + 1) L`. -/
@[simp, grind =]
theorem additiveCompound_succ_apply (L : Matrix (Fin n) (Fin n) ℂ)
    (I J : Fin (q + 1) ↪o Fin n) :
    additiveCompound (q + 1) L I J = ∑ r : Fin (q + 1), ∑ s : Fin (q + 1),
      if removeOrderEmb I r = removeOrderEmb J s then
        (-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) * L (I r) (J s) else 0 := rfl

/-- The `q`-th additive compound of the zero matrix vanishes. -/
@[simp, grind =]
theorem additiveCompound_zero : additiveCompound q (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  cases q with
  | zero => exact additiveCompound_zero_deg 0
  | succ q => ext I J; simp [additiveCompound_succ_apply]

/-- Additivity of `Complex.additiveCompound q` in the matrix argument. -/
theorem additiveCompound_add (L₁ L₂ : Matrix (Fin n) (Fin n) ℂ) :
    additiveCompound q (L₁ + L₂) = additiveCompound q L₁ + additiveCompound q L₂ := by
  cases q with
  | zero => simp
  | succ q =>
    ext I J; simp only [additiveCompound_succ_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring

/-- At degree `q = 1`, `additiveCompound 1 L` recovers `L` on singleton embeddings. -/
@[grind =]
theorem additiveCompound_one_deg (L : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    additiveCompound 1 L (singleOrderEmb i) (singleOrderEmb j) = L i j := by
  have h0 : removeOrderEmb (singleOrderEmb i) 0 = removeOrderEmb (singleOrderEmb j) 0 := by
    ext a; exact Fin.elim0 a
  simp [additiveCompound_succ_apply, h0]

/-- The `q`-th additive compound of the identity matrix is `(q : ℂ) • 1`. -/
@[simp, grind =]
theorem additiveCompound_one :
    additiveCompound q (1 : Matrix (Fin n) (Fin n) ℂ) = (q : ℂ) • 1 := by
  cases q with
  | zero => simp
  | succ q =>
    ext I J; simp only [additiveCompound_succ_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hIJ : I = J
    · subst hIJ
      have hterm : ∀ r s : Fin (q + 1), (if removeOrderEmb I r = removeOrderEmb I s then
            (-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) * (if I r = I s then (1 : ℂ) else 0) else 0) =
          if r = s then 1 else 0 := fun r s ↦ by
        simp only [removeOrderEmb_eq_iff_eq]
        by_cases hrs : r = s
        · subst hrs
          simp [show (-1 : ℂ) ^ ((r : ℕ) + (r : ℕ)) = 1 by rw [← two_mul, pow_mul]; norm_num]
        · simp [hrs]
      simp_rw [hterm]; simp
    · simp only [hIJ, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      split_ifs with hrem hval
      · exact absurd (eq_of_removeOrderEmb_eq_of_apply_eq hrem hval).1 hIJ
      · simp
      · rfl

/-- Hermitian symmetry of `additiveCompound q L` for Hermitian `L`. -/
theorem isHermitian_additiveCompound {L : Matrix (Fin n) (Fin n) ℂ} (hL : L.IsHermitian) :
    (additiveCompound q L).IsHermitian := by
  cases q with
  | zero => rw [additiveCompound_zero_deg]; exact Matrix.isHermitian_zero
  | succ q =>
    ext I J; simp only [Matrix.conjTranspose_apply, additiveCompound_succ_apply, RCLike.star_def,
      map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hrem : removeOrderEmb J s = removeOrderEmb I r
    · have hLji : conj (L (J s) (I r)) = L (I r) (J s) := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
          congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M (I r) (J s)) hL.eq
      simp [hrem, hLji, add_comm]
    · simp [hrem, Ne.symm hrem]

private noncomputable def contractionVec (v : (Fin (q + 1) ↪o Fin n) → ℂ) (K : Fin q ↪o Fin n)
    (j : Fin n) : ℂ :=
  ∑ I : Fin (q + 1) ↪o Fin n, ∑ r : Fin (q + 1),
    if removeOrderEmb I r = K ∧ I r = j then (-1 : ℂ) ^ (r : ℕ) * v I else 0

private lemma sum_mul_contractionVec (v : (Fin (q + 1) ↪o Fin n) → ℂ) (K : Fin q ↪o Fin n)
    (a : Fin n → ℂ) :
    ∑ j : Fin n, a j * contractionVec v K j = ∑ J : Fin (q + 1) ↪o Fin n, ∑ s : Fin (q + 1),
      if removeOrderEmb J s = K then (-1 : ℂ) ^ (s : ℕ) * a (J s) * v J else 0 := by
  simp only [contractionVec, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hK : removeOrderEmb J s = K
  · simp only [hK, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single (J s) (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
    simp only [↓reduceIte]; ring
  · simp [hK]

private lemma sum_conj_contractionVec_mul (v : (Fin (q + 1) ↪o Fin n) → ℂ) (K : Fin q ↪o Fin n)
    (b : Fin n → ℂ) :
    ∑ i : Fin n, conj (contractionVec v K i) * b i = ∑ I : Fin (q + 1) ↪o Fin n,
      ∑ r : Fin (q + 1),
        if removeOrderEmb I r = K then (-1 : ℂ) ^ (r : ℕ) * conj (v I) * b (I r) else 0 := by
  have hconj : ∀ i, conj (contractionVec v K i) = contractionVec (fun I ↦ conj (v I)) K i :=
    fun i ↦ by
      simp only [contractionVec, map_sum]
      exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
  simp_rw [hconj, mul_comm _ (b _)]
  exact (sum_mul_contractionVec (fun I ↦ conj (v I)) K b).trans <|
    Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring

/-- **Sum-of-contractions identity**: the quadratic form of `additiveCompound (q + 1) L` splits as
a sum over all `q`-tuples `K` of the quadratic form of `L` on `contractionVec v K`. -/
private theorem dotProduct_additiveCompound_succ_mulVec (L : Matrix (Fin n) (Fin n) ℂ)
    (v : (Fin (q + 1) ↪o Fin n) → ℂ) :
    star v ⬝ᵥ (additiveCompound (q + 1) L *ᵥ v) =
      ∑ K : Fin q ↪o Fin n, star (contractionVec v K) ⬝ᵥ (L *ᵥ contractionVec v K) := by
  symm
  have hK : ∀ K : Fin q ↪o Fin n, star (contractionVec v K) ⬝ᵥ (L *ᵥ contractionVec v K) =
      ∑ I : Fin (q + 1) ↪o Fin n, ∑ J : Fin (q + 1) ↪o Fin n,
        ∑ r : Fin (q + 1), ∑ s : Fin (q + 1),
          if removeOrderEmb I r = K ∧ removeOrderEmb J s = K then
            conj (v I) * ((-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) * L (I r) (J s) * v J) else 0 := fun K ↦ by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, sum_mul_contractionVec,
      sum_conj_contractionVec_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hpull : ∀ r : Fin (q + 1), (if removeOrderEmb I r = K then (-1 : ℂ) ^ (r : ℕ) *
          conj (v I) * ∑ J : Fin (q + 1) ↪o Fin n, ∑ s : Fin (q + 1),
            if removeOrderEmb J s = K then (-1 : ℂ) ^ (s : ℕ) * L (I r) (J s) * v J else 0
        else 0) = ∑ J : Fin (q + 1) ↪o Fin n, ∑ s : Fin (q + 1),
          if removeOrderEmb I r = K ∧ removeOrderEmb J s = K then
            conj (v I) * ((-1 : ℂ) ^ ((r : ℕ) + (s : ℕ)) * L (I r) (J s) * v J) else 0 := fun r ↦ by
      by_cases hIr : removeOrderEmb I r = K
      · simp only [hIr, true_and, ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun s _ ↦ by
          split_ifs <;> simp [pow_add]; ring
      · simp [hIr]
    simp_rw [hpull]; rw [Finset.sum_comm]
  simp_rw [hK]; rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, additiveCompound_succ_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hrem : removeOrderEmb I r = removeOrderEmb J s
  · rw [Finset.sum_eq_single (removeOrderEmb I r) (fun K _ hK ↦ by simp [Ne.symm hK]) (by simp)]
    simp [hrem, mul_assoc]
  · simp only [hrem, ↓reduceIte, zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    split_ifs with hc
    · exact absurd (hc.1.trans hc.2.symm) hrem
    · rfl

/-- Positive semidefiniteness transfers from `L` to `additiveCompound q L`. -/
theorem posSemidef_additiveCompound_of_posSemidef {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.PosSemidef) : (additiveCompound q L).PosSemidef := by
  cases q with
  | zero => rw [additiveCompound_zero_deg]; exact Matrix.PosSemidef.zero
  | succ q =>
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_additiveCompound hL.isHermitian, fun v ↦ ?_⟩
    rw [dotProduct_additiveCompound_succ_mulVec]
    exact Finset.sum_nonneg fun K _ ↦
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hL).2 (contractionVec v K)

/-- Positive definiteness transfers from `L` to `additiveCompound q L` for every `1 ≤ q`. -/
theorem posDef_additiveCompound_of_posDef (hq : 1 ≤ q) {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.PosDef) : (additiveCompound q L).PosDef := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_additiveCompound hL.isHermitian, fun v hv ↦ ?_⟩
  rw [dotProduct_additiveCompound_succ_mulVec]
  obtain ⟨I₀, hI₀⟩ : ∃ I₀ : Fin (q' + 1) ↪o Fin n, v I₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  let K₀ : Fin q' ↪o Fin n := removeOrderEmb I₀ 0
  have hw_ne : contractionVec v K₀ ≠ 0 := fun h0 ↦ hI₀ <| by
    have hj := congrFun h0 (I₀ 0); dsimp only [contractionVec, Pi.zero_apply] at hj
    rw [Finset.sum_eq_single I₀ (fun I _ hI ↦ Finset.sum_eq_zero fun r _ ↦ by
          split_ifs with hc; · exact absurd (eq_of_removeOrderEmb_eq_of_apply_eq hc.1 hc.2).1 hI
          · rfl) (by simp),
      Finset.sum_eq_single (0 : Fin (q' + 1)) (fun r _ hr ↦ by
          split_ifs with hc; · exact absurd (eq_of_removeOrderEmb_eq_of_apply_eq hc.1 hc.2).2 hr
          · rfl) (by simp)] at hj
    simpa [K₀] using hj
  exact Finset.sum_pos'
    (fun K _ ↦ (Matrix.posSemidef_iff_dotProduct_mulVec.mp hL.posSemidef).2 (contractionVec v K))
    ⟨K₀, Finset.mem_univ K₀, (Matrix.posDef_iff_dotProduct_mulVec.mp hL).2 hw_ne⟩

/-- The `q`-th additive compound Levi curvature matrix `A_{φ, q}(z)` of `φ : ℂ^n → ℝ` at `z`,
defined as `additiveCompound q (leviMatrix φ z)`. -/
noncomputable def compoundCurvatureMatrix (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : Matrix (Fin q ↪o Fin n) (Fin q ↪o Fin n) ℂ :=
  additiveCompound q (leviMatrix φ z)

/-- Explicit unfolding of `Complex.compoundCurvatureMatrix`. -/
theorem compoundCurvatureMatrix_def (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    compoundCurvatureMatrix (q := q) φ z = additiveCompound q (leviMatrix φ z) := rfl

/-- Entrywise evaluation of `Complex.compoundCurvatureMatrix`. -/
@[simp, grind =]
theorem compoundCurvatureMatrix_apply (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (I J : Fin q ↪o Fin n) :
    compoundCurvatureMatrix φ z I J = additiveCompound q (leviMatrix φ z) I J := rfl

/-- At degree `q = 1`, `Complex.compoundCurvatureMatrix` recovers `Complex.leviMatrix` on singleton
multi-indices. -/
@[grind =]
theorem compoundCurvatureMatrix_one_deg (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    compoundCurvatureMatrix φ z (singleOrderEmb i) (singleOrderEmb j) = leviMatrix φ z i j :=
  additiveCompound_one_deg (leviMatrix φ z) i j

/-- Explicit `(n = 3, q = 2)` entries of `compoundCurvatureMatrix` matching the classical
`3 × 3` compound Levi matrix on `ℂ³`. -/
theorem compoundCurvatureMatrix_fin3_two_entries (φ : EuclideanSpace ℂ (Fin 3) → ℝ)
    (z : EuclideanSpace ℂ (Fin 3)) :
    let e01 := pairOrderEmb (by decide : (0 : Fin 3) < 1)
    let e02 := pairOrderEmb (by decide : (0 : Fin 3) < 2)
    let e12 := pairOrderEmb (by decide : (1 : Fin 3) < 2)
    let L := leviMatrix φ z
    compoundCurvatureMatrix φ z e01 e01 = L 0 0 + L 1 1 ∧
      compoundCurvatureMatrix φ z e01 e02 = L 1 2 ∧
      compoundCurvatureMatrix φ z e01 e12 = -L 0 2 ∧
      compoundCurvatureMatrix φ z e02 e01 = L 2 1 ∧
      compoundCurvatureMatrix φ z e02 e02 = L 0 0 + L 2 2 ∧
      compoundCurvatureMatrix φ z e02 e12 = L 0 1 ∧
      compoundCurvatureMatrix φ z e12 e01 = -L 2 0 ∧
      compoundCurvatureMatrix φ z e12 e02 = L 1 0 ∧
      compoundCurvatureMatrix φ z e12 e12 = L 1 1 + L 2 2 := by
  intro e01 e02 e12 L
  have hne : ∀ {a b : Fin 3}, a ≠ b → singleOrderEmb a ≠ singleOrderEmb b :=
    fun hab h ↦ hab (singleOrderEmb_injective 3 h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [compoundCurvatureMatrix_apply, additiveCompound_succ_apply, Fin.sum_univ_two,
      e01, e02, e12, L, hne (by decide : (0 : Fin 3) ≠ 1), hne (by decide : (1 : Fin 3) ≠ 0),
      hne (by decide : (0 : Fin 3) ≠ 2), hne (by decide : (2 : Fin 3) ≠ 0),
      hne (by decide : (1 : Fin 3) ≠ 2), hne (by decide : (2 : Fin 3) ≠ 1)]

/-- `Complex.compoundCurvatureMatrix φ z` is Hermitian whenever `φ` is `C²` at `z`. -/
theorem isHermitian_compoundCurvatureMatrix {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hφ : ContDiffAt ℝ 2 φ z) :
    (compoundCurvatureMatrix (q := q) φ z).IsHermitian :=
  isHermitian_additiveCompound (isHermitian_leviMatrix hφ)

/-- Additivity of `Complex.compoundCurvatureMatrix` for `C²` weights at `z`. -/
theorem compoundCurvatureMatrix_add {φ₁ φ₂ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hφ₁ : ContDiffAt ℝ 2 φ₁ z) (hφ₂ : ContDiffAt ℝ 2 φ₂ z) :
    compoundCurvatureMatrix (q := q) (φ₁ + φ₂) z =
      compoundCurvatureMatrix (q := q) φ₁ z + compoundCurvatureMatrix (q := q) φ₂ z := by
  rw [compoundCurvatureMatrix_def, compoundCurvatureMatrix_def, compoundCurvatureMatrix_def,
    leviMatrix_add hφ₁ hφ₂, additiveCompound_add]

/-- The compound curvature matrix of the zero weight vanishes. -/
@[simp, grind =]
theorem compoundCurvatureMatrix_zero (z : EuclideanSpace ℂ (Fin n)) :
    compoundCurvatureMatrix (q := q) (0 : EuclideanSpace ℂ (Fin n) → ℝ) z = 0 := by
  rw [compoundCurvatureMatrix_def, leviMatrix_zero, additiveCompound_zero]

/-- The `q`-th compound curvature matrix of `w ↦ ‖w‖² - 1` equals `(q : ℂ) • 1`. -/
theorem compoundCurvatureMatrix_norm_sq_sub_one (z : EuclideanSpace ℂ (Fin n)) :
    compoundCurvatureMatrix (q := q) (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 - 1) z =
      (q : ℂ) • 1 := by
  rw [compoundCurvatureMatrix_def, leviMatrix_norm_sq_sub_const, additiveCompound_one]

/-- Positive semidefiniteness of `Complex.leviMatrix φ z` transfers to
`Complex.compoundCurvatureMatrix φ z`. -/
theorem posSemidef_compoundCurvatureMatrix_of_posSemidef {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hL : (leviMatrix φ z).PosSemidef) :
    (compoundCurvatureMatrix (q := q) φ z).PosSemidef :=
  posSemidef_additiveCompound_of_posSemidef hL

/-- Positive definiteness of `Complex.leviMatrix φ z` transfers to
`Complex.compoundCurvatureMatrix φ z` for every `1 ≤ q`. -/
theorem posDef_compoundCurvatureMatrix_of_posDef (hq : 1 ≤ q) {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hL : (leviMatrix φ z).PosDef) :
    (compoundCurvatureMatrix (q := q) φ z).PosDef := posDef_additiveCompound_of_posDef hq hL

/-- A weight `φ : ℂ^n → ℝ` is `q`-compound positive definite at `z ∈ ℂ^n` if its `q`-th additive
compound Levi curvature matrix `compoundCurvatureMatrix φ z` is Hermitian positive definite. -/
def IsCompoundPosDef (n q : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : Prop := (compoundCurvatureMatrix (q := q) φ z).PosDef

/-- Explicit unfolding of `Complex.IsCompoundPosDef`. -/
theorem isCompoundPosDef_def (n q : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    IsCompoundPosDef n q φ z = (compoundCurvatureMatrix (q := q) φ z).PosDef := rfl

/-- Characterization of `Complex.IsCompoundPosDef`. -/
@[simp, grind =]
theorem isCompoundPosDef_iff {φ : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)} :
    IsCompoundPosDef n q φ z ↔ (compoundCurvatureMatrix (q := q) φ z).PosDef := Iff.rfl

/-- Adding a `C²` plurisubharmonic weight `φ₂` on an open set `D` preserves `IsCompoundPosDef`. -/
theorem isCompoundPosDef_add_psh (hD : IsOpen D) {φ₁ φ₂ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ₁_c2 : ContDiffOn ℝ 2 φ₁ D) (hφ₂_c2 : ContDiffOn ℝ 2 φ₂ D)
    (hφ₂_psh : IsPlurisubharmonicOn (fun w ↦ (φ₂ w : EReal)) D)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ D) (hφ₁_pos : IsCompoundPosDef n q φ₁ z) :
    IsCompoundPosDef n q (φ₁ + φ₂) z := by
  rw [isCompoundPosDef_iff,
    compoundCurvatureMatrix_add (hφ₁_c2.contDiffAt (hD.mem_nhds hz))
      (hφ₂_c2.contDiffAt (hD.mem_nhds hz))]
  exact hφ₁_pos.add_posSemidef (posSemidef_compoundCurvatureMatrix_of_posSemidef
    (posSemidef_leviMatrix_of_isPlurisubharmonicOn hD hφ₂_c2 hφ₂_psh hz))

/-- Inverse-curvature quadratic form `Re ⟨(compoundCurvatureMatrix φ z)⁻¹ f(z), f(z)⟩` of a
Dolbeault `(0, q)`-form `f` with respect to the weight `φ` at `z`. -/
noncomputable def weightedCurvatureQuad (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (f : DolbeaultForm n q) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (star (fun I ↦ f I z) ⬝ᵥ ((compoundCurvatureMatrix φ z)⁻¹ *ᵥ (fun I ↦ f I z))).re

/-- Explicit unfolding of `Complex.weightedCurvatureQuad`. -/
theorem weightedCurvatureQuad_def (φ : EuclideanSpace ℂ (Fin n) → ℝ) (f : DolbeaultForm n q)
    (z : EuclideanSpace ℂ (Fin n)) :
    weightedCurvatureQuad φ f z =
      (star (fun I ↦ f I z) ⬝ᵥ ((compoundCurvatureMatrix φ z)⁻¹ *ᵥ (fun I ↦ f I z))).re := rfl

/-- Evaluation of `Complex.weightedCurvatureQuad`. -/
@[simp, grind =]
theorem weightedCurvatureQuad_apply (φ : EuclideanSpace ℂ (Fin n) → ℝ) (f : DolbeaultForm n q)
    (z : EuclideanSpace ℂ (Fin n)) :
    weightedCurvatureQuad φ f z =
      (star (fun I ↦ f I z) ⬝ᵥ ((compoundCurvatureMatrix φ z)⁻¹ *ᵥ (fun I ↦ f I z))).re := rfl

/-- Pointwise weighted `L²` density `(∑_I ‖f I z‖²) * exp (-φ z)` of a `(0, q)`-form `f` with
weight `φ`. -/
noncomputable def weightedL2Density (φ : EuclideanSpace ℂ (Fin n) → ℝ) (f : DolbeaultForm n q)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (∑ I : Fin q ↪o Fin n, ‖f I z‖ ^ 2) * Real.exp (-φ z)

/-- Explicit unfolding of `Complex.weightedL2Density`. -/
theorem weightedL2Density_def (φ : EuclideanSpace ℂ (Fin n) → ℝ) (f : DolbeaultForm n q)
    (z : EuclideanSpace ℂ (Fin n)) :
    weightedL2Density φ f z = (∑ I : Fin q ↪o Fin n, ‖f I z‖ ^ 2) * Real.exp (-φ z) := rfl

/-- Evaluation of `Complex.weightedL2Density`. -/
@[simp, grind =]
theorem weightedL2Density_apply (φ : EuclideanSpace ℂ (Fin n) → ℝ) (f : DolbeaultForm n q)
    (z : EuclideanSpace ℂ (Fin n)) :
    weightedL2Density φ f z = (∑ I : Fin q ↪o Fin n, ‖f I z‖ ^ 2) * Real.exp (-φ z) := rfl

/-- The weighted `L²` density of the zero Dolbeault form vanishes. -/
@[grind =]
theorem weightedL2Density_zero (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    weightedL2Density φ (0 : DolbeaultForm n q) z = 0 := by simp

/-- Nonnegativity of `Complex.weightedL2Density`. -/
theorem weightedL2Density_nonneg (φ : EuclideanSpace ℂ (Fin n) → ℝ) (f : DolbeaultForm n q)
    (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ weightedL2Density φ f z :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)

/-- Nonnegativity of `weightedCurvatureQuad` at any `q`-compound positive definite point. -/
theorem weightedCurvatureQuad_nonneg {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hφ : IsCompoundPosDef n q φ z) (f : DolbeaultForm n q) :
    0 ≤ weightedCurvatureQuad φ f z :=
  hφ.inv.posSemidef.re_dotProduct_nonneg (fun I ↦ f I z)

/-- **Additive plurisubharmonic Loewner comparison**: if `φ₁, φ₂` are `C²` on an open set `D`,
`φ₂` is plurisubharmonic on `D`, and `φ₁` is `q`-compound positive definite at `z ∈ D`, then
`weightedCurvatureQuad (φ₁ + φ₂) f z ≤ weightedCurvatureQuad φ₁ f z` via `Matrix.PosDef.inv_le_inv`.
-/
theorem weightedCurvatureQuad_add_psh_le (hD : IsOpen D) {φ₁ φ₂ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ₁_c2 : ContDiffOn ℝ 2 φ₁ D) (hφ₂_c2 : ContDiffOn ℝ 2 φ₂ D)
    (hφ₂_psh : IsPlurisubharmonicOn (fun w ↦ (φ₂ w : EReal)) D)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ D) (hφ₁_pos : IsCompoundPosDef n q φ₁ z)
    (f : DolbeaultForm n q) :
    weightedCurvatureQuad (φ₁ + φ₂) f z ≤ weightedCurvatureQuad φ₁ f z := by
  have hle : compoundCurvatureMatrix (q := q) φ₁ z ≤
      compoundCurvatureMatrix (q := q) (φ₁ + φ₂) z := by
    rw [Matrix.le_iff, compoundCurvatureMatrix_add (hφ₁_c2.contDiffAt (hD.mem_nhds hz))
      (hφ₂_c2.contDiffAt (hD.mem_nhds hz)), add_sub_cancel_left]
    exact posSemidef_compoundCurvatureMatrix_of_posSemidef
      (posSemidef_leviMatrix_of_isPlurisubharmonicOn hD hφ₂_c2 hφ₂_psh hz)
  have hdiff_nn := (Matrix.le_iff.mp (hφ₁_pos.inv_le_inv hle)).re_dotProduct_nonneg (fun I ↦ f I z)
  rw [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hdiff_nn
  exact sub_nonneg.mp hdiff_nn

private lemma contDiffOn_and_isPlurisubharmonicOn_finset_sum {ι : Type*} (s : Finset ι)
    (hD : IsOpen D) {η : ι → EuclideanSpace ℂ (Fin n) → ℝ}
    (hη_c2 : ∀ i ∈ s, ContDiffOn ℝ 2 (η i) D)
    (hη_psh : ∀ i ∈ s, IsPlurisubharmonicOn (fun w ↦ (η i w : EReal)) D) :
    ContDiffOn ℝ 2 (∑ i ∈ s, η i) D ∧
      IsPlurisubharmonicOn (fun w ↦ ((∑ i ∈ s, η i) w : EReal)) D := by
  have hsum_c2 : ContDiffOn ℝ 2 (∑ i ∈ s, η i) D := by
    rw [show (∑ i ∈ s, η i) = fun w ↦ ∑ i ∈ s, η i w by ext w; simp]
    exact ContDiffOn.sum hη_c2
  refine ⟨hsum_c2, (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hD hsum_c2).2 fun z hz v ↦ ?_⟩
  rw [TauCeti.leviForm_sum s fun i hi ↦ (hη_c2 i hi).contDiffAt (hD.mem_nhds hz),
    LinearMap.sum_apply, LinearMap.sum_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i hi ↦
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hD (hη_c2 i hi)).1 (hη_psh i hi) z hz v

/-- Adding a finite sum of `C²` plurisubharmonic weights on an open set `D` preserves
`IsCompoundPosDef`. -/
theorem isCompoundPosDef_add_sum_psh {ι : Type*} (s : Finset ι) (hD : IsOpen D)
    {φ₀ : EuclideanSpace ℂ (Fin n) → ℝ} {η : ι → EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ₀_c2 : ContDiffOn ℝ 2 φ₀ D) (hη_c2 : ∀ i ∈ s, ContDiffOn ℝ 2 (η i) D)
    (hη_psh : ∀ i ∈ s, IsPlurisubharmonicOn (fun w ↦ (η i w : EReal)) D)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ D) (hφ₀_pos : IsCompoundPosDef n q φ₀ z) :
    IsCompoundPosDef n q (φ₀ + ∑ i ∈ s, η i) z := by
  obtain ⟨hc2, hpsh⟩ := contDiffOn_and_isPlurisubharmonicOn_finset_sum s hD hη_c2 hη_psh
  exact isCompoundPosDef_add_psh hD hφ₀_c2 hc2 hpsh hz hφ₀_pos

/-- **Finite-sum plurisubharmonic Loewner comparison**: adding any finite sum of `C²`
plurisubharmonic weights on an open set `D` decreases `weightedCurvatureQuad`. -/
theorem weightedCurvatureQuad_add_sum_psh_le {ι : Type*} (s : Finset ι) (hD : IsOpen D)
    {φ₀ : EuclideanSpace ℂ (Fin n) → ℝ} {η : ι → EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ₀_c2 : ContDiffOn ℝ 2 φ₀ D) (hη_c2 : ∀ i ∈ s, ContDiffOn ℝ 2 (η i) D)
    (hη_psh : ∀ i ∈ s, IsPlurisubharmonicOn (fun w ↦ (η i w : EReal)) D)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ D) (hφ₀_pos : IsCompoundPosDef n q φ₀ z)
    (f : DolbeaultForm n q) :
    weightedCurvatureQuad (φ₀ + ∑ i ∈ s, η i) f z ≤ weightedCurvatureQuad φ₀ f z := by
  obtain ⟨hc2, hpsh⟩ := contDiffOn_and_isPlurisubharmonicOn_finset_sum s hD hη_c2 hη_psh
  exact weightedCurvatureQuad_add_psh_le hD hφ₀_c2 hc2 hpsh hz hφ₀_pos f

/-- Positive witness: the unit-ball weight `w ↦ ‖w‖² - 1` satisfies `IsCompoundPosDef n q` at
every point `z ∈ ℂ^n` for every `1 ≤ q`. -/
theorem isCompoundPosDef_norm_sq_sub_one (hq : 1 ≤ q) (z : EuclideanSpace ℂ (Fin n)) :
    IsCompoundPosDef n q (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 - 1) z := by
  rw [isCompoundPosDef_iff, compoundCurvatureMatrix_norm_sq_sub_one,
    show ((q : ℂ) • (1 : Matrix (Fin q ↪o Fin n) (Fin q ↪o Fin n) ℂ)) =
      (q : ℝ) • (1 : Matrix (Fin q ↪o Fin n) (Fin q ↪o Fin n) ℂ) by
      ext I J; simp [Complex.real_smul]]
  exact Matrix.PosDef.one.smul (Nat.cast_pos.mpr (by omega))

/-- Negative witness: the zero weight fails `IsCompoundPosDef n q` whenever `q ≤ n` (in
particular for all `1 ≤ q ≤ n`). -/
theorem not_isCompoundPosDef_zero (hqn : q ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    ¬ IsCompoundPosDef n q 0 z := by
  intro hpos
  rw [isCompoundPosDef_iff, compoundCurvatureMatrix_zero,
    Matrix.posDef_iff_dotProduct_mulVec] at hpos
  have hv : (Pi.single (Fin.castLEOrderEmb hqn) (1 : ℂ) : (Fin q ↪o Fin n) → ℂ) ≠ 0 :=
    fun h0 ↦ by have h1 := congrFun h0 (Fin.castLEOrderEmb hqn); simp at h1
  simpa using hpos.2 hv

end LeviAndCompoundCurvature

end Complex
