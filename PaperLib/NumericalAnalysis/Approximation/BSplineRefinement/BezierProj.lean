module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRefinement.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Polynomial

/-!
# Multivariate Tensor-Product B-Splines, Bézier Extraction, and Bézier Projection

Develops `n`-variate tensor-product B-splines on `EuclideanSpace ℝ (Fin n)`, partition of unity on
half-open boxes, local linear independence and coordinate-polynomial reproduction on open mesh
elements, multivariate dyadic two-scale refinement, local tensor-product Bernstein bases and
invertible inverse Bézier extraction matrices, positive-definite element `L^2` Gram matrices,
local `L^2` spline projectors, and global Bézier projection with spline reproduction and local
`L^2` stability.

## Main declarations
- `BSpline.tensorBasisOn`, `BSpline.openBox`, `BSpline.halfOpenBox`, `BSpline.TensorIndex`,
  `BSpline.CellIndex`, `BSpline.LocalIndex`, `BSpline.meshElement`
- `BSpline.sum_tensorBasisOn_eq_one`, `BSpline.linearIndependent_tensorBasisOn_meshElement`,
  `BSpline.existsUnique_prod_poly_eq_sum_tensorBasisOn_meshElement`
- `BSpline.tensorRefineCoeff`, `BSpline.tensorBasisOn_eq_sum_tensorRefineCoeff`,
  `BSpline.tensorRefineCoeff_pos_iff`, `BSpline.tensorRefineCoeff_unique`
- `BSpline.localBernstein1D`, `BSpline.localBernsteinOn`, `BSpline.bezierInvExtraction1D`,
  `BSpline.bezierInvExtractionMatrix`, `BSpline.bezierInvExtractionMatrix_isUnit`
- `BSpline.localGramMatrix`, `BSpline.localGramMatrix_posDef`, `BSpline.localL2ProjCoeff`,
  `BSpline.localL2Proj`, `BSpline.localL2ProjCoeff_repro`, `BSpline.local_l2_stability_localL2Proj`
- `BSpline.bezierAvgWeight`, `BSpline.bezierProjCoeff`, `BSpline.bezierProj`,
  `BSpline.bezierProjCoeff_repro`, `BSpline.bezierProj_repro`, `BSpline.abs_bezierProjCoeff_le`,
  `BSpline.local_l2_stability_bezierProj`

## References

* Kevin Dijkstra, Deepesh Toshniwal, *A characterization of linear independence of THB-splines
  in $\mathbb{R}^n$ and application to B\'ezier projection*, arXiv:2310.16537 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory Polynomial
open scoped BigOperators Matrix Polynomial

namespace BSpline

section Multivariate

variable {n : ℕ} {k : Fin n → ℕ → ℝ} {p m : Fin n → ℕ} {a b : Fin n → ℝ}

/-- Multivariate tensor-product B-spline basis function `∏ i, basis (k i) (p i) (j i) (x i)` on
  `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def tensorBasisOn (k : Fin n → ℕ → ℝ) (p : Fin n → ℕ) (j : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∏ i : Fin n, basis (k i) (p i) (j i) (x i)

theorem tensorBasisOn_def (k : Fin n → ℕ → ℝ) (p j : Fin n → ℕ) :
    tensorBasisOn k p j = fun x ↦ ∏ i : Fin n, basis (k i) (p i) (j i) (x i) := rfl

@[simp, grind =] theorem tensorBasisOn_apply (k : Fin n → ℕ → ℝ) (p j : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tensorBasisOn k p j x = ∏ i : Fin n, basis (k i) (p i) (j i) (x i) := rfl

/-- Axis-aligned open hyperrectangle `{x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}` in `EuclideanSpace ℝ
  (Fin n)`. -/
def openBox (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}

theorem openBox_def (a b : Fin n → ℝ) :
    openBox a b = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (a i) (b i)} := rfl

@[simp, grind =] theorem mem_openBox {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openBox a b ↔ ∀ i, a i < x i ∧ x i < b i := Iff.rfl

/-- Axis-aligned half-open hyperrectangle `{x | ∀ i, x i ∈ Set.Ico (a i) (b i)}` in
  `EuclideanSpace ℝ (Fin n)`. -/
def halfOpenBox (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Ico (a i) (b i)}

theorem halfOpenBox_def (a b : Fin n → ℝ) :
    halfOpenBox a b = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ico (a i) (b i)} := rfl

@[simp, grind =] theorem mem_halfOpenBox {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfOpenBox a b ↔ ∀ i, a i ≤ x i ∧ x i < b i := Iff.rfl

/-- Multi-index type `∀ i : Fin n, Fin (numBasis (p i) (m i))` for active tensor-product
  B-splines. -/
abbrev TensorIndex (p m : Fin n → ℕ) : Type := ∀ i : Fin n, Fin (numBasis (p i) (m i))

/-- Multi-index type `∀ i : Fin n, Fin (numSpans (p i) (m i))` for active Cartesian knot cells. -/
abbrev CellIndex (p m : Fin n → ℕ) : Type := ∀ i : Fin n, Fin (numSpans (p i) (m i))

/-- Local multi-index type `∀ i : Fin n, Fin (p i + 1)` for the `(p_i + 1)` active B-splines on
  a single cell. -/
abbrev LocalIndex (p : Fin n → ℕ) : Type := ∀ i : Fin n, Fin (p i + 1)

/-- Open Cartesian mesh cell `∏ i, (k_i (p_i + e_i), k_i (p_i + e_i + 1))` indexed by `e :
  CellIndex p m`. -/
def meshElement (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (e : CellIndex p m) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  openBox (fun i ↦ k i (p i + (e i).val)) (fun i ↦ k i (p i + (e i).val + 1))

theorem meshElement_def (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (e : CellIndex p m) :
    meshElement k p m e =
      openBox (fun i ↦ k i (p i + (e i).val)) (fun i ↦ k i (p i + (e i).val + 1)) := rfl

/-- Pointwise nonnegativity of multivariate tensor-product B-splines for monotone knot
  sequences. -/
theorem tensorBasisOn_nonneg (hk : ∀ i, Monotone (k i)) (p j : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ tensorBasisOn k p j x :=
  Finset.prod_nonneg fun i _ ↦ basis_nonneg (hk i) (p i) (j i) (x i)

/-- Pointwise upper bound `tensorBasisOn k p j x ≤ 1` for monotone knot sequences. -/
theorem tensorBasisOn_le_one (hk : ∀ i, Monotone (k i)) (p j : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : tensorBasisOn k p j x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ basis_nonneg (hk i) (p i) (j i) (x i))
    (fun i _ ↦ basis_le_one (hk i) (p i) (j i) (x i))

/-- Partition of unity `∑ j, tensorBasisOn k p j x = 1` on the half-open box `halfOpenBox a b`. -/
theorem sum_tensorBasisOn_eq_one (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfOpenBox a b) :
    ∑ j : TensorIndex p m, tensorBasisOn k p (fun i ↦ (j i).val) x = 1 := by
  simp_rw [tensorBasisOn_apply]
  rw [← Fintype.prod_sum (fun (i : Fin n) (r : Fin (numBasis (p i) (m i))) ↦
    basis (k i) (p i) r.val (x i))]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hmi := (hk i).two_mul_le
  have hsum := sum_basis_fin_eq_one (hk i).monotone (p := p i) (n := numBasis (p i) (m i) - 1)
    (by rw [numBasis_def]; omega) (x := x i) (by
      rw [(hk i).left_clamped le_rfl, (hk i).right_clamped (by rw [numBasis_def]; omega)]
      exact hx i)
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ basis (k i) (p i) r (x i))] at hsum ⊢
  rwa [show numBasis (p i) (m i) - 1 + 1 = numBasis (p i) (m i) by rw [numBasis_def]; omega] at hsum

private lemma basis_eq_zero_at_simple_left {k : ℕ → ℝ} {p m j : ℕ} {a b : ℝ}
    (hk : IsSimpleOpenKnot k p m a b) (hp : 1 ≤ p) (hj : p < j) (hj_lt : j < m - p - 1) :
    basis k p j (k j) = 0 := by
  have hm := hk.two_mul_le
  have hlt : k j < k (j + 1) := hk.strictMonoOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [basis_succ_apply, sub_self, zero_div, zero_mul, ite_self, zero_add,
    basis_eq_zero_of_lt hk.monotone hlt, mul_zero, ite_self]

/-- Strict positivity characterization `0 < tensorBasisOn k p j x ↔ ∀ i, x i ∈ Ioo (k i (j i))
  (k i (j i + p i + 1))`. -/
theorem tensorBasisOn_pos_iff (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (hp : ∀ i, 1 ≤ p i) (j : TensorIndex p m) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openBox a b) :
    0 < tensorBasisOn k p (fun i ↦ (j i).val) x ↔
      ∀ i, k i (j i).val < x i ∧ x i < k i ((j i).val + p i + 1) := by
  refine ⟨fun hpos i ↦ ?_, fun h ↦ Finset.prod_pos fun i _ ↦
    basis_pos_on_Ioo_of_monotone (hk i).monotone (h i)⟩
  have hne : basis (k i) (p i) (j i).val (x i) ≠ 0 := fun h0 ↦
    hpos.ne' (Finset.prod_eq_zero (mem_univ i) h0)
  have hmem := mem_Ico_of_basis_ne_zero (hk i).monotone hne
  refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, hmem.2⟩
  rcases le_or_gt (j i).val (p i) with hjp | hjp
  · rw [(hk i).left_clamped hjp] at heq; linarith [(hx i).1]
  · exact hne (heq ▸ basis_eq_zero_at_simple_left (hk i) (hp i) hjp (j i).isLt)

/-- Measurability of axis-aligned open boxes in `EuclideanSpace ℝ (Fin n)`. -/
theorem measurableSet_openBox (a b : Fin n → ℝ) : MeasurableSet (openBox a b) := by
  rw [show openBox a b = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Set.Ioo (a i) (b i) by ext x; simp [openBox]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage (EuclideanSpace.proj i).continuous.measurable

/-- Borel measurability of multivariate tensor-product B-splines. -/
theorem measurable_tensorBasisOn (k : Fin n → ℕ → ℝ) (p j : Fin n → ℕ) :
    Measurable (tensorBasisOn k p j) :=
  Finset.measurable_prod univ fun i _ ↦
    (measurable_basis (k i) (p i) (j i)).comp (EuclideanSpace.proj i).continuous.measurable

private lemma indicator_openBox_prod (a b : Fin n → ℝ) (f : Fin n → ℝ → ℝ) :
    (openBox a b).indicator (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i, f i (x i)) =
      (fun y : Fin n → ℝ ↦ ∏ i, (Set.Ioo (a i) (b i)).indicator (f i) (y i)) ∘ WithLp.ofLp := by
  ext x; by_cases hx : x ∈ openBox a b
  · rw [Set.indicator_of_mem hx, Function.comp_apply]
    exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i) _).symm
  · rw [Set.indicator_of_notMem hx, Function.comp_apply]
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact (Finset.prod_eq_zero (mem_univ i)
      (Set.indicator_of_notMem (s := Set.Ioo (a i) (b i)) hi (f i))).symm

private lemma integral_openBox_prod_eq (hab : ∀ i, a i ≤ b i) (f : Fin n → ℝ → ℝ) :
    ∫ x in openBox a b, (∏ i : Fin n, f i (x i)) = ∏ i : Fin n, ∫ t in a i..b i, f i t := by
  rw [← integral_indicator (measurableSet_openBox a b), indicator_openBox_prod]
  have hcomp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
    (g := fun y : Fin n → ℝ ↦ ∏ i, (Set.Ioo (a i) (b i)).indicator (f i) (y i))
  change ∫ x, (fun y : Fin n → ℝ ↦ ∏ i, (Set.Ioo (a i) (b i)).indicator (f i) (y i))
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm x) = _
  rw [hcomp, integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (hab i),
      setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma integrableOn_openBox_prod {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (f i) (Set.Ioo (a i) (b i)) volume) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i, f i (x i)) (openBox a b) volume := by
  rw [← integrable_indicator_iff (measurableSet_openBox a b), indicator_openBox_prod]
  exact (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_of_integrable
    (Integrable.fintype_prod fun i ↦ (integrable_indicator_iff measurableSet_Ioo).mpr (hf i))

/-- Integrability of `tensorBasisOn` on any bounded open box. -/
theorem integrableOn_tensorBasisOn (hk : ∀ i, Monotone (k i)) (p j : Fin n → ℕ) (a b : Fin n → ℝ) :
    IntegrableOn (tensorBasisOn k p j) (openBox a b) volume :=
  integrableOn_openBox_prod fun i ↦
    (intervalIntegrable_basis (hk i) (p i) (j i) (a i) (b i)).1.mono_set Set.Ioo_subset_Ioc_self

/-- Fubini factorization of the integral of `tensorBasisOn` over an open box into univariate
  integrals. -/
theorem integral_tensorBasisOn_eq_prod (p j : Fin n → ℕ) (hab : ∀ i, a i ≤ b i) :
    ∫ x in openBox a b, tensorBasisOn k p j x =
      ∏ i : Fin n, ∫ t in a i..b i, basis (k i) (p i) (j i) t :=
  integral_openBox_prod_eq hab (fun i ↦ basis (k i) (p i) (j i))

/-- Strict positivity of the integral of an active `tensorBasisOn` over the global open box
  `openBox a b`. -/
theorem integral_tensorBasisOn_pos (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (j : TensorIndex p m) : 0 < ∫ x in openBox a b, tensorBasisOn k p (fun i ↦ (j i).val) x := by
  rw [integral_tensorBasisOn_eq_prod _ _ (fun i ↦ (hk i).lt_endpoints.le)]
  exact Finset.prod_pos fun i _ ↦ integral_basis_pos (hk i) (j i).isLt

/-- Tensor-product preservation of local linear independence of function families on open boxes. -/
theorem linearIndependent_prod_openBox {d : ℕ} {I : Fin d → Type} [∀ i, Finite (I i)]
    {u v : Fin d → ℝ} {φ : ∀ i, I i → ℝ → ℝ}
    (hli : ∀ i, LinearIndependent ℝ (fun (r : I i) (t : Set.Ioo (u i) (v i)) ↦ φ i r t.val)) :
    LinearIndependent ℝ (fun (r : ∀ i, I i) (x : openBox u v) ↦ ∏ i, φ i (r i) (x.val i)) := by
  induction d with
  | zero =>
    have : ∀ i, Fintype (I i) := fun i ↦ Fin.elim0 i
    rw [Fintype.linearIndependent_iff]; intro c hc r
    have hx0 := congr_fun hc ⟨0, fun i ↦ Fin.elim0 i⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hx0
    rwa [Fintype.sum_subsingleton _ r] at hx0
  | succ d ih =>
    have hft : ∀ i, Fintype (I i) := fun i ↦ Fintype.ofFinite (I i)
    rw [Fintype.linearIndependent_iff]; intro c hc r
    have hli' := ih (I := fun i : Fin d ↦ I i.succ) (u := fun i ↦ u i.succ)
      (v := fun i ↦ v i.succ) (φ := fun i ↦ φ i.succ) (fun i ↦ hli i.succ)
    have hfor_t₀ (t₀ : Set.Ioo (u 0) (v 0)) : ∀ r' : ∀ i : Fin d, I i.succ,
        ∑ r0 : I 0, c (Fin.cons r0 r') * φ 0 r0 t₀.val = 0 :=
      Fintype.linearIndependent_iff.mp hli' _ (by
        ext ⟨y, hy⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        let x : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.cons t₀.val (fun i ↦ y i))
        have hx0 := congr_fun hc ⟨x, fun i ↦ Fin.cases (by simp [x]) (by simpa [x] using hy ·) i⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx0
        let e0 : (∀ i : Fin (d + 1), I i) ≃ I 0 × (∀ i : Fin d, I i.succ) :=
          { toFun := fun s ↦ (s 0, fun i ↦ s i.succ), invFun := fun p ↦ Fin.cons p.1 p.2,
            left_inv := fun s ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i,
            right_inv := fun _ ↦ by ext <;> rfl }
        rw [← hx0, Fintype.sum_equiv e0 _
          (fun p ↦ c (Fin.cons p.1 p.2) * (φ 0 p.1 t₀.val * ∏ i : Fin d, φ i.succ (p.2 i) (y i)))
          fun s ↦ by
            have hcons : Fin.cons (s 0) (fun i : Fin d ↦ s i.succ) = s := e0.left_inv s
            rw [Fin.prod_univ_succ]; dsimp only [e0, Equiv.coe_fn_mk, x]
            rw [hcons]; simp only [Fin.cons_zero, Fin.cons_succ],
          Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hc0 := Fintype.linearIndependent_iff.mp (hli 0) (fun r0 ↦ c (Fin.cons r0 (r ·.succ)))
      (by ext t₀; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hfor_t₀ t₀ _) (r 0)
    rwa [show Fin.cons (r 0) (fun i : Fin d ↦ r i.succ) = r by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i] at hc0

/-- Local linear independence of the `∏ i, (p i + 1)` active tensor-product B-splines on
  `meshElement k p m e`. -/
theorem linearIndependent_tensorBasisOn_meshElement
    (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i)) (e : CellIndex p m) :
    LinearIndependent ℝ (fun (r : LocalIndex p) (x : meshElement k p m e) ↦
      tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x.val) :=
  linearIndependent_prod_openBox (I := fun i ↦ Fin (p i + 1))
    (u := fun i ↦ k i (p i + (e i).val)) (v := fun i ↦ k i (p i + (e i).val + 1))
    (φ := fun i r t ↦ basis (k i) (p i) ((e i).val + r.val) t) fun i ↦ by
    simpa [show p i + (e i).val - p i = (e i).val by omega] using
      linearIndependent_basis_on_Ioo (hk i).monotone (p := p i) (q := p i + (e i).val)
        (Nat.le_add_right _ _) ((hk i).strictMono_span (e i).isLt)

/-- Unique representation of tensor-product coordinate polynomials on `meshElement k p m e` in
  the local B-spline basis. -/
theorem existsUnique_prod_poly_eq_sum_tensorBasisOn_meshElement
    (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i)) (e : CellIndex p m)
    {P : Fin n → ℝ[X]} (hP : ∀ i, (P i).natDegree ≤ p i) :
    ∃! c : LocalIndex p → ℝ, ∀ x ∈ meshElement k p m e,
      (∏ i : Fin n, (P i).eval (x i)) =
        ∑ r : LocalIndex p, c r * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x := by
  have hex (i : Fin n) : ∃ c : Fin (p i + 1) → ℝ, ∀ t ∈ Set.Ioo (k i (p i + (e i).val))
      (k i (p i + (e i).val + 1)),
      (P i).eval t = ∑ r : Fin (p i + 1), c r * basis (k i) (p i) ((e i).val + r.val) t := by
    obtain ⟨c, hc, _⟩ := existsUnique_poly_eq_sum_basis_on_Ioo (hk i).monotone
      (p := p i) (q := p i + (e i).val) (Nat.le_add_right _ _) ((hk i).strictMono_span (e i).isLt)
      (hP i)
    exact ⟨c, by simpa [show p i + (e i).val - p i = (e i).val by omega] using hc⟩
  choose ci hci using hex; let c₀ : LocalIndex p → ℝ := fun r ↦ ∏ i : Fin n, ci i (r i)
  have hc₀ : ∀ x ∈ meshElement k p m e, (∏ i : Fin n, (P i).eval (x i)) =
      ∑ r : LocalIndex p, c₀ r * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x := by
    intro x hx
    calc ∏ i : Fin n, (P i).eval (x i)
        = ∏ i : Fin n, ∑ r : Fin (p i + 1), ci i r * basis (k i) (p i) ((e i).val + r.val) (x i) :=
          Finset.prod_congr rfl fun i _ ↦ hci i (x i) (hx i)
      _ = ∑ r : LocalIndex p, ∏ i : Fin n,
            (ci i (r i) * basis (k i) (p i) ((e i).val + (r i).val) (x i)) := Fintype.prod_sum _
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib, tensorBasisOn_apply]
  refine ⟨c₀, hc₀, fun c hc ↦ funext fun r ↦ sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (linearIndependent_tensorBasisOn_meshElement hk e)
      (fun s ↦ c s - c₀ s) (by
        ext ⟨x, hx⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          sub_mul, Finset.sum_sub_distrib]; rw [← hc x hx, ← hc₀ x hx, sub_self]) r)⟩

/-- Multivariate dyadic two-scale refinement coefficient `∏ i, refineCoeff (k i) (p i) (m i) (j
  i) (q i)`. -/
noncomputable def tensorRefineCoeff (k : Fin n → ℕ → ℝ) (p m j q : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, refineCoeff (k i) (p i) (m i) (j i) (q i)

theorem tensorRefineCoeff_def (k : Fin n → ℕ → ℝ) (p m j q : Fin n → ℕ) :
    tensorRefineCoeff k p m j q = ∏ i : Fin n, refineCoeff (k i) (p i) (m i) (j i) (q i) := rfl

/-- Nonnegativity of multivariate dyadic refinement coefficients. -/
theorem tensorRefineCoeff_nonneg (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (j : TensorIndex p m) (q : Fin n → ℕ) : 0 ≤ tensorRefineCoeff k p m (fun i ↦ (j i).val) q :=
  Finset.prod_nonneg fun i _ ↦ refineCoeff_nonneg (hk i) (j i).isLt (q i)

/-- Multivariate two-scale refinement identity expanding a coarse tensor-product B-spline in the
  dyadically bisected basis. -/
theorem tensorBasisOn_eq_sum_tensorRefineCoeff
    (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i)) (j : TensorIndex p m)
    (x : EuclideanSpace ℝ (Fin n)) :
    tensorBasisOn k p (fun i ↦ (j i).val) x =
      ∑ q : TensorIndex p (fun i ↦ m i + (m i - 2 * p i - 1)),
        tensorRefineCoeff k p m (fun i ↦ (j i).val) (fun i ↦ (q i).val) *
          tensorBasisOn (fun i ↦ bisectKnot (k i) (p i) (m i)) p (fun i ↦ (q i).val) x := by
  calc tensorBasisOn k p (fun i ↦ (j i).val) x
      = ∏ i : Fin n, ∑ q : Fin (numBasis (p i) (m i + (m i - 2 * p i - 1))),
          refineCoeff (k i) (p i) (m i) (j i).val q.val *
            basis (bisectKnot (k i) (p i) (m i)) (p i) q.val (x i) := by
        rw [tensorBasisOn_apply]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [basis_eq_sum_refineCoeff (hk i) (j i).isLt (x i),
          ← Fin.sum_univ_eq_sum_range (fun q ↦ refineCoeff (k i) (p i) (m i) (j i).val q *
            basis (bisectKnot (k i) (p i) (m i)) (p i) q (x i))]; rfl
    _ = ∑ q : TensorIndex p (fun i ↦ m i + (m i - 2 * p i - 1)),
          ∏ i : Fin n, (refineCoeff (k i) (p i) (m i) (j i).val (q i).val *
            basis (bisectKnot (k i) (p i) (m i)) (p i) (q i).val (x i)) := Fintype.prod_sum _
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.prod_mul_distrib, tensorRefineCoeff_def, tensorBasisOn_apply]

/-- Support-containment characterization of `0 < tensorRefineCoeff k p m j q`. -/
theorem tensorRefineCoeff_pos_iff (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (j : TensorIndex p m) (q : Fin n → ℕ) :
    0 < tensorRefineCoeff k p m (fun i ↦ (j i).val) q ↔
      ∀ i, 0 < refineCoeff (k i) (p i) (m i) (j i).val (q i) :=
  ⟨fun hpos i ↦ (refineCoeff_nonneg (hk i) (j i).isLt (q i)).eq_or_lt.elim (fun h0 ↦ by
    rw [tensorRefineCoeff_def, Finset.prod_eq_zero (mem_univ i) h0.symm] at hpos
    exact absurd hpos (lt_irrefl 0)) id, fun h ↦ Finset.prod_pos fun i _ ↦ h i⟩

/-- Index bound `e i + r i < numBasis (p i) (m i)` for local basis indices on cell `e`. -/
theorem local_add_lt_numBasis (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (e : CellIndex p m) (r : LocalIndex p) (i : Fin n) :
    (e i).val + (r i).val < numBasis (p i) (m i) := by
  have hm := (hk i).two_mul_le; have he : (e i).val < m i - 2 * p i - 1 := (e i).isLt
  have hr : (r i).val < p i + 1 := (r i).isLt; rw [numBasis_def]; omega

/-- Localization of a global tensor-product spline sum to the `LocalIndex p` basis functions
  active on `meshElement k p m e`. -/
theorem sum_tensor_eq_local_on_meshElement
    (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i)) (e : CellIndex p m)
    (c : TensorIndex p m → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ meshElement k p m e) :
    ∑ s : TensorIndex p m, c s * tensorBasisOn k p (fun i ↦ (s i).val) x =
      ∑ r : LocalIndex p, c (fun i ↦ ⟨(e i).val + (r i).val, local_add_lt_numBasis hk e r i⟩) *
        tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x := by
  let emb : LocalIndex p → TensorIndex p m :=
    fun r i ↦ ⟨(e i).val + (r i).val, local_add_lt_numBasis hk e r i⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ by
    ext i; have := congrArg (fun f ↦ (f i).val) h; dsimp [emb] at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun s _ hs ↦ by
      by_contra hne; have htb := right_ne_zero_of_mul hne
      have hact (i : Fin n) : (e i).val ≤ (s i).val ∧ (s i).val ≤ (e i).val + p i := by
        have hm_i := mem_activeSpanIndices_of_basis_ne_zero (hk i).monotone ⟨(hx i).1.le, (hx i).2⟩
          fun h0 ↦ htb (Finset.prod_eq_zero (mem_univ i) h0)
        rw [mem_activeSpanIndices] at hm_i; dsimp only at hm_i; omega
      exact hs (mem_image.mpr ⟨fun i ↦ ⟨(s i).val - (e i).val, by have := hact i; omega⟩,
        mem_univ _, by ext i; dsimp [emb]; have := hact i; omega⟩)),
    Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]

/-- Uniqueness of multivariate dyadic refinement coefficients on `openBox a b`. -/
theorem tensorRefineCoeff_unique (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (j : TensorIndex p m) (c : TensorIndex p (fun i ↦ m i + (m i - 2 * p i - 1)) → ℝ)
    (heq : ∀ x ∈ openBox a b, tensorBasisOn k p (fun i ↦ (j i).val) x =
      ∑ q : TensorIndex p (fun i ↦ m i + (m i - 2 * p i - 1)),
        c q * tensorBasisOn (fun i ↦ bisectKnot (k i) (p i) (m i)) p (fun i ↦ (q i).val) x) :
    ∀ q, c q = tensorRefineCoeff k p m (fun i ↦ (j i).val) (fun i ↦ (q i).val) := by
  let k' := fun i ↦ bisectKnot (k i) (p i) (m i); let m' := fun i ↦ m i + (m i - 2 * p i - 1)
  have hk' : ∀ i, IsSimpleOpenKnot (k' i) (p i) (m' i) (a i) (b i) :=
    fun i ↦ isSimpleOpenKnot_bisectKnot (hk i)
  intro q
  let e : CellIndex p m' := fun i ↦ ⟨min (q i).val (numSpans (p i) (m' i) - 1), by
    have := (hk' i).numSpans_pos; omega⟩
  have hq_act (i : Fin n) : (e i).val ≤ (q i).val ∧ (q i).val ≤ (e i).val + p i := by
    have h1 := (hk' i).two_mul_le; have h2 : (q i).val < m' i - p i - 1 := (q i).isLt
    dsimp [e]; rw [numSpans_def]; omega
  let r₀ : LocalIndex p := fun i ↦ ⟨(q i).val - (e i).val, by have := hq_act i; omega⟩
  have hzero := Fintype.linearIndependent_iff.mp (linearIndependent_tensorBasisOn_meshElement hk' e)
    (fun r ↦ c (fun i ↦ ⟨(e i).val + (r i).val, local_add_lt_numBasis hk' e r i⟩) -
      tensorRefineCoeff k p m (fun i ↦ (j i).val) (fun i ↦ (e i).val + (r i).val)) (by
      ext ⟨x, hx⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hx_ab : x ∈ openBox a b := fun i ↦
        ⟨((hk' i).mem_Icc (p i + (e i).val)).1.trans_lt (hx i).1,
          (hx i).2.trans_le ((hk' i).mem_Icc (p i + (e i).val + 1)).2⟩
      have hdiff_all : ∑ s : TensorIndex p m',
          (c s - tensorRefineCoeff k p m (fun i ↦ (j i).val) (fun i ↦ (s i).val)) *
            tensorBasisOn k' p (fun i ↦ (s i).val) x = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [← heq x hx_ab, ← tensorBasisOn_eq_sum_tensorRefineCoeff hk j x, sub_self]
      rwa [sum_tensor_eq_local_on_meshElement hk' e _ hx] at hdiff_all) r₀
  rw [show (fun i ↦ (⟨(e i).val + (r₀ i).val, local_add_lt_numBasis hk' e r₀ i⟩ :
      Fin (numBasis (p i) (m' i)))) = q by ext i; dsimp [r₀]; have := hq_act i; omega,
    show (fun i ↦ (e i).val + (r₀ i).val) = fun i ↦ (q i).val by
      ext i; dsimp [r₀]; have := hq_act i; omega] at hzero
  exact sub_eq_zero.mp hzero

/-- Univariate Bernstein basis polynomial of degree `p` and index `r` rescaled to `[u, v]`. -/
noncomputable def localBernstein1D (p r : ℕ) (u v t : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ p r).eval ((t - u) / (v - u))

theorem localBernstein1D_def (p r : ℕ) (u v t : ℝ) :
    localBernstein1D p r u v t = (bernsteinPolynomial ℝ p r).eval ((t - u) / (v - u)) := rfl

@[simp, grind =] theorem localBernstein1D_apply (p r : ℕ) (u v t : ℝ) :
    localBernstein1D p r u v t = (bernsteinPolynomial ℝ p r).eval ((t - u) / (v - u)) := rfl

/-- Multivariate tensor-product Bernstein polynomial basis function on `meshElement k p m e`. -/
noncomputable def localBernsteinOn (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ)
    (e : CellIndex p m) (r : LocalIndex p) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, localBernstein1D (p i) (r i).val (k i (p i + (e i).val))
    (k i (p i + (e i).val + 1)) (x i)

theorem localBernsteinOn_def (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (e : CellIndex p m)
    (r : LocalIndex p) (x : EuclideanSpace ℝ (Fin n)) : localBernsteinOn k p m e r x =
      ∏ i : Fin n, localBernstein1D (p i) (r i).val (k i (p i + (e i).val))
        (k i (p i + (e i).val + 1)) (x i) := rfl

@[simp, grind =] theorem localBernsteinOn_apply (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ)
    (e : CellIndex p m) (r : LocalIndex p) (x : EuclideanSpace ℝ (Fin n)) :
    localBernsteinOn k p m e r x = ∏ i : Fin n, localBernstein1D (p i) (r i).val
      (k i (p i + (e i).val)) (k i (p i + (e i).val + 1)) (x i) := rfl

/-- Nonnegativity of `localBernsteinOn` on the closure of `meshElement k p m e`. -/
theorem localBernsteinOn_nonneg (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (e : CellIndex p m) (r : LocalIndex p) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ meshElement k p m e) : 0 ≤ localBernsteinOn k p m e r x := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  have hden := sub_pos.mpr ((hk i).strictMono_span (e i).isLt)
  have hτ0 : 0 ≤ (x i - k i (p i + (e i).val)) /
      (k i (p i + (e i).val + 1) - k i (p i + (e i).val)) :=
    div_nonneg (sub_nonneg.mpr (hx i).1.le) hden.le
  have hτ1 : 0 ≤ 1 - (x i - k i (p i + (e i).val)) /
      (k i (p i + (e i).val + 1) - k i (p i + (e i).val)) := by
    rw [sub_nonneg, div_le_one hden]; linarith [(hx i).2]
  rw [localBernstein1D_apply, bernsteinPolynomial]
  simp only [eval_mul, eval_pow, eval_natCast, eval_sub, eval_one, eval_X]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hτ0 _)) (pow_nonneg hτ1 _)

/-- Partition of unity `∑ r, localBernsteinOn k p m e r x = 1` on `meshElement k p m e`. -/
theorem sum_localBernsteinOn_eq_one (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ)
    (e : CellIndex p m) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ r : LocalIndex p, localBernsteinOn k p m e r x = 1 := by
  simp_rw [localBernsteinOn_apply]
  rw [← Fintype.prod_sum (fun (i : Fin n) (r : Fin (p i + 1)) ↦
    localBernstein1D (p i) r.val (k i (p i + (e i).val)) (k i (p i + (e i).val + 1)) (x i))]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp_rw [localBernstein1D_apply]
  rw [← eval_finsetSum, Fin.sum_univ_eq_sum_range (fun r ↦ bernsteinPolynomial ℝ (p i) r),
    bernsteinPolynomial.sum, eval_one]

private lemma natDegree_bernstein_comp (p r : ℕ) (u v : ℝ) :
    ((bernsteinPolynomial ℝ p r).comp
      (Polynomial.C (1 / (v - u)) * (Polynomial.X - Polynomial.C u))).natDegree ≤ p := by
  have hdegB : (bernsteinPolynomial ℝ p r).natDegree ≤ p := by
    rw [bernsteinPolynomial]; by_cases hr : r ≤ p
    · have h1 : ((p.choose r : ℝ[X]) * X ^ r).natDegree ≤ r :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have h2 : ((1 - X : ℝ[X]) ^ (p - r)).natDegree ≤ p - r :=
        Polynomial.natDegree_pow_le.trans (by
          have : (1 - X : ℝ[X]).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
          nlinarith)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hr)]; simp
  have hdegL : (Polynomial.C (1 / (v - u)) * (Polynomial.X - Polynomial.C u)).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by simp)
  exact Polynomial.natDegree_comp_le.trans (by nlinarith)

private lemma linearIndependent_bernstein_real (p : ℕ) :
    LinearIndependent ℝ (fun r : Fin (p + 1) ↦ bernsteinPolynomial ℝ p r.val) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum_d (m : ℕ) (s : Finset (Fin (p + 1))) (g : Fin (p + 1) → ℝ[X]) :
      derivative^[m] (∑ i ∈ s, g i) = ∑ i ∈ s, derivative^[m] (g i) := by
    induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]
  have hsmul_d (m : ℕ) (α : ℝ) (Q : ℝ[X]) : derivative^[m] (α • Q) = α • derivative^[m] Q := by
    induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih]
  have hzero : ∀ d ≤ p + 1, ∀ r : Fin (p + 1), r.val < d → c r = 0 := by
    intro d hd; induction d with
    | zero => intro r hr; omega
    | succ d ih =>
      intro r hr; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | hEq
      · exact ih (by omega) r hlt
      · have hderiv := congrArg (fun Q : ℝ[X] ↦ (derivative^[d] Q).eval 0) hc
        rw [hsum_d, eval_finsetSum, show (derivative^[d] (0 : ℝ[X])).eval 0 = 0 by
          induction d with | zero => simp | succ _ ih0 => simp [Function.iterate_succ_apply'],
          Finset.sum_eq_single r (fun i _ hi ↦ by
            rw [hsmul_d, eval_smul, smul_eq_mul]
            rcases lt_or_gt_of_ne (fun h ↦ hi (Fin.ext h)) with _ | _
            · rw [ih (by omega) i (by omega), zero_mul]
            · rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt ℝ p (by omega),
                mul_zero]) (fun h ↦ absurd (mem_univ r) h),
          hsmul_d, eval_smul, smul_eq_mul, hEq] at hderiv
        exact (mul_eq_zero.mp hderiv).resolve_right
          (bernsteinPolynomial.iterate_derivative_at_0_ne_zero ℝ p d (by omega))
  exact fun r ↦ hzero (p + 1) le_rfl r r.isLt

/-- Univariate inverse Bézier extraction matrix expressing local Bernstein polynomials in the
  local B-spline basis. -/
noncomputable def bezierInvExtraction1D (k : ℕ → ℝ) (p e : ℕ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun r s ↦ deBoorFixDual k p (e + r.val) (k (p + e))
    ((bernsteinPolynomial ℝ p s.val).comp
      (Polynomial.C (1 / (k (p + e + 1) - k (p + e))) * (Polynomial.X - Polynomial.C (k (p + e)))))

theorem bezierInvExtraction1D_def (k : ℕ → ℝ) (p e : ℕ) (r s : Fin (p + 1)) :
    bezierInvExtraction1D k p e r s = deBoorFixDual k p (e + r.val) (k (p + e))
      ((bernsteinPolynomial ℝ p s.val).comp (Polynomial.C (1 / (k (p + e + 1) - k (p + e))) *
        (Polynomial.X - Polynomial.C (k (p + e))))) := rfl

/-- Multivariate Kronecker-product inverse Bézier extraction matrix on `meshElement k p m e`. -/
noncomputable def bezierInvExtractionMatrix (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ)
    (e : CellIndex p m) : Matrix (LocalIndex p) (LocalIndex p) ℝ :=
  Matrix.of fun r s ↦ ∏ i : Fin n, bezierInvExtraction1D (k i) (p i) (e i).val (r i) (s i)

theorem bezierInvExtractionMatrix_def (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ)
    (e : CellIndex p m) (r s : LocalIndex p) : bezierInvExtractionMatrix k p m e r s =
      ∏ i : Fin n, bezierInvExtraction1D (k i) (p i) (e i).val (r i) (s i) := rfl

/-- Change-of-basis identity expanding `localBernsteinOn` in terms of
  `bezierInvExtractionMatrix` and active B-splines. -/
theorem localBernsteinOn_eq_sum_bezierInvExtraction
    (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i)) (e : CellIndex p m)
    (s : LocalIndex p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ meshElement k p m e) :
    localBernsteinOn k p m e s x = ∑ r : LocalIndex p,
      bezierInvExtractionMatrix k p m e r s *
        tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x := by
  have h1d (i : Fin n) :
      localBernstein1D (p i) (s i).val (k i (p i + (e i).val)) (k i (p i + (e i).val + 1)) (x i) =
        ∑ r : Fin (p i + 1), bezierInvExtraction1D (k i) (p i) (e i).val r (s i) *
          basis (k i) (p i) ((e i).val + r.val) (x i) := by
    let u := k i (p i + (e i).val); let v := k i (p i + (e i).val + 1)
    let L : ℝ[X] := Polynomial.C (1 / (v - u)) * (Polynomial.X - Polynomial.C u)
    have hrepro := congrArg (Polynomial.eval (x i))
      (sum_deBoorFixDual_mul_basisPoly (hk i).monotone (p := p i) (q := p i + (e i).val)
        (Nat.le_add_right _ _) ((hk i).strictMono_span (e i).isLt) u
        (natDegree_bernstein_comp (p i) (s i).val u v))
    simp only [eval_finsetSum, eval_mul, eval_C] at hrepro
    have hbij := sum_fin_eq_activeSpan (p := p i) (q := p i + (e i).val) (Nat.le_add_right _ _)
      (fun idx ↦ deBoorFixDual (k i) (p i) idx u ((bernsteinPolynomial ℝ (p i) (s i).val).comp L) *
        basis (k i) (p i) idx (x i))
    simp only [show p i + (e i).val - p i = (e i).val by omega] at hbij
    calc localBernstein1D (p i) (s i).val u v (x i)
        = ((bernsteinPolynomial ℝ (p i) (s i).val).comp L).eval (x i) := by
          simp only [localBernstein1D, Polynomial.eval_comp, L, eval_mul, eval_C, eval_sub, eval_X]
          congr 1; ring
      _ = ∑ idx ∈ activeSpanIndices (p i) (p i + (e i).val),
            deBoorFixDual (k i) (p i) idx u ((bernsteinPolynomial ℝ (p i) (s i).val).comp L) *
              basis (k i) (p i) idx (x i) := hrepro.symm.trans (Finset.sum_congr rfl fun idx _ ↦ by
            rw [basis_eq_eval_basisPoly (fun j ↦ (le_or_gt j (p i + (e i).val)).imp
              ((hk i).monotone ·) ((hk i).monotone ·)) (p i) idx (hx i)])
      _ = _ := hbij.symm.trans (Finset.sum_congr rfl fun _ _ ↦ by rw [bezierInvExtraction1D_def])
  calc localBernsteinOn k p m e s x
      = ∏ i : Fin n, ∑ r : Fin (p i + 1), bezierInvExtraction1D (k i) (p i) (e i).val r (s i) *
          basis (k i) (p i) ((e i).val + r.val) (x i) := Finset.prod_congr rfl fun i _ ↦ h1d i
    _ = ∑ r : LocalIndex p, ∏ i : Fin n, (bezierInvExtraction1D (k i) (p i) (e i).val (r i) (s i) *
          basis (k i) (p i) ((e i).val + (r i).val) (x i)) := Fintype.prod_sum _
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.prod_mul_distrib, bezierInvExtractionMatrix_def, tensorBasisOn_apply]

/-- Invertibility of `bezierInvExtractionMatrix` on every active cell `e`. -/
theorem bezierInvExtractionMatrix_isUnit (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (e : CellIndex p m) : IsUnit (bezierInvExtractionMatrix k p m e) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hvan (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ meshElement k p m e) :
      ∑ s : LocalIndex p, v s * localBernsteinOn k p m e s x = 0 := by
    calc ∑ s : LocalIndex p, v s * localBernsteinOn k p m e s x
        = ∑ s : LocalIndex p, ∑ r : LocalIndex p, (bezierInvExtractionMatrix k p m e r s * v s) *
            tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [localBernsteinOn_eq_sum_bezierInvExtraction hk e s hx, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ r : LocalIndex p, (bezierInvExtractionMatrix k p m e *ᵥ v) r *
            tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, Matrix.mulVec, dotProduct]
      _ = 0 := by simp [hv0]
  have hli_bern : LinearIndependent ℝ (fun (s : LocalIndex p) (x : meshElement k p m e) ↦
      localBernsteinOn k p m e s x.val) :=
    linearIndependent_prod_openBox (I := fun i ↦ Fin (p i + 1))
      (u := fun i ↦ k i (p i + (e i).val)) (v := fun i ↦ k i (p i + (e i).val + 1))
      (φ := fun i r t ↦ localBernstein1D (p i) r.val (k i (p i + (e i).val))
        (k i (p i + (e i).val + 1)) t) fun i ↦ by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hlt := (hk i).strictMono_span (e i).isLt
      refine Fintype.linearIndependent_iff.mp (linearIndependent_bernstein_real (p i)) c
        (Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite zero_lt_one).mono fun τ hτ ↦ ?_))
      let t := k i (p i + (e i).val) + τ * (k i (p i + (e i).val + 1) - k i (p i + (e i).val))
      have hratio : (t - k i (p i + (e i).val)) /
          (k i (p i + (e i).val + 1) - k i (p i + (e i).val)) = τ := by
        dsimp [t]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.mpr hlt).ne']
      have h0 := congr_fun hc ⟨t, ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        localBernstein1D, hratio] at h0
      simpa only [Set.mem_ofPred_eq, eval_finsetSum, eval_smul, smul_eq_mul, eval_zero] using h0
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli_bern v (by
    ext ⟨x, hx⟩; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hvan x hx)))

/-- Element-level `L^2` Gram matrix of the active tensor-product B-splines on `meshElement k p m
  e`. -/
noncomputable def localGramMatrix (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (e : CellIndex p m) :
    Matrix (LocalIndex p) (LocalIndex p) ℝ :=
  Matrix.of fun r s ↦ ∫ x in meshElement k p m e,
    tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x *
      tensorBasisOn k p (fun i ↦ (e i).val + (s i).val) x

theorem localGramMatrix_def (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (e : CellIndex p m)
    (r s : LocalIndex p) : localGramMatrix k p m e r s = ∫ x in meshElement k p m e,
      tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x *
        tensorBasisOn k p (fun i ↦ (e i).val + (s i).val) x := rfl

/-- Finiteness of the Lebesgue volume of `meshElement k p m e`. -/
theorem volume_meshElement_lt_top (k : Fin n → ℕ → ℝ) (e : CellIndex p m) :
    volume (meshElement k p m e) < ⊤ := by
  have hpre : meshElement k p m e = (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) ⁻¹'
      Set.univ.pi (fun i ↦ Set.Ioo (k i (p i + (e i).val)) (k i (p i + (e i).val + 1))) := by
    ext x; simp [meshElement, openBox, Set.mem_pi]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  exact ENNReal.prod_lt_top fun i _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top

private lemma integrableOn_prod_basis (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (e : CellIndex p m) (r s : LocalIndex p) :
    IntegrableOn (fun x ↦ tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x *
      tensorBasisOn k p (fun i ↦ (e i).val + (s i).val) x) (meshElement k p m e) volume := by
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦
      tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x *
        tensorBasisOn k p (fun i ↦ (e i).val + (s i).val) x) =
      fun x ↦ ∏ i : Fin n, (basis (k i) (p i) ((e i).val + (r i).val) (x i) *
        basis (k i) (p i) ((e i).val + (s i).val) (x i)) by
      ext x; simp [tensorBasisOn_apply, Finset.prod_mul_distrib], meshElement_def]
  refine integrableOn_openBox_prod fun i ↦ IntegrableOn.of_bound measure_Ioo_lt_top
    (((measurable_basis (k i) (p i) _).mul (measurable_basis (k i) (p i) _)).aestronglyMeasurable
      (μ := volume)).restrict 1 (Filter.Eventually.of_forall fun t ↦ by
      change |basis (k i) (p i) ((e i).val + (r i).val) t *
        basis (k i) (p i) ((e i).val + (s i).val) t| ≤ 1
      rw [abs_mul, abs_of_nonneg (basis_nonneg (hk i).monotone _ _ _),
        abs_of_nonneg (basis_nonneg (hk i).monotone _ _ _)]
      nlinarith [basis_nonneg (hk i).monotone (p i) ((e i).val + (r i).val) t,
        basis_le_one (hk i).monotone (p i) ((e i).val + (r i).val) t,
        basis_nonneg (hk i).monotone (p i) ((e i).val + (s i).val) t,
        basis_le_one (hk i).monotone (p i) ((e i).val + (s i).val) t])

private lemma sq_sum_local_eq (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (e : CellIndex p m)
    (c : LocalIndex p → ℝ) :
    (fun x ↦ (∑ r : LocalIndex p, c r * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x) ^ 2) =
      fun x ↦ ∑ r : LocalIndex p, ∑ s : LocalIndex p, (c r * c s) *
        (tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x *
          tensorBasisOn k p (fun i ↦ (e i).val + (s i).val) x) := by
  ext x; rw [sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_sq_local_comb (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (e : CellIndex p m) (c : LocalIndex p → ℝ) :
    ∫ x in meshElement k p m e,
        (∑ r : LocalIndex p, c r * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x) ^ 2 =
      ∑ r : LocalIndex p, c r * (localGramMatrix k p m e *ᵥ c) r := by
  rw [sq_sum_local_eq, integral_finsetSum univ fun r _ ↦ integrable_finsetSum univ fun s _ ↦
      (integrableOn_prod_basis hk e r s).const_mul _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum univ fun s _ ↦ (integrableOn_prod_basis hk e r s).const_mul _,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul, localGramMatrix_def]; ring

/-- Symmetric positive definiteness of `localGramMatrix k p m e`. -/
theorem localGramMatrix_posDef (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (e : CellIndex p m) : (localGramMatrix k p m e).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext r s; simp [Matrix.conjTranspose_apply, localGramMatrix_def, mul_comm], ?_⟩
  intro c hc
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ∑ r : LocalIndex p, c r * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x
  rw [show star c ⬝ᵥ localGramMatrix k p m e *ᵥ c = ∫ x in meshElement k p m e, g x ^ 2 by
    rw [integral_sq_local_comb hk e c]; rfl]
  obtain ⟨x₀, hx₀, hgx₀⟩ : ∃ x₀ ∈ meshElement k p m e, g x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hc (funext (Fintype.linearIndependent_iff.mp
      (linearIndependent_tensorBasisOn_meshElement hk e) c (by
        ext ⟨x, hx⟩; simpa [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall x hx)))
  have hg_cont : ContinuousOn (fun x ↦ g x ^ 2) (meshElement k p m e) :=
    (continuousOn_finsetSum univ fun r _ ↦ continuousOn_const.mul
      (continuousOn_finsetProd univ fun i _ ↦
        ((basisPoly (k i) (k i (p i + (e i).val)) (k i (p i + (e i).val + 1)) (p i)
          ((e i).val + (r i).val)).continuous.continuousOn.congr fun t ht ↦
            basis_eq_eval_basisPoly (fun u ↦ (le_or_gt u (p i + (e i).val)).imp ((hk i).monotone ·)
              ((hk i).monotone ·)) (p i) _ ht).comp
          (EuclideanSpace.proj i).continuous.continuousOn
          (fun _ (hx : _ ∈ meshElement k p m e) ↦ hx i))).pow 2
  have hopen : IsOpen (meshElement k p m e) := by
    rw [show meshElement k p m e = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
        Set.Ioo (k i (p i + (e i).val)) (k i (p i + (e i).val + 1)) by
      ext x; simp [meshElement, openBox]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hg_int : IntegrableOn (fun x ↦ g x ^ 2) (meshElement k p m e) volume := by
    rw [show (fun x ↦ g x ^ 2) = _ from sq_sum_local_eq k p m e c]
    exact integrable_finsetSum univ fun r _ ↦ integrable_finsetSum univ fun s _ ↦
      (integrableOn_prod_basis hk e r s).const_mul _
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hg_int).mpr <|
    lt_of_lt_of_le ((hg_cont.isOpen_inter_preimage hopen isOpen_Ioi).measure_pos volume
      ⟨x₀, hx₀, sq_pos_of_ne_zero hgx₀⟩) (measure_mono fun _ hx ↦ ⟨ne_of_gt hx.2, hx.1⟩)

/-- Element-level `L^2` projection coefficients onto the active B-spline basis on `meshElement k
  p m e`. -/
noncomputable def localL2ProjCoeff (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (e : CellIndex p m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : LocalIndex p → ℝ :=
  (localGramMatrix k p m e)⁻¹ *ᵥ fun r : LocalIndex p ↦
    ∫ x in meshElement k p m e, f x * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x

theorem localL2ProjCoeff_def (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (e : CellIndex p m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    localL2ProjCoeff k p m e f = (localGramMatrix k p m e)⁻¹ *ᵥ fun r : LocalIndex p ↦
      ∫ x in meshElement k p m e, f x * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x := rfl

/-- Element-level `L^2` spline projection operator `Π^e` on `meshElement k p m e`. -/
noncomputable def localL2Proj (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (e : CellIndex p m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ r : LocalIndex p,
    localL2ProjCoeff k p m e f r * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x

theorem localL2Proj_def (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (e : CellIndex p m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : localL2Proj k p m e f = fun x ↦ ∑ r : LocalIndex p,
      localL2ProjCoeff k p m e f r * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x := rfl

@[simp, grind =] theorem localL2Proj_apply (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ)
    (e : CellIndex p m) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    localL2Proj k p m e f x = ∑ r : LocalIndex p,
      localL2ProjCoeff k p m e f r * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x := rfl

/-- Exact reproduction of local B-spline coefficients by `localL2ProjCoeff` on `meshElement k p
  m e`. -/
theorem localL2ProjCoeff_repro (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (e : CellIndex p m) (c : LocalIndex p → ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ x ∈ meshElement k p m e,
      f x = ∑ s : LocalIndex p, c s * tensorBasisOn k p (fun i ↦ (e i).val + (s i).val) x) :
    localL2ProjCoeff k p m e f = c := by
  have hG_unit := (Matrix.isUnit_iff_isUnit_det _).mp (localGramMatrix_posDef hk e).isUnit
  have hrhs : (fun r : LocalIndex p ↦
      ∫ x in meshElement k p m e, f x * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x) =
      localGramMatrix k p m e *ᵥ c := by
    ext r
    have hcongr : ∫ x in meshElement k p m e,
        f x * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x =
      ∫ x in meshElement k p m e,
        ∑ s : LocalIndex p, c s * (tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x *
          tensorBasisOn k p (fun i ↦ (e i).val + (s i).val) x) :=
      setIntegral_congr_fun (measurableSet_openBox _ _) fun x hx ↦ by
        rw [hf x hx, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr, integral_finsetSum univ fun s _ ↦ (integrableOn_prod_basis hk e r s).const_mul _]
    simp only [Matrix.mulVec, dotProduct, localGramMatrix_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, mul_comm]
  rw [localL2ProjCoeff_def, hrhs, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hG_unit, Matrix.one_mulVec]

/-- Element-level `L^2` contractivity `∫ (Π^e f)^2 ≤ ∫ f^2` on `meshElement k p m e`. -/
theorem local_l2_stability_localL2Proj (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (e : CellIndex p m) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict (meshElement k p m e))) :
    ∫ x in meshElement k p m e, localL2Proj k p m e f x ^ 2 ≤
      ∫ x in meshElement k p m e, f x ^ 2 := by
  let c := localL2ProjCoeff k p m e f; let g := localL2Proj k p m e f
  have hG_unit := (Matrix.isUnit_iff_isUnit_det _).mp (localGramMatrix_posDef hk e).isUnit
  have hGc : localGramMatrix k p m e *ᵥ c = fun r : LocalIndex p ↦
      ∫ x in meshElement k p m e, f x * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x := by
    dsimp [c, localL2ProjCoeff]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG_unit, Matrix.one_mulVec]
  have hfin : IsFiniteMeasure (volume.restrict (meshElement k p m e)) :=
    ⟨by simpa using volume_meshElement_lt_top k e⟩
  have hbasis_memLp (r : LocalIndex p) :
      MemLp (tensorBasisOn k p (fun i ↦ (e i).val + (r i).val)) 2
        (volume.restrict (meshElement k p m e)) :=
    MemLp.of_bound ((measurable_tensorBasisOn k p _).aestronglyMeasurable (μ := volume)).restrict 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (tensorBasisOn_nonneg (fun i ↦ (hk i).monotone) _ _ _)]
        exact tensorBasisOn_le_one (fun i ↦ (hk i).monotone) _ _ _)
  have hg_memLp : MemLp g 2 (volume.restrict (meshElement k p m e)) :=
    memLp_finsetSum univ fun r _ ↦ (hbasis_memLp r).const_mul (c r)
  have hfg_int : Integrable (fun x ↦ f x * g x) (volume.restrict (meshElement k p m e)) :=
    hf.integrable_mul hg_memLp
  have hgg_int : Integrable (fun x ↦ g x ^ 2) (volume.restrict (meshElement k p m e)) := by
    have hmul : Integrable (fun x ↦ g x * g x) (volume.restrict (meshElement k p m e)) :=
      hg_memLp.integrable_mul hg_memLp
    simpa only [sq] using hmul
  have hff_int : Integrable (fun x ↦ f x ^ 2) (volume.restrict (meshElement k p m e)) := by
    have hmul : Integrable (fun x ↦ f x * f x) (volume.restrict (meshElement k p m e)) :=
      hf.integrable_mul hf
    simpa only [sq] using hmul
  have horth : ∫ x in meshElement k p m e, g x ^ 2 = ∫ x in meshElement k p m e, f x * g x := by
    have hrew : (fun x ↦ f x * g x) = fun x ↦ ∑ r : LocalIndex p,
        c r * (f x * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x) := by
      ext x; change f x * ∑ r : LocalIndex p, _ = _
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_term (r : LocalIndex p) :
        Integrable (fun x ↦ c r * (f x * tensorBasisOn k p (fun i ↦ (e i).val + (r i).val) x))
          (volume.restrict (meshElement k p m e)) :=
      (hf.integrable_mul (hbasis_memLp r)).const_mul (c r)
    rw [show ∫ x in meshElement k p m e, g x ^ 2 = _ from integral_sq_local_comb hk e c,
      hrew, integral_finsetSum univ fun r _ ↦ hint_term r]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [congr_fun hGc r, integral_const_mul]
  have hnonneg : 0 ≤ ∫ x in meshElement k p m e, (f x - g x) ^ 2 :=
    setIntegral_nonneg (measurableSet_openBox _ _) fun _ _ ↦ sq_nonneg _
  have hexp : ∫ x in meshElement k p m e, (f x - g x) ^ 2 =
      (∫ x in meshElement k p m e, f x ^ 2) - 2 * (∫ x in meshElement k p m e, f x * g x) +
        ∫ x in meshElement k p m e, g x ^ 2 := by
    rw [show (fun x ↦ (f x - g x) ^ 2) = fun x ↦ (f x ^ 2 - 2 * (f x * g x)) + g x ^ 2 by
        ext x; ring,
      integral_add (f := fun x ↦ f x ^ 2 - 2 * (f x * g x)) (g := fun x ↦ g x ^ 2)
        (hff_int.sub (hfg_int.const_mul 2)) hgg_int,
      integral_sub (f := fun x ↦ f x ^ 2) (g := fun x ↦ 2 * (f x * g x))
        hff_int (hfg_int.const_mul 2), integral_const_mul]
  linarith

/-- Volume-integral averaging weight `ω_j^e = (∫_{Ω^e} B_j) / (∫_Ω B_j)` for Bézier projection. -/
noncomputable def bezierAvgWeight (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ)
    (a b : Fin n → ℝ) (j : TensorIndex p m) (e : CellIndex p m) : ℝ :=
  (∫ x in meshElement k p m e, tensorBasisOn k p (fun i ↦ (j i).val) x) /
    (∫ x in openBox a b, tensorBasisOn k p (fun i ↦ (j i).val) x)

theorem bezierAvgWeight_def (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ)
    (a b : Fin n → ℝ) (j : TensorIndex p m) (e : CellIndex p m) :
    bezierAvgWeight k p m a b j e =
      (∫ x in meshElement k p m e, tensorBasisOn k p (fun i ↦ (j i).val) x) /
        (∫ x in openBox a b, tensorBasisOn k p (fun i ↦ (j i).val) x) := rfl

/-- Nonnegativity of the Bézier projection averaging weights `bezierAvgWeight`. -/
theorem bezierAvgWeight_nonneg (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (j : TensorIndex p m) (e : CellIndex p m) : 0 ≤ bezierAvgWeight k p m a b j e :=
  div_nonneg (setIntegral_nonneg (measurableSet_openBox _ _) fun x _ ↦
    tensorBasisOn_nonneg (fun i ↦ (hk i).monotone) _ _ x) (integral_tensorBasisOn_pos hk j).le

/-- Convex-combination normalization `∑ e, bezierAvgWeight k p m j e = 1`. -/
theorem sum_bezierAvgWeight_eq_one (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (j : TensorIndex p m) : ∑ e : CellIndex p m, bezierAvgWeight k p m a b j e = 1 := by
  simp_rw [bezierAvgWeight_def, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (integral_tensorBasisOn_pos hk j).ne',
    integral_tensorBasisOn_eq_prod _ _ (fun i ↦ (hk i).lt_endpoints.le)]
  have hsum_elem : ∑ e : CellIndex p m,
      ∫ x in meshElement k p m e, tensorBasisOn k p (fun i ↦ (j i).val) x =
      ∏ i : Fin n, ∑ c : Fin (numSpans (p i) (m i)),
        ∫ t in k i (p i + c.val)..k i (p i + c.val + 1), basis (k i) (p i) (j i).val t := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun e _ ↦
      integral_tensorBasisOn_eq_prod _ _ (fun i ↦ ((hk i).strictMono_span (e i).isLt).le)
  rw [hsum_elem]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun c ↦
    ∫ t in k i (p i + c)..k i (p i + c + 1), basis (k i) (p i) (j i).val t)]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := basis (k i) (p i) (j i).val) (a := fun r ↦ k i (p i + r)) (n := numSpans (p i) (m i))
    fun _ _ ↦ intervalIntegrable_basis (hk i).monotone (p i) (j i).val _ _
  have hm_i := (hk i).two_mul_le
  rwa [show k i (p i + 0) = a i by simpa using (hk i).left_clamped le_rfl,
    (hk i).right_clamped (by rw [numSpans_def]; omega)] at hadj

/-- Vanishing of `bezierAvgWeight k p m j e` when `j` is not among the active indices on `e`. -/
theorem bezierAvgWeight_eq_zero_of_not_active
    (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i)) {j : TensorIndex p m}
    {e : CellIndex p m} (hnot : ¬ ∀ i, (e i).val ≤ (j i).val ∧ (j i).val ≤ (e i).val + p i) :
    bezierAvgWeight k p m a b j e = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  rw [bezierAvgWeight_def, meshElement_def,
    integral_tensorBasisOn_eq_prod _ _ (fun r ↦ ((hk r).strictMono_span (e r).isLt).le)]
  have h0 : ∫ t in k i (p i + (e i).val)..k i (p i + (e i).val + 1),
      basis (k i) (p i) (j i).val t = 0 := by
    rw [intervalIntegral.integral_of_le ((hk i).strictMono_span (e i).isLt).le,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    by_contra hne
    have hact := mem_activeSpanIndices_of_basis_ne_zero (hk i).monotone ⟨ht.1.le, ht.2⟩ hne
    rw [mem_activeSpanIndices] at hact; omega
  rw [Finset.prod_eq_zero (mem_univ i) h0, zero_div]

/-- Global Bézier projection functional `c_j(f)` obtained by convex-averaging local element
  `L^2` projections. -/
noncomputable def bezierProjCoeff (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ)
    (a b : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (j : TensorIndex p m) : ℝ :=
  ∑ e : CellIndex p m,
    if h : ∀ i, (e i).val ≤ (j i).val ∧ (j i).val ≤ (e i).val + p i then
      bezierAvgWeight k p m a b j e *
        localL2ProjCoeff k p m e f (fun i ↦ ⟨(j i).val - (e i).val, by have := h i; omega⟩)
    else 0

theorem bezierProjCoeff_def (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ)
    (a b : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (j : TensorIndex p m) :
    bezierProjCoeff k p m a b f j = ∑ e : CellIndex p m,
      if h : ∀ i, (e i).val ≤ (j i).val ∧ (j i).val ≤ (e i).val + p i then
        bezierAvgWeight k p m a b j e *
          localL2ProjCoeff k p m e f (fun i ↦ ⟨(j i).val - (e i).val, by have := h i; omega⟩)
      else 0 := rfl

/-- Global multivariate Bézier projection operator `Π_BP f = ∑ j, bezierProjCoeff k p m a b f j
  • B_j`. -/
noncomputable def bezierProj (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (a b : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : TensorIndex p m, bezierProjCoeff k p m a b f j * tensorBasisOn k p (fun i ↦ (j i).val) x

theorem bezierProj_def (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (a b : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : bezierProj k p m a b f = fun x ↦
      ∑ j : TensorIndex p m,
        bezierProjCoeff k p m a b f j * tensorBasisOn k p (fun i ↦ (j i).val) x := rfl

@[simp, grind =] theorem bezierProj_apply (k : Fin n → ℕ → ℝ) (p m : Fin n → ℕ) (a b : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bezierProj k p m a b f x = ∑ j : TensorIndex p m,
      bezierProjCoeff k p m a b f j * tensorBasisOn k p (fun i ↦ (j i).val) x := rfl

/-- Exact coefficient reproduction `bezierProjCoeff k p m a b S j = c j` for every global
  tensor-product spline `S`. -/
theorem bezierProjCoeff_repro (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (c : TensorIndex p m → ℝ) :
    bezierProjCoeff k p m a b
      (fun x ↦ ∑ j : TensorIndex p m, c j * tensorBasisOn k p (fun i ↦ (j i).val) x) = c := by
  ext j; rw [bezierProjCoeff_def]
  have hterm (e : CellIndex p m) :
      (if h : ∀ i, (e i).val ≤ (j i).val ∧ (j i).val ≤ (e i).val + p i then
        bezierAvgWeight k p m a b j e *
          localL2ProjCoeff k p m e
            (fun x ↦ ∑ s : TensorIndex p m, c s * tensorBasisOn k p (fun i ↦ (s i).val) x)
            (fun i ↦ ⟨(j i).val - (e i).val, by have := h i; omega⟩)
      else 0) = bezierAvgWeight k p m a b j e * c j := by
    split_ifs with h
    · congr 1
      let c_loc : LocalIndex p → ℝ :=
        fun r ↦ c (fun i ↦ ⟨(e i).val + (r i).val, local_add_lt_numBasis hk e r i⟩)
      rw [localL2ProjCoeff_repro hk e c_loc fun x hx ↦
        sum_tensor_eq_local_on_meshElement hk e c hx]
      dsimp [c_loc]; congr 1; ext i; exact Nat.add_sub_of_le (h i).1
    · rw [bezierAvgWeight_eq_zero_of_not_active hk h, zero_mul]
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e, ← Finset.sum_mul,
    sum_bezierAvgWeight_eq_one hk j, one_mul]

/-- Spline reproduction `bezierProj k p m a b S x = S x` for every global tensor-product spline
  `S`. -/
theorem bezierProj_repro (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (c : TensorIndex p m → ℝ) :
    bezierProj k p m a b
      (fun x ↦ ∑ j : TensorIndex p m, c j * tensorBasisOn k p (fun i ↦ (j i).val) x) =
      fun x ↦ ∑ j : TensorIndex p m, c j * tensorBasisOn k p (fun i ↦ (j i).val) x := by
  ext x; rw [bezierProj_apply, bezierProjCoeff_repro hk c]

/-- Uniform coefficient stability `|bezierProjCoeff f j| ≤ M` from elementwise local bounds
  `|localL2ProjCoeff f r| ≤ M`. -/
theorem abs_bezierProjCoeff_le (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (j : TensorIndex p m) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (e : CellIndex p m) (h : ∀ i, (e i).val ≤ (j i).val ∧ (j i).val ≤ (e i).val + p i),
      |localL2ProjCoeff k p m e f (fun i ↦ ⟨(j i).val - (e i).val, by have := h i; omega⟩)| ≤ M) :
    |bezierProjCoeff k p m a b f j| ≤ M := by
  rw [bezierProjCoeff_def]
  calc |∑ e : CellIndex p m, _|
      ≤ ∑ e : CellIndex p m, bezierAvgWeight k p m a b j e * M :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ by
          split_ifs with h
          · rw [abs_mul, abs_of_nonneg (bezierAvgWeight_nonneg hk j e)]
            exact mul_le_mul_of_nonneg_left (hbound e h) (bezierAvgWeight_nonneg hk j e)
          · rw [abs_zero]; exact mul_nonneg (bezierAvgWeight_nonneg hk j e) hM)
    _ = M := by rw [← Finset.sum_mul, sum_bezierAvgWeight_eq_one hk j, one_mul]

/-- Local `L^2` stability of `bezierProj` on `meshElement k p m e` from local projection bounds. -/
theorem local_l2_stability_bezierProj (hk : ∀ i, IsSimpleOpenKnot (k i) (p i) (m i) (a i) (b i))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (e : CellIndex p m) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (j : TensorIndex p m) (e' : CellIndex p m)
      (h : ∀ i, (e' i).val ≤ (j i).val ∧ (j i).val ≤ (e' i).val + p i),
      |localL2ProjCoeff k p m e' f (fun i ↦ ⟨(j i).val - (e' i).val, by have := h i; omega⟩)| ≤ M) :
    (∀ x ∈ halfOpenBox a b, |bezierProj k p m a b f x| ≤ M) ∧
      ∫ x in meshElement k p m e, bezierProj k p m a b f x ^ 2 ≤
        M ^ 2 * (volume (meshElement k p m e)).toReal := by
  have hpt : ∀ x ∈ halfOpenBox a b, |bezierProj k p m a b f x| ≤ M := fun x hx ↦ by
    rw [bezierProj_apply]
    calc |∑ j : TensorIndex p m, _|
        ≤ ∑ j : TensorIndex p m, M * tensorBasisOn k p (fun i ↦ (j i).val) x :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (tensorBasisOn_nonneg (fun i ↦ (hk i).monotone) _ _ _)]
            exact mul_le_mul_of_nonneg_right (abs_bezierProjCoeff_le hk f j hM (hbound j))
              (tensorBasisOn_nonneg (fun i ↦ (hk i).monotone) _ _ _))
      _ = M := by rw [← Finset.mul_sum, sum_tensorBasisOn_eq_one hk hx, mul_one]
  refine ⟨hpt, ?_⟩
  have hvol := volume_meshElement_lt_top k e
  have hsq_bd : ∀ x ∈ meshElement k p m e, bezierProj k p m a b f x ^ 2 ≤ M ^ 2 := fun x hx ↦ by
    have hx_ab : x ∈ halfOpenBox a b := fun i ↦
      ⟨((hk i).mem_Icc (p i + (e i).val)).1.trans (hx i).1.le,
        (hx i).2.trans_le ((hk i).mem_Icc (p i + (e i).val + 1)).2⟩
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx_ab) 2
  have hint_sq : IntegrableOn (fun x ↦ bezierProj k p m a b f x ^ 2)
      (meshElement k p m e) volume :=
    IntegrableOn.of_bound hvol (((Finset.measurable_sum univ fun j _ ↦ measurable_const.mul
      (measurable_tensorBasisOn k p (fun i ↦ (j i).val))).pow_const 2).aestronglyMeasurable
      (μ := volume)).restrict (M ^ 2) (by
        filter_upwards [ae_restrict_mem (measurableSet_openBox _ _)] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_bd x hx)
  simpa [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] using
    setIntegral_mono_on hint_sq (integrableOn_const hvol.ne (C := M ^ 2))
      (measurableSet_openBox _ _) hsq_bd

end Multivariate

end BSpline
