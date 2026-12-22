module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Geometry.Convex.ConvexSpace.Topology

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Fisher–Rao Riemannian Metric and Manifold Structure on Finite Probability Simplices

Intrinsic differential and Riemannian foundations of the open finite probability simplex
`OpenProbSimplex`, including its zero-sum tangent space `simplexTangent`, global coordinate charts,
analytic Mathlib manifold structure (`ChartedSpace` and `IsManifold (𝓡 k) ω`), Fisher–Rao inner
product `fisherRaoInner`, parametric Fisher information matrix `paramFisherMatrix`, Bartlett's
second-order identity, and closed-form coordinate metric, inverse, and volume density formulas.

## Main declarations

* `InformationTheory.ProbSimplex`, `InformationTheory.OpenProbSimplex`,
  `InformationTheory.uniformOpenProbSimplex`: closed and open finite probability simplices.
* `InformationTheory.simplexTangent`, `InformationTheory.tangentBasisVec`,
  `InformationTheory.tangentBasis`, `InformationTheory.simplexTangent_finrank`: zero-sum tangent
  subspace, coordinate tangent basis, and dimension `n - 1`.
* `InformationTheory.OpenChartDomain`, `InformationTheory.simplexChartFun`,
  `InformationTheory.simplexChart`, `InformationTheory.openSimplexCoordProj`,
  `InformationTheory.isOpenEmbedding_openSimplexCoordProj`,
  `InformationTheory.instChartedSpaceOpenProbSimplex`,
  `InformationTheory.instIsManifoldOpenProbSimplex`, `InformationTheory.openSimplexTangentEquiv`,
  `InformationTheory.mvfderiv_openProbSimplex_weights_apply`: charts, analytic manifold structure,
  and tangent-space equivalence.
* `InformationTheory.fisherRaoInner`, `InformationTheory.fisherRaoBilin`,
  `InformationTheory.FisherRaoTangent`, `InformationTheory.paramScore`,
  `InformationTheory.paramFisherMatrix`, `InformationTheory.fisherRaoInner_fderiv_eq_paramFisher`,
  `InformationTheory.posSemidef_paramFisherMatrix`,
  `InformationTheory.posDef_paramFisherMatrix_iff_injective`,
  `InformationTheory.bartlett_identity`, `InformationTheory.fisherRaoCoordMatrix`,
  `InformationTheory.fisherRaoCoordInvMatrix`, `InformationTheory.det_fisherRaoCoordMatrix`,
  `InformationTheory.sqrt_det_fisherRaoCoordMatrix`: Fisher–Rao metric, Fisher matrix, Bartlett's
  identity, coordinate formulas, and `Fin 3` witnesses.

## References

* Brian Keith-Norambuena, *An Information-Geometric Justification for Composite Coherence in
  Event-Based Narrative Extraction*, arXiv:2606.29118 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Finset Manifold Set Topology
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

namespace InformationTheory

private lemma continuous_sum_univ {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i, f i x) := by
  classical
  refine Finset.univ.induction_on (by simpa using continuous_const) fun a t ha ht ↦ ?_
  simpa [Finset.sum_insert ha, Pi.add_def] using (hf a).add ht

/-! ### Section 1: Finite Probability Simplices, Tangent Space, and Smooth Manifold Structure -/

section SimplicesAndCharts

/-- The closed probability simplex $\Delta_\iota$ of nonnegative finitely supported weights summing
to $1$. -/
abbrev ProbSimplex (ι : Type*) := Convexity.StdSimplex ℝ ι

theorem probSimplex_weights_nonneg {ι : Type*} (p : ProbSimplex ι) (i : ι) : 0 ≤ p.weights i :=
  p.weights_nonneg i

theorem probSimplex_sum_weights {ι : Type*} [Fintype ι] (p : ProbSimplex ι) :
    ∑ i, p.weights i = 1 := p.total_of_fintype

theorem probSimplex_weights_le_one {ι : Type*} (p : ProbSimplex ι) (i : ι) : p.weights i ≤ 1 :=
  p.weights_apply_le_one i

theorem ProbSimplex.ext {ι : Type*} {p q : ProbSimplex ι} (h : ∀ i, p.weights i = q.weights i) :
    p = q := Convexity.StdSimplex.ext (Finsupp.ext h)

/-- Construct a `ProbSimplex ι` from a nonnegative function `w : ι → ℝ` summing to `1`. -/
noncomputable def ProbSimplex.ofFun {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : ProbSimplex ι where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg i := by simpa using hw0 i
  total := by simpa [Finsupp.sum_fintype] using hw1

@[simp, grind =]
theorem ProbSimplex.ofFun_weights {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (i : ι) :
    (ProbSimplex.ofFun w hw0 hw1).weights i = w i := by simp [ProbSimplex.ofFun]

/-- The open probability simplex $\Delta_\iota^\circ$ of strictly positive distributions on `ι`. -/
structure OpenProbSimplex (ι : Type*) where
  /-- Underlying distribution in `ProbSimplex ι`. -/
  toProbSimplex : ProbSimplex ι
  /-- Strict positivity of every coordinate weight. -/
  pos : ∀ i : ι, 0 < toProbSimplex.weights i

noncomputable instance instTopologicalSpaceOpenProbSimplex (ι : Type*) :
    TopologicalSpace (OpenProbSimplex ι) :=
  TopologicalSpace.induced OpenProbSimplex.toProbSimplex inferInstance

theorem continuous_toProbSimplex {ι : Type*} :
    Continuous (OpenProbSimplex.toProbSimplex (ι := ι)) :=
  continuous_induced_dom

theorem isEmbedding_toProbSimplex {ι : Type*} :
    Topology.IsEmbedding (OpenProbSimplex.toProbSimplex (ι := ι)) :=
  ⟨⟨rfl⟩, fun p q h ↦ by cases p; cases q; simp only at h; subst h; rfl⟩

instance instT2SpaceOpenProbSimplex (ι : Type*) : T2Space (OpenProbSimplex ι) :=
  isEmbedding_toProbSimplex.t2Space

@[ext] theorem OpenProbSimplex.ext {ι : Type*} {p q : OpenProbSimplex ι}
    (h : ∀ i, p.toProbSimplex.weights i = q.toProbSimplex.weights i) : p = q := by
  have hp : p.toProbSimplex = q.toProbSimplex := ProbSimplex.ext h
  cases p; cases q; simp only at hp; subst hp; rfl

/-- Construct an `OpenProbSimplex ι` from a strictly positive function `w : ι → ℝ` summing to `1`.
-/
noncomputable def OpenProbSimplex.ofFun {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) : OpenProbSimplex ι :=
  ⟨ProbSimplex.ofFun w (fun i ↦ (hw0 i).le) hw1, fun i ↦ by simpa using hw0 i⟩

@[simp, grind =]
theorem OpenProbSimplex.ofFun_weights {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (i : ι) :
    (OpenProbSimplex.ofFun w hw0 hw1).toProbSimplex.weights i = w i := by
  simp [OpenProbSimplex.ofFun]

@[simp] theorem openProbSimplex_pos {ι : Type*} (p : OpenProbSimplex ι) (i : ι) :
    0 < p.toProbSimplex.weights i := p.pos i

theorem openProbSimplex_nonneg {ι : Type*} (p : OpenProbSimplex ι) (i : ι) :
    0 ≤ p.toProbSimplex.weights i := (p.pos i).le

theorem openProbSimplex_ne_zero {ι : Type*} (p : OpenProbSimplex ι) (i : ι) :
    p.toProbSimplex.weights i ≠ 0 := (p.pos i).ne'

theorem openProbSimplex_sum_weights {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) :
    ∑ i, p.toProbSimplex.weights i = 1 := p.toProbSimplex.total_of_fintype

/-- When `2 ≤ Fintype.card ι`, every weight of `p : OpenProbSimplex ι` is strictly less than $1$. -/
theorem openProbSimplex_lt_one {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    (p : OpenProbSimplex ι) (i : ι) : p.toProbSimplex.weights i < 1 := by
  obtain ⟨j, hij⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  have hsum : p.toProbSimplex.weights i + p.toProbSimplex.weights j ≤
      ∑ k, p.toProbSimplex.weights k :=
    Finset.add_le_sum (fun k _ ↦ openProbSimplex_nonneg p k) (mem_univ i) (mem_univ j) hij.symm
  rw [openProbSimplex_sum_weights] at hsum; linarith [openProbSimplex_pos p j]

/-- Any state space `ι` admitting an element of `OpenProbSimplex ι` is nonempty. -/
theorem nonempty_of_openProbSimplex {ι : Type*} (p : OpenProbSimplex ι) :
    Nonempty ι := by
  by_contra hempty; rw [not_nonempty_iff] at hempty
  have hzero : p.toProbSimplex.weights = 0 := Finsupp.ext fun i ↦ (hempty.false i).elim
  have htot := p.toProbSimplex.total
  simp [hzero] at htot

/-- The uniform probability distribution `(1/n, ..., 1/n)` on `Fin n` for `n ≥ 1`. -/
noncomputable def uniformOpenProbSimplex (n : ℕ) [NeZero n] : OpenProbSimplex (Fin n) :=
  OpenProbSimplex.ofFun (fun _ ↦ (n : ℝ)⁻¹)
    (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))) (by simp [NeZero.ne n])

@[simp, grind =] theorem uniformOpenProbSimplex_weights (n : ℕ) [NeZero n] (i : Fin n) :
    (uniformOpenProbSimplex n).toProbSimplex.weights i = (n : ℝ)⁻¹ := by
  simp [uniformOpenProbSimplex]

theorem nonempty_openProbSimplex_fin (n : ℕ) [NeZero n] : Nonempty (OpenProbSimplex (Fin n)) :=
  ⟨uniformOpenProbSimplex n⟩

/-- The canonical zero-sum tangent space $T_0 \Delta_\iota = \{v \in \mathbb{R}^\iota :
\sum_i v_i = 0\}$. -/
def simplexTangent (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) where
  carrier := { v : ι → ℝ | ∑ i, v i = 0 }
  add_mem' {u v} hu hv := by
    change ∑ i, u i = 0 at hu; change ∑ i, v i = 0 at hv
    change ∑ i, (u i + v i) = 0; rw [sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by change ∑ _ : ι, (0 : ℝ) = 0; simp
  smul_mem' c {v} hv := by
    change ∑ i, v i = 0 at hv; change ∑ i, c * v i = 0; rw [← mul_sum, hv, mul_zero]

@[simp, grind =] theorem mem_simplexTangent_sum_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} :
    v ∈ simplexTangent ι ↔ ∑ i, v i = 0 := by rfl

@[ext] theorem simplexTangent.ext {ι : Type*} [Fintype ι] {u v : simplexTangent ι}
    (h : ∀ i, u.val i = v.val i) : u = v := Subtype.ext (funext h)

/-- Inclusion of coordinate indices `Fin (n - 1)` into `Fin n`. -/
abbrev coordFin {n : ℕ} (a : Fin (n - 1)) : Fin n :=
    ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.sub_le n 1)⟩

/-- The last index `n - 1` of `Fin n` when `[NeZero n]`. -/
abbrev lastFin (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

private lemma sum_fin_split {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = (∑ a : Fin (n - 1), f (coordFin a)) + f (lastFin n) := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
  rw [← e.sum_comp, Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ congrArg f (Fin.ext rfl))
    (congrArg f (Fin.ext rfl))

private lemma prod_fin_split {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∏ i : Fin n, f i = (∏ a : Fin (n - 1), f (coordFin a)) * f (lastFin n) := by
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (NeZero.pos n))
  rw [← e.prod_comp, Fin.prod_univ_castSucc]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ congrArg f (Fin.ext rfl))
    (congrArg f (Fin.ext rfl))

/-- The $a$-th standard coordinate tangent vector $e_a - e_{n-1} \in T_0 \Delta_n$. -/
def tangentBasisVec (n : ℕ) (a : Fin (n - 1)) : simplexTangent (Fin n) :=
  ⟨fun i ↦ (if i.val = a.val then (1 : ℝ) else 0) - (if i.val = n - 1 then 1 else 0), by
    have ha := a.isLt; have hn_pos : 0 < n := by omega
    have h1 : (∑ i : Fin n, if i.val = a.val then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
      · simp
      · intro b _ hba; exact ite_eq_right_iff.2 fun h ↦ False.elim (hba (Fin.ext h))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have h2 : (∑ i : Fin n, if i.val = n - 1 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩]
      · simp
      · intro b _ hbn; exact ite_eq_right_iff.2 fun h ↦ False.elim (hbn (Fin.ext h))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp [sum_sub_distrib, h1, h2]⟩

@[simp, grind =] theorem tangentBasisVec_apply (n : ℕ) (a : Fin (n - 1)) (i : Fin n) :
    (tangentBasisVec n a).val i =
      (if i.val = a.val then (1 : ℝ) else 0) - (if i.val = n - 1 then 1 else 0) := by rfl

/-- Explicit basis $\{e_a - e_{n-1}\}_{a \in \mathrm{Fin}(n - 1)}$ of `simplexTangent (Fin n)`. -/
noncomputable def tangentBasis (n : ℕ) : Module.Basis (Fin (n - 1)) ℝ (simplexTangent (Fin n)) :=
  Module.Basis.mk (v := tangentBasisVec n)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc a
      have hne : a.val ≠ n - 1 := by omega
      have heval := congrArg (fun v : simplexTangent (Fin n) ↦ v.val ⟨a.val, by omega⟩) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, tangentBasisVec_apply, hne, ↓reduceIte, sub_zero, ZeroMemClass.coe_zero,
        Pi.zero_apply] at heval
      rw [Finset.sum_eq_single a] at heval
      · simpa using heval
      · intro b _ hba; have hne' : a.val ≠ b.val := fun h ↦ hba.symm (Fin.ext h); simp [hne']
      · simp)
    (by
      intro v _; rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun a ↦ v.val (coordFin a), ?_⟩; ext i
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, tangentBasisVec_apply]
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Fin.elim0 i
      · have : NeZero n := ⟨hn0⟩
        by_cases hi : i.val < n - 1
        · have hne : i.val ≠ n - 1 := by omega
          simp only [hne, ↓reduceIte, sub_zero]; rw [Finset.sum_eq_single ⟨i.val, hi⟩]
          · simp
          · intro b _ hba; have hne' : i.val ≠ b.val := fun h ↦ hba.symm (Fin.ext h); simp [hne']
          · simp
        · have hi_eq : i.val = n - 1 := by omega
          have hsplit :=
            sum_fin_split v.val; rw [mem_simplexTangent_sum_iff.mp v.property] at hsplit
          have hterm : ∀ a : Fin (n - 1),
              v.val (coordFin a) * ((if i.val = a.val then (1 : ℝ) else 0) -
                (if i.val = n - 1 then 1 else 0)) = -v.val (coordFin a) := fun a ↦ by
            have hne : n - 1 ≠ a.val := by omega
            simp [hi_eq, hne]
          rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_neg_distrib,
            show i = lastFin n from Fin.ext hi_eq]; linarith)

@[simp] theorem tangentBasis_apply (n : ℕ) (a : Fin (n - 1)) :
    tangentBasis n a = tangentBasisVec n a := by simp [tangentBasis]

/-- The tangent space `simplexTangent (Fin n)` has dimension $n - 1$. -/
theorem simplexTangent_finrank (n : ℕ) :
    Module.finrank ℝ (simplexTangent (Fin n)) = n - 1 := by
  rw [Module.finrank_eq_card_basis (tangentBasis n), Fintype.card_fin]

/-- Global coordinate domain $U_{n-1} = \{\theta \in (0, \infty)^{n-1} : \sum_a \theta_a < 1\}$
covering $\Delta_n^\circ$. -/
abbrev OpenChartDomain (n : ℕ) : Type :=
  { θ : Fin (n - 1) → ℝ // (∀ a, 0 < θ a) ∧ ∑ a, θ a < 1 }

theorem OpenChartDomain.ext {n : ℕ} {θ₁ θ₂ : OpenChartDomain n}
    (h : ∀ a, θ₁.val a = θ₂.val a) : θ₁ = θ₂ := Subtype.ext (funext h)

/-- The coordinate chart domain $U_{n-1} \subseteq \mathbb{R}^{n-1}$ is an open set. -/
theorem isOpen_openChartDomain (n : ℕ) :
    IsOpen { θ : Fin (n - 1) → ℝ | (∀ a, 0 < θ a) ∧ ∑ a, θ a < 1 } := by
  have hset : { θ : Fin (n - 1) → ℝ | (∀ a, 0 < θ a) ∧ ∑ a, θ a < 1 } =
      (⋂ a : Fin (n - 1), { θ : Fin (n - 1) → ℝ | 0 < θ a }) ∩
        { θ : Fin (n - 1) → ℝ | ∑ a, θ a < 1 } := by ext θ; simp
  rw [hset]
  exact IsOpen.inter (isOpen_iInter_of_finite fun a ↦ isOpen_Ioi.preimage (continuous_apply a))
    (isOpen_Iio.preimage (continuous_sum_univ fun a ↦ continuous_apply a))

/-- Coordinate map $\varphi(\theta) = (\theta_1, \dots, \theta_{n-1}, 1 - \sum_a \theta_a)$. -/
noncomputable def simplexChartFun (n : ℕ) (θ : Fin (n - 1) → ℝ) : Fin n → ℝ :=
  fun i ↦ if h : i.val < n - 1 then θ ⟨i.val, h⟩ else 1 - ∑ a, θ a

/-- Global coordinate bijection $\varphi : U_{n-1} \xrightarrow{\sim} \Delta_n^\circ$ for $n \ge 1$.
-/
noncomputable def simplexChart (n : ℕ) [NeZero n] :
    OpenChartDomain n ≃ OpenProbSimplex (Fin n) where
  toFun θ := OpenProbSimplex.ofFun (simplexChartFun n θ.val)
    (fun i ↦ by
      dsimp [simplexChartFun]; split_ifs with h
      · exact θ.property.1 ⟨i.val, h⟩
      · exact sub_pos.mpr θ.property.2)
    (by
      rw [sum_fin_split]
      have h1 : (∑ a : Fin (n - 1), simplexChartFun n θ.val (coordFin a)) = ∑ a, θ.val a :=
        Finset.sum_congr rfl fun a _ ↦ by simp [simplexChartFun, a.isLt]
      have h2 : simplexChartFun n θ.val (lastFin n) = 1 - ∑ a, θ.val a := by simp [simplexChartFun]
      rw [h1, h2]; ring)
  invFun p := ⟨fun a ↦ p.toProbSimplex.weights (coordFin a),
    fun a ↦ openProbSimplex_pos p (coordFin a), by
    have hsum := openProbSimplex_sum_weights p; rw [sum_fin_split] at hsum
    linarith [openProbSimplex_pos p (lastFin n)]⟩
  left_inv θ := OpenChartDomain.ext fun a ↦ by simp [simplexChartFun, a.isLt]
  right_inv p := OpenProbSimplex.ext fun i ↦ by
    simp only [OpenProbSimplex.ofFun_weights, simplexChartFun]; split_ifs with h
    · rfl
    · have hsum := openProbSimplex_sum_weights p; rw [sum_fin_split] at hsum
      have hi_eq : i = lastFin n := Fin.ext (by change i.val = n - 1; have := i.isLt; omega)
      rw [hi_eq]; linarith

@[simp] theorem simplexChart_apply_weights (n : ℕ) [NeZero n] (θ : OpenChartDomain n) (i : Fin n) :
    (simplexChart n θ).toProbSimplex.weights i = simplexChartFun n θ.val i := by
  simp [simplexChart]

@[simp] theorem simplexChart_symm_apply (n : ℕ) [NeZero n] (p : OpenProbSimplex (Fin n))
    (a : Fin (n - 1)) :
    ((simplexChart n).symm p).val a =
      p.toProbSimplex.weights ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.sub_le n 1)⟩ := by rfl

/-- Smoothness ($C^\infty$) of `simplexChartFun n` on `OpenChartDomain n`. -/
theorem contDiffOn_simplexChart (n : ℕ) :
    ContDiffOn ℝ ∞ (simplexChartFun n)
      { θ : Fin (n - 1) → ℝ | (∀ a, 0 < θ a) ∧ ∑ a, θ a < 1 } := by
  rw [contDiffOn_pi]; intro i; dsimp [simplexChartFun]; split_ifs with h
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 1) ↦ ℝ)
      ⟨i.val, h⟩).contDiff.contDiffOn
  · exact contDiffOn_const.sub (ContDiffOn.sum fun a _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - 1) ↦ ℝ) a).contDiff.contDiffOn)

/-- Coordinate partial derivatives $\partial_{\theta_a} \varphi(\theta) = e_a - e_{n-1}$. -/
theorem fderiv_simplexChartFun_single (n : ℕ) (θ : Fin (n - 1) → ℝ)
    (a : Fin (n - 1)) :
    fderiv ℝ (simplexChartFun n) θ (Pi.single a 1) = (tangentBasisVec n a).val := by
  let L : (Fin (n - 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toFun := fun v i ↦ if h : i.val < n - 1 then v ⟨i.val, h⟩ else -∑ b, v b
      map_add' := fun u v ↦ by
        ext i; by_cases h : i.val < n - 1
        · simp [h]
        · simp [h, sum_add_distrib]; ring
      map_smul' := fun c v ↦ by ext i; by_cases h : i.val < n - 1 <;> simp [h, ← mul_sum]
      cont := continuous_pi fun i ↦ by
        by_cases h : i.val < n - 1
        · simp only [h, ↓reduceDIte]; exact continuous_apply (⟨i.val, h⟩ : Fin (n - 1))
        · simp only [h, ↓reduceDIte]
          exact Continuous.neg (continuous_sum_univ fun b ↦ continuous_apply b) }
  have hhas : HasFDerivAt (simplexChartFun n) L θ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : Fin (n - 1) → ℝ ↦
        simplexChartFun n (θ + h) - simplexChartFun n θ - L h) = 0 := by
      ext h i; dsimp [simplexChartFun, L]
      by_cases hi : i.val < n - 1 <;> simp [hi, Finset.sum_add_distrib]
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  rw [hhas.fderiv]; ext i; dsimp [L, tangentBasisVec]
  by_cases hi : i.val < n - 1
  · have hne : i.val ≠ n - 1 := by omega
    simp only [hi, ↓reduceDIte, hne, ↓reduceIte, sub_zero]
    by_cases hia : i.val = a.val
    · simp [hia]
    · have ha_ne : (⟨i.val, hi⟩ : Fin (n - 1)) ≠ a := fun h' ↦ hia (congrArg Fin.val h')
      simp [hia, ha_ne]
  · have hi_eq : i.val = n - 1 := by have := i.isLt; omega
    have hne : n - 1 ≠ a.val := by omega
    simp [hi_eq, hne]

/-! #### Smooth Manifold Structure on `OpenProbSimplex (Fin (k + 1))` -/

/-- Open coordinate projection $\Delta_{k+1}^\circ \to \mathbb{R}^k$ retaining the first $k$
probability weights in `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def openSimplexCoordProj (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun a : Fin k ↦ p.toProbSimplex.weights (Fin.castSucc a)

lemma openSimplexCoordProj_def (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    openSimplexCoordProj k p =
      WithLp.toLp 2 fun a : Fin k ↦ p.toProbSimplex.weights (Fin.castSucc a) := by
  rfl

@[simp, grind =]
theorem openSimplexCoordProj_apply (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) (a : Fin k) :
    openSimplexCoordProj k p a = p.toProbSimplex.weights (Fin.castSucc a) := by rfl

private noncomputable def openSimplexWeightsFromCoord (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin k)) : Fin (k + 1) → ℝ :=
  Fin.snoc (fun a : Fin k ↦ θ a) (1 - ∑ a : Fin k, θ a)

private lemma openSimplexWeightsFromCoord_comp_proj (k : ℕ)
    (p : OpenProbSimplex (Fin (k + 1))) :
    openSimplexWeightsFromCoord k (openSimplexCoordProj k p) =
      (p.toProbSimplex.weights : Fin (k + 1) → ℝ) := by
  ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
  · simp only [openSimplexWeightsFromCoord, Fin.snoc_last, openSimplexCoordProj_apply]
    have hsum := openProbSimplex_sum_weights p
    rw [Fin.sum_univ_castSucc] at hsum; linarith
  · simp [openSimplexWeightsFromCoord]

private lemma contDiff_openSimplexWeightsFromCoord (k : ℕ) {m : ℕ∞ω} :
    ContDiff ℝ m (openSimplexWeightsFromCoord k) := by
  rw [contDiff_pi]; intro i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
  · simp only [openSimplexWeightsFromCoord, Fin.snoc_last]
    exact contDiff_const.sub
      (ContDiff.sum fun b _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff)
  · simp only [openSimplexWeightsFromCoord, Fin.snoc_castSucc]
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff

/-- Exact range of `openSimplexCoordProj k` as the open coordinate simplex in
`EuclideanSpace ℝ (Fin k)`. -/
theorem range_openSimplexCoordProj (k : ℕ) :
    Set.range (openSimplexCoordProj k) =
      { θ : EuclideanSpace ℝ (Fin k) | (∀ a, 0 < θ a) ∧ ∑ a, θ a < 1 } := by
  ext θ; constructor
  · rintro ⟨p, rfl⟩
    refine ⟨fun a ↦ openProbSimplex_pos p (Fin.castSucc a), ?_⟩
    have hsum := openProbSimplex_sum_weights p
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast := openProbSimplex_pos p (Fin.last k)
    simp only [openSimplexCoordProj_apply]; linarith
  · rintro ⟨hpos, hsum⟩
    refine ⟨OpenProbSimplex.ofFun (openSimplexWeightsFromCoord k θ)
      (fun i ↦ Fin.lastCases (by simp [openSimplexWeightsFromCoord, sub_pos, hsum])
        (fun a ↦ by simp [openSimplexWeightsFromCoord, hpos a]) i)
      (by simp [openSimplexWeightsFromCoord, Fin.sum_univ_castSucc]), ?_⟩
    ext a; simp [openSimplexWeightsFromCoord]

/-- `openSimplexCoordProj k` is an open topological embedding into `EuclideanSpace ℝ (Fin k)`. -/
theorem isOpenEmbedding_openSimplexCoordProj (k : ℕ) :
    Topology.IsOpenEmbedding (openSimplexCoordProj k) := by
  have hcont_proj : Continuous (openSimplexCoordProj k) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun a ↦
        (Convexity.StdSimplex.continuous_weights_apply ℝ (Fin.castSucc a)).comp
          continuous_toProbSimplex)
  have hcont_inv : Continuous (openSimplexWeightsFromCoord k) :=
    (contDiff_openSimplexWeightsFromCoord k (m := 0)).continuous
  have hcomp : openSimplexWeightsFromCoord k ∘ openSimplexCoordProj k =
      fun p : OpenProbSimplex (Fin (k + 1)) ↦ (p.toProbSimplex.weights : Fin (k + 1) → ℝ) :=
    funext (openSimplexWeightsFromCoord_comp_proj k)
  have hemb_w : Topology.IsEmbedding
      (openSimplexWeightsFromCoord k ∘ openSimplexCoordProj k) := by
    rw [hcomp]
    exact (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k + 1))).comp
      isEmbedding_toProbSimplex
  refine { toIsEmbedding := .of_comp hcont_proj hcont_inv hemb_w, isOpen_range := ?_ }
  rw [range_openSimplexCoordProj]
  have hset : { θ : EuclideanSpace ℝ (Fin k) | (∀ a, 0 < θ a) ∧ ∑ a, θ a < 1 } =
      (⋂ a : Fin k, { θ : EuclideanSpace ℝ (Fin k) | 0 < θ a }) ∩
        { θ : EuclideanSpace ℝ (Fin k) | ∑ a, θ a < 1 } := by ext θ; simp
  rw [hset]
  exact IsOpen.inter
    (isOpen_iInter_of_finite fun a ↦
      isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) a).continuous)
    (isOpen_Iio.preimage
      (continuous_sum_univ fun a ↦ (EuclideanSpace.proj (𝕜 := ℝ) a).continuous))

/-- Global singleton coordinate chart structure on `OpenProbSimplex (Fin (k + 1))` induced by
`openSimplexCoordProj k`. -/
noncomputable instance instChartedSpaceOpenProbSimplex (k : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin k)) (OpenProbSimplex (Fin (k + 1))) :=
  have : Nonempty (OpenProbSimplex (Fin (k + 1))) := nonempty_openProbSimplex_fin (k + 1)
  (isOpenEmbedding_openSimplexCoordProj k).singletonChartedSpace

/-- Analytic smooth manifold structure (`IsManifold (𝓡 k) ω`) on `OpenProbSimplex (Fin (k + 1))`.
-/
instance instIsManifoldOpenProbSimplex (k : ℕ) :
    IsManifold (𝓡 k) ω (OpenProbSimplex (Fin (k + 1))) := by
  have : Nonempty (OpenProbSimplex (Fin (k + 1))) := nonempty_openProbSimplex_fin (k + 1)
  exact (isOpenEmbedding_openSimplexCoordProj k).isManifold_singleton

private lemma chartAt_openProbSimplex_coe (k : ℕ) (x : OpenProbSimplex (Fin (k + 1))) :
    ⇑(chartAt (EuclideanSpace ℝ (Fin k)) x) = openSimplexCoordProj k := by
  have : Nonempty (OpenProbSimplex (Fin (k + 1))) := nonempty_openProbSimplex_fin (k + 1)
  exact (isOpenEmbedding_openSimplexCoordProj k).singletonChartedSpace_chartAt_eq

/-- The coordinate projection `openSimplexCoordProj k` is $C^m$-smooth for every $m$. -/
theorem contMDiff_openSimplexCoordProj (k : ℕ) {m : ℕ∞ω} :
    ContMDiff (𝓡 k) (𝓡 k) m (openSimplexCoordProj k) := by
  rw [contMDiff_iff]
  refine ⟨(isOpenEmbedding_openSimplexCoordProj k).continuous, fun x y ↦ ?_⟩
  have hchart := chartAt_openProbSimplex_coe k x
  refine contDiffOn_id.congr fun θ hθ ↦ ?_
  have htgt : θ ∈ (chartAt (EuclideanSpace ℝ (Fin k)) x).target := by
    simpa [extChartAt] using hθ.1
  have hsymm : openSimplexCoordProj k ((chartAt (EuclideanSpace ℝ (Fin k)) x).symm θ) = θ := by
    rw [← hchart]; exact (chartAt (EuclideanSpace ℝ (Fin k)) x).right_inv htgt
  simpa [Function.comp_def] using hsymm

/-- A map from a smooth manifold into `OpenProbSimplex (Fin (k + 1))` is $C^m$-smooth if and only if
its composition with `openSimplexCoordProj k` is $C^m$-smooth. -/
theorem contMDiff_openProbSimplex_iff (k : ℕ) {m : ℕ∞ω} {EM HM M : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold IM m M] {g : M → OpenProbSimplex (Fin (k + 1))} :
    ContMDiff IM (𝓡 k) m g ↔ ContMDiff IM (𝓡 k) m (openSimplexCoordProj k ∘ g) := by
  refine ⟨fun hg ↦ (contMDiff_openSimplexCoordProj k).comp hg, fun h ↦ ?_⟩
  rw [contMDiff_iff_target]
  refine ⟨(isOpenEmbedding_openSimplexCoordProj k).isEmbedding.continuous_iff.mpr h.continuous,
    fun y ↦ ?_⟩
  have : Nonempty (OpenProbSimplex (Fin (k + 1))) := nonempty_openProbSimplex_fin (k + 1)
  have hchart := chartAt_openProbSimplex_coe k y
  have hsrc : (extChartAt (𝓡 k) y).source = Set.univ := by
    rw [extChartAt_source]
    exact (isOpenEmbedding_openSimplexCoordProj k).toOpenPartialHomeomorph_source _
  rw [hsrc, Set.preimage_univ]
  refine h.contMDiffOn.congr fun z _ ↦ ?_
  simp only [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, id_eq]
  exact congrFun hchart (g z)

/-- The ambient weight inclusion `OpenProbSimplex (Fin (k + 1)) → (Fin (k + 1) → ℝ)` is
$C^m$-smooth for every $m$. -/
theorem contMDiff_openProbSimplex_weights (k : ℕ) {m : ℕ∞ω} :
    ContMDiff (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ) m
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦ (p.toProbSimplex.weights : Fin (k + 1) → ℝ)) := by
  have heq : (fun p : OpenProbSimplex (Fin (k + 1)) ↦
      (p.toProbSimplex.weights : Fin (k + 1) → ℝ)) =
      openSimplexWeightsFromCoord k ∘ openSimplexCoordProj k :=
    (funext (openSimplexWeightsFromCoord_comp_proj k)).symm
  rw [heq]
  exact (contDiff_openSimplexWeightsFromCoord k).contMDiff.comp (contMDiff_openSimplexCoordProj k)

private noncomputable def openSimplexCoordTangentEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] simplexTangent (Fin (k + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ ⟨Fin.snoc (fun a : Fin k ↦ u a) (-∑ a : Fin k, u a), by
        rw [mem_simplexTangent_sum_iff, Fin.sum_univ_castSucc]; simp⟩
      map_add' := fun u v ↦ by
        ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · simp [Finset.sum_add_distrib]; ring
        · simp
      map_smul' := fun c u ↦ by
        ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · simp [Finset.mul_sum]
        · simp
      invFun := fun w ↦ WithLp.toLp 2 fun a : Fin k ↦ w.val (Fin.castSucc a)
      left_inv := fun u ↦ by ext a; simp
      right_inv := fun w ↦ by
        ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
        · simp only [Fin.snoc_last]
          have hw := mem_simplexTangent_sum_iff.mp w.property
          rw [Fin.sum_univ_castSucc] at hw
          exact (eq_neg_of_add_eq_zero_right hw).symm
        · simp }

/-- Canonical continuous linear equivalence identifying `TangentSpace (𝓡 k) p` with the zero-sum
subspace `simplexTangent (Fin (k + 1))`. -/
noncomputable def openSimplexTangentEquiv (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    TangentSpace (𝓡 k) p ≃L[ℝ] simplexTangent (Fin (k + 1)) :=
  ((trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) p).continuousLinearEquivAt ℝ p
    (FiberBundle.mem_baseSet_trivializationAt' p)).trans (openSimplexCoordTangentEquiv k)

/-- Vector-valued manifold differential of the ambient weight map on
`OpenProbSimplex (Fin (k + 1))` equals `openSimplexTangentEquiv`. -/
theorem mvfderiv_openProbSimplex_weights_apply (k : ℕ) (p : OpenProbSimplex (Fin (k + 1)))
    (u : TangentSpace (𝓡 k) p) :
    mvfderiv (𝓡 k)
      (fun q : OpenProbSimplex (Fin (k + 1)) ↦ (q.toProbSimplex.weights : Fin (k + 1) → ℝ)) p u =
      (openSimplexTangentEquiv k p u).val := by
  have hmem := FiberBundle.mem_baseSet_trivializationAt' (F := EuclideanSpace ℝ (Fin k))
    (E := TangentSpace (𝓡 k)) p
  let tr := trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) p
  let U : EuclideanSpace ℝ (Fin k) := tr.continuousLinearEquivAt ℝ p hmem u
  have hU : mvfderiv (𝓡 k) (openSimplexCoordProj k) p u = U := by
    have hev : openSimplexCoordProj k =ᶠ[𝓝 p] extChartAt (𝓡 k) p :=
      Filter.Eventually.of_forall fun q ↦ by
        simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq]
        exact (congrFun (chartAt_openProbSimplex_coe k p) q).symm
    have h1 := TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt (I := 𝓡 k) hev u
    have h2 : U = tr.continuousLinearMapAt ℝ p u := by
      rw [show U = (tr ⟨p, u⟩).2 from congrFun (tr.continuousLinearEquivAt_apply ℝ p hmem) u,
        tr.continuousLinearMapAt_apply_of_mem (R := ℝ) hmem]
    rw [h2, TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
    exact h1
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (k + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ Fin.lastCases
      (-∑ a : Fin k, EuclideanSpace.proj (𝕜 := ℝ) a)
      (fun a ↦ EuclideanSpace.proj (𝕜 := ℝ) a) i
  have hhas : HasFDerivAt (openSimplexWeightsFromCoord k) L (openSimplexCoordProj k p) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : EuclideanSpace ℝ (Fin k) ↦
        openSimplexWeightsFromCoord k (openSimplexCoordProj k p + h) -
          openSimplexWeightsFromCoord k (openSimplexCoordProj k p) - L h) = 0 := by
      ext h i; refine Fin.lastCases ?_ (fun a ↦ ?_) i <;>
        simp [openSimplexWeightsFromCoord, L, Finset.sum_add_distrib]
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  have hmd : MDifferentiableAt (𝓡 k) (𝓡 k) (openSimplexCoordProj k) p :=
    ((contMDiff_openSimplexCoordProj k (m := 1)) p).mdifferentiableAt one_ne_zero
  have heq : (fun q : OpenProbSimplex (Fin (k + 1)) ↦
      (q.toProbSimplex.weights : Fin (k + 1) → ℝ)) =
      openSimplexWeightsFromCoord k ∘ openSimplexCoordProj k :=
    (funext (openSimplexWeightsFromCoord_comp_proj k)).symm
  rw [heq, TauCeti.mvfderiv_comp_apply_of_differentiableAt hhas.differentiableAt hmd u, hU,
    hhas.fderiv]
  ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i <;>
    simp [L, openSimplexTangentEquiv, openSimplexCoordTangentEquiv, U, tr]

end SimplicesAndCharts

/-! ### Section 2: Fisher Information Matrix, Fisher–Rao Metric, and Coordinate Formulas -/

section FisherRaoMetric

/-- Fisher–Rao Riemannian inner product $g^{\mathrm{FR}}_p(u, v) = \sum_i \frac{u_i v_i}{p_i}$. -/
noncomputable def fisherRaoInner {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (u v : simplexTangent ι) : ℝ := ∑ i : ι, u.val i * v.val i / p.toProbSimplex.weights i

lemma fisherRaoInner_def {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (u v : simplexTangent ι) :
    fisherRaoInner p u v = ∑ i : ι, u.val i * v.val i / p.toProbSimplex.weights i := by rfl

theorem fisherRaoInner_comm {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (u v : simplexTangent ι) : fisherRaoInner p u v = fisherRaoInner p v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

theorem fisherRaoInner_add_left {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (u₁ u₂ v : simplexTangent ι) :
    fisherRaoInner p (u₁ + u₂) v = fisherRaoInner p u₁ v + fisherRaoInner p u₂ v := by
  simp only [fisherRaoInner_def, Submodule.coe_add, Pi.add_apply, add_mul, add_div, sum_add_distrib]

theorem fisherRaoInner_smul_left {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) (c : ℝ)
    (u v : simplexTangent ι) : fisherRaoInner p (c • u) v = c * fisherRaoInner p u v := by
  simp only [fisherRaoInner_def, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem fisherRaoInner_add_right {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (u v₁ v₂ : simplexTangent ι) :
    fisherRaoInner p u (v₁ + v₂) = fisherRaoInner p u v₁ + fisherRaoInner p u v₂ := by
  rw [fisherRaoInner_comm, fisherRaoInner_add_left, fisherRaoInner_comm p v₁ u,
    fisherRaoInner_comm p v₂ u]

theorem fisherRaoInner_smul_right {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) (c : ℝ)
    (u v : simplexTangent ι) : fisherRaoInner p u (c • v) = c * fisherRaoInner p u v := by
  rw [fisherRaoInner_comm, fisherRaoInner_smul_left, fisherRaoInner_comm]

theorem fisherRaoInner_nonneg {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (u : simplexTangent ι) : 0 ≤ fisherRaoInner p u u :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_self_nonneg _) (openProbSimplex_nonneg p i)

/-- Positive definiteness characterization: $g^{\mathrm{FR}}_p(u, u) = 0 \iff u = 0$. -/
theorem fisherRaoInner_eq_zero_iff {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (u : simplexTangent ι) : fisherRaoInner p u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [fisherRaoInner_def]⟩
  rw [fisherRaoInner_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ div_nonneg (mul_self_nonneg _) (openProbSimplex_nonneg p i))] at h
  ext i; rcases div_eq_zero_iff.mp (h i (mem_univ i)) with hu | hp
  · exact mul_self_eq_zero.mp hu
  · exact absurd hp (openProbSimplex_ne_zero p i)

theorem fisherRaoInner_pos_of_ne_zero {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    {u : simplexTangent ι} (hu : u ≠ 0) : 0 < fisherRaoInner p u u :=
  (fisherRaoInner_nonneg p u).lt_of_ne' (mt (fisherRaoInner_eq_zero_iff p u).mp hu)

/-- The Fisher–Rao metric at $p \in \Delta_\iota^\circ$ bundled as a bilinear form. -/
noncomputable def fisherRaoBilin {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) :
    simplexTangent ι →ₗ[ℝ] simplexTangent ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fisherRaoInner p) (fisherRaoInner_add_left p)
    (fun c u v ↦ fisherRaoInner_smul_left p c u v) (fisherRaoInner_add_right p)
    (fun c u v ↦ fisherRaoInner_smul_right p c u v)

@[simp, grind =] theorem fisherRaoBilin_apply {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (u v : simplexTangent ι) : fisherRaoBilin p u v = fisherRaoInner p u v := by rfl

/-- The tangent space $T_p \Delta_\iota^\circ$ equipped with the Fisher–Rao inner product. -/
@[ext] structure FisherRaoTangent {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) where
  /-- Underlying zero-sum vector in `simplexTangent ι`. -/
  val : simplexTangent ι

/-- Additive group structure on `FisherRaoTangent p`. -/
instance instAddCommGroupFisherRaoTangent {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) :
    AddCommGroup (FisherRaoTangent p) where
  add u v := ⟨u.val + v.val⟩; zero := ⟨0⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := by ext i; exact add_assoc _ _ _
  zero_add _ := by ext i; exact zero_add _
  add_zero _ := by ext i; exact add_zero _
  neg_add_cancel _ := by ext i; exact neg_add_cancel _
  add_comm _ _ := by ext i; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _
  nsmul_zero u := by ext i; change (0 : ℕ) • u.val.val i = 0; exact zero_smul ℕ _
  nsmul_succ n u := by ext i; exact succ_nsmul (u.val.val i) n
  zsmul_zero' u := by ext i; change (0 : ℤ) • u.val.val i = 0; exact zero_smul ℤ _
  zsmul_succ' n u := by
    ext i; change ((n.succ : ℕ) : ℤ) • u.val.val i = (n : ℤ) • u.val.val i + u.val.val i
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n u := by
    ext i; change (Int.negSucc n) • u.val.val i = -(((n + 1 : ℕ) : ℤ) • u.val.val i)
    rw [Int.negSucc_eq, neg_smul]; norm_cast

/-- Real module structure on `FisherRaoTangent p`. -/
instance instModuleFisherRaoTangent {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) :
    Module ℝ (FisherRaoTangent p) where
  smul c u := ⟨c • u.val⟩
  one_smul u := by ext i; change (1 : ℝ) • u.val.val i = u.val.val i; simp
  mul_smul a b u := by ext i; change (a * b) • u.val.val i = a • (b • u.val.val i); simp [mul_assoc]
  smul_zero a := by ext i; change a • (0 : ℝ) = 0; simp
  smul_add a u v := by
    ext i; change a • (u.val.val i + v.val.val i) =
      a • u.val.val i + a • v.val.val i; simp [mul_add]
  add_smul a b u := by
    ext i; change (a + b) • u.val.val i = a • u.val.val i + b • u.val.val i; simp [add_mul]
  zero_smul u := by ext i; change (0 : ℝ) • u.val.val i = 0; simp

/-- `InnerProductSpace.Core` instance on `FisherRaoTangent p` induced by `fisherRaoInner`. -/
noncomputable instance instInnerProductSpaceCoreFisherRaoTangent
    {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) :
    InnerProductSpace.Core ℝ (FisherRaoTangent p) where
  inner u v := fisherRaoInner p u.val v.val
  conj_inner_symm u v := by
    change starRingEnd ℝ (fisherRaoInner p v.val u.val) = fisherRaoInner p u.val v.val
    simp [fisherRaoInner_comm]
  re_inner_nonneg u := by simpa using fisherRaoInner_nonneg p u.val
  definite u h := FisherRaoTangent.ext ((fisherRaoInner_eq_zero_iff p u.val).mp h)
  add_left u v w := fisherRaoInner_add_left p u.val v.val w.val
  smul_left u v c := by
    change fisherRaoInner p (c • u.val) v.val = starRingEnd ℝ c * fisherRaoInner p u.val v.val
    simp [fisherRaoInner_smul_left]

/-- Normed group structure on `FisherRaoTangent p` induced by the Fisher–Rao inner product. -/
noncomputable instance instNormedAddCommGroupFisherRaoTangent
    {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) :
    NormedAddCommGroup (FisherRaoTangent p) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner product space structure on `FisherRaoTangent p`. -/
noncomputable instance instInnerProductSpaceFisherRaoTangent
    {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) :
    InnerProductSpace ℝ (FisherRaoTangent p) := InnerProductSpace.ofCore _

@[simp, grind =] theorem FisherRaoTangent.inner_eq {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (u v : FisherRaoTangent p) : ⟪u, v⟫ = fisherRaoInner p u.val v.val := by rfl

/-- Smoothness ($C^\infty$) of the Fisher–Rao metric tensor on $\{x \in \mathbb{R}^n : x_i > 0\}$.
-/
theorem contDiffOn_fisherRaoInner (n : ℕ) (u v : simplexTangent (Fin n)) :
    ContDiffOn ℝ ∞ (fun x : Fin n → ℝ ↦ ∑ i : Fin n, u.val i * v.val i / x i)
      { x : Fin n → ℝ | ∀ i, 0 < x i } :=
  ContDiffOn.sum fun i _ ↦ ContDiffOn.div contDiffOn_const
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn)
    fun _ hx ↦ (hx i).ne'

/-- Coordinate score
$s_a(i; \theta) = \frac{1}{p_i(\theta)} \frac{\partial p_i}{\partial \theta_a}(\theta)$. -/
noncomputable def paramScore {d n : ℕ} (p : (Fin d → ℝ) → Fin n → ℝ)
    (θ : Fin d → ℝ) (a : Fin d) (i : Fin n) : ℝ :=
  (p θ i)⁻¹ * fderiv ℝ (fun θ' ↦ p θ' i) θ (Pi.single a 1)

lemma paramScore_def {d n : ℕ} (p : (Fin d → ℝ) → Fin n → ℝ)
    (θ : Fin d → ℝ) (a : Fin d) (i : Fin n) :
    paramScore p θ a i = (p θ i)⁻¹ * fderiv ℝ (fun θ' ↦ p θ' i) θ (Pi.single a 1) := by rfl

/-- Logarithmic derivative formula $s_a(i; \theta) = \partial_{\theta_a} \log p_i(\theta)$. -/
theorem paramScore_eq_fderiv_log {d n : ℕ} {p : (Fin d → ℝ) → Fin n → ℝ} {θ : Fin d → ℝ}
    {i : Fin n} (hp : DifferentiableAt ℝ (fun θ' ↦ p θ' i) θ) (hpos : p θ i ≠ 0) (a : Fin d) :
    paramScore p θ a i = fderiv ℝ (fun θ' ↦ Real.log (p θ' i)) θ (Pi.single a 1) := by
  rw [(hp.hasFDerivAt.log hpos).fderiv]; simp [paramScore_def]

/-- Fisher information matrix
$I_{ab}(\theta) = \sum_{i=1}^n p_i(\theta) s_a(i; \theta) s_b(i; \theta)$. -/
noncomputable def paramFisherMatrix {d n : ℕ} (p : (Fin d → ℝ) → Fin n → ℝ)
    (θ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ ∑ i : Fin n, p θ i * paramScore p θ a i * paramScore p θ b i

lemma paramFisherMatrix_def {d n : ℕ} (p : (Fin d → ℝ) → Fin n → ℝ) (θ : Fin d → ℝ) :
    paramFisherMatrix p θ =
      Matrix.of fun a b ↦ ∑ i : Fin n, p θ i * paramScore p θ a i * paramScore p θ b i := by rfl

@[simp, grind =] theorem paramFisherMatrix_apply {d n : ℕ} (p : (Fin d → ℝ) → Fin n → ℝ)
    (θ : Fin d → ℝ) (a b : Fin d) :
    paramFisherMatrix p θ a b = ∑ i : Fin n, p θ i * paramScore p θ a i * paramScore p θ b i := by
  rfl

theorem isSymm_paramFisherMatrix {d n : ℕ} (p : (Fin d → ℝ) → Fin n → ℝ) (θ : Fin d → ℝ) :
    (paramFisherMatrix p θ).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, paramFisherMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_fderiv_eq_zero_of_sum_eq_one {d n : ℕ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    {p : (Fin d → ℝ) → Fin n → ℝ} {θ : Fin d → ℝ} (hθ : θ ∈ Θ)
    (hsum : ∀ θ' ∈ Θ, ∑ i, p θ' i = 1) (hp : DifferentiableAt ℝ p θ) (v : Fin d → ℝ) :
    ∑ i : Fin n, fderiv ℝ p θ v i = 0 := by
  have hpi := differentiableAt_pi.mp hp
  have hsum_fderiv : fderiv ℝ (fun θ' ↦ ∑ i : Fin n, p θ' i) θ =
      ∑ i : Fin n, fderiv ℝ (fun θ' ↦ p θ' i) θ :=
    fderiv_fun_sum fun i (_ : i ∈ Finset.univ) ↦ hpi i
  have hev : (fun θ' ↦ ∑ i : Fin n, p θ' i) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hΘ.mem_nhds hθ) hsum
  rw [hev.fderiv_eq, (hasFDerivAt_const (1 : ℝ) θ).fderiv] at hsum_fderiv
  have heval := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L v) hsum_fderiv.symm
  simp only [FunLike.coe_sum, Finset.sum_apply, zero_apply] at heval
  rw [← heval]; exact Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_pi hpi]; rfl

/-- Zero expectation of scores: $\sum_{i=1}^n p_i(\theta)\, s_a(i; \theta) = 0$. -/
theorem sum_mul_paramScore_eq_zero {d n : ℕ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    {p : (Fin d → ℝ) → Fin n → ℝ} {θ : Fin d → ℝ} (hθ : θ ∈ Θ)
    (hsum : ∀ θ' ∈ Θ, ∑ i, p θ' i = 1) (hp : DifferentiableAt ℝ p θ)
    (hpos : ∀ i, p θ i ≠ 0) (a : Fin d) :
    ∑ i : Fin n, p θ i * paramScore p θ a i = 0 := by
  rw [← sum_fderiv_eq_zero_of_sum_eq_one hΘ hθ hsum hp (Pi.single a 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [paramScore_def, fderiv_pi (differentiableAt_pi.mp hp)]
  simp only [ContinuousLinearMap.coe_pi', ← mul_assoc, mul_inv_cancel₀ (hpos i), one_mul]

/-- Tangent vector $\mathrm{d}p_\theta(v) \in T_0 \Delta_n$ of a parametric statistical model. -/
noncomputable def paramTangentVec {d n : ℕ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    {p : (Fin d → ℝ) → Fin n → ℝ} {θ : Fin d → ℝ} (hθ : θ ∈ Θ)
    (hsum : ∀ θ' ∈ Θ, ∑ i, p θ' i = 1) (hp : DifferentiableAt ℝ p θ)
    (v : Fin d → ℝ) : simplexTangent (Fin n) :=
  ⟨fderiv ℝ p θ v, sum_fderiv_eq_zero_of_sum_eq_one hΘ hθ hsum hp v⟩

@[simp] theorem paramTangentVec_apply {d n : ℕ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    {p : (Fin d → ℝ) → Fin n → ℝ} {θ : Fin d → ℝ} (hθ : θ ∈ Θ)
    (hsum : ∀ θ' ∈ Θ, ∑ i, p θ' i = 1) (hp : DifferentiableAt ℝ p θ)
    (v : Fin d → ℝ) (i : Fin n) :
    (paramTangentVec hΘ hθ hsum hp v).val i = fderiv ℝ p θ v i := by rfl

/-- Pullback identity $(p^* g^{\mathrm{FR}})_\theta(e_a, e_b) = I_{ab}(\theta)$. -/
theorem fisherRaoInner_fderiv_eq_paramFisher {d n : ℕ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    {p : (Fin d → ℝ) → Fin n → ℝ} {θ : Fin d → ℝ} (hθ : θ ∈ Θ)
    (hp_pos : ∀ i, 0 < p θ i) (hsum : ∀ θ' ∈ Θ, ∑ i, p θ' i = 1)
    (hp : DifferentiableAt ℝ p θ) (a b : Fin d) :
    fisherRaoInner (OpenProbSimplex.ofFun (p θ) hp_pos (hsum θ hθ))
      (paramTangentVec hΘ hθ hsum hp (Pi.single a 1))
      (paramTangentVec hΘ hθ hsum hp (Pi.single b 1)) =
      paramFisherMatrix p θ a b := by
  simp only [fisherRaoInner_def, OpenProbSimplex.ofFun_weights, paramTangentVec_apply,
    paramFisherMatrix_apply, paramScore_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_pi (differentiableAt_pi.mp hp)]; simp only [ContinuousLinearMap.coe_pi']
  have hpi : p θ i ≠ 0 := (hp_pos i).ne'; field_simp

private lemma dotProduct_mulVec_paramFisherMatrix {d n : ℕ} (p : (Fin d → ℝ) → Fin n → ℝ)
    (θ ξ : Fin d → ℝ) :
    star ξ ⬝ᵥ (paramFisherMatrix p θ *ᵥ ξ) =
      ∑ i : Fin n, p θ i * (∑ a : Fin d, ξ a * paramScore p θ a i) ^ 2 := by
  have hL : star ξ ⬝ᵥ (paramFisherMatrix p θ *ᵥ ξ) =
      ∑ a : Fin d, ∑ i : Fin n,
        ∑ b : Fin d, ξ a * (p θ i * paramScore p θ a i * paramScore p θ b i * ξ b) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, paramFisherMatrix_apply, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; simp only [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `paramFisherMatrix p θ` for nonnegative models. -/
theorem posSemidef_paramFisherMatrix {d n : ℕ} {p : (Fin d → ℝ) → Fin n → ℝ} {θ : Fin d → ℝ}
    (hp : ∀ i, 0 ≤ p θ i) : (paramFisherMatrix p θ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_paramFisherMatrix p θ) fun ξ ↦ ?_
  rw [dotProduct_mulVec_paramFisherMatrix]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)

/-- Positive definiteness of $I(\theta)$ is equivalent to injectivity of $\mathrm{d}p_\theta$. -/
theorem posDef_paramFisherMatrix_iff_injective {d n : ℕ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    {p : (Fin d → ℝ) → Fin n → ℝ} {θ : Fin d → ℝ} (hθ : θ ∈ Θ)
    (hp_pos : ∀ i, 0 < p θ i) (hsum : ∀ θ' ∈ Θ, ∑ i, p θ' i = 1)
    (hp : DifferentiableAt ℝ p θ) :
    (paramFisherMatrix p θ).PosDef ↔ Function.Injective (fderiv ℝ p θ) := by
  have hquad : ∀ ξ : Fin d → ℝ,
      star ξ ⬝ᵥ (paramFisherMatrix p θ *ᵥ ξ) =
        fisherRaoInner (OpenProbSimplex.ofFun (p θ) hp_pos (hsum θ hθ))
          (paramTangentVec hΘ hθ hsum hp ξ) (paramTangentVec hΘ hθ hsum hp ξ) := by
    intro ξ; rw [dotProduct_mulVec_paramFisherMatrix, fisherRaoInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hxi : ξ = ∑ a : Fin d, ξ a • Pi.single a (1 : ℝ) := by ext b; simp [Pi.single_apply]
    have hmap : fderiv ℝ p θ (∑ a : Fin d, ξ a • Pi.single a (1 : ℝ)) =
        ∑ a : Fin d, ξ a • fderiv ℝ p θ (Pi.single a 1) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
    have hlin : fderiv ℝ p θ ξ i = ∑ a : Fin d, ξ a * fderiv ℝ p θ (Pi.single a 1) i := by
      conv_lhs => rw [hxi]
      rw [hmap]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [OpenProbSimplex.ofFun_weights, paramTangentVec_apply, hlin, paramScore_def]
    rw [fderiv_pi (differentiableAt_pi.mp hp)]; simp only [ContinuousLinearMap.coe_pi']
    have hpi : p θ i ≠ 0 := (hp_pos i).ne'
    have hmul : (∑ a : Fin d, ξ a * ((p θ i)⁻¹ * fderiv ℝ (fun θ' ↦ p θ' i) θ (Pi.single a 1))) =
        (p θ i)⁻¹ * ∑ a : Fin d, ξ a * fderiv ℝ (fun θ' ↦ p θ' i) θ (Pi.single a 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, mul_pow]; field_simp
  rw [Matrix.posDef_iff_dotProduct_mulVec, injective_iff_map_eq_zero (fderiv ℝ p θ)]
  refine ⟨fun ⟨_, hpos⟩ ξ hξ ↦ ?_, fun hinj ↦ ⟨isSymm_paramFisherMatrix p θ, fun ξ hξ ↦ ?_⟩⟩
  · by_contra hne; have h1 := hpos hne
    rw [hquad, show paramTangentVec hΘ hθ hsum hp ξ = 0 from by ext i; simp [hξ]] at h1
    simp [fisherRaoInner_def] at h1
  · rw [hquad]; refine fisherRaoInner_pos_of_ne_zero _ fun htan ↦ hξ (hinj ξ ?_)
    ext i; exact congrArg (fun v : simplexTangent (Fin n) ↦ v.val i) htan

/-- Bartlett's second-order identity:
$-\sum_{i=1}^n p_i(\theta)\, \partial_{\theta_b}\partial_{\theta_a} \log p_i(\theta) =
I_{ab}(\theta)$. -/
theorem bartlett_identity {d n : ℕ} {Θ : Set (Fin d → ℝ)} (hΘ : IsOpen Θ)
    {p : (Fin d → ℝ) → Fin n → ℝ} {θ : Fin d → ℝ} (hθ : θ ∈ Θ)
    (hp_pos : ∀ θ' ∈ Θ, ∀ i, 0 < p θ' i) (hsum : ∀ θ' ∈ Θ, ∑ i, p θ' i = 1)
    (hp : ContDiffOn ℝ 2 p Θ) (a b : Fin d) :
    -∑ i : Fin n, p θ i *
        fderiv ℝ (fun θ' ↦ fderiv ℝ (fun x ↦ Real.log (p x i)) θ' (Pi.single a 1)) θ
          (Pi.single b 1) =
      paramFisherMatrix p θ a b := by
  let ea : Fin d → ℝ := Pi.single a 1; let eb : Fin d → ℝ := Pi.single b 1
  have hp_at : ContDiffAt ℝ 2 p θ := hp.contDiffAt (hΘ.mem_nhds hθ)
  have hp_diff : ∀ θ' ∈ Θ, DifferentiableAt ℝ p θ' :=
    fun θ' hθ' ↦ (hp.differentiableOn (by norm_num) θ' hθ').differentiableAt (hΘ.mem_nhds hθ')
  have hp_i_diff : ∀ i, ∀ θ' ∈ Θ, DifferentiableAt ℝ (fun x ↦ p x i) θ' :=
    fun i θ' hθ' ↦ (differentiableAt_pi.mp (hp_diff θ' hθ')) i
  have hg_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun θ' ↦ fderiv ℝ (fun x ↦ p x i) θ' ea) θ :=
    fun i ↦ (((contDiffAt_pi.1 hp_at) i).fderiv_right (by norm_num)).differentiableAt one_ne_zero
      |>.clm_apply (differentiableAt_const ea)
  have hsum_snd : ∑ i : Fin n, fderiv ℝ (fun θ' ↦ fderiv ℝ (fun x ↦ p x i) θ' ea) θ eb = 0 := by
    have h1 := (fderiv_fun_sum fun i (_ : i ∈ Finset.univ) ↦ hg_diff i).symm
    have hev : (fun θ' ↦ ∑ i : Fin n, fderiv ℝ (fun x ↦ p x i) θ' ea) =ᶠ[𝓝 θ]
        fun _ ↦ (0 : ℝ) := by
      refine Filter.eventually_of_mem (hΘ.mem_nhds hθ) fun θ' hθ' ↦ ?_
      rw [← sum_fderiv_eq_zero_of_sum_eq_one hΘ hθ' hsum (hp_diff θ' hθ') ea]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [fderiv_pi (differentiableAt_pi.mp (hp_diff θ' hθ'))]; rfl
    rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) θ).fderiv] at h1
    simpa using congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L eb) h1
  have hterm : ∀ i : Fin n,
      p θ i * fderiv ℝ (fun θ' ↦ fderiv ℝ (fun x ↦ Real.log (p x i)) θ' ea) θ eb =
        fderiv ℝ (fun θ' ↦ fderiv ℝ (fun x ↦ p x i) θ' ea) θ eb -
          p θ i * paramScore p θ a i * paramScore p θ b i := by
    intro i
    have hev : (fun θ' ↦ fderiv ℝ (fun x ↦ Real.log (p x i)) θ' ea) =ᶠ[𝓝 θ]
        fun θ' ↦ (p θ' i)⁻¹ * fderiv ℝ (fun x ↦ p x i) θ' ea :=
      Filter.eventually_of_mem (hΘ.mem_nhds hθ) fun θ' hθ' ↦
        (paramScore_eq_fderiv_log (hp_i_diff i θ' hθ') (hp_pos θ' hθ' i).ne' a).symm
    have hinv : HasFDerivAt (fun θ' ↦ (p θ' i)⁻¹)
        ((-(p θ i ^ 2)⁻¹) • fderiv ℝ (fun x ↦ p x i) θ) θ :=
      (hasDerivAt_inv (hp_pos θ hθ i).ne').comp_hasFDerivAt θ (hp_i_diff i θ hθ).hasFDerivAt
    have hprod : HasFDerivAt (fun θ' ↦ (p θ' i)⁻¹ * fderiv ℝ (fun x ↦ p x i) θ' ea)
        ((p θ i)⁻¹ • fderiv ℝ (fun θ' ↦ fderiv ℝ (fun x ↦ p x i) θ' ea) θ +
          fderiv ℝ (fun x ↦ p x i) θ ea •
            ((-(p θ i ^ 2)⁻¹) • fderiv ℝ (fun x ↦ p x i) θ)) θ :=
      hinv.mul (hg_diff i).hasFDerivAt
    rw [hev.fderiv_eq, hprod.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, paramScore_def, ea, eb]
    have hpi : p θ i ≠ 0 := (hp_pos θ hθ i).ne'; field_simp; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, hsum_snd, zero_sub, neg_neg]
  rfl

/-- Coordinate metric matrix $G_{ab}(p) = \frac{\delta_{ab}}{p_a} + \frac{1}{p_{n-1}}$. -/
noncomputable def fisherRaoCoordMatrix {n : ℕ} [NeZero n] (p : OpenProbSimplex (Fin n)) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun a b ↦
    (if a = b then (p.toProbSimplex.weights (coordFin a))⁻¹ else 0) +
      (p.toProbSimplex.weights (lastFin n))⁻¹

@[simp, grind =]
theorem fisherRaoCoordMatrix_apply {n : ℕ} [NeZero n] (p : OpenProbSimplex (Fin n))
    (a b : Fin (n - 1)) :
    fisherRaoCoordMatrix p a b =
      (if a = b then (p.toProbSimplex.weights (coordFin a))⁻¹ else 0) +
        (p.toProbSimplex.weights (lastFin n))⁻¹ := by
  rfl

/-- Coordinate inner product `fisherRaoInner p (tangentBasisVec n a) (tangentBasisVec n b)`. -/
theorem fisherRaoInner_tangentBasisVec {n : ℕ} [NeZero n] (p : OpenProbSimplex (Fin n))
    (a b : Fin (n - 1)) :
    fisherRaoInner p (tangentBasisVec n a) (tangentBasisVec n b) = fisherRaoCoordMatrix p a b := by
  rw [fisherRaoInner_def, fisherRaoCoordMatrix_apply, sum_fin_split]
  have h1 : (∑ c : Fin (n - 1),
      (tangentBasisVec n a).val (coordFin c) * (tangentBasisVec n b).val (coordFin c) /
        p.toProbSimplex.weights (coordFin c)) =
      if a = b then (p.toProbSimplex.weights (coordFin a))⁻¹ else 0 := by
    have hterm : ∀ c : Fin (n - 1),
        (tangentBasisVec n a).val (coordFin c) * (tangentBasisVec n b).val (coordFin c) /
          p.toProbSimplex.weights (coordFin c) =
          if c = a then (if a = b then (p.toProbSimplex.weights (coordFin a))⁻¹ else 0) else 0 :=
        fun c ↦ by
      have hcn : (coordFin c).val ≠ n - 1 := by simp; omega
      simp only [tangentBasisVec_apply, hcn, ↓reduceIte, sub_zero]
      by_cases hca : c = a
      · subst hca; by_cases hcb : c = b
        · subst hcb; simp
        · have hne : (coordFin c).val ≠ b.val := fun h ↦ hcb (Fin.ext h); simp [hcb, hne]
      · have hne : (coordFin c).val ≠ a.val := fun h ↦ hca (Fin.ext h); simp [hca, hne]
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_ite_eq']; simp
  have h2 : (tangentBasisVec n a).val (lastFin n) * (tangentBasisVec n b).val (lastFin n) /
      p.toProbSimplex.weights (lastFin n) = (p.toProbSimplex.weights (lastFin n))⁻¹ := by
    have hla : (lastFin n).val ≠ a.val := by simp; omega
    have hlb : (lastFin n).val ≠ b.val := by simp; omega
    simp [tangentBasisVec_apply, hla, hlb]
  rw [h1, h2]

/-- Explicit inverse metric matrix
$\bigl(g^{\mathrm{FR}}(p)\bigr)^{ab} = p_a \delta_{ab} - p_a p_b$. -/
noncomputable def fisherRaoCoordInvMatrix {n : ℕ} (p : OpenProbSimplex (Fin n)) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun a b ↦
    (if a = b then p.toProbSimplex.weights (coordFin a) else 0) -
      p.toProbSimplex.weights (coordFin a) * p.toProbSimplex.weights (coordFin b)

@[simp, grind =]
theorem fisherRaoCoordInvMatrix_apply {n : ℕ} (p : OpenProbSimplex (Fin n))
    (a b : Fin (n - 1)) :
    fisherRaoCoordInvMatrix p a b =
      (if a = b then p.toProbSimplex.weights (coordFin a) else 0) -
        p.toProbSimplex.weights (coordFin a) * p.toProbSimplex.weights (coordFin b) := by rfl

private lemma sum_coordFin_weights {n : ℕ} [NeZero n] (p : OpenProbSimplex (Fin n)) :
    ∑ a : Fin (n - 1), p.toProbSimplex.weights (coordFin a) =
      1 - p.toProbSimplex.weights (lastFin n) := by
  have hsum := openProbSimplex_sum_weights p; rw [sum_fin_split] at hsum; linarith

/-- Right inverse identity $G(p) G(p)^{-1} = I_{n-1}$ in global simplex coordinates. -/
theorem fisherRaoCoordMatrix_mul_inv {n : ℕ} [NeZero n] (p : OpenProbSimplex (Fin n)) :
    fisherRaoCoordMatrix p * fisherRaoCoordInvMatrix p = 1 := by
  ext a c
  simp only [Matrix.mul_apply, fisherRaoCoordMatrix_apply, fisherRaoCoordInvMatrix_apply,
    Matrix.one_apply]
  set θ : Fin (n - 1) → ℝ := fun b ↦ p.toProbSimplex.weights (coordFin b)
  set θn : ℝ := p.toProbSimplex.weights (lastFin n)
  have hθa : θ a ≠ 0 := openProbSimplex_ne_zero p (coordFin a)
  have hθn : θn ≠ 0 := openProbSimplex_ne_zero p (lastFin n)
  have hexpand : ∀ b : Fin (n - 1),
      ((if a = b then (θ a)⁻¹ else 0) + θn⁻¹) * ((if b = c then θ b else 0) - θ b * θ c) =
        (if b = a then (if b = c then (1 : ℝ) else 0) else 0) - (if b = a then θ c else 0) +
          (if b = c then θ b * θn⁻¹ else 0) - θ b * (θ c * θn⁻¹) := fun b ↦ by
    by_cases hab : a = b <;> by_cases hbc : b = c
    · subst hab hbc; simp only [↓reduceIte]; field_simp; ring
    · subst hab; simp only [↓reduceIte, hbc]; field_simp; ring
    · subst hbc; simp only [hab, Ne.symm hab, ↓reduceIte]; ring
    · simp only [hab, Ne.symm hab, ↓reduceIte, hbc]; ring
  rw [Finset.sum_congr rfl fun b _ ↦ hexpand b, sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', ← Finset.sum_mul,
    sum_coordFin_weights p]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp; ring

/-- Left inverse identity $G(p)^{-1} G(p) = I_{n-1}$ in global simplex coordinates. -/
theorem fisherRaoCoordInvMatrix_mul {n : ℕ} [NeZero n] (p : OpenProbSimplex (Fin n)) :
    fisherRaoCoordInvMatrix p * fisherRaoCoordMatrix p = 1 := by
  have hG : (fisherRaoCoordMatrix p)ᵀ = fisherRaoCoordMatrix p := by
    ext a b; by_cases hab : a = b
    · subst hab; rfl
    · simp [hab, Ne.symm hab]
  have hM : (fisherRaoCoordInvMatrix p)ᵀ = fisherRaoCoordInvMatrix p := by
    ext a b; by_cases hab : a = b
    · subst hab; rfl
    · simp [hab, Ne.symm hab, mul_comm]
  have hmul := congrArg Matrix.transpose (fisherRaoCoordMatrix_mul_inv p)
  rwa [Matrix.transpose_mul, hG, hM, Matrix.transpose_one] at hmul

/-- Determinant formula $\det G(p) = \prod_{i=0}^{n-1} p_i^{-1}$. -/
theorem det_fisherRaoCoordMatrix {n : ℕ} [NeZero n] (p : OpenProbSimplex (Fin n)) :
    (fisherRaoCoordMatrix p).det = ∏ i : Fin n, (p.toProbSimplex.weights i)⁻¹ := by
  set θ : Fin (n - 1) → ℝ := fun a ↦ p.toProbSimplex.weights (coordFin a)
  set θn : ℝ := p.toProbSimplex.weights (lastFin n)
  let D : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.diagonal fun a ↦ (θ a)⁻¹
  have hDeq : fisherRaoCoordMatrix p =
      D + Matrix.replicateCol Unit (fun _ : Fin (n - 1) ↦ (1 : ℝ)) *
        Matrix.replicateRow Unit (fun _ : Fin (n - 1) ↦ θn⁻¹) := by
    ext a b; by_cases hab : a = b <;> simp [D, hab, Matrix.mul_apply, θ, θn]
  have hDdet : D.det = ∏ a : Fin (n - 1), (θ a)⁻¹ := Matrix.det_diagonal
  have hDunit : IsUnit D.det := hDdet ▸ IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun a _ ↦
    inv_ne_zero (openProbSimplex_ne_zero p (coordFin a)))
  rw [hDeq, Matrix.det_add_replicateCol_mul_replicateRow hDunit, hDdet]
  have hDinv : D⁻¹ = Matrix.diagonal θ := Matrix.inv_eq_right_inv (by
    ext a b; by_cases hab : a = b
    · subst hab; simp only [Matrix.mul_diagonal, Matrix.one_apply_eq, D, Matrix.diagonal_apply_eq]
      exact inv_mul_cancel₀ (openProbSimplex_ne_zero p (coordFin a))
    · simp [D, hab])
  have hθsum : ∑ a : Fin (n - 1), θ a = 1 - θn := sum_coordFin_weights p
  have hquad : ((1 : Matrix Unit Unit ℝ) +
      Matrix.replicateRow Unit (fun _ : Fin (n - 1) ↦ θn⁻¹) * D⁻¹ *
        Matrix.replicateCol Unit (fun _ : Fin (n - 1) ↦ (1 : ℝ))).det = θn⁻¹ := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, hDinv, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, ← Finset.mul_sum, hθsum]
    have hθn : θn ≠ 0 := openProbSimplex_ne_zero p (lastFin n); field_simp; ring
  rw [hquad]; exact (prod_fin_split (fun i ↦ (p.toProbSimplex.weights i)⁻¹)).symm

/-- Riemannian volume density $\sqrt{\det G(p)} = \bigl(\sqrt{\prod_{i=0}^{n-1} p_i}\bigr)^{-1}$. -/
theorem sqrt_det_fisherRaoCoordMatrix {n : ℕ} [NeZero n] (p : OpenProbSimplex (Fin n)) :
    Real.sqrt (fisherRaoCoordMatrix p).det =
      (Real.sqrt (∏ i : Fin n, p.toProbSimplex.weights i))⁻¹ := by
  rw [det_fisherRaoCoordMatrix, ← Real.sqrt_inv, Finset.prod_inv_distrib]

/-- Regular 1-parameter statistical submanifold on `Fin 3` with positive-definite Fisher matrix. -/
theorem posDef_fin3LineModel :
    let p : (Fin 1 → ℝ) → Fin 3 → ℝ := fun θ ↦ ![θ 0, θ 0, 1 - 2 * θ 0]
    (paramFisherMatrix p (fun _ ↦ 1 / 4)).PosDef := by
  intro p
  let Θ : Set (Fin 1 → ℝ) := { θ | 0 < θ 0 ∧ θ 0 < 1 / 2 }
  have hΘ : IsOpen Θ :=
    (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_Iio.preimage (continuous_apply 0))
  have hθ : (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) ∈ Θ := ⟨by norm_num, by norm_num⟩
  have hp_pos : ∀ i : Fin 3, 0 < p (fun _ ↦ 1 / 4) i := fun i ↦ by
    fin_cases i
    · simp [p]
    · simp [p]
    · simp [p]; norm_num
  have hsum : ∀ θ' ∈ Θ, ∑ i : Fin 3, p θ' i = 1 := fun θ' _ ↦ by
    simp [p, Fin.sum_univ_three]; ring
  let pr : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  let L : (Fin 1 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![pr, pr, (-2 : ℝ) • pr]
  have hp_has : HasFDerivAt p L (fun _ ↦ 1 / 4) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : Fin 1 → ℝ ↦
        p ((fun _ : Fin 1 ↦ (1 / 4 : ℝ)) + h) - p (fun _ ↦ 1 / 4) - L h) = 0 := by
      ext h i; fin_cases i
      · simp [p, L, pr]
      · simp [p, L, pr]
      · simp [p, L, pr]; ring
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  rw [posDef_paramFisherMatrix_iff_injective hΘ hθ hp_pos hsum hp_has.differentiableAt,
    injective_iff_map_eq_zero, hp_has.fderiv]
  intro ξ hξ; ext a; fin_cases a; simpa [L, pr] using congrArg (fun v : Fin 3 → ℝ ↦ v 0) hξ

/-- Redundant 2-parameter model on `Fin 3` with positive-semidefinite, singular Fisher matrix. -/
theorem not_posDef_fin3DegenerateModel :
    let p : (Fin 2 → ℝ) → Fin 3 → ℝ := fun θ ↦
      ![θ 0 + θ 1, 1 / 2 - (θ 0 + θ 1) / 2, 1 / 2 - (θ 0 + θ 1) / 2]
    let θ₀ : Fin 2 → ℝ := fun _ ↦ 1 / 4
    (paramFisherMatrix p θ₀).PosSemidef ∧ ¬ (paramFisherMatrix p θ₀).PosDef := by
  intro p θ₀
  refine ⟨posSemidef_paramFisherMatrix fun i ↦ by fin_cases i <;> simp [p, θ₀] <;> norm_num,
    fun hpd ↦ ?_⟩
  have hp_pos : ∀ i : Fin 3, 0 < p θ₀ i := fun i ↦ by fin_cases i <;> simp [p, θ₀] <;> norm_num
  have hsum : ∀ θ' ∈ (Set.univ : Set (Fin 2 → ℝ)), ∑ i : Fin 3, p θ' i = 1 := fun θ' _ ↦ by
    simp [p, Fin.sum_univ_three]; ring
  let s : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![s, (-1 / 2 : ℝ) • s, (-1 / 2 : ℝ) • s]
  have hp_has : HasFDerivAt p L θ₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : Fin 2 → ℝ ↦ p (θ₀ + h) - p θ₀ - L h) = 0 := by
      ext h i; fin_cases i <;> simp [p, L, s] <;> ring
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  have hinj := (posDef_paramFisherMatrix_iff_injective isOpen_univ (Set.mem_univ θ₀) hp_pos hsum
    hp_has.differentiableAt).mp hpd
  let ξ : Fin 2 → ℝ := ![1, -1]
  have hξ_ne : ξ ≠ 0 := fun h ↦ by simpa [ξ] using congrArg (fun v : Fin 2 → ℝ ↦ v 0) h
  have hker : fderiv ℝ p θ₀ ξ = 0 := by rw [hp_has.fderiv]; ext i; fin_cases i <;> simp [L, s, ξ]
  exact hξ_ne ((injective_iff_map_eq_zero (fderiv ℝ p θ₀)).mp hinj ξ hker)

end FisherRaoMetric

end InformationTheory
