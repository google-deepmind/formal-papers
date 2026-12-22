module

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.Complementarity.MPEC
public import Mathlib.Geometry.Convex.Cone.Pointed

import PaperLib.Optimization.Complementarity.AffineMPEC
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Positive-Linear Independence, MPECs, and Scholtes Global Relaxation

This module develops positive-linear independence, Mathematical Programs with Equilibrium
Constraints (MPECs), C-stationarity, MPEC-MFCQ, and the Scholtes global relaxation scheme under
standard Lean axioms, factored onto the canonical `Optimization.PositiveLinearIndependent` and
`Optimization.MPEC` carriers (with `Empty` inequality index type):

1. **Positive-linear independence (`Complementarity.PositiveLinearIndependent`)**: Motzkin–Farkas
   primal-dual characterization `positiveLinearIndependent_iff_exists_pos_apply` on `StrongDual ℝ E`
   in arbitrary real seminormed spaces, Hilbert-space inner-product and gradient characterizations,
   and exact equivalence with `Optimization.NonlinearProgram.HasMFCQ` for inequality-only programs.
2. **MPECs, complementarity index sets, C-stationarity, and MPEC-MFCQ (`Complementarity.MPEC`)**:
   feasibility equivalences (minimum and dot-product formulations plus bridge to
   `Complementarity.IsNCPSolution`), the partition into `indexG`, `indexH`, and `indexGH`,
   Clarke stationarity (`MPEC.IsCStationary`), the tightened nonlinear program
   (`MPEC.tightenedNLP`), and MPEC-MFCQ (`MPEC.HasMPECMFCQ`) with linear-independence,
   tightened-NLP `HasMFCQ`, and gradient characterizations.
3. **Scholtes global relaxation (`MPEC.scholtesNLP`)**: embedding an MPEC as a family of
   inequality-constrained nonlinear programs parameterized by `t : ℝ`, with feasibility and
   product-constraint Fréchet derivative formulas.
4. **Affine MPEC convergence and local regularity (Scholtes; Hoheisel–Kanzow–Schwartz)**:
   closedness of finitely generated pointed cones (`isClosed_pointedCone_of_fg`), local persistence
   of `HasMFCQ` for `P.scholtesNLP t` under `P.HasMPECMFCQ`
   (`MPEC.exists_nhds_hasMFCQ_scholtesNLP_of_hasMPECMFCQ`), and C-stationarity of limit points of
   relaxed KKT sequences (`MPEC.isCStationary_of_tendsto_isKKTPoint_scholtesNLP`).
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: biactive affine MPEC satisfying MPEC-MFCQ,
   C-stationarity, and local relaxed MFCQ; failure of MPEC-MFCQ for opposing active constraints;
   biactive affine MPEC with positively linearly independent active derivatives yet failing
   MPEC-MFCQ; and a feasible biactive point satisfying MPEC-MFCQ while failing C-stationarity.

## References

* Qingna Li, Zhen Li, Alain Zemkoho, *Bilevel hyperparameter optimization for support vector
  classification: theoretical analysis and a solution method*, arXiv:2110.01697 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Complementarity

private lemma sum_subtype_eq_sum_of_support {M ι : Type*} [AddCommMonoid M] [Module ℝ M]
    [Fintype ι] (S : Set ι) [Fintype {i : ι // i ∈ S}] (c : ι → ℝ) (v : ι → M)
    (hsupp : ∀ i, i ∉ S → c i = 0) :
    (∑ i : {i : ι // i ∈ S}, c i.val • v i.val) = ∑ i : ι, c i • v i := by
  classical
  rw [← Finset.sum_image (f := fun i ↦ c i • v i) (g := Subtype.val)
    (fun _ _ _ _ h ↦ Subtype.ext h)]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    have hnot : i ∉ S := fun hS ↦ hi (Finset.mem_image.2 ⟨⟨i, hS⟩, Finset.mem_univ _, rfl⟩)
    rw [hsupp i hnot, zero_smul]

/-! ### 1. Positive-Linear Independence and Motzkin–Farkas Duality -/

section PositiveLinearIndependence

/-- A family of vectors `v : ι → E` is **positively linearly independent** if no nontrivial
nonnegative real linear combination vanishes. -/
@[expose]
def PositiveLinearIndependent {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) : Prop :=
  Optimization.PositiveLinearIndependent v (isEmptyElim : Empty → E)

/-- Logical equivalence unfolding `Complementarity.PositiveLinearIndependent`. -/
@[simp, grind =]
theorem positiveLinearIndependent_iff {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    (v : ι → E) :
    PositiveLinearIndependent v ↔
      ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i • v i = 0) → ∀ i, c i = 0 :=
  Optimization.positiveLinearIndependent_isEmpty_right_iff_fintype v isEmptyElim

/-- Definitional unfolding of `Complementarity.PositiveLinearIndependent`. -/
theorem positiveLinearIndependent_def {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    (v : ι → E) :
    PositiveLinearIndependent v =
      (∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i • v i = 0) → ∀ i, c i = 0) :=
  propext (positiveLinearIndependent_iff v)

/-- Failure of positive-linear independence is witnessed by nonnegative coefficients with at least
one strictly positive entry whose weighted sum vanishes. -/
theorem not_positiveLinearIndependent_iff {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    {v : ι → E} :
    ¬ PositiveLinearIndependent v ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧ ∑ i, c i • v i = 0 := by
  rw [positiveLinearIndependent_iff]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, ⟨i, hi⟩, hsum⟩ hpli ↦ hi.ne' (hpli c hc hsum i)⟩
  push Not at h
  rcases h with ⟨c, hc, hsum, i, hi⟩
  exact ⟨c, hc, ⟨i, lt_of_le_of_ne (hc i) (Ne.symm hi)⟩, hsum⟩

/-- Precomposition with an injective index map preserves positive-linear independence. -/
theorem PositiveLinearIndependent.comp {E ι κ : Type*} [AddCommMonoid E] [Module ℝ E]
    {v : ι → E} (hv : PositiveLinearIndependent v)
    (e : κ → ι) (he : Function.Injective e) :
    PositiveLinearIndependent (v ∘ e) := by
  rw [PositiveLinearIndependent, Optimization.positiveLinearIndependent_isEmpty_right_iff] at hv ⊢
  intro c hc hsum
  let c' : ι →₀ ℝ := Finsupp.mapDomain e c
  have hc' : ∀ i, 0 ≤ c' i := fun i ↦ by
    change 0 ≤ (c.sum fun k a ↦ Finsupp.single (e k) a) i
    rw [Finsupp.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : e k = i
      · subst hk; simpa using hc k
      · dsimp only; rw [Finsupp.single_eq_of_ne (Ne.symm hk)]
  have hsum' : c'.sum (fun i a ↦ a • v i) = 0 := by
    simpa [c', Finsupp.sum_mapDomain_index, zero_smul, add_smul, Function.comp_def] using hsum
  exact Finsupp.mapDomain_injective he (by simpa [c'] using hv c' hc' hsum')

/-- Existence of a direction on which every functional `f i` is strictly positive implies
positive-linear independence of `f`. -/
theorem positiveLinearIndependent_of_exists_pos_apply {E ι : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : ι → StrongDual ℝ E}
    (hd : ∃ d : E, ∀ i, 0 < f i d) : PositiveLinearIndependent f := by
  classical
  rw [PositiveLinearIndependent, Optimization.positiveLinearIndependent_isEmpty_right_iff]
  rcases hd with ⟨d, hd⟩
  intro a ha hsum
  have heval : ∑ i ∈ a.support, a i * f i d = 0 := by
    have h1 : (a.sum fun i c ↦ c • f i) d = 0 := by rw [hsum]; rfl
    simpa [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply] using h1
  have hsupp : ∀ i ∈ a.support, a i = 0 := fun i hi ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ mul_nonneg (ha j) (hd j).le).1 heval i hi
    exact (mul_eq_zero.1 hterm).resolve_right (hd i).ne'
  exact Finsupp.ext fun i ↦
    if hi : i ∈ a.support then hsupp i hi else Finsupp.notMem_support_iff.1 hi

/-- **Motzkin–Farkas equivalence on `StrongDual ℝ E`**: a finite family of continuous linear
functionals on any real seminormed space is positively linearly independent iff there exists a
direction `d : E` on which every functional is strictly positive. -/
theorem positiveLinearIndependent_iff_exists_pos_apply {E ι : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι] (f : ι → StrongDual ℝ E) :
    PositiveLinearIndependent f ↔ ∃ d : E, ∀ i, 0 < f i d := by
  let := Fintype.ofFinite ι
  refine ⟨fun hf ↦ ?_, positiveLinearIndependent_of_exists_pos_apply⟩
  rw [positiveLinearIndependent_iff] at hf
  obtain ⟨c, d, hc_nn, hcsum, -, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_apply_pos
      (fun i ↦ (f i).toLinearMap)
  have hsum : ∑ i : ι, c i • f i = 0 := by
    ext v
    simpa [LinearMap.sum_apply, LinearMap.smul_apply] using
      congr_arg (fun L : Module.Dual ℝ E ↦ L v) hcsum
  have hc0 := hf c hc_nn hsum
  exact ⟨d, fun i ↦ by simpa [hc0 i] using hpos i⟩

/-- Inner-product Motzkin–Farkas characterization of positive-linear independence on a complete
real inner product space. -/
theorem positiveLinearIndependent_iff_exists_pos_inner {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Finite ι] (v : ι → E) :
    PositiveLinearIndependent v ↔ ∃ d : E, ∀ i, 0 < ⟪v i, d⟫_ℝ := by
  let := Fintype.ofFinite ι
  have hiff : PositiveLinearIndependent v ↔
      PositiveLinearIndependent (fun i ↦ InnerProductSpace.toDual ℝ E (v i)) := by
    simp only [positiveLinearIndependent_iff]
    refine ⟨fun hv c hc hsum ↦ hv c hc ?_, fun hev c hc hsum ↦ hev c hc ?_⟩
    · apply (InnerProductSpace.toDual ℝ E).injective
      simpa [map_sum, map_smul, map_zero] using hsum
    · rw [← map_zero (InnerProductSpace.toDual ℝ E), ← hsum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hiff, positiveLinearIndependent_iff_exists_pos_apply]
  exact exists_congr fun d ↦ forall_congr' fun i ↦ by
    rw [InnerProductSpace.toDual_apply_apply]

/-- Gradient characterization of positive-linear independence for Fréchet derivatives on a
complete real inner product space. -/
theorem positiveLinearIndependent_iff_gradient {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Finite ι]
    (f : ι → E → ℝ) (x : E) :
    PositiveLinearIndependent (fun i ↦ fderiv ℝ (f i) x) ↔
      PositiveLinearIndependent (fun i ↦ ∇ (f i) x) := by
  let := Fintype.ofFinite ι
  rw [positiveLinearIndependent_iff_exists_pos_apply,
    positiveLinearIndependent_iff_exists_pos_inner]
  exact exists_congr fun d ↦ forall_congr' fun i ↦ by simp

/-- Subtype positive-linear independence characterization of `NonlinearProgram.HasMFCQ` for
inequality-only nonlinear programs. -/
theorem hasMFCQ_empty_iff_positiveLinearIndependent_subtype {E ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Optimization.NonlinearProgram E Empty ιIneq) (x : E)
    [Finite {j : ιIneq // j ∈ P.activeSet x}] :
    P.HasMFCQ x ↔
      PositiveLinearIndependent
        (fun j : {j : ιIneq // j ∈ P.activeSet x} ↦ fderiv ℝ (P.ineqCon j.val) x) := by
  let := Fintype.ofFinite {j : ιIneq // j ∈ P.activeSet x}
  rw [P.hasMFCQ_iff, positiveLinearIndependent_iff_exists_pos_apply]
  exact ⟨fun ⟨_, d, _, hd⟩ ↦ ⟨d, fun j ↦ hd j.val j.property⟩,
    fun ⟨d, hd⟩ ↦ ⟨linearIndependent_empty_type, d, fun i ↦ Empty.elim i, fun j hj ↦ hd ⟨j, hj⟩⟩⟩

/-- Multiplier-sum positive-linear independence characterization of `NonlinearProgram.HasMFCQ`
for inequality-only nonlinear programs. -/
theorem hasMFCQ_empty_iff_positiveLinearIndependent {E ιIneq : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E Empty ιIneq) (x : E) :
    P.HasMFCQ x ↔
      ∀ lam : ιIneq → ℝ, (∀ j, 0 ≤ lam j) → (∀ j, j ∉ P.activeSet x → lam j = 0) →
        (∑ j, lam j • fderiv ℝ (P.ineqCon j) x = 0) → ∀ j, lam j = 0 := by
  classical
  rw [hasMFCQ_empty_iff_positiveLinearIndependent_subtype, positiveLinearIndependent_iff]
  constructor
  · intro hpli lam hnn hsupp hsum j
    have hsumA : ∑ a : {j : ιIneq // j ∈ P.activeSet x},
        lam a.val • fderiv ℝ (P.ineqCon a.val) x = 0 := by
      rw [sum_subtype_eq_sum_of_support _ lam (fun k ↦ fderiv ℝ (P.ineqCon k) x) hsupp]
      exact hsum
    have hzeroA := hpli (fun a ↦ lam a.val) (fun a ↦ hnn a.val) hsumA
    by_cases hj : j ∈ P.activeSet x
    · exact hzeroA ⟨j, hj⟩
    · exact hsupp j hj
  · intro hall c hc hsum a
    let lam : ιIneq → ℝ := fun j ↦ if h : j ∈ P.activeSet x then c ⟨j, h⟩ else 0
    have hnn : ∀ j, 0 ≤ lam j := fun j ↦ by
      dsimp only [lam]; split_ifs with h
      · exact hc ⟨j, h⟩
      · exact le_rfl
    have hsupp : ∀ j, j ∉ P.activeSet x → lam j = 0 := fun j hj ↦ by
      simp only [lam, hj, dite_false]
    have hsumI : ∑ j : ιIneq, lam j • fderiv ℝ (P.ineqCon j) x = 0 := by
      rw [← sum_subtype_eq_sum_of_support _ lam (fun k ↦ fderiv ℝ (P.ineqCon k) x) hsupp]
      convert hsum using 2 with b
      dsimp only [lam]; split_ifs with h
      · rfl
      · exact absurd b.property h
    have h0 := hall lam hnn hsupp hsumI a.val
    dsimp only [lam] at h0; split_ifs at h0 with h
    · exact h0
    · exact absurd a.property h

/-- Every finitely generated pointed cone in a finite-dimensional real normed space is closed. -/
theorem isClosed_pointedCone_of_fg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : PointedCone ℝ V} (hC : C.FG) :
    IsClosed (C : Set V) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨f, hf_nn, hfx⟩ := hC.exists_cone_dual_nonneg_and_lt_zero hx
  have hmem : {y : V | f y < 0} ∈ 𝓝 x :=
    (isOpen_lt f.continuous_of_finiteDimensional continuous_const).mem_nhds hfx
  exact Filter.mem_of_superset hmem fun y hy hyC ↦ not_lt_of_ge (hf_nn y hyC) hy

end PositiveLinearIndependence

end Complementarity

namespace LinearIndependent

/-- Every linearly independent family over `ℝ` is positively linearly independent. -/
theorem positiveLinearIndependent {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {v : ι → E} (hv : LinearIndependent ℝ v) :
    Complementarity.PositiveLinearIndependent v := by
  rw [Complementarity.PositiveLinearIndependent,
    Optimization.positiveLinearIndependent_isEmpty_right_iff]
  intro a _ hsum
  exact linearIndependent_iff.1 hv a (by simpa [Finsupp.linearCombination_apply] using hsum)

end LinearIndependent

namespace Complementarity

/-! ### 2. Mathematical Programs with Equilibrium Constraints (MPEC) -/

/-- A mathematical program with equilibrium constraints (MPEC) over `E` with objective `obj` and
complementarity constraint pairs `0 ≤ compG i x ⊥ compH i x ≥ 0` (`i : ι`), realized as
`Optimization.MPEC E Empty ι` with empty standard inequality index type. -/
abbrev MPEC (E ι : Type*) := Optimization.MPEC E Empty ι

namespace MPEC

/-- Convenience constructor for an inequality-free `Complementarity.MPEC` from
`(obj, compG, compH)`. -/
@[expose]
def mk {E ι : Type*} (obj : E → ℝ) (compG compH : ι → E → ℝ) : MPEC E ι :=
  ⟨obj, Empty.elim, compG, compH⟩

/-- Extensionality for inequality-free MPECs (`Complementarity.MPEC E ι`). -/
@[ext]
theorem ext {E ι : Type*} {P Q : MPEC E ι}
    (hobj : P.obj = Q.obj) (hG : P.compG = Q.compG) (hH : P.compH = Q.compH) :
    P = Q :=
  Optimization.MPEC.ext hobj (funext fun j ↦ j.elim) hG hH

section Basic
variable {E ι : Type*}

/-- Feasibility predicate for an MPEC: for every `i`, `0 ≤ compG i x`, `0 ≤ compH i x`, and
`compG i x * compH i x = 0`. -/
@[expose]
def IsFeasible (P : MPEC E ι) (x : E) : Prop :=
  Optimization.MPEC.IsFeasible P x

/-- Logical equivalence unfolding `Complementarity.MPEC.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff (P : MPEC E ι) (x : E) :
    P.IsFeasible x ↔
      ∀ i, 0 ≤ P.compG i x ∧ 0 ≤ P.compH i x ∧ P.compG i x * P.compH i x = 0 := by
  simp only [IsFeasible, Optimization.MPEC.isFeasible_iff, IsEmpty.forall_iff, true_and]
  exact ⟨fun ⟨hG, hH, hmul⟩ i ↦ ⟨hG i, hH i, hmul i⟩,
    fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩⟩

/-- Definitional unfolding of `Complementarity.MPEC.IsFeasible`. -/
theorem isFeasible_def (P : MPEC E ι) (x : E) :
    P.IsFeasible x =
      (∀ i, 0 ≤ P.compG i x ∧ 0 ≤ P.compH i x ∧ P.compG i x * P.compH i x = 0) :=
  propext (isFeasible_iff P x)

/-- The feasible set `{x | P.IsFeasible x}` of `P`. -/
@[expose]
def feasibleSet (P : MPEC E ι) : Set E := Optimization.MPEC.feasibleSet P

/-- Definitional unfolding of `Complementarity.MPEC.feasibleSet`. -/
theorem feasibleSet_def (P : MPEC E ι) : P.feasibleSet = {x | P.IsFeasible x} := rfl

/-- Membership characterization of `Complementarity.MPEC.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff (P : MPEC E ι) {x : E} : x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- Minimum-function characterization of MPEC feasibility: `0 ≤ G_i, 0 ≤ H_i, G_i H_i = 0` iff
`min (G_i x) (H_i x) = 0` for all `i`. -/
theorem isFeasible_iff_min_eq_zero (P : MPEC E ι) (x : E) :
    P.IsFeasible x ↔ ∀ i, min (P.compG i x) (P.compH i x) = 0 := by
  rw [isFeasible_iff]
  refine forall_congr' fun i ↦ ⟨fun ⟨hG, hH, hmul⟩ ↦ ?_, fun hmin ↦ ?_⟩
  · rcases mul_eq_zero.1 hmul with hG0 | hH0
    · rw [hG0, min_eq_left hH]
    · rw [hH0, min_eq_right hG]
  · refine ⟨le_trans (le_of_eq hmin.symm) (min_le_left _ _),
      le_trans (le_of_eq hmin.symm) (min_le_right _ _), ?_⟩
    rcases min_choice (P.compG i x) (P.compH i x) with h | h
    · rw [← h, hmin, zero_mul]
    · rw [← h, hmin, mul_zero]

/-- Dot-product characterization of MPEC feasibility over a finite index type. -/
theorem isFeasible_iff_dotProduct [Fintype ι] (P : MPEC E ι) (x : E) :
    P.IsFeasible x ↔
      (∀ i, 0 ≤ P.compG i x) ∧ (∀ i, 0 ≤ P.compH i x) ∧
        (fun i ↦ P.compG i x) ⬝ᵥ (fun i ↦ P.compH i x) = 0 := by
  rw [isFeasible_iff]
  refine ⟨fun hx ↦ ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2.1,
      Finset.sum_eq_zero fun i _ ↦ (hx i).2.2⟩,
    fun ⟨hG, hH, hdot⟩ i ↦ ⟨hG i, hH i,
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hG j) (hH j)).1
        hdot i (Finset.mem_univ i)⟩⟩

/-- Bridge to `Complementarity.IsNCPSolution`: when `compG i x = f x i` and `compH i x = x i`,
MPEC feasibility coincides with solving `NCP(f)`. -/
theorem isFeasible_iff_isNCPSolution (P : MPEC (ι → ℝ) ι) (f : (ι → ℝ) → (ι → ℝ))
    (hG : ∀ i x, P.compG i x = f x i) (hH : ∀ i x, P.compH i x = x i) (x : ι → ℝ) :
    P.IsFeasible x ↔ IsNCPSolution f x := by
  simp only [isFeasible_iff, isNCPSolution_iff, hG, hH]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).2.1, fun i ↦ (h i).1, fun i ↦ by rw [mul_comm]; exact (h i).2.2⟩,
    fun ⟨hx, hfx, hmul⟩ i ↦ ⟨hfx i, hx i, by rw [mul_comm]; exact hmul i⟩⟩

/-- Indices strictly active in `compG` at `x`: `compG i x = 0` and `0 < compH i x`. -/
@[expose]
def indexG (P : MPEC E ι) (x : E) : Set ι := Optimization.MPEC.iGSet P x

/-- Definitional unfolding of `Complementarity.MPEC.indexG`. -/
theorem indexG_def (P : MPEC E ι) (x : E) :
    P.indexG x = {i | P.compG i x = 0 ∧ 0 < P.compH i x} := rfl

/-- Membership characterization of `Complementarity.MPEC.indexG`. -/
@[simp, grind =] theorem mem_indexG_iff (P : MPEC E ι) {x : E} {i : ι} :
    i ∈ P.indexG x ↔ P.compG i x = 0 ∧ 0 < P.compH i x := Iff.rfl

/-- Indices strictly active in `compH` at `x`: `0 < compG i x` and `compH i x = 0`. -/
@[expose]
def indexH (P : MPEC E ι) (x : E) : Set ι := Optimization.MPEC.iHSet P x

/-- Definitional unfolding of `Complementarity.MPEC.indexH`. -/
theorem indexH_def (P : MPEC E ι) (x : E) :
    P.indexH x = {i | 0 < P.compG i x ∧ P.compH i x = 0} := rfl

/-- Membership characterization of `Complementarity.MPEC.indexH`. -/
@[simp, grind =] theorem mem_indexH_iff (P : MPEC E ι) {x : E} {i : ι} :
    i ∈ P.indexH x ↔ 0 < P.compG i x ∧ P.compH i x = 0 := Iff.rfl

/-- Biactive (degenerate) indices at `x`: `compG i x = 0` and `compH i x = 0`. -/
@[expose]
def indexGH (P : MPEC E ι) (x : E) : Set ι := Optimization.MPEC.iGHSet P x

/-- Definitional unfolding of `Complementarity.MPEC.indexGH`. -/
theorem indexGH_def (P : MPEC E ι) (x : E) :
    P.indexGH x = {i | P.compG i x = 0 ∧ P.compH i x = 0} := rfl

/-- Membership characterization of `Complementarity.MPEC.indexGH`. -/
@[simp, grind =] theorem mem_indexGH_iff (P : MPEC E ι) {x : E} {i : ι} :
    i ∈ P.indexGH x ↔ P.compG i x = 0 ∧ P.compH i x = 0 := Iff.rfl

/-- `P.indexG x` and `P.indexH x` are disjoint. -/
theorem disjoint_indexG_indexH (P : MPEC E ι) (x : E) : Disjoint (P.indexG x) (P.indexH x) :=
  Set.disjoint_left.2 fun _ hG hH ↦ hH.1.ne' hG.1

/-- `P.indexG x` and `P.indexGH x` are disjoint. -/
theorem disjoint_indexG_indexGH (P : MPEC E ι) (x : E) : Disjoint (P.indexG x) (P.indexGH x) :=
  Set.disjoint_left.2 fun _ hG hGH ↦ hG.2.ne' hGH.2

/-- `P.indexH x` and `P.indexGH x` are disjoint. -/
theorem disjoint_indexH_indexGH (P : MPEC E ι) (x : E) : Disjoint (P.indexH x) (P.indexGH x) :=
  Set.disjoint_left.2 fun _ hH hGH ↦ hH.1.ne' hGH.1

/-- Trichotomy of complementarity indices at a feasible point `x`. -/
theorem mem_index_trichotomy {P : MPEC E ι} {x : E} (hx : P.IsFeasible x) (i : ι) :
    i ∈ P.indexG x ∨ i ∈ P.indexH x ∨ i ∈ P.indexGH x :=
  Optimization.MPEC.IsFeasible.mem_iGSet_or_iHSet_or_iGHSet hx i

/-- At a feasible point `x`, `indexG x`, `indexH x`, and `indexGH x` partition `Set.univ`. -/
theorem indexG_union_indexH_union_indexGH {P : MPEC E ι} {x : E} (hx : P.IsFeasible x) :
    P.indexG x ∪ P.indexH x ∪ P.indexGH x = Set.univ := by
  ext i; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases mem_index_trichotomy hx i with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- At a feasible point `x`, `i ∈ indexG x ∪ indexGH x` iff `P.compG i x = 0`. -/
theorem mem_indexG_union_indexGH_iff {P : MPEC E ι} {x : E} (hx : P.IsFeasible x) {i : ι} :
    i ∈ P.indexG x ∪ P.indexGH x ↔ P.compG i x = 0 := by
  refine ⟨fun h ↦ h.elim And.left And.left, fun hG0 ↦ ?_⟩
  rcases ((P.isFeasible_iff x).1 hx i).2.1.eq_or_lt with hH0 | hHpos
  · exact Or.inr ⟨hG0, hH0.symm⟩
  · exact Or.inl ⟨hG0, hHpos⟩

/-- At a feasible point `x`, `i ∈ indexH x ∪ indexGH x` iff `P.compH i x = 0`. -/
theorem mem_indexH_union_indexGH_iff {P : MPEC E ι} {x : E} (hx : P.IsFeasible x) {i : ι} :
    i ∈ P.indexH x ∪ P.indexGH x ↔ P.compH i x = 0 := by
  refine ⟨fun h ↦ h.elim And.right And.right, fun hH0 ↦ ?_⟩
  rcases ((P.isFeasible_iff x).1 hx i).1.eq_or_lt with hG0 | hGpos
  · exact Or.inr ⟨hG0.symm, hH0⟩
  · exact Or.inl ⟨hGpos, hH0⟩

end Basic

section StationarityAndMPECMFCQ
variable {E ι : Type*}

/-- **Clarke stationarity (C-stationarity)** of an MPEC at `x`: `x` is feasible and there exist
multipliers `(γ, ν)` such that the MPEC Lagrangian Fréchet derivative vanishes, `γ` vanishes on
`indexH x`, `ν` vanishes on `indexG x`, and `0 ≤ γ i * ν i` on the biactive set `indexGH x`. -/
@[expose]
def IsCStationary [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) : Prop :=
  ∃ (γ ν : ι → ℝ), Optimization.MPEC.IsCStationary P x Empty.elim γ ν

/-- Logical equivalence unfolding `Complementarity.MPEC.IsCStationary`. -/
@[simp, grind =]
theorem isCStationary_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) :
    P.IsCStationary x ↔
      P.IsFeasible x ∧
        ∃ (γ ν : ι → ℝ),
          fderiv ℝ P.obj x - (∑ i, γ i • fderiv ℝ (P.compG i) x) -
            (∑ i, ν i • fderiv ℝ (P.compH i) x) = 0 ∧
          (∀ i ∈ P.indexH x, γ i = 0) ∧
          (∀ i ∈ P.indexG x, ν i = 0) ∧
          (∀ i ∈ P.indexGH x, 0 ≤ γ i * ν i) := by
  simp only [IsCStationary, Optimization.MPEC.isCStationary_iff,
    Optimization.MPEC.isWStationary_iff, IsEmpty.forall_iff, Finset.univ_eq_empty,
    Finset.sum_empty, sub_zero, true_and]
  constructor
  · rintro ⟨γ, ν, ⟨hfeas, hγ, hν, hst⟩, hbi⟩
    exact ⟨hfeas, γ, ν, hst, hγ, hν, hbi⟩
  · rintro ⟨hfeas, γ, ν, hst, hγ, hν, hbi⟩
    exact ⟨γ, ν, ⟨hfeas, hγ, hν, hst⟩, hbi⟩

/-- Definitional unfolding of `Complementarity.MPEC.IsCStationary`. -/
theorem isCStationary_def [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) :
    P.IsCStationary x =
      (P.IsFeasible x ∧
        ∃ (γ ν : ι → ℝ),
          fderiv ℝ P.obj x - (∑ i, γ i • fderiv ℝ (P.compG i) x) -
            (∑ i, ν i • fderiv ℝ (P.compH i) x) = 0 ∧
          (∀ i ∈ P.indexH x, γ i = 0) ∧
          (∀ i ∈ P.indexG x, ν i = 0) ∧
          (∀ i ∈ P.indexGH x, 0 ≤ γ i * ν i)) :=
  propext (isCStationary_iff P x)

/-- Equivalent gradient formulation of `MPEC.IsCStationary` on a complete real inner product
space. -/
theorem isCStationary_iff_gradient [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Fintype ι] (P : MPEC E ι) (x : E) :
    P.IsCStationary x ↔
      P.IsFeasible x ∧
        ∃ (γ ν : ι → ℝ),
          ∇ P.obj x - (∑ i, γ i • ∇ (P.compG i) x) -
            (∑ i, ν i • ∇ (P.compH i) x) = 0 ∧
          (∀ i ∈ P.indexH x, γ i = 0) ∧
          (∀ i ∈ P.indexG x, ν i = 0) ∧
          (∀ i ∈ P.indexGH x, 0 ≤ γ i * ν i) := by
  rw [isCStationary_iff]
  refine and_congr_right fun _ ↦ exists_congr fun γ ↦ exists_congr fun ν ↦
    and_congr_left fun _ ↦ ?_
  have hmap : InnerProductSpace.toDual ℝ E
      (∇ P.obj x - (∑ i, γ i • ∇ (P.compG i) x) - (∑ i, ν i • ∇ (P.compH i) x)) =
      fderiv ℝ P.obj x - (∑ i, γ i • fderiv ℝ (P.compG i) x) -
        (∑ i, ν i • fderiv ℝ (P.compH i) x) := by simp [map_sub, map_sum, map_smul]
  rw [← hmap, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]

/-- The **tightened nonlinear program** `TNLP(x)` associated with `P : MPEC E ι` at `x`:
active complementarity constraints (`compG` on `indexG x ∪ indexGH x` and `compH` on
`indexH x ∪ indexGH x`) are treated as equalities, while the remaining nonnegativity constraints
(`compG` on `indexH x` and `compH` on `indexG x`) remain inequalities. -/
@[expose]
def tightenedNLP (P : MPEC E ι) (x : E) :
    Optimization.NonlinearProgram E
      ({i : ι // i ∈ P.indexG x ∪ P.indexGH x} ⊕ {i : ι // i ∈ P.indexH x ∪ P.indexGH x})
      ({i : ι // i ∈ P.indexH x} ⊕ {i : ι // i ∈ P.indexG x}) where
  obj := P.obj
  eqCon := Sum.elim (fun i ↦ P.compG i.val) (fun i ↦ P.compH i.val)
  ineqCon := Sum.elim (fun i ↦ P.compG i.val) (fun i ↦ P.compH i.val)

/-- Definitional unfolding of `Complementarity.MPEC.tightenedNLP`. -/
theorem tightenedNLP_def (P : MPEC E ι) (x : E) :
    P.tightenedNLP x =
      { obj := P.obj
        eqCon := Sum.elim (fun i ↦ P.compG i.val) (fun i ↦ P.compH i.val)
        ineqCon := Sum.elim (fun i ↦ P.compG i.val) (fun i ↦ P.compH i.val) } :=
  rfl

/-- **MPEC-MFCQ** at `x` (standard MFCQ of the tightened nonlinear program `P.tightenedNLP x`):
`x` is feasible and the Fréchet derivatives of the active complementarity constraints
(`compG` on `indexG x ∪ indexGH x` and `compH` on `indexH x ∪ indexGH x`), treated as equality
constraints, are linearly independent over `ℝ`. -/
@[expose]
def HasMPECMFCQ [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ι) (x : E) : Prop :=
  P.IsFeasible x ∧ Optimization.MPEC.HasMPECMFCQ P x

/-- Subtype `LinearIndependent` characterization of `MPEC.HasMPECMFCQ`. -/
theorem hasMPECMFCQ_iff_linearIndependent
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (P : MPEC E ι) (x : E) :
    P.HasMPECMFCQ x ↔
      P.IsFeasible x ∧
        LinearIndependent ℝ
          (Sum.elim
            (fun i : {i : ι // i ∈ P.indexG x ∪ P.indexGH x} ↦ fderiv ℝ (P.compG i.val) x)
            (fun i : {i : ι // i ∈ P.indexH x ∪ P.indexGH x} ↦ fderiv ℝ (P.compH i.val) x)) := by
  rw [HasMPECMFCQ]
  exact and_congr_right fun _ ↦ Optimization.MPEC.hasMPECMFCQ_isEmpty_iff_linearIndependent P x

/-- Logical equivalence unfolding `Complementarity.MPEC.HasMPECMFCQ`. -/
@[simp, grind =]
theorem hasMPECMFCQ_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) :
    P.HasMPECMFCQ x ↔
      P.IsFeasible x ∧
        ∀ (δ β : ι → ℝ),
          (∀ i, i ∉ P.indexG x ∪ P.indexGH x → δ i = 0) →
          (∀ i, i ∉ P.indexH x ∪ P.indexGH x → β i = 0) →
          (∑ i, δ i • fderiv ℝ (P.compG i) x) + (∑ i, β i • fderiv ℝ (P.compH i) x) = 0 →
          (∀ i, δ i = 0) ∧ (∀ i, β i = 0) := by
  classical
  rw [hasMPECMFCQ_iff_linearIndependent, Fintype.linearIndependent_iff]
  refine and_congr_right fun _ ↦ ⟨fun hli δ β hδs hβs hsum ↦ ?_, fun hall c hsum ↦ ?_⟩
  · let c := Sum.elim (fun a : {i : ι // i ∈ P.indexG x ∪ P.indexGH x} ↦ δ a.val)
      (fun b : {i : ι // i ∈ P.indexH x ∪ P.indexGH x} ↦ β b.val)
    have hsum' : ∑ k, c k • Sum.elim
        (fun i : {i : ι // i ∈ P.indexG x ∪ P.indexGH x} ↦ fderiv ℝ (P.compG i.val) x)
        (fun i : {i : ι // i ∈ P.indexH x ∪ P.indexGH x} ↦ fderiv ℝ (P.compH i.val) x) k = 0 := by
      rw [Fintype.sum_sum_type]; simp only [c, Sum.elim_inl, Sum.elim_inr]
      rwa [sum_subtype_eq_sum_of_support _ δ (fun k ↦ fderiv ℝ (P.compG k) x) hδs,
        sum_subtype_eq_sum_of_support _ β (fun k ↦ fderiv ℝ (P.compH k) x) hβs]
    have hc0 := hli c hsum'
    exact ⟨fun i ↦ if hi : i ∈ P.indexG x ∪ P.indexGH x then hc0 (Sum.inl ⟨i, hi⟩) else hδs i hi,
      fun i ↦ if hi : i ∈ P.indexH x ∪ P.indexGH x then hc0 (Sum.inr ⟨i, hi⟩) else hβs i hi⟩
  · let δ : ι → ℝ := fun i ↦ if h : i ∈ P.indexG x ∪ P.indexGH x then c (Sum.inl ⟨i, h⟩) else 0
    let β : ι → ℝ := fun i ↦ if h : i ∈ P.indexH x ∪ P.indexGH x then c (Sum.inr ⟨i, h⟩) else 0
    have hδs : ∀ i, i ∉ P.indexG x ∪ P.indexGH x → δ i = 0 := fun i hi ↦ by
      simp only [δ, hi, dite_false]
    have hβs : ∀ i, i ∉ P.indexH x ∪ P.indexGH x → β i = 0 := fun i hi ↦ by
      simp only [β, hi, dite_false]
    have hsum' : (∑ i, δ i • fderiv ℝ (P.compG i) x) +
        (∑ i, β i • fderiv ℝ (P.compH i) x) = 0 := by
      rw [← sum_subtype_eq_sum_of_support _ δ (fun k ↦ fderiv ℝ (P.compG k) x) hδs,
        ← sum_subtype_eq_sum_of_support _ β (fun k ↦ fderiv ℝ (P.compH k) x) hβs]
      rw [Fintype.sum_sum_type] at hsum
      convert hsum using 2
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [δ]; split_ifs with h
        · rfl
        · exact absurd a.property h
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [β]; split_ifs with h
        · rfl
        · exact absurd b.property h
    obtain ⟨hδ0, hβ0⟩ := hall δ β hδs hβs hsum'
    rintro (a | b)
    · have ha := hδ0 a.val; dsimp only [δ] at ha; split_ifs at ha with h
      · exact ha
      · exact absurd a.property h
    · have hb := hβ0 b.val; dsimp only [β] at hb; split_ifs at hb with h
      · exact hb
      · exact absurd b.property h

/-- Definitional unfolding of `Complementarity.MPEC.HasMPECMFCQ`. -/
theorem hasMPECMFCQ_def [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (P : MPEC E ι) (x : E) :
    P.HasMPECMFCQ x =
      (P.IsFeasible x ∧
        ∀ (δ β : ι → ℝ),
          (∀ i, i ∉ P.indexG x ∪ P.indexGH x → δ i = 0) →
          (∀ i, i ∉ P.indexH x ∪ P.indexGH x → β i = 0) →
          (∑ i, δ i • fderiv ℝ (P.compG i) x) + (∑ i, β i • fderiv ℝ (P.compH i) x) = 0 →
          (∀ i, δ i = 0) ∧ (∀ i, β i = 0)) :=
  propext (hasMPECMFCQ_iff P x)

/-- Tightened-NLP characterization of `MPEC.HasMPECMFCQ`: `P.HasMPECMFCQ x` holds iff `x` is
feasible for `P` and `P.tightenedNLP x` satisfies standard `NonlinearProgram.HasMFCQ` at `x`. -/
theorem hasMPECMFCQ_iff_hasMFCQ_tightenedNLP
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (P : MPEC E ι) (x : E) :
    P.HasMPECMFCQ x ↔ P.IsFeasible x ∧ (P.tightenedNLP x).HasMFCQ x := by
  rw [hasMPECMFCQ_iff_linearIndependent, Optimization.NonlinearProgram.hasMFCQ_iff]
  have heq : (fun i ↦ fderiv ℝ ((P.tightenedNLP x).eqCon i) x) =
      Sum.elim
        (fun i : {i : ι // i ∈ P.indexG x ∪ P.indexGH x} ↦ fderiv ℝ (P.compG i.val) x)
        (fun i : {i : ι // i ∈ P.indexH x ∪ P.indexGH x} ↦ fderiv ℝ (P.compH i.val) x) := by
    funext k; cases k <;> rfl
  rw [heq]
  refine and_congr_right fun _ ↦
    ⟨fun hli ↦ ⟨hli, 0, fun _ ↦ map_zero _, fun j hj ↦ ?_⟩, And.left⟩
  rcases j with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact absurd hj hi.1.ne'
  · exact absurd hj hi.2.ne'

/-- `MPEC.HasMPECMFCQ` implies positive-linear independence of the active complementarity
constraint Fréchet derivatives. -/
theorem HasMPECMFCQ.positiveLinearIndependent
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {P : MPEC E ι} {x : E}
    (hmfcq : P.HasMPECMFCQ x) :
    PositiveLinearIndependent
      (Sum.elim
        (fun i : {i : ι // i ∈ P.indexG x ∪ P.indexGH x} ↦ fderiv ℝ (P.compG i.val) x)
        (fun i : {i : ι // i ∈ P.indexH x ∪ P.indexGH x} ↦ fderiv ℝ (P.compH i.val) x)) :=
  ((P.hasMPECMFCQ_iff_linearIndependent x).1 hmfcq).2.positiveLinearIndependent

/-- Equivalent gradient formulation of `MPEC.HasMPECMFCQ` on a complete real inner product space. -/
theorem hasMPECMFCQ_iff_gradient [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι] (P : MPEC E ι) (x : E) :
    P.HasMPECMFCQ x ↔
      P.IsFeasible x ∧
        ∀ (δ β : ι → ℝ),
          (∀ i, i ∉ P.indexG x ∪ P.indexGH x → δ i = 0) →
          (∀ i, i ∉ P.indexH x ∪ P.indexGH x → β i = 0) →
          (∑ i, δ i • ∇ (P.compG i) x) + (∑ i, β i • ∇ (P.compH i) x) = 0 →
          (∀ i, δ i = 0) ∧ (∀ i, β i = 0) := by
  rw [hasMPECMFCQ_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun δ ↦ forall_congr' fun β ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_left ?_
  have hmap : InnerProductSpace.toDual ℝ E
      ((∑ i, δ i • ∇ (P.compG i) x) + (∑ i, β i • ∇ (P.compH i) x)) =
      (∑ i, δ i • fderiv ℝ (P.compG i) x) + (∑ i, β i • fderiv ℝ (P.compH i) x) := by
    simp [map_add, map_sum, map_smul]
  rw [← hmap, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]

end StationarityAndMPECMFCQ

/-! ### 3. Scholtes Global Relaxation NLP -/

section ScholtesNLP
variable {E ι : Type*}

/-- The **Scholtes global relaxation** nonlinear program associated with `P : MPEC E ι` at
relaxation parameter `t : ℝ`, replacing `G_i(x) H_i(x) = 0` by `t - G_i(x) H_i(x) ≥ 0`. -/
@[expose]
def scholtesNLP (P : MPEC E ι) (t : ℝ) : Optimization.NonlinearProgram E Empty (ι ⊕ ι ⊕ ι) where
  obj := (P.scholtesRelaxation t).obj
  eqCon := (P.scholtesRelaxation t).eqCon
  ineqCon := fun s ↦ (P.scholtesRelaxation t).ineqCon (Sum.inr s)

/-- Definitional unfolding of `Complementarity.MPEC.scholtesNLP`. -/
theorem scholtesNLP_def (P : MPEC E ι) (t : ℝ) :
    P.scholtesNLP t =
      { obj := P.obj
        eqCon := Empty.elim
        ineqCon := Sum.elim P.compG
          (Sum.elim P.compH (fun i x ↦ t - P.compG i x * P.compH i x)) } := rfl

/-- Objective of `P.scholtesNLP t`. -/
@[simp, grind =] theorem scholtesNLP_obj (P : MPEC E ι) (t : ℝ) :
    (P.scholtesNLP t).obj = P.obj := rfl

/-- Equality constraints of `P.scholtesNLP t` (empty family). -/
@[simp, grind =] theorem scholtesNLP_eqCon (P : MPEC E ι) (t : ℝ) :
    (P.scholtesNLP t).eqCon = Empty.elim := rfl

/-- First block of inequality constraints of `P.scholtesNLP t` (`P.compG`). -/
@[simp, grind =] theorem scholtesNLP_ineqCon_inl (P : MPEC E ι) (t : ℝ) (i : ι) :
    (P.scholtesNLP t).ineqCon (Sum.inl i) = P.compG i := rfl

/-- Second block of inequality constraints of `P.scholtesNLP t` (`P.compH`). -/
@[simp, grind =] theorem scholtesNLP_ineqCon_inr_inl (P : MPEC E ι) (t : ℝ) (i : ι) :
    (P.scholtesNLP t).ineqCon (Sum.inr (Sum.inl i)) = P.compH i := rfl

/-- Third block of inequality constraints of `P.scholtesNLP t` (`t - compG * compH`). -/
@[simp, grind =] theorem scholtesNLP_ineqCon_inr_inr (P : MPEC E ι) (t : ℝ) (i : ι) :
    (P.scholtesNLP t).ineqCon (Sum.inr (Sum.inr i)) = fun x ↦ t - P.compG i x * P.compH i x := rfl

/-- Feasibility characterization of the Scholtes relaxation `P.scholtesNLP t`. -/
theorem isFeasible_scholtesNLP_iff (P : MPEC E ι) (t : ℝ) (x : E) :
    (P.scholtesNLP t).IsFeasible x ↔
      ∀ i, 0 ≤ P.compG i x ∧ 0 ≤ P.compH i x ∧ P.compG i x * P.compH i x ≤ t := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]
  refine ⟨fun ⟨_, hineq⟩ i ↦ ⟨hineq (Sum.inl i), hineq (Sum.inr (Sum.inl i)),
      sub_nonneg.1 (hineq (Sum.inr (Sum.inr i)))⟩,
    fun h ↦ ⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩⟩
  rcases j with i | i | i
  · exact (h i).1
  · exact (h i).2.1
  · exact sub_nonneg.2 (h i).2.2

/-- At `t = 0`, feasibility of the Scholtes relaxation coincides with MPEC feasibility. -/
theorem isFeasible_scholtesNLP_zero_iff (P : MPEC E ι) (x : E) :
    (P.scholtesNLP 0).IsFeasible x ↔ P.IsFeasible x := by
  rw [isFeasible_scholtesNLP_iff, isFeasible_iff]
  exact forall_congr' fun i ↦ and_congr_right fun hG ↦ and_congr_right fun hH ↦
    ⟨fun hle ↦ le_antisymm hle (mul_nonneg hG hH), fun heq ↦ heq.le⟩

/-- Fréchet derivative rule (`HasFDerivAt`) for the relaxed product constraint
`y ↦ t - P.compG i y * P.compH i y`. -/
theorem hasFDerivAt_scholtesNLP_prod [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ι) (t : ℝ) (i : ι) {x : E} {g' h' : StrongDual ℝ E}
    (hG : HasFDerivAt (P.compG i) g' x) (hH : HasFDerivAt (P.compH i) h' x) :
    HasFDerivAt (fun y ↦ t - P.compG i y * P.compH i y)
      (-(P.compH i x • g' + P.compG i x • h')) x := by
  have hmul : HasFDerivAt (fun y ↦ P.compG i y * P.compH i y)
      (P.compH i x • g' + P.compG i x • h') x := by
    simpa [add_comm] using hG.fun_mul hH
  simpa using (hasFDerivAt_const t x).fun_sub hmul

/-- Explicit `fderiv` formula for the relaxed product constraint
`y ↦ t - P.compG i y * P.compH i y`. -/
theorem fderiv_scholtesNLP_prod [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ι) (t : ℝ) (i : ι) {x : E}
    (hG : DifferentiableAt ℝ (P.compG i) x) (hH : DifferentiableAt ℝ (P.compH i) x) :
    fderiv ℝ (fun y ↦ t - P.compG i y * P.compH i y) x =
      -(P.compH i x • fderiv ℝ (P.compG i) x + P.compG i x • fderiv ℝ (P.compH i) x) :=
  P.fderiv_scholtesRelaxation_prod t i hG hH

end ScholtesNLP

/-! ### 4. Affine MPECs and Scholtes Global Relaxation Theorems -/

section AffineScholtes
variable {E ι : Type*}

/-- An MPEC is **affine** if its objective and all complementarity constraint functions are
continuous affine functionals (`x ↦ L x + a` with `L : StrongDual ℝ E`). -/
@[expose]
def IsAffine [SeminormedAddCommGroup E] [NormedSpace ℝ E] (P : MPEC E ι) : Prop :=
  (∃ (c : StrongDual ℝ E) (c₀ : ℝ), P.obj = fun x ↦ c x + c₀) ∧
  (∀ i, ∃ (p : StrongDual ℝ E) (a : ℝ), P.compG i = fun x ↦ p x + a) ∧
  (∀ i, ∃ (q : StrongDual ℝ E) (b : ℝ), P.compH i = fun x ↦ q x + b)

/-- Definitional unfolding of `Complementarity.MPEC.IsAffine`. -/
theorem isAffine_def [SeminormedAddCommGroup E] [NormedSpace ℝ E] (P : MPEC E ι) :
    P.IsAffine =
      ((∃ (c : StrongDual ℝ E) (c₀ : ℝ), P.obj = fun x ↦ c x + c₀) ∧
       (∀ i, ∃ (p : StrongDual ℝ E) (a : ℝ), P.compG i = fun x ↦ p x + a) ∧
       (∀ i, ∃ (q : StrongDual ℝ E) (b : ℝ), P.compH i = fun x ↦ q x + b)) := rfl

/-- Logical equivalence unfolding `Complementarity.MPEC.IsAffine`. -/
@[simp, grind =] theorem isAffine_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ι) :
    P.IsAffine ↔
      (∃ (c : StrongDual ℝ E) (c₀ : ℝ), P.obj = fun x ↦ c x + c₀) ∧
      (∀ i, ∃ (p : StrongDual ℝ E) (a : ℝ), P.compG i = fun x ↦ p x + a) ∧
      (∀ i, ∃ (q : StrongDual ℝ E) (b : ℝ), P.compH i = fun x ↦ q x + b) := Iff.rfl

private lemma hasFDerivAt_affine [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (a : ℝ) (x : E) : HasFDerivAt (fun y ↦ L y + a) L x :=
  L.hasFDerivAt.add_const a

/-- The objective of an affine MPEC is Fréchet differentiable everywhere. -/
theorem IsAffine.differentiableAt_obj [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (x : E) : DifferentiableAt ℝ P.obj x :=
  let ⟨c, c₀, hc⟩ := hAff.1; hc ▸ (hasFDerivAt_affine c c₀ x).differentiableAt

/-- Each `compG i` of an affine MPEC is Fréchet differentiable everywhere. -/
theorem IsAffine.differentiableAt_compG [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x : E) : DifferentiableAt ℝ (P.compG i) x :=
  let ⟨p, a, hp⟩ := hAff.2.1 i; hp ▸ (hasFDerivAt_affine p a x).differentiableAt

/-- Each `compH i` of an affine MPEC is Fréchet differentiable everywhere. -/
theorem IsAffine.differentiableAt_compH [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x : E) : DifferentiableAt ℝ (P.compH i) x :=
  let ⟨q, b, hq⟩ := hAff.2.2 i; hq ▸ (hasFDerivAt_affine q b x).differentiableAt

/-- The objective of an affine MPEC is continuous. -/
theorem IsAffine.continuous_obj [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) : Continuous P.obj :=
  let ⟨c, _, hc⟩ := hAff.1; hc ▸ c.continuous.add continuous_const

/-- Each `compG i` of an affine MPEC is continuous. -/
theorem IsAffine.continuous_compG [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) : Continuous (P.compG i) :=
  let ⟨p, _, hp⟩ := hAff.2.1 i; hp ▸ p.continuous.add continuous_const

/-- Each `compH i` of an affine MPEC is continuous. -/
theorem IsAffine.continuous_compH [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) : Continuous (P.compH i) :=
  let ⟨q, _, hq⟩ := hAff.2.2 i; hq ▸ q.continuous.add continuous_const

/-- The Fréchet derivative of the objective of an affine MPEC is constant. -/
theorem IsAffine.fderiv_obj_const [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (x y : E) : fderiv ℝ P.obj x = fderiv ℝ P.obj y := by
  obtain ⟨c, c₀, hc⟩ := hAff.1
  rw [hc, (hasFDerivAt_affine c c₀ x).fderiv, (hasFDerivAt_affine c c₀ y).fderiv]

/-- The Fréchet derivative of `compG i` of an affine MPEC is constant. -/
theorem IsAffine.fderiv_compG_const [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x y : E) :
    fderiv ℝ (P.compG i) x = fderiv ℝ (P.compG i) y := by
  obtain ⟨p, a, hp⟩ := hAff.2.1 i
  rw [hp, (hasFDerivAt_affine p a x).fderiv, (hasFDerivAt_affine p a y).fderiv]

/-- The Fréchet derivative of `compH i` of an affine MPEC is constant. -/
theorem IsAffine.fderiv_compH_const [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x y : E) :
    fderiv ℝ (P.compH i) x = fderiv ℝ (P.compH i) y := by
  obtain ⟨q, b, hq⟩ := hAff.2.2 i
  rw [hq, (hasFDerivAt_affine q b x).fderiv, (hasFDerivAt_affine q b y).fderiv]

/-- Exact affine increment formula for `P.obj`. -/
theorem IsAffine.fderiv_obj_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (x y z : E) :
    fderiv ℝ P.obj x (y - z) = P.obj y - P.obj z := by
  obtain ⟨c, c₀, hc⟩ := hAff.1; rw [hc, (hasFDerivAt_affine c c₀ x).fderiv, map_sub]; ring

/-- Exact affine increment formula for `P.compG i`. -/
theorem IsAffine.fderiv_compG_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x y z : E) :
    fderiv ℝ (P.compG i) x (y - z) = P.compG i y - P.compG i z := by
  obtain ⟨p, a, hp⟩ := hAff.2.1 i; rw [hp, (hasFDerivAt_affine p a x).fderiv, map_sub]; ring

/-- Exact affine increment formula for `P.compH i`. -/
theorem IsAffine.fderiv_compH_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ι} (hAff : P.IsAffine) (i : ι) (x y z : E) :
    fderiv ℝ (P.compH i) x (y - z) = P.compH i y - P.compH i z := by
  obtain ⟨q, b, hq⟩ := hAff.2.2 i; rw [hq, (hasFDerivAt_affine q b x).fderiv, map_sub]; ring

private lemma eventually_two_thirds_nhds [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {P : MPEC E ι} (hAff : P.IsAffine) (v : E) :
    ∀ᶠ y in 𝓝 v,
      (∀ i, 0 < P.compG i v → (2 / 3 : ℝ) * P.compG i v < P.compG i y) ∧
      (∀ i, 0 < P.compH i v → (2 / 3 : ℝ) * P.compH i v < P.compH i y) := by
  have hNG : ∀ᶠ y in 𝓝 v, ∀ i, 0 < P.compG i v → (2 / 3 : ℝ) * P.compG i v < P.compG i y :=
    Filter.eventually_all.2 fun i ↦ if hpos : 0 < P.compG i v then
      ((hAff.continuous_compG i).continuousAt.eventually
        (Ioi_mem_nhds (by linarith : (2 / 3 : ℝ) * P.compG i v < P.compG i v))).mono fun _ hy _ ↦ hy
    else Eventually.of_forall fun _ h ↦ absurd h hpos
  have hNH : ∀ᶠ y in 𝓝 v, ∀ i, 0 < P.compH i v → (2 / 3 : ℝ) * P.compH i v < P.compH i y :=
    Filter.eventually_all.2 fun i ↦ if hpos : 0 < P.compH i v then
      ((hAff.continuous_compH i).continuousAt.eventually
        (Ioi_mem_nhds (by linarith : (2 / 3 : ℝ) * P.compH i v < P.compH i v))).mono fun _ hy _ ↦ hy
    else Eventually.of_forall fun _ h ↦ absurd h hpos
  exact hNG.and hNH

private lemma scholtes_pairing_ge_half {P : MPEC E ι} {v y : E} {t : ℝ} {i : ι}
    (hv : P.IsFeasible v) (ht : 0 < t)
    (hNG : 0 < P.compG i v → (2 / 3 : ℝ) * P.compG i v < P.compG i y)
    (hNH : 0 < P.compH i v → (2 / 3 : ℝ) * P.compH i v < P.compH i y)
    (hGy : 0 ≤ P.compG i y) (hHy : 0 ≤ P.compH i y)
    (hprod : P.compG i y * P.compH i y = t) :
    (1 / 2 : ℝ) * t ≤
      P.compH i y * (P.compG i y - P.compG i v) + P.compG i y * (P.compH i y - P.compH i v) := by
  have hGy_pos : 0 < P.compG i y := lt_of_le_of_ne hGy fun h0 ↦ by
    rw [← h0, zero_mul] at hprod; linarith
  have hHy_pos : 0 < P.compH i y := lt_of_le_of_ne hHy fun h0 ↦ by
    rw [← h0, mul_zero] at hprod; linarith
  rcases mem_index_trichotomy hv i with hG | hH | hGH
  · have := hNH hG.2; rw [hG.1, sub_zero]; nlinarith
  · have := hNG hH.1; rw [hH.2, sub_zero]; nlinarith
  · rw [hGH.1, hGH.2, sub_zero, sub_zero]; nlinarith

private lemma scholtes_eta_term_ge_half {P : MPEC E ι} {v y : E} {t η : ℝ} {i : ι}
    (hv : P.IsFeasible v) (ht : 0 < t)
    (hNG : 0 < P.compG i v → (2 / 3 : ℝ) * P.compG i v < P.compG i y)
    (hNH : 0 < P.compH i v → (2 / 3 : ℝ) * P.compH i v < P.compH i y)
    (hyFeas : (P.scholtesNLP t).IsFeasible y) (hη_nn : 0 ≤ η)
    (hη_act : t - P.compG i y * P.compH i y ≠ 0 → η = 0) :
    (1 / 2 : ℝ) * (η * t) ≤
      η * (P.compH i y * (P.compG i y - P.compG i v) +
        P.compG i y * (P.compH i y - P.compH i v)) := by
  rcases hη_nn.eq_or_lt with hη0 | hηpos
  · rw [← hη0]; simp
  · have hact : P.compG i y * P.compH i y = t :=
      (sub_eq_zero.1 <| by_contra fun hne ↦ hηpos.ne' (hη_act hne)).symm
    have hf := (P.isFeasible_scholtesNLP_iff t y).1 hyFeas i
    have hmul := mul_le_mul_of_nonneg_left
      (scholtes_pairing_ge_half hv ht hNG hNH hf.1 hf.2.1 hact) hηpos.le
    linarith

/-- **Local persistence of MFCQ for the Scholtes relaxation**: for an affine MPEC satisfying
MPEC-MFCQ at `v`, there exist a neighborhood `N ∈ 𝓝 v` and `tBar > 0` such that the Scholtes
relaxation `P.scholtesNLP t` satisfies `HasMFCQ` at every feasible point `y ∈ N` for every
`t ∈ (0, tBar)`. -/
theorem exists_nhds_hasMFCQ_scholtesNLP_of_hasMPECMFCQ
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {P : MPEC E ι} (hAff : P.IsAffine) {v : E} (hmfcq : P.HasMPECMFCQ v) :
    ∃ N ∈ 𝓝 v, ∃ tBar : ℝ, 0 < tBar ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) tBar, ∀ y ∈ N,
        (P.scholtesNLP t).IsFeasible y → (P.scholtesNLP t).HasMFCQ y := by
  let := Fintype.ofFinite ι
  obtain ⟨hv_feas, hmfcq_lin⟩ := (P.hasMPECMFCQ_iff v).1 hmfcq
  have hv_coords := (P.isFeasible_iff v).1 hv_feas
  let N : Set E :=
    {y | (∀ i, 0 < P.compG i v → (2 / 3 : ℝ) * P.compG i v < P.compG i y) ∧
         (∀ i, 0 < P.compH i v → (2 / 3 : ℝ) * P.compH i v < P.compH i y)}
  refine ⟨N, eventually_two_thirds_nhds hAff v, 1, one_pos, fun t ht y hyN hyFeas ↦ ?_⟩
  rw [hasMFCQ_empty_iff_positiveLinearIndependent]
  intro lam hlam_nn hlam_act hsum
  let lamG : ι → ℝ := fun i ↦ lam (Sum.inl i)
  let lamH : ι → ℝ := fun i ↦ lam (Sum.inr (Sum.inl i))
  let η : ι → ℝ := fun i ↦ lam (Sum.inr (Sum.inr i))
  have hsum_exp :
      (∑ i : ι, lamG i • fderiv ℝ (P.compG i) y) + (∑ i : ι, lamH i • fderiv ℝ (P.compH i) y) +
      (∑ i : ι, η i • (-(P.compH i y • fderiv ℝ (P.compG i) y +
        P.compG i y • fderiv ℝ (P.compH i) y))) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
    simpa only [scholtesNLP_ineqCon_inl, scholtesNLP_ineqCon_inr_inl,
      scholtesNLP_ineqCon_inr_inr, P.fderiv_scholtesNLP_prod t _ (hAff.differentiableAt_compG _ y)
        (hAff.differentiableAt_compH _ y), add_assoc, lamG, lamH, η] using hsum
  have hlamG_supp : ∀ i, i ∉ P.indexG v ∪ P.indexGH v → lamG i = 0 := fun i hi ↦ by
    have hGpos : 0 < P.compG i v := lt_of_le_of_ne (hv_coords i).1 fun h0 ↦
      hi ((P.mem_indexG_union_indexGH_iff hv_feas).2 h0.symm)
    exact hlam_act (Sum.inl i) (by simp [(lt_trans (by positivity) (hyN.1 i hGpos)).ne'])
  have hlamH_supp : ∀ i, i ∉ P.indexH v ∪ P.indexGH v → lamH i = 0 := fun i hi ↦ by
    have hHpos : 0 < P.compH i v := lt_of_le_of_ne (hv_coords i).2.1 fun h0 ↦
      hi ((P.mem_indexH_union_indexGH_iff hv_feas).2 h0.symm)
    exact hlam_act (Sum.inr (Sum.inl i)) (by simp [(lt_trans (by positivity) (hyN.2 i hHpos)).ne'])
  have hlamG_diff : ∀ i, lamG i * (P.compG i y - P.compG i v) = 0 := fun i ↦ by
    by_cases hGy0 : P.compG i y = 0
    · rcases (hv_coords i).1.eq_or_lt with h | hpos
      · rw [hGy0, ← h, sub_self, mul_zero]
      · linarith [hyN.1 i hpos]
    · rw [show lamG i = 0 from hlam_act (Sum.inl i) (by simp [hGy0]), zero_mul]
  have hlamH_diff : ∀ i, lamH i * (P.compH i y - P.compH i v) = 0 := fun i ↦ by
    by_cases hHy0 : P.compH i y = 0
    · rcases (hv_coords i).2.1.eq_or_lt with h | hpos
      · rw [hHy0, ← h, sub_self, mul_zero]
      · linarith [hyN.2 i hpos]
    · rw [show lamH i = 0 from hlam_act (Sum.inr (Sum.inl i)) (by simp [hHy0]), zero_mul]
  have heval_sum :
      ∑ i : ι, η i * (P.compH i y * (P.compG i y - P.compG i v) +
        P.compG i y * (P.compH i y - P.compH i v)) = 0 := by
    have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L (y - v)) hsum_exp
    simp only [add_apply, sum_apply, smul_apply, neg_apply, zero_apply, smul_eq_mul,
      hAff.fderiv_compG_sub, hAff.fderiv_compH_sub, hlamG_diff, hlamH_diff, Finset.sum_const_zero,
      zero_add, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h0
    exact h0
  have hη_sum_zero : ∑ i : ι, (1 / 2 : ℝ) * (η i * t) = 0 :=
    le_antisymm (by
      rw [← heval_sum]
      exact Finset.sum_le_sum fun i _ ↦ scholtes_eta_term_ge_half hv_feas ht.1 (hyN.1 i) (hyN.2 i)
        hyFeas (hlam_nn (Sum.inr (Sum.inr i))) fun hne ↦ hlam_act (Sum.inr (Sum.inr i)) hne)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num)
        (mul_nonneg (hlam_nn (Sum.inr (Sum.inr i))) ht.1.le))
  have hη_zero : ∀ i : ι, η i = 0 := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (by norm_num) (mul_nonneg (hlam_nn (Sum.inr (Sum.inr k))) ht.1.le)).1
      hη_sum_zero i (Finset.mem_univ i)
    exact (mul_eq_zero.1 (by linarith : η i * t = 0)).resolve_right ht.1.ne'
  have hsum_v : (∑ i : ι, lamG i • fderiv ℝ (P.compG i) v) +
      (∑ i : ι, lamH i • fderiv ℝ (P.compH i) v) = 0 := by
    simp only [hη_zero, zero_smul, Finset.sum_const_zero, add_zero] at hsum_exp
    have hG_eq : ∑ i : ι, lamG i • fderiv ℝ (P.compG i) y =
        ∑ i : ι, lamG i • fderiv ℝ (P.compG i) v :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hAff.fderiv_compG_const i y v]
    have hH_eq : ∑ i : ι, lamH i • fderiv ℝ (P.compH i) y =
        ∑ i : ι, lamH i • fderiv ℝ (P.compH i) v :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hAff.fderiv_compH_const i y v]
    rwa [hG_eq, hH_eq] at hsum_exp
  obtain ⟨hG0, hH0⟩ := hmfcq_lin lamG lamH hlamG_supp hlamH_supp hsum_v
  rintro (i | i | i) <;> [exact hG0 i; exact hH0 i; exact hη_zero i]

/-- **Convergence of Scholtes global relaxation to C-stationary points (affine MPECs)**:
for an affine MPEC in a finite-dimensional real normed space, if `t k > 0` tends to `0` and
`vSeq k` is a sequence of KKT points of `P.scholtesNLP (t k)` converging to `v`, then `v` is
C-stationary for `P`. -/
theorem isCStationary_of_tendsto_isKKTPoint_scholtesNLP
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {P : MPEC E ι} (hAff : P.IsAffine) {v : E}
    {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k) (ht_zero : Tendsto t atTop (𝓝 0))
    {vSeq : ℕ → E} (hv_tendsto : Tendsto vSeq atTop (𝓝 v))
    (hkkt : ∀ k, ∃ (μ : Empty → ℝ) (lam : (ι ⊕ ι ⊕ ι) → ℝ),
      (P.scholtesNLP (t k)).IsKKTPoint (vSeq k) μ lam) :
    P.IsCStationary v := by
  classical
  choose μSeq lamSeq hkktSeq using hkkt
  obtain ⟨obj', c₀, hobj_eq⟩ := hAff.1
  choose G' aG hG_eq using hAff.2.1
  choose H' bH hH_eq using hAff.2.2
  have hobj_aff : ∀ x y, P.obj x - P.obj y = obj' (x - y) := fun x y ↦ by
    rw [hobj_eq, map_sub]; ring
  have hG_aff : ∀ i x y, P.compG i x - P.compG i y = G' i (x - y) := fun i x y ↦ by
    rw [hG_eq i, map_sub]; ring
  have hH_aff : ∀ i x y, P.compH i x - P.compH i y = H' i (x - y) := fun i x y ↦ by
    rw [hH_eq i, map_sub]; ring
  have hkktLift : ∀ k, (P.scholtesRelaxation (t k)).IsKKTPoint
      (vSeq k) Empty.elim (Sum.elim Empty.elim (lamSeq k)) := fun k ↦ by
    refine ⟨⟨fun j ↦ j.elim, ?_⟩, ?_, ?_, ?_⟩
    · rintro (j | s)
      · exact j.elim
      · exact (hkktSeq k).1.2 s
    · rintro (j | s)
      · exact j.elim
      · exact (hkktSeq k).2.1 s
    · rintro (j | s)
      · exact j.elim
      · exact (hkktSeq k).2.2.1 s
    · have hst := (hkktSeq k).2.2.2
      have hin1 : ∀ i, (P.scholtesRelaxation (t k)).ineqCon (.inr (.inl i)) = P.compG i :=
        fun _ ↦ rfl
      have hin2 : ∀ i, (P.scholtesRelaxation (t k)).ineqCon (.inr (.inr (.inl i))) = P.compH i :=
        fun _ ↦ rfl
      have hin3 : ∀ i, (P.scholtesRelaxation (t k)).ineqCon (.inr (.inr (.inr i))) =
          fun x ↦ t k - P.compG i x * P.compH i x := fun _ ↦ rfl
      simp only [scholtesNLP_obj, scholtesNLP_eqCon, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, Fintype.sum_sum_type, scholtesNLP_ineqCon_inl, scholtesNLP_ineqCon_inr_inl,
        scholtesNLP_ineqCon_inr_inr] at hst
      simpa only [Optimization.MPEC.scholtesRelaxation_obj,
        Optimization.MPEC.scholtesRelaxation_eqCon, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, Fintype.sum_sum_type, zero_add, Sum.elim_inr, hin1, hin2, hin3] using hst
  obtain ⟨_, lamStar, γStar, νStar, hC⟩ := Optimization.MPEC.isCStationary_of_scholtes_affine P
    (obj' := obj') (ineq' := Empty.elim) (G' := G') (H' := H')
    hobj_aff (fun j ↦ j.elim) hG_aff hH_aff ht_pos ht_zero hv_tendsto hkktLift
  have hlamStar : lamStar = Empty.elim := funext fun j ↦ j.elim
  subst hlamStar
  exact ⟨γStar, νStar, hC⟩

end AffineScholtes

end MPEC

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private abbrev e1 : R2 := WithLp.toLp 2 ![0, 1]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

private lemma fderiv_coord2 (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the biactive affine MPEC
`min x₀ + x₁` subject to `0 ≤ x₀ ⊥ x₁ ≥ 0` at `v = 0` is feasible, satisfies MPEC-MFCQ and
C-stationarity, and admits local MFCQ for its Scholtes relaxation `scholtesNLP t`. -/
theorem exists_affineMPEC_mpecMFCQ_cStationary_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)),
      P.IsAffine ∧ P.IsFeasible v ∧ P.HasMPECMFCQ v ∧ P.IsCStationary v ∧
        ∃ N ∈ 𝓝 v, ∃ tBar : ℝ, 0 < tBar ∧
          ∀ t ∈ Set.Ioo (0 : ℝ) tBar, ∀ y ∈ N,
            (P.scholtesNLP t).IsFeasible y → (P.scholtesNLP t).HasMFCQ y := by
  let P : MPEC R2 (Fin 1) := MPEC.mk (fun x ↦ x 0 + x 1) (fun _ x ↦ x 0) (fun _ x ↦ x 1)
  have hAff : P.IsAffine :=
    ⟨⟨proj2 0 + proj2 1, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩,
     fun _ ↦ ⟨proj2 0, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩,
     fun _ ↦ ⟨proj2 1, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩⟩
  have hfeas : P.IsFeasible 0 := (P.isFeasible_iff 0).2 fun _ ↦ by simp [P, MPEC.mk]
  have hfderiv_obj : fderiv ℝ P.obj 0 = proj2 0 + proj2 1 :=
    ((proj2 0).hasFDerivAt.add (proj2 1).hasFDerivAt).fderiv
  have hmfcq : P.HasMPECMFCQ 0 := (P.hasMPECMFCQ_iff 0).2 <| by
    refine ⟨hfeas, fun δ β _ _ hsum ↦ ?_⟩
    have hsum' : δ 0 • proj2 0 + β 0 • proj2 1 = 0 := by
      simpa [P, MPEC.mk, fderiv_coord2] using hsum
    have hδ0 : δ 0 = 0 := by
      simpa [proj2_apply, e0] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hsum'
    have hβ0 : β 0 = 0 := by
      simpa [proj2_apply, e1] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e1) hsum'
    exact ⟨fun i ↦ by fin_cases i; exact hδ0, fun i ↦ by fin_cases i; exact hβ0⟩
  have hcstat : P.IsCStationary 0 := (P.isCStationary_iff 0).2
    ⟨hfeas, fun _ ↦ 1, fun _ ↦ 1, by
      rw [hfderiv_obj]; simp [P, MPEC.mk, fderiv_coord2],
      fun i hi ↦ by simp [P, MPEC.mk] at hi,
      fun i hi ↦ by simp [P, MPEC.mk] at hi, fun _ _ ↦ by norm_num⟩
  exact ⟨P, 0, hAff, hfeas, hmfcq, hcstat,
    P.exists_nhds_hasMFCQ_scholtesNLP_of_hasMPECMFCQ hAff hmfcq⟩

/-- Negative MPEC-MFCQ witness on `EuclideanSpace ℝ (Fin 2)`: opposing active constraints
`G₀(x) = x₀`, `G₁(x) = -x₀` with `H₀(x) = H₁(x) = 1` at `v = 0` are affine and feasible, yet
violate MPEC-MFCQ. -/
theorem exists_affineMPEC_not_hasMPECMFCQ_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)),
      P.IsAffine ∧ P.IsFeasible v ∧ ¬ P.HasMPECMFCQ v := by
  let P : MPEC R2 (Fin 2) :=
    MPEC.mk (fun x ↦ x 0) (fun i x ↦ if i = 0 then x 0 else -x 0) (fun _ _ ↦ 1)
  have hAff : P.IsAffine := by
    refine ⟨⟨proj2 0, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩, fun i ↦ ?_,
      fun _ ↦ ⟨0, 1, funext fun _ ↦ by simp [P, MPEC.mk]⟩⟩
    fin_cases i
    · exact ⟨proj2 0, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩
    · exact ⟨-proj2 0, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩
  have hfeas : P.IsFeasible 0 := (P.isFeasible_iff 0).2 fun i ↦ by
    fin_cases i <;> simp [P, MPEC.mk]
  have hnot : ¬ P.HasMPECMFCQ 0 := fun hmfcq ↦ by
    have hG0 : fderiv ℝ (P.compG 0) 0 = proj2 0 := fderiv_coord2 0 0
    have hG1 : fderiv ℝ (P.compG 1) 0 = -proj2 0 := by
      have heq : P.compG 1 = fun y : R2 ↦ (-proj2 0) y := funext fun y ↦ by simp [P, MPEC.mk]
      rw [heq]; exact (-proj2 0).hasFDerivAt.fderiv
    have hsum : (∑ i : Fin 2, (1 : ℝ) • fderiv ℝ (P.compG i) 0) +
        (∑ i : Fin 2, (0 : ℝ) • fderiv ℝ (P.compH i) 0) = 0 := by
      simp [Fin.sum_univ_two, hG0, hG1]
    have hsuppG : ∀ i : Fin 2, i ∉ P.indexG 0 ∪ P.indexGH 0 → (1 : ℝ) = 0 := fun i hi ↦ by
      exfalso; apply hi; left; fin_cases i <;> simp [P, MPEC.mk]
    have h0 := (((P.hasMPECMFCQ_iff 0).1 hmfcq).2
      (fun _ ↦ 1) (fun _ ↦ 0) hsuppG (fun _ _ ↦ rfl) hsum).1 0
    norm_num at h0
  exact ⟨P, 0, hAff, hfeas, hnot⟩

/-- Sharpness witness separating MPEC-MFCQ from positive-linear independence on
`EuclideanSpace ℝ (Fin 2)`: the biactive affine MPEC with `G₀(x) = x₀` and `H₀(x) = x₀` at
`v = 0` is feasible and has positively linearly independent active complementarity derivatives,
yet violates MPEC-MFCQ because `DG₀(0) = DH₀(0)` are linearly dependent. -/
theorem exists_affineMPEC_posLinIndep_not_hasMPECMFCQ_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)),
      P.IsAffine ∧ P.IsFeasible v ∧
        PositiveLinearIndependent
          (Sum.elim (fun i : Fin 1 ↦ fderiv ℝ (P.compG i) v)
            (fun i : Fin 1 ↦ fderiv ℝ (P.compH i) v)) ∧
        ¬ P.HasMPECMFCQ v := by
  let P : MPEC R2 (Fin 1) := MPEC.mk (fun x ↦ x 0) (fun _ x ↦ x 0) (fun _ x ↦ x 0)
  have hAff : P.IsAffine :=
    ⟨⟨proj2 0, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩,
     fun _ ↦ ⟨proj2 0, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩,
     fun _ ↦ ⟨proj2 0, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩⟩
  have hfeas : P.IsFeasible 0 := (P.isFeasible_iff 0).2 fun _ ↦ by simp [P, MPEC.mk]
  have hpli : PositiveLinearIndependent
      (Sum.elim (fun i : Fin 1 ↦ fderiv ℝ (P.compG i) 0)
        (fun i : Fin 1 ↦ fderiv ℝ (P.compH i) 0)) := by
    refine positiveLinearIndependent_of_exists_pos_apply ⟨e0, fun k ↦ ?_⟩
    rcases k with i | i <;> simp [P, MPEC.mk, fderiv_coord2, e0]
  have hnot : ¬ P.HasMPECMFCQ 0 := fun hmfcq ↦ by
    have hsum : (∑ i : Fin 1, (1 : ℝ) • fderiv ℝ (P.compG i) 0) +
        (∑ i : Fin 1, (-1 : ℝ) • fderiv ℝ (P.compH i) 0) = 0 := by
      simp [P, MPEC.mk, fderiv_coord2]
    have hsuppG : ∀ i : Fin 1, i ∉ P.indexG 0 ∪ P.indexGH 0 → (1 : ℝ) = 0 := fun i hi ↦
      absurd (Or.inr ⟨by simp [P, MPEC.mk], by simp [P, MPEC.mk]⟩) hi
    have hsuppH : ∀ i : Fin 1, i ∉ P.indexH 0 ∪ P.indexGH 0 → (-1 : ℝ) = 0 := fun i hi ↦
      absurd (Or.inr ⟨by simp [P, MPEC.mk], by simp [P, MPEC.mk]⟩) hi
    have h0 := (((P.hasMPECMFCQ_iff 0).1 hmfcq).2
      (fun _ ↦ 1) (fun _ ↦ -1) hsuppG hsuppH hsum).1 0
    norm_num at h0
  exact ⟨P, 0, hAff, hfeas, hpli, hnot⟩

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the affine MPEC `min x₀ - x₁` subject to
`0 ≤ x₀ ⊥ x₁ ≥ 0` at `v = 0` is feasible and satisfies MPEC-MFCQ, yet fails C-stationarity
because the unique multipliers `(γ₀, ν₀) = (1, -1)` satisfy `γ₀ * ν₀ = -1 < 0`. -/
theorem exists_affineMPEC_feasible_not_isCStationary_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)),
      P.IsAffine ∧ P.IsFeasible v ∧ P.HasMPECMFCQ v ∧ ¬ P.IsCStationary v := by
  let P : MPEC R2 (Fin 1) := MPEC.mk (fun x ↦ x 0 - x 1) (fun _ x ↦ x 0) (fun _ x ↦ x 1)
  have hAff : P.IsAffine :=
    ⟨⟨proj2 0 - proj2 1, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩,
     fun _ ↦ ⟨proj2 0, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩,
     fun _ ↦ ⟨proj2 1, 0, funext fun x ↦ by simp [P, MPEC.mk]⟩⟩
  have hfeas : P.IsFeasible 0 := (P.isFeasible_iff 0).2 fun _ ↦ by simp [P, MPEC.mk]
  have hfderiv_obj : fderiv ℝ P.obj 0 = proj2 0 - proj2 1 :=
    ((proj2 0).hasFDerivAt.sub (proj2 1).hasFDerivAt).fderiv
  have hmfcq : P.HasMPECMFCQ 0 := (P.hasMPECMFCQ_iff 0).2 <| by
    refine ⟨hfeas, fun δ β _ _ hsum ↦ ?_⟩
    have hsum' : δ 0 • proj2 0 + β 0 • proj2 1 = 0 := by
      simpa [P, MPEC.mk, fderiv_coord2] using hsum
    have hδ0 : δ 0 = 0 := by
      simpa [proj2_apply, e0] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hsum'
    have hβ0 : β 0 = 0 := by
      simpa [proj2_apply, e1] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e1) hsum'
    exact ⟨fun i ↦ by fin_cases i; exact hδ0, fun i ↦ by fin_cases i; exact hβ0⟩
  have hnotC : ¬ P.IsCStationary 0 := fun hC ↦ by
    obtain ⟨_, γ, ν, hstat, -, -, hbi⟩ := (P.isCStationary_iff 0).1 hC
    have hstat' : (proj2 0 - proj2 1) - γ 0 • proj2 0 - ν 0 • proj2 1 = 0 := by
      rw [hfderiv_obj] at hstat
      simpa [P, MPEC.mk, fderiv_coord2] using hstat
    have hγ : γ 0 = 1 := by
      have h0 := congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hstat'
      simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul, proj2_apply, e0] at h0
      norm_num at h0; linarith
    have hν : ν 0 = -1 := by
      have h1 := congr_arg (fun L : StrongDual ℝ R2 ↦ L e1) hstat'
      simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul, proj2_apply, e1] at h1
      norm_num at h1; linarith
    have hprod := hbi 0 (by simp [P, MPEC.mk])
    rw [hγ, hν] at hprod; norm_num at hprod
  exact ⟨P, 0, hAff, hfeas, hmfcq, hnotC⟩

end Witnesses

end Complementarity
