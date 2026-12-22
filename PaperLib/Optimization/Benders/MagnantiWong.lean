module

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic

import PaperLib.Optimization.IntegerProgramming.IntegerHull.Meyer
import Mathlib.Analysis.Convex.Jensen

/-!
# Copy-Variable Lagrangian Cuts, Magnanti–Wong Core-Point Cuts, and Strengthened Dominance

Domain-agnostic optimization theory over `ℝ` for copy-constrained Benders decomposition,
Lagrangian / strengthened optimality cuts (Zou–Ahmed–Sun 2019), Papadakos core-point updates
(Papadakos 2008), and Magnanti–Wong secondary dual cuts (Magnanti–Wong 1981):

1. **Copy-variable subproblems, Lagrangian relaxation, and strengthened cuts**:
   `copySubproblemVal`, `copyLagrangianVal`, and `strengthenedAffineCut`, proving global Benders
   cut validity, exactness of binary-state fibers under convexification, closed-form Lagrangian
   exactness for pure binary copy variables, and zero Lagrangian duality gap at binary states for
   rational polyhedral mixed-integer subproblems via Meyer's mixed-integer hull theorem and affine
   Farkas duality.
2. **Papadakos convex-combination core-point updates**: `corePointUpdate`, preserving convex
   domains, unit-hypercube bounds, and strict open-hypercube interiority `(0, 1)^ι` for
   `0 ≤ lam < 1`.
3. **Copy-linked LP duality, Magnanti–Wong secondary cuts, and strengthened cut dominance**:
   `coreAffineCut`, `copyLPFeasibleSet`, `IsCopyLPDualFeasible`, `copyLPDualObj`, and
   `IsMagnantiWongDualOptimal`, establishing the fundamental weak-duality Lagrangian bound,
   Benders cut validity over arbitrary subsets of the LP relaxation, exactness of the LP dual
   objective at `yCore` with the shifted LP Lagrangian value, and single-block and
   scenario-weighted dominance of strengthened cuts over core-point LP cuts together with the exact
   strict-dominance characterization.
4. **Two-dimensional sharpness and non-vacuity witnesses**: explicit `Fin 2` copy-linked LP and
   mixed-binary subproblems certifying strict strengthened-cut dominance when the Lagrangian has a
   positive integrality gap, and equality when the LP relaxation admits both fractional and integer
   optimal solutions.

## Main declarations

- **Copy-variable subproblems & Lagrangian cuts**: `copySubproblemVal`, `copySubproblemVal_def`,
  `copySubproblemVal_apply`, `copySubproblemVal_le`, `le_copySubproblemVal`,
  `copySubproblemVal_le_of_subset`, `copyLagrangianVal`, `copyLagrangianVal_def`,
  `copyLagrangianVal_apply`, `copyLagrangianVal_le`, `le_copyLagrangianVal`,
  `le_copyLagrangianVal_of_subset`, `strengthenedAffineCut`, `strengthenedAffineCut_def`,
  `strengthenedAffineCut_apply`, `strengthenedAffineCut_le_copySubproblemVal`,
  `isBendersCut_strengthenedAffineCut`, `convexHull_fiber_eq_of_isBinaryVec`,
  `sInf_convexHull_fiber_eq_of_isBinaryVec`,
  `sInf_convexHull_fiber_eq_of_isBinaryVec_of_convex_fiber`,
  `exists_convexOn_sInf_convexHull_fiber_lt`, `exists_multiplier_binaryCopy_exact`,
  `exists_multiplier_mixedIntCopy_exact`.
- **Papadakos core-point updates**: `corePointUpdate`, `corePointUpdate_def`,
  `corePointUpdate_apply`, `corePointUpdate_mem_of_convex`, `isUnitIntervalVec_corePointUpdate`,
  `mem_Ioo_corePointUpdate`, `mem_Ioo_corePointUpdate_half`.
- **Copy-linked LP duality & Magnanti–Wong dominance**: `coreAffineCut`, `coreAffineCut_def`,
  `coreAffineCut_apply`, `coreAffineCut_self`, `strengthenedAffineCut_sub_coreAffineCut`,
  `copyLPFeasibleSet`, `copyLPFeasibleSet_def`, `mem_copyLPFeasibleSet_iff`,
  `IsCopyLPDualFeasible`, `isCopyLPDualFeasible_def`, `isCopyLPDualFeasible_iff`, `copyLPDualObj`,
  `copyLPDualObj_def`, `copyLPDualObj_apply`, `coreAffineCut_copyLPDualObj_eq`,
  `copyLPDualObj_sub_le_lagrangian`, `copyLPDualObj_le_dotProduct`,
  `isBendersCut_coreAffineCut_of_subset`, `IsMagnantiWongDualOptimal`,
  `isMagnantiWongDualOptimal_def`, `isMagnantiWongDualOptimal_iff`,
  `magnantiWong_eq_copyLagrangianVal`, `coreAffineCut_le_strengthenedAffineCut`,
  `weightedRecourse_coreAffineCut_le_strengthenedAffineCut`,
  `weightedRecourse_coreAffineCut_le_strengthenedAffineCut_of_dualFeasible`,
  `weightedRecourse_coreAffineCut_lt_strengthenedAffineCut_iff`.
- **Base-case & sharpness witnesses**: `exists_nontrivial_coreAffineCut_lt_strengthenedAffineCut`,
  `exists_nontrivial_fractional_lpOpt_eq_strengthenedAffineCut`.

## References

* Xiaoyue Liu, Walid Klibi, Benoit Montreuil, *Modular and Mobile Capacity Planning for
  Hyperconnected Supply Chain Networks*, arXiv:2601.11107 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Matrix

namespace Optimization

open PaperLib.Optimization (IsBendersCut isBendersCut_iff weightedRecourse
  weightedRecourse_apply weightedRecourse_mono)

/-! ### 1. Copy-variable subproblems, Lagrangian relaxation, and strengthened cuts -/

section CopyLagrangian

section CopyDefs

variable {X ι : Type*}

/-- Optimal value of a copy-constrained subproblem at master state `y : ι → ℝ`, defined by
minimizing `f x` over the fiber `{x : X | (x, y) ∈ F}`. -/
noncomputable def copySubproblemVal (F : Set (X × (ι → ℝ))) (f : X → ℝ) (y : ι → ℝ) : ℝ :=
  sInf (f '' {x | (x, y) ∈ F})

lemma copySubproblemVal_def (F : Set (X × (ι → ℝ))) (f : X → ℝ) (y : ι → ℝ) :
    copySubproblemVal F f y = sInf (f '' {x | (x, y) ∈ F}) := rfl

@[simp, grind =] lemma copySubproblemVal_apply (F : Set (X × (ι → ℝ))) (f : X → ℝ) (y : ι → ℝ) :
    copySubproblemVal F f y = sInf (f '' {x | (x, y) ∈ F}) := rfl

/-- For any feasible pair `(x, y) ∈ F` whose fiber objective image is bounded below,
`copySubproblemVal F f y ≤ f x`. -/
theorem copySubproblemVal_le {F : Set (X × (ι → ℝ))} {f : X → ℝ} {x : X} {y : ι → ℝ}
    (hBdd : BddBelow (f '' {x' | (x', y) ∈ F})) (hxy : (x, y) ∈ F) :
    copySubproblemVal F f y ≤ f x :=
  csInf_le hBdd ⟨x, hxy, rfl⟩

/-- If the fiber `{x | (x, y) ∈ F}` is nonempty and `m ≤ f x` on that fiber, then
`m ≤ copySubproblemVal F f y`. -/
theorem le_copySubproblemVal {F : Set (X × (ι → ℝ))} {f : X → ℝ} {y : ι → ℝ} {m : ℝ}
    (hNe : {x | (x, y) ∈ F}.Nonempty) (hLe : ∀ x, (x, y) ∈ F → m ≤ f x) :
    m ≤ copySubproblemVal F f y :=
  le_csInf (hNe.image f) (by rintro _ ⟨x, hx, rfl⟩; exact hLe x hx)

/-- Enlarging the joint feasible set from `F₁` to `F₂` cannot increase `copySubproblemVal` at `y`,
provided the `y`-fiber of `F₁` is nonempty and the `y`-fiber objective on `F₂` is bounded below. -/
theorem copySubproblemVal_le_of_subset {F₁ F₂ : Set (X × (ι → ℝ))} {f : X → ℝ} {y : ι → ℝ}
    (hSub : F₁ ⊆ F₂) (hNe : {x | (x, y) ∈ F₁}.Nonempty)
    (hBdd : BddBelow (f '' {x | (x, y) ∈ F₂})) :
    copySubproblemVal F₂ f y ≤ copySubproblemVal F₁ f y :=
  csInf_le_csInf hBdd (hNe.image f) (Set.image_mono fun _ hx ↦ hSub hx)

/-- Copy-variable Lagrangian dual function at multiplier `π : ι → ℝ`, defined by minimizing
`f p.1 - π ⬝ᵥ p.2` jointly over `p ∈ F`. -/
noncomputable def copyLagrangianVal [Fintype ι]
    (F : Set (X × (ι → ℝ))) (f : X → ℝ) (π : ι → ℝ) : ℝ :=
  sInf ((fun p : X × (ι → ℝ) ↦ f p.1 - π ⬝ᵥ p.2) '' F)

lemma copyLagrangianVal_def [Fintype ι] (F : Set (X × (ι → ℝ))) (f : X → ℝ) (π : ι → ℝ) :
    copyLagrangianVal F f π = sInf ((fun p : X × (ι → ℝ) ↦ f p.1 - π ⬝ᵥ p.2) '' F) := rfl

@[simp, grind =] lemma copyLagrangianVal_apply [Fintype ι]
    (F : Set (X × (ι → ℝ))) (f : X → ℝ) (π : ι → ℝ) :
    copyLagrangianVal F f π = sInf ((fun p : X × (ι → ℝ) ↦ f p.1 - π ⬝ᵥ p.2) '' F) := rfl

/-- For any `p ∈ F`, if the Lagrangian objective image on `F` is bounded below, then
`copyLagrangianVal F f π ≤ f p.1 - π ⬝ᵥ p.2`. -/
theorem copyLagrangianVal_le [Fintype ι] {F : Set (X × (ι → ℝ))} {f : X → ℝ} {π : ι → ℝ}
    {p : X × (ι → ℝ)}
    (hBdd : BddBelow ((fun q : X × (ι → ℝ) ↦ f q.1 - π ⬝ᵥ q.2) '' F)) (hp : p ∈ F) :
    copyLagrangianVal F f π ≤ f p.1 - π ⬝ᵥ p.2 :=
  csInf_le hBdd ⟨p, hp, rfl⟩

/-- If `F` is nonempty and `m ≤ f p.1 - π ⬝ᵥ p.2` for all `p ∈ F`, then
`m ≤ copyLagrangianVal F f π`. -/
theorem le_copyLagrangianVal [Fintype ι] {F : Set (X × (ι → ℝ))} {f : X → ℝ} {π : ι → ℝ}
    {m : ℝ} (hNe : F.Nonempty) (hLe : ∀ p ∈ F, m ≤ f p.1 - π ⬝ᵥ p.2) :
    m ≤ copyLagrangianVal F f π :=
  le_csInf (hNe.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hLe p hp)

/-- Enlarging `F₁` to a relaxation `F₂` cannot increase `copyLagrangianVal`, provided `F₁` is
nonempty and the Lagrangian objective is bounded below on `F₂`. -/
theorem le_copyLagrangianVal_of_subset [Fintype ι] {F₁ F₂ : Set (X × (ι → ℝ))} {f : X → ℝ}
    {π : ι → ℝ} (hSub : F₁ ⊆ F₂) (hNe : F₁.Nonempty)
    (hBdd : BddBelow ((fun p : X × (ι → ℝ) ↦ f p.1 - π ⬝ᵥ p.2) '' F₂)) :
    copyLagrangianVal F₂ f π ≤ copyLagrangianVal F₁ f π :=
  csInf_le_csInf hBdd (hNe.image _) (Set.image_mono hSub)

/-- Strengthened (Lagrangian) affine optimality cut `y ↦ η + π ⬝ᵥ y` with intercept `η` and
multiplier `π`. -/
def strengthenedAffineCut [Fintype ι] (η : ℝ) (π y : ι → ℝ) : ℝ := η + π ⬝ᵥ y

lemma strengthenedAffineCut_def [Fintype ι] (η : ℝ) (π y : ι → ℝ) :
    strengthenedAffineCut η π y = η + π ⬝ᵥ y := rfl

@[simp, grind =] lemma strengthenedAffineCut_apply [Fintype ι] (η : ℝ) (π y : ι → ℝ) :
    strengthenedAffineCut η π y = η + π ⬝ᵥ y := rfl

/-- Global weak-duality bound for strengthened affine cuts: whenever the Lagrangian objective image
on `F` is bounded below, `strengthenedAffineCut (copyLagrangianVal F f π) π y` underestimates
`copySubproblemVal F f y` at every `y` with a nonempty `F`-fiber. -/
theorem strengthenedAffineCut_le_copySubproblemVal [Fintype ι]
    {F : Set (X × (ι → ℝ))} {f : X → ℝ} {π y : ι → ℝ}
    (hBdd : BddBelow ((fun p : X × (ι → ℝ) ↦ f p.1 - π ⬝ᵥ p.2) '' F))
    (hNe : {x | (x, y) ∈ F}.Nonempty) :
    strengthenedAffineCut (copyLagrangianVal F f π) π y ≤ copySubproblemVal F f y := by
  refine le_copySubproblemVal hNe fun x hxy ↦ ?_
  have hLag : copyLagrangianVal F f π ≤ f x - π ⬝ᵥ y := copyLagrangianVal_le hBdd hxy
  rw [strengthenedAffineCut_apply]
  linarith

/-- Whenever the Lagrangian objective image on `F` is bounded below, the strengthened Lagrangian
cut `strengthenedAffineCut (copyLagrangianVal F f π) π` is a valid Benders optimality cut for
`copySubproblemVal F f` on the projected feasible domain `{y | ∃ x, (x, y) ∈ F}`. -/
theorem isBendersCut_strengthenedAffineCut [Fintype ι]
    {F : Set (X × (ι → ℝ))} {f : X → ℝ} {π : ι → ℝ}
    (hBdd : BddBelow ((fun p : X × (ι → ℝ) ↦ f p.1 - π ⬝ᵥ p.2) '' F)) :
    IsBendersCut {y | ∃ x, (x, y) ∈ F} (copySubproblemVal F f)
      (strengthenedAffineCut (copyLagrangianVal F f π) π) := by
  rw [isBendersCut_iff]
  intro y hy
  exact strengthenedAffineCut_le_copySubproblemVal hBdd hy

end CopyDefs

section ConvexificationAndExactness

/-- Extreme-point fiber decomposition at binary states: if every point `p ∈ F` has copy coordinates
`p.2 ∈ [0, 1]^ι` and `yHat ∈ {0, 1}^ι` is binary, then the `yHat`-fiber of `convexHull ℝ F`
coincides with the convex hull of the `yHat`-fiber of `F`. -/
theorem convexHull_fiber_eq_of_isBinaryVec {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    {F : Set (X × (ι → ℝ))} {yHat : ι → ℝ}
    (hUnit : ∀ p ∈ F, IsUnitIntervalVec p.2) (hyHat : IsBinaryVec yHat) :
    {x : X | (x, yHat) ∈ convexHull ℝ F} = convexHull ℝ {x : X | (x, yHat) ∈ F} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨κ, _, w, p, hw0, hw1, hpF, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hy_sum (i : ι) : ∑ r : κ, w r * (p r).2 i = yHat i := by
      have h2 := congrFun (congrArg Prod.snd hsum) i
      simpa [Prod.snd_sum, smul_eq_mul] using h2
    have hx_sum : ∑ r : κ, w r • (p r).1 = x := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hsum
    have hPosEq : ∀ r : κ, 0 < w r → (p r).2 = yHat := by
      intro r hwr
      ext i
      rcases (isBinary_iff _).mp (isBinaryVec_iff.mp hyHat i) with h0 | h1
      · have hZeroSum : ∑ s : κ, w s * (p s).2 i = 0 := (hy_sum i).trans h0
        have hTermZero : w r * (p r).2 i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
            mul_nonneg (hw0 s) (isUnitIntervalVec_iff.mp (hUnit (p s) (hpF s)) i).1).mp
            hZeroSum r (Finset.mem_univ r)
        have hpi0 : (p r).2 i = 0 := (mul_eq_zero.mp hTermZero).resolve_left hwr.ne'
        exact hpi0.trans h0.symm
      · have hDiffZero : ∑ s : κ, w s * (1 - (p s).2 i) = 0 := by
          calc
            ∑ s : κ, w s * (1 - (p s).2 i) =
                (∑ s : κ, w s) - ∑ s : κ, w s * (p s).2 i := by
              simp [mul_sub, Finset.sum_sub_distrib]
            _ = 1 - 1 := by rw [hw1, hy_sum i, h1]
            _ = 0 := sub_self 1
        have hTermZero : w r * (1 - (p r).2 i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
            mul_nonneg (hw0 s)
              (sub_nonneg.mpr (isUnitIntervalVec_iff.mp (hUnit (p s) (hpF s)) i).2)).mp
            hDiffZero r (Finset.mem_univ r)
        have hpi1 : (p r).2 i = 1 := by
          linarith [(mul_eq_zero.mp hTermZero).resolve_left hwr.ne']
        exact hpi1.trans h1.symm
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : κ, 0 < w r₀ := by
      by_contra hAll
      push Not at hAll
      have hZero : ∑ r : κ, w r = 0 :=
        Finset.sum_eq_zero fun r _ ↦ le_antisymm (hAll r) (hw0 r)
      linarith
    have hx₀ : ((p r₀).1, yHat) ∈ F := by
      rw [← hPosEq r₀ hr₀]
      exact hpF r₀
    let z : κ → X := fun r ↦
      @ite X (0 < w r) (Classical.propDecidable _) (p r).1 (p r₀).1
    have hzMem : ∀ r : κ, z r ∈ {u : X | (u, yHat) ∈ F} := by
      intro r
      dsimp [z]
      split_ifs with hwr
      · rw [← hPosEq r hwr]
        exact hpF r
      · exact hx₀
    have hzSum : ∑ r : κ, w r • z r = x := by
      rw [← hx_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [z]
      split_ifs with hwr
      · rfl
      · have hwr0 : w r = 0 := le_antisymm (not_lt.mp hwr) (hw0 r)
        simp [hwr0]
    exact mem_convexHull_of_exists_fintype w z hw0 hw1 hzMem hzSum
  · refine convexHull_min (fun x hx ↦ subset_convexHull ℝ F hx) ?_
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have hComb : (a • x₁ + b • x₂, yHat) = a • (x₁, yHat) + b • (x₂, yHat) := by
      ext1
      · rfl
      · simp [← add_smul, hab]
    change (a • x₁ + b • x₂, yHat) ∈ convexHull ℝ F
    rw [hComb]
    exact (convex_convexHull ℝ F) hx₁ hx₂ ha hb hab

/-- Exactness of subproblem convexification at binary states for concave (in particular, linear)
objectives: if every `p ∈ F` satisfies `IsUnitIntervalVec p.2`, `fun p ↦ f p.1` is concave on
`convexHull ℝ F`, and `yHat` is binary with a nonempty `F`-fiber and bounded-below fiber objective
on `convexHull ℝ F`, then `copySubproblemVal (convexHull ℝ F) f yHat = copySubproblemVal F f yHat`.
-/
theorem sInf_convexHull_fiber_eq_of_isBinaryVec {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    {F : Set (X × (ι → ℝ))} {f : X → ℝ} {yHat : ι → ℝ}
    (hUnit : ∀ p ∈ F, IsUnitIntervalVec p.2)
    (hf : ConcaveOn ℝ (convexHull ℝ F) (fun p : X × (ι → ℝ) ↦ f p.1))
    (hyHat : IsBinaryVec yHat)
    (hNe : {x : X | (x, yHat) ∈ F}.Nonempty)
    (hBdd : BddBelow (f '' {x : X | (x, yHat) ∈ convexHull ℝ F})) :
    copySubproblemVal (convexHull ℝ F) f yHat = copySubproblemVal F f yHat := by
  refine le_antisymm
    (copySubproblemVal_le_of_subset (subset_convexHull ℝ F) hNe hBdd) ?_
  have hBddF : BddBelow (f '' {x : X | (x, yHat) ∈ F}) :=
    hBdd.mono (Set.image_mono fun _ hx ↦ subset_convexHull ℝ F hx)
  have hNeHull : {x : X | (x, yHat) ∈ convexHull ℝ F}.Nonempty :=
    hNe.mono fun _ hx ↦ subset_convexHull ℝ F hx
  refine le_copySubproblemVal hNeHull fun x hx ↦ ?_
  have hxMem : x ∈ {u : X | (u, yHat) ∈ convexHull ℝ F} := hx
  rw [convexHull_fiber_eq_of_isBinaryVec hUnit hyHat] at hxMem
  obtain ⟨κ, _, w, z, hw0, hw1, hzF, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hxMem
  have hpMem : ∀ r : κ, (z r, yHat) ∈ convexHull ℝ F := fun r ↦ subset_convexHull ℝ F (hzF r)
  have hSumPair : ∑ r : κ, w r • (z r, yHat) = (∑ r : κ, w r • z r, yHat) := by
    ext1
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, ← Finset.sum_smul, hw1]
  have hJensen := hf.le_map_sum (t := Finset.univ) (fun r _ ↦ hw0 r) hw1 (fun r _ ↦ hpMem r)
  rw [hSumPair] at hJensen
  have hLower : copySubproblemVal F f yHat ≤ ∑ r : κ, w r • f (z r) := by
    calc
      copySubproblemVal F f yHat = (∑ r : κ, w r) * copySubproblemVal F f yHat := by
        rw [hw1, one_mul]
      _ = ∑ r : κ, w r * copySubproblemVal F f yHat := Finset.sum_mul _ _ _
      _ ≤ ∑ r : κ, w r • f (z r) := Finset.sum_le_sum fun r _ ↦ by
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (copySubproblemVal_le hBddF (hzF r)) (hw0 r)
  exact hLower.trans hJensen

/-- Exactness of subproblem convexification at binary states when the continuous fiber at `yHat` is
already convex, valid for arbitrary objectives `f : X → ℝ` (including convex nonlinear recourse). -/
theorem sInf_convexHull_fiber_eq_of_isBinaryVec_of_convex_fiber {X ι : Type*}
    [AddCommGroup X] [Module ℝ X] {F : Set (X × (ι → ℝ))} {f : X → ℝ} {yHat : ι → ℝ}
    (hUnit : ∀ p ∈ F, IsUnitIntervalVec p.2) (hyHat : IsBinaryVec yHat)
    (hConvFiber : Convex ℝ {x : X | (x, yHat) ∈ F}) :
    copySubproblemVal (convexHull ℝ F) f yHat = copySubproblemVal F f yHat := by
  rw [copySubproblemVal_apply, copySubproblemVal_apply,
    convexHull_fiber_eq_of_isBinaryVec hUnit hyHat, hConvFiber.convexHull_eq]

/-- Sharpness witness for `sInf_convexHull_fiber_eq_of_isBinaryVec`: when `f` is strictly convex
(`f x = x ^ 2`) and the `yHat`-fiber of `F` is nonconvex (`{-1, 1}`), convexifying `F` can strictly
lower `copySubproblemVal` even at a binary state (`0 < 1`). -/
theorem exists_convexOn_sInf_convexHull_fiber_lt :
    ∃ (F : Set (ℝ × (Unit → ℝ))) (f : ℝ → ℝ) (yHat : Unit → ℝ),
      (∀ p ∈ F, IsUnitIntervalVec p.2) ∧
      ConvexOn ℝ (convexHull ℝ F) (fun p ↦ f p.1) ∧
      IsBinaryVec yHat ∧
      {x : ℝ | (x, yHat) ∈ F}.Nonempty ∧
      BddBelow (f '' {x : ℝ | (x, yHat) ∈ convexHull ℝ F}) ∧
      copySubproblemVal (convexHull ℝ F) f yHat < copySubproblemVal F f yHat := by
  let F : Set (ℝ × (Unit → ℝ)) := {(-1, 0), (1, 0)}
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let yHat : Unit → ℝ := 0
  have hUnit : ∀ p ∈ F, IsUnitIntervalVec p.2 := by
    rintro p (rfl | rfl)
    · exact isBinaryVec_zero.isUnitIntervalVec
    · exact isBinaryVec_zero.isUnitIntervalVec
  have hConvF : ConvexOn ℝ (convexHull ℝ F) (fun p : ℝ × (Unit → ℝ) ↦ f p.1) := by
    refine ⟨convex_convexHull ℝ F, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
    change (a * p₁.1 + b * p₂.1) ^ 2 ≤ a * p₁.1 ^ 2 + b * p₂.1 ^ 2
    have hDiff : 0 ≤ a * b * (p₁.1 - p₂.1) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hId : a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 =
        a * b * (p₁.1 - p₂.1) ^ 2 := by
      calc
        a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 =
            (a + b) * (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) - (a * p₁.1 + b * p₂.1) ^ 2 := by
          rw [hab, one_mul]
        _ = a * b * (p₁.1 - p₂.1) ^ 2 := by ring
    linarith
  have hyHat : IsBinaryVec yHat := isBinaryVec_zero
  have hNe : {x : ℝ | (x, yHat) ∈ F}.Nonempty := ⟨-1, Or.inl rfl⟩
  have hBdd : BddBelow (f '' {x : ℝ | (x, yHat) ∈ convexHull ℝ F}) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg x⟩
  have hZeroMem : ((0 : ℝ), yHat) ∈ convexHull ℝ F := by
    have hComb : ((0 : ℝ), yHat) =
        (1 / 2 : ℝ) • ((-1 : ℝ), yHat) + (1 / 2 : ℝ) • ((1 : ℝ), yHat) := by
      ext1
      · norm_num
      · ext; norm_num [yHat]
    rw [hComb]
    exact (convex_convexHull ℝ F) (subset_convexHull ℝ F (Or.inl rfl))
      (subset_convexHull ℝ F (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num)
  have hHullVal : copySubproblemVal (convexHull ℝ F) f yHat ≤ 0 := by
    simpa [f] using copySubproblemVal_le hBdd hZeroMem
  have hOrigVal : 1 ≤ copySubproblemVal F f yHat := by
    refine le_copySubproblemVal hNe fun x hx ↦ ?_
    rcases hx with hEq | hEq
    · have hx1 : x = -1 := (Prod.mk.inj hEq).1
      norm_num [f, hx1]
    · have hx1 : x = 1 := (Prod.mk.inj hEq).1
      norm_num [f, hx1]
  exact ⟨F, f, yHat, hUnit, hConvF, hyHat, hNe, hBdd, by linarith⟩

/-- Closed-form exactness of the copy-variable Lagrangian cut for pure binary copy variables
(Zou–Ahmed–Sun 2019): if every `p ∈ F` has binary copy vector `p.2`, `yHat` is binary with a
nonempty `F`-fiber, and `L ≤ f p.1` for all `p ∈ F`, then the closed-form multiplier
`π i = (copySubproblemVal F f yHat - L) * (if yHat i = 1 then 1 else -1)` achieves zero Lagrangian
duality gap `strengthenedAffineCut (copyLagrangianVal F f π) π yHat = copySubproblemVal F f yHat`.
-/
theorem exists_multiplier_binaryCopy_exact {X ι : Type*} [Fintype ι]
    {F : Set (X × (ι → ℝ))} {f : X → ℝ} {yHat : ι → ℝ} {L : ℝ}
    (hBin : ∀ p ∈ F, IsBinaryVec p.2) (hyHat : IsBinaryVec yHat)
    (hNe : {x : X | (x, yHat) ∈ F}.Nonempty) (hL : ∀ p ∈ F, L ≤ f p.1) :
    let π : ι → ℝ := fun i ↦
      (copySubproblemVal F f yHat - L) *
        @ite ℝ (yHat i = 1) (Classical.propDecidable _) 1 (-1)
    strengthenedAffineCut (copyLagrangianVal F f π) π yHat = copySubproblemVal F f yHat ∧
      ∃ π' : ι → ℝ,
        strengthenedAffineCut (copyLagrangianVal F f π') π' yHat = copySubproblemVal F f yHat := by
  intro π
  let Φ₀ : ℝ := copySubproblemVal F f yHat
  have hL₀ : L ≤ Φ₀ := le_copySubproblemVal hNe fun x hx ↦ hL (x, yHat) hx
  have hBddFiber : BddBelow (f '' {x : X | (x, yHat) ∈ F}) :=
    ⟨L, by rintro _ ⟨x, hx, rfl⟩; exact hL (x, yHat) hx⟩
  have hPointwise : ∀ p ∈ F, Φ₀ - π ⬝ᵥ yHat ≤ f p.1 - π ⬝ᵥ p.2 := by
    intro p hp
    by_cases hEq : p.2 = yHat
    · have hpFiber : (p.1, yHat) ∈ F := hEq ▸ hp
      have hfGe : Φ₀ ≤ f p.1 := copySubproblemVal_le hBddFiber hpFiber
      rw [hEq]
      linarith
    · have hpBin : IsBinaryVec p.2 := hBin p hp
      have hEx : ∃ i₀ : ι, p.2 i₀ ≠ yHat i₀ := by
        by_contra hAll
        push Not at hAll
        exact hEq (funext hAll)
      rcases hEx with ⟨i₀, hi₀⟩
      have hTermNonneg : ∀ i : ι,
          0 ≤ @ite ℝ (yHat i = 1) (Classical.propDecidable _) 1 (-1) * (yHat i - p.2 i) := by
        intro i
        have hpUnit := hpBin.isUnitIntervalVec
        split_ifs with h1
        · rw [h1, one_mul]
          exact sub_nonneg.mpr (isUnitIntervalVec_iff.mp hpUnit i).2
        · have hy0 : yHat i = 0 :=
            ((isBinary_iff _).mp (isBinaryVec_iff.mp hyHat i)).resolve_right h1
          rw [hy0]
          linarith [(isUnitIntervalVec_iff.mp hpUnit i).1]
      have hTermOne :
          (1 : ℝ) ≤
            @ite ℝ (yHat i₀ = 1) (Classical.propDecidable _) 1 (-1) * (yHat i₀ - p.2 i₀) := by
        split_ifs with h1
        · have hp0 : p.2 i₀ = 0 :=
            ((isBinary_iff _).mp (isBinaryVec_iff.mp hpBin i₀)).resolve_right (h1 ▸ hi₀)
          rw [h1, hp0]
          norm_num
        · have hy0 : yHat i₀ = 0 :=
            ((isBinary_iff _).mp (isBinaryVec_iff.mp hyHat i₀)).resolve_right h1
          have hp1 : p.2 i₀ = 1 :=
            ((isBinary_iff _).mp (isBinaryVec_iff.mp hpBin i₀)).resolve_left (hy0 ▸ hi₀)
          rw [hy0, hp1]
          norm_num
      have hSumGe :
          (1 : ℝ) ≤
            ∑ i : ι,
              @ite ℝ (yHat i = 1) (Classical.propDecidable _) 1 (-1) * (yHat i - p.2 i) :=
        hTermOne.trans
          (Finset.single_le_sum (fun i _ ↦ hTermNonneg i) (Finset.mem_univ i₀))
      have hDotDiff :
          π ⬝ᵥ yHat - π ⬝ᵥ p.2 =
            (Φ₀ - L) *
              ∑ i : ι,
                @ite ℝ (yHat i = 1) (Classical.propDecidable _) 1 (-1) * (yHat i - p.2 i) := by
        rw [← dotProduct_sub]
        simp only [π, Φ₀, dotProduct, Pi.sub_apply, Finset.mul_sum, mul_assoc]
      have hProdGe : Φ₀ - L ≤ π ⬝ᵥ yHat - π ⬝ᵥ p.2 := by
        rw [hDotDiff]
        nlinarith [sub_nonneg.mpr hL₀]
      linarith [hL p hp]
  rcases hNe with ⟨x₀, hx₀⟩
  have hBddLag : BddBelow ((fun p : X × (ι → ℝ) ↦ f p.1 - π ⬝ᵥ p.2) '' F) :=
    ⟨Φ₀ - π ⬝ᵥ yHat, by rintro _ ⟨p, hp, rfl⟩; exact hPointwise p hp⟩
  have hLagGe : Φ₀ - π ⬝ᵥ yHat ≤ copyLagrangianVal F f π :=
    le_copyLagrangianVal ⟨(x₀, yHat), hx₀⟩ hPointwise
  have hCutGe : Φ₀ ≤ strengthenedAffineCut (copyLagrangianVal F f π) π yHat := by
    rw [strengthenedAffineCut_apply]
    linarith
  have hCutLe : strengthenedAffineCut (copyLagrangianVal F f π) π yHat ≤ Φ₀ :=
    strengthenedAffineCut_le_copySubproblemVal hBddLag ⟨x₀, hx₀⟩
  have hExact : strengthenedAffineCut (copyLagrangianVal F f π) π yHat = Φ₀ :=
    le_antisymm hCutLe hCutGe
  exact ⟨hExact, π, hExact⟩

private lemma exists_multiplier_halfspace_fiber_bound {m n ι : Type*}
    [Finite m] [Fintype n] [Fintype ι]
    {M : Matrix m (n ⊕ ι) ℝ} {d : m → ℝ} {c : n → ℝ} {yHat : ι → ℝ} {vStar : ℝ}
    (hFeas : ∃ x : n → ℝ, M *ᵥ Sum.elim x yHat ≤ d)
    (hBound : ∀ x : n → ℝ, M *ᵥ Sum.elim x yHat ≤ d → vStar ≤ c ⬝ᵥ x) :
    ∃ π : ι → ℝ, ∀ (x : n → ℝ) (y : ι → ℝ),
      M *ᵥ Sum.elim x y ≤ d → vStar - π ⬝ᵥ yHat ≤ c ⬝ᵥ x - π ⬝ᵥ y := by
  classical
  let _ := Fintype.ofFinite m
  let D : Matrix ((m ⊕ ι) ⊕ ι) (n ⊕ ι) ℝ := Matrix.of fun row col ↦
    match row with
    | .inl (.inl r) => M r col
    | .inl (.inr i) => if col = .inr i then (1 : ℝ) else 0
    | .inr i => if col = .inr i then (-1 : ℝ) else 0
  let rhs : (m ⊕ ι) ⊕ ι → ℝ := Sum.elim (Sum.elim d yHat) (-yHat)
  have hD_iff : ∀ z : (n ⊕ ι) → ℝ,
      D *ᵥ z ≤ rhs ↔ M *ᵥ z ≤ d ∧ z ∘ Sum.inr = yHat := by
    intro z
    constructor
    · intro hz
      refine ⟨fun r ↦ ?_, funext fun i ↦ le_antisymm ?_ ?_⟩
      · simpa [D, rhs, Matrix.mulVec, dotProduct] using hz (.inl (.inl r))
      · simpa [D, rhs, Matrix.mulVec, dotProduct] using hz (.inl (.inr i))
      · have hi := hz (.inr i)
        simp only [D, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
          Pi.neg_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at hi
        change yHat i ≤ z (.inr i)
        linarith
    · rintro ⟨hMz, hzY⟩ ((r | i) | i)
      · simpa [D, rhs, Matrix.mulVec, dotProduct] using hMz r
      · simpa [D, rhs, Matrix.mulVec, dotProduct] using (congrFun hzY i).le
      · have hi : z (.inr i) = yHat i := congrFun hzY i
        simp only [D, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
          Pi.neg_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        linarith
  obtain ⟨x₀, hx₀⟩ := hFeas
  have hD_feas : ∃ z : (n ⊕ ι) → ℝ, D *ᵥ z ≤ rhs := ⟨Sum.elim x₀ yHat, (hD_iff _).mpr ⟨hx₀, rfl⟩⟩
  let cExt : (n ⊕ ι) → ℝ := Sum.elim (-c) 0
  have hD_bound : ∀ z : (n ⊕ ι) → ℝ, D *ᵥ z ≤ rhs → cExt ⬝ᵥ z ≤ -vStar := by
    intro z hz
    obtain ⟨hMz, hzY⟩ := (hD_iff z).mp hz
    have hElim : Sum.elim (z ∘ Sum.inl) yHat = z := by
      rw [← hzY]; ext (j | i) <;> rfl
    have hLe : vStar ≤ c ⬝ᵥ (z ∘ Sum.inl) := hBound (z ∘ Sum.inl) (hElim.symm ▸ hMz)
    have hDot : cExt ⬝ᵥ z = -(c ⬝ᵥ (z ∘ Sum.inl)) := by
      simp [cExt, dotProduct, Fintype.sum_sum_type]
    linarith
  obtain ⟨u, hu0, hDu, huRhs⟩ := (D.farkas_affine hD_feas cExt (-vStar)).mp hD_bound
  let uM : m → ℝ := fun r ↦ u (.inl (.inl r))
  let π : ι → ℝ := fun i ↦ u (.inr i) - u (.inl (.inr i))
  have hColInl (j : n) : (Mᵀ *ᵥ uM) (.inl j) = -c j := by
    simpa [D, uM, cExt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hDu (.inl j)
  have hColInr (i : ι) : (Mᵀ *ᵥ uM) (.inr i) = π i := by
    have hi := congrFun hDu (.inr i)
    simp only [D, cExt, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inr, Pi.zero_apply, ↓reduceIte, Sum.inr.injEq, ite_mul,
      one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ] at hi
    have hMu : (Mᵀ *ᵥ uM) (.inr i) = ∑ r : m, M r (.inr i) * u (.inl (.inl r)) := rfl
    have hPi : π i = u (.inr i) - u (.inl (.inr i)) := rfl
    linarith
  have hRhsIneq : vStar - π ⬝ᵥ yHat ≤ -(uM ⬝ᵥ d) := by
    simp only [rhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      mul_neg, Finset.sum_neg_distrib] at huRhs
    have h1 : uM ⬝ᵥ d = ∑ r : m, u (.inl (.inl r)) * d r := rfl
    have h2 : π ⬝ᵥ yHat =
        (∑ i : ι, u (.inr i) * yHat i) - ∑ i : ι, u (.inl (.inr i)) * yHat i := by
      simp [π, dotProduct, sub_mul, Finset.sum_sub_distrib]
    linarith
  refine ⟨π, fun x y hMp ↦ ?_⟩
  have hPairLe : uM ⬝ᵥ (M *ᵥ Sum.elim x y) ≤ uM ⬝ᵥ d :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hMp r) (hu0 (.inl (.inl r)))
  have hPairId : uM ⬝ᵥ (M *ᵥ Sum.elim x y) = -(c ⬝ᵥ x - π ⬝ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hColInl, hColInr,
      neg_mul, Finset.sum_neg_distrib]
    ring
  linarith

/-- Zero Lagrangian duality gap for rational polyhedral mixed-integer copy subproblems at binary
states (Zou–Ahmed–Sun 2019): if `P ⊆ ((n ⊕ ι) → ℝ)` is a rational polyhedron whose `J`-mixed-integer
points satisfy `IsUnitIntervalVec (z ∘ Sum.inr)`, `c : n → ℝ` is bounded below on the feasible
mixed-integer set, and `yHat ∈ {0, 1}^ι` has a nonempty feasible fiber, then there exists a
multiplier `π : ι → ℝ` whose strengthened Lagrangian cut is exact at `yHat`. -/
theorem exists_multiplier_mixedIntCopy_exact {n ι : Type*} [Fintype n] [Fintype ι]
    {J : Set (n ⊕ ι)} {P : Set ((n ⊕ ι) → ℝ)} {c : n → ℝ} {yHat : ι → ℝ}
    (hP : TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft (n ⊕ ι)) P)
    (hUnit : ∀ z ∈ P ∩ mixedIntPoints J, IsUnitIntervalVec (z ∘ Sum.inr))
    (hBdd : BddBelow ((fun z : (n ⊕ ι) → ℝ ↦ c ⬝ᵥ (z ∘ Sum.inl)) '' (P ∩ mixedIntPoints J)))
    (hyHat : IsBinaryVec yHat)
    (hNe : {x : n → ℝ | Sum.elim x yHat ∈ P ∩ mixedIntPoints J}.Nonempty) :
    let F : Set ((n → ℝ) × (ι → ℝ)) := {p | Sum.elim p.1 p.2 ∈ P ∩ mixedIntPoints J}
    ∃ π : ι → ℝ,
      strengthenedAffineCut (copyLagrangianVal F (fun x ↦ c ⬝ᵥ x) π) π yHat =
        copySubproblemVal F (fun x ↦ c ⬝ᵥ x) yHat := by
  intro F
  have hHullPoly : TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft (n ⊕ ι)) (mixedIntegerHull J P) :=
    isRationalPolyhedron_mixedIntegerHull J hP
  obtain ⟨k, M_rat, d_rat, hHullEq⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp hHullPoly
  let M : Matrix (Fin k) (n ⊕ ι) ℝ := M_rat.map (Rat.cast : ℚ → ℝ)
  let d : Fin k → ℝ := fun r ↦ (d_rat r : ℝ)
  let e : ((n → ℝ) × (ι → ℝ)) ≃ₗ[ℝ] ((n ⊕ ι) → ℝ) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      invFun := fun z ↦ (z ∘ Sum.inl, z ∘ Sum.inr)
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun z ↦ by ext (j | i) <;> rfl
      map_add' := fun p q ↦ by ext (j | i) <;> rfl
      map_smul' := fun a p ↦ by ext (j | i) <;> rfl }
  have heImageF : e '' F = P ∩ mixedIntPoints J := by
    ext z
    exact ⟨fun ⟨_, hp, hEq⟩ ↦ hEq ▸ hp, fun hz ↦ ⟨e.symm z, by simpa [F, e] using hz,
      e.apply_symm_apply z⟩⟩
  have hMemConvF (p : (n → ℝ) × (ι → ℝ)) :
      p ∈ convexHull ℝ F ↔ M *ᵥ (Sum.elim p.1 p.2) ≤ d := by
    have h1 : p ∈ convexHull ℝ F ↔ e p ∈ e.toLinearMap '' convexHull ℝ F :=
      ⟨fun hp ↦ ⟨p, hp, rfl⟩, fun ⟨q, hq, hEq⟩ ↦ e.injective hEq ▸ hq⟩
    rw [h1, e.toLinearMap.image_convexHull, LinearEquiv.coe_toLinearMap, heImageF, ←
        mixedIntegerHull_def,
      hHullEq, Matrix.mem_halfspacePolyhedron_iff]
    rfl
  obtain ⟨L, hL⟩ := hBdd
  let objLin : ((n → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ c ⬝ᵥ p.1
      map_add' := fun p q ↦ dotProduct_add c p.1 q.1
      map_smul' := fun a p ↦ by simp [dotProduct_smul] }
  have hConvHullBound : ∀ p ∈ convexHull ℝ F, L ≤ c ⬝ᵥ p.1 := by
    have hSub : convexHull ℝ F ⊆ {p : (n → ℝ) × (ι → ℝ) | L ≤ objLin p} := by
      refine convexHull_min (fun p hp ↦ hL ⟨Sum.elim p.1 p.2, hp, rfl⟩) ?_
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      change L ≤ objLin (a • p₁ + b • p₂)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc
        L = (a + b) * L := by rw [hab, one_mul]
        _ = a * L + b * L := add_mul a b L
        _ ≤ a * objLin p₁ + b * objLin p₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)
    exact fun p hp ↦ hSub hp
  have hBddConvFiber : BddBelow ((fun x : n → ℝ ↦ c ⬝ᵥ x) ''
      {x : n → ℝ | (x, yHat) ∈ convexHull ℝ F}) :=
    ⟨L, by rintro _ ⟨x, hx, rfl⟩; exact hConvHullBound (x, yHat) hx⟩
  have hValEq : copySubproblemVal (convexHull ℝ F) (fun x ↦ c ⬝ᵥ x) yHat =
      copySubproblemVal F (fun x ↦ c ⬝ᵥ x) yHat :=
    sInf_convexHull_fiber_eq_of_isBinaryVec (fun p hp ↦ hUnit (Sum.elim p.1 p.2) hp)
      (objLin.concaveOn (convex_convexHull ℝ F)) hyHat hNe hBddConvFiber
  rcases hNe with ⟨x₀, hx₀⟩
  obtain ⟨π, hπ⟩ := exists_multiplier_halfspace_fiber_bound
    ⟨x₀, (hMemConvF (x₀, yHat)).mp (subset_convexHull ℝ F hx₀)⟩
    fun x hx ↦
      hValEq.symm.trans_le (copySubproblemVal_le hBddConvFiber ((hMemConvF (x, yHat)).mpr hx))
  have hLagBound : ∀ p ∈ F,
      copySubproblemVal F (fun x ↦ c ⬝ᵥ x) yHat - π ⬝ᵥ yHat ≤ c ⬝ᵥ p.1 - π ⬝ᵥ p.2 :=
    fun p hp ↦ hπ p.1 p.2 ((hMemConvF p).mp (subset_convexHull ℝ F hp))
  have hBddLag : BddBelow ((fun p : (n → ℝ) × (ι → ℝ) ↦ c ⬝ᵥ p.1 - π ⬝ᵥ p.2) '' F) :=
    ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact hLagBound p hp⟩
  have hLagGe := le_copyLagrangianVal ⟨(x₀, yHat), hx₀⟩ hLagBound
  refine ⟨π, le_antisymm (strengthenedAffineCut_le_copySubproblemVal hBddLag ⟨x₀, hx₀⟩) ?_⟩
  rw [strengthenedAffineCut_apply]
  linarith

end ConvexificationAndExactness

end CopyLagrangian

/-! ### 2. Papadakos core-point updates -/

section CorePointUpdate

variable {ι : Type*}

/-- Papadakos convex-combination core-point update `(1 - lam) • yCore + lam • yHat`. -/
def corePointUpdate (lam : ℝ) (yCore yHat : ι → ℝ) : ι → ℝ :=
  (1 - lam) • yCore + lam • yHat

lemma corePointUpdate_def (lam : ℝ) (yCore yHat : ι → ℝ) :
    corePointUpdate lam yCore yHat = (1 - lam) • yCore + lam • yHat := rfl

@[simp, grind =]
lemma corePointUpdate_apply (lam : ℝ) (yCore yHat : ι → ℝ) (i : ι) :
    corePointUpdate lam yCore yHat i = (1 - lam) * yCore i + lam * yHat i := rfl

/-- For `0 ≤ lam ≤ 1`, `corePointUpdate lam yCore yHat` preserves membership in any convex set
`S ⊆ (ι → ℝ)`. -/
theorem corePointUpdate_mem_of_convex {S : Set (ι → ℝ)} {lam : ℝ} {yCore yHat : ι → ℝ}
    (hS : Convex ℝ S) (hyCore : yCore ∈ S) (hyHat : yHat ∈ S)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    corePointUpdate lam yCore yHat ∈ S :=
  hS hyCore hyHat (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)

/-- For `0 ≤ lam ≤ 1`, `corePointUpdate` preserves unit-hypercube bounds `IsUnitIntervalVec`. -/
theorem isUnitIntervalVec_corePointUpdate {lam : ℝ} {yCore yHat : ι → ℝ}
    (hyCore : IsUnitIntervalVec yCore) (hyHat : IsUnitIntervalVec yHat)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsUnitIntervalVec (corePointUpdate lam yCore yHat) := by
  rw [isUnitIntervalVec_iff] at hyCore hyHat ⊢
  intro i
  rw [corePointUpdate_apply]
  have hc := hyCore i
  have hh := hyHat i
  exact ⟨by nlinarith, by nlinarith⟩

/-- Strict interiority of the Papadakos core-point update: if `yCore i ∈ (0, 1)` for every `i`,
`yHat ∈ [0, 1]^ι`, and `0 ≤ lam < 1`, then `corePointUpdate lam yCore yHat i ∈ (0, 1)` for every
`i`. -/
theorem mem_Ioo_corePointUpdate {lam : ℝ} {yCore yHat : ι → ℝ}
    (hyCore : ∀ i : ι, yCore i ∈ Set.Ioo (0 : ℝ) 1)
    (hyHat : IsUnitIntervalVec yHat) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (i : ι) :
    corePointUpdate lam yCore yHat i ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hc0, hc1⟩ := hyCore i
  obtain ⟨hh0, hh1⟩ := isUnitIntervalVec_iff.mp hyHat i
  rw [Set.mem_Ioo, corePointUpdate_apply]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Midpoint Papadakos core-point update (`lam = 1 / 2`) preserves strict interiority in
`(0, 1)^ι`. -/
theorem mem_Ioo_corePointUpdate_half {yCore yHat : ι → ℝ}
    (hyCore : ∀ i : ι, yCore i ∈ Set.Ioo (0 : ℝ) 1) (hyHat : IsUnitIntervalVec yHat) (i : ι) :
    corePointUpdate (1 / 2) yCore yHat i ∈ Set.Ioo (0 : ℝ) 1 :=
  mem_Ioo_corePointUpdate hyCore hyHat (by norm_num) (by norm_num) i

end CorePointUpdate

/-! ### 3. Copy-linked LP duality, Magnanti–Wong cuts, and strengthened dominance -/

section CopyLPDualityAndMagnantiWong

section CoreAffineCut

variable {ι : Type*} [Fintype ι]

/-- Core-point affine optimality cut `y ↦ ρ + α ⬝ᵥ (y - yCore)` centered at `yCore` with value `ρ`
and subgradient `α`. -/
def coreAffineCut (ρ : ℝ) (α yCore y : ι → ℝ) : ℝ := ρ + α ⬝ᵥ (y - yCore)

lemma coreAffineCut_def (ρ : ℝ) (α yCore y : ι → ℝ) :
    coreAffineCut ρ α yCore y = ρ + α ⬝ᵥ (y - yCore) := rfl

@[simp, grind =] lemma coreAffineCut_apply (ρ : ℝ) (α yCore y : ι → ℝ) :
    coreAffineCut ρ α yCore y = ρ + α ⬝ᵥ (y - yCore) := rfl

/-- At the core point `yCore`, `coreAffineCut ρ α yCore yCore` evaluates to `ρ`. -/
theorem coreAffineCut_self (ρ : ℝ) (α yCore : ι → ℝ) :
    coreAffineCut ρ α yCore yCore = ρ := by
  rw [coreAffineCut_apply, sub_self, dotProduct_zero, add_zero]

/-- Constant vertical shift identity between a strengthened affine cut and a core-point affine cut
sharing multiplier `α`: their difference at every `y` equals `(η + α ⬝ᵥ yCore) - ρ`, independent
of `y`. -/
theorem strengthenedAffineCut_sub_coreAffineCut (η ρ : ℝ) (α yCore y : ι → ℝ) :
    strengthenedAffineCut η α y - coreAffineCut ρ α yCore y = (η + α ⬝ᵥ yCore) - ρ := by
  rw [strengthenedAffineCut_apply, coreAffineCut_apply, dotProduct_sub]
  ring

end CoreAffineCut

section CopyLPModel

variable {m n ι : Type*}

/-- Canonical copy-linked LP feasible set
`{(x, yP) | A *ᵥ x + B *ᵥ yP = b ∧ (∀ j, 0 ≤ x j) ∧ IsUnitIntervalVec yP}`. -/
def copyLPFeasibleSet [Fintype n] [Fintype ι]
    (A : Matrix m n ℝ) (B : Matrix m ι ℝ) (b : m → ℝ) : Set ((n → ℝ) × (ι → ℝ)) :=
  {p | A *ᵥ p.1 + B *ᵥ p.2 = b ∧ (∀ j, 0 ≤ p.1 j) ∧ IsUnitIntervalVec p.2}

lemma copyLPFeasibleSet_def [Fintype n] [Fintype ι]
    (A : Matrix m n ℝ) (B : Matrix m ι ℝ) (b : m → ℝ) :
    copyLPFeasibleSet A B b =
      {p | A *ᵥ p.1 + B *ᵥ p.2 = b ∧ (∀ j, 0 ≤ p.1 j) ∧ IsUnitIntervalVec p.2} := rfl

@[simp, grind =] lemma mem_copyLPFeasibleSet_iff [Fintype n] [Fintype ι]
    {A : Matrix m n ℝ} {B : Matrix m ι ℝ} {b : m → ℝ} {p : (n → ℝ) × (ι → ℝ)} :
    p ∈ copyLPFeasibleSet A B b ↔
      A *ᵥ p.1 + B *ᵥ p.2 = b ∧ (∀ j, 0 ≤ p.1 j) ∧ IsUnitIntervalVec p.2 := Iff.rfl

/-- Dual feasibility for the copy-constrained LP subproblem `min {c ⬝ᵥ x | A *ᵥ x + B *ᵥ yP = b,
yP = y, x ≥ 0, yP ∈ [0, 1]^ι}` with equality multipliers `(π, α)` and unit-box multipliers
`μ, ν ≥ 0`. -/
def IsCopyLPDualFeasible [Fintype m]
    (A : Matrix m n ℝ) (B : Matrix m ι ℝ) (c : n → ℝ) (π : m → ℝ) (α μ ν : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ (∀ i, 0 ≤ ν i) ∧ (∀ j, (Aᵀ *ᵥ π) j ≤ c j) ∧ Bᵀ *ᵥ π + α + μ - ν = 0

lemma isCopyLPDualFeasible_def [Fintype m]
    (A : Matrix m n ℝ) (B : Matrix m ι ℝ) (c : n → ℝ) (π : m → ℝ) (α μ ν : ι → ℝ) :
    IsCopyLPDualFeasible A B c π α μ ν =
      ((∀ i, 0 ≤ μ i) ∧ (∀ i, 0 ≤ ν i) ∧ (∀ j, (Aᵀ *ᵥ π) j ≤ c j) ∧
        Bᵀ *ᵥ π + α + μ - ν = 0) := rfl

@[simp, grind =] lemma isCopyLPDualFeasible_iff [Fintype m]
    {A : Matrix m n ℝ} {B : Matrix m ι ℝ} {c : n → ℝ} {π : m → ℝ} {α μ ν : ι → ℝ} :
    IsCopyLPDualFeasible A B c π α μ ν ↔
      (∀ i, 0 ≤ μ i) ∧ (∀ i, 0 ≤ ν i) ∧ (∀ j, (Aᵀ *ᵥ π) j ≤ c j) ∧
        Bᵀ *ᵥ π + α + μ - ν = 0 := Iff.rfl

/-- Dual objective value `b ⬝ᵥ π + y ⬝ᵥ α - ∑ i, ν i` of the copy-linked LP at master state `y`. -/
def copyLPDualObj [Fintype m] [Fintype ι]
    (b : m → ℝ) (y : ι → ℝ) (π : m → ℝ) (α ν : ι → ℝ) : ℝ :=
  b ⬝ᵥ π + y ⬝ᵥ α - ∑ i : ι, ν i

lemma copyLPDualObj_def [Fintype m] [Fintype ι]
    (b : m → ℝ) (y : ι → ℝ) (π : m → ℝ) (α ν : ι → ℝ) :
    copyLPDualObj b y π α ν = b ⬝ᵥ π + y ⬝ᵥ α - ∑ i : ι, ν i := rfl

@[simp, grind =] lemma copyLPDualObj_apply [Fintype m] [Fintype ι]
    (b : m → ℝ) (y : ι → ℝ) (π : m → ℝ) (α ν : ι → ℝ) :
    copyLPDualObj b y π α ν = b ⬝ᵥ π + y ⬝ᵥ α - ∑ i : ι, ν i := rfl

/-- Centering `copyLPDualObj` at any `yCore` reproduces `copyLPDualObj b y π α ν` via
`coreAffineCut`. -/
theorem coreAffineCut_copyLPDualObj_eq [Fintype m] [Fintype ι]
    (b : m → ℝ) (yCore y : ι → ℝ) (π : m → ℝ) (α ν : ι → ℝ) :
    coreAffineCut (copyLPDualObj b yCore π α ν) α yCore y = copyLPDualObj b y π α ν := by
  rw [coreAffineCut_apply, copyLPDualObj_apply, copyLPDualObj_apply, dotProduct_sub,
    dotProduct_comm α y, dotProduct_comm α yCore]
  ring

/-- Fundamental weak-duality and Lagrangian lower bound for copy-linked LPs: for any dual-feasible
`(π, α, μ, ν)`, any `(x, yP) ∈ copyLPFeasibleSet A B b`, and any `yCore : ι → ℝ`,
`b ⬝ᵥ π - ∑ i, ν i = copyLPDualObj b yCore π α ν - α ⬝ᵥ yCore ≤ c ⬝ᵥ x - α ⬝ᵥ yP`. -/
theorem copyLPDualObj_sub_le_lagrangian [Fintype m] [Fintype n] [Fintype ι]
    {A : Matrix m n ℝ} {B : Matrix m ι ℝ} {b : m → ℝ} {c x : n → ℝ}
    {π : m → ℝ} {α μ ν yP : ι → ℝ}
    (hDual : IsCopyLPDualFeasible A B c π α μ ν)
    (hPrimal : (x, yP) ∈ copyLPFeasibleSet A B b) (yCore : ι → ℝ) :
    b ⬝ᵥ π - ∑ i : ι, ν i ≤ c ⬝ᵥ x - α ⬝ᵥ yP ∧
      copyLPDualObj b yCore π α ν - α ⬝ᵥ yCore ≤ c ⬝ᵥ x - α ⬝ᵥ yP := by
  obtain ⟨hμ, hν, hAπ, hBπ⟩ := isCopyLPDualFeasible_iff.mp hDual
  obtain ⟨hEq, hx0, hyUnit⟩ := mem_copyLPFeasibleSet_iff.mp hPrimal
  have hUnit := isUnitIntervalVec_iff.mp hyUnit
  have hbπ : b ⬝ᵥ π = x ⬝ᵥ (Aᵀ *ᵥ π) + yP ⬝ᵥ (Bᵀ *ᵥ π) := by
    rw [← hEq, add_dotProduct, dotProduct_comm (A *ᵥ x) π, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm x, dotProduct_comm (B *ᵥ yP) π,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm yP]
  have hxBound : x ⬝ᵥ (Aᵀ *ᵥ π) ≤ c ⬝ᵥ x := by
    rw [dotProduct_comm c x]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hAπ j) (hx0 j)
  have hBπ_eq : Bᵀ *ᵥ π = -α - μ + ν := by
    ext i
    have hi := congrFun hBπ i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
    linarith
  have hyBound : yP ⬝ᵥ (Bᵀ *ᵥ π) - ∑ i : ι, ν i ≤ -(α ⬝ᵥ yP) := by
    rw [hBπ_eq]
    have hμNonneg : 0 ≤ yP ⬝ᵥ μ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hUnit i).1 (hμ i)
    have hνSlack : 0 ≤ ∑ i : ι, ν i * (1 - yP i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν i) (sub_nonneg.mpr (hUnit i).2)
    have hSlackId : yP ⬝ᵥ (-α - μ + ν) - ∑ i : ι, ν i =
        -(α ⬝ᵥ yP) - yP ⬝ᵥ μ - ∑ i : ι, ν i * (1 - yP i) := by
      simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_comm yP α,
        mul_sub, mul_one, Finset.sum_sub_distrib]
      have hComm : ∑ i : ι, ν i * yP i = yP ⬝ᵥ ν :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      linarith
    linarith
  have hMain : b ⬝ᵥ π - ∑ i : ι, ν i ≤ c ⬝ᵥ x - α ⬝ᵥ yP := by linarith
  refine ⟨hMain, ?_⟩
  have hShift : copyLPDualObj b yCore π α ν - α ⬝ᵥ yCore = b ⬝ᵥ π - ∑ i : ι, ν i := by
    rw [copyLPDualObj_apply, dotProduct_comm yCore α]
    ring
  rwa [hShift]

/-- Copy-linked LP weak duality at fixed master state `y`: for any dual-feasible `(π, α, μ, ν)` and
any `(x, y) ∈ copyLPFeasibleSet A B b`, `copyLPDualObj b y π α ν ≤ c ⬝ᵥ x`. -/
theorem copyLPDualObj_le_dotProduct [Fintype m] [Fintype n] [Fintype ι]
    {A : Matrix m n ℝ} {B : Matrix m ι ℝ} {b : m → ℝ} {c x : n → ℝ}
    {π : m → ℝ} {α μ ν y : ι → ℝ}
    (hDual : IsCopyLPDualFeasible A B c π α μ ν)
    (hPrimal : (x, y) ∈ copyLPFeasibleSet A B b) :
    copyLPDualObj b y π α ν ≤ c ⬝ᵥ x := by
  have h := (copyLPDualObj_sub_le_lagrangian hDual hPrimal y).2
  linarith

/-- Benders-cut validity of any dual-feasible core-point cut (including Magnanti–Wong secondary and
Papadakos independent core-point cuts) over any feasible restriction `F ⊆ copyLPFeasibleSet A B b`.
-/
theorem isBendersCut_coreAffineCut_of_subset [Fintype m] [Fintype n] [Fintype ι]
    {A : Matrix m n ℝ} {B : Matrix m ι ℝ} {b : m → ℝ} {c : n → ℝ}
    {π : m → ℝ} {α μ ν : ι → ℝ} {F : Set ((n → ℝ) × (ι → ℝ))}
    (hDual : IsCopyLPDualFeasible A B c π α μ ν)
    (hSub : F ⊆ copyLPFeasibleSet A B b) (yCore : ι → ℝ) :
    IsBendersCut {y | ∃ x, (x, y) ∈ F} (copySubproblemVal F (fun x ↦ c ⬝ᵥ x))
      (coreAffineCut (copyLPDualObj b yCore π α ν) α yCore) := by
  rw [isBendersCut_iff]
  intro y hy
  refine le_copySubproblemVal hy fun x hxy ↦ ?_
  rw [coreAffineCut_copyLPDualObj_eq]
  exact copyLPDualObj_le_dotProduct hDual (hSub hxy)

/-- Optimality in the Magnanti–Wong secondary dual problem: `(π, α, μ, ν)` is dual feasible,
attains the optimal value `vHat` at `yHat`, and maximizes `copyLPDualObj b yCore` among all dual
solutions optimal at `yHat`. -/
def IsMagnantiWongDualOptimal [Fintype m] [Fintype ι]
    (A : Matrix m n ℝ) (B : Matrix m ι ℝ) (b : m → ℝ) (c : n → ℝ)
    (yHat yCore : ι → ℝ) (vHat : ℝ) (π : m → ℝ) (α μ ν : ι → ℝ) : Prop :=
  IsCopyLPDualFeasible A B c π α μ ν ∧
    copyLPDualObj b yHat π α ν = vHat ∧
    ∀ (π' : m → ℝ) (α' μ' ν' : ι → ℝ),
      IsCopyLPDualFeasible A B c π' α' μ' ν' →
      copyLPDualObj b yHat π' α' ν' = vHat →
      copyLPDualObj b yCore π' α' ν' ≤ copyLPDualObj b yCore π α ν

lemma isMagnantiWongDualOptimal_def [Fintype m] [Fintype ι]
    (A : Matrix m n ℝ) (B : Matrix m ι ℝ) (b : m → ℝ) (c : n → ℝ)
    (yHat yCore : ι → ℝ) (vHat : ℝ) (π : m → ℝ) (α μ ν : ι → ℝ) :
    IsMagnantiWongDualOptimal A B b c yHat yCore vHat π α μ ν =
      (IsCopyLPDualFeasible A B c π α μ ν ∧
        copyLPDualObj b yHat π α ν = vHat ∧
        ∀ (π' : m → ℝ) (α' μ' ν' : ι → ℝ),
          IsCopyLPDualFeasible A B c π' α' μ' ν' →
          copyLPDualObj b yHat π' α' ν' = vHat →
          copyLPDualObj b yCore π' α' ν' ≤ copyLPDualObj b yCore π α ν) := rfl

@[simp, grind =]
lemma isMagnantiWongDualOptimal_iff [Fintype m] [Fintype ι]
    {A : Matrix m n ℝ} {B : Matrix m ι ℝ} {b : m → ℝ} {c : n → ℝ}
    {yHat yCore : ι → ℝ} {vHat : ℝ} {π : m → ℝ} {α μ ν : ι → ℝ} :
    IsMagnantiWongDualOptimal A B b c yHat yCore vHat π α μ ν ↔
      IsCopyLPDualFeasible A B c π α μ ν ∧
        copyLPDualObj b yHat π α ν = vHat ∧
        ∀ (π' : m → ℝ) (α' μ' ν' : ι → ℝ),
          IsCopyLPDualFeasible A B c π' α' μ' ν' →
          copyLPDualObj b yHat π' α' ν' = vHat →
          copyLPDualObj b yCore π' α' ν' ≤ copyLPDualObj b yCore π α ν := Iff.rfl

/-- Exact LP Lagrangian identity for dual solutions tight at a primal feasible pair `(xHat, yHat)`:
whenever `IsCopyLPDualFeasible A B c π α μ ν`, `(xHat, yHat) ∈ copyLPFeasibleSet A B b`, and
`copyLPDualObj b yHat π α ν = c ⬝ᵥ xHat`, the core-point dual value `copyLPDualObj b yCore π α ν`
equals `copyLagrangianVal (copyLPFeasibleSet A B b) (fun x ↦ c ⬝ᵥ x) α + α ⬝ᵥ yCore`. -/
theorem magnantiWong_eq_copyLagrangianVal [Fintype m] [Fintype n] [Fintype ι]
    {A : Matrix m n ℝ} {B : Matrix m ι ℝ} {b : m → ℝ} {c xHat : n → ℝ}
    {π : m → ℝ} {α μ ν yHat : ι → ℝ}
    (hDual : IsCopyLPDualFeasible A B c π α μ ν)
    (hPrimal : (xHat, yHat) ∈ copyLPFeasibleSet A B b)
    (hTight : copyLPDualObj b yHat π α ν = c ⬝ᵥ xHat) (yCore : ι → ℝ) :
    copyLPDualObj b yCore π α ν =
      copyLagrangianVal (copyLPFeasibleSet A B b) (fun x ↦ c ⬝ᵥ x) α + α ⬝ᵥ yCore := by
  let F_LP := copyLPFeasibleSet A B b
  have hLower : ∀ p ∈ F_LP,
      copyLPDualObj b yCore π α ν - α ⬝ᵥ yCore ≤ c ⬝ᵥ p.1 - α ⬝ᵥ p.2 :=
    fun p hp ↦ (copyLPDualObj_sub_le_lagrangian hDual hp yCore).2
  have hBdd : BddBelow ((fun p : (n → ℝ) × (ι → ℝ) ↦ c ⬝ᵥ p.1 - α ⬝ᵥ p.2) '' F_LP) :=
    ⟨copyLPDualObj b yCore π α ν - α ⬝ᵥ yCore, by rintro _ ⟨p, hp, rfl⟩; exact hLower p hp⟩
  have hLe : copyLPDualObj b yCore π α ν - α ⬝ᵥ yCore ≤
      copyLagrangianVal F_LP (fun x ↦ c ⬝ᵥ x) α :=
    le_copyLagrangianVal ⟨(xHat, yHat), hPrimal⟩ hLower
  have hGe : copyLagrangianVal F_LP (fun x ↦ c ⬝ᵥ x) α ≤
      copyLPDualObj b yCore π α ν - α ⬝ᵥ yCore := by
    have hAtHat : copyLagrangianVal F_LP (fun x ↦ c ⬝ᵥ x) α ≤ c ⬝ᵥ xHat - α ⬝ᵥ yHat :=
      copyLagrangianVal_le hBdd hPrimal
    have hShiftEq : c ⬝ᵥ xHat - α ⬝ᵥ yHat = copyLPDualObj b yCore π α ν - α ⬝ᵥ yCore := by
      rw [← hTight, copyLPDualObj_apply, copyLPDualObj_apply, dotProduct_comm yHat α,
        dotProduct_comm yCore α]
      ring
    exact hAtHat.trans_eq hShiftEq
  linarith [le_antisymm hLe hGe]

/-- Single-block dominance of the strengthened Lagrangian cut over any dual-feasible core-point LP
cut: for any `IsCopyLPDualFeasible A B c π α μ ν` and any nonempty mixed-integer restriction
`F_INT ⊆ copyLPFeasibleSet A B b`, setting `ρ = copyLPDualObj b yCore π α ν` and
`η = copyLagrangianVal F_INT (fun x ↦ c ⬝ᵥ x) α` gives `ρ - α ⬝ᵥ yCore ≤ η` and global cut
dominance `coreAffineCut ρ α yCore y ≤ strengthenedAffineCut η α y` for all `y : ι → ℝ`. -/
theorem coreAffineCut_le_strengthenedAffineCut [Fintype m] [Fintype n] [Fintype ι]
    {A : Matrix m n ℝ} {B : Matrix m ι ℝ} {b : m → ℝ} {c : n → ℝ}
    {π : m → ℝ} {α μ ν : ι → ℝ} {F_INT : Set ((n → ℝ) × (ι → ℝ))}
    (hDual : IsCopyLPDualFeasible A B c π α μ ν)
    (hSub : F_INT ⊆ copyLPFeasibleSet A B b) (hNe : F_INT.Nonempty) (yCore : ι → ℝ) :
    let ρ : ℝ := copyLPDualObj b yCore π α ν
    let η : ℝ := copyLagrangianVal F_INT (fun x ↦ c ⬝ᵥ x) α
    ρ - α ⬝ᵥ yCore ≤ η ∧
      ∀ y : ι → ℝ, coreAffineCut ρ α yCore y ≤ strengthenedAffineCut η α y := by
  intro ρ η
  have hIntercept : ρ - α ⬝ᵥ yCore ≤ η :=
    le_copyLagrangianVal hNe fun p hp ↦
      (copyLPDualObj_sub_le_lagrangian hDual (hSub hp) yCore).2
  refine ⟨hIntercept, fun y ↦ ?_⟩
  have hDiff := strengthenedAffineCut_sub_coreAffineCut η ρ α yCore y
  linarith

end CopyLPModel

section ScenarioWeightedDominance

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- Scenario-weighted cut dominance: across scenarios `ω : Ω` with nonnegative weights `w ω ≥ 0`,
if `ρ ω - α ω ⬝ᵥ yCore ≤ η ω` for every `ω`, then the scenario-weighted strengthened cut globally
dominates the scenario-weighted core-point cut. -/
theorem weightedRecourse_coreAffineCut_le_strengthenedAffineCut
    {w : Ω → ℝ} {ρ η : Ω → ℝ} {α : Ω → ι → ℝ} {yCore : ι → ℝ}
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hDom : ∀ ω : Ω, ρ ω - α ω ⬝ᵥ yCore ≤ η ω) (y : ι → ℝ) :
    weightedRecourse w (fun ω z ↦ coreAffineCut (ρ ω) (α ω) yCore z) y ≤
      weightedRecourse w (fun ω z ↦ strengthenedAffineCut (η ω) (α ω) z) y := by
  refine weightedRecourse_mono hw fun ω ↦ ?_
  have hDiff := strengthenedAffineCut_sub_coreAffineCut (η ω) (ρ ω) (α ω) yCore y
  linarith [hDom ω]

/-- Direct scenario-weighted strengthened-cut dominance from scenario-wise LP dual feasibility and
nonempty mixed-integer restrictions `F_INT ω ⊆ copyLPFeasibleSet (A ω) (B ω) (b ω)`. -/
theorem weightedRecourse_coreAffineCut_le_strengthenedAffineCut_of_dualFeasible
    {m n : Type*} [Fintype m] [Fintype n]
    {w : Ω → ℝ} {A : Ω → Matrix m n ℝ} {B : Ω → Matrix m ι ℝ}
    {b : Ω → m → ℝ} {c : Ω → n → ℝ} {π : Ω → m → ℝ} {α μ ν : Ω → ι → ℝ}
    {F_INT : Ω → Set ((n → ℝ) × (ι → ℝ))} {yCore : ι → ℝ}
    (hw : ∀ ω : Ω, 0 ≤ w ω)
    (hDual : ∀ ω : Ω, IsCopyLPDualFeasible (A ω) (B ω) (c ω) (π ω) (α ω) (μ ω) (ν ω))
    (hSub : ∀ ω : Ω, F_INT ω ⊆ copyLPFeasibleSet (A ω) (B ω) (b ω))
    (hNe : ∀ ω : Ω, (F_INT ω).Nonempty) (y : ι → ℝ) :
    weightedRecourse w
        (fun ω z ↦ coreAffineCut (copyLPDualObj (b ω) yCore (π ω) (α ω) (ν ω)) (α ω) yCore z) y ≤
      weightedRecourse w
        (fun ω z ↦
          strengthenedAffineCut (copyLagrangianVal (F_INT ω) (fun x ↦ c ω ⬝ᵥ x) (α ω)) (α ω) z)
        y :=
  weightedRecourse_coreAffineCut_le_strengthenedAffineCut hw
    (fun ω ↦ (coreAffineCut_le_strengthenedAffineCut (hDual ω) (hSub ω) (hNe ω) yCore).1) y

/-- Exact strict-dominance characterization for scenario-weighted cuts: under `w ω ≥ 0` and
`ρ ω - α ω ⬝ᵥ yCore ≤ η ω`, the weighted strengthened cut strictly exceeds the weighted core-point
cut at `y` if and only if some positive-weight scenario has a strict Lagrangian intercept gap
`ρ ω < η ω + α ω ⬝ᵥ yCore` (independently of `y`). -/
theorem weightedRecourse_coreAffineCut_lt_strengthenedAffineCut_iff
    {w : Ω → ℝ} {ρ η : Ω → ℝ} {α : Ω → ι → ℝ} {yCore : ι → ℝ}
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hDom : ∀ ω : Ω, ρ ω - α ω ⬝ᵥ yCore ≤ η ω) (y : ι → ℝ) :
    weightedRecourse w (fun ω z ↦ coreAffineCut (ρ ω) (α ω) yCore z) y <
        weightedRecourse w (fun ω z ↦ strengthenedAffineCut (η ω) (α ω) z) y ↔
      ∃ ω : Ω, 0 < w ω ∧ ρ ω < η ω + α ω ⬝ᵥ yCore := by
  have hDiffSum :
      weightedRecourse w (fun ω z ↦ strengthenedAffineCut (η ω) (α ω) z) y -
          weightedRecourse w (fun ω z ↦ coreAffineCut (ρ ω) (α ω) yCore z) y =
        ∑ ω : Ω, w ω * ((η ω + α ω ⬝ᵥ yCore) - ρ ω) := by
    rw [weightedRecourse_apply, weightedRecourse_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← mul_sub, strengthenedAffineCut_sub_coreAffineCut]
  have hNonneg : ∀ ω : Ω, 0 ≤ w ω * ((η ω + α ω ⬝ᵥ yCore) - ρ ω) :=
    fun ω ↦ mul_nonneg (hw ω) (by linarith [hDom ω])
  rw [← sub_pos, hDiffSum]
  refine ⟨fun hPos ↦ ?_, fun ⟨ω₀, hw₀, hLt₀⟩ ↦ ?_⟩
  · by_contra hNone
    push Not at hNone
    have hZero : ∑ ω : Ω, w ω * ((η ω + α ω ⬝ᵥ yCore) - ρ ω) = 0 := by
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      rcases (hw ω).eq_or_lt with hw0 | hwPos
      · simp [← hw0]
      · have hEq : (η ω + α ω ⬝ᵥ yCore) - ρ ω = 0 :=
          le_antisymm (by linarith [hNone ω hwPos]) (by linarith [hDom ω])
        simp [hEq]
    linarith
  · have hTermPos : 0 < w ω₀ * ((η ω₀ + α ω₀ ⬝ᵥ yCore) - ρ ω₀) :=
      mul_pos hw₀ (by linarith)
    exact lt_of_lt_of_le hTermPos
      (Finset.single_le_sum (fun ω _ ↦ hNonneg ω) (Finset.mem_univ ω₀))

end ScenarioWeightedDominance

end CopyLPDualityAndMagnantiWong

/-! ### 4. Concrete `Fin 2` base-case and sharpness witnesses -/

section Witnesses

/-- Explicit `Fin 2` copy-linked LP and mixed-binary subproblem (`2 x₀ - x₁ + 2 y₀ = 3` with cost
`2 x₀`) where `(π, α, μ, ν)` is Magnanti–Wong dual optimal at interior core point
`yCore = (1/2, 1/2)` with nonzero copy-coupling `B` and slope `α`, yet the strengthened Lagrangian
cut strictly dominates the Magnanti–Wong core-point cut (`2 < 3`). -/
theorem exists_nontrivial_coreAffineCut_lt_strengthenedAffineCut :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (b c π α μ ν yHat yCore : Fin 2 → ℝ)
      (F_INT : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))),
      F_INT ⊆ copyLPFeasibleSet A B b ∧
      F_INT.Nonempty ∧
      (∀ i, yCore i ∈ Set.Ioo (0 : ℝ) 1) ∧
      IsBinaryVec yHat ∧
      IsMagnantiWongDualOptimal A B b c yHat yCore 1 π α μ ν ∧
      coreAffineCut (copyLPDualObj b yCore π α ν) α yCore yCore <
        strengthenedAffineCut (copyLagrangianVal F_INT (fun x ↦ c ⬝ᵥ x) α) α yCore := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else -1) else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 0
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 0
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 0
  let μ : Fin 2 → ℝ := 0
  let ν : Fin 2 → ℝ := 0
  let yHat : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let yCore : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let xOne : Fin 2 → ℝ := fun _ ↦ 1
  let xCore : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let F_INT : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    {p ∈ copyLPFeasibleSet A B b | p.1 ∈ intPoints (Fin 2) ∧ IsBinaryVec p.2}
  have hyCore : ∀ i : Fin 2, yCore i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by norm_num [yCore]
  have hyHat : IsBinaryVec yHat := by
    rw [isBinaryVec_iff]
    intro i; fin_cases i <;> simp [yHat, isBinary_iff]
  have hIntWitness : (xOne, yHat) ∈ F_INT := by
    refine ⟨mem_copyLPFeasibleSet_iff.mpr ⟨?_, fun _ ↦ by norm_num [xOne],
      hyHat.isUnitIntervalVec⟩, ?_, hyHat⟩
    · ext i; fin_cases i <;>
        norm_num [A, B, b, xOne, yHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [mem_intPoints_iff]
      intro _; exact ⟨1, by norm_num [xOne]⟩
  have hDual : IsCopyLPDualFeasible A B c π α μ ν := by
    rw [isCopyLPDualFeasible_iff]
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun j ↦ by fin_cases j <;> norm_num [A, c, π, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      ?_⟩
    ext i; fin_cases i <;>
      norm_num [B, π, α, μ, ν, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Function.swap]
  have hDualHat : copyLPDualObj b yHat π α ν = 1 := by
    norm_num [copyLPDualObj_apply, b, yHat, π, α, ν, dotProduct, Fin.sum_univ_two]
  have hDualCore : copyLPDualObj b yCore π α ν = 2 := by
    norm_num [copyLPDualObj_apply, b, yCore, π, α, ν, dotProduct, Fin.sum_univ_two]
  have hCorePrimal : (xCore, yCore) ∈ copyLPFeasibleSet A B b := by
    rw [mem_copyLPFeasibleSet_iff]
    refine ⟨?_, fun j ↦ by fin_cases j <;> norm_num [xCore], ?_⟩
    · ext i; fin_cases i <;>
        norm_num [A, B, b, xCore, yCore, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [isUnitIntervalVec_iff]
      intro _; norm_num [yCore]
  have hMW : IsMagnantiWongDualOptimal A B b c yHat yCore 1 π α μ ν := by
    rw [isMagnantiWongDualOptimal_iff]
    refine ⟨hDual, hDualHat, fun π' α' μ' ν' hDual' _ ↦ ?_⟩
    have hWeak := copyLPDualObj_le_dotProduct hDual' hCorePrimal
    have hc1 : c ⬝ᵥ xCore = 2 := by norm_num [c, xCore, dotProduct, Fin.sum_univ_two]
    linarith [hDualCore, hc1]
  have hEtaGe : 4 ≤ copyLagrangianVal F_INT (fun x ↦ c ⬝ᵥ x) α := by
    refine le_copyLagrangianVal ⟨(xOne, yHat), hIntWitness⟩ ?_
    rintro ⟨x, yP⟩ ⟨hLP, hxInt, hyBin⟩
    obtain ⟨hEq, hx0, _⟩ := mem_copyLPFeasibleSet_iff.mp hLP
    have hRow0 : 2 * x 0 - x 1 + 2 * yP 0 = 3 := by
      have h0 := congrFun hEq 0
      norm_num [A, B, b, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      linarith
    obtain ⟨zx, hzx⟩ := mem_intPoints_iff.mp hxInt 0
    have hyInt : ∃ zy : ℤ, (zy : ℝ) = yP 0 := by
      rcases (isBinary_iff _).mp (isBinaryVec_iff.mp hyBin 0) with h0 | h1
      · dsimp at h0; exact ⟨0, by simp [h0]⟩
      · dsimp at h1; exact ⟨1, by simp [h1]⟩
    obtain ⟨zy, hzy⟩ := hyInt
    have hSumGe3 : (3 : ℝ) ≤ (2 * (zx + zy : ℤ) : ℝ) := by
      push_cast
      linarith [hzx, hzy, hx0 1]
    have hIntGe2 : (2 : ℤ) ≤ zx + zy := by
      by_contra hLt
      push Not at hLt
      have hLe1 : zx + zy ≤ 1 := by omega
      have hCast : ((zx + zy : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hLe1
      push_cast at hCast hSumGe3
      linarith
    have hRealGe4 : (4 : ℝ) ≤ 2 * x 0 + 2 * yP 0 := by
      have hCast : (2 : ℝ) ≤ ((zx + zy : ℤ) : ℝ) := by exact_mod_cast hIntGe2
      push_cast at hCast
      linarith [hzx, hzy]
    have hObjId : c ⬝ᵥ x - α ⬝ᵥ yP = 2 * x 0 + 2 * yP 0 := by
      norm_num [c, α, dotProduct, Fin.sum_univ_two]
    linarith
  refine ⟨A, B, b, c, π, α, μ, ν, yHat, yCore, F_INT,
    fun _ hp ↦ hp.1, ⟨(xOne, yHat), hIntWitness⟩, hyCore, hyHat, hMW, ?_⟩
  rw [coreAffineCut_self, hDualCore, strengthenedAffineCut_apply]
  have hAlphaCore : α ⬝ᵥ yCore = -1 := by
    norm_num [α, yCore, dotProduct, Fin.sum_univ_two]
  linarith

/-- Explicit `Fin 2` copy-linked LP and mixed-binary subproblem (`x₀ + x₁ + y₀ = 2` with cost
`x₀ + x₁`) whose LP relaxation at `yHat = (1, 0)` admits a fractional optimal solution
`xFrac = (1/2, 1/2)` excluded from `F_INT`, yet also admits an integer optimal solution
`xInt = (1, 0)` in `F_INT`, yielding exact equality
`coreAffineCut ρ α yCore yCore = strengthenedAffineCut η α yCore`. -/
theorem exists_nontrivial_fractional_lpOpt_eq_strengthenedAffineCut :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (b c π α μ ν yHat yCore xFrac xInt : Fin 2 → ℝ)
      (F_INT : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))),
      F_INT ⊆ copyLPFeasibleSet A B b ∧
      (xFrac, yHat) ∈ copyLPFeasibleSet A B b ∧
      (xFrac, yHat) ∉ F_INT ∧
      IsMinOn (fun x ↦ c ⬝ᵥ x) {x | (x, yHat) ∈ copyLPFeasibleSet A B b} xFrac ∧
      (xInt, yHat) ∈ F_INT ∧
      IsMinOn (fun x ↦ c ⬝ᵥ x) {x | (x, yHat) ∈ copyLPFeasibleSet A B b} xInt ∧
      IsMagnantiWongDualOptimal A B b c yHat yCore 1 π α μ ν ∧
      coreAffineCut (copyLPDualObj b yCore π α ν) α yCore yCore =
        strengthenedAffineCut (copyLagrangianVal F_INT (fun x ↦ c ⬝ᵥ x) α) α yCore := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
  let μ : Fin 2 → ℝ := 0
  let ν : Fin 2 → ℝ := 0
  let yHat : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let yCore : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let xFrac : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let xInt : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let xCore : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 / 2 else 0
  let F_INT : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    {p ∈ copyLPFeasibleSet A B b | p.1 ∈ intPoints (Fin 2) ∧ IsBinaryVec p.2}
  have hyHat : IsBinaryVec yHat := by
    rw [isBinaryVec_iff]
    intro i; fin_cases i <;> simp [yHat, isBinary_iff]
  have hFracLP : (xFrac, yHat) ∈ copyLPFeasibleSet A B b := by
    rw [mem_copyLPFeasibleSet_iff]
    refine ⟨?_, fun _ ↦ by norm_num [xFrac], hyHat.isUnitIntervalVec⟩
    ext i; fin_cases i <;>
      norm_num [A, B, b, xFrac, yHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hFracNotInt : (xFrac, yHat) ∉ F_INT := by
    rintro ⟨_, hxInt, _⟩
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxInt 0
    have hzEq : (z : ℝ) = 1 / 2 := hz
    have h0 : (0 : ℤ) < 2 * z := by
      have : (0 : ℝ) < 2 * (z : ℝ) := by linarith
      exact_mod_cast this
    have h2 : 2 * z < 2 := by
      have : (2 : ℝ) * (z : ℝ) < (2 : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hIntMem : (xInt, yHat) ∈ F_INT := by
    refine ⟨mem_copyLPFeasibleSet_iff.mpr ⟨?_, fun j ↦ by fin_cases j <;> norm_num [xInt],
      hyHat.isUnitIntervalVec⟩, ?_, hyHat⟩
    · ext i; fin_cases i <;>
        norm_num [A, B, b, xInt, yHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [mem_intPoints_iff]
      intro j; fin_cases j
      · exact ⟨1, by norm_num [xInt]⟩
      · exact ⟨0, by norm_num [xInt]⟩
  have hObjOnFiber : ∀ x, (x, yHat) ∈ copyLPFeasibleSet A B b → c ⬝ᵥ x = 1 := by
    intro x hx
    obtain ⟨hEq, _, _⟩ := mem_copyLPFeasibleSet_iff.mp hx
    have h0 := congrFun hEq 0
    norm_num [A, B, b, yHat, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num [c, dotProduct, Fin.sum_univ_two]
    linarith
  have hMinFrac : IsMinOn (fun x ↦ c ⬝ᵥ x) {x | (x, yHat) ∈ copyLPFeasibleSet A B b} xFrac :=
    isMinOn_iff.mpr fun x hx ↦ by rw [hObjOnFiber xFrac hFracLP, hObjOnFiber x hx]
  have hMinInt : IsMinOn (fun x ↦ c ⬝ᵥ x) {x | (x, yHat) ∈ copyLPFeasibleSet A B b} xInt :=
    isMinOn_iff.mpr fun x hx ↦ by rw [hObjOnFiber xInt hIntMem.1, hObjOnFiber x hx]
  have hDual : IsCopyLPDualFeasible A B c π α μ ν := by
    rw [isCopyLPDualFeasible_iff]
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun j ↦ by fin_cases j <;> norm_num [A, c, π, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      ?_⟩
    ext i; fin_cases i <;>
      norm_num [B, π, α, μ, ν, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Function.swap]
  have hDualHat : copyLPDualObj b yHat π α ν = 1 := by
    norm_num [copyLPDualObj_apply, b, yHat, π, α, ν, dotProduct, Fin.sum_univ_two]
  have hDualCore : copyLPDualObj b yCore π α ν = 3 / 2 := by
    norm_num [copyLPDualObj_apply, b, yCore, π, α, ν, dotProduct, Fin.sum_univ_two]
  have hCorePrimal : (xCore, yCore) ∈ copyLPFeasibleSet A B b := by
    rw [mem_copyLPFeasibleSet_iff]
    refine ⟨?_, fun j ↦ by fin_cases j <;> norm_num [xCore], ?_⟩
    · ext i; fin_cases i <;>
        norm_num [A, B, b, xCore, yCore, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [isUnitIntervalVec_iff]
      intro _; norm_num [yCore]
  have hMW : IsMagnantiWongDualOptimal A B b c yHat yCore 1 π α μ ν := by
    rw [isMagnantiWongDualOptimal_iff]
    refine ⟨hDual, hDualHat, fun π' α' μ' ν' hDual' _ ↦ ?_⟩
    have hWeak := copyLPDualObj_le_dotProduct hDual' hCorePrimal
    have hcCore : c ⬝ᵥ xCore = 3 / 2 := by
      norm_num [c, xCore, dotProduct, Fin.sum_univ_two]
    linarith [hDualCore, hcCore]
  have hEtaEq : copyLagrangianVal F_INT (fun x ↦ c ⬝ᵥ x) α = 2 := by
    have hConst : ∀ p ∈ F_INT, c ⬝ᵥ p.1 - α ⬝ᵥ p.2 = 2 := by
      rintro ⟨x, yP⟩ ⟨hLP, _, _⟩
      obtain ⟨hEq, _, _⟩ := mem_copyLPFeasibleSet_iff.mp hLP
      have h0 := congrFun hEq 0
      norm_num [A, B, b, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      norm_num [c, α, dotProduct, Fin.sum_univ_two]
      linarith
    refine le_antisymm ?_ (le_copyLagrangianVal ⟨(xInt, yHat), hIntMem⟩ fun p hp ↦ (hConst p hp).ge)
    have hBdd : BddBelow ((fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ c ⬝ᵥ p.1 - α ⬝ᵥ p.2) '' F_INT) :=
      ⟨2, by rintro _ ⟨p, hp, rfl⟩; exact (hConst p hp).ge⟩
    exact (copyLagrangianVal_le hBdd hIntMem).trans_eq (hConst (xInt, yHat) hIntMem)
  refine ⟨A, B, b, c, π, α, μ, ν, yHat, yCore, xFrac, xInt, F_INT,
    fun _ hp ↦ hp.1, hFracLP, hFracNotInt, hMinFrac, hIntMem, hMinInt, hMW, ?_⟩
  rw [coreAffineCut_self, hDualCore, strengthenedAffineCut_apply, hEtaEq]
  norm_num [α, yCore, dotProduct, Fin.sum_univ_two]

end Witnesses

end Optimization
