module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import PaperLib.Analysis.MvPolynomial.FischerInner.Basic
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Multi-Index Partial Derivatives, Constant-Coefficient Operators, and Taylor Expansion

This module builds the analytic partial-differential calculus of multivariate polynomials on
Euclidean space `EuclideanSpace ℝ σ` (`[Fintype σ]`):

1. **Multi-index sets and symmetric partial derivatives on open sets**:
   `MvPolynomial.multiIndexDegEqFinset`, `MvPolynomial.multiIndexDegLEFinset`, and the multi-index
   partial derivative `MvPolynomial.partialDerivFun α f x` along the canonical coordinate basis,
   with order independence on open sets (`ContDiffOn`), linearity, and composition laws.
2. **Constant-coefficient differential operators `P(∂)` on smooth maps**:
   `MvPolynomial.diffFunOp P f x = ∑ α ∈ P.support, P.coeff α • partialDerivFun α f x`,
   satisfying unconditional polynomial linearity, multiplicativity
   `diffFunOp (P * Q) f = diffFunOp P (diffFunOp Q f)` on open sets, identification of
   `normSq ^ k` with `InnerProductSpace.iteratedLaplacian k`, agreement with algebraic
   `MvPolynomial.diffOp` on polynomial evaluations, and coordinate-commutation
   (`MvPolynomial.diffFunOp_coord_smul_of_isOpen`).
3. **Multivariate Taylor expansion**:
   `MvPolynomial.iteratedFDeriv_const_eq_sum_partialDerivFun`,
   `MvPolynomial.inv_factorial_smul_iteratedFDeriv_const_eq_sum`,
   `MvPolynomial.eq_sum_partialDerivFun_add_integral_iteratedFDeriv`, and
   `MvPolynomial.norm_sub_sum_partialDerivFun_le`.

## Main declarations

* `MvPolynomial.multiIndexDegEqFinset`, `MvPolynomial.multiIndexDegLEFinset`,
  `MvPolynomial.exists_add_single_of_mem_multiIndexDegEqFinset`
* `MvPolynomial.partialDerivFun`, `MvPolynomial.partialDerivFun_add_of_isOpen`,
  `MvPolynomial.partialDerivFun_smul_of_isOpen`, `MvPolynomial.partialDerivFun_add_of_isOpen'`
* `MvPolynomial.diffFunOp`, `MvPolynomial.diffFunOp_mul_of_isOpen`,
  `MvPolynomial.diffFunOp_normSq_of_isOpen`, `MvPolynomial.diffFunOp_normSq_pow_of_isOpen`,
  `MvPolynomial.diffFunOp_eval_eq`, `MvPolynomial.diffFunOp_eval_zero_eq_fischerBilin`,
  `MvPolynomial.diffFunOp_coord_smul_of_isOpen`
* `MvPolynomial.iteratedFDeriv_const_eq_sum_partialDerivFun`,
  `MvPolynomial.inv_factorial_smul_iteratedFDeriv_const_eq_sum`,
  `MvPolynomial.eq_sum_partialDerivFun_add_integral_iteratedFDeriv`,
  `MvPolynomial.norm_sub_sum_partialDerivFun_le`

## References

* Wen Qi Zhang, *Revisiting Positive Exponent power weighted Stein-Weiss inequalities in $L^1$*,
  arXiv:2610.11048 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace TauCeti
open scoped ContDiff Laplacian Topology

namespace MvPolynomial

/-! ### Section 1: Multi-index finsets and partial derivatives on open sets -/

section MultiIndexFinset

variable (σ : Type*) [Fintype σ]

/-- Finset of all multi-indices `α : σ →₀ ℕ` of exact total weight `k`. -/
@[expose] noncomputable def multiIndexDegEqFinset (k : ℕ) : Finset (σ →₀ ℕ) :=
  let _ := Classical.decEq σ
  Finset.univ.finsuppAntidiag k

/-- Finset of all multi-indices `α : σ →₀ ℕ` of total weight at most `m`. -/
@[expose] noncomputable def multiIndexDegLEFinset (m : ℕ) : Finset (σ →₀ ℕ) :=
  let _ := Classical.decEq σ
  (Finset.range (m + 1)).biUnion (multiIndexDegEqFinset σ)

variable {σ}

/-- Definitional expansion of `multiIndexDegEqFinset`. -/
theorem multiIndexDegEqFinset_def [DecidableEq σ] (k : ℕ) :
    multiIndexDegEqFinset σ k = Finset.univ.finsuppAntidiag k := by
  unfold multiIndexDegEqFinset
  convert rfl

/-- Definitional expansion of `multiIndexDegLEFinset`. -/
theorem multiIndexDegLEFinset_def [DecidableEq σ] (m : ℕ) :
    multiIndexDegLEFinset σ m = (Finset.range (m + 1)).biUnion (multiIndexDegEqFinset σ) := by
  unfold multiIndexDegLEFinset
  convert rfl

/-- Membership in `multiIndexDegEqFinset σ k` is exact coordinate sum `k`. -/
@[simp, grind =]
theorem mem_multiIndexDegEqFinset {k : ℕ} {α : σ →₀ ℕ} :
    α ∈ multiIndexDegEqFinset σ k ↔ ∑ i, α i = k := by
  classical
  rw [multiIndexDegEqFinset_def, Finset.mem_finsuppAntidiag, and_iff_left (Finset.subset_univ _)]

/-- Membership in `multiIndexDegEqFinset σ k` in terms of `Finsupp.sum`. -/
theorem mem_multiIndexDegEqFinset_sum {k : ℕ} {α : σ →₀ ℕ} :
    α ∈ multiIndexDegEqFinset σ k ↔ α.sum (fun _ m ↦ m) = k := by
  rw [mem_multiIndexDegEqFinset, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

/-- Membership in `multiIndexDegLEFinset σ m` is coordinate sum at most `m`. -/
@[simp, grind =]
theorem mem_multiIndexDegLEFinset {m : ℕ} {α : σ →₀ ℕ} :
    α ∈ multiIndexDegLEFinset σ m ↔ ∑ i, α i ≤ m := by
  classical
  simp only [multiIndexDegLEFinset_def, Finset.mem_biUnion, Finset.mem_range,
    mem_multiIndexDegEqFinset]
  exact ⟨fun ⟨k, hk, hα⟩ ↦ hα ▸ Nat.lt_succ_iff.mp hk,
    fun hα ↦ ⟨∑ i, α i, Nat.lt_succ_of_le hα, rfl⟩⟩

/-- Membership in `multiIndexDegLEFinset σ m` in terms of `Finsupp.sum`. -/
theorem mem_multiIndexDegLEFinset_sum {m : ℕ} {α : σ →₀ ℕ} :
    α ∈ multiIndexDegLEFinset σ m ↔ α.sum (fun _ r ↦ r) ≤ m := by
  rw [mem_multiIndexDegLEFinset, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

/-- Multi-index degree sets for distinct degrees are disjoint. -/
theorem disjoint_multiIndexDegEqFinset {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (multiIndexDegEqFinset σ j) (multiIndexDegEqFinset σ k) :=
  Finset.disjoint_left.mpr fun _ hj hk ↦ hjk <|
    (mem_multiIndexDegEqFinset.mp hj).symm.trans (mem_multiIndexDegEqFinset.mp hk)

/-- Any multi-index of positive total weight `d + 1` splits off one standard unit vector. -/
theorem exists_add_single_of_mem_multiIndexDegEqFinset {d : ℕ} {α : σ →₀ ℕ}
    (hα : α ∈ multiIndexDegEqFinset σ (d + 1)) :
    ∃ i : σ, ∃ α' ∈ multiIndexDegEqFinset σ d, α' + Finsupp.single i 1 = α := by
  classical
  have hsum := mem_multiIndexDegEqFinset.mp hα
  obtain ⟨i, hi⟩ : ∃ i : σ, α i ≠ 0 := by
    by_contra! h
    have h0 : ∑ j, α j = 0 := Finset.sum_eq_zero fun j _ ↦ h j
    omega
  have hadd : (α - Finsupp.single i 1) + Finsupp.single i 1 = α := by
    ext j
    simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hj
    · subst hj; omega
    · omega
  refine ⟨i, α - Finsupp.single i 1, mem_multiIndexDegEqFinset.mpr ?_, hadd⟩
  have h2 := congrArg (fun γ : σ →₀ ℕ ↦ ∑ j, γ j) hadd
  simp only [add_apply, Finset.sum_add_distrib] at h2
  have hs1 : ∑ j : σ, Finsupp.single i 1 j = 1 := by
    simp [Finsupp.single_apply]
  rw [hs1, hsum] at h2
  omega

end MultiIndexFinset

section PartialDerivFun

private noncomputable def coordVec (σ : Type*) (i : σ) : EuclideanSpace ℝ σ :=
  @EuclideanSpace.single σ ℝ _ (Classical.decEq σ) i 1

private theorem coordVec_eq_single {σ : Type*} [DecidableEq σ] (i : σ) :
    coordVec σ i = EuclideanSpace.single i (1 : ℝ) := by
  unfold coordVec
  convert rfl

private theorem eq_sum_coord_smul_single {σ : Type*} [Fintype σ] [DecidableEq σ]
    (y : EuclideanSpace ℝ σ) :
    y = ∑ i : σ, y i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private noncomputable def basisDirList (σ : Type*) [Fintype σ] (α : σ →₀ ℕ) :
    List (EuclideanSpace ℝ σ) :=
  let _ := Classical.decEq σ
  Finset.univ.toList.flatMap fun i ↦ List.replicate (α i) (coordVec σ i)

private lemma count_flatMap_replicate {σ : Type*} [DecidableEq (EuclideanSpace ℝ σ)]
    (l : List σ) (f : σ → ℕ) (v : EuclideanSpace ℝ σ) :
    (l.flatMap fun i ↦ List.replicate (f i) (coordVec σ i)).count v =
      (l.map fun i ↦ if coordVec σ i = v then f i else 0).sum := by
  induction l with
  | nil => simp
  | cons i ls ih =>
    rw [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
    congr 1
    by_cases h : coordVec σ i = v <;> simp [h, List.count_replicate]

private lemma basisDirList_zero (σ : Type*) [Fintype σ] :
    basisDirList σ 0 = [] := by
  rw [basisDirList]
  refine List.flatMap_eq_nil_iff.mpr fun i _ ↦ by simp

private lemma basisDirList_length (σ : Type*) [Fintype σ] (α : σ →₀ ℕ) :
    (basisDirList σ α).length = ∑ i, α i := by
  classical
  rw [basisDirList, List.length_flatMap]
  simp

private lemma basisDirList_single_perm (σ : Type*) [Fintype σ] (i : σ) :
    (basisDirList σ (Finsupp.single i 1)).Perm [coordVec σ i] := by
  classical
  refine List.perm_iff_count.mpr fun v ↦ ?_
  rw [basisDirList, count_flatMap_replicate]
  have hsum : (Finset.univ.toList.map fun j ↦
      if coordVec σ j = v then Finsupp.single i 1 j else 0).sum =
      ∑ j : σ, if coordVec σ j = v then Finsupp.single i 1 j else 0 := by
    simp
  rw [hsum, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim), Finsupp.single_eq_same, List.count_singleton]
  by_cases hv : coordVec σ i = v
  · simp [hv]
  · simp [hv]

private lemma basisDirList_add_perm (σ : Type*) [Fintype σ] (α β : σ →₀ ℕ) :
    (basisDirList σ (α + β)).Perm (basisDirList σ α ++ basisDirList σ β) := by
  classical
  refine List.perm_iff_count.mpr fun v ↦ ?_
  rw [List.count_append, basisDirList, basisDirList, basisDirList,
    count_flatMap_replicate, count_flatMap_replicate, count_flatMap_replicate]
  induction (Finset.univ : Finset σ).toList with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, add_apply] at ih ⊢
    by_cases h : coordVec σ j = v
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

private lemma iteratedFDerivAlong_cons_cons_apply_of_isOpen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} (hs : IsOpen s) {n : ℕ∞ω} (hf : ContDiffOn ℝ n f s)
    (v w : E) (vs : List E) (hvs : ((v :: w :: vs).length : ℕ∞ω) ≤ n)
    {x : E} (hx : x ∈ s) :
    TauCeti.iteratedFDerivAlong ℝ (v :: w :: vs) f x =
      fderiv ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f)) x v w := by
  have hlen : (2 : ℕ∞ω) + vs.length ≤ n := by
    rw [List.length_cons, List.length_cons] at hvs
    have hcast : (2 : ℕ∞ω) + vs.length = ((vs.length + 1 + 1 : ℕ) : ℕ∞ω) := by
      push_cast; ring
    exact hcast ▸ hvs
  have h2At : ContDiffAt ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs f) x :=
    (hf.iteratedFDerivAlong hs vs hlen).contDiffAt (hs.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f)) x :=
    (h2At.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
    fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private lemma iteratedFDerivAlong_perm_eq_of_isOpen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {vs ws : List E} (h : vs.Perm ws) {f : E → F} {s : Set E} (hs : IsOpen s)
    {n : ℕ∞ω} (hf : ContDiffOn ℝ n f s) (hvs : (vs.length : ℕ∞ω) ≤ n)
    {x : E} (hx : x ∈ s) :
    TauCeti.iteratedFDerivAlong ℝ vs f x = TauCeti.iteratedFDerivAlong ℝ ws f x := by
  induction h generalizing x with
  | nil => rfl
  | cons v h' ih =>
    have hlen : ((List.length _ : ℕ) : ℕ∞ω) ≤ n :=
      le_trans (by exact_mod_cast Nat.le_succ _) hvs
    have hev : _ =ᶠ[𝓝 x] _ :=
      Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ ih hlen hy
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      EventuallyEq.fderiv_eq hev]
  | swap v w l =>
    rw [iteratedFDerivAlong_cons_cons_apply_of_isOpen hs hf w v l hvs hx,
      iteratedFDerivAlong_cons_cons_apply_of_isOpen hs hf v w l (by simpa using hvs) hx]
    have hlen : (2 : ℕ∞ω) + l.length ≤ n := by
      rw [List.length_cons, List.length_cons] at hvs
      have hcast : (2 : ℕ∞ω) + l.length = ((l.length + 1 + 1 : ℕ) : ℕ∞ω) := by
        push_cast; ring
      exact hcast ▸ hvs
    have h2At : ContDiffAt ℝ 2 (TauCeti.iteratedFDerivAlong ℝ l f) x :=
      (hf.iteratedFDerivAlong hs l hlen).contDiffAt (hs.mem_nhds hx)
    exact (h2At.isSymmSndFDerivAt (by simp)) w v
  | trans h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hvs hx).trans (ih₂ (h₁₂.length_eq ▸ hvs) hx)

variable {σ : Type*} [Fintype σ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multi-index partial derivative `∂^α f(x)` of `f : EuclideanSpace ℝ σ → F` along the
canonical coordinate basis vectors, computed via `TauCeti.iteratedFDerivAlong`. -/
noncomputable def partialDerivFun (α : σ →₀ ℕ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) : F :=
  TauCeti.iteratedFDerivAlong ℝ (basisDirList σ α) f x

private lemma partialDerivFun_def (α : σ →₀ ℕ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    partialDerivFun α f x = TauCeti.iteratedFDerivAlong ℝ (basisDirList σ α) f x := rfl

private lemma partialDerivFun_eq (α : σ →₀ ℕ) (f : EuclideanSpace ℝ σ → F) :
    partialDerivFun α f = TauCeti.iteratedFDerivAlong ℝ (basisDirList σ α) f := rfl

/-- The zeroth multi-index partial derivative is evaluation. -/
@[simp, grind =]
theorem partialDerivFun_zero (f : EuclideanSpace ℝ σ → F) (x : EuclideanSpace ℝ σ) :
    partialDerivFun (0 : σ →₀ ℕ) f x = f x := by
  rw [partialDerivFun_def, basisDirList_zero, TauCeti.iteratedFDerivAlong_nil]

/-- Multi-index partial differentiation of the zero function vanishes. -/
@[simp, grind =]
theorem partialDerivFun_zero_fun (α : σ →₀ ℕ) (x : EuclideanSpace ℝ σ) :
    partialDerivFun α (0 : EuclideanSpace ℝ σ → F) x = 0 := by
  rw [partialDerivFun_def, TauCeti.iteratedFDerivAlong_zero, Pi.zero_apply]

/-- Multi-index partial differentiation commutes globally with negation. -/
@[simp, grind =]
theorem partialDerivFun_neg (α : σ →₀ ℕ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    partialDerivFun α (-f) x = -partialDerivFun α f x := by
  rw [partialDerivFun_def, partialDerivFun_def, TauCeti.iteratedFDerivAlong_neg, Pi.neg_apply]

/-- A single coordinate multi-index partial derivative equals the directional Fréchet derivative
in the standard unit basis vector `EuclideanSpace.single i 1`. -/
@[simp, grind =]
theorem partialDerivFun_single [DecidableEq σ] (i : σ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    partialDerivFun (Finsupp.single i 1) f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have hsingle : TauCeti.iteratedFDerivAlong ℝ [coordVec σ i] f x =
      fderiv ℝ f x (coordVec σ i) := by
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
  have hperm := basisDirList_single_perm σ i
  rw [partialDerivFun_def, List.perm_singleton.mp hperm, hsingle, coordVec_eq_single]

/-- Multi-index partial differentiation is local near `x`. -/
theorem _root_.Filter.EventuallyEq.partialDerivFun {f g : EuclideanSpace ℝ σ → F}
    {x : EuclideanSpace ℝ σ} (h : f =ᶠ[𝓝 x] g) (α : σ →₀ ℕ) :
    partialDerivFun α f =ᶠ[𝓝 x] partialDerivFun α g := by
  simpa only [partialDerivFun_eq] using h.iteratedFDerivAlong (𝕜 := ℝ) (basisDirList σ α)

/-- Multi-index partial differentiation lowers `ContDiffOn` regularity on open sets by `|α|`. -/
theorem _root_.ContDiffOn.partialDerivFun {n m : ℕ∞ω} {f : EuclideanSpace ℝ σ → F}
    {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (α : σ →₀ ℕ)
    (hdeg : m + ((∑ i, α i : ℕ) : ℕ∞ω) ≤ n) :
    ContDiffOn ℝ m (partialDerivFun α f) s := by
  have hlen : m + (basisDirList σ α).length ≤ n := by rwa [basisDirList_length]
  simpa only [partialDerivFun_eq] using hf.iteratedFDerivAlong hs (basisDirList σ α) hlen

/-- Multi-index partial differentiation preserves agreement on open sets. -/
theorem partialDerivFun_congr_of_isOpen {f g : EuclideanSpace ℝ σ → F}
    {s : Set (EuclideanSpace ℝ σ)} (hs : IsOpen s) (hfg : ∀ y ∈ s, f y = g y)
    (α : σ →₀ ℕ) {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    partialDerivFun α f x = partialDerivFun α g x := by
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hfg
  exact (hev.partialDerivFun α).eq_of_nhds

/-- Multi-index partial differentiation is additive in the function argument on open sets:
`∂^α (f + g) = ∂^α f + ∂^α g`. -/
theorem partialDerivFun_add_of_isOpen {n : ℕ∞ω} {f g : EuclideanSpace ℝ σ → F}
    {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    (hs : IsOpen s) (α : σ →₀ ℕ) (hdeg : ((∑ i, α i : ℕ) : ℕ∞ω) ≤ n)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    partialDerivFun α (f + g) x = partialDerivFun α f x + partialDerivFun α g x := by
  have hlen : ((basisDirList σ α).length : ℕ∞ω) ≤ n := by rwa [basisDirList_length]
  simpa only [partialDerivFun_def] using
    TauCeti.iteratedFDerivAlong_add_apply_of_isOpen hf hg hs (basisDirList σ α) hlen hx

/-- Multi-index partial differentiation commutes with subtraction on open sets. -/
theorem partialDerivFun_sub_of_isOpen {n : ℕ∞ω} {f g : EuclideanSpace ℝ σ → F}
    {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    (hs : IsOpen s) (α : σ →₀ ℕ) (hdeg : ((∑ i, α i : ℕ) : ℕ∞ω) ≤ n)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    partialDerivFun α (f - g) x = partialDerivFun α f x - partialDerivFun α g x := by
  have hng : ContDiffOn ℝ n (-g) s := hg.neg
  rw [sub_eq_add_neg, partialDerivFun_add_of_isOpen hf hng hs α hdeg hx, partialDerivFun_neg,
    ← sub_eq_add_neg]

/-- Multi-index partial differentiation commutes with real scalar multiplication on open sets. -/
theorem partialDerivFun_smul_of_isOpen {n : ℕ∞ω} {f : EuclideanSpace ℝ σ → F}
    {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (c : ℝ)
    (α : σ →₀ ℕ) (hdeg : ((∑ i, α i : ℕ) : ℕ∞ω) ≤ n) {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    partialDerivFun α (c • f) x = c • partialDerivFun α f x := by
  have hlen : ((basisDirList σ α).length : ℕ∞ω) ≤ n := by rwa [basisDirList_length]
  suffices h : ∀ (vs : List (EuclideanSpace ℝ σ)), (vs.length : ℕ∞ω) ≤ n →
      ∀ x ∈ s, TauCeti.iteratedFDerivAlong ℝ vs (c • f) x =
        c • TauCeti.iteratedFDerivAlong ℝ vs f x from
    h (basisDirList σ α) hlen x hx
  intro vs hvs
  induction vs with
  | nil => intro y _; simp
  | cons v vs ih =>
    intro y hy
    have hlt : (vs.length : ℕ∞ω) < n :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hvs
    have hev : TauCeti.iteratedFDerivAlong ℝ vs (c • f) =ᶠ[𝓝 y]
        c • TauCeti.iteratedFDerivAlong ℝ vs f :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds hy) fun z hz ↦ ih hlt.le z hz
    have hdiff : DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) y :=
      (hf.differentiableOn_iteratedFDerivAlong hs vs hlt).differentiableAt (hs.mem_nhds hy)
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      hev.fderiv_eq, fderiv_const_smul hdiff]
    rfl

/-- Multi-index partial differentiation distributes over finite sums on open sets. -/
theorem partialDerivFun_sum_of_isOpen {ι : Type*} {u : Finset ι} {n : ℕ∞ω}
    {g : ι → EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)}
    (hg : ∀ i ∈ u, ContDiffOn ℝ n (g i) s) (hs : IsOpen s) (α : σ →₀ ℕ)
    (hdeg : ((∑ i, α i : ℕ) : ℕ∞ω) ≤ n) {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    partialDerivFun α (fun y ↦ ∑ i ∈ u, g i y) x = ∑ i ∈ u, partialDerivFun α (g i) x := by
  classical
  induction u using Finset.induction_on with
  | empty => exact partialDerivFun_zero_fun α x
  | insert j u hj ih =>
    have hg_j : ContDiffOn ℝ n (g j) s := hg j (Finset.mem_insert_self j u)
    have hg_sum : ContDiffOn ℝ n (fun y ↦ ∑ i ∈ u, g i y) s :=
      ContDiffOn.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert j u, g i y) = g j + fun y ↦ ∑ i ∈ u, g i y := by
      ext y; exact Finset.sum_insert hj
    rw [hfun, partialDerivFun_add_of_isOpen hg_j hg_sum hs α hdeg hx, Finset.sum_insert hj,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Composition law for multi-index partial derivatives on open sets:
`∂^{α + β} f = ∂^α (∂^β f)`. -/
theorem partialDerivFun_add_of_isOpen' {n : ℕ∞ω} {f : EuclideanSpace ℝ σ → F}
    {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (α β : σ →₀ ℕ)
    (hdeg : ((∑ i, α i + ∑ i, β i : ℕ) : ℕ∞ω) ≤ n) {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    partialDerivFun (α + β) f x = partialDerivFun α (partialDerivFun β f) x := by
  have hlen : ((basisDirList σ (α + β)).length : ℕ∞ω) ≤ n := by
    rw [basisDirList_length]
    simpa [add_apply, Finset.sum_add_distrib] using hdeg
  rw [partialDerivFun_def, iteratedFDerivAlong_perm_eq_of_isOpen (basisDirList_add_perm σ α β)
    hs hf hlen hx, TauCeti.iteratedFDerivAlong_append]
  rfl

/-- Stepping a multi-index partial derivative by one coordinate on the outside:
`∂^{α + e_i} f(x) = fderiv ℝ (∂^α f) x (e_i)`. -/
theorem partialDerivFun_add_single_of_isOpen [DecidableEq σ] {n : ℕ∞ω}
    {f : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (α : σ →₀ ℕ) (i : σ) (hdeg : ((∑ j, α j + 1 : ℕ) : ℕ∞ω) ≤ n)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    partialDerivFun (α + Finsupp.single i 1) f x =
      fderiv ℝ (partialDerivFun α f) x (EuclideanSpace.single i 1) := by
  have hdeg' : ((∑ j, (Finsupp.single i 1) j + ∑ j, α j : ℕ) : ℕ∞ω) ≤ n := by
    simpa [Finset.sum_eq_single i, add_comm] using hdeg
  rw [add_comm, partialDerivFun_add_of_isOpen' hf hs (Finsupp.single i 1) α hdeg' hx,
    partialDerivFun_single]

end PartialDerivFun

/-! ### Section 2: Polynomial differential operators -/

section DiffFunOp

variable {σ : Type*} [Fintype σ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Constant-coefficient polynomial differential operator `P(∂)` acting on maps
`f : EuclideanSpace ℝ σ → F`: `diffFunOp P f x = ∑ α ∈ P.support, P.coeff α • ∂^α f(x)`. -/
@[expose] noncomputable def diffFunOp (P : MvPolynomial σ ℝ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) : F :=
  ∑ α ∈ P.support, P.coeff α • partialDerivFun α f x

/-- Definitional expansion of `diffFunOp` as a finite sum over `P.support`. -/
theorem diffFunOp_def (P : MvPolynomial σ ℝ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    diffFunOp P f x = ∑ α ∈ P.support, P.coeff α • partialDerivFun α f x := rfl

private lemma sum_coeff_smul_partialDerivFun_eq_of_subset {s : Finset (σ →₀ ℕ)}
    (P : MvPolynomial σ ℝ) (hs : P.support ⊆ s) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    diffFunOp P f x = ∑ α ∈ s, P.coeff α • partialDerivFun α f x := by
  rw [diffFunOp_def]
  exact Finset.sum_subset hs fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_smul]

private lemma sum_le_totalDegree_of_mem_support {P : MvPolynomial σ ℝ} {α : σ →₀ ℕ}
    (hα : α ∈ P.support) : ∑ i, α i ≤ P.totalDegree := by
  rw [← Finsupp.sum_fintype α (fun _ m ↦ m) (fun _ ↦ rfl)]
  exact le_totalDegree hα

/-- `diffFunOp 0` is identically zero. -/
@[simp, grind =]
theorem diffFunOp_zero (f : EuclideanSpace ℝ σ → F) (x : EuclideanSpace ℝ σ) :
    diffFunOp (0 : MvPolynomial σ ℝ) f x = 0 := by
  simp [diffFunOp_def]

/-- `diffFunOp P` sends the zero function to `0`. -/
@[simp, grind =]
theorem diffFunOp_zero_fun (P : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    diffFunOp P (0 : EuclideanSpace ℝ σ → F) x = 0 := by
  simp [diffFunOp_def]

/-- `diffFunOp P` commutes globally with function negation. -/
@[simp, grind =]
theorem diffFunOp_neg_fun (P : MvPolynomial σ ℝ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    diffFunOp P (-f) x = -diffFunOp P f x := by
  simp [diffFunOp_def, Finset.sum_neg_distrib]

/-- `diffFunOp 1` is evaluation. -/
@[simp, grind =]
theorem diffFunOp_one (f : EuclideanSpace ℝ σ → F) (x : EuclideanSpace ℝ σ) :
    diffFunOp (1 : MvPolynomial σ ℝ) f x = f x := by
  classical
  rw [← C_1, show (C (1 : ℝ) : MvPolynomial σ ℝ) = monomial 0 1 from rfl,
    sum_coeff_smul_partialDerivFun_eq_of_subset _ support_monomial_subset]
  simp

/-- `diffFunOp (C a)` scales `f x` by `a`. -/
@[simp, grind =]
theorem diffFunOp_C (a : ℝ) (f : EuclideanSpace ℝ σ → F) (x : EuclideanSpace ℝ σ) :
    diffFunOp (C a : MvPolynomial σ ℝ) f x = a • f x := by
  classical
  rw [show (C a : MvPolynomial σ ℝ) = monomial 0 a from rfl,
    sum_coeff_smul_partialDerivFun_eq_of_subset _ support_monomial_subset]
  simp

/-- `diffFunOp (monomial α a)` is `a • partialDerivFun α f x`. -/
@[simp, grind =]
theorem diffFunOp_monomial (α : σ →₀ ℕ) (a : ℝ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    diffFunOp (monomial α a) f x = a • partialDerivFun α f x := by
  classical
  rw [sum_coeff_smul_partialDerivFun_eq_of_subset _ support_monomial_subset]
  simp

/-- `diffFunOp (X i)` is the directional derivative along `EuclideanSpace.single i 1`. -/
@[simp, grind =]
theorem diffFunOp_X [DecidableEq σ] (i : σ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    diffFunOp (X i : MvPolynomial σ ℝ) f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [show (X i : MvPolynomial σ ℝ) = monomial (Finsupp.single i 1) 1 from rfl,
    diffFunOp_monomial, one_smul, partialDerivFun_single]

/-- `diffFunOp` is unconditionally additive in the polynomial argument. -/
theorem diffFunOp_add (P Q : MvPolynomial σ ℝ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    diffFunOp (P + Q) f x = diffFunOp P f x + diffFunOp Q f x := by
  classical
  rw [sum_coeff_smul_partialDerivFun_eq_of_subset (P + Q) support_add f x,
    sum_coeff_smul_partialDerivFun_eq_of_subset P Finset.subset_union_left f x,
    sum_coeff_smul_partialDerivFun_eq_of_subset Q Finset.subset_union_right f x,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, add_apply, add_smul]

/-- `diffFunOp` preserves real scalar multiplication in the polynomial argument. -/
theorem diffFunOp_smul (c : ℝ) (P : MvPolynomial σ ℝ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    diffFunOp (c • P) f x = c • diffFunOp P f x := by
  classical
  rw [sum_coeff_smul_partialDerivFun_eq_of_subset (c • P) support_smul f x,
    diffFunOp_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, smul_smul]

/-- `diffFunOp` preserves negation in the polynomial argument. -/
@[simp, grind =]
theorem diffFunOp_neg (P : MvPolynomial σ ℝ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    diffFunOp (-P) f x = -diffFunOp P f x := by
  rw [← neg_one_smul ℝ P, diffFunOp_smul, neg_one_smul]

/-- `diffFunOp` preserves subtraction in the polynomial argument. -/
theorem diffFunOp_sub (P Q : MvPolynomial σ ℝ) (f : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    diffFunOp (P - Q) f x = diffFunOp P f x - diffFunOp Q f x := by
  rw [sub_eq_add_neg, diffFunOp_add, diffFunOp_neg, ← sub_eq_add_neg]

/-- `diffFunOp` distributes over finite sums of polynomials. -/
theorem diffFunOp_sum {ι : Type*} (u : Finset ι) (P : ι → MvPolynomial σ ℝ)
    (f : EuclideanSpace ℝ σ → F) (x : EuclideanSpace ℝ σ) :
    diffFunOp (∑ i ∈ u, P i) f x = ∑ i ∈ u, diffFunOp (P i) f x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih => rw [Finset.sum_insert hi, diffFunOp_add, ih, Finset.sum_insert hi]

/-- Agreement on an open set `s` implies equality of `diffFunOp P`. -/
theorem diffFunOp_congr_of_isOpen (P : MvPolynomial σ ℝ) {f g : EuclideanSpace ℝ σ → F}
    {s : Set (EuclideanSpace ℝ σ)} (hs : IsOpen s) (hfg : ∀ y ∈ s, f y = g y)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    diffFunOp P f x = diffFunOp P g x := by
  rw [diffFunOp_def, diffFunOp_def]
  exact Finset.sum_congr rfl fun α _ ↦
    congrArg (P.coeff α • ·) (partialDerivFun_congr_of_isOpen hs hfg α hx)

/-- `diffFunOp P` lowers `ContDiffOn` regularity on open sets by `P.totalDegree`. -/
theorem _root_.ContDiffOn.diffFunOp {n m : ℕ∞ω} (P : MvPolynomial σ ℝ)
    {f : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (hdeg : m + (P.totalDegree : ℕ∞ω) ≤ n) :
    ContDiffOn ℝ m (diffFunOp P f) s := by
  have hfun : MvPolynomial.diffFunOp P f =
      fun x ↦ ∑ α ∈ P.support, P.coeff α • partialDerivFun α f x := rfl
  rw [hfun]
  refine ContDiffOn.sum fun α hα ↦ ?_
  have hαle : ((∑ i, α i : ℕ) : ℕ∞ω) ≤ P.totalDegree :=
    by exact_mod_cast sum_le_totalDegree_of_mem_support hα
  exact (hf.partialDerivFun hs α (le_trans (add_le_add_right hαle m) hdeg)).const_smul _

/-- Multiplicativity of `diffFunOp`: on an open set `s` where `f` is `C^{deg P + deg Q}`,
`diffFunOp (P * Q) f x = diffFunOp P (diffFunOp Q f) x`. -/
theorem diffFunOp_mul_of_isOpen {n : ℕ∞ω} (P Q : MvPolynomial σ ℝ)
    {f : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (hdeg : ((P.totalDegree + Q.totalDegree : ℕ) : ℕ∞ω) ≤ n)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    diffFunOp (P * Q) f x = diffFunOp P (diffFunOp Q f) x := by
  have hPQ : P * Q = ∑ α ∈ P.support, ∑ β ∈ Q.support,
      monomial (α + β) (P.coeff α * Q.coeff β) := by
    conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ monomial_mul_monomial
  rw [hPQ, diffFunOp_sum]
  simp_rw [diffFunOp_sum, diffFunOp_monomial]
  have hQf : diffFunOp Q f = fun y ↦ ∑ β ∈ Q.support, Q.coeff β • partialDerivFun β f y := rfl
  rw [diffFunOp_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαle := sum_le_totalDegree_of_mem_support hα
  have hdegα : ((∑ i, α i : ℕ) : ℕ∞ω) ≤ (P.totalDegree : ℕ∞ω) := by exact_mod_cast hαle
  have hterm : ∀ β ∈ Q.support,
      ContDiffOn ℝ (P.totalDegree : ℕ∞ω) (fun y ↦ Q.coeff β • partialDerivFun β f y) s := by
    intro β hβ
    have hsub : (P.totalDegree : ℕ∞ω) + ((∑ i, β i : ℕ) : ℕ∞ω) ≤ n := by
      refine le_trans ?_ hdeg
      exact_mod_cast Nat.add_le_add_left (sum_le_totalDegree_of_mem_support hβ) P.totalDegree
    exact (hf.partialDerivFun hs β hsub).const_smul _
  rw [hQf, partialDerivFun_sum_of_isOpen hterm hs α hdegα hx, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβle := sum_le_totalDegree_of_mem_support hβ
  have hdeg_add : ((∑ i, α i + ∑ i, β i : ℕ) : ℕ∞ω) ≤ n :=
    le_trans (by exact_mod_cast Nat.add_le_add hαle hβle) hdeg
  have hdegβ_sub : (P.totalDegree : ℕ∞ω) + ((∑ i, β i : ℕ) : ℕ∞ω) ≤ n := by
    refine le_trans ?_ hdeg
    exact_mod_cast Nat.add_le_add_left hβle P.totalDegree
  have hsmul_fun : (fun y ↦ Q.coeff β • partialDerivFun β f y) =
      Q.coeff β • partialDerivFun β f := rfl
  rw [hsmul_fun, partialDerivFun_smul_of_isOpen (hf.partialDerivFun hs β hdegβ_sub) hs (Q.coeff β)
    α hdegα hx, ← partialDerivFun_add_of_isOpen' hf hs α β hdeg_add hx, mul_smul]

/-- `diffFunOp P` is additive in the function argument on open sets. -/
theorem diffFunOp_add_fun_of_isOpen {n : ℕ∞ω} (P : MvPolynomial σ ℝ)
    {f g : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hg : ContDiffOn ℝ n g s) (hs : IsOpen s) (hdeg : (P.totalDegree : ℕ∞ω) ≤ n)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    diffFunOp P (f + g) x = diffFunOp P f x + diffFunOp P g x := by
  rw [diffFunOp_def, diffFunOp_def, diffFunOp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαdeg : ((∑ i, α i : ℕ) : ℕ∞ω) ≤ n :=
    le_trans (by exact_mod_cast sum_le_totalDegree_of_mem_support hα) hdeg
  rw [partialDerivFun_add_of_isOpen hf hg hs α hαdeg hx, smul_add]

/-- `diffFunOp P` commutes with subtraction in the function argument on open sets. -/
theorem diffFunOp_sub_fun_of_isOpen {n : ℕ∞ω} (P : MvPolynomial σ ℝ)
    {f g : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hg : ContDiffOn ℝ n g s) (hs : IsOpen s) (hdeg : (P.totalDegree : ℕ∞ω) ≤ n)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    diffFunOp P (f - g) x = diffFunOp P f x - diffFunOp P g x := by
  have hng : ContDiffOn ℝ n (-g) s := hg.neg
  rw [sub_eq_add_neg, diffFunOp_add_fun_of_isOpen P hf hng hs hdeg hx,
    diffFunOp_neg_fun, ← sub_eq_add_neg]

/-- `diffFunOp P` commutes with real scalar multiplication of functions on open sets. -/
theorem diffFunOp_smul_fun_of_isOpen {n : ℕ∞ω} (P : MvPolynomial σ ℝ) (c : ℝ)
    {f : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (hdeg : (P.totalDegree : ℕ∞ω) ≤ n) {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    diffFunOp P (c • f) x = c • diffFunOp P f x := by
  rw [diffFunOp_def, diffFunOp_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαdeg : ((∑ i, α i : ℕ) : ℕ∞ω) ≤ n :=
    le_trans (by exact_mod_cast sum_le_totalDegree_of_mem_support hα) hdeg
  rw [partialDerivFun_smul_of_isOpen hf hs c α hαdeg hx, smul_comm]

/-- `diffFunOp P` distributes over finite sums of functions on open sets. -/
theorem diffFunOp_sum_fun_of_isOpen {ι : Type*} {u : Finset ι} {n : ℕ∞ω}
    (P : MvPolynomial σ ℝ) {g : ι → EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)}
    (hg : ∀ i ∈ u, ContDiffOn ℝ n (g i) s) (hs : IsOpen s)
    (hdeg : (P.totalDegree : ℕ∞ω) ≤ n) {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    diffFunOp P (fun y ↦ ∑ i ∈ u, g i y) x = ∑ i ∈ u, diffFunOp P (g i) x := by
  rw [diffFunOp_def]
  have hterm : ∀ α ∈ P.support, P.coeff α • partialDerivFun α (fun y ↦ ∑ i ∈ u, g i y) x =
      ∑ i ∈ u, P.coeff α • partialDerivFun α (g i) x := by
    intro α hα
    have hαdeg : ((∑ i, α i : ℕ) : ℕ∞ω) ≤ n :=
      le_trans (by exact_mod_cast sum_le_totalDegree_of_mem_support hα) hdeg
    rw [partialDerivFun_sum_of_isOpen hg hs α hαdeg hx, Finset.smul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  rfl

private lemma totalDegree_normSq_le : (normSq σ ℝ).totalDegree ≤ 2 := by
  rw [normSq_def]
  refine totalDegree_finsetSum_le fun i _ ↦ ?_
  rw [totalDegree_X_pow]

/-- On open sets where `f` is `C²`, `diffFunOp (normSq σ ℝ)` equals the Laplacian `Δ f`. -/
theorem diffFunOp_normSq_of_isOpen {n : ℕ∞ω} {f : EuclideanSpace ℝ σ → F}
    {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s)
    (hn : (2 : ℕ∞ω) ≤ n) {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    diffFunOp (normSq σ ℝ) f x = Δ f x := by
  classical
  have hXdeg : ∀ i : σ, ((X i : MvPolynomial σ ℝ).totalDegree +
      (X i : MvPolynomial σ ℝ).totalDegree : ℕ) ≤ 2 := fun i ↦ by rw [totalDegree_X]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) s :=
      hf.fderiv_of_isOpen hs (by exact_mod_cast (le_trans (by norm_num) hn))
    exact (h1.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hx)
  rw [normSq_def, diffFunOp_sum,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun σ ℝ) hdiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, diffFunOp_mul_of_isOpen (X i) (X i) hf hs
      (le_trans (by exact_mod_cast hXdeg i) hn) hx,
    diffFunOp_X, EuclideanSpace.basisFun_apply]
  exact congrArg (fun g ↦ fderiv ℝ g x (EuclideanSpace.single i 1))
    (funext fun y ↦ diffFunOp_X i f y)

/-- On open sets where `f` is `C^{2k}`, `diffFunOp (normSq σ ℝ ^ k)` equals the iterated
Laplacian `iteratedLaplacian k f`. -/
theorem diffFunOp_normSq_pow_of_isOpen {n : ℕ∞ω} (k : ℕ) {f : EuclideanSpace ℝ σ → F}
    {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s) (hs : IsOpen s)
    (hn : ((2 * k : ℕ) : ℕ∞ω) ≤ n) {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    diffFunOp (normSq σ ℝ ^ k) f x = iteratedLaplacian k f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hkn : ((2 * k : ℕ) : ℕ∞ω) ≤ n := le_trans (by exact_mod_cast Nat.le_add_right _ 2) hn
    have hdeg_le : (normSq σ ℝ ^ k).totalDegree ≤ 2 * k :=
      (totalDegree_pow (normSq σ ℝ) k).trans
        (mul_comm k 2 ▸ Nat.mul_le_mul_left k (totalDegree_normSq_le (σ := σ)))
    have hdeg_mul : ((normSq σ ℝ).totalDegree + (normSq σ ℝ ^ k).totalDegree : ℕ) ≤
        2 * (k + 1) := by
      have h1 := totalDegree_normSq_le (σ := σ)
      omega
    have hkcont : ContDiffOn ℝ 2 (diffFunOp (normSq σ ℝ ^ k) f) s := by
      refine hf.diffFunOp (normSq σ ℝ ^ k) hs (le_trans ?_ hn)
      have hcast : (2 : ℕ∞ω) + ((normSq σ ℝ ^ k).totalDegree : ℕ∞ω) =
          ((2 + (normSq σ ℝ ^ k).totalDegree : ℕ) : ℕ∞ω) := by norm_cast
      rw [hcast]
      exact_mod_cast (show 2 + (normSq σ ℝ ^ k).totalDegree ≤ 2 * (k + 1) by omega)
    have hev : diffFunOp (normSq σ ℝ ^ k) f =ᶠ[𝓝 x] iteratedLaplacian k f :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds hx) fun y hy ↦ ih hkn hy
    rw [pow_succ', diffFunOp_mul_of_isOpen (normSq σ ℝ) (normSq σ ℝ ^ k) hf hs
        (le_trans (by exact_mod_cast hdeg_mul) hn) hx,
      diffFunOp_normSq_of_isOpen hkcont hs le_rfl hx,
      iteratedLaplacian_succ]
    exact (laplacian_congr_nhds hev).eq_of_nhds

/-- Constant-coefficient analytic differential operators agree with algebraic `MvPolynomial.diffOp`
on multivariate polynomials. -/
theorem diffFunOp_eval_eq (P Q : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    diffFunOp P (fun y : EuclideanSpace ℝ σ ↦ eval (fun i ↦ y i) Q) x =
      eval (fun i ↦ x i) (diffOp P Q) := by
  have hcd (R : MvPolynomial σ ℝ) :
      ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ σ ↦ eval (fun i ↦ y i) R) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv σ ℝ).toContinuousLinearMap R).contDiff
  induction P using MvPolynomial.induction_on generalizing Q x with
  | C a =>
    rw [diffFunOp_C, diffOp_C, LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul,
      map_mul, eval_C, smul_eq_mul]
  | add P₁ P₂ h₁ h₂ =>
    rw [diffFunOp_add, map_add, LinearMap.add_apply, map_add, h₁, h₂]
  | mul_X P i hP =>
    classical
    have hfun : diffFunOp (X i) (fun y : EuclideanSpace ℝ σ ↦ eval (fun j ↦ y j) Q) =
        fun y : EuclideanSpace ℝ σ ↦ eval (fun j ↦ y j) (pderiv i Q) := by
      ext y; rw [diffFunOp_X]; exact fderiv_eval_euclidean_single Q y i
    rw [diffFunOp_mul_of_isOpen P (X i) (hcd Q).contDiffOn isOpen_univ (by simp) (Set.mem_univ x),
      hfun, hP (pderiv i Q) x, map_mul, mul_apply_eq_comp, diffOp_X]
    rfl

/-- Evaluating `diffFunOp P Q` at `0` recovers `fischerBilin σ ℝ P Q`. -/
theorem diffFunOp_eval_zero_eq_fischerBilin (P Q : MvPolynomial σ ℝ) :
    diffFunOp P (fun y : EuclideanSpace ℝ σ ↦ eval (fun i ↦ y i) Q) 0 = fischerBilin σ ℝ P Q := by
  rw [diffFunOp_eval_eq]
  simpa [eval_zero] using constantCoeff_diffOp_eq_fischerBilin P Q

private lemma partialDerivFun_monomial_coord_mul_of_isOpen {n : ℕ∞ω} (d : ℕ) (α : σ →₀ ℕ)
    (hα : ∑ j, α j = d) (i : σ) {f : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s) (hdeg : (d : ℕ∞ω) ≤ n)
    {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    partialDerivFun α (fun y ↦ y i • f y) x =
      x i • partialDerivFun α f x +
        if α i = 0 then 0 else (α i : ℝ) • partialDerivFun (α - Finsupp.single i 1) f x := by
  classical
  induction d generalizing α x with
  | zero =>
    have hα0 : α = 0 := by
      ext j
      have hle := Finset.single_le_sum (f := fun r ↦ α r) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
      simp only [FunLike.coe_zero, Pi.zero_apply]
      omega
    subst hα0; simp
  | succ d ih =>
    rcases exists_add_single_of_mem_multiIndexDegEqFinset
      (mem_multiIndexDegEqFinset.mpr hα) with ⟨k, β, hβ_mem, hα_eq⟩
    have hβ_sum := mem_multiIndexDegEqFinset.mp hβ_mem
    have hmul_cd : ContDiffOn ℝ n (fun y : EuclideanSpace ℝ σ ↦ y i • f y) s :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ σ →L[ℝ] ℝ).contDiff.contDiffOn.of_le le_top).smul
        hf
    have hstep_n : ((∑ j, β j + 1 : ℕ) : ℕ∞ω) ≤ n := by rwa [hβ_sum]
    have hdn : (d : ℕ∞ω) ≤ n := le_trans (by exact_mod_cast Nat.le_succ d) hdeg
    rw [← hα_eq, partialDerivFun_add_single_of_isOpen hmul_cd hs β k hstep_n hx]
    have hfun_eq : partialDerivFun β (fun y ↦ y i • f y) =ᶠ[𝓝 x]
        fun y ↦ y i • partialDerivFun β f y +
          if β i = 0 then 0 else (β i : ℝ) • partialDerivFun (β - Finsupp.single i 1) f y := by
      filter_upwards [hs.mem_nhds hx] with y hy
      exact ih β hβ_sum hdn hy
    rw [hfun_eq.fderiv_eq]
    have heq_proj : (fun y : EuclideanSpace ℝ σ ↦ y i) =
        ⇑(EuclideanSpace.proj i : EuclideanSpace ℝ σ →L[ℝ] ℝ) := rfl
    have hproj_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ σ ↦ y i) x := by
      rw [heq_proj]
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ σ →L[ℝ] ℝ).differentiableAt
    have hβ_diff : DifferentiableAt ℝ (partialDerivFun β f) x :=
      ((hf.partialDerivFun hs β (by rwa [hβ_sum, add_comm])).differentiableOn
        one_ne_zero).differentiableAt (hs.mem_nhds hx)
    have hfirst : fderiv ℝ (fun y ↦ y i • partialDerivFun β f y) x (EuclideanSpace.single k 1) =
        (EuclideanSpace.single k (1 : ℝ)) i • partialDerivFun β f x +
          x i • partialDerivFun (β + Finsupp.single k 1) f x := by
      have hev := congrArg (· (EuclideanSpace.single k (1 : ℝ))) (fderiv_smul hproj_diff hβ_diff)
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hev
      change fderiv ℝ ((fun y : EuclideanSpace ℝ σ ↦ y i) • partialDerivFun β f) x
          (EuclideanSpace.single k 1) = _
      rw [hev, heq_proj, (EuclideanSpace.proj i : EuclideanSpace ℝ σ →L[ℝ] ℝ).fderiv,
        partialDerivFun_add_single_of_isOpen hf hs β k hstep_n hx, add_comm]
      rfl
    by_cases hβi : β i = 0
    · simp only [hβi, ↓reduceIte, add_zero]
      rw [hfirst]
      by_cases hik : i = k
      · subst hik
        have hi1 : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp [EuclideanSpace.single]
        have hbi1 : (β + Finsupp.single i 1 : σ →₀ ℕ) i = 1 := by simp [hβi]
        rw [hi1, one_smul, hbi1]
        simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, one_smul, add_tsub_cancel_right,
          add_comm]
      · have hi0 : (EuclideanSpace.single k (1 : ℝ)) i = 0 := by simp [EuclideanSpace.single, hik]
        have hbi0 : (β + Finsupp.single k 1 : σ →₀ ℕ) i = 0 := by simp [hβi, hik]
        rw [hi0, zero_smul, zero_add, hbi0]
        simp only [↓reduceIte, add_zero]
    · have hsub_eq : (β - Finsupp.single i 1 : σ →₀ ℕ) + Finsupp.single i 1 = β := by
        ext j
        simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hj <;> [subst hj; skip] <;> omega
      have hsum_sub : ∑ j, (β - Finsupp.single i 1 : σ →₀ ℕ) j + 1 = d := by
        have h := congrArg (fun γ : σ →₀ ℕ ↦ ∑ j, γ j) hsub_eq
        have hs1 : ∑ j : σ, Finsupp.single i 1 j = 1 := by simp [Finsupp.single_apply]
        simp only [add_apply, Finset.sum_add_distrib, hs1, hβ_sum] at h
        exact h
      have hsub_diff : DifferentiableAt ℝ (partialDerivFun (β - Finsupp.single i 1) f) x :=
        ((hf.partialDerivFun hs (β - Finsupp.single i 1)
          (le_trans (by exact_mod_cast
            (show 1 + ∑ j, (β - Finsupp.single i 1 : σ →₀ ℕ) j ≤ d by omega))
            hdn)).differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hx)
      simp only [hβi, ↓reduceIte]
      change fderiv ℝ ((fun y : EuclideanSpace ℝ σ ↦ y i • partialDerivFun β f y) +
          (β i : ℝ) • partialDerivFun (β - Finsupp.single i 1) f) x (EuclideanSpace.single k 1) = _
      have h1_diff : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ σ ↦ y i • partialDerivFun β f y) x :=
        hproj_diff.smul hβ_diff
      rw [fderiv_add h1_diff (hsub_diff.const_smul _), add_apply, hfirst,
        fderiv_const_smul hsub_diff, smul_apply]
      rw [← partialDerivFun_add_single_of_isOpen hf hs (β - Finsupp.single i 1) k
        (le_trans (by exact_mod_cast
          (show ∑ j, (β - Finsupp.single i 1 : σ →₀ ℕ) j + 1 ≤ d + 1 by omega)) hdeg) hx]
      have hαi_ne : α i ≠ 0 := by
        have := congrArg (· i) hα_eq
        simp only [add_apply] at this
        omega
      have hcomm : (β - Finsupp.single i 1 : σ →₀ ℕ) + Finsupp.single k 1 =
          α - Finsupp.single i 1 := by
        ext j
        have hval := congrArg (· j) hα_eq
        simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hval ⊢
        by_cases hij : j = i
        · subst hij
          simp only [↓reduceIte]
          omega
        · simp only [hij, ↓reduceIte]
          omega
      rw [hcomm, hα_eq]
      simp only [hαi_ne, ↓reduceIte]
      by_cases hik : i = k
      · subst hik
        have hs1 : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp [EuclideanSpace.single]
        have hsub_eq' : α - Finsupp.single i 1 = β := by rw [← hα_eq]; simp
        have hαi_val : (α i : ℝ) = (β i : ℝ) + 1 := by
          have := congrArg (· i) hα_eq
          simp only [add_apply, Finsupp.single_eq_same] at this
          exact_mod_cast this.symm
        rw [hs1, hsub_eq', hαi_val, add_smul, one_smul]
        abel
      · have hs0 : (EuclideanSpace.single k (1 : ℝ)) i = 0 := by
          simp [EuclideanSpace.single, hik]
        have hαi_val : (α i : ℝ) = (β i : ℝ) := by
          have := congrArg (· i) hα_eq
          simp only [add_apply, Finsupp.single_eq_of_ne hik, add_zero] at this
          exact_mod_cast this.symm
        rw [hs0, zero_smul, zero_add, hαi_val]

/-- Operator–coordinate commutation on open sets:
`P(∂)(y ↦ y_i • f(y))(x) = x_i • P(∂)f(x) + (∂_i P)(∂)f(x)`. -/
theorem diffFunOp_coord_smul_of_isOpen {n : ℕ∞ω} (P : MvPolynomial σ ℝ) (i : σ)
    {f : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (hdeg : (P.totalDegree : ℕ∞ω) ≤ n) {x : EuclideanSpace ℝ σ} (hx : x ∈ s) :
    diffFunOp P (fun y ↦ y i • f y) x =
      x i • diffFunOp P f x + diffFunOp (pderiv i P) f x := by
  classical
  have hterm : ∀ α ∈ P.support, P.coeff α • partialDerivFun α (fun y ↦ y i • f y) x =
      x i • (P.coeff α • partialDerivFun α f x) +
        (P.coeff α * (α i : ℝ)) • partialDerivFun (α - Finsupp.single i 1) f x := by
    intro α hα
    have hαdeg : ((∑ j, α j : ℕ) : ℕ∞ω) ≤ n :=
      le_trans (by exact_mod_cast sum_le_totalDegree_of_mem_support hα) hdeg
    rw [partialDerivFun_monomial_coord_mul_of_isOpen (∑ j, α j) α rfl i hf hs hαdeg hx,
      smul_add, smul_comm]
    congr 1
    by_cases h0 : α i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [smul_smul, mul_comm (P.coeff α)]
  rw [diffFunOp_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  congr 1
  conv_rhs => rw [P.as_sum, map_sum, diffFunOp_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.pderiv_monomial, diffFunOp_monomial]

end DiffFunOp

/-! ### Section 3: Multivariate Taylor expansion in multi-index form -/

section Taylor

variable {σ : Type*} [Fintype σ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma diffFunOp_linear_single_sum (y : EuclideanSpace ℝ σ) (g : EuclideanSpace ℝ σ → F)
    (x : EuclideanSpace ℝ σ) :
    diffFunOp (∑ i : σ, y i • X i) g x = fderiv ℝ g x y := by
  classical
  rw [diffFunOp_sum]
  simp_rw [diffFunOp_smul, diffFunOp_X, ← map_smul, ← map_sum]
  exact congrArg (fderiv ℝ g x) (eq_sum_coord_smul_single y).symm

private lemma totalDegree_linear_sum_pow_le (y : EuclideanSpace ℝ σ) (k : ℕ) :
    ((∑ i : σ, y i • X i : MvPolynomial σ ℝ) ^ k).totalDegree ≤ k := by
  have h1 : (∑ i : σ, y i • X i : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun i _ ↦ ?_
    exact (totalDegree_smul_le _ _).trans (totalDegree_X i).le
  exact (totalDegree_pow _ k).trans (by simpa using Nat.mul_le_mul_left k h1)

/-- Expressing the `k`-th Fréchet derivative evaluated on the diagonal `(y, ..., y)` as a sum of
multi-index partial derivatives `partialDerivFun`. -/
theorem iteratedFDeriv_const_eq_sum_partialDerivFun {n : ℕ∞ω} (k : ℕ)
    {f : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (hk : (k : ℕ∞ω) ≤ n) {x : EuclideanSpace ℝ σ} (hx : x ∈ s)
    (y : EuclideanSpace ℝ σ) :
    iteratedFDeriv ℝ k f x (fun _ ↦ y) =
      ∑ α ∈ multiIndexDegEqFinset σ k,
        ((α.multinomial : ℝ) * ∏ i : σ, y i ^ α i) • partialDerivFun α f x := by
  classical
  let L : MvPolynomial σ ℝ := ∑ i : σ, y i • X i
  have hdiffFun : ∀ (j : ℕ), (j : ℕ∞ω) ≤ n → ∀ z ∈ s,
      diffFunOp (L ^ j) f z = iteratedFDeriv ℝ j f z (fun _ ↦ y) := by
    intro j hj
    induction j with
    | zero => intro z _; simp [iteratedFDeriv_zero_apply]
    | succ j ih =>
      intro z hz
      have hjn : (j : ℕ∞ω) ≤ n := le_trans (by exact_mod_cast Nat.le_succ j) hj
      have hL1 : L.totalDegree ≤ 1 := by
        refine totalDegree_finsetSum_le fun i _ ↦ ?_
        exact (totalDegree_smul_le _ _).trans (totalDegree_X i).le
      have hdeg_mul : ((L.totalDegree + (L ^ j).totalDegree : ℕ) : ℕ∞ω) ≤ n :=
        le_trans (by
          exact_mod_cast add_comm 1 j ▸ Nat.add_le_add hL1 (totalDegree_linear_sum_pow_le y j))
          hj
      have hfd : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) z := by
        have hlt : (j : ℕ∞ω) < n := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hj
        exact (hf.contDiffAt (hs.mem_nhds hz)).differentiableAt_iteratedFDeriv hlt
      rw [pow_succ', diffFunOp_mul_of_isOpen L (L ^ j) hf hs hdeg_mul hz,
        diffFunOp_congr_of_isOpen L hs (fun w hw ↦ ih hjn w hw) hz,
        diffFunOp_linear_single_sum]
      exact (hfd.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin (j + 1) ↦ y)).symm
  rw [← hdiffFun k hk x hx]
  have hsub : (L ^ k).support ⊆ multiIndexDegEqFinset σ k := by
    intro α hα
    rw [mem_support_iff] at hα
    rw [mem_multiIndexDegEqFinset_sum]
    by_contra hne
    exact hα (by simp [L, coeff_linearCombination_X_pow_of_fintype, hne])
  rw [sum_coeff_smul_partialDerivFun_eq_of_subset (L ^ k) hsub f x]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : α.sum (fun _ m ↦ m) = k := mem_multiIndexDegEqFinset_sum.mp hα
  rw [show (L ^ k).coeff α = (α.multinomial : ℝ) * ∏ i : σ, y i ^ α i by
    simp [L, coeff_linearCombination_X_pow_of_fintype, hsum,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]]

/-- Dividing `iteratedFDeriv ℝ k f x (fun _ ↦ y)` by `k!` converts multinomial weights into
multi-index factorials `(multiFactorial α)⁻¹`. -/
theorem inv_factorial_smul_iteratedFDeriv_const_eq_sum {n : ℕ∞ω} (k : ℕ)
    {f : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (hk : (k : ℕ∞ω) ≤ n) {x : EuclideanSpace ℝ σ} (hx : x ∈ s)
    (y : EuclideanSpace ℝ σ) :
    (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ ↦ y) =
      ∑ α ∈ multiIndexDegEqFinset σ k,
        ((multiFactorial α : ℝ)⁻¹ * ∏ i : σ, y i ^ α i) • partialDerivFun α f x := by
  rw [iteratedFDeriv_const_eq_sum_partialDerivFun k hf hs hk hx y, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : α.sum (fun _ m ↦ m) = k := mem_multiIndexDegEqFinset_sum.mp hα
  have hspec : (multiFactorial α : ℝ) * (α.multinomial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast (show multiFactorial α * α.multinomial = k.factorial by
      rw [Finsupp.multinomial_eq, multiFactorial_def]
      simpa [Finsupp.prod, Finsupp.sum] using
        (Nat.multinomial_spec α.support α).trans (congrArg Nat.factorial hdeg))
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hα_ne : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  rw [smul_smul]
  congr 1
  field_simp
  rw [← hspec]
  ring

/-- **Multivariate Taylor formula with integral remainder** in multi-index `partialDerivFun` form on
open sets. -/
theorem eq_sum_partialDerivFun_add_integral_iteratedFDeriv [CompleteSpace F] {n : ℕ∞ω} (m : ℕ)
    {f : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (hm : ((m + 1 : ℕ) : ℕ∞ω) ≤ n) {x y : EuclideanSpace ℝ σ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • y ∈ s) :
    f (x + y) =
      ∑ α ∈ multiIndexDegLEFinset σ m,
        ((multiFactorial α : ℝ)⁻¹ * ∏ i : σ, y i ^ α i) • partialDerivFun α f x +
        (m.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) f (x + t • y) (fun _ ↦ y) := by
  classical
  have hx : x ∈ s := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hf_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) f (x + t • y) := fun t ht ↦
    ((hf.contDiffAt (hs.mem_nhds (hseg t ht))).of_le hm)
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv hf_seg
  have hsum_eq :
      ∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ ↦ y) =
        ∑ α ∈ multiIndexDegLEFinset σ m,
          ((multiFactorial α : ℝ)⁻¹ * ∏ i : σ, y i ^ α i) • partialDerivFun α f x := by
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ ↦ y) =
          ∑ α ∈ multiIndexDegEqFinset σ k,
            ((multiFactorial α : ℝ)⁻¹ * ∏ i : σ, y i ^ α i) • partialDerivFun α f x := by
      intro k hk
      have hkm : k ≤ m + 1 := Nat.le_of_lt_succ (by have := Finset.mem_range.mp hk; omega)
      have hkn : (k : ℕ∞ω) ≤ n := le_trans (by exact_mod_cast hkm) hm
      exact inv_factorial_smul_iteratedFDeriv_const_eq_sum k hf hs hkn hx y
    rw [Finset.sum_congr rfl hterm, multiIndexDegLEFinset_def, Finset.sum_biUnion]
    intro j _ k _ hjk
    exact disjoint_multiIndexDegEqFinset hjk
  rwa [hsum_eq] at htay

/-- **Multivariate Taylor remainder norm estimate** in multi-index form on open sets. -/
theorem norm_sub_sum_partialDerivFun_le [CompleteSpace F] {n : ℕ∞ω} (m : ℕ)
    {f : EuclideanSpace ℝ σ → F} {s : Set (EuclideanSpace ℝ σ)} (hf : ContDiffOn ℝ n f s)
    (hs : IsOpen s) (hm : ((m + 1 : ℕ) : ℕ∞ω) ≤ n) {x y : EuclideanSpace ℝ σ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • y ∈ s) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (m + 1) f (x + t • y)‖ ≤ M) :
    ‖f (x + y) -
      ∑ α ∈ multiIndexDegLEFinset σ m,
        ((multiFactorial α : ℝ)⁻¹ * ∏ i : σ, y i ^ α i) • partialDerivFun α f x‖ ≤
      (((m + 1).factorial : ℝ)⁻¹) * M * ‖y‖ ^ (m + 1) := by
  have htay := eq_sum_partialDerivFun_add_integral_iteratedFDeriv m hf hs hm hseg
  rw [sub_eq_iff_eq_add'.mpr htay, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - t) ^ m • iteratedFDeriv ℝ (m + 1) f (x + t • y) (fun _ ↦ y)‖ ≤
        (1 - t) ^ m * (M * ‖y‖ ^ (m + 1)) := by
    intro t ht
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) m)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht.2) m)
    have hop := (iteratedFDeriv ℝ (m + 1) f (x + t • y)).le_opNorm (fun _ ↦ y)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right (hM t ht) (by positivity))
  have hint_norm :
      ‖∫ t in (0 : ℝ)..1, (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) f (x + t • y) (fun _ ↦ y)‖ ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ m * (M * ‖y‖ ^ (m + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ hbound t (Set.Ioc_subset_Icc_self ht)) ?_
    exact ((continuous_const.sub continuous_id).pow m |>.mul continuous_const).intervalIntegrable
      0 1
  have hint_eval : ∫ t in (0 : ℝ)..1, (1 - t) ^ m * (M * ‖y‖ ^ (m + 1)) =
      ((m + 1 : ℝ))⁻¹ * (M * ‖y‖ ^ (m + 1)) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ m) 1, sub_self, sub_zero,
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    ring
  calc (m.factorial : ℝ)⁻¹ *
        ‖∫ t in (0 : ℝ)..1, (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) f (x + t • y) (fun _ ↦ y)‖
      ≤ (m.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ m * (M * ‖y‖ ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = (m.factorial : ℝ)⁻¹ * (((m + 1 : ℝ))⁻¹ * (M * ‖y‖ ^ (m + 1))) := by rw [hint_eval]
    _ = (((m + 1).factorial : ℝ)⁻¹) * M * ‖y‖ ^ (m + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv]
        ring

end Taylor

end MvPolynomial
