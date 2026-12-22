module

public import PaperLib.Topology.Connected.Pelczynski
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Data.Nat.Pairing
import TauCeti.Analysis.Normed.Group.NullFamily

/-!
# $c_0$-Direct Sums of Normed Spaces, Coordinate Operators, and Pełczyński Stabilization

This module defines the $c_0$-direct sum `C0DirectSum 𝕜 X` ($(\bigoplus_{i \in \iota} X_i)_{c_0}$)
of an arbitrary family `(X : ι → Type*)` of normed `𝕜`-vector spaces, equips it with its sup-norm
Banach space structure, coordinate inclusions and projections, finite-block projections converging
unconditionally to the identity, reindexing and Pełczyński stabilization equivalences, and the
canonical identification `C0DirectSum 𝕜 (fun _ : ℕ ↦ E) ≃ₗᵢ[𝕜] C₀(ℕ, E)`.

The continuous dual identification `(⨁_i X_i)_{c_0}^* ≃ₗᵢ[𝕜] (⨁_i X_i^*)_{ℓ^1}` and the model
spaces `NormedSpace.c0SumLp 𝕜 p` (`c0SumL1 𝕜` and `c0SumL2 𝕜`) are developed in
`PaperLib.Analysis.C0DirectSum.Theory`.

## Main declarations

- `C0DirectSum`: the $c_0$-direct sum of a family of normed `𝕜`-vector spaces.
- `C0DirectSum.instNormedAddCommGroup`, `C0DirectSum.instNormedSpace`,
  `C0DirectSum.instCompleteSpace`, `C0DirectSum.instNontrivial`: Banach space and nontriviality
  instances.
- `C0DirectSum.single`, `C0DirectSum.singleLI`, `C0DirectSum.proj`, `C0DirectSum.projFinset`,
  `C0DirectSum.tendsto_projFinset`, `C0DirectSum.hasSum_single`, `C0DirectSum.finPrefixEquiv`:
  coordinate operators, finite-block projections, and unconditional coordinate expansions.
- `C0DirectSum.equivZeroAtInfty`, `C0DirectSum.equivZeroAtInftyNat`, `C0DirectSum.congr`,
  `C0DirectSum.sumEquivProd`, `C0DirectSum.curryEquiv`, `C0DirectSum.natProdStabilizeEquiv`,
  `C0DirectSum.natStabilizeEquiv`, `C0DirectSum.pelczynskiHeadSplitEquiv`,
  `C0DirectSum.nonempty_continuousLinearEquiv_of_c0_pelczynski`:
  identification with `C₀(ι, E)`, reindexing, splitting, currying, and Pełczyński stabilization.

## References

* Sanne ter Horst, Niels Jakob Laustsen, *Equivalence after extension and Schur coupling for
  Fredholm operators on Banach spaces*, arXiv:2210.16926 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators ENNReal NNReal ZeroAtInfty

/-- The **$c_0$-direct sum** `(⨁ i, X i)_{c_0}` of a family of normed `𝕜`-vector spaces:
dependent sequences `x : ∀ i, X i` whose pointwise norms tend to `0` along `Filter.cofinite`,
endowed with pointwise operations and the supremum norm `⨆ i, ‖x i‖`. -/
@[ext]
structure C0DirectSum (𝕜 : Type*) {ι : Type*} (X : ι → Type*)
    [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] where
  /-- The underlying coordinate family. -/
  toFun : ∀ i, X i
  /-- Pointwise norms tend to `0` along `Filter.cofinite`. -/
  tendsto_norm_cofinite' : Tendsto (fun i ↦ ‖toFun i‖) cofinite (𝓝 0)

namespace C0DirectSum

section Core

variable {𝕜 : Type*} {ι : Type*} {X : ι → Type*}
  [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

/-- Function coercion viewing `x : C0DirectSum 𝕜 X` as a dependent function `∀ i, X i`. -/
instance : CoeFun (C0DirectSum 𝕜 X) (fun _ ↦ ∀ i, X i) :=
  ⟨C0DirectSum.toFun⟩

/-- Coercion of `x : C0DirectSum 𝕜 X` to a dependent function `∀ i, X i` equals `x.toFun`. -/
@[nolint synTaut]
theorem coe_def (x : C0DirectSum 𝕜 X) : (x : ∀ i, X i) = x.toFun :=
  (rfl)

/-- Coordinate evaluation of `C0DirectSum.mk f hf` at index `i`. -/
theorem mk_apply (f : ∀ i, X i) (hf : Tendsto (fun i ↦ ‖f i‖) cofinite (𝓝 0)) (i : ι) :
    (C0DirectSum.mk (𝕜 := 𝕜) f hf) i = f i :=
  (rfl)

/-- Every element of `C0DirectSum 𝕜 X` has norms tending to `0` along `cofinite`. -/
theorem tendsto_norm_cofinite (x : C0DirectSum 𝕜 X) :
    Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0) :=
  x.tendsto_norm_cofinite'

/-- The coordinatewise norms of any `x : C0DirectSum 𝕜 X` are bounded above. -/
theorem bddAbove_range_norm (x : C0DirectSum 𝕜 X) :
    BddAbove (Set.range fun i ↦ ‖x i‖) :=
  x.tendsto_norm_cofinite'.bddAbove_range_of_cofinite

/-- Zero element of `C0DirectSum 𝕜 X`, defined coordinatewise as `0`. -/
instance : Zero (C0DirectSum 𝕜 X) :=
  ⟨⟨0, by simpa using tendsto_const_nhds⟩⟩

/-- Coordinatewise addition on `C0DirectSum 𝕜 X`. -/
instance : Add (C0DirectSum 𝕜 X) :=
  ⟨fun x y ↦ ⟨(x : ∀ i, X i) + y,
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_add_le (x i) (y i))
      (by simpa using x.tendsto_norm_cofinite'.add y.tendsto_norm_cofinite')⟩⟩

/-- Coordinatewise negation on `C0DirectSum 𝕜 X`. -/
instance : Neg (C0DirectSum 𝕜 X) :=
  ⟨fun x ↦ ⟨-(x : ∀ i, X i),
    by simpa only [Pi.neg_apply, norm_neg] using x.tendsto_norm_cofinite'⟩⟩

/-- Coordinatewise subtraction on `C0DirectSum 𝕜 X`. -/
instance : Sub (C0DirectSum 𝕜 X) :=
  ⟨fun x y ↦ ⟨(x : ∀ i, X i) - y,
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_sub_le (x i) (y i))
      (by simpa using x.tendsto_norm_cofinite'.add y.tendsto_norm_cofinite')⟩⟩

/-- Natural-number scalar multiplication on `C0DirectSum 𝕜 X`. -/
instance : SMul ℕ (C0DirectSum 𝕜 X) :=
  ⟨fun n x ↦ ⟨n • (x : ∀ i, X i), by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_nsmul_le (a := x i) (n := n)) ?_
    simpa using x.tendsto_norm_cofinite'.const_mul (n : ℝ)⟩⟩

/-- Integer scalar multiplication on `C0DirectSum 𝕜 X`. -/
instance : SMul ℤ (C0DirectSum 𝕜 X) :=
  ⟨fun n x ↦ ⟨n • (x : ∀ i, X i), by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_zsmul_le n (x i)) ?_
    simpa using x.tendsto_norm_cofinite'.const_mul ‖n‖⟩⟩

/-- Scalar multiplication by `𝕜` on `C0DirectSum 𝕜 X`. -/
instance : SMul 𝕜 (C0DirectSum 𝕜 X) :=
  ⟨fun c x ↦ ⟨c • (x : ∀ i, X i), by
    simpa only [Pi.smul_apply, norm_smul, mul_zero] using
      x.tendsto_norm_cofinite'.const_mul ‖c‖⟩⟩

/-- Coordinate value of `0 : C0DirectSum 𝕜 X` at index `i`. -/
@[simp, grind =]
theorem zero_apply (i : ι) : (0 : C0DirectSum 𝕜 X) i = 0 :=
  (rfl)

/-- Coercion of `0 : C0DirectSum 𝕜 X` to a dependent function equals `0`. -/
theorem coe_zero : ((0 : C0DirectSum 𝕜 X) : ∀ i, X i) = 0 :=
  (rfl)

/-- Coordinate value of `x + y` in `C0DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem add_apply (x y : C0DirectSum 𝕜 X) (i : ι) : (x + y) i = x i + y i :=
  (rfl)

/-- Coordinate value of `-x` in `C0DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem neg_apply (x : C0DirectSum 𝕜 X) (i : ι) : (-x) i = -x i :=
  (rfl)

/-- Coordinate value of `x - y` in `C0DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem sub_apply (x y : C0DirectSum 𝕜 X) (i : ι) : (x - y) i = x i - y i :=
  (rfl)

/-- Coordinate value of `c • x` in `C0DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem smul_apply (c : 𝕜) (x : C0DirectSum 𝕜 X) (i : ι) : (c • x) i = c • x i :=
  (rfl)

/-- Additive commutative group structure on `C0DirectSum 𝕜 X`. -/
instance instAddCommGroup : AddCommGroup (C0DirectSum 𝕜 X) where
  add_assoc x y z := by ext i; exact add_assoc (x i) (y i) (z i)
  zero_add x := by ext i; exact zero_add (x i)
  add_zero x := by ext i; exact add_zero (x i)
  nsmul := (· • ·)
  nsmul_zero x := by ext i; exact zero_smul ℕ (x i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x i) n
  zsmul := (· • ·)
  zsmul_zero' x := by ext i; exact zero_smul ℤ (x i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x i)
  neg_add_cancel x := by ext i; exact neg_add_cancel (x i)
  add_comm x y := by ext i; exact add_comm (x i) (y i)
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg (x i) (y i)

/-- Coordinate evaluation commutes with finite sums in `C0DirectSum 𝕜 X`. -/
@[simp, grind =]
theorem sum_apply {κ : Type*} (s : Finset κ) (f : κ → C0DirectSum 𝕜 X) (i : ι) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

/-- Normed additive commutative group structure on `C0DirectSum 𝕜 X` with supremum norm. -/
instance instNormedAddCommGroup : NormedAddCommGroup (C0DirectSum 𝕜 X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ ⨆ i, ‖x i‖
      map_zero' := by simp
      add_le' := fun x y ↦ by
        rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
        · simp
        · have _ : Nonempty ι := ⟨i₀⟩
          refine ciSup_le fun i ↦ ?_
          calc ‖(x + y) i‖ = ‖x i + y i‖ := rfl
            _ ≤ ‖x i‖ + ‖y i‖ := norm_add_le _ _
            _ ≤ (⨆ j, ‖x j‖) + (⨆ j, ‖y j‖) :=
                add_le_add (le_ciSup (bddAbove_range_norm x) i)
                  (le_ciSup (bddAbove_range_norm y) i)
      neg' := fun x ↦ by simp only [neg_apply, norm_neg]
      eq_zero_of_map_eq_zero' := fun x h ↦ by
        ext i
        have _ : Nonempty ι := ⟨i⟩
        have hle : ‖x i‖ ≤ 0 := (le_ciSup (bddAbove_range_norm x) i).trans h.le
        exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)) }

/-- Definitional formula for the supremum norm on `C0DirectSum 𝕜 X`. -/
theorem norm_def (x : C0DirectSum 𝕜 X) : ‖x‖ = ⨆ i, ‖x i‖ :=
  (rfl)

/-- Every coordinate norm of `x : C0DirectSum 𝕜 X` is bounded by `‖x‖`. -/
theorem norm_apply_le_norm (x : C0DirectSum 𝕜 X) (i : ι) : ‖x i‖ ≤ ‖x‖ := by
  have _ : Nonempty ι := ⟨i⟩
  exact le_ciSup (bddAbove_range_norm x) i

/-- Upper-bound characterization for the supremum norm on `C0DirectSum 𝕜 X`. -/
theorem norm_le_iff {x : C0DirectSum 𝕜 X} {C : ℝ} (hC : 0 ≤ C) :
    ‖x‖ ≤ C ↔ ∀ i, ‖x i‖ ≤ C := by
  rw [norm_def]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · simp [hC, IsEmpty.forall_iff]
  · have _ : Nonempty ι := ⟨i⟩
    exact ciSup_le_iff (bddAbove_range_norm x)

/-- On a nonempty index type, the supremum norm of `x : C0DirectSum 𝕜 X` is attained at some
coordinate. -/
theorem exists_norm_apply_eq_norm [Nonempty ι] (x : C0DirectSum 𝕜 X) :
    ∃ i : ι, ‖x i‖ = ‖x‖ := by
  have hx : Tendsto (fun j ↦ ‖x j‖) cofinite (𝓝 0) := x.tendsto_norm_cofinite
  obtain ⟨i, hi⟩ := Tendsto.exists_forall_norm_le hx
  have hle : ∀ j, ‖x j‖ ≤ ‖x i‖ := fun j ↦ by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hi j
  exact ⟨i, le_antisymm (norm_apply_le_norm x i) ((norm_le_iff (norm_nonneg _)).2 hle)⟩

/-- `𝕜`-module structure on `C0DirectSum 𝕜 X`. -/
instance instModule : Module 𝕜 (C0DirectSum 𝕜 X) where
  smul := (· • ·)
  one_smul x := by ext i; exact one_smul 𝕜 (x i)
  mul_smul c d x := by ext i; exact mul_smul c d (x i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c x y := by ext i; exact smul_add c (x i) (y i)
  add_smul c d x := by ext i; exact add_smul c d (x i)
  zero_smul x := by ext i; exact zero_smul 𝕜 (x i)

/-- Normed `𝕜`-vector space structure on `C0DirectSum 𝕜 X`. -/
instance instNormedSpace : NormedSpace 𝕜 (C0DirectSum 𝕜 X) where
  norm_smul_le c x := (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg x))).2 fun i ↦ by
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_norm x i) (norm_nonneg c)

/-- Completeness of `C0DirectSum 𝕜 X` when every fiber `X i` is complete. -/
instance instCompleteSpace [∀ i, CompleteSpace (X i)] : CompleteSpace (C0DirectSum 𝕜 X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  have hcoord (i : ι) : CauchySeq (fun n ↦ F n i) := by
    rw [Metric.cauchySeq_iff] at hF ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hF ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (norm_apply_le_norm (F m - F n) i).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  choose x hx using fun i ↦ cauchySeq_tendsto_of_complete (hcoord i)
  have hx_c0 : Tendsto (fun i ↦ ‖x i‖) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.cauchySeq_iff] at hF
    obtain ⟨N, hN⟩ := hF (ε / 2) (half_pos hε)
    have hFN : ∀ᶠ i in cofinite, ‖F N i‖ < ε / 2 := by
      simpa using (NormedAddGroup.tendsto_nhds_zero.1 (F N).tendsto_norm_cofinite)
        (ε / 2) (half_pos hε)
    refine hFN.mono fun i hi ↦ ?_
    have hdiff_le : ‖x i - F N i‖ ≤ ε / 2 := by
      have htend : Tendsto (fun m ↦ ‖F m i - F N i‖) atTop (𝓝 ‖x i - F N i‖) :=
        ((hx i).sub_const (F N i)).norm
      refine le_of_tendsto htend (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
      exact (norm_apply_le_norm (F m - F N) i).trans (by
        simpa [dist_eq_norm] using (hN m hm N le_rfl).le)
    calc dist ‖x i‖ 0 = ‖x i‖ := by simp
      _ = ‖(x i - F N i) + F N i‖ := by rw [sub_add_cancel]
      _ ≤ ‖x i - F N i‖ + ‖F N i‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff_le hi
      _ = ε := add_halves ε
  refine ⟨mk x hx_c0, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  rw [Metric.cauchySeq_iff] at hF
  obtain ⟨N, hN⟩ := hF (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((norm_le_iff (half_pos hε).le).2 fun i ↦ ?_).trans_lt (half_lt_self hε)
  have htend : Tendsto (fun m ↦ ‖F n i - F m i‖) atTop (𝓝 ‖F n i - x i‖) :=
    ((tendsto_const_nhds (x := F n i)).sub (hx i)).norm
  refine le_of_tendsto htend (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
  exact (norm_apply_le_norm (F n - F m) i).trans (by
    simpa [dist_eq_norm] using (hN n hn m hm).le)

/-- `C0DirectSum 𝕜 X` is nontrivial whenever at least one fiber `X i` is nontrivial. -/
theorem nontrivial_of_nontrivial_fiber (i : ι) [Nontrivial (X i)] :
    Nontrivial (C0DirectSum 𝕜 X) := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : X i)
  refine ⟨⟨⟨Pi.single i v, tendsto_const_nhds.congr' <|
    (eventually_cofinite_ne i).mono fun j hj ↦ by simp [hj]⟩, 0, fun h ↦ hv ?_⟩⟩
  simpa using congrArg (fun z : C0DirectSum 𝕜 X ↦ z i) h

/-- `C0DirectSum 𝕜 X` is nontrivial over a nonempty index type with nontrivial fibers. -/
instance instNontrivial [Nonempty ι] [∀ i, Nontrivial (X i)] : Nontrivial (C0DirectSum 𝕜 X) :=
  nontrivial_of_nontrivial_fiber (Classical.arbitrary ι)

end Core

/-! ### Section 2: Coordinate inclusions, projections, and finite-block expansions -/

section Operators

variable {𝕜 : Type*} {ι : Type*} {X : ι → Type*}
  [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

/-- Coordinate inclusion `X i →ₗᵢ[𝕜] C0DirectSum 𝕜 X` placing `v` at index `i` and `0` elsewhere.
-/
def singleLI (i : ι) : X i →ₗᵢ[𝕜] C0DirectSum 𝕜 X := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact
    { toFun := fun v ↦ mk (Pi.single i v) <| tendsto_const_nhds.congr' <|
        (eventually_cofinite_ne i).mono fun j hj ↦ by simp [hj]
      map_add' := fun u v ↦ by ext j; simp [Pi.single_add]
      map_smul' := fun c v ↦ by ext j; simp [Pi.single_smul]
      norm_map' := fun v ↦ by
        refine le_antisymm ((norm_le_iff (norm_nonneg v)).2 fun j ↦ ?_) ?_
        · by_cases h : j = i
          · subst h; simp
          · simp [h]
        · have h1 := norm_apply_le_norm (mk (𝕜 := 𝕜) (Pi.single i v) (tendsto_const_nhds.congr' <|
            (eventually_cofinite_ne i).mono fun j hj ↦ by simp [hj])) i
          simpa using h1 }

/-- Coordinate inclusion `X i →L[𝕜] C0DirectSum 𝕜 X` as a continuous linear map. -/
def single (i : ι) : X i →L[𝕜] C0DirectSum 𝕜 X :=
  (singleLI i).toContinuousLinearMap

/-- Definitional equality between `single i v` and `singleLI i v`. -/
theorem single_def (i : ι) (v : X i) :
    single (𝕜 := 𝕜) i v = (singleLI (𝕜 := 𝕜) i v) :=
  (rfl)

/-- The `i`-th coordinate of `single i v` is `v`. -/
@[simp, grind =]
theorem single_eq_same (i : ι) (v : X i) : (single (𝕜 := 𝕜) i v) i = v := by
  let _ : DecidableEq ι := Classical.decEq ι
  change Pi.single i v i = v
  simp

/-- Any coordinate `j ≠ i` of `single i v` is `0`. -/
@[simp, grind =]
theorem single_eq_of_ne {i j : ι} (h : j ≠ i) (v : X i) : (single (𝕜 := 𝕜) i v) j = 0 := by
  let _ : DecidableEq ι := Classical.decEq ι
  change Pi.single i v j = 0
  simp [h]

/-- Coordinatewise formula for `single i v` with decidable equality on `ι`. -/
theorem single_apply [DecidableEq ι] (i j : ι) (v : X i) :
    (single (𝕜 := 𝕜) i v) j = if h : j = i then h ▸ v else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The norm of `single i v` equals `‖v‖`. -/
@[simp, grind =]
theorem norm_single (i : ι) (v : X i) : ‖single (𝕜 := 𝕜) i v‖ = ‖v‖ :=
  (singleLI i).norm_map v

/-- The nonnegative norm of a finite sum `∑ i ∈ s, single i (f i)` is the supremum of `‖f i‖₊`.
-/
theorem nnnorm_sum_single (s : Finset ι) (f : ∀ i, X i) :
    ‖∑ i ∈ s, single (𝕜 := 𝕜) i (f i)‖₊ = s.sup fun i ↦ ‖f i‖₊ := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun i hi ↦ ?_)
  · rw [← NNReal.coe_le_coe, coe_nnNorm, norm_le_iff (NNReal.coe_nonneg _)]
    intro j
    rw [sum_apply]
    have hsum : (∑ i ∈ s, (single (𝕜 := 𝕜) i (f i)) j) = if j ∈ s then f j else 0 := by
      by_cases hj : j ∈ s
      · rw [ite_eq_left_iff.2 (fun h ↦ (h hj).elim), Finset.sum_eq_single j]
        · exact single_eq_same j (f j)
        · intro i _ hij; exact single_eq_of_ne (Ne.symm hij) (f i)
        · intro hjn; exact (hjn hj).elim
      · rw [ite_eq_right_iff.2 (fun h ↦ (hj h).elim), Finset.sum_eq_zero]
        intro i hi
        exact single_eq_of_ne (fun heq ↦ hj (by subst heq; exact hi)) (f i)
    rw [hsum]
    split_ifs with hj
    · exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun i ↦ ‖f i‖₊) hj)
    · simp
  · rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    have hsum : (∑ k ∈ s, single (𝕜 := 𝕜) k (f k)) i = f i := by
      rw [sum_apply, Finset.sum_eq_single i]
      · exact single_eq_same i (f i)
      · intro k _ hki; exact single_eq_of_ne (Ne.symm hki) (f k)
      · intro hin; exact (hin hi).elim
    simpa [hsum] using norm_apply_le_norm (∑ k ∈ s, single (𝕜 := 𝕜) k (f k)) i

/-- The norm of a finite sum `∑ i ∈ s, single i (f i)` is the supremum of `‖f i‖`. -/
theorem norm_sum_single (s : Finset ι) (f : ∀ i, X i) :
    ‖∑ i ∈ s, single (𝕜 := 𝕜) i (f i)‖ = ((s.sup fun i ↦ ‖f i‖₊ : NNReal) : ℝ) :=
  congrArg NNReal.toReal (nnnorm_sum_single s f)

variable (𝕜 X) in
/-- Coordinate projection `C0DirectSum 𝕜 X →L[𝕜] X i`. -/
def proj (i : ι) : C0DirectSum 𝕜 X →L[𝕜] X i :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by simpa using norm_apply_le_norm x i

/-- Definitional formula for the coordinate projection `proj 𝕜 X i`. -/
theorem proj_def (i : ι) (x : C0DirectSum 𝕜 X) : proj 𝕜 X i x = x i :=
  (rfl)

/-- Coordinate evaluation of `proj 𝕜 X i x`. -/
@[simp, grind =]
theorem proj_apply (i : ι) (x : C0DirectSum 𝕜 X) : proj 𝕜 X i x = x i :=
  (rfl)

/-- Every coordinate projection `proj 𝕜 X i` is norm-contractive (`‖proj 𝕜 X i‖ ≤ 1`). -/
theorem norm_proj_le (i : ι) : ‖proj 𝕜 X i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Composing `proj 𝕜 X i` with `single i` gives the identity on `X i`. -/
@[simp, grind =]
theorem proj_comp_single_same (i : ι) :
    (proj 𝕜 X i).comp (single (𝕜 := 𝕜) i) = ContinuousLinearMap.id 𝕜 (X i) := by
  ext v; simp

/-- Evaluating `proj 𝕜 X j` at `single i v` gives `0` when `j ≠ i`. -/
theorem proj_single_of_ne {i j : ι} (h : j ≠ i) (v : X i) :
    proj 𝕜 X j (single (𝕜 := 𝕜) i v) = 0 := by
  simp [h]

variable (𝕜 X) in
/-- Finite-block coordinate projection `P_s : C0DirectSum 𝕜 X →L[𝕜] C0DirectSum 𝕜 X` keeping
coordinates in `s : Finset ι` and zeroing outside `s`. -/
def projFinset (s : Finset ι) : C0DirectSum 𝕜 X →L[𝕜] C0DirectSum 𝕜 X := by
  let _ : DecidableEq ι := Classical.decEq ι
  exact LinearMap.mkContinuous
    { toFun := fun x ↦ mk (fun i ↦ if i ∈ s then x i else 0) <|
        tendsto_const_nhds.congr' <|
          (eventually_cofinite.2 (s.finite_toSet.subset fun i hi ↦ by simpa using hi)).mono
            fun i (hi : i ∉ (s : Set ι)) ↦ by
              have hni : i ∉ s := by simpa using hi
              simp [hni]
      map_add' := fun x y ↦ by ext i; by_cases hi : i ∈ s <;> simp [hi]
      map_smul' := fun c x ↦ by ext i; by_cases hi : i ∈ s <;> simp [hi] }
    1 fun x ↦ by
      rw [one_mul]
      refine (norm_le_iff (norm_nonneg x)).2 fun i ↦ ?_
      change ‖if i ∈ s then x i else 0‖ ≤ ‖x‖
      by_cases hi : i ∈ s
      · simpa [hi] using norm_apply_le_norm x i
      · simp [hi, norm_nonneg x]

/-- For `i ∈ s`, the `i`-th coordinate of `projFinset 𝕜 X s x` is `x i`. -/
@[simp, grind =]
theorem projFinset_apply_mem {s : Finset ι} {i : ι} (hi : i ∈ s) (x : C0DirectSum 𝕜 X) :
    projFinset 𝕜 X s x i = x i := by
  let _ : DecidableEq ι := Classical.decEq ι
  change (if i ∈ s then x i else 0) = x i
  simp [hi]

/-- For `i ∉ s`, the `i`-th coordinate of `projFinset 𝕜 X s x` is `0`. -/
@[simp, grind =]
theorem projFinset_apply_notMem {s : Finset ι} {i : ι} (hi : i ∉ s) (x : C0DirectSum 𝕜 X) :
    projFinset 𝕜 X s x i = 0 := by
  let _ : DecidableEq ι := Classical.decEq ι
  change (if i ∈ s then x i else 0) = 0
  simp [hi]

/-- Coordinatewise formula for `projFinset 𝕜 X s x` with decidable membership in `s`. -/
theorem projFinset_apply [DecidableEq ι] (s : Finset ι) (x : C0DirectSum 𝕜 X) (i : ι) :
    projFinset 𝕜 X s x i = if i ∈ s then x i else 0 := by
  by_cases hi : i ∈ s
  · simp [hi]
  · simp [hi]

/-- Every finite-block projection `projFinset 𝕜 X s` is norm-contractive (`‖projFinset 𝕜 X s‖ ≤ 1`).
-/
theorem norm_projFinset_le (s : Finset ι) :
    ‖projFinset 𝕜 X s‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, norm_le_iff (norm_nonneg x)]
  intro i
  by_cases hi : i ∈ s
  · rw [projFinset_apply_mem hi]; exact norm_apply_le_norm x i
  · rw [projFinset_apply_notMem hi]; simp [norm_nonneg x]

/-- Expansion of `projFinset 𝕜 X s x` as the finite sum `∑ i ∈ s, single i (x i)`. -/
theorem projFinset_eq_sum_single (s : Finset ι) (x : C0DirectSum 𝕜 X) :
    projFinset 𝕜 X s x = ∑ i ∈ s, single (𝕜 := 𝕜) i (x i) := by
  classical
  ext j
  rw [sum_apply]
  by_cases hj : j ∈ s
  · rw [projFinset_apply_mem hj, Finset.sum_eq_single j]
    · exact (single_eq_same (𝕜 := 𝕜) (X := X) j (x j)).symm
    · intro i _ hij; exact single_eq_of_ne (𝕜 := 𝕜) (X := X) (Ne.symm hij) (x i)
    · intro hjn; exact (hjn hj).elim
  · rw [projFinset_apply_notMem hj, Finset.sum_eq_zero]
    intro i hi
    exact single_eq_of_ne (𝕜 := 𝕜) (X := X) (fun heq ↦ hj (by subst heq; exact hi)) (x i)

/-- The finite-block projections `projFinset 𝕜 X s x` converge to `x` along
`atTop : Filter (Finset ι)`. -/
theorem tendsto_projFinset (x : C0DirectSum 𝕜 X) :
    Tendsto (fun s : Finset ι ↦ projFinset 𝕜 X s x) atTop (𝓝 x) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfin : {i : ι | ¬‖x i‖ < ε / 2}.Finite :=
    eventually_cofinite.1 <| by
      simpa using (NormedAddGroup.tendsto_nhds_zero.1 x.tendsto_norm_cofinite) (ε / 2) (half_pos hε)
  rw [eventually_atTop]
  refine ⟨hfin.toFinset, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((norm_le_iff (half_pos hε).le).2 fun i ↦ ?_).trans_lt (half_lt_self hε)
  rw [sub_apply]
  by_cases hi : i ∈ s
  · simp [hi, (half_pos hε).le]
  · have hnot : i ∉ hfin.toFinset := fun hmem ↦ hi (hs hmem)
    rw [Set.Finite.mem_toFinset] at hnot
    have hlt : ‖x i‖ < ε / 2 := not_not.1 hnot
    simpa [hi] using hlt.le

/-- Every `x : C0DirectSum 𝕜 X` is the unconditional sum of its coordinate vectors `single i (x i)`.
-/
theorem hasSum_single (x : C0DirectSum 𝕜 X) :
    HasSum (fun i ↦ single (𝕜 := 𝕜) i (x i)) x := by
  simpa only [HasSum, SummationFilter.unconditional_filter, projFinset_eq_sum_single] using
    tendsto_projFinset x

/-- Continuous linear maps out of `C0DirectSum 𝕜 X` are determined by their values on
coordinate inclusions. -/
theorem continuousLinearMap_ext {M : Type*} [NormedAddCommGroup M]
    [NormedSpace 𝕜 M] {φ ψ : C0DirectSum 𝕜 X →L[𝕜] M}
    (h : ∀ i (v : X i), φ (single (𝕜 := 𝕜) i v) = ψ (single (𝕜 := 𝕜) i v)) : φ = ψ := by
  ext x
  exact ((hasSum_single x).mapL φ).unique (by simpa only [h] using (hasSum_single x).mapL ψ)

/-- The finite-block projection onto `Finset.range N` maps `C0DirectSum 𝕜 X` onto a block
isometrically equivalent to `PiLp ∞ (fun m : Fin N ↦ X m)`. -/
def finPrefixEquiv (X : ℕ → Type*) [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (N : ℕ) :
    LinearMap.range (projFinset 𝕜 X (Finset.range N)).toLinearMap ≃ₗᵢ[𝕜]
      PiLp ∞ (fun m : Fin N ↦ X m) where
  toFun y := WithLp.toLp ∞ (fun m : Fin N ↦ y.val m)
  invFun v :=
    let z : C0DirectSum 𝕜 X := mk (fun k ↦ if hk : k < N then WithLp.ofLp v ⟨k, hk⟩ else 0) <|
      tendsto_const_nhds.congr' <|
        (eventually_cofinite.2 ((Finset.range N).finite_toSet.subset
          fun k hk ↦ by simpa using hk)).mono
            fun k (hk : k ∉ ((Finset.range N : Finset ℕ) : Set ℕ)) ↦ by
            have hk' : ¬ k < N := by simpa [Finset.mem_range] using hk
            simp [hk']
    ⟨z, ⟨z, by
      ext k
      change (projFinset 𝕜 X (Finset.range N) z) k = z k
      by_cases hk : k < N
      · have hkmem : k ∈ Finset.range N := Finset.mem_range.2 hk
        exact projFinset_apply_mem hkmem z
      · have hkmem : k ∉ Finset.range N := by simpa [Finset.mem_range] using hk
        rw [projFinset_apply_notMem hkmem]
        simp [z, hk]⟩⟩
  left_inv y := by
    obtain ⟨x, hx⟩ := y.property
    ext k
    change (if hk : k < N then y.val k else 0) = y.val k
    by_cases hk : k < N
    · simp [hk]
    · have hkmem : k ∉ Finset.range N := by simpa [Finset.mem_range] using hk
      have hyk : y.val k = 0 := by
        rw [← hx]
        exact projFinset_apply_notMem hkmem x
      simp [hk, hyk]
  right_inv v := by
    ext m
    simp [m.isLt]
  map_add' _ _ := by ext m; rfl
  map_smul' _ _ := by ext m; rfl
  norm_map' y := by
    obtain ⟨x, hx⟩ := y.property
    have hy_zero : ∀ k, ¬ k < N → y.val k = 0 := fun k hk ↦ by
      rw [← hx]
      exact projFinset_apply_notMem (by simpa [Finset.mem_range] using hk) x
    change ‖WithLp.toLp ∞ (fun m : Fin N ↦ y.val m)‖ = ‖y.val‖
    refine le_antisymm ?_ ?_
    · rw [PiLp.norm_eq_ciSup]
      rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨m₀⟩⟩
      · simp
      · have _ : Nonempty (Fin N) := ⟨m₀⟩
        exact ciSup_le fun m ↦ norm_apply_le_norm y.val m
    · refine (norm_le_iff (norm_nonneg _)).2 fun k ↦ ?_
      by_cases hk : k < N
      · exact PiLp.norm_apply_le (WithLp.toLp ∞ (fun m : Fin N ↦ y.val m)) ⟨k, hk⟩
      · simp [hy_zero k hk, norm_nonneg]

/-- Coordinate evaluation of `finPrefixEquiv X N y` at `m : Fin N`. -/
@[simp, grind =]
theorem finPrefixEquiv_apply (X : ℕ → Type*) [∀ i, NormedAddCommGroup (X i)]
    [∀ i, NormedSpace 𝕜 (X i)] (N : ℕ)
    (y : LinearMap.range (projFinset 𝕜 X (Finset.range N)).toLinearMap) (m : Fin N) :
    WithLp.ofLp (finPrefixEquiv (𝕜 := 𝕜) X N y) m = y.val m :=
  (rfl)

end Operators

/-! ### Section 3: Reindexing, splitting, `C₀` identification, and Pełczyński stabilization -/

section Equivs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private theorem norm_eqRec {ι : Type*} {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
    {a b : ι} (h : a = b) (v : X a) : ‖(h ▸ v : X b)‖ = ‖v‖ := by
  subst h; rfl

private theorem eqRec_add {ι : Type*} {X : ι → Type*} [∀ i, Add (X i)]
    {a b : ι} (h : a = b) (u v : X a) : (h ▸ (u + v) : X b) = (h ▸ u) + (h ▸ v) := by
  subst h; rfl

private theorem eqRec_smul {𝕜 ι : Type*} {X : ι → Type*} [∀ i, SMul 𝕜 (X i)]
    {a b : ι} (h : a = b) (c : 𝕜) (v : X a) : (h ▸ (c • v) : X b) = c • (h ▸ v) := by
  subst h; rfl

private theorem eqRec_apply {ι : Type*} {X : ι → Type*} {a b : ι} (h : a = b) (f : ∀ i, X i) :
    (h ▸ f a : X b) = f b := by
  subst h; rfl

private theorem eqRec_congrArg {α β : Type*} {X : β → Type*} (f : α → β) {a b : α} (h : a = b)
    (x : ∀ t, X (f t)) : (congrArg f h ▸ x a : X (f b)) = x b := by
  subst h; rfl

/-- Reindexing linear isometric equivalence `C0DirectSum 𝕜 (fun k ↦ X (e k)) ≃ₗᵢ[𝕜] C0DirectSum 𝕜 X`
induced by a bijection `e : κ ≃ ι`. -/
def congr {ι κ : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] (e : κ ≃ ι) :
    C0DirectSum 𝕜 (fun k ↦ X (e k)) ≃ₗᵢ[𝕜] C0DirectSum 𝕜 X where
  toFun x := mk (fun i ↦ e.apply_symm_apply i ▸ x (e.symm i)) <| by
    have hnorm : (fun i ↦ ‖(e.apply_symm_apply i ▸ x (e.symm i) : X i)‖) =
        fun i ↦ ‖x (e.symm i)‖ := funext fun i ↦ norm_eqRec (e.apply_symm_apply i) _
    rw [hnorm]
    exact x.tendsto_norm_cofinite.comp e.symm.injective.tendsto_cofinite
  invFun y := mk (fun k ↦ y (e k)) (y.tendsto_norm_cofinite.comp e.injective.tendsto_cofinite)
  left_inv x := by
    ext k
    exact eqRec_congrArg e (e.symm_apply_apply k) x
  right_inv y := by
    ext i
    exact eqRec_apply (e.apply_symm_apply i) y
  map_add' x y := by
    ext i
    exact eqRec_add (e.apply_symm_apply i) (x (e.symm i)) (y (e.symm i))
  map_smul' c x := by
    ext i
    exact eqRec_smul (e.apply_symm_apply i) c (x (e.symm i))
  norm_map' x := by
    let z : C0DirectSum 𝕜 X := mk (fun i ↦ e.apply_symm_apply i ▸ x (e.symm i)) <| by
      have hnorm : (fun i ↦ ‖(e.apply_symm_apply i ▸ x (e.symm i) : X i)‖) =
          fun i ↦ ‖x (e.symm i)‖ := funext fun i ↦ norm_eqRec (e.apply_symm_apply i) _
      rw [hnorm]
      exact x.tendsto_norm_cofinite.comp e.symm.injective.tendsto_cofinite
    change ‖z‖ = ‖x‖
    refine le_antisymm ((norm_le_iff (norm_nonneg x)).2 fun i ↦ ?_)
      ((norm_le_iff (norm_nonneg z)).2 fun k ↦ ?_)
    · change ‖(e.apply_symm_apply i ▸ x (e.symm i) : X i)‖ ≤ ‖x‖
      rw [norm_eqRec]
      exact norm_apply_le_norm x (e.symm i)
    · have hzk : z (e k) = x k := eqRec_congrArg e (e.symm_apply_apply k) x
      simpa [hzk] using norm_apply_le_norm z (e k)

/-- Coordinate evaluation of `(congr e).symm y` at index `k`. -/
@[simp, grind =]
theorem congr_symm_apply {ι κ : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] (e : κ ≃ ι)
    (y : C0DirectSum 𝕜 X) (k : κ) :
    (congr (𝕜 := 𝕜) e).symm y k = y (e k) :=
  (rfl)

/-- Coordinate evaluation of `congr e x` at `e k`. -/
@[simp, grind =]
theorem congr_apply_self {ι κ : Type*} {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] (e : κ ≃ ι)
    (x : C0DirectSum 𝕜 (fun k ↦ X (e k))) (k : κ) :
    congr (𝕜 := 𝕜) e x (e k) = x k :=
  eqRec_congrArg e (e.symm_apply_apply k) x

/-- Splitting a $c_0$-direct sum over a disjoint union `ι₁ ⊕ ι₂` as a product. -/
def sumEquivProd {ι₁ ι₂ : Type*} (X : ι₁ ⊕ ι₂ → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] :
    C0DirectSum 𝕜 X ≃ₗᵢ[𝕜]
      C0DirectSum 𝕜 (fun i ↦ X (Sum.inl i)) × C0DirectSum 𝕜 (fun j ↦ X (Sum.inr j)) where
  toFun x :=
    (mk (fun i ↦ x (.inl i)) (x.tendsto_norm_cofinite.comp Sum.inl_injective.tendsto_cofinite),
     mk (fun j ↦ x (.inr j)) (x.tendsto_norm_cofinite.comp Sum.inr_injective.tendsto_cofinite))
  invFun p := mk (fun s ↦ match s with | .inl i => p.1 i | .inr j => p.2 j) <| by
    rw [Filter.tendsto_def]
    intro U hU
    change ((fun s : ι₁ ⊕ ι₂ ↦ ‖match s with | Sum.inl i => p.1 i | Sum.inr j => p.2 j‖) ⁻¹' U) ∈
      cofinite
    rw [Filter.mem_cofinite, ← Set.preimage_compl]
    have hpre :
        ((fun s : ι₁ ⊕ ι₂ ↦ ‖match s with | Sum.inl i => p.1 i | Sum.inr j => p.2 j‖) ⁻¹'
          Uᶜ).Finite :=
      Set.finite_preimage_inl_and_inr.1
        ⟨Filter.mem_cofinite.1 (p.1.tendsto_norm_cofinite hU),
          Filter.mem_cofinite.1 (p.2.tendsto_norm_cofinite hU)⟩
    exact hpre
  left_inv x := by ext (_ | _) <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  norm_map' x := by
    let y₁ : C0DirectSum 𝕜 (fun i ↦ X (Sum.inl i)) :=
      mk (fun i ↦ x (.inl i)) (x.tendsto_norm_cofinite.comp Sum.inl_injective.tendsto_cofinite)
    let y₂ : C0DirectSum 𝕜 (fun j ↦ X (Sum.inr j)) :=
      mk (fun j ↦ x (.inr j)) (x.tendsto_norm_cofinite.comp Sum.inr_injective.tendsto_cofinite)
    change ‖(y₁, y₂)‖ = ‖x‖
    rw [Prod.norm_def]
    refine le_antisymm (max_le ?_ ?_) ((norm_le_iff (by positivity)).2 ?_)
    · exact (norm_le_iff (norm_nonneg x)).2 fun i ↦ norm_apply_le_norm x (.inl i)
    · exact (norm_le_iff (norm_nonneg x)).2 fun j ↦ norm_apply_le_norm x (.inr j)
    · rintro (i | j)
      · exact le_max_of_le_left (norm_apply_le_norm y₁ i)
      · exact le_max_of_le_right (norm_apply_le_norm y₂ j)

/-- First projection coordinate of `sumEquivProd X x` at `i : ι₁`. -/
@[simp, grind =]
theorem sumEquivProd_fst_apply {ι₁ ι₂ : Type*} (X : ι₁ ⊕ ι₂ → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (x : C0DirectSum 𝕜 X) (i : ι₁) :
    (sumEquivProd (𝕜 := 𝕜) X x).1 i = x (Sum.inl i) :=
  (rfl)

/-- Second projection coordinate of `sumEquivProd X x` at `j : ι₂`. -/
@[simp, grind =]
theorem sumEquivProd_snd_apply {ι₁ ι₂ : Type*} (X : ι₁ ⊕ ι₂ → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (x : C0DirectSum 𝕜 X) (j : ι₂) :
    (sumEquivProd (𝕜 := 𝕜) X x).2 j = x (Sum.inr j) :=
  (rfl)

/-- Left-summand coordinate of `(sumEquivProd X).symm p` at `Sum.inl i`. -/
@[simp, grind =]
theorem sumEquivProd_symm_inl {ι₁ ι₂ : Type*} (X : ι₁ ⊕ ι₂ → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (p : C0DirectSum 𝕜 (fun i ↦ X (Sum.inl i)) × C0DirectSum 𝕜 (fun j ↦ X (Sum.inr j)))
    (i : ι₁) :
    (sumEquivProd (𝕜 := 𝕜) X).symm p (Sum.inl i) = p.1 i :=
  (rfl)

/-- Right-summand coordinate of `(sumEquivProd X).symm p` at `Sum.inr j`. -/
@[simp, grind =]
theorem sumEquivProd_symm_inr {ι₁ ι₂ : Type*} (X : ι₁ ⊕ ι₂ → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    (p : C0DirectSum 𝕜 (fun i ↦ X (Sum.inl i)) × C0DirectSum 𝕜 (fun j ↦ X (Sum.inr j)))
    (j : ι₂) :
    (sumEquivProd (𝕜 := 𝕜) X).symm p (Sum.inr j) = p.2 j :=
  (rfl)

/-- Slicewise norms of a $c_0$-direct sum over a product index `ι₁ × ι₂` tend to `0` along
`cofinite`. -/
theorem tendsto_curry {ι₁ ι₂ : Type*} {X : ι₁ × ι₂ → Type*}
    [∀ p, NormedAddCommGroup (X p)] [∀ p, NormedSpace 𝕜 (X p)]
    (x : C0DirectSum 𝕜 X) :
    Tendsto (fun i : ι₁ ↦
      ‖mk (𝕜 := 𝕜) (fun j : ι₂ ↦ x (i, j))
        (x.tendsto_norm_cofinite.comp (Prod.mk_right_injective i).tendsto_cofinite)‖)
      cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hS : {p : ι₁ × ι₂ | ¬‖x p‖ < ε / 2}.Finite :=
    eventually_cofinite.1 <| by
      simpa using (NormedAddGroup.tendsto_nhds_zero.1 x.tendsto_norm_cofinite) (ε / 2) (half_pos hε)
  refine eventually_cofinite.2 ((hS.image Prod.fst).subset fun i hi ↦ ?_)
  by_contra hni
  refine hi ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine ((norm_le_iff (half_pos hε).le).2 fun j ↦ ?_).trans_lt (half_lt_self hε)
  exact not_lt.1 fun h ↦ hni ⟨(i, j), not_lt.2 h.le, rfl⟩

/-- Uncurried norms of a nested $c_0$-direct sum tend to `0` along `cofinite` on `ι₁ × ι₂`. -/
theorem tendsto_uncurry {ι₁ ι₂ : Type*} {X : ι₁ × ι₂ → Type*}
    [∀ p, NormedAddCommGroup (X p)] [∀ p, NormedSpace 𝕜 (X p)]
    (g : C0DirectSum 𝕜 (fun i ↦ C0DirectSum 𝕜 (fun j ↦ X (i, j)))) :
    Tendsto (fun p : ι₁ × ι₂ ↦ ‖g p.1 p.2‖) cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  refine eventually_cofinite.2 ?_
  have hA : {i : ι₁ | ¬‖g i‖ < ε}.Finite :=
    eventually_cofinite.1 <| by
      simpa using (NormedAddGroup.tendsto_nhds_zero.1 g.tendsto_norm_cofinite) ε hε
  have hB (i : ι₁) : {j : ι₂ | ¬‖g i j‖ < ε}.Finite :=
    eventually_cofinite.1 <| by
      simpa using (NormedAddGroup.tendsto_nhds_zero.1 (g i).tendsto_norm_cofinite) ε hε
  refine (hA.prod (hA.biUnion fun i _ ↦ hB i)).subset fun p hp ↦ ?_
  have hp' : ¬‖g p.1 p.2‖ < ε := by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hp
  have h1 : p.1 ∈ {i | ¬‖g i‖ < ε} := fun h ↦ hp' ((norm_apply_le_norm (g p.1) p.2).trans_lt h)
  exact ⟨h1, Set.mem_biUnion h1 hp'⟩

/-- **Currying linear isometric equivalence** identifying
`C0DirectSum 𝕜 X` over `ι₁ × ι₂` with `C0DirectSum 𝕜 (fun i ↦ C0DirectSum 𝕜 (fun j ↦ X (i, j)))`. -/
def curryEquiv {ι₁ ι₂ : Type*} (X : ι₁ × ι₂ → Type*)
    [∀ p, NormedAddCommGroup (X p)] [∀ p, NormedSpace 𝕜 (X p)] :
    C0DirectSum 𝕜 X ≃ₗᵢ[𝕜] C0DirectSum 𝕜 (fun i ↦ C0DirectSum 𝕜 (fun j ↦ X (i, j))) where
  toFun x := mk (fun i ↦ mk (fun j ↦ x (i, j))
    (x.tendsto_norm_cofinite.comp (Prod.mk_right_injective i).tendsto_cofinite)) (tendsto_curry x)
  invFun g := mk (fun p ↦ g p.1 p.2) (tendsto_uncurry g)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    refine le_antisymm ((norm_le_iff (norm_nonneg x)).2 fun i ↦
      (norm_le_iff (norm_nonneg x)).2 fun j ↦ norm_apply_le_norm x (i, j))
      ((norm_le_iff (norm_nonneg _)).2 fun p ↦ ?_)
    exact (norm_apply_le_norm (mk (𝕜 := 𝕜) (fun j ↦ x (p.1, j))
        (x.tendsto_norm_cofinite.comp (Prod.mk_right_injective p.1).tendsto_cofinite)) p.2).trans
      (norm_apply_le_norm (mk (𝕜 := 𝕜) (fun i ↦ mk (𝕜 := 𝕜) (fun j ↦ x (i, j)) _)
        (tendsto_curry x)) p.1)

/-- Nested coordinate evaluation of `curryEquiv X x` at `(i, j)`. -/
@[simp, grind =]
theorem curryEquiv_apply_apply {ι₁ ι₂ : Type*} (X : ι₁ × ι₂ → Type*)
    [∀ p, NormedAddCommGroup (X p)] [∀ p, NormedSpace 𝕜 (X p)]
    (x : C0DirectSum 𝕜 X) (i : ι₁) (j : ι₂) :
    curryEquiv (𝕜 := 𝕜) X x i j = x (i, j) :=
  (rfl)

/-- Coordinate evaluation of `(curryEquiv X).symm g` at `p : ι₁ × ι₂`. -/
@[simp, grind =]
theorem curryEquiv_symm_apply {ι₁ ι₂ : Type*} (X : ι₁ × ι₂ → Type*)
    [∀ p, NormedAddCommGroup (X p)] [∀ p, NormedSpace 𝕜 (X p)]
    (g : C0DirectSum 𝕜 (fun i ↦ C0DirectSum 𝕜 (fun j ↦ X (i, j)))) (p : ι₁ × ι₂) :
    (curryEquiv (𝕜 := 𝕜) X).symm g p = g p.1 p.2 :=
  (rfl)

/-- **Pełczyński $c_0$-stabilization** reindexing a countable $c_0$-direct sum of copies of
`C0DirectSum 𝕜 X` via `Nat.pairEquiv`. -/
def natProdStabilizeEquiv (X : ℕ → Type*) [∀ n, NormedAddCommGroup (X n)]
    [∀ n, NormedSpace 𝕜 (X n)] :
    C0DirectSum 𝕜 (fun _ : ℕ ↦ C0DirectSum 𝕜 X) ≃ₗᵢ[𝕜]
      C0DirectSum 𝕜 (fun n : ℕ ↦ X (Nat.pairEquiv.symm n).2) :=
  ((curryEquiv (𝕜 := 𝕜) (fun p : ℕ × ℕ ↦ X p.2)).symm.trans
    (congr (𝕜 := 𝕜) (X := fun p : ℕ × ℕ ↦ X p.2) Nat.pairEquiv.symm).symm)

/-- **Pełczyński $c_0$-stabilization for constant fibers** identifying
`C0DirectSum 𝕜 (fun _ : ℕ ↦ C0DirectSum 𝕜 (fun _ : ℕ ↦ E))` isometrically with
`C0DirectSum 𝕜 (fun _ : ℕ ↦ E)`. -/
def natStabilizeEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    C0DirectSum 𝕜 (fun _ : ℕ ↦ C0DirectSum 𝕜 (fun _ : ℕ ↦ E)) ≃ₗᵢ[𝕜]
      C0DirectSum 𝕜 (fun _ : ℕ ↦ E) :=
  natProdStabilizeEquiv (𝕜 := 𝕜) (fun _ : ℕ ↦ E)

/-- Canonical linear isometric equivalence between `C0DirectSum 𝕜 (fun _ : ι ↦ E)` on a discrete
space `ι` and `C₀(ι, E)`. -/
def equivZeroAtInfty (ι E : Type*) [TopologicalSpace ι] [DiscreteTopology ι]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    C0DirectSum 𝕜 (fun _ : ι ↦ E) ≃ₗᵢ[𝕜] C₀(ι, E) where
  toFun x := ZeroAtInftyContinuousMap.mkOfDiscrete x <|
    NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦ by
      simpa using (NormedAddGroup.tendsto_nhds_zero.1 x.tendsto_norm_cofinite) ε hε
  invFun f := mk f <| by
    simpa only [norm_zero] using f.tendsto_cofinite.norm
  left_inv x := by ext i; simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  right_inv f := by ext i; simp
  map_add' _ _ := by ext i; simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  map_smul' _ _ := by ext i; simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  norm_map' x := by
    let h0 : Tendsto (x : ι → E) cofinite (𝓝 0) :=
      NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦ by
        simpa using (NormedAddGroup.tendsto_nhds_zero.1 x.tendsto_norm_cofinite) ε hε
    let g : C₀(ι, E) := ZeroAtInftyContinuousMap.mkOfDiscrete x h0
    change ‖g‖ = ‖x‖
    refine le_antisymm ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).2 fun i ↦ ?_)
      ((norm_le_iff (norm_nonneg g)).2 fun i ↦ ?_)
    · have hgi : g i = x i := congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete (x : ι → E) h0) i
      rw [hgi]
      exact norm_apply_le_norm x i
    · have hgi : g i = x i := congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete (x : ι → E) h0) i
      rw [← hgi]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm g i

/-- Pointwise value of `equivZeroAtInfty ι E x` at `i : ι`. -/
@[simp, grind =]
theorem equivZeroAtInfty_apply {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : C0DirectSum 𝕜 (fun _ : ι ↦ E)) (i : ι) :
    equivZeroAtInfty (𝕜 := 𝕜) ι E x i = x i := by
  change (ZeroAtInftyContinuousMap.mkOfDiscrete x _) i = x i
  simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Coordinate value of `(equivZeroAtInfty ι E).symm f` at `i : ι`. -/
@[simp, grind =]
theorem equivZeroAtInfty_symm_apply {ι E : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : C₀(ι, E)) (i : ι) :
    (equivZeroAtInfty (𝕜 := 𝕜) ι E).symm f i = f i :=
  (rfl)

variable (𝕜) in
/-- Canonical linear isometric equivalence `C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) ≃ₗᵢ[𝕜] C₀(ℕ, 𝕜)`. -/
def equivZeroAtInftyNat :
    C0DirectSum 𝕜 (fun _ : ℕ ↦ 𝕜) ≃ₗᵢ[𝕜] C₀(ℕ, 𝕜) :=
  equivZeroAtInfty ℕ 𝕜

/-- Head-and-tail linear isometric equivalence splitting `C0DirectSum 𝕜 (fun _ : ℕ ↦ Z)` into
`Z × C0DirectSum 𝕜 (fun _ : ℕ ↦ Z)`. -/
def pelczynskiHeadSplitEquiv (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    C0DirectSum 𝕜 (fun _ : ℕ ↦ Z) ≃ₗᵢ[𝕜] Z × C0DirectSum 𝕜 (fun _ : ℕ ↦ Z) where
  toFun f := (f 0, mk (fun n ↦ f (n + 1))
    (f.tendsto_norm_cofinite.comp (add_left_injective 1).tendsto_cofinite))
  invFun p := mk (Nat.rec p.1 (fun n _ ↦ p.2 n)) <| by
    rw [Nat.cofinite_eq_atTop]
    exact (tendsto_add_atTop_iff_nat 1).1 (Nat.cofinite_eq_atTop ▸ p.2.tendsto_norm_cofinite)
  left_inv f := by ext n; cases n <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  norm_map' f := by
    let tail : C0DirectSum 𝕜 (fun _ : ℕ ↦ Z) :=
      mk (fun n ↦ f (n + 1))
        (f.tendsto_norm_cofinite.comp (add_left_injective 1).tendsto_cofinite)
    change ‖(f 0, tail)‖ = ‖f‖
    rw [Prod.norm_def]
    refine le_antisymm (max_le (norm_apply_le_norm f 0)
        ((norm_le_iff (norm_nonneg f)).2 fun n ↦ norm_apply_le_norm f (n + 1)))
      ((norm_le_iff (by positivity)).2 fun n ↦ ?_)
    cases n with
    | zero => exact le_max_left _ _
    | succ k => exact le_max_of_le_right (norm_apply_le_norm tail k)

/-- Coordinatewise continuous linear map on `C0DirectSum 𝕜 (fun _ : ι ↦ -)` induced by
`T : E →L[𝕜] F`. -/
def mapCLM (ι : Type*) {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) :
    C0DirectSum 𝕜 (fun _ : ι ↦ E) →L[𝕜] C0DirectSum 𝕜 (fun _ : ι ↦ F) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mk (fun i ↦ T (f i)) <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ T.le_opNorm (f i))
          (by simpa using f.tendsto_norm_cofinite.const_mul ‖T‖)
      map_add' := fun f₁ f₂ ↦ by ext i; exact T.map_add (f₁ i) (f₂ i)
      map_smul' := fun c f ↦ by ext i; exact T.map_smul c (f i) }
    ‖T‖ fun f ↦ (norm_le_iff (mul_nonneg (norm_nonneg T) (norm_nonneg f))).2 fun i ↦
      (T.le_opNorm (f i)).trans (mul_le_mul_of_nonneg_left (norm_apply_le_norm f i) (norm_nonneg T))

/-- Coordinate evaluation of `mapCLM ι T f` at index `i`. -/
@[simp, grind =]
theorem mapCLM_apply (ι : Type*) {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    (f : C0DirectSum 𝕜 (fun _ : ι ↦ E)) (i : ι) :
    mapCLM (𝕜 := 𝕜) ι T f i = T (f i) :=
  (rfl)

/-- Coordinatewise continuous linear equivalence on `C0DirectSum 𝕜 (fun _ : ι ↦ -)`. -/
def mapCLE (ι : Type*) {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) :
    C0DirectSum 𝕜 (fun _ : ι ↦ E) ≃L[𝕜] C0DirectSum 𝕜 (fun _ : ι ↦ F) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (mapCLM ι e.toContinuousLinearMap) (mapCLM ι e.symm.toContinuousLinearMap)
    (by ext g i; simp) (by ext f i; simp)

/-- Coordinate evaluation of `mapCLE ι e f` at index `i`. -/
@[simp, grind =]
theorem mapCLE_apply (ι : Type*) {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F)
    (f : C0DirectSum 𝕜 (fun _ : ι ↦ E)) (i : ι) :
    mapCLE (𝕜 := 𝕜) ι e f i = e (f i) :=
  (rfl)

/-- Coordinate evaluation of `(mapCLE ι e).symm g` at index `i`. -/
@[simp, grind =]
theorem mapCLE_symm_apply (ι : Type*) {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F)
    (g : C0DirectSum 𝕜 (fun _ : ι ↦ F)) (i : ι) :
    (mapCLE (𝕜 := 𝕜) ι e).symm g i = e.symm (g i) :=
  (rfl)

/-- Codomain-product linear isometric equivalence for `C0DirectSum`. -/
def prodCodomainEquiv (ι E F : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    C0DirectSum 𝕜 (fun _ : ι ↦ E × F) ≃ₗᵢ[𝕜]
      C0DirectSum 𝕜 (fun _ : ι ↦ E) × C0DirectSum 𝕜 (fun _ : ι ↦ F) where
  toFun f :=
    (mk (fun i ↦ (f i).1) (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun i ↦ le_max_left ‖(f i).1‖ ‖(f i).2‖) f.tendsto_norm_cofinite),
     mk (fun i ↦ (f i).2) (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun i ↦ le_max_right ‖(f i).1‖ ‖(f i).2‖) f.tendsto_norm_cofinite))
  invFun p := mk (fun i ↦ (p.1 i, p.2 i)) <| by
    have hsum : Tendsto (fun i ↦ ‖p.1 i‖ + ‖p.2 i‖) cofinite (𝓝 0) := by
      simpa using p.1.tendsto_norm_cofinite.add p.2.tendsto_norm_cofinite
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))) hsum
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  norm_map' f := by
    rw [Prod.norm_def]
    refine le_antisymm (max_le
        ((norm_le_iff (norm_nonneg f)).2 fun i ↦
          (le_max_left ‖(f i).1‖ ‖(f i).2‖).trans (norm_apply_le_norm f i))
        ((norm_le_iff (norm_nonneg f)).2 fun i ↦
          (le_max_right ‖(f i).1‖ ‖(f i).2‖).trans (norm_apply_le_norm f i)))
      ((norm_le_iff (by positivity)).2 fun i ↦ max_le
        (le_max_of_le_left (norm_apply_le_norm
          (mk (𝕜 := 𝕜) (fun j ↦ (f j).1) (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun j ↦ le_max_left ‖(f j).1‖ ‖(f j).2‖) f.tendsto_norm_cofinite)) i))
        (le_max_of_le_right (norm_apply_le_norm
          (mk (𝕜 := 𝕜) (fun j ↦ (f j).2) (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun j ↦ le_max_right ‖(f j).1‖ ‖(f j).2‖) f.tendsto_norm_cofinite)) i)))

/-- **Pełczyński's decomposition theorem for $c_0$-stable spaces**: if `X` and `Y` embed
complementably into each other and `Y ≃L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ Y)`, then
`Nonempty (X ≃L[𝕜] Y)`. -/
theorem nonempty_continuousLinearEquiv_of_c0_pelczynski {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hXY : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 X Y)
    (hYX : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 Y X)
    (hStab : Nonempty (Y ≃L[𝕜] C0DirectSum 𝕜 (fun _ : ℕ ↦ Y))) :
    Nonempty (X ≃L[𝕜] Y) := by
  obtain ⟨_, _, -, ⟨eY⟩⟩ := hXY.exists_continuousLinearEquiv_prod
  obtain ⟨_, _, -, ⟨eX⟩⟩ := hYX.exists_continuousLinearEquiv_prod
  obtain ⟨eStab⟩ := hStab
  let eLY_XA := (mapCLE (𝕜 := 𝕜) ℕ eY).trans
    (prodCodomainEquiv (𝕜 := 𝕜) ℕ X _).toContinuousLinearEquiv
  let absorbR : Y ≃L[𝕜] X × Y :=
    eStab.trans <| eLY_XA.trans <|
      (((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) X).toContinuousLinearEquiv).prodCongr
        (ContinuousLinearEquiv.refl 𝕜 _)).trans <|
        (ContinuousLinearEquiv.prodAssoc 𝕜 X _ _).trans <|
          (ContinuousLinearEquiv.refl 𝕜 X).prodCongr (eLY_XA.symm.trans eStab.symm)
  let absorbL : X ≃L[𝕜] X × Y :=
    eX.trans <| (eStab.prodCongr (ContinuousLinearEquiv.refl 𝕜 _)).trans <|
      (((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Y).toContinuousLinearEquiv).prodCongr
        (ContinuousLinearEquiv.refl 𝕜 _)).trans <|
        (ContinuousLinearEquiv.prodAssoc 𝕜 Y _ _).trans <|
          ((ContinuousLinearEquiv.refl 𝕜 Y).prodCongr
            (ContinuousLinearEquiv.prodComm 𝕜 _ _)).trans <|
            (ContinuousLinearEquiv.prodAssoc 𝕜 Y _ _).symm.trans <|
              eX.symm.prodCongr eStab.symm
  exact ⟨absorbL.trans absorbR.symm⟩

end Equivs

end C0DirectSum

end

