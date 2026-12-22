module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.InnerProductSpace.NumericalRange
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Column Operators, Joint Numerical Ranges, and Maximal Numerical Ranges

For a finite family `A : ι → H →L[ℂ] H` of continuous linear operators on a complex normed inner
product space `H`, this module develops the column operator `ContinuousLinearMap.columnOp` into the
`ℓ²`-direct sum `PiLp 2 (fun _ : ι ↦ H)`, the joint numerical range `W(A) ⊆ EuclideanSpace ℂ ι`,
the joint maximal numerical range `W₀(A) ⊆ EuclideanSpace ℂ ι`, and (when `H` is complete) the
norm-attaining joint numerical range `𝒱(A) ⊆ EuclideanSpace ℂ ι`, proved under standard Lean
axioms.

We establish the Hilbert-space `C*` norm identity `‖columnOp A‖² = ‖∑ j, (A j).adjoint ∘L A j‖`,
the unit-vector norm-attainment characterization, the orthogonal-projection compression identity
for `𝒱(A)`, isometric conjugation invariance and affine covariance, closedness, boundedness,
compactness, and nonemptiness of `W₀(A)`, coincidence `𝒱(A) = W₀(A)` both on finite-dimensional
spaces and for tuples of compact operators on arbitrary complete Hilbert spaces, and
finite-dimensional real `σ`-convexity (`Convex.tsum_mem`) without closedness or boundedness
assumptions.

## Main declarations

- `Convex.tsum_mem`: finite-dimensional real `σ`-convexity for arbitrary convex subsets.
- `ContinuousLinearMap.columnOp`, `ContinuousLinearMap.adjoint_columnOp_comp_self`,
  `ContinuousLinearMap.norm_columnOp_sq`, `ContinuousLinearMap.norm_columnOp_eq_sqrt`,
  `ContinuousLinearMap.norm_columnOp_eq_rpow`,
  `ContinuousLinearMap.norm_columnOp_apply_eq_norm_iff`: column operator, `C*` norm identities,
  and unit-vector norm attainment.
- `ContinuousLinearMap.jointNumericalRange`, `ContinuousLinearMap.jointMaximalNumericalRange`,
  `ContinuousLinearMap.normAttainingNumericalRange`: joint, maximal, and norm-attaining numerical
  ranges in `EuclideanSpace ℂ ι`.
- `ContinuousLinearMap.normAttainingNumericalRange_eq_jointNumericalRange_compression`:
  compression of `𝒱(A)` to the maximal-eigenvalue eigenspace of `∑ j, (A j).adjoint ∘L A j`.
- `ContinuousLinearMap.isCompact_jointMaximalNumericalRange`,
  `ContinuousLinearMap.jointMaximalNumericalRange_nonempty`,
  `ContinuousLinearMap.normAttainingNumericalRange_eq_jointMaximalNumericalRange`,
  `ContinuousLinearMap.normAttainingNumericalRange_eq_jointMaximalNumericalRange_of_compact`
  : compactness and nonemptiness of `W₀(A)`, and coincidence `𝒱(A) = W₀(A)` in finite dimensions
  and for compact operator tuples.

## References

* Priyanka Grover, Sushil Singla, *A distance formula for tuples of operators*, arXiv:2206.01503
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate

/-! ### Finite-Dimensional Real `σ`-Convexity -/

namespace Convex

universe u

private lemma hasSum_zero_submodule_restrict {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Submodule ℝ E) {s : ℕ → ℝ} {z : ℕ → E}
    (hzW : ∀ n, s n ≠ 0 → z n ∈ W) (hsum : HasSum (fun n ↦ s n • z n) 0) :
    HasSum (fun n ↦ s n • (if h : s n ≠ 0 then (⟨z n, hzW n h⟩ : W) else 0)) (0 : W) := by
  classical
  change Tendsto _ atTop (𝓝 _) at hsum ⊢
  rw [Metric.tendsto_nhds] at hsum ⊢
  intro ε hε
  filter_upwards [hsum ε hε] with F hF
  have hcoe : (↑(∑ n ∈ F, s n • (if h : s n ≠ 0 then (⟨z n, hzW n h⟩ : W) else 0)) : E) =
      ∑ n ∈ F, s n • z n := by
    rw [← Submodule.coe_subtype, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  rw [dist_zero_right, ← Submodule.norm_coe, hcoe]
  rwa [dist_zero_right] at hF

private lemma zero_mem_of_hasSum_zero :
    ∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d → ∀ {Y : Set E}, Convex ℝ Y → ∀ {s : ℕ → ℝ} {z : ℕ → E},
        (∀ n, 0 ≤ s n) → HasSum s 1 → (∀ n, s n ≠ 0 → z n ∈ Y) →
        HasSum (fun n ↦ s n • z n) 0 → (0 : E) ∈ Y := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro E _ _ _ hd Y hY s z hs_nonneg hs_sum hz hz_sum
    classical
    by_contra h0_not_mem
    have ⟨n₀, hn₀⟩ : ∃ n, s n ≠ 0 := by
      by_contra hall; push Not at hall; have h1 := hs_sum.tsum_eq; simp [hall] at h1
    set y₀ : E := z n₀
    have hy₀ : y₀ ∈ Y := hz n₀ hn₀
    set D : Submodule ℝ E := (affineSpan ℝ Y).direction
    have hd_mem : ∀ n, s n • z n - s n • y₀ ∈ D := fun n ↦
      if hsn : s n = 0 then by simp [hsn]
      else smul_sub (s n) (z n) y₀ ▸ D.smul_mem (s n)
        (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Y (hz n hsn))
          (subset_affineSpan ℝ Y hy₀))
    have hd_tendsto : Tendsto (fun F : Finset ℕ ↦ ∑ n ∈ F, (s n • z n - s n • y₀)) atTop
        (𝓝 (-y₀)) := by
      have h := hz_sum.sub (hs_sum.smul_const y₀)
      rw [zero_sub, one_smul] at h
      exact h
    have hneg_y₀ : -y₀ ∈ D := D.isClosed_of_finiteDimensional.mem_of_tendsto hd_tendsto
      (Filter.Eventually.of_forall fun F ↦ D.sum_mem fun n _ ↦ hd_mem n)
    have h0_aff : (0 : E) ∈ affineSpan ℝ Y := by
      simpa using AffineSubspace.vadd_mem_of_mem_direction hneg_y₀ (subset_affineSpan ℝ Y hy₀)
    have hY_sub : Y ⊆ (D : Set E) := fun y hy ↦ by
      simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Y hy) h0_aff
    rcases lt_or_eq_of_le (Submodule.finrank_le D) with hD_lt | hD_eq
    · exact h0_not_mem <| ih (Module.finrank ℝ D) (hd ▸ hD_lt) rfl
        (hY.linear_preimage D.subtype) hs_nonneg hs_sum
        (z := fun n ↦ if h : s n ≠ 0 then ⟨z n, hY_sub (hz n h)⟩ else 0)
        (fun n h ↦ by change _ ∈ Y; split_ifs; exact hz n h)
        (hasSum_zero_submodule_restrict D (fun n h ↦ hY_sub (hz n h)) hz_sum)
    · have haff_top : affineSpan ℝ Y = ⊤ :=
        (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨y₀, subset_affineSpan ℝ Y hy₀⟩).mp
          (Submodule.eq_top_of_finrank_eq hD_eq)
      obtain ⟨f, hf_ne, hf_le⟩ := geometric_hahn_banach_of_nonempty_interior_point hY
        (fun h ↦ h0_not_mem (interior_subset h))
        (hY.interior_nonempty_iff_affineSpan_eq_top.mpr haff_top)
      set g : E →L[ℝ] ℝ := -f
      have hg_nn : ∀ y ∈ Y, 0 ≤ g y := fun y hy ↦ by
        have h := hf_le y hy; simp only [map_zero] at h; simpa [g] using h
      have hg_sum : HasSum (fun n ↦ s n * g (z n)) 0 := by
        simpa [map_smul, smul_eq_mul] using g.hasSum hz_sum
      have hterm_nn : ∀ n, 0 ≤ s n * g (z n) := fun n ↦
        if hsn : s n = 0 then by simp [hsn] else mul_nonneg (hs_nonneg n) (hg_nn _ (hz n hsn))
      have hz_ker : ∀ n, s n ≠ 0 → z n ∈ LinearMap.ker g.toLinearMap := fun n hsn ↦ by
        have hle0 : s n * g (z n) ≤ 0 := by
          simpa using sum_le_hasSum ({n} : Finset ℕ) (fun k _ ↦ hterm_nn k) hg_sum
        exact LinearMap.mem_ker.mpr
          ((mul_eq_zero.mp (le_antisymm hle0 (hterm_nn n))).resolve_left hsn)
      set K : Submodule ℝ E := LinearMap.ker g.toLinearMap
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp (neg_ne_zero.mpr hf_ne : g ≠ 0)
      have hK_ne : K ≠ ⊤ := fun htop ↦
        hv (LinearMap.mem_ker.mp (show v ∈ K by rw [htop]; trivial))
      exact h0_not_mem <| ih (Module.finrank ℝ K) (hd ▸ Submodule.finrank_lt hK_ne) rfl
        (hY.linear_preimage K.subtype) hs_nonneg hs_sum
        (z := fun n ↦ if h : s n ≠ 0 then ⟨z n, hz_ker n h⟩ else 0)
        (fun n h ↦ by change _ ∈ Y; split_ifs; exact hz n h)
        (hasSum_zero_submodule_restrict K hz_ker hz_sum)

/-- **Finite-dimensional `σ`-convexity**: in a finite-dimensional real normed space `E`, every
convex set `X` (closed or not) is closed under summable countable convex combinations
`∑' n, s n • z n` with `0 ≤ s n`, `HasSum s 1`, and `z n ∈ X` whenever `s n ≠ 0`. -/
theorem tsum_mem {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} (hX : Convex ℝ X) {s : ℕ → ℝ} {z : ℕ → E}
    (hs_nonneg : ∀ n, 0 ≤ s n) (hs_sum : HasSum s 1) (hz : ∀ n, s n ≠ 0 → z n ∈ X)
    (hsum : Summable fun n ↦ s n • z n) : (∑' n, s n • z n) ∈ X := by
  let w : E := ∑' n, s n • z n
  let Y : Set E := {y | y + w ∈ X}
  have hY : Convex ℝ Y := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    have hw : a • y₁ + b • y₂ + w = a • (y₁ + w) + b • (y₂ + w) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    change a • y₁ + b • y₂ + w ∈ X; rw [hw]; exact hX hy₁ hy₂ ha hb hab
  have hsum0 : HasSum (fun n ↦ s n • (z n - w)) 0 := by
    simpa [smul_sub, w] using hsum.hasSum.sub (hs_sum.smul_const w)
  have h0Y := zero_mem_of_hasSum_zero (Module.finrank ℝ E) rfl hY hs_nonneg hs_sum
    (fun n hsn ↦ by change z n - w + w ∈ X; simpa using hz n hsn) hsum0
  simpa [Y, w] using h0Y

end Convex

namespace ContinuousLinearMap

/-! ### Column Operators and Hilbert-Space Norm Attainment -/

section ColumnOpBasic

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The *column operator* associated with `A : ι → H →L[ℂ] H`, sending `x` to
`WithLp.toLp 2 (fun j ↦ A j x)` in `PiLp 2 (fun _ : ι ↦ H)`. -/
noncomputable def columnOp (A : ι → H →L[ℂ] H) : H →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  LinearMap.mkContinuous
    ((WithLp.linearEquiv 2 ℂ (ι → H)).symm.toLinearMap.comp
      (LinearMap.pi fun j ↦ (A j).toLinearMap))
    (∑ j, ‖A j‖) fun x ↦ by
      classical
      have hsum : WithLp.toLp 2 (fun j ↦ A j x) = ∑ j, PiLp.single 2 j (A j x) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      change ‖WithLp.toLp 2 (fun j ↦ A j x)‖ ≤ (∑ j, ‖A j‖) * ‖x‖
      rw [hsum, Finset.sum_mul]
      exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [PiLp.norm_single]; exact (A j).le_opNorm x

theorem columnOp_def (A : ι → H →L[ℂ] H) :
    (columnOp A : H → PiLp 2 (fun _ : ι ↦ H)) = fun x ↦ WithLp.toLp 2 (fun j ↦ A j x) := by rfl

theorem columnOp_apply_eq (A : ι → H →L[ℂ] H) (x : H) :
    columnOp A x = WithLp.toLp 2 (fun j ↦ A j x) := by rfl

@[simp, grind =] theorem columnOp_apply (A : ι → H →L[ℂ] H) (x : H) (j : ι) :
    (columnOp A x) j = A j x := by rfl

/-- Pointwise squared `ℓ²` norm: `‖columnOp A x‖ ^ 2 = ∑ j, ‖A j x‖ ^ 2`. -/
theorem norm_columnOp_apply_sq (A : ι → H →L[ℂ] H) (x : H) :
    ‖columnOp A x‖ ^ 2 = ∑ j, ‖A j x‖ ^ 2 := PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ H) (columnOp A x)

/-- Inner product of `columnOp A x` with `y : PiLp 2 (fun _ : ι ↦ H)`. -/
theorem inner_columnOp_apply (A : ι → H →L[ℂ] H) (x : H) (y : PiLp 2 (fun _ : ι ↦ H)) :
    ⟪columnOp A x, y⟫_ℂ = ∑ j, ⟪A j x, y j⟫_ℂ := by rw [PiLp.inner_apply]; rfl

/-- The column operator of the zero operator tuple is zero. -/
@[simp] theorem columnOp_zero : columnOp (0 : ι → H →L[ℂ] H) = 0 := by ext x : 1; ext j; simp

/-- Addition of operator tuples corresponds to addition of column operators. -/
theorem columnOp_add (A B : ι → H →L[ℂ] H) : columnOp (A + B) = columnOp A + columnOp B := by
  ext x : 1; ext j; simp

/-- Subtraction of operator tuples corresponds to subtraction of column operators. -/
theorem columnOp_sub (A B : ι → H →L[ℂ] H) : columnOp (A - B) = columnOp A - columnOp B := by
  ext x : 1; ext j; simp

/-- Scalar multiplication of operator tuples commutes with `columnOp`. -/
theorem columnOp_smul (c : ℂ) (A : ι → H →L[ℂ] H) : columnOp (c • A) = c • columnOp A := by
  ext x : 1; ext j; simp

end ColumnOpBasic

section ColumnOpHilbert

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a complete complex Hilbert space, `(columnOp A).adjoint ∘L columnOp A` equals
`∑ j, (A j).adjoint ∘L A j`. -/
theorem adjoint_columnOp_comp_self (A : ι → H →L[ℂ] H) :
    (columnOp A).adjoint ∘L columnOp A = ∑ j, (A j).adjoint ∘L A j := by
  ext y; refine ext_inner_left ℂ fun x ↦ ?_
  rw [comp_apply, adjoint_inner_right, inner_columnOp_apply, sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [comp_apply, adjoint_inner_right, columnOp_apply]

/-- Hilbert-space `C*` norm identity `‖columnOp A‖ ^ 2 = ‖∑ j, (A j).adjoint ∘L A j‖`. -/
theorem norm_columnOp_sq (A : ι → H →L[ℂ] H) :
    ‖columnOp A‖ ^ 2 = ‖∑ j, (A j).adjoint ∘L A j‖ := by
  rw [← adjoint_columnOp_comp_self, norm_adjoint_comp_self, sq]

/-- Square-root formula `‖columnOp A‖ = Real.sqrt ‖∑ j, (A j).adjoint ∘L A j‖`. -/
theorem norm_columnOp_eq_sqrt (A : ι → H →L[ℂ] H) :
    ‖columnOp A‖ = Real.sqrt ‖∑ j, (A j).adjoint ∘L A j‖ := by
  rw [← norm_columnOp_sq, Real.sqrt_sq (norm_nonneg (columnOp A))]

/-- Fractional-power formula `‖columnOp A‖ = ‖∑ j, (A j).adjoint ∘L A j‖ ^ (1 / 2 : ℝ)`. -/
theorem norm_columnOp_eq_rpow (A : ι → H →L[ℂ] H) :
    ‖columnOp A‖ = ‖∑ j, (A j).adjoint ∘L A j‖ ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, norm_columnOp_eq_sqrt]

private lemma norm_adjoint_comp_self_sub_smul_sq_le (T : H →L[ℂ] PiLp 2 (fun _ : ι ↦ H))
    {u : H} (hu : ‖u‖ = 1) :
    ‖(T.adjoint ∘L T) u - ((‖T‖ ^ 2 : ℝ) : ℂ) • u‖ ^ 2 ≤
      2 * ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T u‖ ^ 2) := by
  set y : H := (T.adjoint ∘L T) u
  set c : ℝ := ‖T‖ ^ 2
  have hy_le : ‖y‖ ≤ c :=
    ((T.adjoint ∘L T).le_opNorm u).trans_eq (by rw [norm_adjoint_comp_self, hu, mul_one, ← sq])
  have hinner : ⟪u, y⟫_ℂ = ((‖T u‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [y]
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hyu : RCLike.re ⟪y, (c : ℂ) • u⟫_ℂ = c * ‖T u‖ ^ 2 := by
    have hyu' : ⟪y, u⟫_ℂ = ((‖T u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm (𝕜 := ℂ) y u, hinner, Complex.conj_ofReal]
    rw [inner_smul_right, hyu', RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsub := @norm_sub_sq ℂ H _ _ _ y ((c : ℂ) • u)
  rw [hyu, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hu,
    mul_one] at hsub
  nlinarith [norm_nonneg y, sq_nonneg c]

/-- A unit vector `x : H` (`‖x‖ = 1`) attains `‖columnOp A‖` if and only if
`(∑ j, (A j).adjoint ∘L A j) x = (‖columnOp A‖ ^ 2 : ℂ) • x`. -/
theorem norm_columnOp_apply_eq_norm_iff {A : ι → H →L[ℂ] H} {x : H} (hx : ‖x‖ = 1) :
    ‖columnOp A x‖ = ‖columnOp A‖ ↔
      (∑ j, (A j).adjoint ∘L A j) x = ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • x := by
  set T := columnOp A
  rw [← adjoint_columnOp_comp_self]
  refine ⟨fun hnorm ↦ ?_, fun heig ↦ ?_⟩
  · have hle := norm_adjoint_comp_self_sub_smul_sq_le T hx
    rw [hnorm, sub_self, mul_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))))
  · have h := congrArg (⟪x, ·⟫_ℂ) heig
    have hinner : ⟪x, (T.adjoint ∘L T) x⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
      rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hinner, inner_smul_right, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow,
      mul_one] at h
    have hsq : ‖T x‖ ^ 2 = ‖T‖ ^ 2 := by exact_mod_cast h
    nlinarith [norm_nonneg (T x), norm_nonneg T]

end ColumnOpHilbert

/-! ### Joint, Maximal, and Norm-Attaining Numerical Ranges -/

section JointNumericalRangeGen

variable {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private noncomputable def unitVec (x : H) : H := ((‖x‖ : ℂ)⁻¹) • x

private lemma norm_unitVec {x : H} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  dsimp only [unitVec]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma tendsto_toLp_iff_coord {f : ℕ → ι → ℂ} {w : EuclideanSpace ℂ ι} :
    Tendsto (fun n ↦ WithLp.toLp 2 (f n)) atTop (𝓝 w) ↔
      ∀ j, Tendsto (fun n ↦ f n j) atTop (𝓝 (w j)) :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ ℂ)
  ⟨fun h j ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) j).continuousAt.tendsto.comp h,
    fun h ↦ (show w = e.symm w.ofLp from rfl) ▸
      e.symm.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)⟩

/-- The *joint numerical range* `W(A) ⊆ EuclideanSpace ℂ ι` of `A : ι → H →L[ℂ] H`. -/
def jointNumericalRange (A : ι → H →L[ℂ] H) : Set (EuclideanSpace ℂ ι) :=
  {w | ∃ x : H, ‖x‖ = 1 ∧ ∀ j, w j = ⟪x, A j x⟫_ℂ}

theorem jointNumericalRange_def (A : ι → H →L[ℂ] H) :
    jointNumericalRange A = {w | ∃ x : H, ‖x‖ = 1 ∧ ∀ j, w j = ⟪x, A j x⟫_ℂ} := by rfl

@[simp, grind =] theorem mem_jointNumericalRange_iff {A : ι → H →L[ℂ] H} {w : EuclideanSpace ℂ ι} :
    w ∈ jointNumericalRange A ↔ ∃ x : H, ‖x‖ = 1 ∧ ∀ j, w j = ⟪x, A j x⟫_ℂ := by rfl

/-- Scalar-shift covariance `W(A + c • id) = (· + c) '' W(A)`. -/
theorem jointNumericalRange_add_smul_id (A : ι → H →L[ℂ] H) (c : EuclideanSpace ℂ ι) :
    jointNumericalRange (fun j ↦ A j + c j • ContinuousLinearMap.id ℂ H) =
      (· + c) '' jointNumericalRange A := by
  ext w; simp only [mem_jointNumericalRange_iff, add_apply, smul_apply, id_apply, inner_add_right,
    inner_smul_right, Set.mem_image]
  refine ⟨fun ⟨x, hx, hw⟩ ↦ ⟨WithLp.toLp 2 (fun j ↦ ⟪x, A j x⟫_ℂ), ⟨x, hx, fun _ ↦ rfl⟩, ?_⟩,
    fun ⟨v, ⟨x, hx, hv⟩, hvc⟩ ↦ ⟨x, hx, fun j ↦ ?_⟩⟩
  · ext j; rw [PiLp.add_apply, hw j, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow,
      mul_one]
  · rw [← hvc, PiLp.add_apply, hv j, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow,
      mul_one]

/-- Scalar-subtraction covariance `W(A - c • id) = (· - c) '' W(A)`. -/
theorem jointNumericalRange_sub_smul_id (A : ι → H →L[ℂ] H) (c : EuclideanSpace ℂ ι) :
    jointNumericalRange (fun j ↦ A j - c j • ContinuousLinearMap.id ℂ H) =
      (· - c) '' jointNumericalRange A := by
  have hfun : (fun j ↦ A j - c j • ContinuousLinearMap.id ℂ H) =
      fun j ↦ A j + (-c) j • ContinuousLinearMap.id ℂ H := by
    ext j x; simp [sub_eq_add_neg]
  rw [hfun, jointNumericalRange_add_smul_id]
  ext w; simp [sub_eq_add_neg]

/-- Scalar-multiplication covariance `W(c • A) = (c • ·) '' W(A)`. -/
theorem jointNumericalRange_smul (c : ℂ) (A : ι → H →L[ℂ] H) :
    jointNumericalRange (fun j ↦ c • A j) = (c • ·) '' jointNumericalRange A := by
  ext w; simp only [mem_jointNumericalRange_iff, smul_apply, inner_smul_right, Set.mem_image]
  exact ⟨fun ⟨x, hx, hw⟩ ↦ ⟨WithLp.toLp 2 (fun j ↦ ⟪x, A j x⟫_ℂ), ⟨x, hx, fun _ ↦ rfl⟩,
      by ext j; simp [hw j]⟩,
    fun ⟨v, ⟨x, hx, hv⟩, hvc⟩ ↦ ⟨x, hx, fun j ↦ by rw [← hvc, PiLp.smul_apply, smul_eq_mul, hv j]⟩⟩

/-- Conjugating each `A j` by `U : K ≃ₗᵢ[ℂ] H` preserves `jointNumericalRange`. -/
theorem jointNumericalRange_linearIsometryEquiv_conj (U : K ≃ₗᵢ[ℂ] H) (A : ι → H →L[ℂ] H) :
    jointNumericalRange (fun j ↦ (U.symm : H →L[ℂ] K) ∘L A j ∘L (U : K →L[ℂ] H)) =
      jointNumericalRange A := by
  ext w; simp only [mem_jointNumericalRange_iff, comp_apply, LinearIsometryEquiv.coe_coe'']
  exact ⟨fun ⟨y, hy, hw⟩ ↦ ⟨U y, (U.norm_map y).trans hy,
      fun j ↦ by rw [hw j, ← U.inner_map_map, U.apply_symm_apply]⟩,
    fun ⟨x, hx, hw⟩ ↦ ⟨U.symm x, (U.symm.norm_map x).trans hx,
      fun j ↦ by rw [hw j, ← U.inner_map_map, U.apply_symm_apply, U.apply_symm_apply]⟩⟩

/-- `jointNumericalRange A` is metrically bounded. -/
theorem isBounded_jointNumericalRange (A : ι → H →L[ℂ] H) :
    Bornology.IsBounded (jointNumericalRange A) :=
  Bornology.isBounded_induced.mpr <| Bornology.forall_isBounded_image_eval_iff.mp fun j ↦
    (A j).isBounded_numericalRange.subset <| by
      rintro _ ⟨_, ⟨w, ⟨x, hx, hw⟩, rfl⟩, rfl⟩
      exact mem_numericalRange_iff.mpr ⟨x, hx, (hw j).symm⟩

/-- On a nontrivial space `H`, `jointNumericalRange A` is nonempty. -/
theorem jointNumericalRange_nonempty [Nontrivial H] (A : ι → H →L[ℂ] H) :
    (jointNumericalRange A).Nonempty :=
  let ⟨v, hv⟩ := exists_ne (0 : H)
  ⟨WithLp.toLp 2 (fun j ↦ ⟪unitVec v, A j (unitVec v)⟫_ℂ), unitVec v, norm_unitVec hv, fun _ ↦ rfl⟩

/-- On a finite-dimensional space `H`, `jointNumericalRange A` is compact. -/
theorem isCompact_jointNumericalRange [FiniteDimensional ℂ H] (A : ι → H →L[ℂ] H) :
    IsCompact (jointNumericalRange A) := by
  have : FiniteDimensional ℝ H := FiniteDimensional.trans ℝ ℂ H
  have h_eq : jointNumericalRange A =
      (fun x : H ↦ (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ ℂ)).symm
        (fun j ↦ ⟪x, A j x⟫_ℂ)) '' Metric.sphere (0 : H) 1 := by
    ext w; simp only [mem_jointNumericalRange_iff, Set.mem_image]
    exact ⟨fun ⟨x, hx, hw⟩ ↦ ⟨x, mem_sphere_zero_iff_norm.mpr hx, by ext j; exact (hw j).symm⟩,
      fun ⟨x, hx, hw⟩ ↦ ⟨x, mem_sphere_zero_iff_norm.mp hx, fun j ↦ by rw [← hw]; rfl⟩⟩
  rw [h_eq]
  exact (isCompact_sphere (0 : H) 1).image <|
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ ℂ)).symm.continuous.comp
      (continuous_pi fun j ↦ continuous_id.inner (A j).continuous)

end JointNumericalRangeGen

section MaximalAndNormAttaining

variable {ι H K : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The *joint maximal numerical range* `W₀(A) ⊆ EuclideanSpace ℂ ι` of `A : ι → H →L[ℂ] H`. -/
def jointMaximalNumericalRange (A : ι → H →L[ℂ] H) : Set (EuclideanSpace ℂ ι) :=
  {w | ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
    Tendsto (fun n ↦ ‖columnOp A (u n)‖) atTop (𝓝 ‖columnOp A‖) ∧
    ∀ j, Tendsto (fun n ↦ ⟪u n, A j (u n)⟫_ℂ) atTop (𝓝 (w j))}

theorem jointMaximalNumericalRange_def (A : ι → H →L[ℂ] H) :
    jointMaximalNumericalRange A = {w | ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
      Tendsto (fun n ↦ ‖columnOp A (u n)‖) atTop (𝓝 ‖columnOp A‖) ∧
      ∀ j, Tendsto (fun n ↦ ⟪u n, A j (u n)⟫_ℂ) atTop (𝓝 (w j))} := by rfl

@[simp, grind =] theorem mem_jointMaximalNumericalRange_iff {A : ι → H →L[ℂ] H}
    {w : EuclideanSpace ℂ ι} :
    w ∈ jointMaximalNumericalRange A ↔ ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
      Tendsto (fun n ↦ ‖columnOp A (u n)‖) atTop (𝓝 ‖columnOp A‖) ∧
      ∀ j, Tendsto (fun n ↦ ⟪u n, A j (u n)⟫_ℂ) atTop (𝓝 (w j)) := by rfl

/-- The *norm-attaining joint numerical range* `𝒱(A) ⊆ EuclideanSpace ℂ ι` on complete `H`. -/
def normAttainingNumericalRange [CompleteSpace H] (A : ι → H →L[ℂ] H) :
    Set (EuclideanSpace ℂ ι) :=
  {w | ∃ x : H, ‖x‖ = 1 ∧
    (∑ j, (A j).adjoint ∘L A j) x = ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • x ∧ ∀ j, w j = ⟪x, A j x⟫_ℂ}

theorem normAttainingNumericalRange_def [CompleteSpace H] (A : ι → H →L[ℂ] H) :
    normAttainingNumericalRange A = {w | ∃ x : H, ‖x‖ = 1 ∧
      (∑ j, (A j).adjoint ∘L A j) x = ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • x ∧
      ∀ j, w j = ⟪x, A j x⟫_ℂ} := by rfl

@[simp, grind =] theorem mem_normAttainingNumericalRange_iff [CompleteSpace H] {A : ι → H →L[ℂ] H}
    {w : EuclideanSpace ℂ ι} :
    w ∈ normAttainingNumericalRange A ↔ ∃ x : H, ‖x‖ = 1 ∧
      (∑ j, (A j).adjoint ∘L A j) x = ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • x ∧
      ∀ j, w j = ⟪x, A j x⟫_ℂ := by rfl

/-- Characterization of `normAttainingNumericalRange A` via unit-vector attainment of
`‖columnOp A‖`. -/
theorem mem_normAttainingNumericalRange_iff_norm_columnOp [CompleteSpace H] {A : ι → H →L[ℂ] H}
    {w : EuclideanSpace ℂ ι} :
    w ∈ normAttainingNumericalRange A ↔
      ∃ x : H, ‖x‖ = 1 ∧ ‖columnOp A x‖ = ‖columnOp A‖ ∧ ∀ j, w j = ⟪x, A j x⟫_ℂ := by
  simp only [mem_normAttainingNumericalRange_iff]
  exact ⟨fun ⟨x, hx, he, hw⟩ ↦ ⟨x, hx, (norm_columnOp_apply_eq_norm_iff hx).mpr he, hw⟩,
    fun ⟨x, hx, hn, hw⟩ ↦ ⟨x, hx, (norm_columnOp_apply_eq_norm_iff hx).mp hn, hw⟩⟩

private lemma norm_columnOp_conj_apply (U : K ≃ₗᵢ[ℂ] H) (A : ι → H →L[ℂ] H) (y : K) :
    ‖columnOp (fun j ↦ (U.symm : H →L[ℂ] K) ∘L A j ∘L (U : K →L[ℂ] H)) y‖ = ‖columnOp A (U y)‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [norm_columnOp_apply_sq, comp_apply, LinearIsometryEquiv.coe_coe'',
      LinearIsometryEquiv.norm_map]

/-- Conjugating each `A j` by `U : K ≃ₗᵢ[ℂ] H` preserves `‖columnOp A‖`. -/
theorem norm_columnOp_linearIsometryEquiv_conj (U : K ≃ₗᵢ[ℂ] H) (A : ι → H →L[ℂ] H) :
    ‖columnOp (fun j ↦ (U.symm : H →L[ℂ] K) ∘L A j ∘L (U : K →L[ℂ] H))‖ = ‖columnOp A‖ :=
  le_antisymm
    (opNorm_le_bound _ (norm_nonneg (columnOp A)) fun y ↦ by
      rw [norm_columnOp_conj_apply, ← U.norm_map y]; exact (columnOp A).le_opNorm (U y))
    (opNorm_le_bound _ (norm_nonneg (columnOp _)) fun x ↦ by
      have h := (columnOp (fun j ↦ (U.symm : H →L[ℂ] K) ∘L A j ∘L (U : K →L[ℂ] H))).le_opNorm
        (U.symm x)
      rwa [norm_columnOp_conj_apply, U.apply_symm_apply, U.symm.norm_map] at h)

/-- Conjugating each `A j` by `U : K ≃ₗᵢ[ℂ] H` preserves `jointMaximalNumericalRange`. -/
theorem jointMaximalNumericalRange_linearIsometryEquiv_conj (U : K ≃ₗᵢ[ℂ] H)
    (A : ι → H →L[ℂ] H) :
    jointMaximalNumericalRange (fun j ↦ (U.symm : H →L[ℂ] K) ∘L A j ∘L (U : K →L[ℂ] H)) =
      jointMaximalNumericalRange A := by
  ext w; simp only [mem_jointMaximalNumericalRange_iff, norm_columnOp_linearIsometryEquiv_conj,
    norm_columnOp_conj_apply, comp_apply, LinearIsometryEquiv.coe_coe'']
  exact ⟨fun ⟨v, hv, hn, hw⟩ ↦ ⟨fun n ↦ U (v n), fun n ↦ (U.norm_map _).trans (hv n), hn,
      fun j ↦ by simpa [← U.inner_map_map, U.apply_symm_apply] using hw j⟩,
    fun ⟨u, hu, hn, hw⟩ ↦ ⟨fun n ↦ U.symm (u n), fun n ↦ (U.symm.norm_map (u n)).trans (hu n),
      by simpa [U.apply_symm_apply] using hn,
      fun j ↦ by simpa [← U.inner_map_map, U.apply_symm_apply] using hw j⟩⟩

/-- Conjugating each `A j` by `U : K ≃ₗᵢ[ℂ] H` preserves `normAttainingNumericalRange`. -/
theorem normAttainingNumericalRange_linearIsometryEquiv_conj [CompleteSpace H] [CompleteSpace K]
    (U : K ≃ₗᵢ[ℂ] H) (A : ι → H →L[ℂ] H) :
    normAttainingNumericalRange (fun j ↦ (U.symm : H →L[ℂ] K) ∘L A j ∘L (U : K →L[ℂ] H)) =
      normAttainingNumericalRange A := by
  ext w; simp only [mem_normAttainingNumericalRange_iff_norm_columnOp,
    norm_columnOp_linearIsometryEquiv_conj, norm_columnOp_conj_apply, comp_apply,
    LinearIsometryEquiv.coe_coe'']
  exact ⟨fun ⟨y, hy, hn, hw⟩ ↦ ⟨U y, (U.norm_map y).trans hy, hn,
      fun j ↦ by rw [hw j, ← U.inner_map_map, U.apply_symm_apply]⟩,
    fun ⟨x, hx, hn, hw⟩ ↦ ⟨U.symm x, (U.symm.norm_map x).trans hx,
      by simpa [U.apply_symm_apply] using hn,
      fun j ↦ by rw [hw j, ← U.inner_map_map, U.apply_symm_apply, U.apply_symm_apply]⟩⟩

/-- Every element of `jointNumericalRange A` has Euclidean norm at most `‖columnOp A‖`. -/
theorem jointNumericalRange_subset_closedBall (A : ι → H →L[ℂ] H) :
    jointNumericalRange A ⊆ Metric.closedBall 0 ‖columnOp A‖ := by
  rintro w ⟨x, hx, hw_eq⟩; rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖w‖ ^ 2 ≤ ‖columnOp A x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, norm_columnOp_apply_sq]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hw_eq j]; have hcs := norm_inner_le_norm (𝕜 := ℂ) x (A j x); rw [hx, one_mul] at hcs
    nlinarith [norm_nonneg ⟪x, A j x⟫_ℂ, norm_nonneg (A j x)]
  have hop : ‖columnOp A x‖ ≤ ‖columnOp A‖ := by simpa [hx] using (columnOp A).le_opNorm x
  exact (by nlinarith [norm_nonneg w, norm_nonneg (columnOp A x)] : ‖w‖ ≤ ‖columnOp A x‖).trans hop

/-- Inclusion `normAttainingNumericalRange A ⊆ jointNumericalRange A`. -/
theorem normAttainingNumericalRange_subset_jointNumericalRange [CompleteSpace H]
    (A : ι → H →L[ℂ] H) : normAttainingNumericalRange A ⊆ jointNumericalRange A :=
  fun _ ⟨x, hx, _, hw⟩ ↦ ⟨x, hx, hw⟩

/-- Inclusion `normAttainingNumericalRange A ⊆ jointMaximalNumericalRange A`. -/
theorem normAttainingNumericalRange_subset_jointMaximalNumericalRange [CompleteSpace H]
    (A : ι → H →L[ℂ] H) : normAttainingNumericalRange A ⊆ jointMaximalNumericalRange A := by
  intro w hw; obtain ⟨x, hx, hn, hw_eq⟩ := mem_normAttainingNumericalRange_iff_norm_columnOp.mp hw
  exact ⟨fun _ ↦ x, fun _ ↦ hx, by simp [hn], fun j ↦ by simp [hw_eq j]⟩

/-- Inclusion `jointMaximalNumericalRange A ⊆ closure (jointNumericalRange A)`. -/
theorem jointMaximalNumericalRange_subset_closure_jointNumericalRange (A : ι → H →L[ℂ] H) :
    jointMaximalNumericalRange A ⊆ closure (jointNumericalRange A) := by
  rintro w ⟨u, hu, -, hw⟩
  exact mem_closure_of_tendsto (tendsto_toLp_iff_coord.mpr hw)
    (Filter.Eventually.of_forall (f := atTop) fun n ↦ ⟨u n, hu n, fun _ ↦ rfl⟩)

/-- Inclusion `jointMaximalNumericalRange A ⊆ Metric.closedBall 0 ‖columnOp A‖`. -/
theorem jointMaximalNumericalRange_subset_closedBall (A : ι → H →L[ℂ] H) :
    jointMaximalNumericalRange A ⊆ Metric.closedBall 0 ‖columnOp A‖ :=
  (jointMaximalNumericalRange_subset_closure_jointNumericalRange A).trans
    (closure_minimal (jointNumericalRange_subset_closedBall A) Metric.isClosed_closedBall)

/-- `jointMaximalNumericalRange A` is metrically bounded. -/
theorem isBounded_jointMaximalNumericalRange (A : ι → H →L[ℂ] H) :
    Bornology.IsBounded (jointMaximalNumericalRange A) :=
  Metric.isBounded_closedBall.subset (jointMaximalNumericalRange_subset_closedBall A)

/-- `jointMaximalNumericalRange A` is closed in `EuclideanSpace ℂ ι`. -/
theorem isClosed_jointMaximalNumericalRange (A : ι → H →L[ℂ] H) :
    IsClosed (jointMaximalNumericalRange A) := by
  refine IsSeqClosed.isClosed fun w w_lim hw hlim ↦ ?_
  choose u hu_unit hu_norm hu_inner using fun k ↦ mem_jointMaximalNumericalRange_iff.mp (hw k)
  have hex : ∀ k : ℕ, ∃ n : ℕ, dist ‖columnOp A (u k n)‖ ‖columnOp A‖ < 1 / ((k : ℝ) + 1) ∧
      dist (WithLp.toLp 2 (fun j ↦ ⟪u k n, A j (u k n)⟫_ℂ)) (w k) < 1 / ((k : ℝ) + 1) := fun k ↦
    (((Metric.tendsto_nhds.mp (hu_norm k)) _ (by positivity)).and
      ((Metric.tendsto_nhds.mp (tendsto_toLp_iff_coord.mpr (hu_inner k))) _ (by positivity))).exists
  choose m hm_norm hm_inner using hex
  have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun k ↦ u k (m k), fun k ↦ hu_unit k (m k), ?_, tendsto_toLp_iff_coord.mp ?_⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hinv.eventually (gt_mem_nhds hε)] with k hk; exact (hm_norm k).trans hk
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hinv.eventually (gt_mem_nhds (half_pos hε)),
      (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)] with k hk1 hk2
    exact (dist_triangle _ (w k) _).trans_lt ((add_lt_add ((hm_inner k).trans hk1) hk2).trans_eq
      (add_halves ε))

/-- `jointMaximalNumericalRange A` is compact in `EuclideanSpace ℂ ι`. -/
theorem isCompact_jointMaximalNumericalRange (A : ι → H →L[ℂ] H) :
    IsCompact (jointMaximalNumericalRange A) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_jointMaximalNumericalRange A) (isBounded_jointMaximalNumericalRange A)

/-- On a nontrivial space `H`, `jointMaximalNumericalRange A` is nonempty. -/
theorem jointMaximalNumericalRange_nonempty [Nontrivial H] (A : ι → H →L[ℂ] H) :
    (jointMaximalNumericalRange A).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  rcases eq_or_lt_of_le (norm_nonneg (columnOp A)) with h0 | hpos
  · have hA0 : columnOp A = 0 := norm_eq_zero.mp h0.symm
    exact ⟨WithLp.toLp 2 (fun j ↦ ⟪unitVec v₀, A j (unitVec v₀)⟫_ℂ), fun _ ↦ unitVec v₀,
      fun _ ↦ norm_unitVec hv₀, by simp [hA0], fun _ ↦ tendsto_const_nhds⟩
  · have hex : ∀ n : ℕ, ∃ u : H, ‖u‖ = 1 ∧
        ‖columnOp A‖ - 1 / ((n : ℝ) + 1) ≤ ‖columnOp A u‖ := fun n ↦ by
      set c : ℝ := max 0 (‖columnOp A‖ - 1 / ((n : ℝ) + 1))
      have hc_lt : c < ‖columnOp A‖ := max_lt hpos (sub_lt_self _ (by positivity))
      by_contra hnot; push Not at hnot
      refine hc_lt.not_ge (opNorm_le_bound (columnOp A) (le_max_left _ _) fun y ↦ ?_)
      by_cases hy : y = 0; · simp [hy]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hu_le : ‖columnOp A (unitVec y)‖ ≤ c :=
          (hnot (unitVec y) (norm_unitVec hy)).le.trans (le_max_right 0 _)
        dsimp only [unitVec] at hu_le
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hy_pos] at hu_le
        exact ((inv_mul_le_iff₀ hy_pos).mp hu_le).trans_eq (mul_comm _ _)
    choose u hu_unit hu_low using hex
    have hu_norm : Tendsto (fun n ↦ ‖columnOp A (u n)‖) atTop (𝓝 ‖columnOp A‖) := by
      have hlow_lim : Tendsto (fun n : ℕ ↦ ‖columnOp A‖ - 1 / ((n : ℝ) + 1)) atTop
          (𝓝 ‖columnOp A‖) := by
        simpa using (tendsto_const_nhds (x := ‖columnOp A‖)).sub
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds hu_low
        fun n ↦ by simpa [hu_unit n] using (columnOp A).le_opNorm (u n)
    obtain ⟨w, -, φ, hφ, hφ_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℂ ι) ‖columnOp A‖).tendsto_subseq
        (x := fun n ↦ WithLp.toLp 2 (fun j ↦ ⟪u n, A j (u n)⟫_ℂ))
        fun n ↦ jointNumericalRange_subset_closedBall A ⟨u n, hu_unit n, fun _ ↦ rfl⟩
    exact ⟨w, u ∘ φ, fun n ↦ hu_unit (φ n), hu_norm.comp hφ.tendsto_atTop,
      tendsto_toLp_iff_coord.mp hφ_lim⟩

/-- **Orthogonal-projection compression identity**: `normAttainingNumericalRange A` equals the
joint numerical range of `j ↦ E.orthogonalProjectionOnto ∘L A j ∘L E.subtypeL` on
`E = LinearMap.ker (‖columnOp A‖² • id - ∑ j, (A j).adjoint ∘L A j)`. -/
theorem normAttainingNumericalRange_eq_jointNumericalRange_compression [CompleteSpace H]
    (A : ι → H →L[ℂ] H) :
    let E := LinearMap.ker (ContinuousLinearMap.toLinearMap
      (((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H - ∑ j, (A j).adjoint ∘L A j))
    normAttainingNumericalRange A =
      jointNumericalRange (fun j ↦ E.orthogonalProjectionOnto ∘L A j ∘L E.subtypeL) := by
  intro E
  have hmem_E : ∀ x : H, x ∈ E ↔
      (∑ j, (A j).adjoint ∘L A j) x = ((‖columnOp A‖ ^ 2 : ℝ) : ℂ) • x := fun x ↦ by
    rw [LinearMap.mem_ker, coe_coe, sub_apply, smul_apply, id_apply, sub_eq_zero, eq_comm]
  ext w; simp only [mem_normAttainingNumericalRange_iff, mem_jointNumericalRange_iff]
  refine ⟨fun ⟨x, hx, heig, hw⟩ ↦ ⟨⟨x, (hmem_E x).mpr heig⟩, by simpa using hx, fun j ↦ ?_⟩,
    fun ⟨u, hu, hw⟩ ↦ ⟨(u : H), by simpa using hu, (hmem_E u).mp u.property, fun j ↦ ?_⟩⟩ <;>
  · rw [hw j, comp_apply, comp_apply, Submodule.subtypeL_apply,
      E.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- On a complete complex Hilbert space `H`, if every operator `A j` in the tuple is compact, then
`normAttainingNumericalRange A = jointMaximalNumericalRange A`. -/
theorem normAttainingNumericalRange_eq_jointMaximalNumericalRange_of_compact
    [CompleteSpace H] {A : ι → H →L[ℂ] H} (hA : ∀ j, IsCompactOperator (A j)) :
    normAttainingNumericalRange A = jointMaximalNumericalRange A := by
  refine Subset.antisymm (normAttainingNumericalRange_subset_jointMaximalNumericalRange A) ?_
  rintro w ⟨u, hu, hnorm, hw⟩
  set T := columnOp A
  rcases eq_or_lt_of_le (norm_nonneg T) with h0 | hpos
  · have hT0 : T = 0 := norm_eq_zero.mp h0.symm
    have hAj0 : ∀ j, A j = 0 := fun j ↦ by
      ext y; simpa [T, hT0] using (columnOp_apply A y j).symm
    refine mem_normAttainingNumericalRange_iff_norm_columnOp.mpr
      ⟨u 0, hu 0, by simp [T, hT0], fun j ↦ ?_⟩
    exact tendsto_nhds_unique (hw j) (by simp [hAj0 j])
  · set S : H →L[ℂ] H := ∑ j, (A j).adjoint ∘L A j
    set c : ℝ := ‖T‖ ^ 2
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos hpos))
    have hS_eq : S = T.adjoint ∘L T := (adjoint_columnOp_comp_self A).symm
    have hS_cpt : IsCompactOperator S := by
      classical
      dsimp only [S]
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simpa using isCompactOperator_zero
      | insert j s hjs ih =>
        rw [Finset.sum_insert hjs]
        exact ((hA j).clm_comp (A j).adjoint).add ih
    have hdiff_norm : Tendsto (fun n ↦ ‖S (u n) - (c : ℂ) • u n‖) atTop (𝓝 0) := by
      have hsq_lim : Tendsto (fun n ↦ 2 * ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T (u n)‖ ^ 2)) atTop (𝓝 0) := by
        have h0 : (2 * ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T‖ ^ 2) : ℝ) = 0 := by ring
        rw [← h0]
        exact ((tendsto_const_nhds (x := ‖T‖ ^ 2)).sub (hnorm.pow 2)).const_mul (2 * ‖T‖ ^ 2)
      have hsq : Tendsto (fun n ↦ ‖S (u n) - (c : ℂ) • u n‖ ^ 2) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_lim
          (fun _ ↦ sq_nonneg _) fun n ↦ by
            rw [hS_eq]; exact norm_adjoint_comp_self_sub_smul_sq_le T (hu n)
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun n ↦
        Real.sqrt_sq (norm_nonneg _)
    have hdiff : Tendsto (fun n ↦ S (u n) - (c : ℂ) • u n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_norm
    obtain ⟨K, hK, hSK⟩ := hS_cpt.image_closedBall_subset_compact 1
    obtain ⟨v, -, φ, hφ, hS_lim⟩ := hK.tendsto_subseq fun n ↦
      hSK ⟨u n, by simp [hu n], rfl⟩
    have hcu_lim : Tendsto (fun k ↦ (c : ℂ) • u (φ k)) atTop (𝓝 v) := by
      simpa using (hS_lim.sub (hdiff.comp hφ.tendsto_atTop)).congr fun k ↦ sub_sub_cancel _ _
    set x : H := (c : ℂ)⁻¹ • v
    have hu_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 x) :=
      (hcu_lim.const_smul (c : ℂ)⁻¹).congr fun k ↦ inv_smul_smul₀ hc_ne (u (φ k))
    have hx : ‖x‖ = 1 :=
      tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hu_lim)
        (tendsto_const_nhds.congr fun k ↦ (hu (φ k)).symm)
    have hnorm_eq : ‖columnOp A x‖ = ‖columnOp A‖ :=
      tendsto_nhds_unique (((columnOp A).continuous.norm.continuousAt.tendsto).comp hu_lim)
        (hnorm.comp hφ.tendsto_atTop)
    refine mem_normAttainingNumericalRange_iff_norm_columnOp.mpr ⟨x, hx, hnorm_eq, fun j ↦ ?_⟩
    exact tendsto_nhds_unique ((hw j).comp hφ.tendsto_atTop)
      (((continuous_id.inner (A j).continuous).continuousAt.tendsto).comp hu_lim)

/-- On a finite-dimensional complex Hilbert space `H`, `𝒱(A) = W₀(A)`. -/
theorem normAttainingNumericalRange_eq_jointMaximalNumericalRange [CompleteSpace H]
    [FiniteDimensional ℂ H] (A : ι → H →L[ℂ] H) :
    normAttainingNumericalRange A = jointMaximalNumericalRange A := by
  have : FiniteDimensional ℝ H := FiniteDimensional.trans ℝ ℂ H
  exact normAttainingNumericalRange_eq_jointMaximalNumericalRange_of_compact fun j ↦
    isCompactOperator_of_locallyCompactSpace_dom (A j)

end MaximalAndNormAttaining

end ContinuousLinearMap
