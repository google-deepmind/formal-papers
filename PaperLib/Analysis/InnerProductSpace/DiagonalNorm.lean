module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Diagonal Operator Norm Bound on Hilbert Sequence Spaces

Coordinate projections (`lp.coordProj`), single-coordinate inclusions (`lp.coordSingle`),
operator block entries (`lp.blockEntry`), single-diagonal shift operators (`lp.shiftDiagCLM`),
and the diagonal operator norm bound (`Lemma:Norm-over-diagonals`) on `lp (fun _ : ℕ ↦ H) 2`.

## Main declarations

* `lp.coordProj`, `lp.coordSingle`, `lp.blockEntry`, `lp.diagIndex`, `lp.diagSup`: coordinate maps,
  block entries, integer-diagonal indexing (`j - i = d`), and diagonal suprema.
* `lp.shiftDiagCLM`, `lp.norm_shiftDiagCLM_le`, `lp.norm_shiftDiagCLM`,
  `lp.blockEntry_shiftDiagCLM`: single-diagonal shift operator, exact norm, and block entries.
* `lp.summable_shiftDiagCLM`, `lp.ofDiagonalsCLM`, `lp.opNorm_ofDiagonalsCLM_le`,
  `lp.blockEntry_ofDiagonalsCLM`: infinite diagonal sums in operator norm.
* `lp.eq_ofDiagonalsCLM_blockEntry`, `lp.eq_tsum_shiftDiagCLM_blockEntry`,
  `lp.opNorm_le_tsum_diagSup`: diagonal decomposition and `Lemma:Norm-over-diagonals`.
* `lp.unilateralShiftSample`, `lp.tridiagSample`: nontrivial witnesses on `lp (fun _ : ℕ ↦ ℂ) 2`.

## References

* Michael Anshelevich, Jacob Mashburn, *Some Fock spaces with depth two action*,
  arXiv:2103.13936 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace

namespace lp

/-! ### Coordinate projections, inclusions, and block entries -/

section CoordBlock

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Coordinate projection `x ↦ x i` from `lp (fun _ : ℕ ↦ H) 2` onto `H`. -/
def coordProj (i : ℕ) : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] H :=
  lp.evalCLM 𝕜 (fun _ : ℕ ↦ H) 2 i

theorem coordProj_def (i : ℕ) :
    coordProj (𝕜 := 𝕜) (H := H) i = lp.evalCLM 𝕜 (fun _ : ℕ ↦ H) 2 i := rfl

@[simp, grind =]
theorem coordProj_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ H) 2) :
    coordProj (𝕜 := 𝕜) (H := H) i x = x i := rfl

/-- The coordinate projection has operator norm at most `1`. -/
theorem opNorm_coordProj_le (i : ℕ) : ‖coordProj (𝕜 := 𝕜) (H := H) i‖ ≤ 1 :=
  (coordProj (𝕜 := 𝕜) (H := H) i).opNorm_le_bound zero_le_one fun x ↦ by
    simpa using lp.norm_apply_le_norm (by norm_num) x i

/-- Isometric coordinate inclusion `v ↦ lp.single 2 j v` from `H` into `lp (fun _ : ℕ ↦ H) 2`. -/
def coordSingle (j : ℕ) : H →L[𝕜] lp (fun _ : ℕ ↦ H) 2 :=
  lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ H) 2 j

theorem coordSingle_def (j : ℕ) :
    coordSingle (𝕜 := 𝕜) (H := H) j = lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ H) 2 j := rfl

@[simp, grind =]
theorem coordSingle_apply (j : ℕ) (v : H) :
    coordSingle (𝕜 := 𝕜) (H := H) j v = lp.single 2 j v := rfl

/-- The coordinate inclusion `coordSingle j` is an isometry. -/
theorem isometry_coordSingle (j : ℕ) : Isometry (coordSingle (𝕜 := 𝕜) (H := H) j) :=
  lp.isometry_single (E := fun _ : ℕ ↦ H) j

/-- The coordinate inclusion preserves norms. -/
@[grind =]
theorem norm_coordSingle_apply (j : ℕ) (v : H) : ‖coordSingle (𝕜 := 𝕜) (H := H) j v‖ = ‖v‖ := by
  rw [coordSingle_apply, lp.norm_single (by norm_num)]

/-- The coordinate inclusion has operator norm at most `1`. -/
theorem opNorm_coordSingle_le (j : ℕ) : ‖coordSingle (𝕜 := 𝕜) (H := H) j‖ ≤ 1 :=
  (coordSingle (𝕜 := 𝕜) (H := H) j).opNorm_le_bound zero_le_one fun _ ↦ by simp

/-- Over a nontrivial normed space, every coordinate inclusion has operator norm `1`. -/
@[simp]
theorem opNorm_coordSingle [Nontrivial H] (j : ℕ) : ‖coordSingle (𝕜 := 𝕜) (H := H) j‖ = 1 := by
  refine le_antisymm (opNorm_coordSingle_le j) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hle := (coordSingle (𝕜 := 𝕜) (H := H) j).le_opNorm v
  rw [norm_coordSingle_apply] at hle
  exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hv)

/-- Composing `coordProj i` with `coordSingle i` is the identity on `H`. -/
@[simp, grind =]
theorem coordProj_comp_coordSingle_self (i : ℕ) :
    (coordProj (𝕜 := 𝕜) (H := H) i).comp (coordSingle i) = ContinuousLinearMap.id 𝕜 H := by
  ext v; simp

/-- Composing `coordProj i` with `coordSingle j` vanishes when `i ≠ j`. -/
theorem coordProj_comp_coordSingle_of_ne {i j : ℕ} (hij : i ≠ j) :
    (coordProj (𝕜 := 𝕜) (H := H) i).comp (coordSingle j) = 0 := by
  ext v; simp [lp.single_apply, hij]

/-- Over a nontrivial normed space, every coordinate projection has operator norm `1`. -/
@[simp]
theorem opNorm_coordProj [Nontrivial H] (i : ℕ) : ‖coordProj (𝕜 := 𝕜) (H := H) i‖ = 1 := by
  refine le_antisymm (opNorm_coordProj_le i) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hle := (coordProj (𝕜 := 𝕜) (H := H) i).le_opNorm (coordSingle (𝕜 := 𝕜) (H := H) i v)
  rw [coordProj_apply, coordSingle_apply, lp.coeFn_single, Pi.single_eq_same,
    lp.norm_single (by norm_num)] at hle
  exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hv)

/-- The `(i, j)` operator matrix block entry of
`T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2`. -/
def blockEntry (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) : H →L[𝕜] H :=
  (coordProj i).comp (T.comp (coordSingle j))

theorem blockEntry_def (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) :
    blockEntry T i j = (coordProj i).comp (T.comp (coordSingle j)) := rfl

@[simp, grind =]
theorem blockEntry_apply (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2)
    (i j : ℕ) (v : H) : blockEntry T i j v = T (lp.single 2 j v) i := rfl

/-- Every block entry of `T` has operator norm at most `‖T‖`. -/
theorem opNorm_blockEntry_le (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) :
    ‖blockEntry T i j‖ ≤ ‖T‖ := by
  refine (blockEntry T i j).opNorm_le_bound (norm_nonneg T) fun v ↦ ?_
  calc ‖blockEntry T i j v‖ = ‖T (lp.single 2 j v) i‖ := rfl
    _ ≤ ‖T (lp.single 2 j v)‖ := lp.norm_apply_le_norm (by norm_num) _ i
    _ ≤ ‖T‖ * ‖lp.single (E := fun _ : ℕ ↦ H) 2 j v‖ := T.le_opNorm _
    _ = ‖T‖ * ‖v‖ := by rw [lp.norm_single (by norm_num)]

@[simp] theorem blockEntry_zero (i j : ℕ) :
    blockEntry (0 : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) i j = 0 := by ext v; simp

@[simp] theorem blockEntry_add (S T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2)
    (i j : ℕ) : blockEntry (S + T) i j = blockEntry S i j + blockEntry T i j := by ext v; simp

@[simp] theorem blockEntry_neg (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2)
    (i j : ℕ) : blockEntry (-T) i j = -blockEntry T i j := by ext v; simp

@[simp] theorem blockEntry_sub (S T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2)
    (i j : ℕ) : blockEntry (S - T) i j = blockEntry S i j - blockEntry T i j := by ext v; simp

@[simp] theorem blockEntry_smul (c : 𝕜) (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2)
    (i j : ℕ) : blockEntry (c • T) i j = c • blockEntry T i j := by ext v; simp

end CoordBlock

section AdjointCoord

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The Hilbert adjoint of `coordSingle j` is `coordProj j`. -/
@[simp]
theorem adjoint_coordSingle (j : ℕ) : (coordSingle (𝕜 := 𝕜) (H := H) j)† = coordProj j := by
  refine ((ContinuousLinearMap.eq_adjoint_iff
    (coordProj (𝕜 := 𝕜) (H := H) j) (coordSingle j)).2 fun x v ↦ ?_).symm
  simpa using (lp.inner_single_right (𝕜 := 𝕜) j v x).symm

/-- The Hilbert adjoint of `coordProj i` is `coordSingle i`. -/
@[simp]
theorem adjoint_coordProj (i : ℕ) : (coordProj (𝕜 := 𝕜) (H := H) i)† = coordSingle i := by
  rw [← adjoint_coordSingle (𝕜 := 𝕜) (H := H) i, ContinuousLinearMap.adjoint_adjoint]

/-- The adjoint of a block entry `(i, j)` of `T` is the `(j, i)` block entry of `T†`. -/
@[simp]
theorem adjoint_blockEntry (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) (i j : ℕ) :
    (blockEntry T i j)† = blockEntry (T†) j i := by
  simp [blockEntry_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

end AdjointCoord

/-! ### Diagonal indexing and diagonal suprema -/

section DiagIndex

/-- Enumeration `(k ↦ (i, j))` of the `d`-th diagonal (`j - i = d` in `ℤ`) of `ℕ × ℕ`. -/
def diagIndex (d : ℤ) (k : ℕ) : ℕ × ℕ :=
  if 0 ≤ d then (k, k + d.toNat) else (k + (-d).toNat, k)

theorem diagIndex_def (d : ℤ) (k : ℕ) :
    diagIndex d k = if 0 ≤ d then (k, k + d.toNat) else (k + (-d).toNat, k) := rfl

theorem diagIndex_of_nonneg {d : ℤ} (hd : 0 ≤ d) (k : ℕ) :
    diagIndex d k = (k, k + d.toNat) := ite_eq_left_iff.mpr fun h ↦ absurd hd h

theorem diagIndex_of_neg {d : ℤ} (hd : d < 0) (k : ℕ) :
    diagIndex d k = (k + (-d).toNat, k) := ite_eq_right_iff.mpr fun h ↦ absurd h hd.not_ge

/-- The integer column-minus-row offset along `diagIndex d k` is always `d`. -/
@[simp, grind =]
theorem diagIndex_snd_sub_fst (d : ℤ) (k : ℕ) :
    ((diagIndex d k).2 : ℤ) - (diagIndex d k).1 = d := by
  rw [diagIndex_def]; split_ifs with hd
  · push_cast; rw [Int.toNat_of_nonneg hd]; ring
  · have hneg : 0 ≤ -d := by omega
    push_cast; rw [Int.toNat_of_nonneg hneg]; ring

/-- The minimum coordinate of `diagIndex d k` recovers `k`. -/
@[simp, grind =]
theorem min_diagIndex (d : ℤ) (k : ℕ) : min (diagIndex d k).1 (diagIndex d k).2 = k := by
  rw [diagIndex_def]; split_ifs <;> simp

/-- `diagIndex` inverts `(i, j) ↦ ((j : ℤ) - i, min i j)`. -/
@[simp, grind =]
theorem diagIndex_sub_min (i j : ℕ) : diagIndex ((j : ℤ) - i) (min i j) = (i, j) := by
  rw [diagIndex_def]; split_ifs with hd
  · rw [min_eq_left (by omega : i ≤ j)]; exact Prod.ext rfl (by omega)
  · rw [min_eq_right (by omega : j < i).le]; exact Prod.ext (by omega) rfl

/-- Characterization of `(diagIndex d k) = (i, j)`. -/
theorem diagIndex_eq_iff (d : ℤ) (k i j : ℕ) :
    diagIndex d k = (i, j) ↔ d = (j : ℤ) - i ∧ k = min i j := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : (diagIndex d k).1 = i := congrArg Prod.fst h
    have h2 : (diagIndex d k).2 = j := congrArg Prod.snd h
    exact ⟨by simpa [h1, h2] using (diagIndex_snd_sub_fst d k).symm,
      by simpa [h1, h2] using (min_diagIndex d k).symm⟩
  · rintro ⟨rfl, rfl⟩; exact diagIndex_sub_min i j

end DiagIndex

section DiagSup

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Supremum of the operator norms of the block entries of `T` along the `d`-th diagonal. -/
def diagSup (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) (d : ℤ) : ℝ :=
  ⨆ k : ℕ, ‖blockEntry T (diagIndex d k).1 (diagIndex d k).2‖

theorem diagSup_def (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) (d : ℤ) :
    diagSup T d = ⨆ k : ℕ, ‖blockEntry T (diagIndex d k).1 (diagIndex d k).2‖ := rfl

/-- The norms along any diagonal of a bounded operator are bounded above by `‖T‖`. -/
theorem bddAbove_norm_blockEntry_diagIndex
    (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) (d : ℤ) :
    BddAbove (Set.range fun k : ℕ ↦ ‖blockEntry T (diagIndex d k).1 (diagIndex d k).2‖) :=
  ⟨‖T‖, by rintro _ ⟨k, rfl⟩; exact opNorm_blockEntry_le T _ _⟩

/-- Every diagonal supremum `diagSup T d` is nonnegative. -/
theorem diagSup_nonneg (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) (d : ℤ) :
    0 ≤ diagSup T d := Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Each block entry norm along diagonal `d` is bounded by `diagSup T d`. -/
theorem norm_blockEntry_diagIndex_le_diagSup
    (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) (d : ℤ) (k : ℕ) :
    ‖blockEntry T (diagIndex d k).1 (diagIndex d k).2‖ ≤ diagSup T d :=
  le_ciSup (bddAbove_norm_blockEntry_diagIndex T d) k

/-- Each diagonal supremum `diagSup T d` is bounded by `‖T‖`. -/
theorem diagSup_le_opNorm (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) (d : ℤ) :
    diagSup T d ≤ ‖T‖ := Real.iSup_le (fun _ ↦ opNorm_blockEntry_le T _ _) (norm_nonneg T)

@[simp] theorem diagSup_zero (d : ℤ) :
    diagSup (0 : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) d = 0 := by simp [diagSup_def]

end DiagSup

/-! ### Single-diagonal shift operators -/

section ShiftDiag

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Single-diagonal shift operator on `lp (fun _ : ℕ ↦ H) 2` supported on the `d`-th diagonal
`(diagIndex d k)` with coefficients `A k : H →L[𝕜] H`. -/
def shiftDiagCLM (d : ℤ) (A : ℕ → (H →L[𝕜] H)) (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) :
    lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2 :=
  have hmem : ∀ x : lp (fun _ : ℕ ↦ H) 2,
      let f : ℕ → H := fun i ↦ if 0 ≤ d then A i (x (i + d.toNat))
        else if (-d).toNat ≤ i then A (i - (-d).toNat) (x (i - (-d).toNat)) else 0
      ∃ hx : Memℓp f 2, ‖(⟨f, hx⟩ : lp (fun _ : ℕ ↦ H) 2)‖ ≤ (⨆ k, ‖A k‖) * ‖x‖ := by
    intro x f
    set M : ℝ := ⨆ k, ‖A k‖
    have hM : 0 ≤ M := Real.iSup_nonneg fun _ ↦ norm_nonneg _
    set s : Set ℕ := if 0 ≤ d then Set.univ else {i | (-d).toNat ≤ i}
    set g : ℕ → ℕ := fun i ↦ if 0 ≤ d then i + d.toNat else i - (-d).toNat
    have hg : s.InjOn g := by
      by_cases hd : 0 ≤ d
      · intro i _ j _ hij; simpa [g, hd] using hij
      · intro i hi j hj hij
        simp only [s, hd, ↓reduceIte, Set.mem_ofPred_eq] at hi hj
        simp only [g, hd, ↓reduceIte] at hij; omega
    have hpt : ∀ i : ℕ, ‖f i‖ ≤ M * ‖s.indicator (x ∘ g) i‖ := fun i ↦ by
      by_cases hd : 0 ≤ d
      · simp only [f, hd, ↓reduceIte, s, Set.indicator_univ, Function.comp_apply, g]
        exact (A i).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (le_ciSup hA i) (norm_nonneg _))
      · simp only [f, hd, ↓reduceIte, s, g]
        by_cases hi : (-d).toNat ≤ i
        · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq, Set.indicator_of_mem, Function.comp_apply]
          exact (A _).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (le_ciSup hA _) (norm_nonneg _))
        · simp only [hi, ↓reduceIte, _root_.norm_zero]; exact mul_nonneg hM (norm_nonneg _)
    set y : lp (fun _ : ℕ ↦ H) 2 := ⟨s.indicator (x ∘ g), (lp.memℓp x).indicator_comp hg⟩
    have hy : ‖y‖ ≤ ‖x‖ := lp.norm_le_of_forall_eq_indicator_comp hg fun _ ↦ rfl
    have hsum_le (t : Finset ℕ) :
        ∑ i ∈ t, ‖f i‖ ^ (2 : ℝ≥0∞).toReal ≤ (M * ‖x‖) ^ (2 : ℝ≥0∞).toReal := calc
      ∑ i ∈ t, ‖f i‖ ^ (2 : ℝ≥0∞).toReal
          ≤ ∑ i ∈ t, (M * ‖y i‖) ^ (2 : ℝ≥0∞).toReal := by
            exact Finset.sum_le_sum fun i _ ↦
              Real.rpow_le_rpow (norm_nonneg _) (hpt i) (by norm_num)
        _ = M ^ (2 : ℝ≥0∞).toReal * ∑ i ∈ t, ‖y i‖ ^ (2 : ℝ≥0∞).toReal := by
            simp_rw [Real.mul_rpow hM (norm_nonneg _), ← Finset.mul_sum]
        _ ≤ M ^ (2 : ℝ≥0∞).toReal * ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
            gcongr; exact (lp.sum_rpow_le_norm_rpow (by norm_num) y t).trans (by gcongr)
        _ = (M * ‖x‖) ^ (2 : ℝ≥0∞).toReal := (Real.mul_rpow hM (norm_nonneg x)).symm
    exact ⟨memℓp_gen' hsum_le,
      lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hM (norm_nonneg x)) hsum_le⟩
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ if 0 ≤ d then A i (x (i + d.toNat))
        else if (-d).toNat ≤ i then A (i - (-d).toNat) (x (i - (-d).toNat)) else 0, (hmem x).1⟩
      map_add' := fun x y ↦ lp.ext <| funext fun i ↦ by
        simp only [FunLike.coe_add, lp.coe_mk, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ lp.ext <| funext fun i ↦ by
        simp only [FunLike.coe_smul, lp.coe_mk, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
    (⨆ k, ‖A k‖) fun x ↦ (hmem x).2

theorem shiftDiagCLM_apply_of_nonneg {d : ℤ} (hd : 0 ≤ d) (A : ℕ → (H →L[𝕜] H))
    (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) (x : lp (fun _ : ℕ ↦ H) 2) (i : ℕ) :
    shiftDiagCLM d A hA x i = A i (x (i + d.toNat)) := by
  change (if 0 ≤ d then A i (x (i + d.toNat)) else _) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd hd h

theorem shiftDiagCLM_apply_of_neg {d : ℤ} (hd : d < 0) (A : ℕ → (H →L[𝕜] H))
    (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) (x : lp (fun _ : ℕ ↦ H) 2) (i : ℕ) :
    shiftDiagCLM d A hA x i =
      if (-d).toNat ≤ i then A (i - (-d).toNat) (x (i - (-d).toNat)) else 0 := by
  change (if 0 ≤ d then _ else _) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hd.not_ge

/-- Evaluating `shiftDiagCLM d A hA x` at `(diagIndex d k).1` yields `A k (x (diagIndex d k).2)`.
-/
@[simp, grind =]
theorem shiftDiagCLM_apply_diagIndex (d : ℤ) (A : ℕ → (H →L[𝕜] H))
    (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) (x : lp (fun _ : ℕ ↦ H) 2) (k : ℕ) :
    shiftDiagCLM d A hA x (diagIndex d k).1 = A k (x (diagIndex d k).2) := by
  by_cases hd : 0 ≤ d
  · simp [diagIndex_of_nonneg hd, shiftDiagCLM_apply_of_nonneg hd]
  · have hlt : d < 0 := lt_of_not_ge hd; simp [diagIndex_of_neg hlt, shiftDiagCLM_apply_of_neg hlt]

/-- `shiftDiagCLM d A hA` vanishes on coordinates outside the image of `k ↦ (diagIndex d k).1`. -/
theorem shiftDiagCLM_apply_of_lt_neg {d : ℤ} (hd : d < 0) (A : ℕ → (H →L[𝕜] H))
    (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) (x : lp (fun _ : ℕ ↦ H) 2)
    {i : ℕ} (hi : i < (-d).toNat) : shiftDiagCLM d A hA x i = 0 := by
  rw [shiftDiagCLM_apply_of_neg hd, ite_eq_right_iff.mpr fun h ↦ absurd h hi.not_ge]

/-- `shiftDiagCLM d A hA` sends the single vector at `(diagIndex d k).2` to the single vector at
`(diagIndex d k).1` scaled by `A k`. -/
@[simp, grind =]
theorem shiftDiagCLM_single_diagIndex (d : ℤ) (A : ℕ → (H →L[𝕜] H))
    (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) (k : ℕ) (v : H) :
    shiftDiagCLM d A hA (lp.single 2 (diagIndex d k).2 v) =
      lp.single 2 (diagIndex d k).1 (A k v) := by
  ext i; rcases eq_or_ne i (diagIndex d k).1 with rfl | hi
  · rw [shiftDiagCLM_apply_diagIndex, lp.coeFn_single, Pi.single_eq_same,
      lp.coeFn_single, Pi.single_eq_same]
  · rw [lp.coeFn_single, Pi.single_eq_of_ne hi]
    by_cases hd : 0 ≤ d
    · have hne : i + d.toNat ≠ (diagIndex d k).2 := by simpa [diagIndex_of_nonneg hd] using hi
      rw [shiftDiagCLM_apply_of_nonneg hd, lp.coeFn_single, Pi.single_eq_of_ne hne, map_zero]
    · have hlt : d < 0 := lt_of_not_ge hd; rw [shiftDiagCLM_apply_of_neg hlt]
      split_ifs with hle
      · have hne : i - (-d).toNat ≠ (diagIndex d k).2 := by
          have hne' : i ≠ k + (-d).toNat := by simpa [diagIndex_of_neg hlt] using hi
          rw [diagIndex_of_neg hlt]; dsimp; omega
        rw [lp.coeFn_single, Pi.single_eq_of_ne hne, map_zero]
      · rfl

/-- The operator norm of `shiftDiagCLM d A hA` is at most `⨆ k, ‖A k‖`. -/
theorem norm_shiftDiagCLM_le (d : ℤ) (A : ℕ → (H →L[𝕜] H))
    (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) : ‖shiftDiagCLM d A hA‖ ≤ ⨆ k, ‖A k‖ := by
  dsimp [shiftDiagCLM]
  exact LinearMap.mkContinuous_norm_le _ (Real.iSup_nonneg fun _ ↦ norm_nonneg _) _

/-- Exact operator norm of `shiftDiagCLM d A hA`. -/
@[simp]
theorem norm_shiftDiagCLM (d : ℤ) (A : ℕ → (H →L[𝕜] H))
    (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) : ‖shiftDiagCLM d A hA‖ = ⨆ k, ‖A k‖ := by
  refine le_antisymm (norm_shiftDiagCLM_le d A hA) ?_
  refine Real.iSup_le (fun k ↦ (A k).opNorm_le_bound (norm_nonneg _) fun v ↦ ?_) (norm_nonneg _)
  calc ‖A k v‖ = ‖lp.single (E := fun _ : ℕ ↦ H) 2 (diagIndex d k).1 (A k v)‖ :=
        (lp.norm_single (E := fun _ : ℕ ↦ H) (by norm_num) _ _).symm
    _ = ‖shiftDiagCLM d A hA (lp.single 2 (diagIndex d k).2 v)‖ := by
        rw [shiftDiagCLM_single_diagIndex]
    _ ≤ ‖shiftDiagCLM d A hA‖ * ‖lp.single (E := fun _ : ℕ ↦ H) 2 (diagIndex d k).2 v‖ :=
        (shiftDiagCLM d A hA).le_opNorm _
    _ = ‖shiftDiagCLM d A hA‖ * ‖v‖ := by rw [lp.norm_single (E := fun _ : ℕ ↦ H) (by norm_num)]

/-- Exact block entry formula for `shiftDiagCLM`. -/
@[simp, grind =]
theorem blockEntry_shiftDiagCLM (d : ℤ) (A : ℕ → (H →L[𝕜] H))
    (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) (i j : ℕ) :
    blockEntry (shiftDiagCLM d A hA) i j = if (j : ℤ) - i = d then A (min i j) else 0 := by
  ext v; split_ifs with hij
  · have hij' : diagIndex d (min i j) = (i, j) := by rw [← hij, diagIndex_sub_min]
    have hi : (diagIndex d (min i j)).1 = i := congrArg Prod.fst hij'
    have hj : (diagIndex d (min i j)).2 = j := congrArg Prod.snd hij'
    rw [blockEntry_apply]; nth_rw 1 [← hj]
    rw [shiftDiagCLM_single_diagIndex, hi, lp.coeFn_single, Pi.single_eq_same]
  · rw [blockEntry_apply, zero_apply]; by_cases hd : 0 ≤ d
    · rw [shiftDiagCLM_apply_of_nonneg hd, lp.coeFn_single,
        Pi.single_eq_of_ne (by omega : i + d.toNat ≠ j), map_zero]
    · have hlt : d < 0 := lt_of_not_ge hd; rw [shiftDiagCLM_apply_of_neg hlt]
      split_ifs with hle
      · rw [lp.coeFn_single, Pi.single_eq_of_ne (by omega : i - (-d).toNat ≠ j), map_zero]
      · rfl

/-- The `d`-th diagonal supremum of `shiftDiagCLM d A hA` is `⨆ k, ‖A k‖`, and all other
diagonal suprema vanish. -/
@[simp]
theorem diagSup_shiftDiagCLM (d d' : ℤ) (A : ℕ → (H →L[𝕜] H))
    (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) :
    diagSup (shiftDiagCLM d A hA) d' = if d' = d then ⨆ k, ‖A k‖ else 0 := by
  rw [diagSup_def]; split_ifs with hdd'
  · subst hdd'; simp [blockEntry_shiftDiagCLM]
  · simp [blockEntry_shiftDiagCLM, hdd']

/-- Congruence lemma for `shiftDiagCLM` under function equality `A = B`. -/
theorem shiftDiagCLM_congr {d : ℤ} {A B : ℕ → (H →L[𝕜] H)} (hAB : A = B)
    (hA : BddAbove (Set.range fun k ↦ ‖A k‖)) (hB : BddAbove (Set.range fun k ↦ ‖B k‖)) :
    shiftDiagCLM d A hA = shiftDiagCLM d B hB := by subst hAB; rfl

@[simp]
theorem shiftDiagCLM_zero (d : ℤ) :
    shiftDiagCLM d (fun _ : ℕ ↦ (0 : H →L[𝕜] H))
      (by rw [Set.range_const]; exact bddAbove_singleton) = 0 :=
  norm_le_zero_iff.mp <| (norm_shiftDiagCLM_le _ _ _).trans <| by simp

end ShiftDiag

/-! ### Infinite diagonal sums and the diagonal norm bound -/

section OfDiagonalsDef

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Assemble a family of diagonal operator sequences `A : ℤ → ℕ → (H →L[𝕜] H)` into a bounded
operator on `lp (fun _ : ℕ ↦ H) 2` via the norm-convergent sum of its single-diagonal shifts. -/
def ofDiagonalsCLM (A : ℤ → ℕ → (H →L[𝕜] H))
    (hA : ∀ d, BddAbove (Set.range fun k ↦ ‖A d k‖)) :
    lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2 :=
  ∑' d : ℤ, shiftDiagCLM d (A d) (hA d)

theorem ofDiagonalsCLM_def (A : ℤ → ℕ → (H →L[𝕜] H))
    (hA : ∀ d, BddAbove (Set.range fun k ↦ ‖A d k‖)) :
    ofDiagonalsCLM A hA = ∑' d : ℤ, shiftDiagCLM d (A d) (hA d) := rfl

/-- Operator norm bound for `ofDiagonalsCLM`: `‖ofDiagonalsCLM A hA‖ ≤ ∑' d, ⨆ k, ‖A d k‖`. -/
theorem opNorm_ofDiagonalsCLM_le (A : ℤ → ℕ → (H →L[𝕜] H))
    (hA : ∀ d, BddAbove (Set.range fun k ↦ ‖A d k‖))
    (hsum : Summable fun d : ℤ ↦ ⨆ k, ‖A d k‖) :
    ‖ofDiagonalsCLM A hA‖ ≤ ∑' d : ℤ, ⨆ k, ‖A d k‖ :=
  tsum_of_norm_bounded hsum.hasSum fun d ↦ norm_shiftDiagCLM_le d (A d) (hA d)

end OfDiagonalsDef

section MainTheorems

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]

/-- If the diagonal norm suprema `⨆ k, ‖A d k‖` are summable over `d : ℤ`, then the family of
single-diagonal shift operators `shiftDiagCLM d (A d) (hA d)` is summable in operator norm. -/
theorem summable_shiftDiagCLM (A : ℤ → ℕ → (H →L[𝕜] H))
    (hA : ∀ d, BddAbove (Set.range fun k ↦ ‖A d k‖))
    (hsum : Summable fun d : ℤ ↦ ⨆ k, ‖A d k‖) :
    Summable fun d : ℤ ↦ shiftDiagCLM d (A d) (hA d) :=
  hsum.of_norm_bounded fun d ↦ norm_shiftDiagCLM_le d (A d) (hA d)

/-- Exact block entry formula for `ofDiagonalsCLM` under diagonal summability. -/
theorem blockEntry_ofDiagonalsCLM (A : ℤ → ℕ → (H →L[𝕜] H))
    (hA : ∀ d, BddAbove (Set.range fun k ↦ ‖A d k‖))
    (hsum : Summable fun d : ℤ ↦ ⨆ k, ‖A d k‖) (i j : ℕ) :
    blockEntry (ofDiagonalsCLM A hA) i j = A ((j : ℤ) - i) (min i j) := by
  have hs := summable_shiftDiagCLM A hA hsum
  ext v
  let ev : (lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2) →L[𝕜] H :=
    (coordProj (𝕜 := 𝕜) (H := H) i).comp
      (ContinuousLinearMap.apply 𝕜 (lp (fun _ : ℕ ↦ H) 2) (lp.single 2 j v))
  have hcoord : blockEntry (ofDiagonalsCLM A hA) i j v =
      ∑' d : ℤ, blockEntry (shiftDiagCLM d (A d) (hA d)) i j v := by
    simpa only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ofDiagonalsCLM_def, blockEntry_apply, coordProj_apply] using ev.map_tsum hs
  rw [hcoord]
  have hentry : (fun d : ℤ ↦ blockEntry (shiftDiagCLM d (A d) (hA d)) i j v) =
      fun d : ℤ ↦ if d = (j : ℤ) - i then A ((j : ℤ) - i) (min i j) v else 0 := by
    ext d; by_cases hd : d = (j : ℤ) - i <;> simp [blockEntry_shiftDiagCLM, hd, eq_comm]
  rw [hentry, tsum_ite_eq]

/-- **Diagonal decomposition of bounded operators on `ℓ²(ℕ, H)`.** Any bounded operator `T` whose
diagonal norm suprema `diagSup T` are summable over `ℤ` equals `ofDiagonalsCLM` of its diagonal
block entries. -/
theorem eq_ofDiagonalsCLM_blockEntry (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2)
    (hT : Summable (diagSup T)) :
    T = ofDiagonalsCLM (fun d k ↦ blockEntry T (diagIndex d k).1 (diagIndex d k).2)
      (bddAbove_norm_blockEntry_diagIndex T) := by
  refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := 2)) fun j ↦ ?_
  ext v i
  have hblock := blockEntry_ofDiagonalsCLM
    (fun d k ↦ blockEntry T (diagIndex d k).1 (diagIndex d k).2)
    (bddAbove_norm_blockEntry_diagIndex T) hT i j
  simpa [blockEntry_apply, diagIndex_sub_min] using
    (congrArg (fun f : H →L[𝕜] H ↦ f v) hblock).symm

/-- **Diagonal series decomposition of bounded operators on `ℓ²(ℕ, H)`.** Any bounded operator `T`
with `Summable (diagSup T)` equals the operator-norm-convergent sum over `d : ℤ` of its
single-diagonal shifts. -/
theorem eq_tsum_shiftDiagCLM_blockEntry (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2)
    (hT : Summable (diagSup T)) :
    T = ∑' d : ℤ, shiftDiagCLM d (fun k ↦ blockEntry T (diagIndex d k).1 (diagIndex d k).2)
      (bddAbove_norm_blockEntry_diagIndex T d) := eq_ofDiagonalsCLM_blockEntry T hT

/-- **Diagonal operator norm bound (`Lemma:Norm-over-diagonals`).** For any bounded linear operator
`T` on `lp (fun _ : ℕ ↦ H) 2` whose diagonal norm suprema `diagSup T` are summable over `ℤ`,
`‖T‖ ≤ ∑' d : ℤ, diagSup T d`. -/
theorem opNorm_le_tsum_diagSup (T : lp (fun _ : ℕ ↦ H) 2 →L[𝕜] lp (fun _ : ℕ ↦ H) 2)
    (hT : Summable (diagSup T)) : ‖T‖ ≤ ∑' d : ℤ, diagSup T d := by
  nth_rw 1 [eq_ofDiagonalsCLM_blockEntry T hT]
  exact opNorm_ofDiagonalsCLM_le _ (bddAbove_norm_blockEntry_diagIndex T) hT

end MainTheorems

/-! ### Nontrivial witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

/-- Unilateral backward shift `shiftDiagCLM 1` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
def unilateralShiftSample : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  shiftDiagCLM 1 (fun _ ↦ ContinuousLinearMap.id ℂ ℂ)
    (by rw [Set.range_const]; exact bddAbove_singleton)

theorem unilateralShiftSample_def :
    unilateralShiftSample = shiftDiagCLM 1 (fun _ ↦ ContinuousLinearMap.id ℂ ℂ)
      (by rw [Set.range_const]; exact bddAbove_singleton) := rfl

@[simp, grind =]
theorem unilateralShiftSample_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    unilateralShiftSample x i = x (i + 1) := by
  simpa [unilateralShiftSample] using
    shiftDiagCLM_apply_of_nonneg (zero_le_one' ℤ) (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) _ x i

/-- The unilateral shift is nonzero, has norm `1`, and attains equality in `opNorm_le_tsum_diagSup`.
-/
theorem opNorm_unilateralShiftSample :
    unilateralShiftSample ≠ 0 ∧ ‖unilateralShiftSample‖ = 1 ∧
      Summable (diagSup unilateralShiftSample) ∧
        ‖unilateralShiftSample‖ = ∑' d : ℤ, diagSup unilateralShiftSample d := by
  have hnorm : ‖unilateralShiftSample‖ = 1 := by
    rw [unilateralShiftSample_def, norm_shiftDiagCLM, ContinuousLinearMap.norm_id, ciSup_const]
  have hdiag : diagSup unilateralShiftSample = fun d : ℤ ↦ if d = 1 then (1 : ℝ) else 0 := by
    ext d; rw [unilateralShiftSample_def, diagSup_shiftDiagCLM]
    simp [ContinuousLinearMap.norm_id, ciSup_const]
  have hsum : Summable (diagSup unilateralShiftSample) :=
    hdiag ▸ (hasSum_ite_eq (1 : ℤ) (1 : ℝ)).summable
  exact ⟨fun h0 ↦ by simp [h0] at hnorm, hnorm, hsum, hnorm.trans (by rw [hdiag, tsum_ite_eq])⟩

/-- Concrete tridiagonal operator on `lp (fun _ : ℕ ↦ ℂ) 2` assembled via `ofDiagonalsCLM`. -/
def tridiagSample : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ofDiagonalsCLM (fun d _k ↦ if |d| ≤ 1 then ContinuousLinearMap.id ℂ ℂ else 0)
    fun _ ↦ ⟨1, by rintro _ ⟨_, rfl⟩; dsimp; split_ifs <;> simp⟩

theorem tridiagSample_def :
    tridiagSample = ofDiagonalsCLM (fun d _k ↦ if |d| ≤ 1 then ContinuousLinearMap.id ℂ ℂ else 0)
      fun _ ↦ ⟨1, by rintro _ ⟨_, rfl⟩; dsimp; split_ifs <;> simp⟩ := rfl

private lemma summable_tridiagFamily_sup :
    Summable fun d : ℤ ↦ ⨆ _k : ℕ, ‖if |d| ≤ 1 then ContinuousLinearMap.id ℂ ℂ else 0‖ :=
  summable_of_ne_finset_zero (s := {-1, 0, 1}) fun d hd ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    simp [show ¬ |d| ≤ 1 by rw [abs_le]; omega]

@[simp, grind =]
theorem blockEntry_tridiagSample (i j : ℕ) :
    blockEntry tridiagSample i j =
      if |(j : ℤ) - i| ≤ 1 then ContinuousLinearMap.id ℂ ℂ else 0 := by
  rw [tridiagSample_def]; exact blockEntry_ofDiagonalsCLM _ _ summable_tridiagFamily_sup i j

/-- The tridiagonal operator `tridiagSample` is a nontrivial active witness for
`opNorm_le_tsum_diagSup`, satisfying `1 ≤ ‖tridiagSample‖ ≤ 3`. -/
theorem opNorm_tridiagSample_le :
    tridiagSample ≠ 0 ∧ 0 < ‖tridiagSample‖ ∧ Summable (diagSup tridiagSample) ∧
      ‖tridiagSample‖ ≤ ∑' d : ℤ, diagSup tridiagSample d ∧
        ∑' d : ℤ, diagSup tridiagSample d = 3 := by
  have hge : 1 ≤ ‖tridiagSample‖ := by simpa using opNorm_blockEntry_le tridiagSample 0 0
  have hpos : 0 < ‖tridiagSample‖ := lt_of_lt_of_le one_pos hge
  have hdiag : diagSup tridiagSample = fun d : ℤ ↦ if |d| ≤ 1 then (1 : ℝ) else 0 := by
    ext d; rw [diagSup_def]; simp only [blockEntry_tridiagSample, diagIndex_snd_sub_fst]
    split_ifs <;> simp [ContinuousLinearMap.norm_id, ciSup_const]
  have hzero : ∀ d ∉ ({-1, 0, 1} : Finset ℤ), diagSup tridiagSample d = 0 := fun d hd ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [hdiag]; exact ite_eq_right_iff.mpr fun h ↦ absurd (abs_le.mp h) (by omega)
  have hsum : Summable (diagSup tridiagSample) := summable_of_ne_finset_zero hzero
  have htsum : ∑' d : ℤ, diagSup tridiagSample d = 3 := by
    rw [tsum_eq_sum hzero, hdiag, Finset.sum_congr rfl fun d hd ↦ ite_eq_left_iff.mpr fun h ↦
      absurd (by simp only [Finset.mem_insert, Finset.mem_singleton] at hd; rw [abs_le]; omega) h]
    norm_num
  exact ⟨norm_pos_iff.mp hpos, hpos, hsum, opNorm_le_tsum_diagSup tridiagSample hsum, htsum⟩

end Witnesses

end lp
