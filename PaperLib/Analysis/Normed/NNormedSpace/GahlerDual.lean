module

public import PaperLib.Analysis.Normed.NNormedSpace.BoundedFunctional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Submodule

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Gähler's Canonical `2`-Norm and the Pangalela--Gunawan `2`-Dual Theorem

This module constructs Gähler's canonical linear `2`-norm `PaperLib.NormedSpace.gahlerTwoNorm E`
(`PaperLib.NNorm 2 E`) on an arbitrary real normed space `(E, ‖·‖)`, proves Pangalela--Gunawan's
characterization of the `(2, 2)`-dual space
`PaperLib.NormedSpace.BoundedNFunctional (PaperLib.NormedSpace.gahlerTwoNorm E)` as the closed
subspace `PaperLib.NormedSpace.antisymmBilinSubmodule E` of antisymmetric continuous bilinear forms
on `E` with sharp universal norm bounds `(1 / 2) * ‖B‖ ≤ ‖f‖ ≤ ‖B‖`, and establishes sharpness of
both constants on `EuclideanSpace ℝ (Fin 2)` (`ℓ²₂`) and `Fin 2 → ℝ` (`ℓ∞₂`).

## Main definitions

* `PaperLib.NormedSpace.gahlerTwoNormSet`, `PaperLib.NormedSpace.gahlerTwoNormFun`,
  `PaperLib.NormedSpace.gahlerTwoNorm`: Gähler's canonical `2`-norm on any real normed space `E`
  packaged as `PaperLib.NNorm 2 E`.
* `PaperLib.NormedSpace.antisymmBilinSubmodule`: the closed `ℝ`-submodule of antisymmetric
  continuous bilinear forms on `E`.
* `PaperLib.NormedSpace.BoundedNFunctional.toContinuousBilin`,
  `PaperLib.NormedSpace.BoundedNFunctional.toContinuousMultilinearMap`,
  `PaperLib.NormedSpace.gahlerDualEquivAntisymmBilin`: Pangalela--Gunawan continuous linear
  equivalence between the canonical `2`-dual and antisymmetric continuous bilinear forms.
* `PaperLib.NormedSpace.euclideanDet2`, `PaperLib.NormedSpace.piDet2`: planar signed-area
  `2`-functionals on `EuclideanSpace ℝ (Fin 2)` and `Fin 2 → ℝ`.

## Main results

* `PaperLib.NormedSpace.zero_mem_gahlerTwoNormSet`,
  `PaperLib.NormedSpace.nonempty_gahlerTwoNormSet`,
  `PaperLib.NormedSpace.bddAbove_gahlerTwoNormSet`,
  `PaperLib.NormedSpace.gahlerTwoNormFun_eq_sSup_abs`,
  `PaperLib.NormedSpace.gahlerTwoNormFun_le_two_mul_norm`,
  `PaperLib.NormedSpace.gahlerTwoNormFun_nonneg`,
  `PaperLib.NormedSpace.norm_mul_norm_sub_smul_le_gahlerTwoNormFun`,
  `PaperLib.NormedSpace.gahlerTwoNormFun_comm`,
  `PaperLib.NormedSpace.gahlerTwoNormFun_smul_left`,
  `PaperLib.NormedSpace.gahlerTwoNormFun_add_left`,
  `PaperLib.NormedSpace.gahlerTwoNormFun_eq_zero_iff`: extremal properties, Hahn--Banach lower
  bound, and `2`-norm axioms for Gähler's canonical `2`-norm.
* `PaperLib.NormedSpace.exists_bound_gahlerTwoNorm_iff`,
  `PaperLib.NormedSpace.isClosed_antisymmBilinSubmodule`,
  `PaperLib.NormedSpace.BoundedNFunctional.norm_toContinuousMultilinearMap`,
  `PaperLib.NormedSpace.BoundedNFunctional.norm_toContinuousBilin_bounds`: Pangalela--Gunawan
  characterization and sharp universal norm bounds `(1 / 2) * ‖f.toContinuousBilin‖ ≤ ‖f‖ ≤
  ‖f.toContinuousBilin‖`.
* `PaperLib.NormedSpace.gahlerTwoNorm_euclideanSpace_fin2_apply`,
  `PaperLib.NormedSpace.gahlerTwoNorm_euclideanSpace_single`,
  `PaperLib.NormedSpace.norm_euclideanDet2`,
  `PaperLib.NormedSpace.norm_toContinuousBilin_euclideanDet2`,
  `PaperLib.NormedSpace.gahlerTwoNorm_pi_fin2_apply`,
  `PaperLib.NormedSpace.gahlerTwoNorm_pi_fin2_pair`,
  `PaperLib.NormedSpace.norm_piDet2`,
  `PaperLib.NormedSpace.norm_toContinuousBilin_piDet2`: sharpness of both Pangalela--Gunawan
  constants on `EuclideanSpace ℝ (Fin 2)` and `Fin 2 → ℝ`.

## References

* S. Gähler, *Lineare 2-normierte Räume*, Math. Nachr. **28** (1964), 1–43.
* S. Gähler, *Untersuchungen über verallgemeinerte $m$-metrische Räume. I*, Math. Nachr. **40**
  (1969), 165–189.
* R. W. Freese and S. Gähler, *Remarks on Semi-2-Normed Spaces*, Math. Nachr. **105** (1982),
  no. 1, 151–161.
* Y. E. P. Pangalela and H. Gunawan, *The $n$-dual space of the space of $p$-summable sequences*,
  Math. Bohem. **138** (2013), no. 4, 439–448.
* Akshay S. Rane, *A note on the 2-dual space of $L^p[0,1]$*, arXiv:2106.04394 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace NormedSpace

private lemma fin2_cons_eq {α : Type*} (x : Fin 2 → α) : ![x 0, x 1] = x := by
  ext i; fin_cases i <;> rfl

private lemma update_cons_zero {α : Type*} (u v w : α) :
    Function.update (![u, v] : Fin 2 → α) 0 w = ![w, v] := by
  ext i; fin_cases i <;> rfl

private lemma update_cons_one {α : Type*} (u v w : α) :
    Function.update (![u, v] : Fin 2 → α) 1 w = ![u, w] := by
  ext i; fin_cases i <;> rfl

/-! ### Gähler's canonical `2`-norm on a real normed space -/

section GahlerTwoNorm

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E]

/-- The set of `2 × 2` dual determinants `φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁` as `φ₁, φ₂` range over
the closed unit ball of `StrongDual ℝ E`. -/
def gahlerTwoNormSet (x₁ x₂ : E) : Set ℝ :=
  { r : ℝ | ∃ φ₁ φ₂ : StrongDual ℝ E, ‖φ₁‖ ≤ 1 ∧ ‖φ₂‖ ≤ 1 ∧ r = φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁ }

/-- Definitional unfolding of `gahlerTwoNormSet`. -/
theorem gahlerTwoNormSet_def (x₁ x₂ : E) : gahlerTwoNormSet x₁ x₂ =
    { r : ℝ | ∃ φ₁ φ₂ : StrongDual ℝ E, ‖φ₁‖ ≤ 1 ∧ ‖φ₂‖ ≤ 1 ∧
      r = φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁ } := by rfl

/-- Membership characterization for `gahlerTwoNormSet x₁ x₂`. -/
@[grind =]
theorem mem_gahlerTwoNormSet_iff {x₁ x₂ : E} {r : ℝ} :
    r ∈ gahlerTwoNormSet x₁ x₂ ↔ ∃ φ₁ φ₂ : StrongDual ℝ E, ‖φ₁‖ ≤ 1 ∧ ‖φ₂‖ ≤ 1 ∧
      r = φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁ := by rfl

/-- Gähler's canonical `2`-norm function `sSup (gahlerTwoNormSet x₁ x₂)` on a real normed space. -/
noncomputable def gahlerTwoNormFun (x₁ x₂ : E) : ℝ := sSup (gahlerTwoNormSet x₁ x₂)

/-- Definitional unfolding of `gahlerTwoNormFun`. -/
theorem gahlerTwoNormFun_def (x₁ x₂ : E) :
    gahlerTwoNormFun x₁ x₂ = sSup (gahlerTwoNormSet x₁ x₂) := by rfl

/-- Zero belongs to `gahlerTwoNormSet x₁ x₂`, witnessed by `φ₁ = 0` and `φ₂ = 0`. -/
theorem zero_mem_gahlerTwoNormSet (x₁ x₂ : E) : (0 : ℝ) ∈ gahlerTwoNormSet x₁ x₂ :=
  ⟨0, 0, by simp, by simp, by simp⟩

/-- `gahlerTwoNormSet x₁ x₂` is always nonempty. -/
theorem nonempty_gahlerTwoNormSet (x₁ x₂ : E) : (gahlerTwoNormSet x₁ x₂).Nonempty :=
  ⟨0, zero_mem_gahlerTwoNormSet x₁ x₂⟩

private lemma abs_det_le_two_mul_norm {φ₁ φ₂ : StrongDual ℝ E} (hφ₁ : ‖φ₁‖ ≤ 1) (hφ₂ : ‖φ₂‖ ≤ 1)
    (x₁ x₂ : E) : |φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁| ≤ 2 * ‖x₁‖ * ‖x₂‖ := by
  have hb : ∀ (φ : StrongDual ℝ E), ‖φ‖ ≤ 1 → ∀ y : E, |φ y| ≤ ‖y‖ := fun φ hφ y ↦
    (φ.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hφ)
  have hsub := abs_sub (φ₁ x₁ * φ₂ x₂) (φ₁ x₂ * φ₂ x₁)
  rw [abs_mul, abs_mul] at hsub
  have hp1 := mul_le_mul (hb φ₁ hφ₁ x₁) (hb φ₂ hφ₂ x₂) (abs_nonneg _) (norm_nonneg _)
  have hp2 := mul_le_mul (hb φ₁ hφ₁ x₂) (hb φ₂ hφ₂ x₁) (abs_nonneg _) (norm_nonneg _)
  linarith

/-- `gahlerTwoNormSet x₁ x₂` is bounded above by `2 * ‖x₁‖ * ‖x₂‖`. -/
theorem bddAbove_gahlerTwoNormSet (x₁ x₂ : E) : BddAbove (gahlerTwoNormSet x₁ x₂) := by
  refine ⟨2 * ‖x₁‖ * ‖x₂‖, ?_⟩; rintro _ ⟨_, _, hφ₁, hφ₂, rfl⟩
  exact (le_abs_self _).trans (abs_det_le_two_mul_norm hφ₁ hφ₂ x₁ x₂)

private lemma abs_mem_gahlerTwoNormSet {x₁ x₂ : E} {r : ℝ} (hr : r ∈ gahlerTwoNormSet x₁ x₂) :
    |r| ∈ gahlerTwoNormSet x₁ x₂ := by
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩ := hr
  rcases le_total 0 (φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁) with h | h
  · exact ⟨φ₁, φ₂, hφ₁, hφ₂, abs_of_nonneg h⟩
  · exact ⟨-φ₁, φ₂, by simpa using hφ₁, hφ₂, by rw [abs_of_nonpos h]; simp; ring⟩

/-- `gahlerTwoNormFun x₁ x₂` equals the supremum of `|φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁|` over the
closed unit ball of `StrongDual ℝ E`. -/
theorem gahlerTwoNormFun_eq_sSup_abs (x₁ x₂ : E) :
    gahlerTwoNormFun x₁ x₂ = sSup { r : ℝ | ∃ φ₁ φ₂ : StrongDual ℝ E, ‖φ₁‖ ≤ 1 ∧ ‖φ₂‖ ≤ 1 ∧
      r = |φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁| } := by
  let Sabs : Set ℝ := { r : ℝ | ∃ φ₁ φ₂ : StrongDual ℝ E, ‖φ₁‖ ≤ 1 ∧ ‖φ₂‖ ≤ 1 ∧
    r = |φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁| }
  have hsub : Sabs ⊆ gahlerTwoNormSet x₁ x₂ := by
    rintro _ ⟨φ₁, φ₂, h₁, h₂, rfl⟩; exact abs_mem_gahlerTwoNormSet ⟨φ₁, φ₂, h₁, h₂, rfl⟩
  have hbdd : BddAbove Sabs := (bddAbove_gahlerTwoNormSet x₁ x₂).mono hsub
  rw [gahlerTwoNormFun_def]
  refine le_antisymm (csSup_le (nonempty_gahlerTwoNormSet x₁ x₂) ?_)
    (csSup_le ⟨0, 0, 0, by simp, by simp, by simp⟩ fun _ hr ↦
      le_csSup (bddAbove_gahlerTwoNormSet x₁ x₂) (hsub hr))
  rintro _ ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
  exact (le_abs_self _).trans (le_csSup hbdd ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩)

/-- Universal upper bound `gahlerTwoNormFun x₁ x₂ ≤ 2 * ‖x₁‖ * ‖x₂‖`. -/
theorem gahlerTwoNormFun_le_two_mul_norm (x₁ x₂ : E) :
    gahlerTwoNormFun x₁ x₂ ≤ 2 * ‖x₁‖ * ‖x₂‖ := by
  rw [gahlerTwoNormFun_def]
  refine csSup_le (nonempty_gahlerTwoNormSet x₁ x₂) ?_; rintro _ ⟨_, _, hφ₁, hφ₂, rfl⟩
  exact (le_abs_self _).trans (abs_det_le_two_mul_norm hφ₁ hφ₂ x₁ x₂)

/-- Nonnegativity of `gahlerTwoNormFun x₁ x₂`. -/
theorem gahlerTwoNormFun_nonneg (x₁ x₂ : E) : 0 ≤ gahlerTwoNormFun x₁ x₂ := by
  rw [gahlerTwoNormFun_def]
  exact le_csSup (bddAbove_gahlerTwoNormSet x₁ x₂) (zero_mem_gahlerTwoNormSet x₁ x₂)

/-- Hahn--Banach projection lower bound: if `x₁ ≠ 0` and `φ₁ : StrongDual ℝ E` satisfies
`‖φ₁‖ ≤ 1` and `φ₁ x₁ = ‖x₁‖`, then `‖x₁‖ * ‖x₂ - (φ₁ x₂ / ‖x₁‖) • x₁‖ ≤ gahlerTwoNormFun x₁ x₂`.
-/
theorem norm_mul_norm_sub_smul_le_gahlerTwoNormFun {x₁ : E} (hx₁ : x₁ ≠ 0) (x₂ : E)
    {φ₁ : StrongDual ℝ E} (hφ₁ : ‖φ₁‖ ≤ 1) (hφ₁x₁ : φ₁ x₁ = ‖x₁‖) :
    ‖x₁‖ * ‖x₂ - (φ₁ x₂ / ‖x₁‖) • x₁‖ ≤ gahlerTwoNormFun x₁ x₂ := by
  let w : E := x₂ - (φ₁ x₂ / ‖x₁‖) • x₁
  have hφ₁w : φ₁ w = 0 := by
    simp [w, map_sub, map_smul, hφ₁x₁, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx₁)]
  obtain ⟨φ₂, hφ₂, hφ₂w⟩ := exists_dual_vector'' ℝ w
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hφ₂w
  have hdet : φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁ = ‖x₁‖ * ‖w‖ := by
    have hw : φ₁ x₁ * φ₂ w - φ₁ w * φ₂ x₁ = φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁ := by
      simp only [w, map_sub, map_smul, smul_eq_mul]; ring
    rw [← hw, hφ₁x₁, hφ₂w, hφ₁w]; ring
  rw [gahlerTwoNormFun_def]
  exact le_csSup (bddAbove_gahlerTwoNormSet x₁ x₂) ⟨φ₁, φ₂, hφ₁, hφ₂, hdet.symm⟩

/-- Symmetry `gahlerTwoNormFun x₂ x₁ = gahlerTwoNormFun x₁ x₂`. -/
theorem gahlerTwoNormFun_comm (x₁ x₂ : E) :
    gahlerTwoNormFun x₂ x₁ = gahlerTwoNormFun x₁ x₂ := by
  have hEq : gahlerTwoNormSet x₂ x₁ = gahlerTwoNormSet x₁ x₂ := by
    ext r; constructor <;> · rintro ⟨φ₁, φ₂, h₁, h₂, rfl⟩; exact ⟨φ₂, φ₁, h₂, h₁, by ring⟩
  rw [gahlerTwoNormFun_def, gahlerTwoNormFun_def, hEq]

private lemma gahlerTwoNormFun_smul_left_le (c : ℝ) (x₁ x₂ : E) :
    gahlerTwoNormFun (c • x₁) x₂ ≤ |c| * gahlerTwoNormFun x₁ x₂ := by
  rw [gahlerTwoNormFun_def]
  refine csSup_le (nonempty_gahlerTwoNormSet (c • x₁) x₂) ?_; rintro r ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
  let d : ℝ := φ₁ x₁ * φ₂ x₂ - φ₁ x₂ * φ₂ x₁
  have hd : |d| ≤ gahlerTwoNormFun x₁ x₂ := by
    rw [gahlerTwoNormFun_def]
    exact le_csSup (bddAbove_gahlerTwoNormSet x₁ x₂)
      (abs_mem_gahlerTwoNormSet ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩)
  calc φ₁ (c • x₁) * φ₂ x₂ - φ₁ x₂ * φ₂ (c • x₁) = c * d := by simp [d]; ring
    _ ≤ |c| * |d| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |c| * gahlerTwoNormFun x₁ x₂ := mul_le_mul_of_nonneg_left hd (abs_nonneg c)

/-- Homogeneity of `gahlerTwoNormFun` in its first argument. -/
theorem gahlerTwoNormFun_smul_left (c : ℝ) (x₁ x₂ : E) :
    gahlerTwoNormFun (c • x₁) x₂ = |c| * gahlerTwoNormFun x₁ x₂ := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact le_antisymm (by simpa using gahlerTwoNormFun_smul_left_le 0 x₁ x₂)
      (by simpa using gahlerTwoNormFun_nonneg 0 x₂)
  · refine le_antisymm (gahlerTwoNormFun_smul_left_le c x₁ x₂) ?_
    have hinv := gahlerTwoNormFun_smul_left_le c⁻¹ (c • x₁) x₂
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    simpa [mul_inv_cancel_left₀ (abs_ne_zero.mpr hc)] using
      mul_le_mul_of_nonneg_left hinv (abs_nonneg c)

/-- Subadditivity of `gahlerTwoNormFun` in its first argument. -/
theorem gahlerTwoNormFun_add_left (u v x₂ : E) :
    gahlerTwoNormFun (u + v) x₂ ≤ gahlerTwoNormFun u x₂ + gahlerTwoNormFun v x₂ := by
  rw [gahlerTwoNormFun_def]
  refine csSup_le (nonempty_gahlerTwoNormSet (u + v) x₂) ?_; rintro r ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
  have hu : φ₁ u * φ₂ x₂ - φ₁ x₂ * φ₂ u ≤ gahlerTwoNormFun u x₂ := by
    rw [gahlerTwoNormFun_def]
    exact le_csSup (bddAbove_gahlerTwoNormSet u x₂) ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
  have hv : φ₁ v * φ₂ x₂ - φ₁ x₂ * φ₂ v ≤ gahlerTwoNormFun v x₂ := by
    rw [gahlerTwoNormFun_def]
    exact le_csSup (bddAbove_gahlerTwoNormSet v x₂) ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
  linarith [show φ₁ (u + v) * φ₂ x₂ - φ₁ x₂ * φ₂ (u + v) =
    (φ₁ u * φ₂ x₂ - φ₁ x₂ * φ₂ u) + (φ₁ v * φ₂ x₂ - φ₁ x₂ * φ₂ v) by simp [map_add]; ring]

/-- Degeneracy characterization: `gahlerTwoNormFun (x 0) (x 1) = 0 ↔ ¬ LinearIndependent ℝ x`. -/
theorem gahlerTwoNormFun_eq_zero_iff (x : Fin 2 → E) :
    gahlerTwoNormFun (x 0) (x 1) = 0 ↔ ¬ LinearIndependent ℝ x := by
  constructor
  · intro h0 hx
    have hx0 : x 0 ≠ 0 := hx.ne_zero 0
    obtain ⟨φ₁, hφ₁, hφ₁x⟩ := exists_dual_vector'' ℝ (x 0)
    have hle := norm_mul_norm_sub_smul_le_gahlerTwoNormFun hx0 (x 1) hφ₁ hφ₁x; rw [h0] at hle
    have hsub : x 1 - (φ₁ (x 1) / ‖x 0‖) • x 0 = 0 :=
      (mul_eq_zero.mp (le_antisymm hle (by positivity))).resolve_left (norm_ne_zero_iff.mpr hx0)
        |> norm_eq_zero.mp
    let g : Fin 2 → ℝ := ![-(φ₁ (x 1) / ‖x 0‖), 1]
    have hsum : ∑ i : Fin 2, g i • x i = 0 := by
      rw [Fin.sum_univ_two]; simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul,
        one_smul]; simpa [sub_eq_add_neg, add_comm] using hsub
    have hg1 : g 1 = 0 := Fintype.linearIndependent_iff.mp hx g hsum 1; norm_num [g] at hg1
  · intro hdep
    obtain ⟨g, hsum, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hdep
    rw [Fin.sum_univ_two] at hsum
    have hset : gahlerTwoNormSet (x 0) (x 1) = {0} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem_gahlerTwoNormSet _ _, ?_⟩
      rintro r ⟨φ₁, φ₂, _, _, rfl⟩
      have hlin := congrArg φ₁ hsum; have hlin₂ := congrArg φ₂ hsum
      simp only [map_add, map_smul, smul_eq_mul, map_zero] at hlin hlin₂
      fin_cases i
      · have hm : g 0 * (φ₁ (x 0) * φ₂ (x 1) - φ₁ (x 1) * φ₂ (x 0)) = 0 := by
          linear_combination φ₂ (x 1) * hlin - φ₁ (x 1) * hlin₂
        exact (mul_eq_zero.mp hm).resolve_left hgi
      · have hm : g 1 * (φ₁ (x 0) * φ₂ (x 1) - φ₁ (x 1) * φ₂ (x 0)) = 0 := by
          linear_combination φ₁ (x 0) * hlin₂ - φ₂ (x 0) * hlin
        exact (mul_eq_zero.mp hm).resolve_left hgi
    rw [gahlerTwoNormFun_def, hset, csSup_singleton]

variable (E) in
/-- Gähler's canonical linear `2`-norm on an arbitrary real normed space `E`. -/
noncomputable def gahlerTwoNorm : NNorm 2 E :=
  NNorm.ofHeadLast (le_refl 2) (fun x ↦ gahlerTwoNormFun (x 0) (x 1))
    gahlerTwoNormFun_eq_zero_iff
    (fun x σ ↦ by
      rcases Fin.eq_zero_or_eq_succ (σ 0) with h0 | ⟨j, hj⟩
      · rcases Fin.eq_zero_or_eq_succ (σ 1) with h1 | ⟨k, hk⟩
        · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
        · fin_cases k; simp [h0, hk]
      · fin_cases j; rcases Fin.eq_zero_or_eq_succ (σ 1) with h1 | ⟨k, hk⟩
        · simp [hj, h1, gahlerTwoNormFun_comm]
        · fin_cases k; exact absurd (σ.injective (hk.trans hj.symm)) (by decide))
    (fun x c ↦ by
      have h0 : (Function.update x ⟨2 - 1, by omega⟩ (c • x ⟨2 - 1, by omega⟩)) 0 = x 0 := by
        simp [Function.update_of_ne]
      have h1 : (Function.update x ⟨2 - 1, by omega⟩ (c • x ⟨2 - 1, by omega⟩)) 1 = c • x 1 := by
        simp [show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl]
      rw [h0, h1, gahlerTwoNormFun_comm, gahlerTwoNormFun_smul_left, gahlerTwoNormFun_comm])
    (fun x y μ ↦ by
      rw [show (0 : Fin 2) = ⟨0, by omega⟩ from rfl,
        show (1 : Fin 2) = ⟨0 + 1, by omega⟩ from rfl, nnormCons_zero, nnormCons_succ_mk,
        nnormCons_zero, nnormCons_succ_mk, nnormCons_zero, nnormCons_succ_mk]
      exact gahlerTwoNormFun_add_left x y (μ 0))

@[simp, grind =]
theorem gahlerTwoNorm_apply (x : Fin 2 → E) :
    gahlerTwoNorm E x = gahlerTwoNormFun (x 0) (x 1) := by rfl

/-! ### Pangalela--Gunawan theorem characterizing the canonical `2`-dual -/

private lemma antisymm_bound_gahlerTwoNorm (B : (Fin 2 → E) →ₘₗ[ℝ] ℝ)
    (hanti : ∀ u v : E, B ![u, v] = -B ![v, u]) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u v : E, |B ![u, v]| ≤ M * ‖u‖ * ‖v‖) (x : Fin 2 → E) :
    |B x| ≤ M * gahlerTwoNorm E x := by
  rw [← fin2_cons_eq x]; simp only [gahlerTwoNorm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hx0 : x 0 = 0
  · have hB0 : B ![x 0, x 1] = 0 := by
      have hupd : (![x 0, x 1] : Fin 2 → E) = Function.update ![x 0, x 1] 0 0 := by
        ext i; fin_cases i <;> simp [hx0]
      rw [hupd]; exact B.map_coord_zero 0 (Function.update_self 0 0 _)
    rw [hB0, abs_zero]; exact mul_nonneg hM (gahlerTwoNormFun_nonneg _ _)
  · obtain ⟨φ₁, hφ₁, hφ₁x⟩ := exists_dual_vector'' ℝ (x 0)
    let c : ℝ := φ₁ (x 1) / ‖x 0‖; let w : E := x 1 - c • x 0
    have hdiag : B ![x 0, x 0] = 0 := by linarith [hanti (x 0) (x 0)]
    have hBw : B ![x 0, w] = B ![x 0, x 1] := by
      have hw : (![x 0, w] : Fin 2 → E) = Function.update ![x 0, x 1] 1 (x 1 + (-c) • x 0) := by
        ext i; fin_cases i <;> simp [w, sub_eq_add_neg, neg_smul]
      rw [hw, B.map_update_add, B.map_update_smul, update_cons_one, update_cons_one, hdiag]; simp
    have hbw_le : |B ![x 0, w]| ≤ M * (‖x 0‖ * ‖w‖) := by rw [← mul_assoc]; exact hbound (x 0) w
    exact (congrArg abs hBw.symm).trans_le <| hbw_le.trans <|
      mul_le_mul_of_nonneg_left (norm_mul_norm_sub_smul_le_gahlerTwoNormFun hx0 (x 1) hφ₁ hφ₁x) hM

/-- **Pangalela--Gunawan characterization**: a real bilinear `2`-functional `B` on `E` is bounded
with respect to Gähler's canonical `2`-norm if and only if `B` is antisymmetric and bounded as a
bilinear form with respect to `‖·‖`. -/
theorem exists_bound_gahlerTwoNorm_iff (B : (Fin 2 → E) →ₘₗ[ℝ] ℝ) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin 2 → E, |B x| ≤ K * gahlerTwoNorm E x) ↔
      (∀ u v : E, B ![u, v] = -B ![v, u]) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : E, |B ![u, v]| ≤ M * ‖u‖ * ‖v‖ := by
  refine ⟨fun ⟨K, hK0, hK⟩ ↦ ?_, fun ⟨hanti, M, hM0, hM⟩ ↦
    ⟨M, hM0, antisymm_bound_gahlerTwoNorm B hanti hM0 hM⟩⟩
  let f : BoundedNFunctional (gahlerTwoNorm E) := ⟨B, K, hK0, hK⟩
  refine ⟨fun u v ↦ f.apply_swap_two v u, 2 * K, by positivity, fun u v ↦ ?_⟩
  simpa [mul_assoc, mul_left_comm] using
    (hK ![u, v]).trans (mul_le_mul_of_nonneg_left (gahlerTwoNormFun_le_two_mul_norm u v) hK0)

variable (E) in
/-- The `ℝ`-submodule of antisymmetric continuous bilinear forms on `E`. -/
def antisymmBilinSubmodule : Submodule ℝ (E →L[ℝ] E →L[ℝ] ℝ) where
  carrier := { B : E →L[ℝ] E →L[ℝ] ℝ | ∀ u v : E, B u v = -B v u }
  zero_mem' _ _ := by simp
  add_mem' {B₁ B₂} h₁ h₂ u v := by simp [h₁ u v, h₂ u v]; ring
  smul_mem' _ {B} hB u v := by simp [hB u v]

/-- Membership characterization for `antisymmBilinSubmodule E`. -/
@[grind =]
theorem mem_antisymmBilinSubmodule_iff {B : E →L[ℝ] E →L[ℝ] ℝ} :
    B ∈ antisymmBilinSubmodule E ↔ ∀ u v : E, B u v = -B v u := by rfl

/-- The submodule `antisymmBilinSubmodule E` is closed in `E →L[ℝ] E →L[ℝ] ℝ`. -/
theorem isClosed_antisymmBilinSubmodule :
    IsClosed (antisymmBilinSubmodule E : Set (E →L[ℝ] E →L[ℝ] ℝ)) := by
  have hEq : (antisymmBilinSubmodule E : Set (E →L[ℝ] E →L[ℝ] ℝ)) =
      ⋂ (u : E) (v : E), { B : E →L[ℝ] E →L[ℝ] ℝ | B u v = -B v u } := by
    ext; simp [mem_antisymmBilinSubmodule_iff]
  rw [hEq]; refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_eq ?_ ?_
  · exact ((ContinuousLinearMap.apply ℝ ℝ v).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)).continuous
  · exact (((ContinuousLinearMap.apply ℝ ℝ u).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).continuous).neg

namespace BoundedNFunctional

private lemma abs_apply_le_two_norm (f : BoundedNFunctional (gahlerTwoNorm E)) (u v : E) :
    |f ![u, v]| ≤ 2 * ‖f‖ * ‖u‖ * ‖v‖ := by
  calc
    |f ![u, v]| ≤ ‖f‖ * gahlerTwoNorm E ![u, v] := f.abs_apply_le_norm_mul ![u, v]
    _ ≤ ‖f‖ * (2 * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (gahlerTwoNormFun_le_two_mul_norm u v) (norm_nonneg f)
    _ = 2 * ‖f‖ * ‖u‖ * ‖v‖ := by ring

/-- Continuous bilinear form `E →L[ℝ] E →L[ℝ] ℝ` associated to `f`. -/
noncomputable def toContinuousBilin (f : BoundedNFunctional (gahlerTwoNorm E)) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ f ![u, v])
      (fun u₁ u₂ v ↦ by simpa only [update_cons_zero, toMultilinearMap_apply] using
        f.toMultilinearMap.map_update_add ![u₁, v] 0 u₁ u₂)
      (fun c u v ↦ by simpa only [update_cons_zero, toMultilinearMap_apply, smul_eq_mul,
          RingHom.id_apply] using
        f.toMultilinearMap.map_update_smul ![u, v] 0 c u)
      (fun u v₁ v₂ ↦ by simpa only [update_cons_one, toMultilinearMap_apply] using
        f.toMultilinearMap.map_update_add ![u, v₁] 1 v₁ v₂)
      (fun c u v ↦ by simpa only [update_cons_one, toMultilinearMap_apply, smul_eq_mul,
          RingHom.id_apply] using
        f.toMultilinearMap.map_update_smul ![u, v] 1 c v))
    (2 * ‖f‖) fun u v ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs]; exact f.abs_apply_le_two_norm u v

@[simp, grind =]
theorem toContinuousBilin_apply (f : BoundedNFunctional (gahlerTwoNorm E)) (u v : E) :
    f.toContinuousBilin u v = f ![u, v] := by simp [toContinuousBilin]

/-- Continuous `2`-multilinear map associated to `f : BoundedNFunctional (gahlerTwoNorm E)`. -/
noncomputable def toContinuousMultilinearMap
    (f : BoundedNFunctional (gahlerTwoNorm E)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ :=
  f.toMultilinearMap.mkContinuous (2 * ‖f‖) fun x ↦ by
    rw [toMultilinearMap_apply, Real.norm_eq_abs, Fin.prod_univ_two, ← mul_assoc, ← fin2_cons_eq x]
    exact f.abs_apply_le_two_norm (x 0) (x 1)

@[simp, grind =]
theorem toContinuousMultilinearMap_apply (f : BoundedNFunctional (gahlerTwoNorm E))
    (x : Fin 2 → E) : f.toContinuousMultilinearMap x = f x := by
  simp [toContinuousMultilinearMap]

/-- Equality between the `(2, 1)`-multilinear operator norm and continuous bilinear norm of `f`. -/
theorem norm_toContinuousMultilinearMap (f : BoundedNFunctional (gahlerTwoNorm E)) :
    ‖f.toContinuousMultilinearMap‖ = ‖f.toContinuousBilin‖ := by
  refine le_antisymm (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg f.toContinuousBilin)
    fun x ↦ ?_) (ContinuousLinearMap.opNorm_le_bound f.toContinuousBilin
      (norm_nonneg f.toContinuousMultilinearMap) fun u ↦ ContinuousLinearMap.opNorm_le_bound
        (f.toContinuousBilin u) (mul_nonneg (norm_nonneg _) (norm_nonneg u)) fun v ↦ ?_)
  · rw [Fin.prod_univ_two, toContinuousMultilinearMap_apply, ← fin2_cons_eq x,
      ← toContinuousBilin_apply, ← mul_assoc]
    exact f.toContinuousBilin.le_opNorm₂ _ _
  · simpa [Fin.prod_univ_two, mul_assoc] using f.toContinuousMultilinearMap.le_opNorm ![u, v]

/-- Sharp Pangalela--Gunawan two-sided norm inequalities:
`(1 / 2 : ℝ) * ‖f.toContinuousBilin‖ ≤ ‖f‖` and `‖f‖ ≤ ‖f.toContinuousBilin‖`. -/
theorem norm_toContinuousBilin_bounds (f : BoundedNFunctional (gahlerTwoNorm E)) :
    (1 / 2 : ℝ) * ‖f.toContinuousBilin‖ ≤ ‖f‖ ∧ ‖f‖ ≤ ‖f.toContinuousBilin‖ := by
  have hle_two : ‖f.toContinuousBilin‖ ≤ 2 * ‖f‖ := by
    rw [toContinuousBilin]
    exact LinearMap.mkContinuous₂_norm_le _ (mul_nonneg zero_le_two (norm_nonneg f)) _
  refine ⟨by linarith, (f.norm_le_iff (norm_nonneg f.toContinuousBilin)).mpr ?_⟩
  refine antisymm_bound_gahlerTwoNorm f.toMultilinearMap
    (fun u v ↦ f.apply_swap_two v u) (norm_nonneg f.toContinuousBilin) fun u v ↦ ?_
  simpa [Real.norm_eq_abs] using f.toContinuousBilin.le_opNorm₂ u v

end BoundedNFunctional

variable (E) in
/-- **Pangalela--Gunawan continuous linear equivalence** between the canonical `2`-dual
`BoundedNFunctional (gahlerTwoNorm E)` and `antisymmBilinSubmodule E`. -/
noncomputable def gahlerDualEquivAntisymmBilin :
    BoundedNFunctional (gahlerTwoNorm E) ≃L[ℝ] antisymmBilinSubmodule E :=
  let _instBilin : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _instSub : NormedAddCommGroup ↥(antisymmBilinSubmodule E) := inferInstance
  let e : BoundedNFunctional (gahlerTwoNorm E) ≃ₗ[ℝ] antisymmBilinSubmodule E :=
    { toFun := fun f ↦ ⟨f.toContinuousBilin, fun u v ↦ by
        simpa only [BoundedNFunctional.toContinuousBilin_apply] using f.apply_swap_two v u⟩
      invFun := fun B ↦
        ⟨{ toFun := fun x ↦ (B : E →L[ℝ] E →L[ℝ] ℝ) (x 0) (x 1)
           map_update_add' := fun x i u v ↦ by fin_cases i <;> simp [map_add]
           map_update_smul' := fun x i c u ↦ by fin_cases i <;> simp [map_smul] },
          by refine ⟨‖(B : E →L[ℝ] E →L[ℝ] ℝ)‖, norm_nonneg (B : E →L[ℝ] E →L[ℝ] ℝ),
            antisymm_bound_gahlerTwoNorm _ (fun u v ↦ B.property u v)
              (norm_nonneg (B : E →L[ℝ] E →L[ℝ] ℝ)) fun u v ↦ by
                simpa [Real.norm_eq_abs] using (B : E →L[ℝ] E →L[ℝ] ℝ).le_opNorm₂ u v⟩⟩
      left_inv := fun f ↦ by ext x; simpa using congrArg f (fin2_cons_eq x)
      right_inv := fun B ↦ by apply Subtype.ext; ext u v; simp
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext u v; simp
      map_smul' := fun _ _ ↦ by apply Subtype.ext; ext u v; simp }
  e.toContinuousLinearEquivOfBounds 2 1
    (fun f ↦ by
      have hb := f.norm_toContinuousBilin_bounds.1
      change ‖f.toContinuousBilin‖ ≤ 2 * ‖f‖; linarith)
    (fun B ↦ by
      rw [one_mul, ← Submodule.norm_coe]
      refine (BoundedNFunctional.norm_le_iff (e.symm B)
        (norm_nonneg (B : E →L[ℝ] E →L[ℝ] ℝ))).mpr ?_
      exact antisymm_bound_gahlerTwoNorm (e.symm B).toMultilinearMap
        (fun u v ↦ B.property u v) (norm_nonneg (B : E →L[ℝ] E →L[ℝ] ℝ))
        fun u v ↦ by simpa [e, Real.norm_eq_abs] using (B : E →L[ℝ] E →L[ℝ] ℝ).le_opNorm₂ u v)

@[simp, grind =]
theorem gahlerDualEquivAntisymmBilin_apply (f : BoundedNFunctional (gahlerTwoNorm E)) :
    (gahlerDualEquivAntisymmBilin E f : E →L[ℝ] E →L[ℝ] ℝ) = f.toContinuousBilin := by
  unfold gahlerDualEquivAntisymmBilin; rfl

@[simp, grind =]
theorem gahlerDualEquivAntisymmBilin_symm_apply (B : antisymmBilinSubmodule E) (x : Fin 2 → E) :
    (gahlerDualEquivAntisymmBilin E).symm B x = (B : E →L[ℝ] E →L[ℝ] ℝ) (x 0) (x 1) := by
  unfold gahlerDualEquivAntisymmBilin; rfl

end GahlerTwoNorm

/-! ### Concrete planar benchmarks and sharpness of both Pangalela--Gunawan constants -/

section Benchmarks

private lemma gahlerTwoNorm_eq_abs_det_of_dualPair {V : Type*} [NormedAddCommGroup V]
    [_root_.NormedSpace ℝ V] (b₀ b₁ : V) (π₀ π₁ : StrongDual ℝ V) (hπ₀ : ‖π₀‖ ≤ 1) (hπ₁ : ‖π₁‖ ≤ 1)
    (hdecomp : ∀ u : V, u = π₀ u • b₀ + π₁ u • b₁)
    (hdet_le : ∀ φ₁ φ₂ : StrongDual ℝ V, ‖φ₁‖ ≤ 1 → ‖φ₂‖ ≤ 1 →
      |φ₁ b₀ * φ₂ b₁ - φ₁ b₁ * φ₂ b₀| ≤ 1) (u v : V) :
    gahlerTwoNorm V ![u, v] = |π₀ u * π₁ v - π₁ u * π₀ v| := by
  simp only [gahlerTwoNorm_apply, gahlerTwoNormFun_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine le_antisymm (csSup_le (nonempty_gahlerTwoNormSet u v) ?_)
    (le_csSup (bddAbove_gahlerTwoNormSet u v)
      (abs_mem_gahlerTwoNormSet ⟨π₀, π₁, hπ₀, hπ₁, by ring⟩))
  rintro r ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
  have hexp : φ₁ u * φ₂ v - φ₁ v * φ₂ u =
      (φ₁ b₀ * φ₂ b₁ - φ₁ b₁ * φ₂ b₀) * (π₀ u * π₁ v - π₁ u * π₀ v) := by
    conv_lhs => rw [hdecomp u, hdecomp v]; simp [map_add, map_smul]
    ring
  rw [hexp]; exact ((le_abs_self _).trans_eq (abs_mul _ _)).trans <|
    (mul_le_mul_of_nonneg_right (hdet_le φ₁ φ₂ hφ₁ hφ₂) (abs_nonneg _)).trans_eq (one_mul _)

private lemma euclidean_fin2_norm_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin 2, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt hnn, Fin.sum_univ_two]; simp

private lemma norm_euclidean_proj_le_one (i : Fin 2) :
    ‖(PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simpa using PiLp.norm_apply_le u i

/-- Closed-form formula for Gähler's canonical `2`-norm on `EuclideanSpace ℝ (Fin 2)`:
`gahlerTwoNorm (EuclideanSpace ℝ (Fin 2)) ![u, v] = |u 0 * v 1 - u 1 * v 0|`. -/
theorem gahlerTwoNorm_euclideanSpace_fin2_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    gahlerTwoNorm (EuclideanSpace ℝ (Fin 2)) ![u, v] = |u 0 * v 1 - u 1 * v 0| := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let π₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let π₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine gahlerTwoNorm_eq_abs_det_of_dualPair e₀ e₁ π₀ π₁
    (norm_euclidean_proj_le_one 0) (norm_euclidean_proj_le_one 1)
    (fun w ↦ by ext i; fin_cases i <;> simp [e₀, e₁, π₀, π₁]) (fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_) u v
  have hunit : ∀ φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), ‖φ‖ ≤ 1 →
      φ e₀ ^ 2 + φ e₁ ^ 2 ≤ 1 := fun φ hφ ↦ by
    let w : EuclideanSpace ℝ (Fin 2) := φ e₀ • e₀ + φ e₁ • e₁
    have hw : ‖w‖ ^ 2 = φ e₀ ^ 2 + φ e₁ ^ 2 := by rw [euclidean_fin2_norm_sq]; simp [w, e₀, e₁]
    have hφw : φ e₀ ^ 2 + φ e₁ ^ 2 ≤ ‖w‖ := by
      have hev : φ e₀ ^ 2 + φ e₁ ^ 2 = φ w := by simp [w, map_add, map_smul]; ring
      exact (hev.trans_le (le_abs_self _)).trans <|
        (φ.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg w) hφ)
    nlinarith [sq_nonneg (φ e₀), sq_nonneg (φ e₁), norm_nonneg w]
  have hsq : (φ₁ e₀ * φ₂ e₁ - φ₁ e₁ * φ₂ e₀) ^ 2 ≤ 1 ^ 2 := by
    have hp := mul_le_mul (hunit φ₁ hφ₁) (hunit φ₂ hφ₂) (by positivity) zero_le_one
    nlinarith [sq_nonneg (φ₁ e₀ * φ₂ e₀ + φ₁ e₁ * φ₂ e₁)]
  exact abs_le_of_sq_le_sq hsq zero_le_one

/-- On `EuclideanSpace ℝ (Fin 2)`, `gahlerTwoNorm` on the standard orthonormal basis is `1`. -/
theorem gahlerTwoNorm_euclideanSpace_single :
    gahlerTwoNorm (EuclideanSpace ℝ (Fin 2))
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] = 1 := by
  rw [gahlerTwoNorm_euclideanSpace_fin2_apply]; simp

/-- The planar signed-area `2`-functional on `(EuclideanSpace ℝ (Fin 2), gahlerTwoNorm _)`. -/
noncomputable def euclideanDet2 :
    BoundedNFunctional (gahlerTwoNorm (EuclideanSpace ℝ (Fin 2))) where
  toMultilinearMap := { toFun := fun x ↦ x 0 0 * x 1 1 - x 0 1 * x 1 0
                        map_update_add' := fun x i u v ↦ by fin_cases i <;> simp <;> ring
                        map_update_smul' := fun x i c u ↦ by fin_cases i <;> simp <;> ring }
  exists_bound' := by
    refine ⟨1, zero_le_one, fun x ↦ ?_⟩
    rw [one_mul, ← fin2_cons_eq x, gahlerTwoNorm_euclideanSpace_fin2_apply]; exact le_rfl

@[simp, grind =]
theorem euclideanDet2_apply (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    euclideanDet2 x = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by rfl

/-- On `EuclideanSpace ℝ (Fin 2)`, `‖euclideanDet2‖ = 1`. -/
@[simp, grind =]
theorem norm_euclideanDet2 : ‖euclideanDet2‖ = 1 := by
  refine le_antisymm ((euclideanDet2.norm_le_iff zero_le_one).mpr fun x ↦ ?_) ?_
  · rw [one_mul, ← fin2_cons_eq x, gahlerTwoNorm_euclideanSpace_fin2_apply, euclideanDet2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact le_rfl
  · have h := euclideanDet2.abs_apply_le_norm_mul
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    rw [gahlerTwoNorm_euclideanSpace_single, mul_one, euclideanDet2_apply] at h; simpa using h

/-- Sharpness of the upper constant `1`: on `EuclideanSpace ℝ (Fin 2)`,
`‖euclideanDet2.toContinuousBilin‖ = 1 = ‖euclideanDet2‖`. -/
@[simp, grind =]
theorem norm_toContinuousBilin_euclideanDet2 :
    ‖euclideanDet2.toContinuousBilin‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_) ?_
  · rw [one_mul, Real.norm_eq_abs, BoundedNFunctional.toContinuousBilin_apply, euclideanDet2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : (u 0 * v 1 - u 1 * v 0) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, euclidean_fin2_norm_sq u, euclidean_fin2_norm_sq v]
      nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  · simpa [norm_euclideanDet2] using euclideanDet2.norm_toContinuousBilin_bounds.2

private lemma norm_pi_proj_le_one (i : Fin 2) :
    ‖(ContinuousLinearMap.proj i : StrongDual ℝ (Fin 2 → ℝ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simpa using norm_le_pi_norm u i

/-- Closed-form formula for Gähler's canonical `2`-norm on `Fin 2 → ℝ` (`ℓ∞₂`):
`gahlerTwoNorm (Fin 2 → ℝ) ![u, v] = |u 0 * v 1 - u 1 * v 0|`. -/
theorem gahlerTwoNorm_pi_fin2_apply (u v : Fin 2 → ℝ) :
    gahlerTwoNorm (Fin 2 → ℝ) ![u, v] = |u 0 * v 1 - u 1 * v 0| := by
  let f₀ : Fin 2 → ℝ := ![1, 0]; let f₁ : Fin 2 → ℝ := ![0, 1]
  let π₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 0
  let π₁ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 1
  have hdecomp : ∀ w : Fin 2 → ℝ, w = π₀ w • f₀ + π₁ w • f₁ := fun w ↦ by
    ext i; fin_cases i <;> simp [f₀, f₁, π₀, π₁]
  refine gahlerTwoNorm_eq_abs_det_of_dualPair f₀ f₁ π₀ π₁
    (norm_pi_proj_le_one 0) (norm_pi_proj_le_one 1) hdecomp (fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_) u v
  have hl1 : ∀ φ : StrongDual ℝ (Fin 2 → ℝ), ‖φ‖ ≤ 1 → |φ f₀| + |φ f₁| ≤ 1 := fun φ hφ ↦ by
    let s₀ : ℝ := if 0 ≤ φ f₀ then 1 else -1; let s₁ : ℝ := if 0 ≤ φ f₁ then 1 else -1
    let s : Fin 2 → ℝ := ![s₀, s₁]
    have hs_norm : ‖s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> dsimp [s, s₀, s₁] <;> split_ifs <;> norm_num
    have hs_eval : φ s = |φ f₀| + |φ f₁| := by
      conv_lhs => rw [hdecomp s]
      simp only [π₀, π₁, ContinuousLinearMap.proj_apply, s, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_add, map_smul, smul_eq_mul]
      congr 1
      · rcases le_or_gt 0 (φ f₀) with h | h
        · simp [s₀, h, abs_of_nonneg h]
        · simp [s₀, not_le.mpr h, abs_of_neg h]
      · rcases le_or_gt 0 (φ f₁) with h | h
        · simp [s₁, h, abs_of_nonneg h]
        · simp [s₁, not_le.mpr h, abs_of_neg h]
    exact (hs_eval.symm.trans_le (le_abs_self _)).trans <|
      (φ.le_opNorm s).trans (by simpa using mul_le_mul hφ hs_norm (norm_nonneg s) zero_le_one)
  have h₁ := hl1 φ₁ hφ₁; have h₂ := hl1 φ₂ hφ₂
  have hsub := abs_sub (φ₁ f₀ * φ₂ f₁) (φ₁ f₁ * φ₂ f₀)
  rw [abs_mul, abs_mul] at hsub
  have hprod := mul_le_mul h₁ h₂ (by positivity) zero_le_one
  nlinarith [abs_nonneg (φ₁ f₀), abs_nonneg (φ₁ f₁), abs_nonneg (φ₂ f₀), abs_nonneg (φ₂ f₁)]

/-- On `Fin 2 → ℝ` (`ℓ∞₂`), `gahlerTwoNorm (Fin 2 → ℝ) ![![1, 1], ![1, -1]] = 2`. -/
theorem gahlerTwoNorm_pi_fin2_pair :
    gahlerTwoNorm (Fin 2 → ℝ) ![![1, 1], ![1, -1]] = 2 := by
  rw [gahlerTwoNorm_pi_fin2_apply]; norm_num

/-- The planar signed-area `2`-functional on `(Fin 2 → ℝ, gahlerTwoNorm (Fin 2 → ℝ))`. -/
noncomputable def piDet2 : BoundedNFunctional (gahlerTwoNorm (Fin 2 → ℝ)) where
  toMultilinearMap := { toFun := fun x ↦ x 0 0 * x 1 1 - x 0 1 * x 1 0
                        map_update_add' := fun x i u v ↦ by fin_cases i <;> simp <;> ring
                        map_update_smul' := fun x i c u ↦ by fin_cases i <;> simp <;> ring }
  exists_bound' := by
    refine ⟨1, zero_le_one, fun x ↦ ?_⟩
    rw [one_mul, ← fin2_cons_eq x, gahlerTwoNorm_pi_fin2_apply]; exact le_rfl

@[simp, grind =]
theorem piDet2_apply (x : Fin 2 → Fin 2 → ℝ) :
    piDet2 x = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by rfl

/-- On `Fin 2 → ℝ` (`ℓ∞₂`), `‖piDet2‖ = 1`. -/
@[simp, grind =]
theorem norm_piDet2 : ‖piDet2‖ = 1 := by
  refine le_antisymm ((piDet2.norm_le_iff zero_le_one).mpr fun x ↦ ?_) ?_
  · rw [one_mul, ← fin2_cons_eq x, gahlerTwoNorm_pi_fin2_apply, piDet2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; exact le_rfl
  · have h := piDet2.abs_apply_le_norm_mul ![![1, 0], ![0, 1]]
    rw [gahlerTwoNorm_pi_fin2_apply, piDet2_apply] at h; norm_num at h; exact h

/-- Sharpness of `1 / 2`: on `Fin 2 → ℝ`, `‖piDet2.toContinuousBilin‖ = 2` and `‖piDet2‖ = 1`. -/
@[simp, grind =]
theorem norm_toContinuousBilin_piDet2 : ‖piDet2.toContinuousBilin‖ = 2 := by
  apply le_antisymm
  · have h := piDet2.norm_toContinuousBilin_bounds.1; rw [norm_piDet2] at h; linarith
  · let u : Fin 2 → ℝ := ![1, 1]; let v : Fin 2 → ℝ := ![1, -1]
    have hu : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num [u]
    have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num [v]
    have hop := piDet2.toContinuousBilin.le_opNorm₂ u v
    have heval : |piDet2.toContinuousBilin u v| = 2 := by
      rw [BoundedNFunctional.toContinuousBilin_apply, piDet2_apply]; norm_num [u, v]
    rw [Real.norm_eq_abs, heval] at hop
    have hprod : ‖u‖ * ‖v‖ ≤ 1 := by simpa using mul_le_mul hu hv (norm_nonneg v) zero_le_one
    nlinarith [norm_nonneg piDet2.toContinuousBilin]

end Benchmarks

end NormedSpace

end PaperLib
