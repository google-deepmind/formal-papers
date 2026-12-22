module

public import PaperLib.Algebra.Tropical.Hypersurface.RegularSubdivision
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Positive Powers, Weighted Minkowski Products, and the Weighted Cayley Trick

This module develops positive real scaling (`rpow`), finite weighted tropical products
(`weightedProd`), Minkowski sum decompositions of Newton polytopes and active-monomial dual cells,
tropical hypersurface union laws, and the weighted Cayley trick (`cayleyPoly`, `cayleyLiftVec`) for
support-indexed tropical polynomials over $\mathbb{R}^n$:

1. **Relative Interior of Finite Polytopes**:
   `mem_intrinsicInterior_convexHull_finset_iff` characterizing membership in
   `intrinsicInterior ℝ (convexHull ℝ (S : Set E))` by strictly positive convex weights on all of
   `S`, together with `mem_intrinsicInterior_dualCellPolytope_iff` and
   `mem_intrinsicInterior_newtonPolytope_iff`.
2. **Positive Real Scaling (`rpow`)**:
   `rpow`, evaluation scaling `(f.rpow w).eval x = w * f.eval x`, active-monomial homothety,
   tropical hypersurface invariance `(f.rpow w).hypersurface = f.hypersurface` for `0 < w`, Newton
   and dual-cell polytope scaling, and homogeneity preservation `IsHomogeneous.rpow`.
3. **Finite Weighted Tropical Products (`weightedProd`)**:
   `weightedProd`, tropical evaluation `(weightedProd f w).eval x = ∑ i, w i * (f i).eval x` for
   `0 ≤ w i`, homogeneity preservation `IsHomogeneous.weightedProd`, active-monomial Minkowski sum
   decomposition, hypersurface union `(weightedProd f w).hypersurface = ⋃ i, (f i).hypersurface`
   for `0 < w i`, closed-cell intersection identity `closedCell_activeMonomials_weightedProd`, and
   Newton and dual-cell Minkowski sum identities `newtonPolytope_weightedProd` and
   `dualCellPolytope_weightedProd`.
4. **Cayley Embedding and the Weighted Cayley Trick**:
   `cayleyVec`, `cayleyFst`, `cayleySnd`, `cayleyLinearEquiv`, `cayleyPoint`, `cayleyPoly`, and
   `cayleyLiftVec`; canonical evaluation `(cayleyPoly f).eval (cayleyLiftVec f x) = 0` and disjoint
   active-monomial union `activeMonomials_cayleyPoly_cayleyLiftVec`; weighted linear section
   identities `cayleySection_newtonPolytope` and `cayleySection_dualCellPolytope`; and the
   relative-interior Cayley section transfer and equivalence theorems
   `mem_intrinsicInterior_dualCellPolytope_weightedProd_of_cayleyVec` and
   `cayleyVec_mem_intrinsicInterior_dualCellPolytope_iff`.
5. **Spatial Homogeneous Cayley Witness**:
   concrete non-vacuous homogeneous witness on `Fin 3 → ℝ` under standard Lean axioms.

## Main declarations

- `TropicalPolynomial.mem_intrinsicInterior_convexHull_finset_iff`,
  `TropicalPolynomial.mem_intrinsicInterior_dualCellPolytope_iff`,
  `TropicalPolynomial.mem_intrinsicInterior_newtonPolytope_iff`
- `TropicalPolynomial.rpow`, `TropicalPolynomial.eval_rpow`,
  `TropicalPolynomial.activeMonomials_rpow`, `TropicalPolynomial.hypersurface_rpow`,
  `TropicalPolynomial.newtonPolytope_rpow`, `TropicalPolynomial.dualCellPolytope_rpow`,
  `TropicalPolynomial.IsHomogeneous.rpow`
- `TropicalPolynomial.weightedProd`, `TropicalPolynomial.eval_weightedProd`,
  `TropicalPolynomial.IsHomogeneous.weightedProd`,
  `TropicalPolynomial.mem_activeMonomials_weightedProd_iff`,
  `TropicalPolynomial.hypersurface_weightedProd`,
  `TropicalPolynomial.closedCell_activeMonomials_weightedProd`,
  `TropicalPolynomial.newtonPolytope_weightedProd`,
  `TropicalPolynomial.newtonPolytope_weightedProd_eq_of_eq`,
  `TropicalPolynomial.dualCellPolytope_weightedProd`
- `TropicalPolynomial.cayleyVec`, `TropicalPolynomial.cayleyFst`, `TropicalPolynomial.cayleySnd`,
  `TropicalPolynomial.cayleyLinearEquiv`, `TropicalPolynomial.cayleyPoint`,
  `TropicalPolynomial.cayleyPoly`, `TropicalPolynomial.cayleyLiftVec`,
  `TropicalPolynomial.eval_cayleyPoly_cayleyLiftVec`,
  `TropicalPolynomial.activeMonomials_cayleyPoly_cayleyLiftVec`,
  `TropicalPolynomial.cayleySection_newtonPolytope`,
  `TropicalPolynomial.cayleySection_dualCellPolytope`,
  `TropicalPolynomial.mem_intrinsicInterior_dualCellPolytope_weightedProd_of_cayleyVec`,
  `TropicalPolynomial.cayleyVec_mem_intrinsicInterior_dualCellPolytope_iff`,
  `TropicalPolynomial.normalCellOfSlope_weightedProd_eq_intersectionCell_of_cayleyVec`

## References

* Shelby Cox, Mark Curiel, *The tropical polytope is the set of all weighted tropical
  Fermat-Weber points*, arXiv:2310.07732 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace TropicalPolynomial

/-! ### 1. Strict-Weight Characterization of Finite-Polytope Relative Interiors -/

section FinitePolytopeRelativeInterior

/-- A point $z$ in a finite-dimensional real normed space $E$ lies in the relative interior
$\mathrm{relint}(\mathrm{conv}(S))$ of the convex hull of a finite set $S \subseteq E$ if and only
if $z$ is a strictly positive convex combination of all elements of $S$. -/
theorem mem_intrinsicInterior_convexHull_finset_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E} {z : E} :
    z ∈ intrinsicInterior ℝ (convexHull ℝ (S : Set E)) ↔
      ∃ μ : E → ℝ, (∀ s ∈ S, 0 < μ s) ∧ (∑ s ∈ S, μ s = 1) ∧ ∑ s ∈ S, μ s • s = z := by
  constructor
  · intro hz
    have hSne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp at hz
    let k : ℝ := (S.card : ℝ)
    have hk_pos : 0 < k := Nat.cast_pos.mpr hSne.card_pos
    have hk_ne : k ≠ 0 := hk_pos.ne'
    let b : E := ∑ s ∈ S, k⁻¹ • s
    have hb_conv : b ∈ convexHull ℝ (S : Set E) := by
      rw [Finset.mem_convexHull']
      refine ⟨fun _ ↦ k⁻¹, fun _ _ ↦ inv_nonneg.mpr hk_pos.le, ?_, rfl⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_ne]
    have hz_conv : z ∈ convexHull ℝ (S : Set E) := intrinsicInterior_subset hz
    have hv : z - b ∈ (affineSpan ℝ (convexHull ℝ (S : Set E))).direction := by
      rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hz_conv hb_conv
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz hv)
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ_pos
    have hy : z + ε • (z - b) ∈ convexHull ℝ (S : Set E) := by
      apply hδ; rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos
    obtain ⟨ν, hν_nonneg, hν_sum, hν_eq⟩ := Finset.mem_convexHull'.mp hy
    let α : ℝ := (1 + ε)⁻¹
    let β : ℝ := ε * (1 + ε)⁻¹
    have h1ε_pos : 0 < 1 + ε := by linarith
    have hα_pos : 0 < α := inv_pos.mpr h1ε_pos
    have hβ_pos : 0 < β := mul_pos hε_pos hα_pos
    have hαβ : α + β = 1 := by
      dsimp [α, β]; have hne : 1 + ε ≠ 0 := h1ε_pos.ne'; field_simp
    refine ⟨fun s ↦ α * ν s + β * k⁻¹, fun s hs ↦ ?_, ?_, ?_⟩
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hα_pos.le (hν_nonneg s hs))
        (mul_pos hβ_pos (inv_pos.mpr hk_pos))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hν_sum, Finset.sum_const,
        nsmul_eq_mul, mul_inv_cancel₀ hk_ne, mul_one, mul_one, hαβ]
    · have hsum_split :
          ∑ s ∈ S, (α * ν s + β * k⁻¹) • s = α • (∑ s ∈ S, ν s • s) + β • b := by
        simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, b]
      rw [hsum_split, hν_eq]
      have h1 : α + α * ε = 1 := by linarith [inv_mul_cancel₀ h1ε_pos.ne']
      have h2 : β - α * ε = 0 := by dsimp [α, β]; ring
      calc
        α • (z + ε • (z - b)) + β • b
            = (α + α * ε) • z + (β - α * ε) • b := by
              simp only [smul_add, smul_sub, smul_smul, add_smul, sub_smul]; abel
        _ = z := by rw [h1, h2, one_smul, zero_smul, add_zero]
  · rintro ⟨μ, hμ_pos, hμ_sum, rfl⟩
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hμ_sum
    obtain ⟨s₀, hs₀⟩ := hSne
    have hconv_ne : (convexHull ℝ (S : Set E)).Nonempty :=
      ⟨s₀, subset_convexHull ℝ _ hs₀⟩
    obtain ⟨p₀, hp₀⟩ :=
      Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (S : Set E)) hconv_ne
    obtain ⟨ν, hν_nonneg, hν_sum, hν_eq⟩ :=
      Finset.mem_convexHull'.mp (intrinsicInterior_subset hp₀)
    let m₀ : ℝ := S.inf' ⟨s₀, hs₀⟩ μ
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff ⟨s₀, hs₀⟩).mpr hμ_pos
    let t : ℝ := min (1 / 2) (m₀ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hm₀_pos)
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht_sub_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
    let q : E → ℝ := fun s ↦ (1 - t)⁻¹ * (μ s - t * ν s)
    let y : E := ∑ s ∈ S, q s • s
    have hy : y ∈ convexHull ℝ (S : Set E) := by
      rw [Finset.mem_convexHull']
      refine ⟨q, fun s hs ↦ ?_, ?_, rfl⟩
      · apply mul_nonneg (inv_nonneg.mpr ht_sub_pos.le)
        have hν_le_one : ν s ≤ 1 := by
          rw [← hν_sum]
          exact Finset.single_le_sum (fun x hx ↦ hν_nonneg x hx) hs
        have ht_le : t ≤ m₀ / 2 := min_le_right _ _
        have hm₀_le : m₀ ≤ μ s := Finset.inf'_le μ hs
        have hmul : t * ν s ≤ t * 1 := mul_le_mul_of_nonneg_left hν_le_one ht_pos.le
        linarith
      · calc
          ∑ s ∈ S, (1 - t)⁻¹ * (μ s - t * ν s)
              = (1 - t)⁻¹ * (∑ s ∈ S, μ s - t * ∑ s ∈ S, ν s) := by
                rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = (1 - t)⁻¹ * (1 - t * 1) := by rw [hμ_sum, hν_sum]
          _ = 1 := by rw [mul_one, inv_mul_cancel₀ ht_sub_pos.ne']
    apply Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (convex_convexHull ℝ (S : Set E)) hp₀ (subset_intrinsicClosure hy)
    refine ⟨t, 1 - t, ht_pos, ht_sub_pos, add_sub_cancel t 1, ?_⟩
    rw [← hν_eq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [q, smul_smul, ← add_smul]
    congr 1
    have hne : 1 - t ≠ 0 := ht_sub_pos.ne'
    field_simp
    ring

/-- Membership in `intrinsicInterior ℝ (f.dualCellPolytope x)` holds iff the slope is a strictly
positive convex combination of all active monomials in `f.activeMonomials x`. -/
theorem mem_intrinsicInterior_dualCellPolytope_iff {n : ℕ} {f : TropicalPolynomial n}
    {x m : Fin n → ℝ} :
    m ∈ intrinsicInterior ℝ (f.dualCellPolytope x) ↔
      ∃ μ : (Fin n → ℝ) → ℝ, (∀ a ∈ f.activeMonomials x, 0 < μ a) ∧
        (∑ a ∈ f.activeMonomials x, μ a = 1) ∧ ∑ a ∈ f.activeMonomials x, μ a • a = m := by
  rw [dualCellPolytope_eq, mem_intrinsicInterior_convexHull_finset_iff]

/-- Membership in `intrinsicInterior ℝ f.newtonPolytope` holds iff the exponent vector is a
strictly positive convex combination of all elements of `f.support`. -/
theorem mem_intrinsicInterior_newtonPolytope_iff {n : ℕ} {f : TropicalPolynomial n}
    {m : Fin n → ℝ} :
    m ∈ intrinsicInterior ℝ f.newtonPolytope ↔
      ∃ μ : (Fin n → ℝ) → ℝ, (∀ a ∈ f.support, 0 < μ a) ∧
        (∑ a ∈ f.support, μ a = 1) ∧ ∑ a ∈ f.support, μ a • a = m := by
  rw [newtonPolytope_eq, mem_intrinsicInterior_convexHull_finset_iff]

end FinitePolytopeRelativeInterior

/-! ### 2. Positive Real Scaling (`rpow`) of a Tropical Polynomial -/

section RealScaling

variable {n : ℕ}

/-- Real tropical power (scaling) $f^{\odot w}$ of a support-indexed tropical polynomial $f$ by
$w \in \mathbb{R}$, scaling support exponents via $a \mapsto w a$ and coefficients via
$u \mapsto w \cdot f.\mathrm{coeff}(w^{-1} u)$. -/
noncomputable def rpow (f : TropicalPolynomial n) (w : ℝ) : TropicalPolynomial n where
  support := by
    classical
    exact f.support.image (fun a ↦ w • a)
  coeff u := w * f.coeff (w⁻¹ • u)

/-- Defining formula for `TropicalPolynomial.rpow`. -/
lemma rpow_def (f : TropicalPolynomial n) (w : ℝ) :
    f.rpow w =
      { support := by classical exact f.support.image (fun a ↦ w • a)
        coeff := fun u ↦ w * f.coeff (w⁻¹ • u) } := by rfl

@[simp, grind =] lemma coeff_rpow (f : TropicalPolynomial n) (w : ℝ) (u : Fin n → ℝ) :
    (f.rpow w).coeff u = w * f.coeff (w⁻¹ • u) := by rfl

@[simp, grind =] lemma mem_support_rpow_iff {f : TropicalPolynomial n} {w : ℝ}
    {u : Fin n → ℝ} :
    u ∈ (f.rpow w).support ↔ ∃ a ∈ f.support, w • a = u := by
  classical
  simp [rpow]

@[simp, grind =] lemma support_rpow_nonempty_iff {f : TropicalPolynomial n} {w : ℝ} :
    (f.rpow w).support.Nonempty ↔ f.support.Nonempty := by
  classical
  simp [rpow]

/-- For $w \ne 0$, the coefficient of $f^{\odot w}$ at $w \cdot a$ equals
$w \cdot f.\mathrm{coeff}(a)$. -/
lemma coeff_rpow_smul_of_ne_zero (f : TropicalPolynomial n) {w : ℝ} (hw : w ≠ 0)
    (a : Fin n → ℝ) :
    (f.rpow w).coeff (w • a) = w * f.coeff a := by
  rw [coeff_rpow, inv_smul_smul₀ hw]

/-- For $w > 0$, the coefficient of $f^{\odot w}$ at $w \cdot a$ equals
$w \cdot f.\mathrm{coeff}(a)$. -/
theorem coeff_rpow_smul (f : TropicalPolynomial n) {w : ℝ} (hw : 0 < w) (a : Fin n → ℝ) :
    (f.rpow w).coeff (w • a) = w * f.coeff a :=
  f.coeff_rpow_smul_of_ne_zero hw.ne' a

/-- For $w > 0$, evaluating the scaled monomial $w \cdot a$ of $f^{\odot w}$ at $x$ yields
$w \cdot f.\mathrm{monomialEval}(a, x)$. -/
theorem monomialEval_rpow_smul (f : TropicalPolynomial n) {w : ℝ} (hw : 0 < w)
    (a x : Fin n → ℝ) :
    (f.rpow w).monomialEval (w • a) x = w * f.monomialEval a x := by
  rw [monomialEval_apply, f.coeff_rpow_smul hw, dotProduct_smul, smul_eq_mul, monomialEval_apply,
    mul_add]

/-- Nonnegative real tropical scaling multiplies tropical evaluation by $w$:
$(f^{\odot w})(x) = w \cdot f(x)$ for $w \ge 0$. -/
theorem eval_rpow_of_nonneg (f : TropicalPolynomial n) {w : ℝ} (hw : 0 ≤ w) (x : Fin n → ℝ) :
    (f.rpow w).eval x = w * f.eval x := by
  by_cases hne : f.support.Nonempty
  · have hrne : (f.rpow w).support.Nonempty := support_rpow_nonempty_iff.mpr hne
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [eval_eq_sup' hrne, zero_mul]
      apply le_antisymm
      · refine Finset.sup'_le hrne _ fun u hu ↦ ?_
        obtain ⟨a, _, rfl⟩ := mem_support_rpow_iff.mp hu
        simp
      · obtain ⟨a, ha⟩ := hne
        have h0 : (0 : ℝ) • a ∈ (f.rpow 0).support := mem_support_rpow_iff.mpr ⟨a, ha, rfl⟩
        calc
          (0 : ℝ) = (f.rpow 0).coeff ((0 : ℝ) • a) + dotProduct x ((0 : ℝ) • a) := by simp
          _ ≤ (f.rpow 0).support.sup' hrne (fun u ↦ (f.rpow 0).coeff u + dotProduct x u) :=
                Finset.le_sup' (fun u ↦ (f.rpow 0).coeff u + dotProduct x u) h0
    · rw [eval_eq_sup' hrne]
      apply le_antisymm
      · refine Finset.sup'_le hrne _ fun u hu ↦ ?_
        obtain ⟨a, ha, rfl⟩ := mem_support_rpow_iff.mp hu
        have h1 : (f.rpow w).coeff (w • a) + dotProduct x (w • a) =
            w * (f.coeff a + dotProduct x a) := by
          simpa [monomialEval_apply] using f.monomialEval_rpow_smul hw_pos a x
        rw [h1]
        exact mul_le_mul_of_nonneg_left (coeff_add_dotProduct_le_eval ha x) hw_pos.le
      · obtain ⟨a, ha⟩ := f.activeMonomials_nonempty hne x
        have ha_supp : a ∈ f.support := f.activeMonomials_subset_support x ha
        have ha_eq : f.monomialEval a x = f.eval x :=
          (f.mem_activeMonomials_iff_eq_eval x ha_supp).mp ha
        have hwa : w • a ∈ (f.rpow w).support := mem_support_rpow_iff.mpr ⟨a, ha_supp, rfl⟩
        calc
          w * f.eval x = w * f.monomialEval a x := by rw [← ha_eq]
          _ = (f.rpow w).coeff (w • a) + dotProduct x (w • a) :=
                (f.monomialEval_rpow_smul hw_pos a x).symm
          _ ≤ (f.rpow w).support.sup' hrne (fun u ↦ (f.rpow w).coeff u + dotProduct x u) :=
                Finset.le_sup' (fun u ↦ (f.rpow w).coeff u + dotProduct x u) hwa
  · have h_empty : f.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hr_empty : (f.rpow w).support = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (mt support_rpow_nonempty_iff.mp hne)
    rw [eval_of_support_eq_empty hr_empty, eval_of_support_eq_empty h_empty, mul_zero]

/-- Positive real tropical scaling multiplies tropical evaluation by $w$:
$(f^{\odot w})(x) = w \cdot f(x)$ for $w > 0$. -/
theorem eval_rpow (f : TropicalPolynomial n) {w : ℝ} (hw : 0 < w) (x : Fin n → ℝ) :
    (f.rpow w).eval x = w * f.eval x :=
  f.eval_rpow_of_nonneg hw.le x

/-- Membership characterization for active monomials of $f^{\odot w}$ when $w > 0$. -/
theorem mem_activeMonomials_rpow_iff {f : TropicalPolynomial n} {w : ℝ} (hw : 0 < w)
    {x u : Fin n → ℝ} :
    u ∈ (f.rpow w).activeMonomials x ↔ ∃ a ∈ f.activeMonomials x, w • a = u := by
  constructor
  · intro hu
    have hu_supp : u ∈ (f.rpow w).support := (f.rpow w).activeMonomials_subset_support x hu
    obtain ⟨a, ha_supp, rfl⟩ := mem_support_rpow_iff.mp hu_supp
    have hu_eq : (f.rpow w).monomialEval (w • a) x = (f.rpow w).eval x :=
      ((f.rpow w).mem_activeMonomials_iff_eq_eval x hu_supp).mp hu
    rw [f.monomialEval_rpow_smul hw, f.eval_rpow hw] at hu_eq
    have ha_eq : f.monomialEval a x = f.eval x := mul_left_cancel₀ hw.ne' hu_eq
    exact ⟨a, (f.mem_activeMonomials_iff_eq_eval x ha_supp).mpr ha_eq, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    have ha_supp : a ∈ f.support := f.activeMonomials_subset_support x ha
    have hu_supp : w • a ∈ (f.rpow w).support := mem_support_rpow_iff.mpr ⟨a, ha_supp, rfl⟩
    rw [(f.rpow w).mem_activeMonomials_iff_eq_eval x hu_supp, f.monomialEval_rpow_smul hw,
      f.eval_rpow hw, (f.mem_activeMonomials_iff_eq_eval x ha_supp).mp ha]

/-- For $w > 0$, the active monomial set of $f^{\odot w}$ at $x$ is the $w$-dilation of
`f.activeMonomials x`. -/
theorem activeMonomials_rpow (f : TropicalPolynomial n) {w : ℝ} (hw : 0 < w)
    (x : Fin n → ℝ) :
    (f.rpow w).activeMonomials x =
      by classical exact (f.activeMonomials x).image (fun a ↦ w • a) := by
  classical
  ext u
  rw [mem_activeMonomials_rpow_iff hw, Finset.mem_image]

/-- Positive tropical powers leave the tropical hypersurface invariant:
$\mathcal{H}(f^{\odot w}) = \mathcal{H}(f)$ for every $w > 0$. -/
@[simp, grind =] theorem hypersurface_rpow (f : TropicalPolynomial n) {w : ℝ} (hw : 0 < w) :
    (f.rpow w).hypersurface = f.hypersurface := by
  classical
  ext x
  rw [mem_hypersurface_iff, mem_hypersurface_iff, f.activeMonomials_rpow hw x,
    Finset.card_image_of_injective _ (smul_right_injective _ hw.ne')]

/-- The Newton polytope of $f^{\odot w}$ is the homothety $(a \mapsto w \cdot a) '' \Delta(f)$. -/
theorem newtonPolytope_rpow (f : TropicalPolynomial n) (w : ℝ) :
    (f.rpow w).newtonPolytope = (fun a : Fin n → ℝ ↦ w • a) '' f.newtonPolytope := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := w • LinearMap.id
  have hsupp : ((f.rpow w).support : Set (Fin n → ℝ)) = L '' (f.support : Set (Fin n → ℝ)) := by
    ext u; simp [L]
  rw [newtonPolytope_eq, newtonPolytope_eq, hsupp, ← LinearMap.image_convexHull]
  rfl

/-- For $w > 0$, the dual cell polytope of $f^{\odot w}$ at $x$ is the homothety
$(a \mapsto w \cdot a) '' \Delta_x(f)$. -/
theorem dualCellPolytope_rpow (f : TropicalPolynomial n) {w : ℝ} (hw : 0 < w)
    (x : Fin n → ℝ) :
    (f.rpow w).dualCellPolytope x = (fun a : Fin n → ℝ ↦ w • a) '' f.dualCellPolytope x := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := w • LinearMap.id
  have hact :
      ((f.rpow w).activeMonomials x : Set (Fin n → ℝ)) =
        L '' (f.activeMonomials x : Set (Fin n → ℝ)) := by
    ext u; simp [L, mem_activeMonomials_rpow_iff hw]
  rw [dualCellPolytope_eq, dualCellPolytope_eq, hact, ← LinearMap.image_convexHull]
  rfl

/-- Real tropical scaling preserves homogeneity, multiplying the degree by $w$. -/
theorem IsHomogeneous.rpow {f : TropicalPolynomial n} {d : ℝ} (hf : f.IsHomogeneous d)
    (w : ℝ) :
    (f.rpow w).IsHomogeneous (w * d) := by
  rw [isHomogeneous_iff] at hf ⊢
  intro u hu
  obtain ⟨a, ha, rfl⟩ := mem_support_rpow_iff.mp hu
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf a ha]

end RealScaling

/-! ### 3. Finite Weighted Tropical Products and Minkowski Sum Identities -/

section WeightedProduct

/-- Finite weighted tropical product $\bigodot_{i=1}^m f_i^{\odot w_i}$ of a family
$f : \mathrm{Fin}\,m \to \mathrm{TropicalPolynomial}\,n$ with real weights $w : \mathrm{Fin}\,m
\to \mathbb{R}$, supported on Minkowski combinations $\sum_{i=1}^m w_i a_i$ for tuples
$a \in \prod_{i=1}^m \mathrm{supp}(f_i)$ with fiber-supremum coefficients. -/
noncomputable def weightedProd {m n : ℕ} (f : Fin m → TropicalPolynomial n)
    (w : Fin m → ℝ) : TropicalPolynomial n where
  support := by
    classical
    exact (Fintype.piFinset fun i ↦ (f i).support).image (fun a ↦ ∑ i, w i • a i)
  coeff u := by
    classical
    let fiber :=
      (Fintype.piFinset fun i ↦ (f i).support).filter (fun a ↦ ∑ i, w i • a i = u)
    exact if h : fiber.Nonempty then
      fiber.sup' h (fun a ↦ ∑ i, w i * (f i).coeff (a i))
    else 0

/-- Defining formula for `TropicalPolynomial.weightedProd`. -/
lemma weightedProd_def {m n : ℕ} (f : Fin m → TropicalPolynomial n) (w : Fin m → ℝ) :
    weightedProd f w =
      { support := by
          classical
          exact (Fintype.piFinset fun i ↦ (f i).support).image (fun a ↦ ∑ i, w i • a i)
        coeff := fun u ↦ by
          classical
          let fiber :=
            (Fintype.piFinset fun i ↦ (f i).support).filter (fun a ↦ ∑ i, w i • a i = u)
          exact if h : fiber.Nonempty then
            fiber.sup' h (fun a ↦ ∑ i, w i * (f i).coeff (a i))
          else 0 } := by rfl

@[simp, grind =] theorem mem_support_weightedProd_iff {m n : ℕ}
    {f : Fin m → TropicalPolynomial n} {w : Fin m → ℝ} {u : Fin n → ℝ} :
    u ∈ (weightedProd f w).support ↔
      ∃ a : Fin m → Fin n → ℝ, (∀ i, a i ∈ (f i).support) ∧ ∑ i, w i • a i = u := by
  classical
  simp [weightedProd, Fintype.mem_piFinset]

@[simp, grind =] theorem support_weightedProd_nonempty_iff {m n : ℕ}
    {f : Fin m → TropicalPolynomial n} {w : Fin m → ℝ} :
    (weightedProd f w).support.Nonempty ↔ ∀ i, (f i).support.Nonempty := by
  classical
  simp [weightedProd, Fintype.piFinset_nonempty]

/-- If every factor `f i` has nonempty support, then `weightedProd f w` has nonempty support. -/
theorem support_weightedProd_nonempty {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {w : Fin m → ℝ} (hf : ∀ i, (f i).support.Nonempty) :
    (weightedProd f w).support.Nonempty :=
  support_weightedProd_nonempty_iff.mpr hf

private lemma le_coeff_weightedProd {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {w : Fin m → ℝ} {a : Fin m → Fin n → ℝ} {u : Fin n → ℝ}
    (ha : ∀ i, a i ∈ (f i).support) (hu : ∑ i, w i • a i = u) :
    ∑ i, w i * (f i).coeff (a i) ≤ (weightedProd f w).coeff u := by
  classical
  let fiber := (Fintype.piFinset fun i ↦ (f i).support).filter (fun b ↦ ∑ i, w i • b i = u)
  have ha_mem : a ∈ fiber := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ha, hu⟩
  have hne : fiber.Nonempty := ⟨a, ha_mem⟩
  change ∑ i, w i * (f i).coeff (a i) ≤
    if h : fiber.Nonempty then fiber.sup' h (fun b ↦ ∑ i, w i * (f i).coeff (b i)) else 0
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun b ↦ ∑ i, w i * (f i).coeff (b i)) ha_mem

private lemma exists_eq_coeff_weightedProd {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {w : Fin m → ℝ} {u : Fin n → ℝ} (hu : u ∈ (weightedProd f w).support) :
    ∃ a : Fin m → Fin n → ℝ, (∀ i, a i ∈ (f i).support) ∧ ∑ i, w i • a i = u ∧
      (weightedProd f w).coeff u = ∑ i, w i * (f i).coeff (a i) := by
  classical
  let fiber := (Fintype.piFinset fun i ↦ (f i).support).filter (fun b ↦ ∑ i, w i • b i = u)
  obtain ⟨a₀, ha₀, ha₀_eq⟩ := mem_support_weightedProd_iff.mp hu
  have hne : fiber.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ha₀, ha₀_eq⟩⟩
  obtain ⟨a, ha_mem, ha_sup⟩ :=
    Finset.exists_mem_eq_sup' hne (fun b ↦ ∑ i, w i * (f i).coeff (b i))
  obtain ⟨ha_pi, ha_sum⟩ := Finset.mem_filter.mp ha_mem
  refine ⟨a, Fintype.mem_piFinset.mp ha_pi, ha_sum, ?_⟩
  change (if h : fiber.Nonempty then
    fiber.sup' h (fun b ↦ ∑ i, w i * (f i).coeff (b i)) else 0) = _
  rw [dite_eq_left_of_eq_true (eq_true hne), ha_sup]

private lemma dotProduct_weighted_sum {m n : ℕ} (w : Fin m → ℝ) (a : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) :
    dotProduct x (∑ i, w i • a i) = ∑ i, w i * dotProduct x (a i) := by
  simp [dotProduct_sum, dotProduct_smul, smul_eq_mul]

private lemma weighted_sum_monomialEval_le {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {w : Fin m → ℝ} {a : Fin m → Fin n → ℝ} {u : Fin n → ℝ}
    (ha : ∀ i, a i ∈ (f i).support) (hu : ∑ i, w i • a i = u) (x : Fin n → ℝ) :
    ∑ i, w i * (f i).monomialEval (a i) x ≤ (weightedProd f w).monomialEval u x := by
  have hcoeff := le_coeff_weightedProd ha hu
  subst hu
  rw [monomialEval_apply, dotProduct_weighted_sum]
  have hsplit : ∑ i, w i * (f i).monomialEval (a i) x =
      (∑ i, w i * (f i).coeff (a i)) + ∑ i, w i * dotProduct x (a i) := by
    simp only [monomialEval_apply, mul_add, Finset.sum_add_distrib]
  linarith

/-- For nonnegative weights $w_i \ge 0$ and nonempty factor supports, tropical evaluation of
`weightedProd f w` equals the weighted sum $\sum_{i=1}^m w_i f_i(x)$. -/
theorem eval_weightedProd {m n : ℕ} {f : Fin m → TropicalPolynomial n} {w : Fin m → ℝ}
    (hf : ∀ i, (f i).support.Nonempty) (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℝ) :
    (weightedProd f w).eval x = ∑ i, w i * (f i).eval x := by
  have hne : (weightedProd f w).support.Nonempty := support_weightedProd_nonempty hf
  rw [eval_eq_sup' hne]
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun u hu ↦ ?_
    obtain ⟨a, ha, rfl, hcoeff⟩ := exists_eq_coeff_weightedProd hu
    rw [hcoeff, dotProduct_weighted_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (coeff_add_dotProduct_le_eval (ha i) x) (hw i)
  · have hact : ∀ i, ((f i).activeMonomials x).Nonempty :=
      fun i ↦ (f i).activeMonomials_nonempty (hf i) x
    choose a ha_act using hact
    have ha_supp : ∀ i, a i ∈ (f i).support :=
      fun i ↦ (f i).activeMonomials_subset_support x (ha_act i)
    let u : Fin n → ℝ := ∑ i, w i • a i
    have hu_supp : u ∈ (weightedProd f w).support :=
      mem_support_weightedProd_iff.mpr ⟨a, ha_supp, rfl⟩
    calc
      ∑ i, w i * (f i).eval x
          = ∑ i, w i * (f i).monomialEval (a i) x := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [((f i).mem_activeMonomials_iff_eq_eval x (ha_supp i)).mp (ha_act i)]
      _ ≤ (weightedProd f w).monomialEval u x :=
            weighted_sum_monomialEval_le ha_supp rfl x
      _ ≤ (weightedProd f w).support.sup' hne
            (fun v ↦ (weightedProd f w).coeff v + dotProduct x v) :=
            Finset.le_sup' (fun v ↦ (weightedProd f w).coeff v + dotProduct x v) hu_supp

/-- If each factor `f i` is homogeneous of degree `d i`, then `weightedProd f w` is homogeneous
of degree `∑ i, w i * d i`. -/
theorem IsHomogeneous.weightedProd {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {d : Fin m → ℝ} (hf : ∀ i, (f i).IsHomogeneous (d i)) (w : Fin m → ℝ) :
    (TropicalPolynomial.weightedProd f w).IsHomogeneous (∑ i, w i * d i) := by
  rw [isHomogeneous_iff]; intro u hu
  obtain ⟨a, ha, rfl⟩ := mem_support_weightedProd_iff.mp hu
  calc
    ∑ j : Fin n, (∑ i : Fin m, w i • a i) j
        = ∑ j : Fin n, ∑ i : Fin m, w i * a i j := by simp [Finset.sum_apply]
    _ = ∑ i : Fin m, w i * ∑ j : Fin n, a i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin m, w i * d i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [(isHomogeneous_iff.mp (hf i)) (a i) (ha i)]

/-- For strictly positive weights $w_i > 0$, if a support tuple $a \in \prod_i \mathrm{supp}(f_i)$
attains the tropical evaluation of `weightedProd f w` at $x$, then each component $a_i$ is active
for $f_i$ at $x$. -/
theorem mem_activeMonomials_of_weighted_sum_eq_eval {m n : ℕ}
    {f : Fin m → TropicalPolynomial n} {w : Fin m → ℝ} {a : Fin m → Fin n → ℝ} {x : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (ha : ∀ i, a i ∈ (f i).support)
    (hsum : ∑ i, w i * (f i).monomialEval (a i) x = (weightedProd f w).eval x) :
    ∀ i, a i ∈ (f i).activeMonomials x := by
  have hf : ∀ i, (f i).support.Nonempty := fun i ↦ ⟨a i, ha i⟩
  rw [eval_weightedProd hf (fun i ↦ (hw i).le) x] at hsum
  have hzero : ∑ i, w i * ((f i).eval x - (f i).monomialEval (a i) x) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hsum, sub_self]
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ w i * ((f i).eval x - (f i).monomialEval (a i) x) :=
    fun i _ ↦ mul_nonneg (hw i).le
      (by rw [sub_nonneg, monomialEval_apply]; exact coeff_add_dotProduct_le_eval (ha i) x)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
  intro i
  rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hwi | hdiff
  · exact absurd hwi (hw i).ne'
  · exact ((f i).mem_activeMonomials_iff_eq_eval x (ha i)).mpr (sub_eq_zero.mp hdiff).symm

/-- For strictly positive weights $w_i > 0$, an exponent $u$ is active for `weightedProd f w` at
$x$ if and only if $u = \sum_i w_i a_i$ for a tuple of active monomials $a_i \in
\mathcal{A}(f_i, x)$. -/
theorem mem_activeMonomials_weightedProd_iff {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {x u : Fin n → ℝ} :
    u ∈ (weightedProd f w).activeMonomials x ↔
      ∃ a : Fin m → Fin n → ℝ, (∀ i, a i ∈ (f i).activeMonomials x) ∧ ∑ i, w i • a i = u := by
  constructor
  · intro hu
    have hu_supp : u ∈ (weightedProd f w).support :=
      (weightedProd f w).activeMonomials_subset_support x hu
    obtain ⟨a, ha_supp, rfl, hcoeff⟩ := exists_eq_coeff_weightedProd hu_supp
    have hu_eq : (weightedProd f w).monomialEval (∑ i, w i • a i) x = (weightedProd f w).eval x :=
      ((weightedProd f w).mem_activeMonomials_iff_eq_eval x hu_supp).mp hu
    have hsum_eq : ∑ i, w i * (f i).monomialEval (a i) x = (weightedProd f w).eval x := by
      rw [← hu_eq, monomialEval_apply, hcoeff, dotProduct_weighted_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [monomialEval_apply, mul_add]
    exact ⟨a, mem_activeMonomials_of_weighted_sum_eq_eval hw ha_supp hsum_eq, rfl⟩
  · rintro ⟨a, ha_act, rfl⟩
    have ha_supp : ∀ i, a i ∈ (f i).support :=
      fun i ↦ (f i).activeMonomials_subset_support x (ha_act i)
    have hf : ∀ i, (f i).support.Nonempty := fun i ↦ ⟨a i, ha_supp i⟩
    let u : Fin n → ℝ := ∑ i, w i • a i
    have hu_supp : u ∈ (weightedProd f w).support :=
      mem_support_weightedProd_iff.mpr ⟨a, ha_supp, rfl⟩
    rw [(weightedProd f w).mem_activeMonomials_iff_eq_eval x hu_supp]
    refine le_antisymm (by rw [monomialEval_apply]; exact coeff_add_dotProduct_le_eval hu_supp x) ?_
    calc
      (weightedProd f w).eval x
          = ∑ i, w i * (f i).eval x := eval_weightedProd hf (fun i ↦ (hw i).le) x
      _ = ∑ i, w i * (f i).monomialEval (a i) x := Finset.sum_congr rfl fun i _ ↦ by
            rw [((f i).mem_activeMonomials_iff_eq_eval x (ha_supp i)).mp (ha_act i)]
      _ ≤ (weightedProd f w).monomialEval u x := weighted_sum_monomialEval_le ha_supp rfl x

/-- Explicit `Finset` formula for the active monomials of `weightedProd f w` when `∀ i, 0 < w i`. -/
theorem activeMonomials_weightedProd {m n : ℕ} (f : Fin m → TropicalPolynomial n)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (x : Fin n → ℝ) :
    (weightedProd f w).activeMonomials x = by
      classical
      exact (Fintype.piFinset fun i ↦ (f i).activeMonomials x).image (fun a ↦ ∑ i, w i • a i) := by
  classical ext u; rw [mem_activeMonomials_weightedProd_iff hw, Finset.mem_image]
  simp [Fintype.mem_piFinset]

/-- **Tropical Hypersurface of a Positive Weighted Product**: for nonempty factor supports and
strictly positive weights $w_i > 0$, the tropical hypersurface of $\bigodot_{i=1}^m f_i^{\odot
w_i}$ equals the union $\bigcup_{i=1}^m \mathcal{H}(f_i)$. -/
theorem hypersurface_weightedProd {m n : ℕ} {f : Fin m → TropicalPolynomial n} {w : Fin m → ℝ}
    (hf : ∀ i, (f i).support.Nonempty) (hw : ∀ i, 0 < w i) :
    (weightedProd f w).hypersurface = ⋃ i, (f i).hypersurface := by
  classical ext x; rw [mem_hypersurface_iff_exists_ne, Set.mem_iUnion]; constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hne⟩
    obtain ⟨a₁, ha₁, rfl⟩ := (mem_activeMonomials_weightedProd_iff hw).mp hu₁
    obtain ⟨a₂, ha₂, rfl⟩ := (mem_activeMonomials_weightedProd_iff hw).mp hu₂
    obtain ⟨i, hi⟩ : ∃ i, a₁ i ≠ a₂ i := by
      by_contra hall; push Not at hall
      exact hne (Finset.sum_congr rfl fun i _ ↦ by rw [hall i])
    exact ⟨i, ((f i).mem_hypersurface_iff_exists_ne x).mpr ⟨a₁ i, ha₁ i, a₂ i, ha₂ i, hi⟩⟩
  · rintro ⟨i₀, hx⟩
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := ((f i₀).mem_hypersurface_iff_exists_ne x).mp hx
    choose c hc using fun i ↦ (f i).activeMonomials_nonempty (hf i) x
    let a₁ : Fin m → Fin n → ℝ := Function.update c i₀ b₁
    let a₂ : Fin m → Fin n → ℝ := Function.update c i₀ b₂
    have ha₁ : ∀ i, a₁ i ∈ (f i).activeMonomials x := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa [a₁] using hb₁
      · simpa [a₁, hi] using hc i
    have ha₂ : ∀ i, a₂ i ∈ (f i).activeMonomials x := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa [a₂] using hb₂
      · simpa [a₂, hi] using hc i
    refine ⟨∑ i, w i • a₁ i, (mem_activeMonomials_weightedProd_iff hw).mpr ⟨a₁, ha₁, rfl⟩,
      ∑ i, w i • a₂ i, (mem_activeMonomials_weightedProd_iff hw).mpr ⟨a₂, ha₂, rfl⟩, fun heq ↦ ?_⟩
    have hdiff : ∑ i, w i • (a₁ i - a₂ i) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, heq, sub_self]
    have hsingle : ∑ i, w i • (a₁ i - a₂ i) = w i₀ • (b₁ - b₂) := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [a₁, a₂, hi])
        (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)]; simp [a₁, a₂]
    rw [hsingle, smul_eq_zero] at hdiff
    exact hdiff.elim (hw i₀).ne' (fun hsub ↦ hne (sub_eq_zero.mp hsub))

/-- For nonempty factor supports and strictly positive weights $w_i > 0$, the closed cell of
`weightedProd f w` at its active monomial set at $x$ equals the common intersection cell
$\bigcap_{i=1}^m \xi(f_i, \mathcal{A}(f_i, x))$. -/
theorem closedCell_activeMonomials_weightedProd {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {w : Fin m → ℝ} (hf : ∀ i, (f i).support.Nonempty) (hw : ∀ i, 0 < w i) (x : Fin n → ℝ) :
    (weightedProd f w).closedCell ((weightedProd f w).activeMonomials x) =
      intersectionCell f (fun i ↦ (f i).activeMonomials x) := by
  classical ext y
  rw [mem_closedCell_iff_subset_activeMonomials
    ((weightedProd f w).activeMonomials_subset_support x), mem_intersectionCell]
  constructor
  · intro hsub i₀
    rw [mem_closedCell_iff_subset_activeMonomials ((f i₀).activeMonomials_subset_support x)]
    intro b hb
    choose c hc using fun i ↦ (f i).activeMonomials_nonempty (hf i) x
    let a : Fin m → Fin n → ℝ := Function.update c i₀ b
    have ha_x : ∀ i, a i ∈ (f i).activeMonomials x := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa [a] using hb
      · simpa [a, hi] using hc i
    have ha_supp : ∀ i, a i ∈ (f i).support :=
      fun i ↦ (f i).activeMonomials_subset_support x (ha_x i)
    let u : Fin n → ℝ := ∑ i, w i • a i
    have hu_x : u ∈ (weightedProd f w).activeMonomials x :=
      (mem_activeMonomials_weightedProd_iff hw).mpr ⟨a, ha_x, rfl⟩
    have hu_y : u ∈ (weightedProd f w).activeMonomials y := hsub hu_x
    have hu_supp : u ∈ (weightedProd f w).support :=
      (weightedProd f w).activeMonomials_subset_support x hu_x
    have hcoeff_eq : (weightedProd f w).coeff u = ∑ i, w i * (f i).coeff (a i) := by
      apply le_antisymm _ (le_coeff_weightedProd ha_supp rfl)
      have hx_eval : (weightedProd f w).monomialEval u x = ∑ i, w i * (f i).eval x := by
        rw [((weightedProd f w).mem_activeMonomials_iff_eq_eval x hu_supp).mp hu_x,
          eval_weightedProd hf (fun i ↦ (hw i).le) x]
      have ha_eval : ∑ i, w i * (f i).monomialEval (a i) x = ∑ i, w i * (f i).eval x :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [((f i).mem_activeMonomials_iff_eq_eval x (ha_supp i)).mp (ha_x i)]
      rw [monomialEval_apply, dotProduct_weighted_sum] at hx_eval
      simp only [monomialEval_apply, mul_add, Finset.sum_add_distrib] at ha_eval
      linarith
    have hy_sum : ∑ i, w i * (f i).monomialEval (a i) y = (weightedProd f w).eval y := by
      rw [← ((weightedProd f w).mem_activeMonomials_iff_eq_eval y hu_supp).mp hu_y,
        monomialEval_apply, hcoeff_eq, dotProduct_weighted_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [monomialEval_apply, mul_add]
    simpa [a] using mem_activeMonomials_of_weighted_sum_eq_eval hw ha_supp hy_sum i₀
  · intro hall u hu
    obtain ⟨a, ha_x, rfl⟩ := (mem_activeMonomials_weightedProd_iff hw).mp hu
    refine (mem_activeMonomials_weightedProd_iff hw).mpr ⟨a, fun i ↦ ?_, rfl⟩
    exact (mem_closedCell_iff_subset_activeMonomials
      ((f i).activeMonomials_subset_support x)).mp (hall i) (ha_x i)

private def weightedSumLinearMap {m : ℕ} (n : ℕ) (w : Fin m → ℝ) :
    (Fin m → Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun q := ∑ i, w i • q i
  map_add' q₁ q₂ := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c q := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

private lemma convexHull_weighted_piFinset {m n : ℕ} (S : Fin m → Finset (Fin n → ℝ))
    (w : Fin m → ℝ) :
    convexHull ℝ
        ((by classical exact (Fintype.piFinset S).image (fun a ↦ ∑ i, w i • a i) :
          Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      {u : Fin n → ℝ | ∃ q : Fin m → Fin n → ℝ,
        (∀ i, q i ∈ convexHull ℝ (S i : Set (Fin n → ℝ))) ∧ ∑ i, w i • q i = u} := by
  classical
  let L := weightedSumLinearMap n w
  let P : Set (Fin m → Fin n → ℝ) := Set.univ.pi (fun i ↦ (S i : Set (Fin n → ℝ)))
  have himg : (((Fintype.piFinset S).image (fun a ↦ ∑ i, w i • a i) : Finset (Fin n → ℝ)) :
      Set (Fin n → ℝ)) = L '' P := by
    ext u; simp [L, weightedSumLinearMap, P]
  have hconvP : convexHull ℝ P =
      Set.univ.pi (fun i ↦ convexHull ℝ (S i : Set (Fin n → ℝ))) := by
    apply Subset.antisymm
    · exact convexHull_min (Set.pi_mono fun i _ ↦ subset_convexHull ℝ _)
        (convex_pi fun i _ ↦ convex_convexHull ℝ _)
    · exact fun q hq ↦ mem_convexHull_pi (fun i _ ↦ hq i trivial)
  rw [himg, ← LinearMap.image_convexHull, hconvP]
  ext u
  simp [L, weightedSumLinearMap]

/-- **Newton Polytope Minkowski Sum Identity**: the Newton polytope of `weightedProd f w` equals
the weighted Minkowski sum $\sum_{i=1}^m w_i \Delta(f_i)$. -/
theorem newtonPolytope_weightedProd {m n : ℕ} (f : Fin m → TropicalPolynomial n)
    (w : Fin m → ℝ) :
    (weightedProd f w).newtonPolytope =
      {u : Fin n → ℝ | ∃ q : Fin m → Fin n → ℝ,
        (∀ i, q i ∈ (f i).newtonPolytope) ∧ ∑ i, w i • q i = u} := by
  rw [newtonPolytope_eq, weightedProd_def]
  simpa [newtonPolytope_eq] using convexHull_weighted_piFinset (fun i ↦ (f i).support) w

/-- When convex weights $w_i \ge 0$ satisfy $\sum_{i=1}^m w_i = 1$ and every factor has the same
convex Newton polytope $P$, the Newton polytope of `weightedProd f w` equals $P$. -/
theorem newtonPolytope_weightedProd_eq_of_eq {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {w : Fin m → ℝ} {P : Set (Fin n → ℝ)} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hconv : Convex ℝ P) (hP : ∀ i, (f i).newtonPolytope = P) :
    (weightedProd f w).newtonPolytope = P := by
  rw [newtonPolytope_weightedProd]
  ext u
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hconv.sum_mem (fun i _ ↦ hw i) hsum (fun i _ ↦ by rw [← hP i]; exact hq i)
  · intro hu
    refine ⟨fun _ ↦ u, fun i ↦ by rw [hP i]; exact hu, ?_⟩
    rw [← Finset.sum_smul, hsum, one_smul]

/-- **Dual Cell Polytope Minkowski Sum Identity**: for strictly positive weights $w_i > 0$, the
dual cell polytope of `weightedProd f w` at $x$ equals the weighted Minkowski sum
$\sum_{i=1}^m w_i \Delta_x(f_i)$. -/
theorem dualCellPolytope_weightedProd {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (x : Fin n → ℝ) :
    (weightedProd f w).dualCellPolytope x =
      {u : Fin n → ℝ | ∃ q : Fin m → Fin n → ℝ,
        (∀ i, q i ∈ (f i).dualCellPolytope x) ∧ ∑ i, w i • q i = u} := by
  rw [dualCellPolytope_eq, activeMonomials_weightedProd f hw x]
  simpa [dualCellPolytope_eq] using
    convexHull_weighted_piFinset (fun i ↦ (f i).activeMonomials x) w

end WeightedProduct

/-! ### 4. Cayley Embedding and the Weighted Cayley Trick -/

section CayleyTrick

/-- Block-concatenation embedding $(\mathbb{R}^m \times \mathbb{R}^n) \to \mathbb{R}^{m+n}$
sending $(v, u)$ to `Fin.append v u`. -/
def cayleyVec {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ)) : Fin (m + n) → ℝ :=
  Fin.append p.1 p.2

/-- Defining formula for `TropicalPolynomial.cayleyVec`. -/
lemma cayleyVec_def {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    cayleyVec p = Fin.append p.1 p.2 := by rfl

@[simp, grind =] lemma cayleyVec_castAdd {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ))
    (i : Fin m) :
    cayleyVec p (Fin.castAdd n i) = p.1 i := by
  simp [cayleyVec]

@[simp, grind =] lemma cayleyVec_natAdd {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ))
    (j : Fin n) :
    cayleyVec p (Fin.natAdd m j) = p.2 j := by
  simp [cayleyVec]

/-- First-block projection $\mathbb{R}^{m+n} \to \mathbb{R}^m$ extracting coordinates
`Fin.castAdd n i`. -/
def cayleyFst {m n : ℕ} (z : Fin (m + n) → ℝ) : Fin m → ℝ :=
  fun i ↦ z (Fin.castAdd n i)

/-- Defining formula for `TropicalPolynomial.cayleyFst`. -/
lemma cayleyFst_def {m n : ℕ} (z : Fin (m + n) → ℝ) :
    cayleyFst z = fun i ↦ z (Fin.castAdd n i) := by rfl

@[simp, grind =] lemma cayleyFst_apply {m n : ℕ} (z : Fin (m + n) → ℝ) (i : Fin m) :
    cayleyFst z i = z (Fin.castAdd n i) := by rfl

/-- Second-block projection $\mathbb{R}^{m+n} \to \mathbb{R}^n$ extracting coordinates
`Fin.natAdd m j`. -/
def cayleySnd {m n : ℕ} (z : Fin (m + n) → ℝ) : Fin n → ℝ :=
  fun j ↦ z (Fin.natAdd m j)

/-- Defining formula for `TropicalPolynomial.cayleySnd`. -/
lemma cayleySnd_def {m n : ℕ} (z : Fin (m + n) → ℝ) :
    cayleySnd z = fun j ↦ z (Fin.natAdd m j) := by rfl

@[simp, grind =] lemma cayleySnd_apply {m n : ℕ} (z : Fin (m + n) → ℝ) (j : Fin n) :
    cayleySnd z j = z (Fin.natAdd m j) := by rfl

@[simp, grind =] lemma cayleyFst_cayleyVec {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    cayleyFst (cayleyVec p) = p.1 := by
  ext i; simp

@[simp, grind =] lemma cayleySnd_cayleyVec {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    cayleySnd (cayleyVec p) = p.2 := by
  ext j; simp

@[simp, grind =] lemma cayleyVec_cayleyFst_cayleySnd {m n : ℕ} (z : Fin (m + n) → ℝ) :
    cayleyVec (cayleyFst z, cayleySnd z) = z :=
  Fin.append_castAdd_natAdd

/-- `cayleyVec` is injective. -/
theorem cayleyVec_injective {m n : ℕ} :
    Function.Injective (cayleyVec (m := m) (n := n)) := by
  intro p q h
  ext i
  · exact congrFun ( by simpa using congrArg cayleyFst h ) i
  · exact congrFun ( by simpa using congrArg cayleySnd h ) i

@[simp] lemma cayleyVec_inj {m n : ℕ} {p q : (Fin m → ℝ) × (Fin n → ℝ)} :
    cayleyVec p = cayleyVec q ↔ p = q :=
  cayleyVec_injective.eq_iff

@[simp] lemma cayleyVec_zero {m n : ℕ} :
    cayleyVec (0 : (Fin m → ℝ) × (Fin n → ℝ)) = 0 := by
  ext k
  exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k

@[simp] lemma cayleyVec_add {m n : ℕ} (p q : (Fin m → ℝ) × (Fin n → ℝ)) :
    cayleyVec (p + q) = cayleyVec p + cayleyVec q := by
  ext k
  exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k

@[simp] lemma cayleyVec_smul {m n : ℕ} (c : ℝ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    cayleyVec (c • p) = c • cayleyVec p := by
  ext k
  exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k

/-- Real linear equivalence $(\mathbb{R}^m \times \mathbb{R}^n) \simeq_{\mathbb{R}}
\mathbb{R}^{m+n}$ induced by `cayleyVec` and `(cayleyFst, cayleySnd)`. -/
def cayleyLinearEquiv (m n : ℕ) : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (m + n) → ℝ) where
  toFun := cayleyVec
  map_add' := cayleyVec_add
  map_smul' := cayleyVec_smul
  invFun z := (cayleyFst z, cayleySnd z)
  left_inv p := by ext <;> simp
  right_inv := cayleyVec_cayleyFst_cayleySnd

/-- Defining formula for `TropicalPolynomial.cayleyLinearEquiv`. -/
lemma cayleyLinearEquiv_def (m n : ℕ) :
    (cayleyLinearEquiv m n : ((Fin m → ℝ) × (Fin n → ℝ)) → (Fin (m + n) → ℝ)) = cayleyVec := by
  rfl

@[simp, grind =] lemma cayleyLinearEquiv_apply {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    cayleyLinearEquiv m n p = cayleyVec p := by rfl

@[simp, grind =] lemma cayleyLinearEquiv_symm_apply {m n : ℕ} (z : Fin (m + n) → ℝ) :
    (cayleyLinearEquiv m n).symm z = (cayleyFst z, cayleySnd z) := by rfl

/-- Dot product in $\mathbb{R}^{m+n}$ splits across `cayleyVec` into the sum of block dot
products. -/
theorem dotProduct_cayleyVec {m n : ℕ} (p q : (Fin m → ℝ) × (Fin n → ℝ)) :
    dotProduct (cayleyVec p) (cayleyVec q) = dotProduct p.1 q.1 + dotProduct p.2 q.2 := by
  simp [dotProduct, Fin.sum_univ_add]

/-- Cayley exponent $(e_i, a) \in \mathbb{R}^{m+n}$ placing standard basis vector $e_i \in
\mathbb{R}^m$ in the first block and $a \in \mathbb{R}^n$ in the second block. -/
def cayleyPoint {m n : ℕ} (i : Fin m) (a : Fin n → ℝ) : Fin (m + n) → ℝ :=
  cayleyVec (Pi.single i 1, a)

/-- Defining formula for `TropicalPolynomial.cayleyPoint`. -/
lemma cayleyPoint_def {m n : ℕ} (i : Fin m) (a : Fin n → ℝ) :
    cayleyPoint i a = cayleyVec (Pi.single i 1, a) := by rfl

@[simp, grind =] lemma cayleyFst_cayleyPoint {m n : ℕ} (i : Fin m) (a : Fin n → ℝ) :
    cayleyFst (cayleyPoint i a) = Pi.single i 1 := by
  simp [cayleyPoint]

@[simp, grind =] lemma cayleySnd_cayleyPoint {m n : ℕ} (i : Fin m) (a : Fin n → ℝ) :
    cayleySnd (cayleyPoint i a) = a := by
  simp [cayleyPoint]

/-- `cayleyPoint` is jointly injective in the factor index `i` and exponent `a`. -/
@[simp, grind =] theorem cayleyPoint_inj {m n : ℕ} {i i' : Fin m} {a a' : Fin n → ℝ} :
    cayleyPoint i a = cayleyPoint i' a' ↔ i = i' ∧ a = a' := by
  constructor
  · intro h
    have hfst := congrFun (congrArg cayleyFst h) i
    simp only [cayleyFst_cayleyPoint, Pi.single_eq_same] at hfst
    have hi : i = i' := by
      by_contra hne
      rw [Pi.single_eq_of_ne hne] at hfst
      norm_num at hfst
    have hsnd := congrArg cayleySnd h
    simp only [cayleySnd_cayleyPoint] at hsnd
    exact ⟨hi, hsnd⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma cayleyPoint_injective {m n : ℕ} (i : Fin m) :
    Function.Injective (cayleyPoint i : (Fin n → ℝ) → (Fin (m + n) → ℝ)) :=
  fun _ _ h ↦ (cayleyPoint_inj.mp h).2

@[simp] lemma dotProduct_cayleyVec_cayleyPoint {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ))
    (i : Fin m) (a : Fin n → ℝ) :
    dotProduct (cayleyVec p) (cayleyPoint i a) = p.1 i + dotProduct p.2 a := by
  rw [cayleyPoint_def, dotProduct_cayleyVec, dotProduct_single, mul_one]

/-- The **Cayley tropical polynomial** $\mathrm{Cay}(f_1, \dots, f_m)$ in $m + n$ variables
supported on $\bigsqcup_{i=1}^m \{(e_i, a) \mid a \in \mathrm{supp}(f_i)\}$ with coefficients
inherited from each factor $f_i$. -/
noncomputable def cayleyPoly {m n : ℕ} (f : Fin m → TropicalPolynomial n) :
    TropicalPolynomial (m + n) where
  support := by
    classical
    exact Finset.univ.biUnion (fun i : Fin m ↦ (f i).support.image (cayleyPoint i))
  coeff z := by
    classical
    exact if h : ∃ i : Fin m, ∃ a ∈ (f i).support, cayleyPoint i a = z then
      (f h.choose).coeff (cayleySnd z)
    else 0

/-- Defining formula for `TropicalPolynomial.cayleyPoly`. -/
lemma cayleyPoly_def {m n : ℕ} (f : Fin m → TropicalPolynomial n) :
    cayleyPoly f =
      { support := by
          classical
          exact Finset.univ.biUnion (fun i : Fin m ↦ (f i).support.image (cayleyPoint i))
        coeff := fun z ↦ by
          classical
          exact if h : ∃ i : Fin m, ∃ a ∈ (f i).support, cayleyPoint i a = z then
            (f h.choose).coeff (cayleySnd z)
          else 0 } := by rfl

@[simp, grind =] theorem mem_support_cayleyPoly_iff {m n : ℕ}
    {f : Fin m → TropicalPolynomial n} {z : Fin (m + n) → ℝ} :
    z ∈ (cayleyPoly f).support ↔
      ∃ i : Fin m, ∃ a ∈ (f i).support, cayleyPoint i a = z := by
  classical
  simp [cayleyPoly]

@[simp, grind =] theorem support_cayleyPoly_nonempty_iff {m n : ℕ}
    {f : Fin m → TropicalPolynomial n} :
    (cayleyPoly f).support.Nonempty ↔ ∃ i : Fin m, (f i).support.Nonempty := by
  simp only [Finset.Nonempty, mem_support_cayleyPoly_iff]
  exact ⟨fun ⟨_, i, a, ha, _⟩ ↦ ⟨i, a, ha⟩, fun ⟨i, a, ha⟩ ↦ ⟨cayleyPoint i a, i, a, ha, rfl⟩⟩

/-- For $a \in \mathrm{supp}(f_i)$, the coefficient of `cayleyPoly f` at `cayleyPoint i a` is
`(f i).coeff a`. -/
@[simp, grind =] theorem coeff_cayleyPoly_cayleyPoint {m n : ℕ}
    {f : Fin m → TropicalPolynomial n} {i : Fin m} {a : Fin n → ℝ} (ha : a ∈ (f i).support) :
    (cayleyPoly f).coeff (cayleyPoint i a) = (f i).coeff a := by
  classical
  have hex : ∃ i' : Fin m, ∃ a' ∈ (f i').support, cayleyPoint i' a' = cayleyPoint i a :=
    ⟨i, a, ha, rfl⟩
  change (if h : ∃ i' : Fin m, ∃ a' ∈ (f i').support, cayleyPoint i' a' = cayleyPoint i a then
    (f h.choose).coeff (cayleySnd (cayleyPoint i a)) else 0) = (f i).coeff a
  rw [dite_eq_left_of_eq_true (eq_true hex), cayleySnd_cayleyPoint]
  obtain ⟨a', _, heq⟩ := hex.choose_spec
  rw [(cayleyPoint_inj.mp heq).1]

/-- Monomial evaluation of `cayleyPoly f` at `cayleyPoint i a` (`a ∈ (f i).support`) and
`cayleyVec p` equals `p.1 i + (f i).monomialEval a p.2`. -/
theorem monomialEval_cayleyPoly_cayleyPoint {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {i : Fin m} {a : Fin n → ℝ} (ha : a ∈ (f i).support) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    (cayleyPoly f).monomialEval (cayleyPoint i a) (cayleyVec p) =
      p.1 i + (f i).monomialEval a p.2 := by
  rw [monomialEval_apply, coeff_cayleyPoly_cayleyPoint ha, dotProduct_cayleyVec_cayleyPoint,
    monomialEval_apply]
  ring

/-- If every factor `f i` is homogeneous of the same degree `d`, then `cayleyPoly f` is
homogeneous of degree `1 + d`. -/
theorem IsHomogeneous.cayleyPoly {m n : ℕ} {f : Fin m → TropicalPolynomial n} {d : ℝ}
    (hf : ∀ i, (f i).IsHomogeneous d) :
    (TropicalPolynomial.cayleyPoly f).IsHomogeneous (1 + d) := by
  rw [isHomogeneous_iff]; intro z hz
  obtain ⟨i, a, ha, rfl⟩ := mem_support_cayleyPoly_iff.mp hz
  rw [cayleyPoint_def, cayleyVec_def, Fin.sum_univ_add]
  simp [(isHomogeneous_iff.mp (hf i)) a ha]

/-- Canonical Cayley lift vector $\bigl((-f_1(x), \dots, -f_m(x)),\, x\bigr) \in
\mathbb{R}^{m+n}$ normalizing all factor maxima to $0$ simultaneously. -/
noncomputable def cayleyLiftVec {m n : ℕ} (f : Fin m → TropicalPolynomial n)
    (x : Fin n → ℝ) : Fin (m + n) → ℝ :=
  cayleyVec (fun i ↦ -(f i).eval x, x)

/-- Defining formula for `TropicalPolynomial.cayleyLiftVec`. -/
lemma cayleyLiftVec_def {m n : ℕ} (f : Fin m → TropicalPolynomial n) (x : Fin n → ℝ) :
    cayleyLiftVec f x = cayleyVec (fun i ↦ -(f i).eval x, x) := by rfl

@[simp, grind =] lemma cayleyFst_cayleyLiftVec {m n : ℕ} (f : Fin m → TropicalPolynomial n)
    (x : Fin n → ℝ) : cayleyFst (cayleyLiftVec f x) = fun i ↦ -(f i).eval x := by
  simp [cayleyLiftVec]

@[simp, grind =] lemma cayleySnd_cayleyLiftVec {m n : ℕ} (f : Fin m → TropicalPolynomial n)
    (x : Fin n → ℝ) : cayleySnd (cayleyLiftVec f x) = x := by
  simp [cayleyLiftVec]

/-- Evaluating `cayleyPoly f` at the canonical lift `cayleyLiftVec f x` always yields `0`. -/
@[simp, grind =] theorem eval_cayleyPoly_cayleyLiftVec {m n : ℕ}
    (f : Fin m → TropicalPolynomial n) (x : Fin n → ℝ) :
    (cayleyPoly f).eval (cayleyLiftVec f x) = 0 := by
  by_cases hne : (cayleyPoly f).support.Nonempty
  · obtain ⟨i₀, hi₀⟩ := support_cayleyPoly_nonempty_iff.mp hne
    rw [eval_eq_sup' hne]
    apply le_antisymm
    · refine Finset.sup'_le hne _ fun z hz ↦ ?_
      obtain ⟨i, a, ha, rfl⟩ := mem_support_cayleyPoly_iff.mp hz
      have hmon := monomialEval_cayleyPoly_cayleyPoint ha (fun k ↦ -(f k).eval x, x)
      rw [monomialEval_apply] at hmon
      rw [cayleyLiftVec_def, hmon, monomialEval_apply]
      linarith [coeff_add_dotProduct_le_eval ha x]
    · obtain ⟨a₀, ha₀⟩ := (f i₀).activeMonomials_nonempty hi₀ x
      have ha₀_supp : a₀ ∈ (f i₀).support := (f i₀).activeMonomials_subset_support x ha₀
      have hz₀ : cayleyPoint i₀ a₀ ∈ (cayleyPoly f).support :=
        mem_support_cayleyPoly_iff.mpr ⟨i₀, a₀, ha₀_supp, rfl⟩
      have hmon := monomialEval_cayleyPoly_cayleyPoint ha₀_supp (fun k ↦ -(f k).eval x, x)
      rw [((f i₀).mem_activeMonomials_iff_eq_eval x ha₀_supp).mp ha₀, neg_add_cancel] at hmon
      have h0 : (0 : ℝ) = (cayleyPoly f).coeff (cayleyPoint i₀ a₀) +
          dotProduct (cayleyLiftVec f x) (cayleyPoint i₀ a₀) := by
        rw [cayleyLiftVec_def, ← monomialEval_apply, hmon]
      rw [h0]
      exact Finset.le_sup'
        (fun z ↦ (cayleyPoly f).coeff z + dotProduct (cayleyLiftVec f x) z) hz₀
  · exact eval_of_support_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hne) _

/-- An exponent $z \in \mathbb{R}^{m+n}$ is active for `cayleyPoly f` at `cayleyLiftVec f x` if
and only if $z = (e_i, a)$ for some $i$ and some $a \in \mathcal{A}(f_i, x)$. -/
theorem mem_activeMonomials_cayleyPoly_cayleyLiftVec_iff {m n : ℕ}
    {f : Fin m → TropicalPolynomial n} {x : Fin n → ℝ} {z : Fin (m + n) → ℝ} :
    z ∈ (cayleyPoly f).activeMonomials (cayleyLiftVec f x) ↔
      ∃ i : Fin m, ∃ a ∈ (f i).activeMonomials x, cayleyPoint i a = z := by
  constructor
  · intro hz
    have hz_supp := (cayleyPoly f).activeMonomials_subset_support _ hz
    obtain ⟨i, a, ha_supp, rfl⟩ := mem_support_cayleyPoly_iff.mp hz_supp
    have hz_eq := ((cayleyPoly f).mem_activeMonomials_iff_eq_eval _ hz_supp).mp hz
    rw [eval_cayleyPoly_cayleyLiftVec, cayleyLiftVec_def,
      monomialEval_cayleyPoly_cayleyPoint ha_supp] at hz_eq
    exact ⟨i, a, ((f i).mem_activeMonomials_iff_eq_eval x ha_supp).mpr (by linarith), rfl⟩
  · rintro ⟨i, a, ha_act, rfl⟩
    have ha_supp := (f i).activeMonomials_subset_support x ha_act
    have hz_supp := mem_support_cayleyPoly_iff.mpr ⟨i, a, ha_supp, rfl⟩
    rw [(cayleyPoly f).mem_activeMonomials_iff_eq_eval _ hz_supp, eval_cayleyPoly_cayleyLiftVec,
      cayleyLiftVec_def, monomialEval_cayleyPoly_cayleyPoint ha_supp,
      ((f i).mem_activeMonomials_iff_eq_eval x ha_supp).mp ha_act, neg_add_cancel]

/-- Explicit disjoint-biUnion formula for the active monomials of `cayleyPoly f` at
`cayleyLiftVec f x`. -/
theorem activeMonomials_cayleyPoly_cayleyLiftVec {m n : ℕ} [DecidableEq (Fin (m + n) → ℝ)]
    (f : Fin m → TropicalPolynomial n) (x : Fin n → ℝ) :
    (cayleyPoly f).activeMonomials (cayleyLiftVec f x) =
      Finset.univ.biUnion (fun i : Fin m ↦ ((f i).activeMonomials x).image (cayleyPoint i)) := by
  ext z
  simp only [mem_activeMonomials_cayleyPoly_cayleyLiftVec_iff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image]

private noncomputable def cayleyBiUnionFinset {m n : ℕ}
    (S : Fin m → Finset (Fin n → ℝ)) : Finset (Fin (m + n) → ℝ) := by
  classical exact Finset.univ.biUnion (fun i : Fin m ↦ (S i).image (cayleyPoint i))

private lemma mem_cayleyBiUnionFinset {m n : ℕ} {S : Fin m → Finset (Fin n → ℝ)}
    {z : Fin (m + n) → ℝ} :
    z ∈ cayleyBiUnionFinset S ↔ ∃ i : Fin m, ∃ a ∈ S i, cayleyPoint i a = z := by
  classical simp [cayleyBiUnionFinset]

private lemma sum_cayleyBiUnion {m n : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Fin m → Finset (Fin n → ℝ)) (g : (Fin (m + n) → ℝ) → M) :
    (∑ z ∈ cayleyBiUnionFinset S, g z) =
      ∑ i : Fin m, ∑ a ∈ S i, g (cayleyPoint i a) := by
  classical
  unfold cayleyBiUnionFinset
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_image fun a _ b _ h ↦ cayleyPoint_injective i h
  · intro i _ j _ hij
    change Disjoint _ _; rw [Finset.disjoint_left]; intro z hzi hzj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hzi
    obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hzj
    exact hij (cayleyPoint_inj.mp heq.symm).1

private lemma cayleyFst_sum {m n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → Fin (m + n) → ℝ) :
    cayleyFst (∑ k ∈ s, c k • v k) = ∑ k ∈ s, c k • cayleyFst (v k) := by
  ext i; simp [cayleyFst, Finset.sum_apply]

private lemma cayleySnd_sum {m n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → Fin (m + n) → ℝ) :
    cayleySnd (∑ k ∈ s, c k • v k) = ∑ k ∈ s, c k • cayleySnd (v k) := by
  ext j; simp [cayleySnd, Finset.sum_apply]

private lemma cayleyBiUnion_fst_snd_of_sum_eq {m n : ℕ}
    (S : Fin m → Finset (Fin n → ℝ)) {lam : (Fin (m + n) → ℝ) → ℝ}
    {w : Fin m → ℝ} {u : Fin n → ℝ}
    (hsum_eq : ∑ z ∈ cayleyBiUnionFinset S, lam z • z = cayleyVec (w, u)) :
    (∀ i : Fin m, ∑ a ∈ S i, lam (cayleyPoint i a) = w i) ∧
      (∑ i : Fin m, ∑ a ∈ S i, lam (cayleyPoint i a) • a = u) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · have h1 := congrFun (congrArg cayleyFst hsum_eq) i
    rw [cayleyFst_cayleyVec, cayleyFst_sum,
      sum_cayleyBiUnion S (fun z ↦ lam z • cayleyFst z)] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, cayleyFst_cayleyPoint, smul_eq_mul] at h1
    rw [← h1, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      exact Finset.sum_eq_zero fun a _ ↦ by rw [Pi.single_eq_of_ne' hki, mul_zero]
    · exact fun hi_univ ↦ absurd (Finset.mem_univ i) hi_univ
  · have h2 := congrArg cayleySnd hsum_eq
    rw [cayleySnd_cayleyVec, cayleySnd_sum,
      sum_cayleyBiUnion S (fun z ↦ lam z • cayleySnd z)] at h2
    simpa using h2

private def mkCayleyWeight {m n : ℕ} (w : Fin m → ℝ) (ν : Fin m → (Fin n → ℝ) → ℝ)
    (z : Fin (m + n) → ℝ) : ℝ :=
  ∑ k : Fin m, cayleyFst z k * w k * ν k (cayleySnd z)

private lemma mkCayleyWeight_cayleyPoint {m n : ℕ} (w : Fin m → ℝ)
    (ν : Fin m → (Fin n → ℝ) → ℝ) (i : Fin m) (a : Fin n → ℝ) :
    mkCayleyWeight w ν (cayleyPoint i a) = w i * ν i a := by
  simp only [mkCayleyWeight, cayleyFst_cayleyPoint, cayleySnd_cayleyPoint]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by rw [Pi.single_eq_of_ne hki, zero_mul, zero_mul])
    (fun hi_univ ↦ absurd (Finset.mem_univ i) hi_univ)]
  simp

private lemma mkCayleyWeight_sum_and_vec {m n : ℕ} (S : Fin m → Finset (Fin n → ℝ))
    {w : Fin m → ℝ} (hsum : ∑ i, w i = 1) {ν : Fin m → (Fin n → ℝ) → ℝ}
    (hν_sum : ∀ i, ∑ a ∈ S i, ν i a = 1) :
    (∑ z ∈ cayleyBiUnionFinset S, mkCayleyWeight w ν z = 1) ∧
      (∑ z ∈ cayleyBiUnionFinset S, mkCayleyWeight w ν z • z =
        cayleyVec (w, ∑ i : Fin m, w i • ∑ a ∈ S i, ν i a • a)) := by
  refine ⟨?_, ?_⟩
  · rw [sum_cayleyBiUnion S (mkCayleyWeight w ν)]
    calc
      ∑ i : Fin m, ∑ a ∈ S i, mkCayleyWeight w ν (cayleyPoint i a)
          = ∑ i : Fin m, w i * ∑ a ∈ S i, ν i a := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [mkCayleyWeight_cayleyPoint, ← Finset.mul_sum]
      _ = ∑ i : Fin m, w i := Finset.sum_congr rfl fun i _ ↦ by rw [hν_sum i, mul_one]
      _ = 1 := hsum
  · rw [← cayleyVec_cayleyFst_cayleySnd (∑ z ∈ cayleyBiUnionFinset S, mkCayleyWeight w ν z • z)]
    congr 1; ext k
    · rw [cayleyFst_sum, sum_cayleyBiUnion S (fun z ↦ mkCayleyWeight w ν z • cayleyFst z)]
      simp only [Finset.sum_apply, Pi.smul_apply, mkCayleyWeight_cayleyPoint,
        cayleyFst_cayleyPoint, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same, mul_one, ← Finset.mul_sum, hν_sum k]
      · intro i _ hik
        exact Finset.sum_eq_zero fun a _ ↦ by rw [Pi.single_eq_of_ne' hik, mul_zero]
      · exact fun hk_univ ↦ absurd (Finset.mem_univ k) hk_univ
    · have hsnd : cayleySnd (∑ z ∈ cayleyBiUnionFinset S, mkCayleyWeight w ν z • z) =
          ∑ i : Fin m, w i • ∑ a ∈ S i, ν i a • a := by
        rw [cayleySnd_sum, sum_cayleyBiUnion S (fun z ↦ mkCayleyWeight w ν z • cayleySnd z)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [mkCayleyWeight_cayleyPoint, cayleySnd_cayleyPoint, mul_smul, ← Finset.smul_sum]
      simpa using congrFun hsnd k

private lemma cayleySection_convexHull_biUnion {m n : ℕ} (S : Fin m → Finset (Fin n → ℝ))
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    {u : Fin n → ℝ | cayleyVec (w, u) ∈ convexHull ℝ
      (cayleyBiUnionFinset S : Set (Fin (m + n) → ℝ))} =
      {u : Fin n → ℝ | ∃ q : Fin m → Fin n → ℝ,
        (∀ i, q i ∈ convexHull ℝ (S i : Set (Fin n → ℝ))) ∧ ∑ i, w i • q i = u} := by
  ext u; simp only [Set.mem_ofPred_eq]; constructor
  · intro hmem
    obtain ⟨lam, hlam_nonneg, _, hlam_eq⟩ := Finset.mem_convexHull'.mp hmem
    obtain ⟨hfst, hsnd⟩ := cayleyBiUnion_fst_snd_of_sum_eq S hlam_eq
    refine ⟨fun i ↦ (w i)⁻¹ • ∑ a ∈ S i, lam (cayleyPoint i a) • a, fun i ↦ ?_, ?_⟩
    · rw [Finset.mem_convexHull']
      refine ⟨fun a ↦ (w i)⁻¹ * lam (cayleyPoint i a),
        fun a ha ↦ mul_nonneg (inv_nonneg.mpr (hw i).le)
          (hlam_nonneg _ (mem_cayleyBiUnionFinset.mpr ⟨i, a, ha, rfl⟩)),
        by rw [← Finset.mul_sum, hfst i, inv_mul_cancel₀ (hw i).ne'],
        by simp [Finset.smul_sum, mul_smul]⟩
    · exact (Finset.sum_congr rfl fun i _ ↦ smul_inv_smul₀ (hw i).ne' _).trans hsnd
  · rintro ⟨q, hq, rfl⟩
    choose ν hν_nonneg hν_sum hν_eq using fun i ↦ Finset.mem_convexHull'.mp (hq i)
    obtain ⟨hμ_sum, hμ_vec⟩ := mkCayleyWeight_sum_and_vec S hsum hν_sum
    rw [Finset.mem_convexHull']
    refine ⟨mkCayleyWeight w ν, fun z hz ↦ ?_, hμ_sum, ?_⟩
    · obtain ⟨i, a, ha, rfl⟩ := mem_cayleyBiUnionFinset.mp hz
      rw [mkCayleyWeight_cayleyPoint]; exact mul_nonneg (hw i).le (hν_nonneg i a ha)
    · rw [hμ_vec]; congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [hν_eq i]

/-- **Weighted Cayley Newton Polytope Section Identity**: for strictly positive weights $w_i > 0$
with $\sum_{i=1}^m w_i = 1$, slicing the Newton polytope of `cayleyPoly f` at first-block fiber
$w$ yields the Newton polytope of `weightedProd f w`. -/
theorem cayleySection_newtonPolytope {m n : ℕ} (f : Fin m → TropicalPolynomial n)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    {u : Fin n → ℝ | cayleyVec (w, u) ∈ (cayleyPoly f).newtonPolytope} =
      (weightedProd f w).newtonPolytope := by
  rw [newtonPolytope_eq, cayleyPoly_def, newtonPolytope_weightedProd]
  simpa [newtonPolytope_eq, cayleyBiUnionFinset] using
    cayleySection_convexHull_biUnion (fun i ↦ (f i).support) hw hsum

/-- **Weighted Cayley Dual-Cell Section Identity**: for strictly positive weights $w_i > 0$ with
$\sum_{i=1}^m w_i = 1$, slicing the dual cell polytope of `cayleyPoly f` at `cayleyLiftVec f x`
along first-block fiber $w$ yields the dual cell polytope of `weightedProd f w` at $x$. -/
theorem cayleySection_dualCellPolytope {m n : ℕ} (f : Fin m → TropicalPolynomial n)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (x : Fin n → ℝ) :
    {u : Fin n → ℝ |
      cayleyVec (w, u) ∈ (cayleyPoly f).dualCellPolytope (cayleyLiftVec f x)} =
      (weightedProd f w).dualCellPolytope x := by
  classical
  have hact : (cayleyPoly f).activeMonomials (cayleyLiftVec f x) =
      cayleyBiUnionFinset (fun i ↦ (f i).activeMonomials x) := by
    ext z; rw [mem_activeMonomials_cayleyPoly_cayleyLiftVec_iff, mem_cayleyBiUnionFinset]
  rw [dualCellPolytope_eq, hact, dualCellPolytope_weightedProd hw x]
  simpa [dualCellPolytope_eq] using
    cayleySection_convexHull_biUnion (fun i ↦ (f i).activeMonomials x) hw hsum

/-- **Relative-Interior Cayley Section Transfer**: for strictly positive weights $w_i > 0$, if
`cayleyVec (w, u)` lies in the relative interior of `(cayleyPoly f).dualCellPolytope
(cayleyLiftVec f x)`, then $u$ lies in the relative interior of
`(weightedProd f w).dualCellPolytope x`. -/
theorem mem_intrinsicInterior_dualCellPolytope_weightedProd_of_cayleyVec {m n : ℕ}
    {f : Fin m → TropicalPolynomial n} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {x u : Fin n → ℝ}
    (hcay : cayleyVec (w, u) ∈
      intrinsicInterior ℝ ((cayleyPoly f).dualCellPolytope (cayleyLiftVec f x))) :
    u ∈ intrinsicInterior ℝ ((weightedProd f w).dualCellPolytope x) := by
  classical
  let A : Fin m → Finset (Fin n → ℝ) := fun i ↦ (f i).activeMonomials x
  have hact_eq : (cayleyPoly f).activeMonomials (cayleyLiftVec f x) = cayleyBiUnionFinset A := by
    ext z; rw [mem_activeMonomials_cayleyPoly_cayleyLiftVec_iff, mem_cayleyBiUnionFinset]
  rw [dualCellPolytope_eq, hact_eq, mem_intrinsicInterior_convexHull_finset_iff] at hcay
  obtain ⟨lam, hlam_pos, _, hlam_eq⟩ := hcay
  obtain ⟨hfst, hsnd⟩ := cayleyBiUnion_fst_snd_of_sum_eq A hlam_eq
  let T : Finset (Fin m → Fin n → ℝ) := Fintype.piFinset A
  let L : (Fin m → Fin n → ℝ) → Fin n → ℝ := fun a ↦ ∑ i, w i • a i
  let P : (Fin m → Fin n → ℝ) → ℝ := fun a ↦ ∏ i : Fin m, (lam (cayleyPoint i (a i)) / w i)
  have hP_pos : ∀ a ∈ T, 0 < P a := fun a ha ↦
    Finset.prod_pos fun i _ ↦ div_pos
      (hlam_pos _ (mem_cayleyBiUnionFinset.mpr ⟨i, a i, Fintype.mem_piFinset.mp ha i, rfl⟩))
      (hw i)
  have hnorm : ∀ i : Fin m, ∑ b ∈ A i, lam (cayleyPoint i b) / w i = 1 := fun i ↦ by
    rw [← Finset.sum_div, hfst i, div_self (hw i).ne']
  have hP_sum : ∑ a ∈ T, P a = 1 := by
    rw [← Finset.prod_univ_sum A (fun i b ↦ lam (cayleyPoint i b) / w i)]
    exact Finset.prod_eq_one fun i _ ↦ hnorm i
  have hP_moment : ∑ a ∈ T, P a • L a = u := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, L, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← hsnd, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    let g : Fin m → (Fin n → ℝ) → ℝ := fun i b ↦
      if i = i₀ then lam (cayleyPoint i₀ b) * b j else lam (cayleyPoint i b) / w i
    have hterm : ∀ a ∈ T, P a * (w i₀ * a i₀ j) = ∏ i : Fin m, g i (a i) := fun a _ ↦ by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ lam (cayleyPoint i (a i)) / w i)
        (Finset.mem_univ i₀), ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (a i))
        (Finset.mem_univ i₀)]
      have hhead : (lam (cayleyPoint i₀ (a i₀)) / w i₀) * (w i₀ * a i₀ j) = g i₀ (a i₀) := by
        simp only [g, ↓reduceIte]; have hne : w i₀ ≠ 0 := (hw i₀).ne'; field_simp
      have htail : (∏ i ∈ Finset.univ.erase i₀, lam (cayleyPoint i (a i)) / w i) =
          ∏ i ∈ Finset.univ.erase i₀, g i (a i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [g, Finset.ne_of_mem_erase hi]
      rw [htail, mul_right_comm, hhead]
    rw [Finset.sum_congr rfl hterm, ← Finset.prod_univ_sum A g,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑ b ∈ A i, g i b) (Finset.mem_univ i₀)]
    have hrest : (∏ i ∈ Finset.univ.erase i₀, ∑ b ∈ A i, g i b) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simpa [g, Finset.ne_of_mem_erase hi] using hnorm i
    rw [hrest, mul_one]; simp [g]
  rw [dualCellPolytope_eq, mem_intrinsicInterior_convexHull_finset_iff]
  let S_prod := (weightedProd f w).activeMonomials x
  have hmem_S : ∀ v, v ∈ S_prod ↔ ∃ a ∈ T, L a = v := fun v ↦ by
    dsimp only [S_prod, T, L]
    rw [mem_activeMonomials_weightedProd_iff hw]
    exact exists_congr fun a ↦ and_congr_left' Fintype.mem_piFinset.symm
  let μ : (Fin n → ℝ) → ℝ := fun v ↦ ∑ a ∈ T.filter (fun a ↦ L a = v), P a
  refine ⟨μ, fun v hv ↦ ?_, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (hmem_S v).mp hv
    exact Finset.sum_pos (fun b hb ↦ hP_pos b (Finset.mem_of_mem_filter b hb))
      ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  · rw [Finset.sum_fiberwise_of_maps_to (g := L) (t := S_prod)
      (fun a ha ↦ (hmem_S (L a)).mpr ⟨a, ha, rfl⟩), hP_sum]
  · have hfib : ∑ v ∈ S_prod, μ v • v =
        ∑ v ∈ S_prod, ∑ a ∈ T.filter (fun a ↦ L a = v), P a • L a :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    rw [hfib, Finset.sum_fiberwise_of_maps_to (g := L) (t := S_prod)
      (fun a ha ↦ (hmem_S (L a)).mpr ⟨a, ha, rfl⟩), hP_moment]

private lemma exists_pos_lift_of_image {α E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : Finset α) (L : α → E) (I : Finset E) (hI : ∀ v, v ∈ I ↔ ∃ a ∈ T, L a = v)
    {μ : E → ℝ} {u : E} (hμ_pos : ∀ v ∈ I, 0 < μ v) (hμ_sum : ∑ v ∈ I, μ v = 1)
    (hμ_vec : ∑ v ∈ I, μ v • v = u) :
    ∃ Q : α → ℝ, (∀ a ∈ T, 0 < Q a) ∧ (∑ a ∈ T, Q a = 1) ∧ ∑ a ∈ T, Q a • L a = u := by
  classical
  let fib : E → Finset α := fun v ↦ T.filter (fun a ↦ L a = v)
  let Q : α → ℝ := fun a ↦ μ (L a) / ((fib (L a)).card : ℝ)
  have hfib_pos : ∀ v ∈ I, 0 < ((fib v).card : ℝ) := fun v hv ↦ by
    obtain ⟨a, ha, rfl⟩ := (hI v).mp hv
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩)
  have hQ_fib : ∀ v ∈ I, ∑ b ∈ fib v, Q b = μ v := fun v hv ↦ by
    have hcongr : ∀ b ∈ fib v, Q b = μ v / ((fib v).card : ℝ) :=
      fun b hb ↦ by simp only [Q, (Finset.mem_filter.mp hb).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (hfib_pos v hv).ne']
  refine ⟨Q, fun a ha ↦ div_pos (hμ_pos _ ((hI (L a)).mpr ⟨a, ha, rfl⟩))
    (hfib_pos _ ((hI (L a)).mpr ⟨a, ha, rfl⟩)), ?_, ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := I)
      (fun a ha ↦ (hI (L a)).mpr ⟨a, ha, rfl⟩), Finset.sum_congr rfl hQ_fib, hμ_sum]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := I)
      (fun a ha ↦ (hI (L a)).mpr ⟨a, ha, rfl⟩)]
    have hfib_vec : ∀ v ∈ I, ∑ b ∈ fib v, Q b • L b = μ v • v := fun v hv ↦ by
      have hcongr : ∀ b ∈ fib v, Q b • L b = Q b • v :=
        fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_smul, hQ_fib v hv]
    rw [Finset.sum_congr rfl hfib_vec, hμ_vec]

private lemma mem_eval_active_iff {m n : ℕ} {A : Fin m → Finset (Fin n → ℝ)}
    (hAne : ∀ i, (A i).Nonempty) (i : Fin m) (b : Fin n → ℝ) :
    b ∈ A i ↔ ∃ a ∈ Fintype.piFinset A, a i = b := by
  constructor
  · intro hb
    choose c hc using hAne
    refine ⟨Function.update c i b, Fintype.mem_piFinset.mpr fun k ↦ ?_,
      Function.update_self i b c⟩
    by_cases hk : k = i
    · subst hk; simpa using hb
    · simpa [hk] using hc k
  · rintro ⟨a, ha, rfl⟩
    exact Fintype.mem_piFinset.mp ha i

/-- **Relative-Interior Cayley Section Equivalence**: for strictly positive weights $w_i > 0$ with
$\sum_{i=1}^m w_i = 1$, `cayleyVec (w, u)` lies in the relative interior of
`(cayleyPoly f).dualCellPolytope (cayleyLiftVec f x)` if and only if $u$ lies in the relative
interior of `(weightedProd f w).dualCellPolytope x`. -/
theorem cayleyVec_mem_intrinsicInterior_dualCellPolytope_iff {m n : ℕ}
    {f : Fin m → TropicalPolynomial n} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hsum : ∑ i, w i = 1) {x u : Fin n → ℝ} :
    cayleyVec (w, u) ∈
      intrinsicInterior ℝ ((cayleyPoly f).dualCellPolytope (cayleyLiftVec f x)) ↔
      u ∈ intrinsicInterior ℝ ((weightedProd f w).dualCellPolytope x) := by
  refine ⟨mem_intrinsicInterior_dualCellPolytope_weightedProd_of_cayleyVec hw, fun hu ↦ ?_⟩
  classical
  let A : Fin m → Finset (Fin n → ℝ) := fun i ↦ (f i).activeMonomials x
  let T : Finset (Fin m → Fin n → ℝ) := Fintype.piFinset A
  let L : (Fin m → Fin n → ℝ) → Fin n → ℝ := fun a ↦ ∑ i, w i • a i
  let S_prod := (weightedProd f w).activeMonomials x
  have hmem_S : ∀ v, v ∈ S_prod ↔ ∃ a ∈ T, L a = v := fun v ↦ by
    dsimp only [S_prod, T, L]
    rw [mem_activeMonomials_weightedProd_iff hw]
    exact exists_congr fun a ↦ and_congr_left' Fintype.mem_piFinset.symm
  rw [dualCellPolytope_eq, mem_intrinsicInterior_convexHull_finset_iff] at hu
  obtain ⟨μ, hμ_pos, hμ_sum, hμ_eq⟩ := hu
  obtain ⟨Q, hQ_pos, hQ_sum, hQ_moment⟩ :=
    exists_pos_lift_of_image T L S_prod hmem_S hμ_pos hμ_sum hμ_eq
  have hTne : T.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hQ_sum
  have hAne : ∀ i, (A i).Nonempty := Fintype.piFinset_nonempty.mp hTne
  let marg : Fin m → (Fin n → ℝ) → ℝ := fun i b ↦ ∑ a ∈ T.filter (fun a ↦ a i = b), Q a
  have hmarg_pos : ∀ (i : Fin m) {b : Fin n → ℝ}, b ∈ A i → 0 < marg i b := fun i {b} hb ↦ by
    obtain ⟨a₀, ha₀, rfl⟩ := (mem_eval_active_iff hAne i b).mp hb
    exact Finset.sum_pos (fun a ha ↦ hQ_pos a (Finset.mem_of_mem_filter a ha))
      ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
  have hmarg_sum : ∀ i : Fin m, ∑ b ∈ A i, marg i b = 1 := fun i ↦ by
    dsimp only [marg]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun a : Fin m → Fin n → ℝ ↦ a i) (t := A i)
      (fun a ha ↦ Fintype.mem_piFinset.mp ha i), hQ_sum]
  have hmarg_vec : ∀ i : Fin m, ∑ b ∈ A i, marg i b • b = ∑ a ∈ T, Q a • a i := fun i ↦ by
    have hfib : ∑ b ∈ A i, marg i b • b =
        ∑ b ∈ A i, ∑ d ∈ T.filter (fun d ↦ d i = b), Q d • d i :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hfib, Finset.sum_fiberwise_of_maps_to (g := fun a : Fin m → Fin n → ℝ ↦ a i) (t := A i)
      (fun a ha ↦ Fintype.mem_piFinset.mp ha i)]
  have hact_eq : (cayleyPoly f).activeMonomials (cayleyLiftVec f x) = cayleyBiUnionFinset A := by
    ext z; rw [mem_activeMonomials_cayleyPoly_cayleyLiftVec_iff, mem_cayleyBiUnionFinset]
  rw [dualCellPolytope_eq, hact_eq, mem_intrinsicInterior_convexHull_finset_iff]
  obtain ⟨hlam_sum, hlam_vec⟩ := mkCayleyWeight_sum_and_vec A hsum hmarg_sum
  refine ⟨mkCayleyWeight w marg, fun z hz ↦ ?_, hlam_sum, ?_⟩
  · obtain ⟨i, b, hb, rfl⟩ := mem_cayleyBiUnionFinset.mp hz
    rw [mkCayleyWeight_cayleyPoint]; exact mul_pos (hw i) (hmarg_pos i hb)
  · rw [hlam_vec]; congr 2
    calc
      ∑ i : Fin m, w i • ∑ b ∈ A i, marg i b • b
          = ∑ i : Fin m, w i • ∑ a ∈ T, Q a • a i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hmarg_vec i]
      _ = ∑ a ∈ T, Q a • L a := by
            simp only [L, Finset.smul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun i _ ↦ smul_comm (w i) (Q a) (a i)
      _ = u := hQ_moment

/-- **Cayley Slope-Cell Intersection Theorem**: if `cayleyVec (w, u)` lies in the relative
interior of `(cayleyPoly f).dualCellPolytope (cayleyLiftVec f x)` with $w_i > 0$, then the normal
cell of `weightedProd f w` of slope $u$ equals the common intersection cell
$\bigcap_{i=1}^m \xi(f_i, \mathcal{A}(f_i, x))$. -/
theorem normalCellOfSlope_weightedProd_eq_intersectionCell_of_cayleyVec {m n : ℕ}
    {f : Fin m → TropicalPolynomial n} {w : Fin m → ℝ}
    (hf : ∀ i, (f i).support.Nonempty) (hw : ∀ i, 0 < w i) {x u : Fin n → ℝ}
    (hcay : cayleyVec (w, u) ∈
      intrinsicInterior ℝ ((cayleyPoly f).dualCellPolytope (cayleyLiftVec f x))) :
    (weightedProd f w).normalCellOfSlope u =
      intersectionCell f (fun i ↦ (f i).activeMonomials x) := by
  have hu := mem_intrinsicInterior_dualCellPolytope_weightedProd_of_cayleyVec hw hcay
  rw [(weightedProd f w).normalCellOfSlope_eq_closedCell_of_mem_intrinsicInterior_dualCellPolytope
    (support_weightedProd_nonempty hf) hu, closedCell_activeMonomials_weightedProd hf hw x]

end CayleyTrick

/-! ### 5. Spatial Homogeneous Cayley Trick Witness -/

section SpatialWitness

/-- Concrete homogeneous tropical polynomial pair on $\mathbb{R}^3$: a linear tropical plane with
all three unit basis exponents and a two-term linear tropical binomial. -/
noncomputable def spatialCayleyPair : Fin 2 → TropicalPolynomial 3 :=
  ![{ support := by classical exact Finset.univ.image (fun j : Fin 3 ↦ Pi.single j (1 : ℝ))
      coeff := fun _ ↦ 0 },
    { support := by
        classical exact Finset.univ.image (fun k : Fin 2 ↦ Pi.single (Fin.castAdd 1 k) (1 : ℝ))
      coeff := fun _ ↦ 0 }]

/-- Concrete non-vacuous sanity witness on $\mathbb{R}^3$ for homogeneous weighted products,
hypersurface union, and the relative-interior Cayley section equivalence. -/
theorem exists_cayleySection_intrinsicInterior_fin_three :
    ∃ (f : Fin 2 → TropicalPolynomial 3) (w : Fin 2 → ℝ) (u : Fin 3 → ℝ),
      (∀ i, (f i).support.Nonempty) ∧ (∀ i, (f i).IsHomogeneous 1) ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (0 : Fin 3 → ℝ) ∈ (weightedProd f w).hypersurface ∧
      cayleyVec (w, u) ∈
        intrinsicInterior ℝ ((cayleyPoly f).dualCellPolytope (cayleyLiftVec f 0)) ∧
      u ∈ intrinsicInterior ℝ ((weightedProd f w).dualCellPolytope 0) := by
  classical
  let f := spatialCayleyPair
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hf_ne : ∀ i, (f i).support.Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨Pi.single 0 1, by simp [f, spatialCayleyPair]⟩
    · exact ⟨Pi.single (Fin.castAdd 1 0) 1, by simp [f, spatialCayleyPair]⟩
  have hf_hom : ∀ i, (f i).IsHomogeneous 1 := fun i ↦ by
    rw [isHomogeneous_iff]; fin_cases i
    · intro a ha
      obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Pi.single j 1 = a := by simpa [f, spatialCayleyPair] using ha
      simp
    · intro a ha
      obtain rfl | rfl : Pi.single 0 1 = a ∨ Pi.single 1 1 = a := by
        simpa [f, spatialCayleyPair] using ha
      all_goals simp
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i, w i = 1 := by simp [Fin.sum_univ_two, w]; norm_num
  have hhyp0 : (0 : Fin 3 → ℝ) ∈ (f 0).hypersurface := by
    rw [mem_hypersurface_iff_exists_ne]
    refine ⟨Pi.single 0 1, ?_, Pi.single 1 1, ?_, fun h ↦ by have := congrFun h 0; simp at this⟩ <;>
      { rw [mem_activeMonomials]
        exact ⟨by simp [f, spatialCayleyPair], fun _ _ ↦ by simp [f, spatialCayleyPair]⟩ }
  have hhyp : (0 : Fin 3 → ℝ) ∈ (weightedProd f w).hypersurface := by
    rw [hypersurface_weightedProd hf_ne hw_pos, Set.mem_iUnion]; exact ⟨0, hhyp0⟩
  obtain ⟨v₀, hv₀⟩ := (weightedProd f w).activeMonomials_nonempty
    (support_weightedProd_nonempty hf_ne) 0
  obtain ⟨u, hu⟩ := Set.Nonempty.intrinsicInterior
    ((weightedProd f w).convex_dualCellPolytope 0) ⟨v₀, subset_convexHull ℝ _ hv₀⟩
  exact ⟨f, w, u, hf_ne, hf_hom, hw_pos, hw_sum, hhyp,
    (cayleyVec_mem_intrinsicInterior_dualCellPolytope_iff hw_pos hw_sum).mpr hu, hu⟩

end SpatialWitness

end TropicalPolynomial
