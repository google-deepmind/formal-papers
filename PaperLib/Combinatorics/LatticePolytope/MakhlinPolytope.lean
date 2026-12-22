module

public import PaperLib.Combinatorics.LatticePolytope.SymplecticDyckPath
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Compactness.Compact

/-!
# Type-C FFLV Polytopes and Makhlin's Type-B Polytopes

Type-C Feigin–Fourier–Littelmann–Vinberg polytopes (`LatticePolytope.fflvPolytope`) and Makhlin's
type-B polytopes (`LatticePolytope.makhlinPolytope`) in `FFLVIdx n → ℝ`, with polyhedrality
(`TauCeti.IsConvexPolyhedron`), closedness, convexity, compactness, Minkowski additivity, and
positive scalar dilation equalities under standard Lean axioms.

## Main declarations

- Polytope definitions: `LatticePolytope.fflvPolytope`, `LatticePolytope.fflvPolytope_def`,
  `LatticePolytope.mem_fflvPolytope_iff`, `LatticePolytope.makhlinPolytope`,
  `LatticePolytope.makhlinPolytope_def`, `LatticePolytope.mem_makhlinPolytope_iff`.
- Polyhedral, topological, and convexity properties:
  `LatticePolytope.isConvexPolyhedron_fflvPolytope`,
  `LatticePolytope.isConvexPolyhedron_makhlinPolytope`, `LatticePolytope.isClosed_fflvPolytope`,
  `LatticePolytope.isClosed_makhlinPolytope`, `LatticePolytope.convex_fflvPolytope`,
  `LatticePolytope.convex_makhlinPolytope`, `LatticePolytope.isCompact_fflvPolytope`,
  `LatticePolytope.isCompact_makhlinPolytope`.
- Zero membership, Minkowski addition, and scaling: `LatticePolytope.zero_mem_fflvPolytope`,
  `LatticePolytope.zero_mem_makhlinPolytope`, `LatticePolytope.fflvPolytope_add_mem`,
  `LatticePolytope.makhlinPolytope_add_mem`, `LatticePolytope.smul_makhlinPolytope_subset`,
  `LatticePolytope.makhlinPolytope_smul`, `LatticePolytope.makhlinPolytope_two_mul`,
  `LatticePolytope.smul_fflvPolytope_subset`, `LatticePolytope.fflvPolytope_smul`.

## References

* Ghislain Fourier, *Makhlin polytopes are Demazure string polytopes*, arXiv:2608.23431 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace LatticePolytope

/-! ### FFLV and Makhlin Polytopes -/

section Polytopes

/-- Type-C FFLV polytope in `FFLVIdx n → ℝ` associated to `μ : Fin n → ℝ`. -/
def fflvPolytope (n : ℕ) (μ : Fin n → ℝ) : Set (FFLVIdx n → ℝ) :=
  {p | (∀ c, 0 ≤ p c) ∧ ∀ d : SymplecticDyckPath n, dyckSumC d p ≤ dyckBoundC μ d}

/-- Definitional characterization of `LatticePolytope.fflvPolytope`. -/
theorem fflvPolytope_def (n : ℕ) (μ : Fin n → ℝ) :
    fflvPolytope n μ =
      {p | (∀ c, 0 ≤ p c) ∧ ∀ d : SymplecticDyckPath n, dyckSumC d p ≤ dyckBoundC μ d} := by
  rfl

@[simp, grind =] theorem mem_fflvPolytope_iff {n : ℕ} {μ : Fin n → ℝ} {p : FFLVIdx n → ℝ} :
    p ∈ fflvPolytope n μ ↔
      (∀ c, 0 ≤ p c) ∧ ∀ d : SymplecticDyckPath n, dyckSumC d p ≤ dyckBoundC μ d := by
  rfl

/-- Type-B Makhlin polytope in `FFLVIdx n → ℝ` associated to `lam : Fin n → ℝ`. -/
def makhlinPolytope (n : ℕ) (lam : Fin n → ℝ) : Set (FFLVIdx n → ℝ) :=
  {q | (∀ c, 0 ≤ q c) ∧ ∀ d : SymplecticDyckPath n, dyckSumB d q ≤ dyckBoundB lam d}

/-- Definitional characterization of `LatticePolytope.makhlinPolytope`. -/
theorem makhlinPolytope_def (n : ℕ) (lam : Fin n → ℝ) :
    makhlinPolytope n lam =
      {q | (∀ c, 0 ≤ q c) ∧ ∀ d : SymplecticDyckPath n, dyckSumB d q ≤ dyckBoundB lam d} := by
  rfl

@[simp, grind =] theorem mem_makhlinPolytope_iff {n : ℕ} {lam : Fin n → ℝ} {q : FFLVIdx n → ℝ} :
    q ∈ makhlinPolytope n lam ↔
      (∀ c, 0 ≤ q c) ∧ ∀ d : SymplecticDyckPath n, dyckSumB d q ≤ dyckBoundB lam d := by
  rfl

private lemma list_sum_clm_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (l : List (E →L[ℝ] ℝ)) (x : E) : l.sum x = (l.map fun f ↦ f x).sum := by
  induction l with
  | nil => simp
  | cons f fs ih => simp [ih]

private noncomputable def coordNonnegAff (n : ℕ) (c : FFLVIdx n) : (FFLVIdx n → ℝ) →ᴬ[ℝ] ℝ :=
  (-ContinuousLinearMap.proj (R := ℝ) (ι := FFLVIdx n) (φ := fun _ ↦ ℝ) c).toContinuousAffineMap

private noncomputable def dyckSumCAff (n : ℕ) (d : SymplecticDyckPath n) (bound : ℝ) :
    (FFLVIdx n → ℝ) →ᴬ[ℝ] ℝ :=
  ((d.cells.map fun c ↦
      ContinuousLinearMap.proj (R := ℝ) (ι := FFLVIdx n)
        (φ := fun _ ↦ ℝ) c).sum).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (FFLVIdx n → ℝ) bound

private noncomputable def dyckSumBAff (n : ℕ) (d : SymplecticDyckPath n) (bound : ℝ) :
    (FFLVIdx n → ℝ) →ᴬ[ℝ] ℝ :=
  ((d.cells.map fun c ↦
      dyckWeightB c • ContinuousLinearMap.proj (R := ℝ) (ι := FFLVIdx n)
        (φ := fun _ ↦ ℝ) c).sum).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (FFLVIdx n → ℝ) bound

/-- Every FFLV polytope `fflvPolytope n μ` is a convex polyhedron. -/
theorem isConvexPolyhedron_fflvPolytope (n : ℕ) (μ : Fin n → ℝ) :
    TauCeti.IsConvexPolyhedron (fflvPolytope n μ) := by
  have : Finite (SymplecticDyckPath n) := SymplecticDyckPath.finite n
  have h1 : TauCeti.IsConvexPolyhedron {p : FFLVIdx n → ℝ | ∀ c, 0 ≤ p c} := by
    convert TauCeti.isConvexPolyhedron_setOf_forall (coordNonnegAff n) using 1
    ext p
    simp [coordNonnegAff]
  have h2 : TauCeti.IsConvexPolyhedron
      {p : FFLVIdx n → ℝ | ∀ d : SymplecticDyckPath n, dyckSumC d p ≤ dyckBoundC μ d} := by
    convert TauCeti.isConvexPolyhedron_setOf_forall (fun d ↦ dyckSumCAff n d (dyckBoundC μ d))
      using 1
    ext p
    simp only [Set.mem_ofPred_eq, dyckSumCAff, ContinuousAffineMap.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
      Function.const_apply, sub_nonpos, list_sum_clm_apply, List.map_map, Function.comp_def,
      ContinuousLinearMap.proj_apply, dyckSumC_def]
  convert h1.inter h2 using 1
  ext p
  simp [mem_fflvPolytope_iff]

/-- Every Makhlin polytope `makhlinPolytope n lam` is a convex polyhedron. -/
theorem isConvexPolyhedron_makhlinPolytope (n : ℕ) (lam : Fin n → ℝ) :
    TauCeti.IsConvexPolyhedron (makhlinPolytope n lam) := by
  have : Finite (SymplecticDyckPath n) := SymplecticDyckPath.finite n
  have h1 : TauCeti.IsConvexPolyhedron {q : FFLVIdx n → ℝ | ∀ c, 0 ≤ q c} := by
    convert TauCeti.isConvexPolyhedron_setOf_forall (coordNonnegAff n) using 1
    ext q
    simp [coordNonnegAff]
  have h2 : TauCeti.IsConvexPolyhedron
      {q : FFLVIdx n → ℝ | ∀ d : SymplecticDyckPath n, dyckSumB d q ≤ dyckBoundB lam d} := by
    convert TauCeti.isConvexPolyhedron_setOf_forall (fun d ↦ dyckSumBAff n d (dyckBoundB lam d))
      using 1
    ext q
    simp only [Set.mem_ofPred_eq, dyckSumBAff, ContinuousAffineMap.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
      Function.const_apply, sub_nonpos, list_sum_clm_apply, List.map_map, Function.comp_def,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dyckSumB_def]
  convert h1.inter h2 using 1
  ext q
  simp [mem_makhlinPolytope_iff]

/-- Every FFLV polytope is closed. -/
theorem isClosed_fflvPolytope (n : ℕ) (μ : Fin n → ℝ) : IsClosed (fflvPolytope n μ) :=
  (isConvexPolyhedron_fflvPolytope n μ).isClosed

/-- Every Makhlin polytope is closed. -/
theorem isClosed_makhlinPolytope (n : ℕ) (lam : Fin n → ℝ) : IsClosed (makhlinPolytope n lam) :=
  (isConvexPolyhedron_makhlinPolytope n lam).isClosed

/-- Every FFLV polytope is convex over `ℝ`. -/
theorem convex_fflvPolytope (n : ℕ) (μ : Fin n → ℝ) : Convex ℝ (fflvPolytope n μ) :=
  (isConvexPolyhedron_fflvPolytope n μ).convex

/-- Every Makhlin polytope is convex over `ℝ`. -/
theorem convex_makhlinPolytope (n : ℕ) (lam : Fin n → ℝ) : Convex ℝ (makhlinPolytope n lam) :=
  (isConvexPolyhedron_makhlinPolytope n lam).convex

/-- Every FFLV polytope is compact. -/
theorem isCompact_fflvPolytope (n : ℕ) (μ : Fin n → ℝ) : IsCompact (fflvPolytope n μ) := by
  let B : ℝ := ∑ k : Fin n, |μ k|
  have hsub : fflvPolytope n μ ⊆ Set.pi Set.univ (fun _ : FFLVIdx n ↦ Set.Icc (0 : ℝ) B) := by
    intro p hp c _
    rw [mem_fflvPolytope_iff] at hp
    refine ⟨hp.1 c, ?_⟩
    obtain ⟨d, hcd⟩ := exists_dyckPath_mem c
    have hc_le : p c ≤ dyckSumC d p := by
      rw [dyckSumC_def]
      exact mem_le_list_sum_map hp.1 hcd
    exact hc_le.trans ((hp.2 d).trans (dyckBoundC_le_sum_abs μ d))
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_fflvPolytope n μ) hsub

/-- Every Makhlin polytope is compact. -/
theorem isCompact_makhlinPolytope (n : ℕ) (lam : Fin n → ℝ) :
    IsCompact (makhlinPolytope n lam) := by
  let B : ℝ := 2 * ∑ k : Fin n, |lam k|
  have hsub : makhlinPolytope n lam ⊆ Set.pi Set.univ (fun _ : FFLVIdx n ↦ Set.Icc (0 : ℝ) B) := by
    intro q hq c _
    rw [mem_makhlinPolytope_iff] at hq
    refine ⟨hq.1 c, ?_⟩
    obtain ⟨d, hcd⟩ := exists_dyckPath_mem c
    have hterm : (1 / 2 : ℝ) * q c ≤ dyckWeightB c * q c :=
      mul_le_mul_of_nonneg_right (half_le_dyckWeightB c) (hq.1 c)
    have hc_le : dyckWeightB c * q c ≤ dyckSumB d q := by
      rw [dyckSumB_def]
      exact mem_le_list_sum_map (fun x ↦ mul_nonneg (dyckWeightB_nonneg x) (hq.1 x)) hcd
    have hbd : (1 / 2 : ℝ) * q c ≤ ∑ k : Fin n, |lam k| :=
      hterm.trans (hc_le.trans ((hq.2 d).trans (dyckBoundB_le_sum_abs lam d)))
    linarith
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_makhlinPolytope n lam) hsub

/-- Zero belongs to `fflvPolytope n μ` whenever `∀ i, 0 ≤ μ i`. -/
theorem zero_mem_fflvPolytope {n : ℕ} {μ : Fin n → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    (0 : FFLVIdx n → ℝ) ∈ fflvPolytope n μ := by
  refine ⟨fun _ ↦ le_rfl, fun d ↦ ?_⟩
  rw [dyckSumC_zero]
  exact dyckBoundC_nonneg hμ d

/-- Zero belongs to `makhlinPolytope n lam` whenever `∀ i, 0 ≤ lam i`. -/
theorem zero_mem_makhlinPolytope {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (0 : FFLVIdx n → ℝ) ∈ makhlinPolytope n lam := by
  refine ⟨fun _ ↦ le_rfl, fun d ↦ ?_⟩
  rw [dyckSumB_zero]
  exact dyckBoundB_nonneg hlam d

/-- Minkowski additivity of FFLV polytopes. -/
theorem fflvPolytope_add_mem {n : ℕ} {μ₁ μ₂ : Fin n → ℝ} {p₁ p₂ : FFLVIdx n → ℝ}
    (h₁ : p₁ ∈ fflvPolytope n μ₁) (h₂ : p₂ ∈ fflvPolytope n μ₂) :
    p₁ + p₂ ∈ fflvPolytope n (μ₁ + μ₂) := by
  rw [mem_fflvPolytope_iff] at h₁ h₂ ⊢
  refine ⟨fun c ↦ add_nonneg (h₁.1 c) (h₂.1 c), fun d ↦ ?_⟩
  rw [dyckSumC_add, dyckBoundC_add]
  exact add_le_add (h₁.2 d) (h₂.2 d)

/-- Minkowski additivity of Makhlin polytopes. -/
theorem makhlinPolytope_add_mem {n : ℕ} {lam₁ lam₂ : Fin n → ℝ} {q₁ q₂ : FFLVIdx n → ℝ}
    (h₁ : q₁ ∈ makhlinPolytope n lam₁) (h₂ : q₂ ∈ makhlinPolytope n lam₂) :
    q₁ + q₂ ∈ makhlinPolytope n (lam₁ + lam₂) := by
  rw [mem_makhlinPolytope_iff] at h₁ h₂ ⊢
  refine ⟨fun c ↦ add_nonneg (h₁.1 c) (h₂.1 c), fun d ↦ ?_⟩
  rw [dyckSumB_add, dyckBoundB_add]
  exact add_le_add (h₁.2 d) (h₂.2 d)

/-- Nonnegative scalar dilation inclusion for Makhlin polytopes. -/
theorem smul_makhlinPolytope_subset {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (lam : Fin n → ℝ) :
    t • makhlinPolytope n lam ⊆ makhlinPolytope n (t • lam) := by
  rintro _ ⟨q, hq, rfl⟩
  rw [mem_makhlinPolytope_iff] at hq ⊢
  refine ⟨fun c ↦ mul_nonneg ht (hq.1 c), fun d ↦ ?_⟩
  rw [dyckSumB_smul, dyckBoundB_smul]
  exact mul_le_mul_of_nonneg_left (hq.2 d) ht

/-- Positive scalar dilation equality for Makhlin polytopes. -/
theorem makhlinPolytope_smul {n : ℕ} {t : ℝ} (ht : 0 < t) (lam : Fin n → ℝ) :
    makhlinPolytope n (t • lam) = t • makhlinPolytope n lam := by
  refine Set.Subset.antisymm ?_ (smul_makhlinPolytope_subset ht.le lam)
  intro q hq
  refine ⟨t⁻¹ • q, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
  rw [mem_makhlinPolytope_iff] at hq ⊢
  refine ⟨fun c ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hq.1 c), fun d ↦ ?_⟩
  rw [dyckSumB_smul]
  calc
    t⁻¹ * dyckSumB d q ≤ t⁻¹ * dyckBoundB (t • lam) d :=
      mul_le_mul_of_nonneg_left (hq.2 d) (inv_nonneg.mpr ht.le)
    _ = dyckBoundB lam d := by
      rw [dyckBoundB_smul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-- Factor-of-two dilation equality for Makhlin polytopes. -/
theorem makhlinPolytope_two_mul (n : ℕ) (lam : Fin n → ℝ) :
    makhlinPolytope n (fun i ↦ 2 * lam i) = (2 : ℝ) • makhlinPolytope n lam :=
  makhlinPolytope_smul (by norm_num) lam

/-- Nonnegative scalar dilation inclusion for FFLV polytopes. -/
theorem smul_fflvPolytope_subset {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (μ : Fin n → ℝ) :
    t • fflvPolytope n μ ⊆ fflvPolytope n (t • μ) := by
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_fflvPolytope_iff] at hp ⊢
  refine ⟨fun c ↦ mul_nonneg ht (hp.1 c), fun d ↦ ?_⟩
  rw [dyckSumC_smul, dyckBoundC_smul]
  exact mul_le_mul_of_nonneg_left (hp.2 d) ht

/-- Positive scalar dilation equality for FFLV polytopes. -/
theorem fflvPolytope_smul {n : ℕ} {t : ℝ} (ht : 0 < t) (μ : Fin n → ℝ) :
    fflvPolytope n (t • μ) = t • fflvPolytope n μ := by
  refine Set.Subset.antisymm ?_ (smul_fflvPolytope_subset ht.le μ)
  intro p hp
  refine ⟨t⁻¹ • p, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
  rw [mem_fflvPolytope_iff] at hp ⊢
  refine ⟨fun c ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hp.1 c), fun d ↦ ?_⟩
  rw [dyckSumC_smul]
  calc
    t⁻¹ * dyckSumC d p ≤ t⁻¹ * dyckBoundC (t • μ) d :=
      mul_le_mul_of_nonneg_left (hp.2 d) (inv_nonneg.mpr ht.le)
    _ = dyckBoundC μ d := by
      rw [dyckBoundC_smul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

end Polytopes

end LatticePolytope
