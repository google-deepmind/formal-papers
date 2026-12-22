module

public import PaperLib.Analysis.CStarAlgebra.SeqInductiveLimit
public import PaperLib.Analysis.CStarAlgebra.UnitaryComponent
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Ringrose's $C^*$-Algebra Exponential Length and Unitary Commutator Closure

Develops Ringrose's exponential length $\mathrm{cel}(u)$ on the connected component of the identity
$\mathcal{U}_0(A)$ of the unitary group $\mathcal{U}(A)$ of a unital complex $C^*$-algebra $A$,
proves its coincidence with the infimum of arc lengths of rectifiable unitary paths from $1$ to $u$
(Ringrose 1983, Theorem 2.6), establishes the sequential inductive-limit formula for
$\mathrm{cel}$, defines the norm-closed unitary commutator subgroup
$CU(A) = \overline{[\mathcal{U}(A), \mathcal{U}(A)]}$, and provides sharp concrete witnesses on
$\mathbb{C}$.

## Main declarations

- **Connected vs path component**:
  `CStarAlgebra.connectedComponent_one_unitary_eq_pathComponentOne`.
- **Unitary path length**: `CStarAlgebra.unitaryPathLength`, `CStarAlgebra.unitaryPathLength_def`,
  `CStarAlgebra.unitaryPathLength_const`, `CStarAlgebra.unitaryPathLength_symm`,
  `CStarAlgebra.unitaryPathLength_trans`, `CStarAlgebra.unitaryPathLength_mul_left`,
  `CStarAlgebra.unitaryPathLength_mul_right`, `CStarAlgebra.unitaryPathLength_conj`,
  `CStarAlgebra.unitaryPathLength_map_le`, `CStarAlgebra.unitaryPathLength_expUnitaryPathToOne_le`,
  `CStarAlgebra.unitaryPathLength_shortPath_le`.
- **Exponential length**: `CStarAlgebra.eExpLength`, `CStarAlgebra.eExpLength_def`,
  `CStarAlgebra.eExpLength_lt_top_iff`, `CStarAlgebra.eExpLength_eq_top_iff`,
  `CStarAlgebra.expLength`, `CStarAlgebra.expLength_def`, `CStarAlgebra.ofReal_expLength`,
  `CStarAlgebra.expLength_nonneg`, `CStarAlgebra.expLength_le_sum`,
  `CStarAlgebra.le_expLength_iff`, `CStarAlgebra.expLength_eq_sInf`, `CStarAlgebra.expLength_one`,
  `CStarAlgebra.expLength_expUnitary_le`, `CStarAlgebra.expLength_mul_le`,
  `CStarAlgebra.expLength_inv`, `CStarAlgebra.conj_mem_pathComponentOne`,
  `CStarAlgebra.expLength_map_le`, `CStarAlgebra.expLength_conj`,
  `CStarAlgebra.mem_pathComponentOne_of_norm_sub_one_lt_two`,
  `CStarAlgebra.expLength_le_arccos_of_norm_sub_one_lt_two`,
  `CStarAlgebra.expLength_le_pi_div_two_mul_norm_sub_one`,
  `CStarAlgebra.abs_expLength_sub_le_arccos`, `CStarAlgebra.abs_expLength_sub_le`,
  `CStarAlgebra.expLength_sub_le_of_norm_sub_lt_two`.
- **Ringrose's theorem**: `CStarAlgebra.eExpLength_eq_iInf_unitaryPathLength`,
  `CStarAlgebra.expLength_le_unitaryPathLength`, `CStarAlgebra.exists_path_unitaryPathLength_lt`,
  `CStarAlgebra.expLength_eq_sInf_pathLength`.
- **Sequential inductive limits**: `CStarAlgebra.expLength_seqInductiveLimit_embed`,
  `CStarAlgebra.le_expLength_seqInductiveLimit_embed`.
- **Unitary commutator closure**: `CStarAlgebra.unitaryCommutatorClosure`,
  `CStarAlgebra.unitaryCommutatorClosure_def`, `CStarAlgebra.isClosed_unitaryCommutatorClosure`,
  `CStarAlgebra.commutator_subset_unitaryCommutatorClosure`,
  `CStarAlgebra.commutatorElement_mem_unitaryCommutatorClosure`,
  `CStarAlgebra.one_mem_unitaryCommutatorClosure`,
  `CStarAlgebra.mul_mem_unitaryCommutatorClosure`,
  `CStarAlgebra.inv_mem_unitaryCommutatorClosure`,
  `CStarAlgebra.map_mem_unitaryCommutatorClosure`.
- **Concrete witnesses**: `CStarAlgebra.expLength_complex_expUnitary`,
  `CStarAlgebra.expLength_neg_one_complex`, `CStarAlgebra.unitaryCommutatorClosure_complex`.

## References

* Qingfei Pan, Kun Wang, *About the bound of the C* exponential length*, arXiv:1212.6809 (2012)
  (source licensed under CC-PDDC).
-/

public section
noncomputable section

open scoped ENNReal NNReal Topology unitInterval

namespace CStarAlgebra

universe u

/-! ### Section 1: Connected Component and Path Component of the Unitary Group -/

section ConnectedComponent

/-- In any unital complex $C^*$-algebra `A`, the connected component of `1` in `unitary A`
coincides with the identity path-component subgroup `Subgroup.pathComponentOne (unitary A)`. -/
theorem connectedComponent_one_unitary_eq_pathComponentOne (A : Type*) [CStarAlgebra A] :
    connectedComponent (1 : unitary A) =
      (Subgroup.pathComponentOne (unitary A) : Set (unitary A)) :=
  (pathComponent_eq_connectedComponent (1 : unitary A)).symm

end ConnectedComponent

/-! ### Section 2: Variation Length of Unitary Paths -/

section UnitaryPathLength

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- The arc length (total variation in the ambient $C^*$-algebra norm) of a continuous curve
`γ : C(unitInterval, unitary A)` in the unitary group of `A`. -/
def unitaryPathLength (γ : C(unitInterval, unitary A)) : ℝ≥0∞ :=
  eVariationOn (fun t : ℝ ↦ (γ (Set.projIcc 0 1 zero_le_one t) : A)) (Set.Icc 0 1)

/-- Definitional unfolding of `CStarAlgebra.unitaryPathLength`. -/
lemma unitaryPathLength_def (γ : C(unitInterval, unitary A)) :
    unitaryPathLength γ =
      eVariationOn (fun t : ℝ ↦ (γ (Set.projIcc 0 1 zero_le_one t) : A)) (Set.Icc 0 1) := by
  rfl

/-- A constant unitary path has length `0`. -/
@[simp]
lemma unitaryPathLength_const (u : unitary A) :
    unitaryPathLength (ContinuousMap.const unitInterval u) = 0 :=
  eVariationOn.constant_on fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ hx.symm.trans hy

/-- Reversing a unitary path preserves its arc length. -/
@[simp]
theorem unitaryPathLength_symm {u v : unitary A} (γ : Path u v) :
    unitaryPathLength γ.symm.toContinuousMap = unitaryPathLength γ.toContinuousMap := by
  let f : ℝ → A := fun t ↦ (γ.toContinuousMap (Set.projIcc 0 1 zero_le_one t) : A)
  let φ : ℝ → ℝ := fun t ↦ 1 - t
  have hanti : AntitoneOn φ (Set.Icc 0 1) := fun _ _ _ _ h ↦ sub_le_sub_left h 1
  have himg : φ '' Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc, φ]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx0, hx1⟩
      exact ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩
  have heq : Set.EqOn
      (fun t : ℝ ↦ (γ.symm.toContinuousMap (Set.projIcc 0 1 zero_le_one t) : A))
      (f ∘ φ) (Set.Icc 0 1) := by
    intro t ht
    simp only [f, φ, Function.comp_apply, Path.coe_toContinuousMap, Path.symm_apply]
    congr 2
    ext
    simp [Set.projIcc_of_mem zero_le_one ht,
      Set.projIcc_of_mem zero_le_one ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩]
  rw [unitaryPathLength_def, unitaryPathLength_def, eVariationOn.eq_of_eqOn heq,
    eVariationOn.comp_eq_of_antitoneOn f φ hanti, himg]

/-- Concatenating two unitary paths adds their arc lengths. -/
@[simp]
theorem unitaryPathLength_trans {u v w : unitary A} (γ₁ : Path u v) (γ₂ : Path v w) :
    unitaryPathLength (γ₁.trans γ₂).toContinuousMap =
      unitaryPathLength γ₁.toContinuousMap + unitaryPathLength γ₂.toContinuousMap := by
  let g : ℝ → A := fun t ↦ ((γ₁.trans γ₂) (Set.projIcc 0 1 zero_le_one t) : A)
  let f₁ : ℝ → A := fun t ↦ (γ₁ (Set.projIcc 0 1 zero_le_one t) : A)
  let f₂ : ℝ → A := fun t ↦ (γ₂ (Set.projIcc 0 1 zero_le_one t) : A)
  have hsplit : eVariationOn g (Set.Icc 0 1) =
      eVariationOn g (Set.Icc 0 (1 / 2)) + eVariationOn g (Set.Icc (1 / 2) 1) := by
    have h := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (by norm_num) (by norm_num) (Set.mem_univ _)
    simpa only [Set.univ_inter] using h.symm
  have hleft : eVariationOn g (Set.Icc 0 (1 / 2)) = eVariationOn f₁ (Set.Icc 0 1) := by
    let φ₁ : ℝ → ℝ := fun t ↦ 2 * t
    have hmono : MonotoneOn φ₁ (Set.Icc 0 (1 / 2)) :=
      fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h (by norm_num)
    have himg : φ₁ '' Set.Icc (0 : ℝ) (1 / 2) = Set.Icc 0 1 := by
      ext x
      simp only [Set.mem_image, Set.mem_Icc, φ₁]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; constructor <;> linarith
      · rintro ⟨hx0, hx1⟩; exact ⟨x / 2, ⟨by linarith, by linarith⟩, by ring⟩
    have heq : Set.EqOn g (f₁ ∘ φ₁) (Set.Icc 0 (1 / 2)) := by
      intro t ht
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      have h2t : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [g, f₁, φ₁, Function.comp_apply, Path.trans_apply]
      have hle : (Set.projIcc 0 1 zero_le_one t : ℝ) ≤ 1 / 2 := by
        simpa [Set.projIcc_of_mem zero_le_one ht01] using ht.2
      split_ifs with h
      · congr 2
        ext
        simp [Set.projIcc_of_mem zero_le_one ht01, Set.projIcc_of_mem zero_le_one h2t]
      · exact False.elim (h hle)
    rw [eVariationOn.eq_of_eqOn heq, eVariationOn.comp_eq_of_monotoneOn f₁ φ₁ hmono, himg]
  have hright : eVariationOn g (Set.Icc (1 / 2) 1) = eVariationOn f₂ (Set.Icc 0 1) := by
    let φ₂ : ℝ → ℝ := fun t ↦ 2 * t - 1
    have hmono : MonotoneOn φ₂ (Set.Icc (1 / 2) 1) :=
      fun _ _ _ _ h ↦ sub_le_sub_right (mul_le_mul_of_nonneg_left h (by norm_num)) 1
    have himg : φ₂ '' Set.Icc (1 / 2 : ℝ) 1 = Set.Icc 0 1 := by
      ext x
      simp only [Set.mem_image, Set.mem_Icc, φ₂]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; constructor <;> linarith
      · rintro ⟨hx0, hx1⟩; exact ⟨(x + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩
    have heq : Set.EqOn g (f₂ ∘ φ₂) (Set.Icc (1 / 2) 1) := by
      intro t ht
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) ht.1, ht.2⟩
      have h2t : 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hproj : Set.projIcc 0 1 zero_le_one t = ⟨t, ht01⟩ := by
        ext
        simp [Set.projIcc_of_mem zero_le_one ht01]
      have hproj2 : Set.projIcc 0 1 zero_le_one (2 * t - 1) = ⟨2 * t - 1, h2t⟩ := by
        ext
        simp [Set.projIcc_of_mem zero_le_one h2t]
      dsimp only [g, f₂, φ₂, Function.comp_apply]
      rw [hproj, hproj2, Path.trans_apply]
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · split_ifs with h
        · have h1 : (⟨2 * ((⟨1 / 2, ht01⟩ : unitInterval) : ℝ),
              by dsimp; norm_num⟩ : unitInterval) = 1 := by
            ext; norm_num
          have h0 : (⟨2 * (1 / 2 : ℝ) - 1, h2t⟩ : unitInterval) = 0 := by
            ext; norm_num
          rw [h1, h0, γ₁.target, γ₂.source]
        · exact False.elim (h (by dsimp; norm_num))
      · split_ifs with h
        · exact False.elim (not_lt.mpr h hlt)
        · rfl
    rw [eVariationOn.eq_of_eqOn heq, eVariationOn.comp_eq_of_monotoneOn f₂ φ₂ hmono, himg]
  rw [unitaryPathLength_def, unitaryPathLength_def, unitaryPathLength_def]
  exact hsplit.trans (congrArg₂ (· + ·) hleft hright)

private lemma edist_mul_left_unitary (w : unitary A) (x y : A) :
    edist ((w : A) * x) ((w : A) * y) = edist x y := by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← mul_sub,
    CStarRing.norm_coe_unitary_mul]

private lemma edist_mul_right_unitary (w : unitary A) (x y : A) :
    edist (x * (w : A)) (y * (w : A)) = edist x y := by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← sub_mul,
    CStarRing.norm_mul_coe_unitary]

/-- Left multiplication by a fixed unitary preserves arc length. -/
@[simp]
theorem unitaryPathLength_mul_left (w : unitary A) (γ : C(unitInterval, unitary A)) :
    unitaryPathLength (ContinuousMap.const unitInterval w * γ) = unitaryPathLength γ := by
  simp only [unitaryPathLength_def, eVariationOn, mul_apply,
    ContinuousMap.const_apply, Submonoid.coe_mul, edist_mul_left_unitary]

/-- Right multiplication by a fixed unitary preserves arc length. -/
@[simp]
theorem unitaryPathLength_mul_right (γ : C(unitInterval, unitary A)) (w : unitary A) :
    unitaryPathLength (γ * ContinuousMap.const unitInterval w) = unitaryPathLength γ := by
  simp only [unitaryPathLength_def, eVariationOn, mul_apply,
    ContinuousMap.const_apply, Submonoid.coe_mul, edist_mul_right_unitary]

/-- Conjugation by a fixed unitary preserves arc length. -/
theorem unitaryPathLength_conj (w : unitary A) (γ : C(unitInterval, unitary A)) :
    unitaryPathLength (ContinuousMap.const unitInterval w * γ *
        ContinuousMap.const unitInterval (star w)) = unitaryPathLength γ := by
  rw [unitaryPathLength_mul_right, unitaryPathLength_mul_left]

/-- Unital $*$-homomorphisms between $C^*$-algebras do not increase unitary path length. -/
theorem unitaryPathLength_map_le (φ : A →⋆ₐ[ℂ] B) (γ : C(unitInterval, unitary A)) :
    unitaryPathLength
        ((⟨Unitary.mapStarAlgHom φ, Unitary.continuous_mapStarAlgHom φ⟩ :
          C(unitary A, unitary B)).comp γ) ≤ unitaryPathLength γ := by
  have hlip : LipschitzOnWith 1 (φ : A → B) Set.univ := by
    refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom (x - y)
  have h := hlip.comp_eVariationOn_le (g := fun t : ℝ ↦ (γ (Set.projIcc 0 1 zero_le_one t) : A))
    (s := Set.Icc 0 1) (Set.mapsTo_univ _ _)
  simpa [unitaryPathLength_def, Function.comp_def] using h

/-- The one-parameter exponential path `t ↦ exp(i t h)` has arc length at most `‖h‖`. -/
theorem unitaryPathLength_expUnitaryPathToOne_le (h : selfAdjoint A) :
    unitaryPathLength (selfAdjoint.expUnitaryPathToOne h).toContinuousMap ≤
      ENNReal.ofReal ‖(h : A)‖ := by
  let x : A := Complex.I • (h : A)
  let f : ℝ → A := fun t ↦ NormedSpace.exp (t • x)
  have heq : Set.EqOn
      (fun t : ℝ ↦
        ((selfAdjoint.expUnitaryPathToOne h).toContinuousMap
          (Set.projIcc 0 1 zero_le_one t) : A))
      f (Set.Icc 0 1) := by
    intro t ht
    simp only [f, x, Path.coe_toContinuousMap, selfAdjoint.expUnitaryPathToOne_apply,
      selfAdjoint.expUnitary_coe, Set.projIcc_of_mem zero_le_one ht, selfAdjoint.val_smul]
    congr 1
    exact smul_comm Complex.I t (h : A)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f t * x) (Set.Icc 0 1) t :=
    fun t _ ↦ (hasDerivAt_exp_smul_const (𝕂 := ℝ) x t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t * x‖ ≤ ‖(h : A)‖ := by
    intro t _
    have hft : f t = (selfAdjoint.expUnitary (t • h) : A) := by
      simp only [f, x, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]
      congr 1
      exact (smul_comm Complex.I t (h : A)).symm
    rw [hft, CStarRing.norm_coe_unitary_mul]
    simp [x, norm_smul]
  have hlip : LipschitzOnWith ‖(h : A)‖₊ f (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, coe_nnNorm]
    exact (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hs ht
  have hvar := hlip.comp_eVariationOn_le (g := id) (s := Set.Icc 0 1) (Set.mapsTo_id _)
  rw [unitaryPathLength_def, eVariationOn.eq_of_eqOn heq]
  simpa [eVariationOn_id_Icc, ofReal_norm, eNorm_eq_nnNorm] using hvar

/-- For unitaries `u, v` with `‖v - u‖ < 2`, Mathlib's geodesic path `Unitary.path u v huv` has
arc length at most `arccos (1 - ‖v - u‖^2 / 2)`. -/
theorem unitaryPathLength_shortPath_le {u v : unitary A} (huv : ‖(v : A) - (u : A)‖ < 2) :
    unitaryPathLength (Unitary.path u v huv).toContinuousMap ≤
      ENNReal.ofReal (Real.arccos (1 - ‖(v : A) - (u : A)‖ ^ 2 / 2)) := by
  have hpath : (Unitary.path u v huv).toContinuousMap =
      (selfAdjoint.expUnitaryPathToOne (Unitary.argSelfAdjoint (v * star u))).toContinuousMap *
        ContinuousMap.const unitInterval u := by
    ext t
    rfl
  rw [hpath, unitaryPathLength_mul_right]
  refine (unitaryPathLength_expUnitaryPathToOne_le _).trans ?_
  have hvu : ‖((v * star u : unitary A) : A) - 1‖ < 2 := by
    rwa [← Unitary.norm_sub_eq v u]
  rw [show ‖(Unitary.argSelfAdjoint (v * star u) : A)‖ =
      ‖Unitary.argSelfAdjoint (v * star u)‖ from rfl,
    Unitary.norm_argSelfAdjoint hvu, ← Unitary.norm_sub_eq v u]

end UnitaryPathLength

/-! ### Section 3: Ringrose's $C^*$ Exponential Length -/

section ExpLength

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Extended-real-valued exponential length of a unitary `u : unitary A`, equal to the infimum of
`∑ ‖hᵢ‖` over all finite factorizations `u = ∏ exp(i hᵢ)` with self-adjoint `hᵢ`, and `⊤` outside
the identity path component. -/
def eExpLength (u : unitary A) : ℝ≥0∞ :=
  ⨅ (l : List (selfAdjoint A)) (_ : (l.map selfAdjoint.expUnitary).prod = u),
    (l.map fun (h : selfAdjoint A) ↦ ENNReal.ofReal ‖(h : A)‖).sum

/-- Definitional unfolding of `CStarAlgebra.eExpLength`. -/
lemma eExpLength_def (u : unitary A) :
    eExpLength u =
      ⨅ (l : List (selfAdjoint A)) (_ : (l.map selfAdjoint.expUnitary).prod = u),
        (l.map fun (h : selfAdjoint A) ↦ ENNReal.ofReal ‖(h : A)‖).sum := by
  rfl

private lemma ofReal_list_norm_sum (l : List (selfAdjoint A)) :
    ENNReal.ofReal (l.map fun (h : selfAdjoint A) ↦ ‖(h : A)‖).sum =
      (l.map fun (h : selfAdjoint A) ↦ ENNReal.ofReal ‖(h : A)‖).sum := by
  induction l with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    exact ENNReal.ofReal_add (norm_nonneg _)
      (List.sum_nonneg fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact norm_nonneg _)

/-- A unitary has finite `eExpLength` if and only if it lies in the identity path component
`Subgroup.pathComponentOne (unitary A)`. -/
theorem eExpLength_lt_top_iff (u : unitary A) :
    eExpLength u < ⊤ ↔ u ∈ Subgroup.pathComponentOne (unitary A) := by
  change eExpLength u < ⊤ ↔ u ∈ pathComponent (1 : unitary A)
  rw [Unitary.mem_pathComponentOne_iff]
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have htop : eExpLength u = ⊤ := by
      rw [eExpLength_def]
      refine le_antisymm le_top (le_iInf fun l ↦ le_iInf fun hl ↦ False.elim (hno l hl))
    exact (htop ▸ hlt).false
  · rintro ⟨l, hl⟩
    refine lt_of_le_of_lt (iInf₂_le l hl) ?_
    rw [← ofReal_list_norm_sum]
    exact ENNReal.ofReal_lt_top

/-- A unitary has infinite `eExpLength` if and only if it lies outside
`Subgroup.pathComponentOne (unitary A)`. -/
theorem eExpLength_eq_top_iff (u : unitary A) :
    eExpLength u = ⊤ ↔ u ∉ Subgroup.pathComponentOne (unitary A) := by
  rw [← eExpLength_lt_top_iff, not_lt, top_le_iff]

/-- Ringrose's real-valued $C^*$ exponential length `cel(u)` on the identity path component
`Subgroup.pathComponentOne (unitary A)`. -/
def expLength (u : Subgroup.pathComponentOne (unitary A)) : ℝ :=
  (eExpLength (u : unitary A)).toReal

/-- Definitional unfolding of `CStarAlgebra.expLength`. -/
lemma expLength_def (u : Subgroup.pathComponentOne (unitary A)) :
    expLength u = (eExpLength (u : unitary A)).toReal := by
  rfl

/-- Coercion from real-valued `expLength` back to extended-real `eExpLength`. -/
@[simp]
lemma ofReal_expLength (u : Subgroup.pathComponentOne (unitary A)) :
    ENNReal.ofReal (expLength u) = eExpLength (u : unitary A) :=
  ENNReal.ofReal_toReal ((eExpLength_lt_top_iff (u : unitary A)).mpr u.property).ne

/-- Ringrose's exponential length is nonnegative. -/
lemma expLength_nonneg (u : Subgroup.pathComponentOne (unitary A)) : 0 ≤ expLength u :=
  ENNReal.toReal_nonneg

/-- Any exponential factorization `u = ∏ exp(i hⱼ)` yields an upper bound `expLength u ≤ ∑ ‖hⱼ‖`. -/
theorem expLength_le_sum {u : Subgroup.pathComponentOne (unitary A)} {l : List (selfAdjoint A)}
    (hl : (l.map selfAdjoint.expUnitary).prod = (u : unitary A)) :
    expLength u ≤ (l.map fun (h : selfAdjoint A) ↦ ‖(h : A)‖).sum := by
  have hnn : 0 ≤ (l.map fun (h : selfAdjoint A) ↦ ‖(h : A)‖).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff hnn, ofReal_expLength, ofReal_list_norm_sum]
  exact iInf₂_le l hl

/-- Universal lower-bound characterization of `expLength u` over all exponential factorizations. -/
theorem le_expLength_iff {u : Subgroup.pathComponentOne (unitary A)} {c : ℝ} :
    c ≤ expLength u ↔
      ∀ l : List (selfAdjoint A), (l.map selfAdjoint.expUnitary).prod = (u : unitary A) →
        c ≤ (l.map fun (h : selfAdjoint A) ↦ ‖(h : A)‖).sum := by
  constructor
  · intro hc l hl
    exact hc.trans (expLength_le_sum hl)
  · intro h
    rcases le_or_gt c 0 with hc | hc
    · exact hc.trans (expLength_nonneg u)
    · rw [← ENNReal.ofReal_le_ofReal_iff (expLength_nonneg u), ofReal_expLength, eExpLength_def]
      refine le_iInf₂ fun l hl ↦ ?_
      rw [← ofReal_list_norm_sum]
      exact ENNReal.ofReal_le_ofReal (h l hl)

/-- `expLength u` is the real infimum of norm sums over all exponential factorizations of `u`. -/
theorem expLength_eq_sInf (u : Subgroup.pathComponentOne (unitary A)) :
    expLength u =
      sInf {r : ℝ | ∃ l : List (selfAdjoint A),
        (l.map selfAdjoint.expUnitary).prod = (u : unitary A) ∧
          r = (l.map fun (h : selfAdjoint A) ↦ ‖(h : A)‖).sum} := by
  set S : Set ℝ := {r : ℝ | ∃ l : List (selfAdjoint A),
    (l.map selfAdjoint.expUnitary).prod = (u : unitary A) ∧
      r = (l.map fun (h : selfAdjoint A) ↦ ‖(h : A)‖).sum}
  have hne : S.Nonempty := by
    obtain ⟨l, hl⟩ := Unitary.mem_pathComponentOne_iff.mp u.property
    exact ⟨_, l, hl, rfl⟩
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨l, _, rfl⟩
    exact List.sum_nonneg fun x hx ↦ by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro _ ⟨l, hl, rfl⟩
    exact expLength_le_sum hl
  · rw [le_expLength_iff]
    intro l hl
    exact csInf_le hbdd ⟨l, hl, rfl⟩

/-- The identity unitary has exponential length `0`. -/
@[simp]
theorem expLength_one : expLength (1 : Subgroup.pathComponentOne (unitary A)) = 0 :=
  le_antisymm (by simpa using expLength_le_sum (u := 1) (l := ([] : List (selfAdjoint A))) rfl)
    (expLength_nonneg _)

/-- A single exponential unitary `exp(i h)` has exponential length at most `‖h‖`. -/
theorem expLength_expUnitary_le (h : selfAdjoint A) :
    expLength ⟨selfAdjoint.expUnitary h, selfAdjoint.joined_one_expUnitary h⟩ ≤ ‖(h : A)‖ := by
  simpa using expLength_le_sum
    (u := ⟨selfAdjoint.expUnitary h, selfAdjoint.joined_one_expUnitary h⟩) (l := [h]) (by simp)

/-- Subadditivity of `expLength` under unitary multiplication. -/
theorem expLength_mul_le (u v : Subgroup.pathComponentOne (unitary A)) :
    expLength (u * v) ≤ expLength u + expLength v := by
  suffices h : expLength (u * v) - expLength v ≤ expLength u by linarith
  rw [le_expLength_iff]
  intro l₁ hl₁
  suffices h₂ :
      expLength (u * v) - (l₁.map fun (h : selfAdjoint A) ↦ ‖(h : A)‖).sum ≤ expLength v by
    linarith
  rw [le_expLength_iff]
  intro l₂ hl₂
  have hmul : ((l₁ ++ l₂).map selfAdjoint.expUnitary).prod =
      ((u * v : Subgroup.pathComponentOne _) : unitary A) := by
    rw [List.map_append, List.prod_append, hl₁, hl₂]
    rfl
  have hle := expLength_le_sum (u := u * v) hmul
  rw [List.map_append, List.sum_append] at hle
  linarith

private lemma expUnitary_neg (h : selfAdjoint A) :
    selfAdjoint.expUnitary (-h) = (selfAdjoint.expUnitary h)⁻¹ := by
  have hcomm : Commute (h : A) ((-h : selfAdjoint A) : A) := by
    simp [Commute, SemiconjBy]
  have hmul : selfAdjoint.expUnitary h * selfAdjoint.expUnitary (-h) = 1 := by
    rw [← hcomm.expUnitary_add, add_neg_cancel, selfAdjoint.expUnitary_zero]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma list_prod_expUnitary_reverse_neg (l : List (selfAdjoint A)) :
    ((l.reverse.map fun h ↦ -h).map selfAdjoint.expUnitary).prod =
      (l.map selfAdjoint.expUnitary).prod⁻¹ := by
  induction l with
  | nil => simp
  | cons h t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ih, expUnitary_neg]

private lemma expLength_inv_le (u : Subgroup.pathComponentOne (unitary A)) :
    expLength u⁻¹ ≤ expLength u := by
  rw [le_expLength_iff]
  intro l hl
  let l' : List (selfAdjoint A) := l.reverse.map fun h ↦ -h
  have hl' : (l'.map selfAdjoint.expUnitary).prod = ((u⁻¹ : Subgroup.pathComponentOne _) :
      unitary A) := by
    rw [list_prod_expUnitary_reverse_neg, hl]
    rfl
  have hsum : (l'.map fun (h : selfAdjoint A) ↦ ‖(h : A)‖).sum =
      (l.map fun (h : selfAdjoint A) ↦ ‖(h : A)‖).sum := by
    simp only [l', List.map_map, Function.comp_def, NegMemClass.coe_neg, norm_neg]
    rw [List.map_reverse, List.sum_reverse]
  exact hsum ▸ expLength_le_sum (u := u⁻¹) hl'

/-- Taking the inverse preserves `expLength`. -/
@[simp]
theorem expLength_inv (u : Subgroup.pathComponentOne (unitary A)) :
    expLength u⁻¹ = expLength u :=
  le_antisymm (expLength_inv_le u) (by simpa using expLength_inv_le u⁻¹)

/-- Unital $*$-homomorphisms do not increase `expLength`. -/
theorem expLength_map_le (φ : A →⋆ₐ[ℂ] B) (u : Subgroup.pathComponentOne (unitary A)) :
    expLength ⟨Unitary.mapStarAlgHom φ u.val, Unitary.mapStarAlgHom_mem_pathComponentOne φ
        u.property⟩ ≤
      expLength u := by
  rw [le_expLength_iff]
  intro l hl
  let l' : List (selfAdjoint B) := l.map fun (h : selfAdjoint A) ↦ ⟨φ (h : A), h.property.map φ⟩
  have hl' : (l'.map selfAdjoint.expUnitary).prod = Unitary.mapStarAlgHom φ u.val := by
    rw [← hl, map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun h _ ↦ ?_
    exact (Unitary.mapStarAlgHom_expUnitary φ h).symm
  have hsum : (l'.map fun (h : selfAdjoint B) ↦ ‖(h : B)‖).sum ≤
      (l.map fun (h : selfAdjoint A) ↦ ‖(h : A)‖).sum := by
    simp only [l', List.map_map, Function.comp_def]
    clear hl hl' l'
    induction l with
    | nil => simp
    | cons h t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom (h : A)) ih
  exact (expLength_le_sum hl').trans hsum

private def conjStarAlgHom (w : unitary A) : A →⋆ₐ[ℂ] A where
  toFun a := (w : A) * a * star (w : A)
  map_one' := by simp [Unitary.mul_star_self_of_mem w.property]
  map_mul' a b := by
    simp only [mul_assoc]
    rw [← mul_assoc (star (w : A)), Unitary.star_mul_self_of_mem w.property, one_mul]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      Unitary.mul_star_self_of_mem w.property]
  map_star' a := by simp [mul_assoc]

private lemma mapStarAlgHom_conjStarAlgHom (w u : unitary A) :
    Unitary.mapStarAlgHom (conjStarAlgHom w) u = w * u * star w := by
  ext
  rfl

/-- Conjugating a unitary in `Subgroup.pathComponentOne (unitary A)` by any unitary stays in
`Subgroup.pathComponentOne (unitary A)`. -/
theorem conj_mem_pathComponentOne (w : unitary A) {u : unitary A}
    (hu : u ∈ Subgroup.pathComponentOne (unitary A)) :
    w * u * star w ∈ Subgroup.pathComponentOne (unitary A) := by
  rw [← mapStarAlgHom_conjStarAlgHom w u]
  exact Unitary.mapStarAlgHom_mem_pathComponentOne (conjStarAlgHom w) hu

/-- Unitary conjugation preserves `expLength`. -/
@[simp]
theorem expLength_conj (w : unitary A) (u : Subgroup.pathComponentOne (unitary A)) :
    expLength ⟨w * u.val * star w, conj_mem_pathComponentOne w u.property⟩ = expLength u := by
  apply le_antisymm
  · have h := expLength_map_le (conjStarAlgHom w) u
    simpa only [mapStarAlgHom_conjStarAlgHom] using h
  · have h := expLength_map_le (conjStarAlgHom (star w))
      ⟨w * u.val * star w, conj_mem_pathComponentOne w u.property⟩
    have hback : Unitary.mapStarAlgHom (conjStarAlgHom (star w)) (w * u.val * star w) = u.val := by
      rw [mapStarAlgHom_conjStarAlgHom]
      ext
      simp only [Submonoid.coe_mul, Unitary.coe_star, star_star, mul_assoc]
      rw [← mul_assoc (star (w : A)), Unitary.star_mul_self_of_mem w.property, one_mul, mul_one]
    simpa only [hback] using h

private lemma arccos_one_sub_sq_div_two_le_pi_div_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.arccos (1 - x ^ 2 / 2) ≤ (Real.pi / 2) * x := by
  set θ : ℝ := Real.arccos (1 - x ^ 2 / 2)
  have harg_lo : -1 ≤ 1 - x ^ 2 / 2 := by nlinarith
  have harg_hi : 1 - x ^ 2 / 2 ≤ 1 := by nlinarith
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ = 1 - x ^ 2 / 2 := Real.cos_arccos harg_lo harg_hi
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h1
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hx_eq : x = 2 * Real.sin (θ / 2) := by
    have hsq : (2 * Real.sin (θ / 2)) ^ 2 = x ^ 2 := by nlinarith
    nlinarith
  have hsin_ge : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp
    linarith
  have h2 : θ ≤ (Real.pi / 2) * (2 * Real.sin (θ / 2)) := by
    have h3 : θ ≤ Real.sin (θ / 2) * Real.pi := (div_le_iff₀ hpi).mp h1
    linarith
  rwa [← hx_eq] at h2

/-- Any unitary `u` within norm distance `< 2` of `1` lies in
`Subgroup.pathComponentOne (unitary A)`. -/
theorem mem_pathComponentOne_of_norm_sub_one_lt_two {u : unitary A}
    (hu : ‖(u : A) - 1‖ < 2) : u ∈ Subgroup.pathComponentOne (unitary A) :=
  Unitary.joined 1 u (by simpa using hu)

/-- Sharp perturbation bound near `1`: if `‖u - 1‖ < 2`, then
`expLength u ≤ arccos (1 - ‖u - 1‖^2 / 2)`. -/
theorem expLength_le_arccos_of_norm_sub_one_lt_two {u : unitary A}
    (hu : ‖(u : A) - 1‖ < 2) :
    expLength ⟨u, mem_pathComponentOne_of_norm_sub_one_lt_two hu⟩ ≤
      Real.arccos (1 - ‖(u : A) - 1‖ ^ 2 / 2) := by
  have hexp := expUnitary_argSelfAdjoint hu
  have hle := expLength_expUnitary_le (Unitary.argSelfAdjoint u)
  rw [AddSubgroup.norm_coe, Unitary.norm_argSelfAdjoint hu] at hle
  convert hle using 2
  exact Subtype.ext hexp.symm

/-- Linearized perturbation bound near `1`: if `‖u - 1‖ < 2`, then
`expLength u ≤ (π / 2) * ‖u - 1‖`. -/
theorem expLength_le_pi_div_two_mul_norm_sub_one {u : unitary A}
    (hu : ‖(u : A) - 1‖ < 2) :
    expLength ⟨u, mem_pathComponentOne_of_norm_sub_one_lt_two hu⟩ ≤
      (Real.pi / 2) * ‖(u : A) - 1‖ :=
  (expLength_le_arccos_of_norm_sub_one_lt_two hu).trans
    (arccos_one_sub_sq_div_two_le_pi_div_two_mul (norm_nonneg _) hu.le)

private lemma expLength_sub_le_arccos {u v : Subgroup.pathComponentOne (unitary A)}
    (huv : ‖(u.val : A) - (v.val : A)‖ < 2) :
    expLength u - expLength v ≤ Real.arccos (1 - ‖(u.val : A) - (v.val : A)‖ ^ 2 / 2) := by
  have hmul : expLength u ≤ expLength (u * v⁻¹) + expLength v := by
    have h := expLength_mul_le (u * v⁻¹) v
    simpa [mul_assoc] using h
  have hnorm : ‖(((u * v⁻¹ : Subgroup.pathComponentOne (unitary A)) : unitary A) : A) - 1‖ =
      ‖(u.val : A) - (v.val : A)‖ := by
    change ‖((u.val * star v.val : unitary A) : A) - 1‖ = ‖(u.val : A) - (v.val : A)‖
    exact (Unitary.norm_sub_eq u.val v.val).symm
  have hlt : ‖(((u * v⁻¹ : Subgroup.pathComponentOne (unitary A)) : unitary A) : A) - 1‖ < 2 :=
    hnorm.symm ▸ huv
  have harc := expLength_le_arccos_of_norm_sub_one_lt_two hlt
  rw [hnorm] at harc
  linarith

/-- Sharp local Lipschitz bound for `expLength`: whenever `‖u - v‖ < 2`,
`|expLength u - expLength v| ≤ arccos (1 - ‖u - v‖^2 / 2)`. -/
theorem abs_expLength_sub_le_arccos {u v : Subgroup.pathComponentOne (unitary A)}
    (huv : ‖(u.val : A) - (v.val : A)‖ < 2) :
    |expLength u - expLength v| ≤ Real.arccos (1 - ‖(u.val : A) - (v.val : A)‖ ^ 2 / 2) := by
  rw [abs_le]
  refine ⟨?_, expLength_sub_le_arccos huv⟩
  have hvu : ‖(v.val : A) - (u.val : A)‖ < 2 := by rwa [norm_sub_rev]
  have h := expLength_sub_le_arccos hvu
  rw [norm_sub_rev] at h
  linarith

/-- Linearized local Lipschitz bound for `expLength`: whenever `‖u - v‖ < 2`,
`|expLength u - expLength v| ≤ (π / 2) * ‖u - v‖`. -/
theorem abs_expLength_sub_le {u v : Subgroup.pathComponentOne (unitary A)}
    (huv : ‖(u.val : A) - (v.val : A)‖ < 2) :
    |expLength u - expLength v| ≤ (Real.pi / 2) * ‖(u.val : A) - (v.val : A)‖ :=
  (abs_expLength_sub_le_arccos huv).trans
    (arccos_one_sub_sq_div_two_le_pi_div_two_mul (norm_nonneg _) huv.le)

/-- One-sided lower perturbation bound for `expLength` when `‖u - v‖ < 2`. -/
theorem expLength_sub_le_of_norm_sub_lt_two {u v : Subgroup.pathComponentOne (unitary A)}
    (huv : ‖(u.val : A) - (v.val : A)‖ < 2) :
    expLength v - (Real.pi / 2) * ‖(u.val : A) - (v.val : A)‖ ≤ expLength u := by
  have h := (abs_le.mp (abs_expLength_sub_le huv)).1
  linarith

end ExpLength

/-! ### Section 4: Ringrose's Path-Length Characterization -/

section RingroseTheorem

variable {A : Type*} [CStarAlgebra A]

private lemma exists_path_of_expUnitary_prod (l : List (selfAdjoint A)) :
    ∃ γ : Path (1 : unitary A) (l.map selfAdjoint.expUnitary).prod,
      unitaryPathLength γ.toContinuousMap ≤
        (l.map fun (h : selfAdjoint A) ↦ ENNReal.ofReal ‖(h : A)‖).sum := by
  induction l with
  | nil =>
    refine ⟨Path.refl 1, ?_⟩
    simpa [Path.refl] using le_of_eq (unitaryPathLength_const (1 : unitary A))
  | cons h t ih =>
    obtain ⟨γ₂, hγ₂⟩ := ih
    let u₁ : unitary A := selfAdjoint.expUnitary h
    let γ₁ : Path 1 u₁ := selfAdjoint.expUnitaryPathToOne h
    let γ₂' : Path u₁ ((h :: t).map selfAdjoint.expUnitary).prod :=
      { toFun := fun s ↦ u₁ * γ₂ s
        continuous_toFun := continuous_const.mul γ₂.continuous
        source' := by simp [γ₂.source]
        target' := by simp [u₁, γ₂.target] }
    refine ⟨γ₁.trans γ₂', ?_⟩
    rw [unitaryPathLength_trans]
    have hlen₂ : unitaryPathLength γ₂'.toContinuousMap = unitaryPathLength γ₂.toContinuousMap := by
      have hmap : γ₂'.toContinuousMap = ContinuousMap.const unitInterval u₁ * γ₂.toContinuousMap :=
        rfl
      rw [hmap, unitaryPathLength_mul_left]
    rw [hlen₂, List.map_cons, List.sum_cons]
    exact add_le_add (unitaryPathLength_expUnitaryPathToOne_le h) hγ₂

private lemma arccos_one_sub_sq_div_two_le_one_add_mul {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 2 ∧
      ∀ x : ℝ, 0 ≤ x → x < η → Real.arccos (1 - x ^ 2 / 2) ≤ (1 + δ) * x := by
  let r : ℝ := min (1 / 2) (δ / (1 + δ))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_δ : r ≤ δ / (1 + δ) := min_le_right _ _
  have hr_lt_pi2 : r < Real.pi / 2 := lt_of_le_of_lt hr_half (by linarith [Real.two_le_pi])
  have hsinr_pos : 0 < Real.sin r :=
    Real.sin_pos_of_pos_of_lt_pi hr_pos (lt_trans hr_lt_pi2 (by linarith [Real.pi_pos]))
  have hsinr_lt_one : Real.sin r < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (le_refl _) hr_lt_pi2
  refine ⟨2 * Real.sin r, by linarith, by linarith, fun x hx0 hxη ↦ ?_⟩
  set θ : ℝ := Real.arccos (1 - x ^ 2 / 2)
  have hx2 : x < 2 := lt_trans hxη (by linarith)
  have harg_lo : -1 ≤ 1 - x ^ 2 / 2 := by nlinarith
  have harg_hi : 1 - x ^ 2 / 2 ≤ 1 := by nlinarith
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ = 1 - x ^ 2 / 2 := Real.cos_arccos harg_lo harg_hi
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h1
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hx_eq : x = 2 * Real.sin (θ / 2) := by
    have hsq : (2 * Real.sin (θ / 2)) ^ 2 = x ^ 2 := by nlinarith
    nlinarith
  have hθ2_lt_r : θ / 2 < r := by
    by_contra hge
    push Not at hge
    have hle := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith) hge
    linarith
  rcases eq_or_lt_of_le hθ0 with hθzero | hθpos
  · rw [← hθzero]; positivity
  · have hy_pos : 0 < θ / 2 := by linarith
    have hy_le_r : θ / 2 ≤ r := hθ2_lt_r.le
    have hy_sq : (θ / 2) ^ 2 ≤ δ / (1 + δ) := by
      have h1 : (θ / 2) ^ 2 ≤ θ / 2 := by nlinarith
      exact h1.trans (hy_le_r.trans hr_δ)
    have hcube := Real.sin_gt_sub_cube hy_pos
    have hfac : 1 / (1 + δ) ≤ 1 - (θ / 2) ^ 2 / 6 := by
      have h1 : 1 / (1 + δ) = 1 - δ / (1 + δ) := by field_simp; ring
      nlinarith
    have hstep : θ / 2 ≤ (1 + δ) * Real.sin (θ / 2) := by
      have h1 : (θ / 2) * (1 / (1 + δ)) ≤ (θ / 2) * (1 - (θ / 2) ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left hfac hy_pos.le
      have h2 : (θ / 2) * (1 - (θ / 2) ^ 2 / 6) < Real.sin (θ / 2) := by
        linarith [show (θ / 2) * (1 - (θ / 2) ^ 2 / 6) = θ / 2 - (θ / 2) ^ 3 / 6 by ring]
      have h3 : (θ / 2) / (1 + δ) ≤ Real.sin (θ / 2) := by
        have : (θ / 2) * (1 / (1 + δ)) = (θ / 2) / (1 + δ) := by ring
        linarith
      exact (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + δ)).mp h3 |> fun h ↦ by linarith
    rw [hx_eq]
    linarith

private lemma eExpLength_le_mul_unitaryPathLength {u : unitary A} (γ : Path (1 : unitary A) u)
    {δ : ℝ} (hδ : 0 < δ) :
    eExpLength u ≤ ENNReal.ofReal (1 + δ) * unitaryPathLength γ.toContinuousMap := by
  obtain ⟨η, hη_pos, hη_lt2, hη⟩ := arccos_one_sub_sq_div_two_le_one_add_mul hδ
  have huc : UniformContinuous (fun t : unitInterval ↦ (γ t : A)) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtypeVal.comp γ.continuous)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨r, hr_pos, hr⟩ := huc η hη_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / r)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (div_pos zero_lt_one hr_pos) hN_gt
    exact_mod_cast this
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hinv_lt_r : (1 : ℝ) / N < r := by
    rw [div_lt_iff₀ hN_real_pos]
    have h1 := (div_lt_iff₀ hr_pos).mp hN_gt
    linarith
  let pt : ℕ → ℝ := fun k ↦ min ((k : ℝ) / N) 1
  have hpt_mem : ∀ k, pt k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨le_min (div_nonneg (Nat.cast_nonneg k) hN_real_pos.le) zero_le_one, min_le_right _ _⟩
  have hpt_mono : Monotone pt := fun i j hij ↦
    min_le_min_right 1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN_real_pos.le)
  let tI : ℕ → unitInterval := fun k ↦ ⟨pt k, hpt_mem k⟩
  have hstep_dist : ∀ k < N, ‖(γ (tI (k + 1)) : A) - (γ (tI k) : A)‖ < η := by
    intro k hk
    have hdist : dist (tI (k + 1)) (tI k) < r := by
      have hk1 : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one hN_real_pos]
        exact_mod_cast Nat.succ_le_of_lt hk
      have hk0 : (k : ℝ) / N ≤ 1 := by
        rw [div_le_one hN_real_pos]
        exact_mod_cast hk.le
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [tI, pt, min_eq_left hk1, min_eq_left hk0]
      have hsub : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by
        push_cast; ring
      rw [hsub, abs_of_pos (div_pos zero_lt_one hN_real_pos)]
      exact hinv_lt_r
    simpa only [dist_eq_norm] using hr hdist
  have hbuild : ∀ k ≤ N, ∃ l : List (selfAdjoint A),
      (l.map selfAdjoint.expUnitary).prod = γ (tI k) ∧
        (l.map fun (h : selfAdjoint A) ↦ ENNReal.ofReal ‖(h : A)‖).sum ≤
          ENNReal.ofReal (1 + δ) *
            ∑ i ∈ Finset.range k, edist (γ (tI (i + 1)) : A) (γ (tI i) : A) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[], ?_, by simp⟩
      have h0 : tI 0 = 0 := by ext; simp [tI, pt]
      rw [h0, γ.source]; rfl
    | succ k ih =>
      obtain ⟨l, hl_prod, hl_sum⟩ := ih (Nat.le_of_succ_le hk)
      have hdist_k := hstep_dist k hk
      have hlt2 : ‖(γ (tI (k + 1)) : A) - (γ (tI k) : A)‖ < 2 := lt_trans hdist_k hη_lt2
      let h_k : selfAdjoint A := Unitary.argSelfAdjoint (γ (tI (k + 1)) * star (γ (tI k)))
      refine ⟨h_k :: l, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, hl_prod, h_k,
          Unitary.expUnitary_eq_mul_inv _ _ hlt2, mul_assoc, Unitary.star_mul_self, mul_one]
      · simp only [List.map_cons, List.sum_cons, Finset.sum_range_succ, mul_add]
        refine (add_le_add ?_ hl_sum).trans_eq (add_comm _ _)
        have hnorm_k : ‖(h_k : A)‖ =
            Real.arccos (1 - ‖(γ (tI (k + 1)) : A) - (γ (tI k) : A)‖ ^ 2 / 2) := by
          have hvu : ‖((γ (tI (k + 1)) * star (γ (tI k)) : unitary A) : A) - 1‖ < 2 := by
            rwa [← Unitary.norm_sub_eq]
          rw [AddSubgroup.norm_coe, Unitary.norm_argSelfAdjoint hvu, ← Unitary.norm_sub_eq]
        have hle_real : ‖(h_k : A)‖ ≤ (1 + δ) * ‖(γ (tI (k + 1)) : A) - (γ (tI k) : A)‖ :=
          hnorm_k ▸ hη _ (norm_nonneg _) hdist_k
        rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal hle_real
  obtain ⟨l, hl_prod, hl_sum⟩ := hbuild N le_rfl
  have htN : tI N = 1 := by
    ext
    simp [tI, pt, div_self hN_real_pos.ne']
  rw [htN, γ.target] at hl_prod
  refine (iInf₂_le l hl_prod).trans (hl_sum.trans ?_)
  gcongr
  have hsum_le := eVariationOn.sum_le
    (f := fun t : ℝ ↦ (γ (Set.projIcc 0 1 zero_le_one t) : A))
    (s := Set.Icc 0 1) (n := N) hpt_mono hpt_mem
  refine le_trans ?_ hsum_le
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h1 : Set.projIcc 0 1 zero_le_one (pt (i + 1)) = tI (i + 1) :=
    Set.projIcc_of_mem zero_le_one (hpt_mem (i + 1))
  have h0 : Set.projIcc 0 1 zero_le_one (pt i) = tI i :=
    Set.projIcc_of_mem zero_le_one (hpt_mem i)
  rw [h1, h0]

/-- **Ringrose's theorem (1983, Theorem 2.6)**: for every unitary `u : unitary A`, the extended
exponential length `eExpLength u` equals the infimum of arc lengths of continuous unitary paths
from `1` to `u`. -/
theorem eExpLength_eq_iInf_unitaryPathLength (u : unitary A) :
    eExpLength u = ⨅ (γ : Path (1 : unitary A) u), unitaryPathLength γ.toContinuousMap := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun γ ↦ ?_
    rcases eq_or_lt_of_le (le_top : unitaryPathLength γ.toContinuousMap ≤ ⊤) with htop | hfin
    · exact htop ▸ le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set L : ℝ := (unitaryPathLength γ.toContinuousMap).toReal
      have hL_eq : ENNReal.ofReal L = unitaryPathLength γ.toContinuousMap :=
        ENNReal.ofReal_toReal hfin.ne
      have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
      let δ : ℝ := (ε : ℝ) / (L + 1)
      have hδ : 0 < δ := div_pos (NNReal.coe_pos.mpr hε) (by linarith)
      refine (eExpLength_le_mul_unitaryPathLength γ hδ).trans ?_
      rw [← hL_eq, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hL_nn (NNReal.coe_nonneg ε)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul : δ * L ≤ (ε : ℝ) := by
        have : δ * (L + 1) = (ε : ℝ) := div_mul_cancel₀ _ (by linarith)
        nlinarith
      linarith
  · rw [eExpLength_def]
    refine le_iInf₂ fun l hl ↦ ?_
    obtain ⟨γ, hγ⟩ := exists_path_of_expUnitary_prod l
    exact (iInf_le _ (hl ▸ γ)).trans (by cases hl; exact hγ)

/-- Every continuous unitary path from `1` to `u` has arc length at least `expLength u`. -/
theorem expLength_le_unitaryPathLength {u : Subgroup.pathComponentOne (unitary A)}
    (γ : Path (1 : unitary A) u.val) :
    ENNReal.ofReal (expLength u) ≤ unitaryPathLength γ.toContinuousMap := by
  rw [ofReal_expLength, eExpLength_eq_iInf_unitaryPathLength]
  exact iInf_le _ γ

/-- For every `ε > 0`, there is a unitary path from `1` to `u` of arc length strictly less than
`expLength u + ε`. -/
theorem exists_path_unitaryPathLength_lt {u : Subgroup.pathComponentOne (unitary A)}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : Path (1 : unitary A) u.val,
      unitaryPathLength γ.toContinuousMap < ENNReal.ofReal (expLength u + ε) := by
  have hlt : eExpLength u.val < ENNReal.ofReal (expLength u + ε) := by
    rw [← ofReal_expLength]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [expLength_nonneg u])).mpr (by linarith)
  rw [eExpLength_eq_iInf_unitaryPathLength, iInf_lt_iff] at hlt
  exact hlt

/-- Real infimum formulation of Ringrose's path-length characterization on
`Subgroup.pathComponentOne (unitary A)`. -/
theorem expLength_eq_sInf_pathLength (u : Subgroup.pathComponentOne (unitary A)) :
    expLength u =
      sInf {r : ℝ | ∃ γ : Path (1 : unitary A) u.val,
        unitaryPathLength γ.toContinuousMap = ENNReal.ofReal r ∧ 0 ≤ r} := by
  set S : Set ℝ := {r : ℝ | ∃ γ : Path (1 : unitary A) u.val,
    unitaryPathLength γ.toContinuousMap = ENNReal.ofReal r ∧ 0 ≤ r}
  have hne : S.Nonempty := by
    obtain ⟨γ, hγ⟩ := exists_path_unitaryPathLength_lt (u := u) zero_lt_one
    have hfin : unitaryPathLength γ.toContinuousMap ≠ ⊤ :=
      (hγ.trans ENNReal.ofReal_lt_top).ne
    exact ⟨(unitaryPathLength γ.toContinuousMap).toReal, γ,
      (ENNReal.ofReal_toReal hfin).symm, ENNReal.toReal_nonneg⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, hr⟩; exact hr⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro r ⟨γ, hγ, hr⟩
    have hle := expLength_le_unitaryPathLength γ
    rw [hγ, ENNReal.ofReal_le_ofReal_iff hr] at hle
    exact hle
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨γ, hγ⟩ := exists_path_unitaryPathLength_lt (u := u) hε
    have hfin : unitaryPathLength γ.toContinuousMap ≠ ⊤ :=
      (hγ.trans ENNReal.ofReal_lt_top).ne
    set r : ℝ := (unitaryPathLength γ.toContinuousMap).toReal
    have hr_mem : r ∈ S := ⟨γ, (ENNReal.ofReal_toReal hfin).symm, ENNReal.toReal_nonneg⟩
    have hr_lt : r < expLength u + ε := by
      rw [← ENNReal.ofReal_toReal hfin,
        ENNReal.ofReal_lt_ofReal_iff (by linarith [expLength_nonneg u])] at hγ
      exact hγ
    exact (csInf_le hbdd hr_mem).trans hr_lt.le

end RingroseTheorem

/-! ### Section 5: Sequential Inductive-Limit Formula for `expLength` -/

section InductiveLimit

private lemma continuous_ofFn_expUnitary {B : Type*} [CStarAlgebra B] (n : ℕ) :
    Continuous (fun f : Fin n → selfAdjoint B ↦
      ((List.ofFn fun i ↦ selfAdjoint.expUnitary (f i)).prod : B)) := by
  induction n with
  | zero =>
    simpa using continuous_const
  | succ n ih =>
    have hfun : (fun f : Fin (n + 1) → selfAdjoint B ↦
        ((List.ofFn fun i ↦ selfAdjoint.expUnitary (f i)).prod : B)) =
        fun f ↦ (selfAdjoint.expUnitary (f 0) : B) *
          ((List.ofFn fun i : Fin n ↦ selfAdjoint.expUnitary (f i.succ)).prod : B) := by
      ext f
      rw [List.ofFn_succ, List.prod_cons, Submonoid.coe_mul]
    rw [hfun]
    refine ((continuous_subtypeVal.comp
      (selfAdjoint.continuous_expUnitary.comp (continuous_apply 0)))).mul ?_
    exact ih.comp (continuous_pi fun i ↦ continuous_apply i.succ)

private lemma list_prod_map_expUnitary_ofFn {B : Type*} [CStarAlgebra B]
    (l : List (selfAdjoint B)) :
    (List.ofFn fun i : Fin l.length ↦ selfAdjoint.expUnitary (l.get i)).prod =
      (l.map selfAdjoint.expUnitary).prod := by
  have h := List.map_ofFn (f := l.get) (g := selfAdjoint.expUnitary)
  rw [List.ofFn_get] at h
  exact congrArg List.prod h.symm

private lemma list_sum_map_norm_ofFn {B : Type*} [CStarAlgebra B] (l : List (selfAdjoint B)) :
    (∑ i : Fin l.length, ‖(l.get i : B)‖) =
      (l.map fun (h : selfAdjoint B) ↦ ‖(h : B)‖).sum := by
  have h := List.map_ofFn (f := l.get) (g := fun (h : selfAdjoint B) ↦ ‖(h : B)‖)
  rw [List.ofFn_get] at h
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum h.symm

private lemma mapStarAlgHom_ofFn_expUnitary {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (ψ : B →⋆ₐ[ℂ] C) {n : ℕ} (f : Fin n → selfAdjoint B) :
    Unitary.mapStarAlgHom ψ (List.ofFn fun i ↦ selfAdjoint.expUnitary (f i)).prod =
      (List.ofFn fun i ↦ selfAdjoint.expUnitary ⟨ψ (f i : B), (f i).property.map ψ⟩).prod := by
  rw [map_list_prod, List.map_ofFn]
  congr 1
  simp only [Function.comp_def, Unitary.mapStarAlgHom_expUnitary]

private lemma exists_stage_norm_lt {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]
    (φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) {N : ℕ} (x : A N) {r : ℝ}
    (hr : ‖SeqInductiveLimit.embed φ N x‖ < r) :
    ∃ k : ℕ, ∃ hNk : N ≤ k, ‖seqConnect φ hNk x‖ < r := by
  rw [SeqInductiveLimit.norm_embed] at hr
  have : Nonempty {k : ℕ // N ≤ k} := ⟨⟨N, le_rfl⟩⟩
  obtain ⟨⟨k, hNk⟩, hk⟩ := exists_lt_of_ciInf_lt hr
  exact ⟨k, hNk, hk⟩

/-- **Inductive-limit formula for `expLength`**: for any stage unitary `u ∈ U₀(A m)`, the
exponential length of its image in `SeqInductiveLimit φ` equals the infimum of the exponential
lengths of its forward images `seqConnect φ hmk u` across all stages `k ≥ m`. -/
theorem expLength_seqInductiveLimit_embed {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]
    (φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (m : ℕ) (u : Subgroup.pathComponentOne (unitary (A m))) :
    expLength
        ⟨Unitary.mapStarAlgHom (SeqInductiveLimit.embed φ m) u.val,
          Unitary.mapStarAlgHom_mem_pathComponentOne _ u.property⟩ =
      ⨅ k : {k : ℕ // m ≤ k},
        expLength
          ⟨Unitary.mapStarAlgHom (seqConnect φ k.property) u.val,
            Unitary.mapStarAlgHom_mem_pathComponentOne _ u.property⟩ := by
  let uInf : Subgroup.pathComponentOne (unitary (SeqInductiveLimit φ)) :=
    ⟨Unitary.mapStarAlgHom (SeqInductiveLimit.embed φ m) u.val,
      Unitary.mapStarAlgHom_mem_pathComponentOne _ u.property⟩
  let uStage : ∀ k : {k : ℕ // m ≤ k}, Subgroup.pathComponentOne (unitary (A k.val)) :=
    fun k ↦ ⟨Unitary.mapStarAlgHom (seqConnect φ k.property) u.val,
      Unitary.mapStarAlgHom_mem_pathComponentOne _ u.property⟩
  have hne : Nonempty {k : ℕ // m ≤ k} := ⟨⟨m, le_rfl⟩⟩
  have hbdd : BddBelow (Set.range fun k : {k : ℕ // m ≤ k} ↦ expLength (uStage k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact expLength_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun k ↦ ?_
    have hcomp : Unitary.mapStarAlgHom (SeqInductiveLimit.embed φ k.val) (uStage k).val =
        uInf.val := by
      ext
      simp [uStage, uInf, SeqInductiveLimit.embed_seqConnect]
    have hle := expLength_map_le (SeqInductiveLimit.embed φ k.val) (uStage k)
    simpa only [hcomp] using hle
  · rw [le_expLength_iff]
    intro l hl
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ := min (1 / 2) (ε / (2 * Real.pi))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith [Real.pi_pos]))
    have h2η_lt2 : 2 * η < 2 := by
      have : η ≤ 1 / 2 := min_le_left _ _
      linarith
    have hpiη : (Real.pi / 2) * (2 * η) ≤ ε / 2 := by
      have h1 : η ≤ ε / (2 * Real.pi) := min_le_right _ _
      have h2 := (le_div_iff₀ (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)).mp h1
      linarith
    let h₀ : Fin l.length → selfAdjoint (SeqInductiveLimit φ) := fun i ↦ l.get i
    have hcont := (continuous_ofFn_expUnitary (B := SeqInductiveLimit φ) l.length).continuousAt
      (x := h₀)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont η hη_pos
    let δ : ℝ := min δ₁ (ε / (4 * ((l.length : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (div_pos hε (by positivity))
    have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
    have happrox : ∀ i : Fin l.length,
        ∃ n : ℕ, ∃ a : selfAdjoint (A n),
          ‖SeqInductiveLimit.embed φ n (a : A n) - (h₀ i : SeqInductiveLimit φ)‖ < δ := by
      intro i
      have hmem := Metric.dense_iff.mp (SeqInductiveLimit.dense_iUnion_range_embed φ)
        (h₀ i : SeqInductiveLimit φ) δ hδ_pos
      obtain ⟨y, hy_ball, hy_mem⟩ := hmem
      simp only [Set.mem_iUnion, Set.mem_range] at hy_mem
      obtain ⟨n, x, rfl⟩ := hy_mem
      let a : selfAdjoint (A n) := selfAdjointPart ℝ x
      refine ⟨n, a, ?_⟩
      have hdiff : SeqInductiveLimit.embed φ n (a : A n) - (h₀ i : SeqInductiveLimit φ) =
          (2⁻¹ : ℝ) • ((SeqInductiveLimit.embed φ n x - (h₀ i : SeqInductiveLimit φ)) +
            star (SeqInductiveLimit.embed φ n x - (h₀ i : SeqInductiveLimit φ))) := by
        have hsa : star (h₀ i : SeqInductiveLimit φ) = (h₀ i : SeqInductiveLimit φ) :=
            (h₀ i).property
        have ha : (a : A n) = (2⁻¹ : ℝ) • (x + star x) := by
          simp [a, selfAdjointPart, invOf_eq_inv]
        rw [ha, LinearMapClass.map_smul_of_tower, map_add, map_star, star_sub, hsa]
        module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have htri := norm_add_le (SeqInductiveLimit.embed φ n x - (h₀ i : SeqInductiveLimit φ))
        (star (SeqInductiveLimit.embed φ n x - (h₀ i : SeqInductiveLimit φ)))
      rw [norm_star] at htri
      have hlt : ‖SeqInductiveLimit.embed φ n x - (h₀ i : SeqInductiveLimit φ)‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      linarith
    choose n_ a_ ha_ using happrox
    let N : ℕ := max m (Finset.univ.sup n_)
    have hmN : m ≤ N := le_max_left _ _
    have hnN : ∀ i : Fin l.length, n_ i ≤ N := fun i ↦
      (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
    let b : Fin l.length → selfAdjoint (A N) :=
      fun i ↦ ⟨seqConnect φ (hnN i) (a_ i : A (n_ i)), (a_ i).property.map _⟩
    let g : Fin l.length → selfAdjoint (SeqInductiveLimit φ) :=
      fun i ↦ ⟨SeqInductiveLimit.embed φ N (b i : A N), (b i).property.map _⟩
    have hg_dist : ∀ i : Fin l.length,
        ‖(g i : SeqInductiveLimit φ) - (h₀ i : SeqInductiveLimit φ)‖ < δ := fun i ↦ by
      change ‖SeqInductiveLimit.embed φ N (seqConnect φ (hnN i) (a_ i : A (n_ i))) -
          (h₀ i : SeqInductiveLimit φ)‖ < δ
      rw [SeqInductiveLimit.embed_seqConnect]
      exact ha_ i
    have hg_prod_dist :
        ‖((List.ofFn fun i ↦ selfAdjoint.expUnitary (g i)).prod : SeqInductiveLimit φ) -
            (uInf.val : SeqInductiveLimit φ)‖ < η := by
      have hdist_pi : dist g h₀ < δ₁ := by
        rw [dist_pi_lt_iff hδ₁_pos]
        intro i
        rw [Subtype.dist_eq, dist_eq_norm]
        exact (hg_dist i).trans_le hδ_le_δ₁
      have hval := hδ₁ hdist_pi
      rw [dist_eq_norm, list_prod_map_expUnitary_ofFn l, hl] at hval
      exact hval
    let vN : unitary (A N) := (List.ofFn fun i ↦ selfAdjoint.expUnitary (b i)).prod
    have hdiff_embed :
        ‖SeqInductiveLimit.embed φ N ((vN : A N) - ((uStage ⟨N, hmN⟩).val : A N))‖ < η := by
      rw [map_sub]
      have hvN_emb : SeqInductiveLimit.embed φ N (vN : A N) =
          ((List.ofFn fun i ↦ selfAdjoint.expUnitary (g i)).prod : SeqInductiveLimit φ) := by
        change (Unitary.mapStarAlgHom (SeqInductiveLimit.embed φ N) vN : SeqInductiveLimit φ) = _
        rw [mapStarAlgHom_ofFn_expUnitary]
      have huN_emb : SeqInductiveLimit.embed φ N ((uStage ⟨N, hmN⟩).val : A N) =
          (uInf.val : SeqInductiveLimit φ) := by
        change SeqInductiveLimit.embed φ N (seqConnect φ hmN (u.val : A m)) = _
        rw [SeqInductiveLimit.embed_seqConnect]
        rfl
      rw [hvN_emb, huN_emb]
      exact hg_prod_dist
    have hk_b : ∀ i : Fin l.length, ∃ k : ℕ, ∃ hNk : N ≤ k,
        ‖seqConnect φ hNk (b i : A N)‖ < ‖SeqInductiveLimit.embed φ N (b i : A N)‖ + δ :=
      fun i ↦ exists_stage_norm_lt φ (b i : A N) (by linarith)
    choose kb hNkb hkb using hk_b
    obtain ⟨k0, hNk0, hk0⟩ := exists_stage_norm_lt φ
      ((vN : A N) - ((uStage ⟨N, hmN⟩).val : A N)) (lt_trans hdiff_embed (by linarith : η < 2 * η))
    let K : ℕ := max k0 (max N (Finset.univ.sup kb))
    have hNK : N ≤ K := (le_max_left N _).trans (le_max_right _ _)
    have hmK : m ≤ K := hmN.trans hNK
    have hk0K : k0 ≤ K := le_max_left _ _
    have hkbK : ∀ i : Fin l.length, kb i ≤ K := fun i ↦
      ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right N _)).trans (le_max_right _ _)
    let c : Fin l.length → selfAdjoint (A K) :=
      fun i ↦ ⟨seqConnect φ hNK (b i : A N), (b i).property.map _⟩
    let vK : unitary (A K) := Unitary.mapStarAlgHom (seqConnect φ hNK) vN
    have hvK_prod : (List.ofFn fun i ↦ selfAdjoint.expUnitary (c i)).prod = vK :=
      (mapStarAlgHom_ofFn_expUnitary (seqConnect φ hNK) b).symm
    have hvK_mem : vK ∈ Subgroup.pathComponentOne (unitary (A K)) :=
      Unitary.mem_pathComponentOne_iff.mpr ⟨List.ofFn c, by
        rw [List.map_ofFn]; exact hvK_prod⟩
    have hvK_len : expLength ⟨vK, hvK_mem⟩ ≤
        (l.map fun (h : selfAdjoint (SeqInductiveLimit φ)) ↦ ‖(h : SeqInductiveLimit φ)‖).sum +
          ε / 2 := by
      have h1 := expLength_le_sum (u := ⟨vK, hvK_mem⟩) (l := List.ofFn c) (by
        rw [List.map_ofFn]; exact hvK_prod)
      rw [List.map_ofFn, Fin.sum_ofFn] at h1
      dsimp only [Function.comp_def] at h1
      have hci : ∀ i : Fin l.length, ‖(c i : A K)‖ ≤ ‖(h₀ i : SeqInductiveLimit φ)‖ + 2 * δ := by
        intro i
        have hstep1 : ‖(c i : A K)‖ ≤ ‖seqConnect φ (hNkb i) (b i : A N)‖ := by
          change ‖seqConnect φ hNK (b i : A N)‖ ≤ _
          rw [← seqConnect_apply_seqConnect φ (hNkb i) (hkbK i)]
          exact norm_seqConnect_le φ (hkbK i) _
        have hstep2 : ‖SeqInductiveLimit.embed φ N (b i : A N)‖ ≤
            ‖(h₀ i : SeqInductiveLimit φ)‖ + δ := by
          have := norm_sub_le (g i : SeqInductiveLimit φ) (h₀ i : SeqInductiveLimit φ)
          have htri := norm_le_norm_sub_add (g i : SeqInductiveLimit φ)
            (h₀ i : SeqInductiveLimit φ)
          linarith [hg_dist i]
        linarith [hkb i]
      have hsum_le : (∑ i : Fin l.length, ‖(c i : A K)‖) ≤
          ∑ i : Fin l.length, (‖(h₀ i : SeqInductiveLimit φ)‖ + 2 * δ) :=
        Finset.sum_le_sum fun i _ ↦ hci i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, list_sum_map_norm_ofFn l] at hsum_le
      have h2δ : (l.length : ℝ) * (2 * δ) ≤ ε / 2 := by
        have hδ_le : δ ≤ ε / (4 * ((l.length : ℝ) + 1)) := min_le_right _ _
        have hmul1 : (l.length : ℝ) * (2 * δ) ≤
            (l.length : ℝ) * (2 * (ε / (4 * ((l.length : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        have hpos : (0 : ℝ) < (l.length : ℝ) + 1 := by positivity
        have hfrac : (l.length : ℝ) / ((l.length : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hpos]; linarith
        have hrew : (l.length : ℝ) * (2 * (ε / (4 * ((l.length : ℝ) + 1)))) =
            (ε / 2) * ((l.length : ℝ) / ((l.length : ℝ) + 1)) := by
          field_simp
          ring
        nlinarith
      linarith
    have hdiff_K : ‖(vK : A K) - ((uStage ⟨K, hmK⟩).val : A K)‖ < 2 * η := by
      have heq : (vK : A K) - ((uStage ⟨K, hmK⟩).val : A K) =
          seqConnect φ hNK ((vN : A N) - ((uStage ⟨N, hmN⟩).val : A N)) := by
        rw [map_sub]
        congr 1
        change seqConnect φ hmK (u.val : A m) = seqConnect φ hNK (seqConnect φ hmN (u.val : A m))
        rw [seqConnect_apply_seqConnect]
      rw [heq, ← seqConnect_apply_seqConnect φ hNk0 hk0K]
      exact (norm_seqConnect_le φ hk0K _).trans_lt hk0
    have hdiff_lt2 : ‖(vK : A K) - ((uStage ⟨K, hmK⟩).val : A K)‖ < 2 :=
      hdiff_K.trans h2η_lt2
    have hpert := expLength_sub_le_of_norm_sub_lt_two
      (u := ⟨vK, hvK_mem⟩) (v := uStage ⟨K, hmK⟩) hdiff_lt2
    have hstage_le : expLength (uStage ⟨K, hmK⟩) ≤
        (l.map fun (h : selfAdjoint (SeqInductiveLimit φ)) ↦
          ‖(h : SeqInductiveLimit φ)‖).sum + ε := by
      have h1 : (Real.pi / 2) * ‖(vK : A K) - ((uStage ⟨K, hmK⟩).val : A K)‖ ≤
          (Real.pi / 2) * (2 * η) :=
        mul_le_mul_of_nonneg_left hdiff_K.le (by positivity)
      linarith
    exact (ciInf_le hbdd ⟨K, hmK⟩).trans hstage_le

/-- Universal lower-bound criterion for `expLength` in a sequential inductive limit: if `c` bounds
the stage exponential lengths from below for all `k ≥ m`, then `c` bounds the limit exponential
length from below. -/
theorem le_expLength_seqInductiveLimit_embed {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]
    (φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (m : ℕ) (u : Subgroup.pathComponentOne (unitary (A m)))
    {c : ℝ}
    (hc : ∀ (k : ℕ) (hmk : m ≤ k),
      c ≤ expLength
        ⟨Unitary.mapStarAlgHom (seqConnect φ hmk) u.val,
          Unitary.mapStarAlgHom_mem_pathComponentOne _ u.property⟩) :
    c ≤ expLength
      ⟨Unitary.mapStarAlgHom (SeqInductiveLimit.embed φ m) u.val,
        Unitary.mapStarAlgHom_mem_pathComponentOne _ u.property⟩ := by
  rw [expLength_seqInductiveLimit_embed]
  have : Nonempty {k : ℕ // m ≤ k} := ⟨⟨m, le_rfl⟩⟩
  exact le_ciInf fun k ↦ hc k.val k.property

end InductiveLimit

/-! ### Section 6: Closure of the Unitary Commutator Subgroup $CU(A)$ -/

section UnitaryCommutatorClosure

/-- The norm-closed unitary commutator subgroup $CU(A) = \overline{[\mathcal{U}(A),
\mathcal{U}(A)]}$ of a unital complex $C^*$-algebra `A`. -/
def unitaryCommutatorClosure (A : Type*) [CStarAlgebra A] : Set (unitary A) :=
  closure (commutator (unitary A) : Set (unitary A))

/-- Definitional unfolding of `CStarAlgebra.unitaryCommutatorClosure`. -/
lemma unitaryCommutatorClosure_def (A : Type*) [CStarAlgebra A] :
    unitaryCommutatorClosure A = closure (commutator (unitary A) : Set (unitary A)) := by
  rfl

/-- `unitaryCommutatorClosure A` is closed in `unitary A`. -/
theorem isClosed_unitaryCommutatorClosure (A : Type*) [CStarAlgebra A] :
    IsClosed (unitaryCommutatorClosure A) :=
  isClosed_closure

/-- The algebraic commutator subgroup of `unitary A` is contained in
`unitaryCommutatorClosure A`. -/
theorem commutator_subset_unitaryCommutatorClosure (A : Type*) [CStarAlgebra A] :
    (commutator (unitary A) : Set (unitary A)) ⊆ unitaryCommutatorClosure A :=
  subset_closure

/-- Every single unitary commutator `u * v * u⁻¹ * v⁻¹` lies in `unitaryCommutatorClosure A`. -/
theorem commutatorElement_mem_unitaryCommutatorClosure {A : Type*} [CStarAlgebra A]
    (u v : unitary A) :
    u * v * u⁻¹ * v⁻¹ ∈ unitaryCommutatorClosure A :=
  subset_closure (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))

/-- The identity unitary lies in `unitaryCommutatorClosure A`. -/
@[simp]
theorem one_mem_unitaryCommutatorClosure (A : Type*) [CStarAlgebra A] :
    (1 : unitary A) ∈ unitaryCommutatorClosure A :=
  subset_closure (Subgroup.one_mem _)

/-- `unitaryCommutatorClosure A` is closed under unitary multiplication. -/
theorem mul_mem_unitaryCommutatorClosure {A : Type*} [CStarAlgebra A] {u v : unitary A}
    (hu : u ∈ unitaryCommutatorClosure A) (hv : v ∈ unitaryCommutatorClosure A) :
    u * v ∈ unitaryCommutatorClosure A :=
  (commutator (unitary A)).topologicalClosure.mul_mem hu hv

/-- `unitaryCommutatorClosure A` is closed under taking unitary inverses. -/
theorem inv_mem_unitaryCommutatorClosure {A : Type*} [CStarAlgebra A] {u : unitary A}
    (hu : u ∈ unitaryCommutatorClosure A) :
    u⁻¹ ∈ unitaryCommutatorClosure A :=
  (commutator (unitary A)).topologicalClosure.inv_mem hu

/-- Every unital $*$-homomorphism maps `unitaryCommutatorClosure A` into
`unitaryCommutatorClosure B`. -/
theorem map_mem_unitaryCommutatorClosure {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) {u : unitary A}
    (hu : u ∈ unitaryCommutatorClosure A) :
    Unitary.mapStarAlgHom φ u ∈ unitaryCommutatorClosure B := by
  have hsub : (Unitary.mapStarAlgHom φ) '' (commutator (unitary A) : Set (unitary A)) ⊆
      (commutator (unitary B) : Set (unitary B)) := by
    rintro _ ⟨w, hw, rfl⟩
    have hmap : (commutator (unitary A)).map (Unitary.mapStarAlgHom φ) ≤ commutator (unitary B) :=
      by
        rw [commutator_def, Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
    exact hmap (Subgroup.mem_map_of_mem _ hw)
  have hcl :=
    image_closure_subset_closure_image (s := (commutator (unitary A) : Set (unitary A)))
      (Unitary.continuous_mapStarAlgHom φ)
  exact closure_mono hsub (hcl ⟨u, hu, rfl⟩)

end UnitaryCommutatorClosure

/-! ### Section 7: Concrete Witnesses on $\mathbb{C}$ -/

section ConcreteWitnesses

private lemma complex_selfAdjoint_eq_ofReal (x : selfAdjoint ℂ) :
    (x : ℂ) = ((x : ℂ).re : ℂ) := by
  have hstar : star (x : ℂ) = (x : ℂ) := x.property
  have him : (x : ℂ).im = 0 := by
    have h := congrArg Complex.im hstar
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.ext rfl (by simpa using him)

private lemma complex_expUnitary_list_prod (l : List (selfAdjoint ℂ)) :
    ((l.map selfAdjoint.expUnitary).prod : ℂ) =
      Complex.exp (Complex.I * ((l.map fun (x : selfAdjoint ℂ) ↦ (x : ℂ).re).sum : ℂ)) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, ih, List.sum_cons,
      Complex.ofReal_add, mul_add, Complex.exp_add]
    congr 1
    rw [selfAdjoint.expUnitary_coe, ← Complex.exp_eq_exp_ℂ, smul_eq_mul]
    conv_lhs => rw [complex_selfAdjoint_eq_ofReal x]

/-- Sharp concrete witness on `ℂ`: for `|θ| ≤ π`, the exponential length of `exp(i θ)` in
`unitary ℂ` equals `|θ|`. -/
theorem expLength_complex_expUnitary {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    expLength
        ⟨selfAdjoint.expUnitary ⟨(θ : ℂ), Complex.conj_ofReal θ⟩,
          selfAdjoint.joined_one_expUnitary _⟩ = |θ| := by
  let h : selfAdjoint ℂ := ⟨(θ : ℂ), Complex.conj_ofReal θ⟩
  refine le_antisymm ?_ ?_
  · have hle := expLength_expUnitary_le h
    simpa [h, Complex.norm_real, Real.norm_eq_abs] using hle
  · rw [le_expLength_iff]
    intro l hl
    have hprod :
        Complex.exp (Complex.I * ((l.map fun (x : selfAdjoint ℂ) ↦ (x : ℂ).re).sum : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
      have h1 := congrArg (fun u : unitary ℂ ↦ (u : ℂ)) hl
      rw [complex_expUnitary_list_prod l, selfAdjoint.expUnitary_coe,
        ← Complex.exp_eq_exp_ℂ, smul_eq_mul] at h1
      exact h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hprod
    set S : ℝ := (l.map fun (x : selfAdjoint ℂ) ↦ (x : ℂ).re).sum
    have hS : S = θ + (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_add, Complex.add_im, Complex.intCast_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, sub_zero, mul_one, zero_mul, add_zero,
        Complex.intCast_im, sub_self] at him
      exact him
    have hθ_le_absS : |θ| ≤ |S| := by
      rw [hS]
      have hpi : 0 < Real.pi := Real.pi_pos
      rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
        have hle1 : θ + (k : ℝ) * (2 * Real.pi) ≤ -|θ| := by
          have := abs_le.mp hθ
          nlinarith
        have hneg := neg_le_abs (θ + (k : ℝ) * (2 * Real.pi))
        linarith
      · simp
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hkpos
        have hge1 : |θ| ≤ θ + (k : ℝ) * (2 * Real.pi) := by
          have := abs_le.mp hθ
          nlinarith
        exact hge1.trans (le_abs_self _)
    have habsS_le : |S| ≤ (l.map fun (x : selfAdjoint ℂ) ↦ ‖(x : ℂ)‖).sum := by
      change |(l.map fun (x : selfAdjoint ℂ) ↦ (x : ℂ).re).sum| ≤ _
      clear hl hprod hk hS hθ_le_absS S
      induction l with
      | nil => simp
      | cons x t ih =>
        simp only [List.map_cons, List.sum_cons]
        have hnx : |(x : ℂ).re| = ‖(x : ℂ)‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real, ← complex_selfAdjoint_eq_ofReal x]
        exact (abs_add_le _ _).trans (add_le_add (le_of_eq hnx) ih)
    exact hθ_le_absS.trans habsS_le

/-- Concrete antipodal witness on `ℂ`: `-1 ∈ U₀(ℂ)` has exponential length exactly `π`. -/
theorem expLength_neg_one_complex :
    ∃ hu : (⟨(-1 : ℂ), by simp [Unitary.mem_iff]⟩ : unitary ℂ) ∈
        Subgroup.pathComponentOne (unitary ℂ),
      expLength ⟨⟨(-1 : ℂ), by simp [Unitary.mem_iff]⟩, hu⟩ = Real.pi := by
  let hπ : selfAdjoint ℂ := ⟨(Real.pi : ℂ), Complex.conj_ofReal Real.pi⟩
  have heq : selfAdjoint.expUnitary hπ = (⟨(-1 : ℂ), by simp [Unitary.mem_iff]⟩ : unitary ℂ) := by
    ext
    rw [selfAdjoint.expUnitary_coe, ← Complex.exp_eq_exp_ℂ, smul_eq_mul, mul_comm]
    exact Complex.exp_pi_mul_I
  have hu : (⟨(-1 : ℂ), by simp [Unitary.mem_iff]⟩ : unitary ℂ) ∈
      Subgroup.pathComponentOne (unitary ℂ) := heq ▸ selfAdjoint.joined_one_expUnitary hπ
  refine ⟨hu, ?_⟩
  have h := expLength_complex_expUnitary (θ := Real.pi) (by rw [abs_of_pos Real.pi_pos])
  rw [abs_of_pos Real.pi_pos] at h
  convert h using 2
  exact Subtype.ext heq.symm

/-- Concrete witness on `ℂ`: since `unitary ℂ` is abelian, its closed commutator subgroup is `{1}`.
-/
theorem unitaryCommutatorClosure_complex :
    unitaryCommutatorClosure ℂ = {(1 : unitary ℂ)} := by
  have hcomm : commutator (unitary ℂ) = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    refine Subgroup.commutator_le.mpr ?_ hu
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm a b
  rw [unitaryCommutatorClosure_def, hcomm, Subgroup.coe_bot, isClosed_singleton.closure_eq]

end ConcreteWitnesses

end CStarAlgebra

end
