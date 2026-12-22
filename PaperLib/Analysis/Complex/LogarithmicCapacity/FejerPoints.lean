module

public import PaperLib.Analysis.Complex.LogarithmicCapacity.ExteriorGreenPotential

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Walsh's Fejér Points and Uniform Nodal Root-Asymptotics

This module defines Walsh's Fejér points (`Complex.jordanFejerNode`,
`Complex.segmentChebyshevNode`, `Complex.fejerNode`, `Complex.fejerFinset`) on any admissible
compact planar domain `K ⊆ ℂ` and proves Walsh's theorem at full strength:
- uniform root-asymptotics `(‖(Lagrange.nodal (fejerFinset K S) id).eval z‖) ^ (S⁻¹) → Φ_K(z)` on
  every compact subset of `ℂ \ ∂K = (frontier K)ᶜ`
  (`Complex.tendstoUniformlyOn_norm_nodal_fejerFinset_rpow_compl_frontier`) as well as on `Kᶜ`
  (`Complex.tendstoUniformlyOn_norm_nodal_fejerFinset_rpow`),
- uniform asymptotic upper bound `(1 + ε) * exteriorGreenPotential K z` on **every** compact subset
  of `ℂ` (`Complex.eventually_norm_nodal_fejerFinset_rpow_le_exteriorGreenPotential`), as well as on
  `K` (`Complex.eventually_norm_nodal_fejerFinset_rpow_le_mul`,
  `Complex.eventually_norm_nodal_fejerFinset_rpow_le_add`,
  `Complex.limsup_norm_nodal_fejerFinset_rpow_le`),
- explicit unit-disc identification `fejerNode (closedBall 0 1) S k = exp(2π i k / S)` with nodal
  polynomial `X ^ S - 1` (`Complex.fejerNode_closedBall_zero_one`,
  `Complex.nodal_fejerFinset_closedBall_zero_one`).

## Main declarations

* `Complex.jordanFejerNode`, `Complex.jordanFejerNode_def`, `Complex.jordanFejerNode_mem_frontier`:
  exterior conformal preimages of roots of unity on the boundary of a Jordan domain.
* `Complex.segmentChebyshevNode`, `Complex.segmentChebyshevNode_def`,
  `Complex.segmentChebyshevNode_mem_segment`, `Complex.segmentChebyshevNode_injective`:
  Chebyshev nodes on Euclidean segments.
* `Complex.fejerNode`, `Complex.fejerNode_def`, `Complex.fejerNode_closure_of_isJordanDomain`,
  `Complex.fejerNode_mem`, `Complex.fejerNode_mem_frontier`, `Complex.fejerNode_injective`:
  canonical Fejér nodes on admissible compact domains.
* `Complex.fejerFinset`, `Complex.fejerFinset_def`, `Complex.fejerFinset_segment`,
  `Complex.card_fejerFinset`, `Complex.fejerFinset_subset`, `Complex.fejerFinset_subset_frontier`:
  finite sets of Fejér points.
* `Complex.tendstoUniformlyOn_norm_nodal_fejerFinset_rpow`,
  `Complex.tendstoUniformlyOn_norm_nodal_fejerFinset_rpow_compl_frontier`,
  `Complex.eventually_norm_nodal_fejerFinset_rpow_le_mul`,
  `Complex.eventually_norm_nodal_fejerFinset_rpow_le_exteriorGreenPotential`,
  `Complex.eventually_norm_nodal_fejerFinset_rpow_le_add`,
  `Complex.limsup_norm_nodal_fejerFinset_rpow_le`, `Complex.exists_fejerPoints`,
  `Complex.fejerNode_closedBall_zero_one`, `Complex.nodal_fejerFinset_closedBall_zero_one`:
  Walsh's theorem on `(frontier K)ᶜ` uniform convergence, global compact upper bounds, and explicit
  roots-of-unity realization on the closed unit disc.

## References

* Davide Pradovera, *Interpolatory rational model order reduction of parametric problems lacking
  uniform inf-sup stability*, arXiv:1905.12954 (2019) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Polynomial Set
open scoped ComplexConjugate Interval Real Topology

namespace Complex

section FejerPoints

private abbrev unitSegFejer : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 1

/-- The `k`-th **Jordan Fejér node** of order `S` on the boundary of a planar Jordan domain `D`,
defined as the exterior conformal preimage of the `k`-th `S`-th root of unity. -/
@[expose]
noncomputable def jordanFejerNode (D : Set ℂ) (S : ℕ) (k : Fin S) : ℂ :=
  exteriorConformalInv D (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ)))

/-- Definitional formula for `Complex.jordanFejerNode`. -/
theorem jordanFejerNode_def (D : Set ℂ) (S : ℕ) (k : Fin S) :
    jordanFejerNode D S k =
      exteriorConformalInv D (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ))) := rfl

/-- The `k`-th **Chebyshev node** of order `S` on the Euclidean segment `segment ℝ z₁ z₂`, namely
`((z₁ + z₂) + (z₂ - z₁) * cos ((2k + 1) π / (2S))) / 2`. -/
@[expose]
noncomputable def segmentChebyshevNode (z₁ z₂ : ℂ) (S : ℕ) (k : Fin S) : ℂ :=
  (z₁ + z₂) / 2 +
    ((z₂ - z₁) / 2) * (Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (S : ℝ))) : ℂ)

/-- Definitional formula for `Complex.segmentChebyshevNode`. -/
theorem segmentChebyshevNode_def (z₁ z₂ : ℂ) (S : ℕ) (k : Fin S) :
    segmentChebyshevNode z₁ z₂ S k =
      (z₁ + z₂) / 2 +
        ((z₂ - z₁) / 2) * (Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (S : ℝ))) : ℂ) := rfl

/-- The `k`-th canonical **Fejér point** of order `S` on an admissible compact domain `K`:
`jordanFejerNode (interior K) S k` for Jordan-domain closures and `segmentChebyshevNode z₁ z₂ S k`
for nondegenerate segments. -/
noncomputable def fejerNode (K : Set ℂ) (S : ℕ) (k : Fin S) : ℂ := by
  classical
  exact if TauCeti.IsJordanDomain (interior K) ∧ K = closure (interior K) then
    jordanFejerNode (interior K) S k
  else if hseg : ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ K = segment ℝ z₁ z₂ then
    segmentChebyshevNode hseg.choose hseg.choose_spec.choose S k
  else 0

/-- Definitional formula for `Complex.fejerNode`. -/
theorem fejerNode_def (K : Set ℂ) (S : ℕ) (k : Fin S)
    [Decidable (TauCeti.IsJordanDomain (interior K) ∧ K = closure (interior K))]
    [Decidable (∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ K = segment ℝ z₁ z₂)] :
    fejerNode K S k =
      if TauCeti.IsJordanDomain (interior K) ∧ K = closure (interior K) then
        jordanFejerNode (interior K) S k
      else if hseg : ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ K = segment ℝ z₁ z₂ then
        segmentChebyshevNode hseg.choose hseg.choose_spec.choose S k
      else 0 := by
  unfold fejerNode
  split_ifs <;> rfl

/-- The finite set of `S` **Fejér points** `fejerFinset K S ⊆ K`. -/
@[expose]
noncomputable def fejerFinset (K : Set ℂ) (S : ℕ) : Finset ℂ :=
  Finset.univ.image (fejerNode K S)

/-- Definitional formula for `Complex.fejerFinset`. -/
theorem fejerFinset_def (K : Set ℂ) (S : ℕ) :
    fejerFinset K S = Finset.univ.image (fejerNode K S) := rfl

/-- Characterization of `Complex.fejerNode` on the closure of a planar Jordan domain `D`. -/
theorem fejerNode_closure_of_isJordanDomain {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    (S : ℕ) (k : Fin S) :
    fejerNode (closure D) S k = jordanFejerNode D S k := by
  classical
  have hJ : TauCeti.IsJordanDomain (interior (closure D)) ∧
      closure D = closure (interior (closure D)) := by
    rw [interior_closure_of_isJordanDomain hD]; exact ⟨hD, rfl⟩
  rw [fejerNode_def, ite_eq_left hJ, interior_closure_of_isJordanDomain hD]

private lemma segmentChebyshevNode_swap (z₁ z₂ : ℂ) (S : ℕ) (k : Fin S) :
    segmentChebyshevNode z₂ z₁ S k =
      segmentChebyshevNode z₁ z₂ S ⟨S - 1 - k.val, by omega⟩ := by
  have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ k)
  have hS : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hcast : ((S - 1 - k.val : ℕ) : ℝ) = (S : ℝ) - 1 - (k.val : ℝ) := by
    have hk : k.val ≤ S - 1 := Nat.le_pred_of_lt k.isLt
    rw [Nat.cast_sub hk, Nat.cast_sub (by omega : 1 ≤ S), Nat.cast_one]
  have hθ : ((2 * ((S - 1 - k.val : ℕ) : ℝ) + 1) * Real.pi) / (2 * (S : ℝ)) =
      Real.pi - ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (S : ℝ)) := by
    rw [hcast]; field_simp [hS.ne']; ring
  dsimp only [segmentChebyshevNode]
  rw [hθ, Real.cos_pi_sub, ofReal_neg]
  ring

/-- On any nondegenerate Euclidean segment `segment ℝ z₁ z₂` (`z₁ ≠ z₂`), `Complex.fejerFinset`
coincides with `Finset.univ.image (segmentChebyshevNode z₁ z₂ S)`. -/
theorem fejerFinset_segment {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (S : ℕ) :
    fejerFinset (segment ℝ z₁ z₂) S = Finset.univ.image (segmentChebyshevNode z₁ z₂ S) := by
  classical
  have hex : ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧ segment ℝ z₁ z₂ = segment ℝ w₁ w₂ := ⟨z₁, z₂, hne, rfl⟩
  set u₁ := hex.choose
  set u₂ := hex.choose_spec.choose
  have hu_seg : segment ℝ z₁ z₂ = segment ℝ u₁ u₂ := hex.choose_spec.choose_spec.2
  have hfeq : fejerNode (segment ℝ z₁ z₂) S = segmentChebyshevNode u₁ u₂ S := by
    ext k
    rw [fejerNode_def, ite_eq_right not_jordan_of_segment, dite_eq_left hex]
  rw [fejerFinset_def, hfeq]
  rcases segment_eq_segment_endpoints hne hu_seg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨⟨S - 1 - k.val, by omega⟩, (segmentChebyshevNode_swap z₁ z₂ S k).symm⟩
    · rintro ⟨k, rfl⟩
      refine ⟨⟨S - 1 - k.val, by omega⟩, ?_⟩
      rw [segmentChebyshevNode_swap z₁ z₂ S]
      congr 1; ext; dsimp; omega

/-- Every `Complex.jordanFejerNode D S k` lies in `frontier D` (and hence in `closure D`). -/
theorem jordanFejerNode_mem_frontier {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) (S : ℕ)
    (k : Fin S) : jordanFejerNode D S k ∈ frontier D := by
  rw [jordanFejerNode_def]
  refine (exteriorConformalInv_bijOn_sphere hD).mapsTo ?_
  have hζ : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ)) =
      circleMap 0 1 ((k : ℝ) * (2 * Real.pi) / (S : ℝ)) := by
    simp only [circleMap, zero_add, ofReal_one, one_mul, ofReal_div, ofReal_mul,
      ofReal_natCast, ofReal_ofNat]
    congr 1; ring
  rw [hζ]
  exact circleMap_mem_sphere 0 zero_le_one _

/-- Every `Complex.segmentChebyshevNode z₁ z₂ S k` lies on `segment ℝ z₁ z₂`. -/
theorem segmentChebyshevNode_mem_segment (z₁ z₂ : ℂ) (S : ℕ) (k : Fin S) :
    segmentChebyshevNode z₁ z₂ S k ∈ segment ℝ z₁ z₂ := by
  rw [segment_eq_image]
  set c : ℝ := Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (S : ℝ)))
  have hc : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  refine ⟨(1 + c) / 2, ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_⟩
  simp only [Complex.real_smul, segmentChebyshevNode_def]
  change ((1 - (1 + c) / 2 : ℝ) : ℂ) * z₁ + (((1 + c) / 2 : ℝ) : ℂ) * z₂ =
    (z₁ + z₂) / 2 + (z₂ - z₁) / 2 * (c : ℂ)
  push_cast; ring

/-- Every `Complex.fejerNode K S k` belongs to `K` when `K` is an admissible compact domain. -/
theorem fejerNode_mem {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) (S : ℕ) (k : Fin S) :
    fejerNode K S k ∈ K := by
  classical
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
  · rw [fejerNode_closure_of_isJordanDomain hD]
    exact frontier_subset_closure (jordanFejerNode_mem_frontier hD S k)
  · have hex : ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧ segment ℝ z₁ z₂ = segment ℝ w₁ w₂ := ⟨z₁, z₂, hne, rfl⟩
    rw [fejerNode_def, ite_eq_right not_jordan_of_segment, dite_eq_left hex]
    obtain ⟨_, hseg_eq⟩ := hex.choose_spec.choose_spec
    have hmem := segmentChebyshevNode_mem_segment hex.choose hex.choose_spec.choose S k
    rwa [← hseg_eq] at hmem

private lemma unitRoot_injOn_fin (S : ℕ) :
    Function.Injective
      (fun k : Fin S ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ))) := by
  intro j k hjk
  have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j)
  have hS : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hur : ∀ i : Fin S, Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / (S : ℂ)) =
      Complex.exp ((((i : ℝ) * (2 * Real.pi) / (S : ℝ) : ℝ) : ℂ) * I) := fun i ↦ by
    push_cast; congr 1; ring
  dsimp only at hjk
  rw [hur j, hur k] at hjk
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hjk
  have him : (j : ℝ) * (2 * Real.pi) / (S : ℝ) =
      (k : ℝ) * (2 * Real.pi) / (S : ℝ) + (m : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hm
    have hlhs : (((((j : ℝ) * (2 * Real.pi) / (S : ℝ) : ℝ) : ℂ) * I)).im =
        (j : ℝ) * (2 * Real.pi) / (S : ℝ) := by simp
    have hrhs : ((((k : ℝ) * (2 * Real.pi) / (S : ℝ) : ℝ) : ℂ) * I +
        (m : ℂ) * (2 * (Real.pi : ℂ) * I)).im =
        (k : ℝ) * (2 * Real.pi) / (S : ℝ) + (m : ℝ) * (2 * Real.pi) := by
      rw [show ((((k : ℝ) * (2 * Real.pi) / (S : ℝ) : ℝ) : ℂ) * I +
          (m : ℂ) * (2 * (Real.pi : ℂ) * I)) =
          ((((k : ℝ) * (2 * Real.pi) / (S : ℝ) + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) by
        push_cast; ring]; simp
    rwa [hlhs, hrhs] at h
  have hdiff : ((j : ℝ) - (k : ℝ)) = (m : ℝ) * (S : ℝ) := by
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hS.ne', hpi] at him
    nlinarith [Real.pi_pos]
  have hj_lt : (j : ℝ) < (S : ℝ) := Nat.cast_lt.mpr j.isLt
  have hk_lt : (k : ℝ) < (S : ℝ) := Nat.cast_lt.mpr k.isLt
  have hm0 : m = 0 := by
    have h1 : (m : ℝ) * (S : ℝ) < 1 * (S : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
    have h2 : (-1 : ℝ) * (S : ℝ) < (m : ℝ) * (S : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) j.val]
    have hm_lt : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hS.le
    have hm_gt : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_right h2 hS.le
    omega
  subst hm0
  simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hdiff
  exact Fin.ext (Nat.cast_injective (R := ℝ) hdiff)

/-- Injectivity of `Complex.segmentChebyshevNode z₁ z₂ S` when `z₁ ≠ z₂`. -/
theorem segmentChebyshevNode_injective {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (S : ℕ) :
    Function.Injective (segmentChebyshevNode z₁ z₂ S) := by
  intro j k hjk
  have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j)
  have hS : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hsub_ne : (z₂ - z₁) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne.symm) two_ne_zero
  dsimp only [segmentChebyshevNode] at hjk
  have hcos_eq : Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (S : ℝ))) =
      Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (S : ℝ))) :=
    ofReal_injective (mul_left_cancel₀ hsub_ne (add_left_cancel hjk))
  have hmem : ∀ i : Fin S,
      ((2 * (i : ℝ) + 1) * Real.pi) / (2 * (S : ℝ)) ∈ Set.Icc 0 Real.pi := fun i ↦ by
    refine ⟨by positivity, ?_⟩
    have hi : (2 * (i : ℝ) + 1) ≤ 2 * (S : ℝ) := by
      have : (i : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast i.isLt
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hθ_eq := Real.injOn_cos (hmem j) (hmem k) hcos_eq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hS.ne', hpi] at hθ_eq
  exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

/-- Injectivity of `Complex.fejerNode K S : Fin S → ℂ` for every admissible compact domain `K`. -/
theorem fejerNode_injective {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) (S : ℕ) :
    Function.Injective (fejerNode K S) := by
  classical
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
  · intro j k hjk
    rw [fejerNode_closure_of_isJordanDomain hD, fejerNode_closure_of_isJordanDomain hD,
      jordanFejerNode_def, jordanFejerNode_def] at hjk
    have hmem : ∀ i : Fin S,
        Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / (S : ℂ)) ∈ sphere (0 : ℂ) 1 := by
      intro i
      have hζ : Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) / (S : ℂ)) =
          circleMap 0 1 ((i : ℝ) * (2 * Real.pi) / (S : ℝ)) := by
        simp only [circleMap, zero_add, ofReal_one, one_mul, ofReal_div, ofReal_mul,
          ofReal_natCast, ofReal_ofNat]
        congr 1; ring
      rw [hζ]; exact circleMap_mem_sphere 0 zero_le_one _
    exact unitRoot_injOn_fin S ((exteriorConformalInv_bijOn_sphere hD).injOn
      (hmem j) (hmem k) hjk)
  · intro j k hjk
    have hex : ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧ segment ℝ z₁ z₂ = segment ℝ w₁ w₂ := ⟨z₁, z₂, hne, rfl⟩
    have hfeq : ∀ i : Fin S, fejerNode (segment ℝ z₁ z₂) S i =
        segmentChebyshevNode hex.choose hex.choose_spec.choose S i := fun i ↦ by
      rw [fejerNode_def, ite_eq_right not_jordan_of_segment, dite_eq_left hex]
    rw [hfeq j, hfeq k] at hjk
    exact segmentChebyshevNode_injective hex.choose_spec.choose_spec.1 S hjk

/-- Cardinality of `Complex.fejerFinset K S` equals `S` for every admissible compact domain `K`. -/
@[simp, grind =]
theorem card_fejerFinset {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) (S : ℕ) :
    (fejerFinset K S).card = S := by
  rw [fejerFinset_def, Finset.card_image_of_injective _ (fejerNode_injective hK S),
    Finset.card_univ, Fintype.card_fin]

/-- Every Fejér finset of an admissible compact domain `K` is a subset of `K`. -/
theorem fejerFinset_subset {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) (S : ℕ) :
    ↑(fejerFinset K S) ⊆ K := by
  rintro z hz
  rw [Finset.mem_coe, fejerFinset_def, Finset.mem_image] at hz
  obtain ⟨k, _, rfl⟩ := hz
  exact fejerNode_mem hK S k

/-- Every canonical Fejér point `Complex.fejerNode K S k` lies on the topological boundary
`frontier K` when `K` is an admissible compact domain. -/
theorem fejerNode_mem_frontier {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) (S : ℕ)
    (k : Fin S) : fejerNode K S k ∈ frontier K := by
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
  · rw [fejerNode_closure_of_isJordanDomain hD, frontier_closure_of_isJordanDomain hD]
    exact jordanFejerNode_mem_frontier hD S k
  · rw [frontier_segment_eq_self]
    exact fejerNode_mem (Or.inr ⟨z₁, z₂, hne, rfl⟩) S k

/-- Every Fejér finset `Complex.fejerFinset K S` of an admissible compact domain `K` is contained in
`frontier K`. -/
theorem fejerFinset_subset_frontier {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) (S : ℕ) :
    ↑(fejerFinset K S) ⊆ frontier K := by
  rintro z hz
  rw [Finset.mem_coe, fejerFinset_def, Finset.mem_image] at hz
  obtain ⟨k, _, rfl⟩ := hz
  exact fejerNode_mem_frontier hK S k

private lemma nodal_fejerFinset_eq_prod {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) (S : ℕ) :
    Lagrange.nodal (fejerFinset K S) id = ∏ k : Fin S, (X - C (fejerNode K S k)) := by
  rw [Lagrange.nodal, fejerFinset_def,
    Finset.prod_image (fun j _ k _ hjk ↦ fejerNode_injective hK S hjk)]
  rfl

private lemma norm_eval_nodal_fejerFinset {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) (S : ℕ)
    (z : ℂ) :
    ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ = ∏ k : Fin S, ‖z - fejerNode K S k‖ := by
  rw [nodal_fejerFinset_eq_prod hK S]
  simp [eval_prod, norm_prod]

private lemma chebyshevT_roots_prod_eq (S : ℕ) :
    (C (2 : ℂ) ^ (S - 1)) *
      ∏ k : Fin S, (X - C ((Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (S : ℝ))) : ℂ))) =
      Polynomial.Chebyshev.T ℂ S := by
  rcases Nat.eq_zero_or_pos S with rfl | hS_pos
  · simp [Polynomial.Chebyshev.T_zero]
  · set nodes : Fin S → ℂ := fun k ↦
      (Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (S : ℝ))) : ℂ)
    have hnodes_inj : Function.Injective nodes := by
      have hinj := segmentChebyshevNode_injective (by norm_num : (-1 : ℂ) ≠ 1) S
      intro j k hjk
      apply hinj
      have h1 : segmentChebyshevNode (-1 : ℂ) 1 S j = nodes j := by
        simp [segmentChebyshevNode, nodes]
      have h2 : segmentChebyshevNode (-1 : ℂ) 1 S k = nodes k := by
        simp [segmentChebyshevNode, nodes]
      rw [h1, h2]
      exact hjk
    set P : ℂ[X] := ∏ k : Fin S, (X - C (nodes k))
    have hP_mon : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    have hP_deg : P.natDegree = S := by
      rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
    have hT_deg : (Polynomial.Chebyshev.T ℂ S).natDegree = S := by simp
    have hT_lc : (Polynomial.Chebyshev.T ℂ S).leadingCoeff = 2 ^ (S - 1) := by simp
    have hc2_ne : (2 : ℂ) ^ (S - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    set Tmon : ℂ[X] := C ((2 : ℂ) ^ (S - 1))⁻¹ * Polynomial.Chebyshev.T ℂ S
    have hTmon_deg : Tmon.degree = S := by
      rw [degree_C_mul (inv_ne_zero hc2_ne),
        degree_eq_natDegree (Polynomial.Chebyshev.T_ne_zero ℂ S), hT_deg]
    have hTmon_lc : Tmon.leadingCoeff = 1 := by
      rw [leadingCoeff_C_mul_of_isUnit (Ne.isUnit (inv_ne_zero hc2_ne)), hT_lc,
        inv_mul_cancel₀ hc2_ne]
    have hP_eq : P = Tmon := by
      change Lagrange.nodal Finset.univ nodes = Tmon
      refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hnodes_inj.injOn ?_ ?_ ?_
        fun k _ ↦ ?_
      · simp
      · rw [Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin, hTmon_deg]
      · rw [Lagrange.nodal_monic.leadingCoeff, hTmon_lc]
      · rw [Lagrange.eval_nodal_at_node (Finset.mem_univ k)]
        simp only [Tmon, eval_mul, eval_C]
        have heval : (Polynomial.Chebyshev.T ℂ S).eval (nodes k) = 0 := by
          dsimp [nodes]
          rw [← Polynomial.Chebyshev.complex_ofReal_eval_T, Polynomial.Chebyshev.T_real_cos]
          have harg : (S : ℤ) * (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (S : ℝ))) =
              (k : ℝ) * Real.pi + Real.pi / 2 := by
            have hS : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
            push_cast; field_simp [hS]
          rw [harg, Real.cos_add_pi_div_two]
          simp [Real.sin_nat_mul_pi]
        rw [heval, mul_zero]
    have hmul : C ((2 : ℂ) ^ (S - 1)) * P = Polynomial.Chebyshev.T ℂ S := by
      dsimp only [Tmon] at hP_eq
      rw [hP_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc2_ne, map_one, one_mul]
    simpa [C_pow] using hmul

private lemma segment_affine_mem_unitSeg_iff' {z₁ z₂ μ : ℂ} (hne : z₁ ≠ z₂) :
    (2 * μ - (z₁ + z₂)) / (z₂ - z₁) ∈ unitSegFejer ↔ μ ∈ segment ℝ z₁ z₂ := by
  have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  constructor
  · rintro ⟨x, hx, hxeq⟩
    rw [segment_eq_image]
    refine ⟨(x + 1) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    simp only [Complex.real_smul]
    have h1 : 2 * μ - (z₁ + z₂) = (x : ℂ) * (z₂ - z₁) := (div_eq_iff hsub_ne).mp hxeq.symm
    push_cast; linear_combination -h1 / 2
  · rw [segment_eq_image]
    rintro ⟨t, ht, rfl⟩
    refine ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simp only [Complex.real_smul]
    field_simp [hsub_ne]; push_cast; ring

private lemma prod_norm_sub_fejerNode_segment {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (S : ℕ) (z : ℂ) :
    ∏ k : Fin S, ‖z - fejerNode (segment ℝ z₁ z₂) S k‖ =
      ∏ k : Fin S, ‖z - segmentChebyshevNode z₁ z₂ S k‖ := by
  rw [← norm_eval_nodal_fejerFinset (isAdmissibleCompactDomain_segment hne),
    fejerFinset_segment hne, Lagrange.nodal,
    Finset.prod_image (fun j _ k _ hjk ↦ segmentChebyshevNode_injective hne S hjk)]
  simp [eval_prod, norm_prod]

private lemma tendstoUniformlyOn_norm_one_add_pow_rpow {K' : Set ℂ} {u : ℂ → ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : ∀ z ∈ K', ‖u z‖ ≤ ρ) :
    TendstoUniformlyOn (fun (S : ℕ) (z : ℂ) ↦ ‖1 + (u z) ^ S‖ ^ ((S : ℝ)⁻¹))
      (fun _ ↦ (1 : ℝ)) atTop K' := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h0_inv : Tendsto (fun S : ℕ ↦ (S : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow_lim : Tendsto (fun S : ℕ ↦ (1 - ρ) ^ ((S : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow (a := 1 - ρ) h1ρ.ne').tendsto.comp h0_inv
    rwa [Real.rpow_zero] at h
  have hhigh_lim : Tendsto (fun S : ℕ ↦ (2 : ℝ) ^ ((S : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow (a := (2 : ℝ)) two_ne_zero).tendsto.comp h0_inv
    rwa [Real.rpow_zero] at h
  filter_upwards [Filter.eventually_ge_atTop 1,
    hlow_lim.eventually (Metric.ball_mem_nhds 1 hε),
    hhigh_lim.eventually (Metric.ball_mem_nhds 1 hε)] with S hS hSl hSh z hz
  have huS : ‖(u z) ^ S‖ ≤ ρ := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hu z hz) S).trans
      ((pow_le_pow_of_le_one hρ0 hρ1.le hS).trans_eq (pow_one ρ))
  have hge : 1 - ρ ≤ ‖1 + (u z) ^ S‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖-(u z) ^ S‖ ≤ ‖(1 : ℂ) - -(u z) ^ S‖ := norm_sub_norm_le _ _
    rw [norm_one, norm_neg, sub_neg_eq_add] at htri; linarith
  have hle : ‖1 + (u z) ^ S‖ ≤ 2 := by
    have htri : ‖(1 : ℂ) + (u z) ^ S‖ ≤ ‖(1 : ℂ)‖ + ‖(u z) ^ S‖ := norm_add_le _ _
    rw [norm_one] at htri; linarith
  have hrpow_ge : (1 - ρ) ^ ((S : ℝ)⁻¹) ≤ ‖1 + (u z) ^ S‖ ^ ((S : ℝ)⁻¹) :=
    Real.rpow_le_rpow h1ρ.le hge (by positivity)
  have hrpow_le : ‖1 + (u z) ^ S‖ ^ ((S : ℝ)⁻¹) ≤ (2 : ℝ) ^ ((S : ℝ)⁻¹) :=
    Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)
  rw [Real.dist_eq] at hSl hSh ⊢
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp hSl, abs_lt.mp hSh]

private lemma prod_norm_sub_segmentChebyshevNode {z₁ z₂ z : ℂ} (hne : z₁ ≠ z₂)
    {S : ℕ} (hS : 1 ≤ S) :
    ∏ k : Fin S, ‖z - segmentChebyshevNode z₁ z₂ S k‖ =
      ((‖z₂ - z₁‖ / 4) * ‖joukowskyOuterInv ((2 * z - (z₁ + z₂)) / (z₂ - z₁))‖) ^ S *
        ‖1 + ((joukowskyOuterInv ((2 * z - (z₁ + z₂)) / (z₂ - z₁)))⁻¹ ^ 2) ^ S‖ := by
  have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  let aff : ℂ := (2 * z - (z₁ + z₂)) / (z₂ - z₁)
  let w : ℂ := joukowskyOuterInv aff
  have hw_ne : w ≠ 0 := joukowskyOuterInv_ne_zero aff
  have hprod_T : ∏ k : Fin S, ‖z - segmentChebyshevNode z₁ z₂ S k‖ =
      (‖z₂ - z₁‖ / 4) ^ S * 2 * ‖(Polynomial.Chebyshev.T ℂ S).eval aff‖ := by
    have hfactor : ∀ k : Fin S, z - segmentChebyshevNode z₁ z₂ S k =
        ((z₂ - z₁) / 2) * (aff -
          (Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / (2 * (S : ℝ))) : ℂ)) := fun k ↦ by
      dsimp only [segmentChebyshevNode, aff]
      field_simp [hsub_ne]; ring
    simp_rw [hfactor, norm_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hT_eval := congrArg (fun P : ℂ[X] ↦ ‖P.eval aff‖) (chebyshevT_roots_prod_eq S)
    simp only [eval_mul, eval_pow, eval_C, eval_prod, eval_sub, eval_X, norm_mul, norm_pow,
      norm_ofNat, norm_prod] at hT_eval
    rw [← hT_eval]
    have hpow2 : (‖z₂ - z₁‖ / 2) ^ S = (‖z₂ - z₁‖ / 4) ^ S * 2 ^ S := by
      rw [← mul_pow]; congr 1; ring
    have hpow2' : 2 ^ S = 2 * (2 : ℝ) ^ (S - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hS]
      rw [pow_add, pow_one, mul_comm]
    rw [norm_div, norm_ofNat, hpow2, hpow2']; ring
  have hT_w : (Polynomial.Chebyshev.T ℂ S).eval aff = (w ^ S + (w ^ S)⁻¹) / 2 := by
    have hJ : joukowsky w = aff := joukowsky_joukowskyOuterInv aff
    rw [← hJ]
    simpa [zpow_natCast, zpow_neg] using Complex.eval_chebyshevT_joukowsky hw_ne (S : ℤ)
  have hT_norm : ‖(Polynomial.Chebyshev.T ℂ S).eval aff‖ =
      (1 / 2 : ℝ) * ‖w‖ ^ S * ‖1 + (w⁻¹ ^ 2) ^ S‖ := by
    rw [hT_w]
    have hwS_ne : w ^ S ≠ 0 := pow_ne_zero S hw_ne
    have hrew : (w ^ S + (w ^ S)⁻¹) / 2 = (2⁻¹ : ℂ) * w ^ S * (1 + (w⁻¹ ^ 2) ^ S) := by
      have hpow_inv : (w⁻¹ ^ 2) ^ S = ((w ^ S)⁻¹) ^ 2 := by
        rw [inv_pow, inv_pow, ← pow_mul, mul_comm 2 S, pow_mul, ← inv_pow]
      rw [hpow_inv]
      field_simp [hwS_ne]
    rw [hrew, norm_mul, norm_mul, norm_inv, norm_ofNat, norm_pow, one_div]
  rw [hprod_T, hT_norm, mul_pow]; ring

private lemma tendstoUniformlyOn_segmentNode_compl {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) {K' : Set ℂ}
    (hK' : IsCompact K') (hsub : K' ⊆ (segment ℝ z₁ z₂)ᶜ) :
    TendstoUniformlyOn
      (fun (S : ℕ) (z : ℂ) ↦
        (∏ k : Fin S, ‖z - fejerNode (segment ℝ z₁ z₂) S k‖) ^ ((S : ℝ)⁻¹))
      (fun z : ℂ ↦ exteriorGreenPotential (segment ℝ z₁ z₂) z)
      atTop K' := by
  classical
  rcases K'.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  let aff : ℂ → ℂ := fun z ↦ (2 * z - (z₁ + z₂)) / (z₂ - z₁)
  let w : ℂ → ℂ := fun z ↦ joukowskyOuterInv (aff z)
  have haff_not : ∀ z ∈ K', aff z ∉ unitSegFejer :=
    fun z hz hmem ↦ hsub hz ((segment_affine_mem_unitSeg_iff' hne).mp hmem)
  have hw_gt : ∀ z ∈ K', 1 < ‖w z‖ := fun z hz ↦
    (one_lt_norm_joukowskyOuterInv_iff (aff z)).mpr (haff_not z hz)
  have hw_ne : ∀ z ∈ K', w z ≠ 0 := fun z _ ↦ joukowskyOuterInv_ne_zero (aff z)
  have haff_cont : ContinuousOn aff K' :=
    (((continuousOn_id.const_mul 2).sub continuousOn_const).div_const (z₂ - z₁))
  have hw_cont : ContinuousOn w K' :=
    differentiableOn_joukowskyOuterInv.continuousOn.comp haff_cont (fun z hz ↦ haff_not z hz)
  have hwinv_cont : ContinuousOn (fun z ↦ ‖(w z)⁻¹‖) K' := (hw_cont.inv₀ hw_ne).norm
  obtain ⟨z_max, hz_max_mem, hz_max⟩ := hK'.exists_isMaxOn hKne hwinv_cont
  set ρ : ℝ := ‖(w z_max)⁻¹‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hw_gt z_max hz_max_mem)
  have hwinv_le : ∀ z ∈ K', ‖(w z)⁻¹‖ ≤ ρ := fun z hz ↦ hz_max hz
  have hsq_le : ∀ z ∈ K', ‖(w z)⁻¹ ^ 2‖ ≤ ρ := fun z hz ↦ by
    rw [norm_pow, sq]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((hwinv_le z hz).trans hρ1.le)).trans
      (hwinv_le z hz)
  have hpow1 := tendstoUniformlyOn_norm_one_add_pow_rpow hρ0 hρ1 hsq_le
  have hPhi_eq : ∀ z ∈ K', exteriorGreenPotential (segment ℝ z₁ z₂) z =
      (‖z₂ - z₁‖ / 4) * ‖w z‖ := fun z hz ↦ by
    rw [exteriorGreenPotential_segment hne z, ite_eq_right (hsub hz),
      invJoukowsky_eq_joukowskyOuterInv (haff_not z hz)]
  have hPhi_cont : ContinuousOn (fun z ↦ (‖z₂ - z₁‖ / 4) * ‖w z‖) K' :=
    continuousOn_const.mul hw_cont.norm
  have hprod_unif : TendstoUniformlyOn
      (fun (S : ℕ) (z : ℂ) ↦
        ((‖z₂ - z₁‖ / 4) * ‖w z‖) * ‖1 + ((w z)⁻¹ ^ 2) ^ S‖ ^ ((S : ℝ)⁻¹))
      (fun z : ℂ ↦ exteriorGreenPotential (segment ℝ z₁ z₂) z) atTop K' := by
    obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hPhi_cont
    set B : ℝ := max M 0 + 1
    have hB_pos : 0 < B := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hpow1 ⊢
    intro ε hε
    filter_upwards [hpow1 (ε / B) (div_pos hε hB_pos)] with S hS z hz
    rw [hPhi_eq z hz, Real.dist_eq, show (‖z₂ - z₁‖ / 4) * ‖w z‖ -
        ((‖z₂ - z₁‖ / 4) * ‖w z‖) * ‖1 + ((w z)⁻¹ ^ 2) ^ S‖ ^ ((S : ℝ)⁻¹) =
        ((‖z₂ - z₁‖ / 4) * ‖w z‖) * (1 - ‖1 + ((w z)⁻¹ ^ 2) ^ S‖ ^ ((S : ℝ)⁻¹)) by ring,
      abs_mul]
    have hbd1 : |(‖z₂ - z₁‖ / 4) * ‖w z‖| ≤ max M 0 :=
      (Real.norm_eq_abs _ ▸ hM z hz).trans (le_max_left M 0)
    have hbd2 : |1 - ‖1 + ((w z)⁻¹ ^ 2) ^ S‖ ^ ((S : ℝ)⁻¹)| < ε / B := by
      simpa [Real.dist_eq] using hS z hz
    have hbd1' : |(‖z₂ - z₁‖ / 4) * ‖w z‖| ≤ B - 1 := by linarith
    have hpos2 : 0 ≤ |1 - ‖1 + ((w z)⁻¹ ^ 2) ^ S‖ ^ ((S : ℝ)⁻¹)| := abs_nonneg _
    calc |(‖z₂ - z₁‖ / 4) * ‖w z‖| * |1 - ‖1 + ((w z)⁻¹ ^ 2) ^ S‖ ^ ((S : ℝ)⁻¹)|
        ≤ (B - 1) * (ε / B) := mul_le_mul hbd1' hbd2.le hpos2 (by linarith [le_max_right M 0])
      _ < B * (ε / B) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hB_pos)
      _ = ε := mul_div_cancel₀ ε hB_pos.ne'
  refine hprod_unif.congr ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS z hz
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  symm
  change (∏ k : Fin S, ‖z - fejerNode (segment ℝ z₁ z₂) S k‖) ^ ((S : ℝ)⁻¹) = _
  rw [prod_norm_sub_fejerNode_segment hne S z, prod_norm_sub_segmentChebyshevNode hne hS,
    Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hS_ne, Real.rpow_one]

/-- **Walsh's theorem (uniform exterior convergence of nodal Fejér polynomials)**: for any
admissible compact domain `K ⊆ ℂ` and any compact subset `K' ⊆ Kᶜ`,
`(‖(Lagrange.nodal (fejerFinset K S) id).eval z‖) ^ (S⁻¹)` converges uniformly on `K'` to
`exteriorGreenPotential K z` as `S → ∞`. -/
theorem tendstoUniformlyOn_norm_nodal_fejerFinset_rpow {K : Set ℂ}
    (hK : IsAdmissibleCompactDomain K) {K' : Set ℂ} (hK' : IsCompact K') (hsub : K' ⊆ Kᶜ) :
    TendstoUniformlyOn
      (fun (S : ℕ) (z : ℂ) ↦
        ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ ((S : ℝ)⁻¹))
      (exteriorGreenPotential K)
      atTop K' := by
  have hsub_unif : TendstoUniformlyOn
      (fun (S : ℕ) (z : ℂ) ↦ (∏ k : Fin S, ‖z - fejerNode K S k‖) ^ ((S : ℝ)⁻¹))
      (exteriorGreenPotential K) atTop K' := by
    rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
    · have ht := tendstoUniformlyOn_jordanNode_compl_closure hD hK' hsub
      refine (ht.congr_right fun z hz ↦ ?_).congr ?_
      · rw [exteriorGreenPotential_of_notMem (hsub hz),
          scaledExteriorConformalMap_closure_of_isJordanDomain hD z, norm_mul, norm_real,
          Real.norm_of_nonneg (logCapacity_nonneg (closure D)),
          logCapacity_closure_eq_exteriorConformalCapacity hD]
      · filter_upwards with S z _
        simp_rw [fejerNode_closure_of_isJordanDomain hD, jordanFejerNode_def]
    · exact tendstoUniformlyOn_segmentNode_compl hne hK' hsub
  refine hsub_unif.congr (Eventually.of_forall fun S z _ ↦ ?_)
  change (∏ k : Fin S, ‖z - fejerNode K S k‖) ^ ((S : ℝ)⁻¹) =
    ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ ((S : ℝ)⁻¹)
  rw [norm_eval_nodal_fejerFinset hK S z]

/-- **Uniform asymptotic multiplicative upper bound on `K` (Walsh's Fejér points)**: for every
admissible compact domain `K` and every `ε > 0`, for all sufficiently large `S` and all `z ∈ K`,
`‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ (S⁻¹) ≤ (1 + ε) * logCapacity K`. -/
theorem eventually_norm_nodal_fejerFinset_rpow_le_mul {K : Set ℂ}
    (hK : IsAdmissibleCompactDomain K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, ∀ z ∈ K,
      ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ ((S : ℝ)⁻¹) ≤
        (1 + ε) * logCapacity K := by
  set c : ℝ := logCapacity K
  have hc_pos : 0 < c := hK.logCapacity_pos
  let U : Set ℂ := {μ : ℂ | exteriorGreenPotential K μ < (1 + ε / 2) * c}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_exteriorGreenPotential hK) continuous_const
  have hKU : K ⊆ U := fun z hz ↦ by
    change exteriorGreenPotential K z < (1 + ε / 2) * c
    rw [exteriorGreenPotential_of_mem hz]
    nlinarith [hc_pos, hε]
  let V : Set ℂ := {μ : ℂ | exteriorGreenPotential K μ ≤ (1 + ε / 2) * c}
  have hV_comp : IsCompact V :=
    isCompact_sublevel_exteriorGreenPotential hK ((1 + ε / 2) * c)
  let Γ : Set ℂ := frontier U
  have hU_sub_V : U ⊆ V := fun w (hw : exteriorGreenPotential K w < (1 + ε / 2) * c) ↦
    le_of_lt hw
  have hΓ_sub_V : Γ ⊆ V := by
    have hV_closed : IsClosed V :=
      isClosed_le (continuous_exteriorGreenPotential hK) continuous_const
    intro z hz
    have hz_clU : z ∈ closure U := hz.1
    exact hV_closed.closure_subset ((closure_mono hU_sub_V) hz_clU)
  have hΓ_comp : IsCompact Γ := hV_comp.of_isClosed_subset isClosed_frontier hΓ_sub_V
  have hΓ_sub_Kc : Γ ⊆ Kᶜ := fun z hz hzK ↦ by
    have hz_int : z ∈ interior U := by rw [hU_open.interior_eq]; exact hKU hzK
    exact hz.2 hz_int
  have htend := tendstoUniformlyOn_norm_nodal_fejerFinset_rpow hK hΓ_comp hΓ_sub_Kc
  rw [Metric.tendstoUniformlyOn_iff] at htend
  have hδ : 0 < (ε / 2) * c := mul_pos (half_pos hε) hc_pos
  filter_upwards [Filter.eventually_ge_atTop 1, htend ((ε / 2) * c) hδ] with S hS hunif z hzK
  have hS_pos : 0 < S := hS
  have hS_real : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  set P := Lagrange.nodal (fejerFinset K S) id
  have hΓ_bound : ∀ w ∈ Γ, ‖P.eval w‖ ≤ ((1 + ε) * c) ^ S := fun w hw ↦ by
    have hw_pot : exteriorGreenPotential K w = (1 + ε / 2) * c := by
      have h1 : exteriorGreenPotential K w ≤ (1 + ε / 2) * c := hΓ_sub_V hw
      have h2 : (1 + ε / 2) * c ≤ exteriorGreenPotential K w := by
        by_contra hlt
        push Not at hlt
        exact hw.2 (by rw [hU_open.interior_eq]; exact hlt)
      linarith
    have hd := hunif w hw
    rw [Real.dist_eq, hw_pot] at hd
    have hrpow : ‖P.eval w‖ ^ ((S : ℝ)⁻¹) ≤ (1 + ε) * c := by linarith [(abs_lt.mp hd).1]
    calc ‖P.eval w‖ = (‖P.eval w‖ ^ ((S : ℝ)⁻¹)) ^ S := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
            inv_mul_cancel₀ hS_real.ne', Real.rpow_one]
      _ ≤ ((1 + ε) * c) ^ S := pow_le_pow_left₀ (by positivity) hrpow S
  have hP_le : ‖P.eval z‖ ≤ ((1 + ε) * c) ^ S :=
    norm_le_of_forall_mem_frontier_norm_le
      (hV_comp.isBounded.subset hU_sub_V)
      ⟨P.differentiable.differentiableOn, P.continuous.continuousOn⟩
      hΓ_bound (subset_closure (hKU hzK))
  calc ‖P.eval z‖ ^ ((S : ℝ)⁻¹) ≤ (((1 + ε) * c) ^ S) ^ ((S : ℝ)⁻¹) :=
        Real.rpow_le_rpow (norm_nonneg _) hP_le (by positivity)
    _ = (1 + ε) * c := Real.pow_rpow_inv_natCast (by positivity) hS_pos.ne'

/-- **Uniform asymptotic additive upper bound on `K` (Walsh's Fejér points)**: for every
admissible compact domain `K` and every `ε > 0`, for all sufficiently large `S` and all `z ∈ K`,
`‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ (S⁻¹) ≤ logCapacity K + ε`. -/
theorem eventually_norm_nodal_fejerFinset_rpow_le_add {K : Set ℂ}
    (hK : IsAdmissibleCompactDomain K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, ∀ z ∈ K,
      ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ ((S : ℝ)⁻¹) ≤ logCapacity K + ε := by
  have hc_pos := hK.logCapacity_pos
  have hev := eventually_norm_nodal_fejerFinset_rpow_le_mul hK (div_pos hε hc_pos)
  filter_upwards [hev] with S hS z hz
  have heq : (1 + ε / logCapacity K) * logCapacity K = logCapacity K + ε := by
    field_simp [hc_pos.ne']
  rw [← heq]
  exact hS z hz

/-- **Pointwise `limsup` bound at Fejér points**: for every admissible compact domain `K`,
every `z ∈ K`, and `limsup` along `atTop`,
`limsup_{S → ∞} ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ (S⁻¹) ≤ logCapacity K`. -/
theorem limsup_norm_nodal_fejerFinset_rpow_le {K : Set ℂ} (hK : IsAdmissibleCompactDomain K)
    {z : ℂ} (hz : z ∈ K) :
    Filter.limsup (fun S : ℕ ↦ ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ ((S : ℝ)⁻¹))
      atTop ≤ logCapacity K := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun S : ℕ ↦ ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ ((S : ℝ)⁻¹)) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0)
      (fun S ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun S : ℕ ↦ ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ ((S : ℝ)⁻¹)) := by
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp
      (eventually_norm_nodal_fejerFinset_rpow_le_add hK one_pos)
    exact ⟨logCapacity K + 1, Filter.eventually_map.mpr
      (Filter.eventually_atTop.mpr ⟨S₀, fun S hS ↦ hS₀ S hS z hz⟩)⟩
  refine (Filter.limsup_le_iff hcob hbdd).mpr fun b hb ↦ ?_
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp
    (eventually_norm_nodal_fejerFinset_rpow_le_add hK (half_pos (sub_pos.mpr hb)))
  refine Filter.eventually_atTop.mpr ⟨S₀, fun S hS ↦ ?_⟩
  have hle := hS₀ S hS z hz
  linarith [hle]

/-- **Walsh's theorem off the boundary (`(frontier K)ᶜ`)**: for any admissible compact domain
`K ⊆ ℂ` and any compact subset `K' ⊆ (frontier K)ᶜ` (including both interior and exterior compact
subsets), `(‖(Lagrange.nodal (fejerFinset K S) id).eval z‖) ^ (S⁻¹)` converges uniformly on `K'` to
`exteriorGreenPotential K z` as `S → ∞`. -/
theorem tendstoUniformlyOn_norm_nodal_fejerFinset_rpow_compl_frontier {K : Set ℂ}
    (hK : IsAdmissibleCompactDomain K) {K' : Set ℂ} (hK' : IsCompact K')
    (hsub : K' ⊆ (frontier K)ᶜ) :
    TendstoUniformlyOn
      (fun (S : ℕ) (z : ℂ) ↦
        ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ ((S : ℝ)⁻¹))
      (exteriorGreenPotential K)
      atTop K' := by
  rcases hK with ⟨D, hD, rfl⟩ | ⟨z₁, z₂, hne, rfl⟩
  · have hK_adm : IsAdmissibleCompactDomain (closure D) := Or.inl ⟨D, hD, rfl⟩
    rw [frontier_closure_of_isJordanDomain hD] at hsub
    let K₁ : Set ℂ := K' ∩ closure D
    let K₂ : Set ℂ := K' ∩ Dᶜ
    have hK₁_comp : IsCompact K₁ := hK'.inter_right isClosed_closure
    have hK₂_comp : IsCompact K₂ := hK'.inter_right hD.isOpen.isClosed_compl
    have hK₁_sub_D : K₁ ⊆ D := fun z ⟨hzK', hzcl⟩ ↦ by
      by_contra hzD
      exact hsub hzK' (by rw [frontier, hD.isOpen.interior_eq]; exact ⟨hzcl, hzD⟩)
    have hK₂_sub_compl : K₂ ⊆ (closure D)ᶜ := fun z ⟨hzK', hzD⟩ hzcl ↦
      hsub hzK' (by rw [frontier, hD.isOpen.interior_eq]; exact ⟨hzcl, hzD⟩)
    have hK'_eq : K' = K₁ ∪ K₂ := by
      ext z; constructor
      · intro hz
        by_cases hzD : z ∈ D
        · exact Or.inl ⟨hz, subset_closure hzD⟩
        · exact Or.inr ⟨hz, hzD⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have ht₁_raw := tendstoUniformlyOn_jordanNode_interior hD hK₁_comp hK₁_sub_D
    have ht₁ : TendstoUniformlyOn
        (fun (S : ℕ) (z : ℂ) ↦
          ‖(Lagrange.nodal (fejerFinset (closure D) S) id).eval z‖ ^ ((S : ℝ)⁻¹))
        (exteriorGreenPotential (closure D)) atTop K₁ := by
      refine (ht₁_raw.congr_right fun z hz ↦ ?_).congr (Eventually.of_forall fun S z _ ↦ ?_)
      · rw [exteriorGreenPotential_of_mem hz.2,
          logCapacity_closure_eq_exteriorConformalCapacity hD]
      · simp_rw [← jordanFejerNode_def, ← fejerNode_closure_of_isJordanDomain hD]
        change (∏ k : Fin S, ‖z - fejerNode (closure D) S k‖) ^ ((S : ℝ)⁻¹) = _
        rw [norm_eval_nodal_fejerFinset hK_adm S z]
    have ht₂ := tendstoUniformlyOn_norm_nodal_fejerFinset_rpow hK_adm hK₂_comp hK₂_sub_compl
    rw [hK'_eq, Metric.tendstoUniformlyOn_iff]
    rw [Metric.tendstoUniformlyOn_iff] at ht₁ ht₂
    intro ε hε
    filter_upwards [ht₁ ε hε, ht₂ ε hε] with S hS₁ hS₂ z hz
    exact hz.elim (hS₁ z) (hS₂ z)
  · rw [frontier_segment_eq_self] at hsub
    exact tendstoUniformlyOn_norm_nodal_fejerFinset_rpow (Or.inr ⟨z₁, z₂, hne, rfl⟩) hK' hsub

/-- **Uniform global compact upper bound (Walsh's Fejér points)**: for every admissible compact
domain `K ⊆ ℂ`, every compact subset `E ⊆ ℂ`, and every `ε > 0`, eventually as `S → ∞` one has
`‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ (S⁻¹) ≤ (1 + ε) * exteriorGreenPotential K z`
for all `z ∈ E`. -/
theorem eventually_norm_nodal_fejerFinset_rpow_le_exteriorGreenPotential {K : Set ℂ}
    (hK : IsAdmissibleCompactDomain K) {E : Set ℂ} (hE : IsCompact E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, ∀ z ∈ E,
      ‖(Lagrange.nodal (fejerFinset K S) id).eval z‖ ^ ((S : ℝ)⁻¹) ≤
        (1 + ε) * exteriorGreenPotential K z := by
  set c : ℝ := logCapacity K
  have hc_pos : 0 < c := hK.logCapacity_pos
  set δ : ℝ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_le_div : δ ≤ ε / 3 := min_le_left _ _
  have hδ_sq_le : (1 + δ) * (1 + δ) ≤ 1 + ε := by nlinarith
  let U : Set ℂ := {μ : ℂ | exteriorGreenPotential K μ < (1 + δ) * c}
  have hU_open : IsOpen U := isOpen_lt (continuous_exteriorGreenPotential hK) continuous_const
  let V : Set ℂ := {μ : ℂ | exteriorGreenPotential K μ ≤ (1 + δ) * c}
  have hV_comp : IsCompact V := isCompact_sublevel_exteriorGreenPotential hK ((1 + δ) * c)
  have hU_sub_V : U ⊆ V := fun _ (hw : exteriorGreenPotential K _ < (1 + δ) * c) ↦ hw.le
  let Γ : Set ℂ := frontier U
  have hΓ_sub_V : Γ ⊆ V := fun z hz ↦
    (isClosed_le (continuous_exteriorGreenPotential hK) continuous_const).closure_subset
      ((closure_mono hU_sub_V) hz.1)
  have hΓ_comp : IsCompact Γ := hV_comp.of_isClosed_subset isClosed_frontier hΓ_sub_V
  have hKU : K ⊆ U := fun z hz ↦ by
    change exteriorGreenPotential K z < (1 + δ) * c
    rw [exteriorGreenPotential_of_mem hz]
    nlinarith
  have hΓ_sub_Kc : Γ ⊆ Kᶜ := fun z hz hzK ↦ hz.2 (by rw [hU_open.interior_eq]; exact hKU hzK)
  let E₂ : Set ℂ := E ∩ Uᶜ
  have hE₂_comp : IsCompact E₂ := hE.inter_right hU_open.isClosed_compl
  have hE₂_sub_Kc : E₂ ⊆ Kᶜ := fun z ⟨_, hzU⟩ hzK ↦ hzU (hKU hzK)
  have htend_Γ := tendstoUniformlyOn_norm_nodal_fejerFinset_rpow hK hΓ_comp hΓ_sub_Kc
  have htend_E₂ := tendstoUniformlyOn_norm_nodal_fejerFinset_rpow hK hE₂_comp hE₂_sub_Kc
  rw [Metric.tendstoUniformlyOn_iff] at htend_Γ htend_E₂
  filter_upwards [Filter.eventually_ge_atTop 1,
    htend_Γ (δ * (1 + δ) * c) (by positivity),
    htend_E₂ (ε * c) (mul_pos hε hc_pos)] with S hS hunif_Γ hunif_E₂ z hzE
  have hS_pos : 0 < S := hS
  have hS_real : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hc_le_pot : c ≤ exteriorGreenPotential K z := logCapacity_le_exteriorGreenPotential hK z
  set P := Lagrange.nodal (fejerFinset K S) id
  by_cases hzU : z ∈ U
  · have hΓ_bound : ∀ w ∈ Γ, ‖P.eval w‖ ≤ ((1 + ε) * c) ^ S := fun w hw ↦ by
      have hw_pot : exteriorGreenPotential K w = (1 + δ) * c := by
        have h1 : exteriorGreenPotential K w ≤ (1 + δ) * c := hΓ_sub_V hw
        have h2 : (1 + δ) * c ≤ exteriorGreenPotential K w := by
          by_contra hlt
          push Not at hlt
          exact hw.2 (by rw [hU_open.interior_eq]; exact hlt)
        linarith
      have hd := hunif_Γ w hw
      rw [Real.dist_eq, hw_pot] at hd
      have hrpow : ‖P.eval w‖ ^ ((S : ℝ)⁻¹) ≤ (1 + ε) * c := by
        have hlt1 := (abs_lt.mp hd).1
        nlinarith
      calc ‖P.eval w‖ = (‖P.eval w‖ ^ ((S : ℝ)⁻¹)) ^ S := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
              inv_mul_cancel₀ hS_real.ne', Real.rpow_one]
        _ ≤ ((1 + ε) * c) ^ S := pow_le_pow_left₀ (by positivity) hrpow S
    have hP_le : ‖P.eval z‖ ≤ ((1 + ε) * c) ^ S :=
      norm_le_of_forall_mem_frontier_norm_le
        (hV_comp.isBounded.subset hU_sub_V)
        ⟨P.differentiable.differentiableOn, P.continuous.continuousOn⟩
        hΓ_bound (subset_closure hzU)
    calc ‖P.eval z‖ ^ ((S : ℝ)⁻¹) ≤ (((1 + ε) * c) ^ S) ^ ((S : ℝ)⁻¹) :=
          Real.rpow_le_rpow (norm_nonneg _) hP_le (by positivity)
      _ = (1 + ε) * c := Real.pow_rpow_inv_natCast (by positivity) hS_pos.ne'
      _ ≤ (1 + ε) * exteriorGreenPotential K z := by gcongr
  · have hd := hunif_E₂ z ⟨hzE, hzU⟩
    rw [Real.dist_eq] at hd
    have hlt1 := (abs_lt.mp hd).1
    nlinarith

/-- On the closed unit disc `Metric.closedBall (0 : ℂ) 1`, the canonical Fejér nodes are the `S`-th
roots of unity `exp (2 π i k / S)`. -/
@[simp, grind =]
theorem fejerNode_closedBall_zero_one (S : ℕ) (k : Fin S) :
    fejerNode (Metric.closedBall (0 : ℂ) 1) S k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ)) := by
  have hD : TauCeti.IsJordanDomain (Metric.ball (0 : ℂ) 1) :=
    TauCeti.isJordanDomain_ball 0 one_pos
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball 0 one_ne_zero
  rw [← hcl, fejerNode_closure_of_isJordanDomain hD, jordanFejerNode_def]
  set ζ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ))
  have hζ_sphere : ζ ∈ sphere (0 : ℂ) 1 := by
    have hζ : ζ = circleMap 0 1 ((k : ℝ) * (2 * Real.pi) / (S : ℝ)) := by
      simp only [ζ, circleMap, zero_add, ofReal_one, one_mul, ofReal_div, ofReal_mul,
        ofReal_natCast, ofReal_ofNat]
      congr 1; ring
    rw [hζ]; exact circleMap_mem_sphere 0 zero_le_one _
  have hζ_compl : ζ ∈ (Metric.ball (0 : ℂ) 1)ᶜ := by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_sphere_zero_iff_norm.mp hζ_sphere]
  have hid := eqOn_exteriorConformalMap hD isNormalizedExteriorConformal_id_unitBall hζ_compl
  have hinv := exteriorConformalInv_leftInvOn hD hζ_compl
  rwa [← hid] at hinv

/-- On the closed unit disc `Metric.closedBall (0 : ℂ) 1`, for every `S ≥ 1` the nodal polynomial of
`fejerFinset (closedBall 0 1) S` is `X ^ S - 1`. -/
@[simp, grind =]
theorem nodal_fejerFinset_closedBall_zero_one {S : ℕ} (hS : 1 ≤ S) :
    Lagrange.nodal (fejerFinset (Metric.closedBall (0 : ℂ) 1) S) id = X ^ S - 1 := by
  have hK : IsAdmissibleCompactDomain (Metric.closedBall (0 : ℂ) 1) :=
    isAdmissibleCompactDomain_closedBall 0 one_pos
  rw [nodal_fejerFinset_eq_prod hK S]
  simp_rw [fejerNode_closedBall_zero_one]
  set ζ : Fin S → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ))
  have hmon_rhs : (X ^ S - 1 : ℂ[X]).Monic := monic_X_pow_sub_C 1 (by omega)
  have hdeg_rhs : (X ^ S - 1 : ℂ[X]).degree = S := degree_X_pow_sub_C (by omega) 1
  change Lagrange.nodal Finset.univ ζ = X ^ S - 1
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ
    (unitRoot_injOn_fin S).injOn ?_ ?_ ?_ fun k _ ↦ ?_
  · simp
  · rw [Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin, hdeg_rhs]
  · rw [Lagrange.nodal_monic.leadingCoeff, hmon_rhs.leadingCoeff]
  · change (Lagrange.nodal Finset.univ ζ).eval (ζ k) = (X ^ S - 1 : ℂ[X]).eval (ζ k)
    rw [Lagrange.eval_nodal_at_node (Finset.mem_univ k), eval_sub, eval_pow, eval_X, eval_one]
    have hpow : (ζ k) ^ S = 1 := by
      have hS_ne : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp_arg : (S : ℂ) * (2 * (Real.pi : ℂ) * I * (k : ℂ) / (S : ℂ)) =
          (k.val : ℂ) * (2 * (Real.pi : ℂ) * I) := by field_simp [hS_ne]
      dsimp only [ζ]
      rw [← exp_natCast_mul, hexp_arg]
      exact Complex.exp_nat_mul_two_pi_mul_I k.val
    rw [hpow, sub_self]

/-- **Existence of Walsh's Fejér points**: for every admissible compact domain `K ⊆ ℂ`, there
exists a sequence `F : ℕ → Finset ℂ` with `(F S).card = S`, `↑(F S) ⊆ frontier K` (hence
`↑(F S) ⊆ K`), uniform root-asymptotic convergence
`(‖(Lagrange.nodal (F S) id).eval z‖) ^ (S⁻¹) → exteriorGreenPotential K z` on every compact
subset `K' ⊆ (frontier K)ᶜ` (hence also on every compact subset of `Kᶜ`), and uniform global upper
bound `(1 + ε) * exteriorGreenPotential K z` on every compact subset `E ⊆ ℂ` for large `S`. -/
theorem exists_fejerPoints {K : Set ℂ} (hK : IsAdmissibleCompactDomain K) :
    ∃ F : ℕ → Finset ℂ,
      (∀ S : ℕ, (F S).card = S) ∧
      (∀ S : ℕ, ↑(F S) ⊆ frontier K) ∧
      (∀ K' : Set ℂ, IsCompact K' → K' ⊆ (frontier K)ᶜ →
        TendstoUniformlyOn
          (fun (S : ℕ) (z : ℂ) ↦ ‖(Lagrange.nodal (F S) id).eval z‖ ^ ((S : ℝ)⁻¹))
          (exteriorGreenPotential K) atTop K') ∧
      (∀ E : Set ℂ, IsCompact E → ∀ ε : ℝ, 0 < ε → ∀ᶠ S : ℕ in atTop, ∀ z ∈ E,
        ‖(Lagrange.nodal (F S) id).eval z‖ ^ ((S : ℝ)⁻¹) ≤
          (1 + ε) * exteriorGreenPotential K z) :=
  ⟨fejerFinset K,
    card_fejerFinset hK,
    fejerFinset_subset_frontier hK,
    fun _ hK' hsub ↦ tendstoUniformlyOn_norm_nodal_fejerFinset_rpow_compl_frontier hK hK' hsub,
    fun _ hE _ hε ↦ eventually_norm_nodal_fejerFinset_rpow_le_exteriorGreenPotential hK hE hε⟩

end FejerPoints

end Complex
