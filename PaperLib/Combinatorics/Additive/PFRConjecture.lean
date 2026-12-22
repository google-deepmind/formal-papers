module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.Additive.ETransformRegularization
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Polynomial Freiman--Ruzsa Conjectures over `ℤ` and `𝔽₂` and Sanders--Konyagin Bounds

This module formalizes the canonical open-conjecture predicates for the Polynomial
Freiman--Ruzsa (PFR) problem over `ℤ` and over `𝔽₂`, together with their standard
equivalences and the unconditional Sanders--Konyagin quasi-polynomial covering bounds over
`𝔽₂` proved purely under standard Lean axioms:

1. **Real affine dimension of integer subsets**: `Finset.realAffineDim A` for finite
   `A ⊆ Fin D → ℤ`, its difference-span characterization
   (`Finset.realAffineDim_eq_finrank_span_sub`), translation invariance, and behavior under
   additive homomorphisms.
2. **Weak PFR conjecture over `ℤ`**: `Finset.WeakPFRIntConjecture` and equivalence with its
   `2 ≤ K` formulation (`Finset.weakPFRIntConjecture_iff_two_le`).
3. **PFR covering exponents and conjecture over `𝔽₂`**: `Finset.HasF2PFRCoveringExponent`,
   `Finset.F2PFRConjecture`, the `2 ≤ K` and polynomial `C * K ^ C` equivalences, and
   monotonicity in `c ≥ 0`.
4. **Unconditional Sanders--Konyagin bounds and witnesses**:
   `Finset.hasF2PFRCoveringExponent_of_three_lt` (`c > 3`),
   `Finset.hasF2PFRCoveringExponent_four` (`c = 4`),
   `Finset.realAffineDim_stdBasis_fin_two`, and
   `Finset.exists_punctured_f2_needs_two_cosets`.

## Main declarations

* `Finset.realAffineDim`, `Finset.realAffineDim_def`,
  `Finset.realAffineDim_eq_finrank_span_sub`, `Finset.realAffineDim_empty`,
  `Finset.realAffineDim_singleton`, `Finset.realAffineDim_le_dim`,
  `Finset.realAffineDim_mono`, `Finset.realAffineDim_vadd`,
  `Finset.realAffineDim_image_addMonoidHom_le`,
  `Finset.realAffineDim_image_addMonoidHom_of_injective`,
  `Finset.realAffineDim_stdBasis_fin_two`: real affine dimension API and witness.
* `Finset.WeakPFRIntConjecture`, `Finset.weakPFRIntConjecture_def`,
  `Finset.weakPFRIntConjecture_iff_two_le`: Weak PFR conjecture over `ℤ`.
* `Finset.HasF2PFRCoveringExponent`, `Finset.hasF2PFRCoveringExponent_def`,
  `Finset.F2PFRConjecture`, `Finset.f2PFRConjecture_def`,
  `Finset.hasF2PFRCoveringExponent_iff_two_le`, `Finset.f2PFRConjecture_iff_poly`,
  `Finset.HasF2PFRCoveringExponent.mono`: PFR covering exponents and conjecture over `𝔽₂`.
* `Finset.hasF2PFRCoveringExponent_of_three_lt`, `Finset.hasF2PFRCoveringExponent_four`,
  `Finset.exists_punctured_f2_needs_two_cosets`: unconditional Sanders--Konyagin covering
  theorems and punctured-cube sharpness witness.

## References

* Ben Green, Freddie Manners, Terence Tao, *Sumsets and entropy revisited*, arXiv:2306.13403
  (2023) (source licensed under CC BY 4.0).
-/

open scoped BigOperators Pointwise

namespace Finset

/-! ### Section 1: Real affine dimension of finite subsets of `ℤᴰ` -/

section RealAffineDim

/-- The real affine dimension of a finite subset `A ⊆ Fin D → ℤ`, defined as the `ℝ`-dimension
of the direction space `vectorSpan ℝ` of the real image of `A`. -/
@[expose] public noncomputable def realAffineDim {D : ℕ} (A : Finset (Fin D → ℤ)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ
    (Set.image (fun x : Fin D → ℤ ↦ fun i : Fin D ↦ (x i : ℝ)) (A : Set (Fin D → ℤ))))

/-- Definitional unfolding of `Finset.realAffineDim`. -/
public theorem realAffineDim_def {D : ℕ} (A : Finset (Fin D → ℤ)) :
    realAffineDim A = Module.finrank ℝ (vectorSpan ℝ
      (Set.image (fun x : Fin D → ℤ ↦ fun i : Fin D ↦ (x i : ℝ)) (A : Set (Fin D → ℤ)))) :=
  rfl

private lemma vectorSpan_image_intCast_eq_span_sub {D : ℕ} (A : Finset (Fin D → ℤ)) :
    vectorSpan ℝ ((fun x : Fin D → ℤ ↦ fun i : Fin D ↦ (x i : ℝ)) '' (A : Set (Fin D → ℤ))) =
      Submodule.span ℝ ((fun x : Fin D → ℤ ↦ fun i : Fin D ↦ (x i : ℝ)) ''
        ((A - A : Finset (Fin D → ℤ)) : Set (Fin D → ℤ))) := by
  rw [vectorSpan_def]; congr 1; ext v
  simp only [Set.mem_vsub, Set.mem_image, mem_coe, mem_sub, vsub_eq_sub]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by ext i; simp⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨fun i ↦ (a i : ℝ), ⟨a, ha, rfl⟩, fun i ↦ (b i : ℝ), ⟨b, hb, rfl⟩, by ext i; simp⟩

/-- The real affine dimension of `A ⊆ Fin D → ℤ` equals the `ℝ`-dimension of the linear span of
the difference set `A - A` embedded in `Fin D → ℝ`. -/
public theorem realAffineDim_eq_finrank_span_sub {D : ℕ} (A : Finset (Fin D → ℤ)) :
    realAffineDim A = Module.finrank ℝ (Submodule.span ℝ
      ((fun x : Fin D → ℤ ↦ fun i : Fin D ↦ (x i : ℝ)) ''
        ((A - A : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)))) := by
  rw [realAffineDim_def, vectorSpan_image_intCast_eq_span_sub]

@[simp, grind =]
public theorem realAffineDim_empty {D : ℕ} : realAffineDim (∅ : Finset (Fin D → ℤ)) = 0 := by
  rw [realAffineDim_def, coe_empty, Set.image_empty, vectorSpan_empty, finrank_bot]

@[simp, grind =]
public theorem realAffineDim_singleton {D : ℕ} (a : Fin D → ℤ) :
    realAffineDim ({a} : Finset (Fin D → ℤ)) = 0 := by
  rw [realAffineDim_def, coe_singleton, Set.image_singleton, vectorSpan_singleton, finrank_bot]

/-- The real affine dimension of any finite subset of `Fin D → ℤ` is at most the ambient
dimension `D`. -/
public theorem realAffineDim_le_dim {D : ℕ} (A : Finset (Fin D → ℤ)) : realAffineDim A ≤ D :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)

/-- Real affine dimension is monotone with respect to subset inclusion. -/
public theorem realAffineDim_mono {D : ℕ} {A B : Finset (Fin D → ℤ)} (hAB : A ⊆ B) :
    realAffineDim A ≤ realAffineDim B :=
  Submodule.finrank_mono (vectorSpan_mono ℝ (Set.image_mono (coe_subset.mpr hAB)))

/-- Real affine dimension is invariant under translation. -/
@[simp, grind =]
public theorem realAffineDim_vadd {D : ℕ} (x : Fin D → ℤ) (A : Finset (Fin D → ℤ)) :
    realAffineDim (x +ᵥ A) = realAffineDim A := by
  rw [realAffineDim_eq_finrank_span_sub, realAffineDim_eq_finrank_span_sub]
  have hsub : (x +ᵥ A) - (x +ᵥ A) = A - A := by
    ext z; simp only [mem_sub, mem_vadd_finset, vadd_eq_add]; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a, ha, b, hb, by abel⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨x + a, ⟨a, ha, rfl⟩, x + b, ⟨b, hb, rfl⟩, by abel⟩
  rw [hsub]

private def extendAddHom {D' D : ℕ} (R : Type*) [Semiring R] [IntCast R]
    (φ : (Fin D' → ℤ) →+ (Fin D → ℤ)) : (Fin D' → R) →ₗ[R] (Fin D → R) where
  toFun v i := ∑ j : Fin D', v j * (φ (Pi.single j 1) i : R)
  map_add' u v := by ext i; simp [add_mul, sum_add_distrib]
  map_smul' c v := by ext i; simp [mul_sum, mul_assoc]

private lemma extendAddHom_intCast {D' D : ℕ} (R : Type*) [Ring R]
    (φ : (Fin D' → ℤ) →+ (Fin D → ℤ)) (x : Fin D' → ℤ) :
    extendAddHom R φ (fun j ↦ (x j : R)) = fun i ↦ (φ x i : R) := by
  have hx : x = ∑ j : Fin D', x j • Pi.single j (1 : ℤ) := by ext k; simp [Pi.single_apply]
  ext i; conv_rhs => rw [hx]; rw [map_sum]
  simp only [extendAddHom, LinearMap.coe_mk, AddHom.coe_mk, map_zsmul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]

private lemma vectorSpan_image_addMonoidHom {D' D : ℕ} (φ : (Fin D' → ℤ) →+ (Fin D → ℤ))
    (A : Finset (Fin D' → ℤ)) :
    vectorSpan ℝ ((fun x : Fin D → ℤ ↦ fun i : Fin D ↦ (x i : ℝ)) ''
        ((A.image φ : Finset (Fin D → ℤ)) : Set (Fin D → ℤ))) =
      Submodule.map (extendAddHom ℝ φ) (vectorSpan ℝ
        ((fun x : Fin D' → ℤ ↦ fun i : Fin D' ↦ (x i : ℝ)) '' (A : Set (Fin D' → ℤ)))) := by
  rw [vectorSpan_image_intCast_eq_span_sub, vectorSpan_image_intCast_eq_span_sub,
    Submodule.map_span]
  congr 1; ext v; simp only [Set.mem_image, mem_coe, mem_sub, mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨a - b, ⟨a, ha, b, hb, rfl⟩, rfl⟩, by rw [extendAddHom_intCast ℝ φ, map_sub]⟩
  · rintro ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩, rfl⟩
    exact ⟨φ (a - b), ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, (map_sub φ a b).symm⟩,
      (extendAddHom_intCast ℝ φ (a - b)).symm⟩

/-- An additive homomorphism `φ : (Fin D' → ℤ) →+ (Fin D → ℤ)` cannot increase real affine
dimension. -/
public theorem realAffineDim_image_addMonoidHom_le {D' D : ℕ} (φ : (Fin D' → ℤ) →+ (Fin D → ℤ))
    (A : Finset (Fin D' → ℤ)) :
    realAffineDim (A.image φ) ≤ realAffineDim A := by
  rw [realAffineDim_def, realAffineDim_def, vectorSpan_image_addMonoidHom]
  exact Submodule.finrank_map_le (extendAddHom ℝ φ) _

private lemma extendAddHom_rat_injective {D' D : ℕ} {φ : (Fin D' → ℤ) →+ (Fin D → ℤ)}
    (hφ : Function.Injective φ) :
    Function.Injective (extendAddHom ℚ φ) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  let N : ℕ := ∏ j : Fin D', (q j).den
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (q j).pos).ne'
  let z : Fin D' → ℤ := fun j ↦ (q j).num * ((N / (q j).den : ℕ) : ℤ)
  have hz_cast : (fun j ↦ (z j : ℚ)) = (N : ℚ) • q := by
    ext j
    have hdvd : (q j).den ∣ N := Finset.dvd_prod_of_mem _ (mem_univ j)
    have hden_ne : ((q j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q j).pos.ne'
    have hmul : ((N / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) = (N : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    simp only [z, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    calc ((q j).num : ℚ) * ((N / (q j).den : ℕ) : ℚ)
        = ((q j).num : ℚ) / ((q j).den : ℚ) *
            (((N / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ)) := by field_simp [hden_ne]
      _ = (N : ℚ) * q j := by rw [Rat.num_div_den, hmul, mul_comm]
  have hφz_rat : (fun i ↦ (φ z i : ℚ)) = 0 := by
    rw [← extendAddHom_intCast ℚ φ z, hz_cast, map_smul, hq, smul_zero]
  have hφz : φ z = 0 := by
    ext i; exact Int.cast_injective (α := ℚ) (by simpa using congrFun hφz_rat i)
  have hz0 : z = 0 := hφ (hφz.trans (map_zero φ).symm)
  ext j; exact (mul_eq_zero.mp (by simpa [hz0] using (congrFun hz_cast j).symm)).resolve_left hN_ne

/-- An injective additive homomorphism `φ : (Fin D' → ℤ) →+ (Fin D → ℤ)` preserves real affine
dimension. -/
public theorem realAffineDim_image_addMonoidHom_of_injective {D' D : ℕ}
    {φ : (Fin D' → ℤ) →+ (Fin D → ℤ)} (hφ : Function.Injective φ)
    (A : Finset (Fin D' → ℤ)) :
    realAffineDim (A.image φ) = realAffineDim A := by
  refine le_antisymm (realAffineDim_image_addMonoidHom_le φ A) ?_
  have hker : LinearMap.ker (extendAddHom ℚ φ) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (extendAddHom_rat_injective hφ)
  obtain ⟨Rℚ, hRℚ⟩ := (extendAddHom ℚ φ).exists_leftInverse_of_injective hker
  let Rℝ : (Fin D → ℝ) →ₗ[ℝ] (Fin D' → ℝ) :=
    { toFun := fun w k ↦ ∑ i : Fin D, w i * (Rℚ (Pi.single i 1) k : ℝ)
      map_add' := fun u v ↦ by ext k; simp [add_mul, sum_add_distrib]
      map_smul' := fun c w ↦ by ext k; simp [mul_sum, mul_assoc] }
  have hRℝ_rat : ∀ u : Fin D → ℚ, Rℝ (fun i ↦ (u i : ℝ)) = fun k ↦ (Rℚ u k : ℝ) := fun u ↦ by
    have hu : u = ∑ i : Fin D, u i • Pi.single i (1 : ℚ) := by ext m; simp [Pi.single_apply]
    ext k; conv_rhs => rw [hu]; rw [map_sum]
    simp only [Rℝ, LinearMap.coe_mk, AddHom.coe_mk, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
  have hcomp : Rℝ.comp (extendAddHom ℝ φ) = LinearMap.id := by
    apply LinearMap.ext; intro v
    have hv : v = ∑ j : Fin D', v j • Pi.single j (1 : ℝ) := by ext m; simp [Pi.single_apply]
    rw [hv, map_sum, LinearMap.id_apply]; refine sum_congr rfl fun j _ ↦ ?_; rw [map_smul]; congr 1
    have hL : extendAddHom ℝ φ (Pi.single j (1 : ℝ)) =
        fun i ↦ ((extendAddHom ℚ φ (Pi.single j (1 : ℚ)) i : ℚ) : ℝ) := by
      ext i; simp [extendAddHom, Pi.single_apply]
    have hRL : Rℚ (extendAddHom ℚ φ (Pi.single j (1 : ℚ))) = Pi.single j (1 : ℚ) :=
      LinearMap.congr_fun hRℚ (Pi.single j (1 : ℚ))
    change Rℝ (extendAddHom ℝ φ (Pi.single j (1 : ℝ))) = Pi.single j (1 : ℝ)
    rw [hL, hRℝ_rat, hRL]; ext k; by_cases hkj : k = j <;> simp [hkj]
  rw [realAffineDim_def, realAffineDim_def, vectorSpan_image_addMonoidHom]
  set W := vectorSpan ℝ
    ((fun x : Fin D' → ℤ ↦ fun i : Fin D' ↦ (x i : ℝ)) '' (A : Set (Fin D' → ℤ)))
  have hmap_back : Submodule.map Rℝ (Submodule.map (extendAddHom ℝ φ) W) = W := by
    rw [← Submodule.map_comp, hcomp, Submodule.map_id]
  calc
    Module.finrank ℝ W = Module.finrank ℝ (Submodule.map Rℝ (Submodule.map (extendAddHom ℝ φ) W)) :=
      by rw [hmap_back]
    _ ≤ Module.finrank ℝ (Submodule.map (extendAddHom ℝ φ) W) := Submodule.finrank_map_le Rℝ _

/-- Concrete witness in `ℤ²`: `{0, (1, 0), (0, 1)}` has real affine dimension `2`. -/
public theorem realAffineDim_stdBasis_fin_two :
    realAffineDim ({0, ![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)) = 2 := by
  let A : Finset (Fin 2 → ℤ) := {0, ![1, 0], ![0, 1]}
  let ι : (Fin 2 → ℤ) → (Fin 2 → ℝ) := fun x i ↦ (x i : ℝ)
  have htop : vectorSpan ℝ (ι '' (A : Set (Fin 2 → ℤ))) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have h0 : ι 0 ∈ ι '' (A : Set (Fin 2 → ℤ)) := ⟨0, by simp [A], rfl⟩
    have h1 : ι ![1, 0] ∈ ι '' (A : Set (Fin 2 → ℤ)) := ⟨![1, 0], by simp [A], rfl⟩
    have h2 : ι ![0, 1] ∈ ι '' (A : Set (Fin 2 → ℤ)) := ⟨![0, 1], by simp [A], rfl⟩
    have hv : v = v 0 • (ι ![1, 0] -ᵥ ι 0) + v 1 • (ι ![0, 1] -ᵥ ι 0) := by
      ext i; fin_cases i <;> simp [ι, vsub_eq_sub]
    rw [hv]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ h1 h0))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ h2 h0))
  rw [realAffineDim_def]
  change Module.finrank ℝ (vectorSpan ℝ (ι '' (A : Set (Fin 2 → ℤ)))) = 2
  rw [htop, finrank_top, Module.finrank_fin_fun]

end RealAffineDim

/-! ### Section 2: Weak Polynomial Freiman--Ruzsa conjecture over `ℤ` -/

section WeakPFRInt

private lemma two_mul_card_sub_one_le_card_add_int {D : ℕ} {A : Finset (Fin D → ℤ)}
    (hA : A.Nonempty) : 2 * #A - 1 ≤ #(A + A) := by
  classical
  let B : Finset (Lex (Fin D → ℤ)) := A.image toLex
  have hB : B.Nonempty := hA.image toLex
  have hB_card : #B = #A := card_image_of_injective A toLex.injective
  have hBB_card : #(B + B) = #(A + A) := by
    have hEq : B + B = (A + A).image toLex := by
      ext z; simp only [B, mem_add, mem_image]; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨toLex a, ⟨a, ha, rfl⟩, toLex b, ⟨b, hb, rfl⟩, rfl⟩
    rw [hEq, card_image_of_injective (A + A) toLex.injective]
  let m : Lex (Fin D → ℤ) := B.min' hB; let M : Lex (Fin D → ℤ) := B.max' hB
  let S₁ : Finset (Lex (Fin D → ℤ)) := B.image (m + ·)
  let S₂ : Finset (Lex (Fin D → ℤ)) := B.image (· + M)
  have hS₁_card : #S₁ = #B := card_image_of_injective B (add_right_injective m)
  have hS₂_card : #S₂ = #B := card_image_of_injective B (add_left_injective M)
  have hunion_sub : S₁ ∪ S₂ ⊆ B + B := union_subset
    (fun z hz ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; exact add_mem_add (min'_mem B hB) hx)
    (fun z hz ↦ by obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; exact add_mem_add hy (max'_mem B hB))
  have hinter_sub : S₁ ∩ S₂ ⊆ {m + M} := by
    intro z hz; rw [mem_inter] at hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz.1; obtain ⟨y, hy, hyM⟩ := mem_image.mp hz.2
    have hyx : y + x = m + x := le_antisymm
      ((add_le_add_right (le_max' B x hx) y).trans_eq hyM) (add_le_add_left (min'_le B y hy) x)
    simp [add_left_cancel (hyx.trans hyM.symm)]
  have hcard_inter : #(S₁ ∩ S₂) ≤ 1 := (card_le_card hinter_sub).trans (by simp)
  have hsum : #S₁ + #S₂ = #(S₁ ∪ S₂) + #(S₁ ∩ S₂) := (card_union_add_card_inter S₁ S₂).symm
  have hunion_le : #(S₁ ∪ S₂) ≤ #(B + B) := card_le_card hunion_sub
  rw [hS₁_card, hS₂_card, hB_card] at hsum; rw [hBB_card] at hunion_le; omega

private lemma exists_eq_singleton_of_card_add_lt_three_halves {D : ℕ} {A : Finset (Fin D → ℤ)}
    (hA : A.Nonempty) (hlt : (#(A + A) : ℝ) < (3 / 2 : ℝ) * (#A : ℝ)) :
    ∃ a : Fin D → ℤ, A = {a} := by
  have hlow : 2 * #A - 1 ≤ #(A + A) := two_mul_card_sub_one_le_card_add_int hA
  have hcard_pos : 1 ≤ #A := hA.card_pos
  have hcard1 : #A = 1 := by
    by_contra hne
    have hnat : 3 * #A ≤ 2 * #(A + A) := by omega
    have hreal : (3 : ℝ) * (#A : ℝ) ≤ 2 * (#(A + A) : ℝ) := by exact_mod_cast hnat
    linarith
  exact card_eq_one.mp hcard1

/-- **Weak Polynomial Freiman--Ruzsa conjecture over `ℤ`**: there exists an absolute constant
`C > 0` such that every nonempty finite subset `A ⊆ Fin D → ℤ` with doubling `|A + A| ≤ K |A|`
(`K ≥ 1`) contains a nonempty subset `A' ⊆ A` with `|A'| ≥ K ^ (-C) * |A|` and
`realAffineDim A' ≤ C * log K`. -/
@[expose] public def WeakPFRIntConjecture : Prop :=
  ∃ C > 0, ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
    A.Nonempty → 1 ≤ K → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
    ∃ A' ⊆ A, A'.Nonempty ∧
      K ^ (-C) * (#A : ℝ) ≤ (#A' : ℝ) ∧
      (realAffineDim A' : ℝ) ≤ C * Real.log K

/-- Definitional unfolding of `Finset.WeakPFRIntConjecture`. -/
public theorem weakPFRIntConjecture_def :
    WeakPFRIntConjecture =
      ∃ C > 0, ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
        A.Nonempty → 1 ≤ K → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
        ∃ A' ⊆ A, A'.Nonempty ∧
          K ^ (-C) * (#A : ℝ) ≤ (#A' : ℝ) ∧
          (realAffineDim A' : ℝ) ≤ C * Real.log K :=
  rfl

/-- `Finset.WeakPFRIntConjecture` is equivalent to its `2 ≤ K` formulation, since every
nonempty finite subset `A ⊆ Fin D → ℤ` with `|A + A| < (3 / 2) * |A|` is a singleton. -/
public theorem weakPFRIntConjecture_iff_two_le :
    WeakPFRIntConjecture ↔
      ∃ C > 0, ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
        A.Nonempty → 2 ≤ K → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
        ∃ A' ⊆ A, A'.Nonempty ∧
          K ^ (-C) * (#A : ℝ) ≤ (#A' : ℝ) ∧
          (realAffineDim A' : ℝ) ≤ C * Real.log K := by
  constructor
  · rintro ⟨C, hC, h⟩; exact ⟨C, hC, fun D A K hA hK2 hAK ↦ h D A K hA (by linarith) hAK⟩
  · rintro ⟨C₀, hC₀, h⟩
    refine ⟨2 * C₀, by linarith, fun D A K hA hK1 hAK ↦ ?_⟩
    have hK_pos : 0 < K := zero_lt_one.trans_le hK1
    rcases le_or_gt 2 K with hK2 | hK_lt2
    · obtain ⟨A', hA'sub, hA'ne, hcard, hdim⟩ := h D A K hA hK2 hAK
      refine ⟨A', hA'sub, hA'ne, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)) (Nat.cast_nonneg _)).trans hcard
      · have hlog : 0 ≤ Real.log K := Real.log_nonneg hK1; exact hdim.trans (by nlinarith)
    · rcases lt_or_ge K (3 / 2 : ℝ) with hK_small | hK_mid
      · have hlt : (#(A + A) : ℝ) < (3 / 2 : ℝ) * (#A : ℝ) :=
          hAK.trans_lt (mul_lt_mul_of_pos_right hK_small (Nat.cast_pos.mpr hA.card_pos))
        obtain ⟨a, rfl⟩ := exists_eq_singleton_of_card_add_lt_three_halves hA hlt
        refine ⟨{a}, Subset.rfl, ⟨a, mem_singleton_self a⟩, ?_, ?_⟩
        · have hrpow : K ^ (-(2 * C₀)) ≤ 1 :=
            (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)).trans_eq (Real.rpow_zero K)
          exact (mul_le_mul_of_nonneg_right hrpow (Nat.cast_nonneg _)).trans_eq (one_mul _)
        · rw [realAffineDim_singleton, Nat.cast_zero]
          exact mul_nonneg (by linarith) (Real.log_nonneg hK1)
      · have hA2 : (#(A + A) : ℝ) ≤ 2 * (#A : ℝ) :=
          hAK.trans (mul_le_mul_of_nonneg_right hK_lt2.le (Nat.cast_nonneg _))
        obtain ⟨A', hA'sub, hA'ne, hcard, hdim⟩ := h D A 2 hA le_rfl hA2
        have h2_le_sq : (2 : ℝ) ≤ K ^ (2 : ℕ) := by nlinarith
        refine ⟨A', hA'sub, hA'ne, ?_, ?_⟩
        · have hrpow : K ^ (-(2 * C₀)) ≤ (2 : ℝ) ^ (-C₀) := by
            have hpow_eq : K ^ (-(2 * C₀)) = (K ^ (2 : ℕ)) ^ (-C₀) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; congr 1; push_cast; ring
            rw [hpow_eq, Real.rpow_neg (by positivity), Real.rpow_neg two_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos two_pos C₀)
              (Real.rpow_le_rpow two_pos.le h2_le_sq hC₀.le)
          exact (mul_le_mul_of_nonneg_right hrpow (Nat.cast_nonneg _)).trans hcard
        · have hlog2 : Real.log 2 ≤ 2 * Real.log K := by
            have h := Real.log_le_log two_pos h2_le_sq; rwa [Real.log_pow, Nat.cast_ofNat] at h
          calc (realAffineDim A' : ℝ) ≤ C₀ * Real.log 2 := hdim
            _ ≤ C₀ * (2 * Real.log K) := mul_le_mul_of_nonneg_left hlog2 hC₀.le
            _ = 2 * C₀ * Real.log K := by ring

end WeakPFRInt

/-! ### Section 3: PFR covering exponents and conjecture over `𝔽₂` -/

section F2PFRConjecture

/-- `c : ℝ` is an *`𝔽₂`-PFR covering exponent* if there exists `C > 0` such that every
nonempty finite subset `A ⊆ Fin D → ZMod 2` with doubling `|A + A| ≤ K |A|` (`K ≥ 1`) is
covered by at most `exp (C * (1 + (log K) ^ c))` cosets of an additive subgroup
`H ≤ Fin D → ZMod 2` of size `Fintype.card H ≤ #A`. -/
@[expose] public def HasF2PFRCoveringExponent (c : ℝ) : Prop :=
  ∃ C > 0, ∀ (D : ℕ) (A : Finset (Fin D → ZMod 2)) (K : ℝ),
    A.Nonempty → 1 ≤ K → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
    ∃ (H : AddSubgroup (Fin D → ZMod 2)) (_ : Fintype H) (F : Finset (Fin D → ZMod 2)),
      Fintype.card H ≤ #A ∧
      (#F : ℝ) ≤ Real.exp (C * (1 + (Real.log K) ^ c)) ∧
      (A : Set (Fin D → ZMod 2)) ⊆
        (F : Set (Fin D → ZMod 2)) + (H : Set (Fin D → ZMod 2))

/-- Definitional unfolding of `Finset.HasF2PFRCoveringExponent`. -/
public theorem hasF2PFRCoveringExponent_def (c : ℝ) :
    HasF2PFRCoveringExponent c =
      ∃ C > 0, ∀ (D : ℕ) (A : Finset (Fin D → ZMod 2)) (K : ℝ),
        A.Nonempty → 1 ≤ K → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
        ∃ (H : AddSubgroup (Fin D → ZMod 2)) (_ : Fintype H) (F : Finset (Fin D → ZMod 2)),
          Fintype.card H ≤ #A ∧
          (#F : ℝ) ≤ Real.exp (C * (1 + (Real.log K) ^ c)) ∧
          (A : Set (Fin D → ZMod 2)) ⊆
            (F : Set (Fin D → ZMod 2)) + (H : Set (Fin D → ZMod 2)) :=
  rfl

/-- **Polynomial Freiman--Ruzsa conjecture over `𝔽₂`**: covering exponent `c = 1` holds. -/
@[expose] public def F2PFRConjecture : Prop :=
  HasF2PFRCoveringExponent 1

/-- Definitional unfolding of `Finset.F2PFRConjecture`. -/
public theorem f2PFRConjecture_def :
    F2PFRConjecture = HasF2PFRCoveringExponent 1 :=
  rfl

/-- For `0 ≤ c`, `Finset.HasF2PFRCoveringExponent c` is equivalent to the `2 ≤ K` formulation
with bound `exp (C * (log K) ^ c)`. -/
public theorem hasF2PFRCoveringExponent_iff_two_le {c : ℝ} (hc : 0 ≤ c) :
    HasF2PFRCoveringExponent c ↔
      ∃ C > 0, ∀ (D : ℕ) (A : Finset (Fin D → ZMod 2)) (K : ℝ),
        A.Nonempty → 2 ≤ K → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
        ∃ (H : AddSubgroup (Fin D → ZMod 2)) (_ : Fintype H) (F : Finset (Fin D → ZMod 2)),
          Fintype.card H ≤ #A ∧
          (#F : ℝ) ≤ Real.exp (C * (Real.log K) ^ c) ∧
          (A : Set (Fin D → ZMod 2)) ⊆
            (F : Set (Fin D → ZMod 2)) + (H : Set (Fin D → ZMod 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rintro ⟨C₀, hC₀, h⟩
    let α : ℝ := (Real.log 2) ^ (-c) + 1
    refine ⟨C₀ * α, mul_pos hC₀ (add_pos (Real.rpow_pos_of_pos hlog2_pos (-c)) one_pos),
      fun D A K hA hK2 hAK ↦ ?_⟩
    obtain ⟨H, instH, F, hH, hF, hcov⟩ := h D A K hA (by linarith) hAK
    refine ⟨H, instH, F, hH, hF.trans (Real.exp_le_exp.mpr ?_), hcov⟩
    have hrpow : (Real.log 2) ^ c ≤ (Real.log K) ^ c :=
      Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log two_pos hK2) hc
    have hone_le : 1 ≤ (Real.log 2) ^ (-c) * (Real.log K) ^ c := by
      have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_pos_of_pos hlog2_pos (-c)).le
      rwa [← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero] at hmul
    have h1 : 1 + (Real.log K) ^ c ≤ α * (Real.log K) ^ c := by dsimp [α]; linarith
    exact (mul_le_mul_of_nonneg_left h1 hC₀.le).trans_eq (by ring)
  · rintro ⟨C₀, hC₀, h⟩
    refine ⟨C₀, hC₀, fun D A K hA hK1 hAK ↦ ?_⟩
    let K' : ℝ := max K 2
    obtain ⟨H, instH, F, hH, hF, hcov⟩ := h D A K' hA (le_max_right K 2)
      (hAK.trans (mul_le_mul_of_nonneg_right (le_max_left K 2) (Nat.cast_nonneg _)))
    refine ⟨H, instH, F, hH, hF.trans (Real.exp_le_exp.mpr ?_), hcov⟩
    have hpow_le : (Real.log K') ^ c ≤ 1 + (Real.log K) ^ c := by
      rcases le_or_gt K 2 with hle | hgt
      · rw [show K' = 2 from max_eq_right hle]
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          simpa [Real.log_exp] using
            Real.log_le_log two_pos (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
        have h2c : (Real.log 2) ^ c ≤ 1 := by
          simpa [Real.one_rpow] using Real.rpow_le_rpow hlog2_pos.le hlog2_le1 hc
        linarith [Real.rpow_nonneg (Real.log_nonneg hK1) c]
      · rw [show K' = K from max_eq_left hgt.le]; linarith
    exact mul_le_mul_of_nonneg_left hpow_le hC₀.le

/-- `Finset.F2PFRConjecture` is equivalent to covering every nonempty `A ⊆ Fin D → ZMod 2` of
doubling `≤ K` (`K ≥ 1`) by at most `C * K ^ C` cosets of a subgroup `H` with `|H| ≤ |A|`. -/
public theorem f2PFRConjecture_iff_poly :
    F2PFRConjecture ↔
      ∃ C > 0, ∀ (D : ℕ) (A : Finset (Fin D → ZMod 2)) (K : ℝ),
        A.Nonempty → 1 ≤ K → (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
        ∃ (H : AddSubgroup (Fin D → ZMod 2)) (_ : Fintype H) (F : Finset (Fin D → ZMod 2)),
          Fintype.card H ≤ #A ∧ (#F : ℝ) ≤ C * K ^ C ∧
          (A : Set (Fin D → ZMod 2)) ⊆
            (F : Set (Fin D → ZMod 2)) + (H : Set (Fin D → ZMod 2)) := by
  have hexp_eq : ∀ {C K : ℝ}, 0 < K →
      Real.exp (C * (1 + (Real.log K) ^ (1 : ℝ))) = Real.exp C * K ^ C := fun {C K} hK ↦ by
    rw [Real.rpow_one, mul_add, mul_one, Real.exp_add, mul_comm C (Real.log K),
      ← Real.rpow_def_of_pos hK]
  rw [f2PFRConjecture_def, hasF2PFRCoveringExponent_def]
  constructor
  · rintro ⟨C₀, hC₀, h⟩
    refine ⟨Real.exp C₀, Real.exp_pos C₀, fun D A K hA hK1 hAK ↦ ?_⟩
    obtain ⟨H, instH, F, hH, hF, hcov⟩ := h D A K hA hK1 hAK
    refine ⟨H, instH, F, hH, hF.trans ?_, hcov⟩
    rw [hexp_eq (zero_lt_one.trans_le hK1)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith [Real.add_one_le_exp C₀]))
      (Real.exp_pos C₀).le
  · rintro ⟨C₀, hC₀, h⟩
    refine ⟨C₀, hC₀, fun D A K hA hK1 hAK ↦ ?_⟩
    obtain ⟨H, instH, F, hH, hF, hcov⟩ := h D A K hA hK1 hAK
    refine ⟨H, instH, F, hH, hF.trans ?_, hcov⟩
    rw [hexp_eq (zero_lt_one.trans_le hK1)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C₀])
      (Real.rpow_nonneg (zero_lt_one.trans_le hK1).le C₀)

/-- Covering exponents are monotone upward on `[0, ∞)`. -/
public theorem HasF2PFRCoveringExponent.mono {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂)
    (h : HasF2PFRCoveringExponent c₁) :
    HasF2PFRCoveringExponent c₂ := by
  obtain ⟨C₀, hC₀, hcov⟩ := h
  refine ⟨2 * C₀, by linarith, fun D A K hA hK1 hAK ↦ ?_⟩
  obtain ⟨H, instH, F, hH, hF, hsub⟩ := hcov D A K hA hK1 hAK
  refine ⟨H, instH, F, hH, hF.trans (Real.exp_le_exp.mpr ?_), hsub⟩
  have hx_nn : 0 ≤ Real.log K := Real.log_nonneg hK1
  have h12 : 1 + (Real.log K) ^ c₁ ≤ 2 * (1 + (Real.log K) ^ c₂) := by
    rcases le_or_gt (Real.log K) 1 with hx_le | hx_gt
    · have hpow1 : (Real.log K) ^ c₁ ≤ 1 := by
        simpa [Real.one_rpow] using Real.rpow_le_rpow hx_nn hx_le hc₁
      linarith [Real.rpow_nonneg hx_nn c₂]
    · have hpow12 : (Real.log K) ^ c₁ ≤ (Real.log K) ^ c₂ :=
        Real.rpow_le_rpow_of_exponent_le hx_gt.le hc₁₂
      linarith [Real.rpow_nonneg hx_nn c₂]
  nlinarith

end F2PFRConjecture

/-! ### Section 4: Unconditional Sanders--Konyagin covering bounds over `𝔽₂` -/

section SandersKonyagin

private lemma add_self_eq_zero_zmod2 {D : ℕ} (y : Fin D → ZMod 2) : y + y = 0 := by
  ext i; change y i + y i = 0; generalize y i = z; fin_cases z <;> decide

private lemma two_nsmul_eq_zero_zmod2 {D : ℕ} (y : Fin D → ZMod 2) : 2 • y = 0 := by
  rw [two_nsmul]; exact add_self_eq_zero_zmod2 y

private lemma card_nsmul_le_exp_mul_card_zmod2 {D : ℕ} {A : Finset (Fin D → ZMod 2)}
    (hA : A.Nonempty) {K : ℝ} (hAK : (#(A + A) : ℝ) ≤ K * (#A : ℝ)) (n : ℕ) :
    (#(n • A) : ℝ) ≤ Real.exp ((n : ℝ) * Real.log (max K (Real.exp 1))) * (#A : ℝ) := by
  let K₁ : ℝ := max K (Real.exp 1)
  have hK₁_pos : 0 < K₁ := (Real.exp_pos 1).trans_le (le_max_right K _)
  rw [show Real.exp ((n : ℝ) * Real.log K₁) = K₁ ^ n from by
    rw [mul_comm, ← Real.rpow_def_of_pos hK₁_pos, Real.rpow_natCast]]
  rcases eq_or_ne n 0 with rfl | _
  · simpa using (Nat.one_le_cast (α := ℝ)).mpr hA.card_pos
  · have hpr : (#(n • A) : ℝ) ≤ ((#(A + A) : ℝ) / (#A : ℝ)) ^ n * (#A : ℝ) := by
      have h : ((#(n • A) : ℚ≥0) : ℝ) ≤
          (((#(A + A) : ℚ≥0) / (#A : ℚ≥0)) ^ n * (#A : ℚ≥0) : ℝ) := by
        exact_mod_cast pluennecke_ruzsa_inequality_nsmul_add hA A n
      simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using h
    have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hdiv : (#(A + A) : ℝ) / (#A : ℝ) ≤ K₁ :=
      ((div_le_iff₀ hA_pos).mpr hAK).trans (le_max_left K _)
    exact hpr.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiv n) hA_pos.le)

private lemma exists_addSubgroup_le_and_coset_cover {D : ℕ}
    (U : AddSubgroup (Fin D → ZMod 2)) {M : ℕ} (hM1 : 1 ≤ M) (hMU : M < Nat.card U) :
    ∃ (H : AddSubgroup (Fin D → ZMod 2)) (R : Finset (Fin D → ZMod 2)),
      H ≤ U ∧ Nat.card H ≤ M ∧ M < 2 * Nat.card H ∧ #R * Nat.card H ≤ Nat.card U ∧
      (U : Set (Fin D → ZMod 2)) ⊆ (R : Set (Fin D → ZMod 2)) + (H : Set (Fin D → ZMod 2)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Usub : Submodule (ZMod 2) (Fin D → ZMod 2) :=
    { carrier := (U : Set (Fin D → ZMod 2)), add_mem' := fun ha hb ↦ U.add_mem ha hb,
      zero_mem' := U.zero_mem, smul_mem' := fun c x hx ↦ by
        fin_cases c
        · change (0 : ZMod 2) • x ∈ U; rw [zero_smul]; exact U.zero_mem
        · change (1 : ZMod 2) • x ∈ U; rw [one_smul]; exact hx }
  let d : ℕ := Module.finrank (ZMod 2) Usub
  let e : Usub ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) Usub).equivFun
  have hcard_fin : ∀ k : ℕ, Nat.card (Fin k → ZMod 2) = 2 ^ k := fun k ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  have hU_card : Nat.card U = 2 ^ d := by
    change Nat.card Usub = 2 ^ d; rw [Nat.card_congr e.toEquiv, hcard_fin]
  let r : ℕ := Nat.log 2 M
  have h2r_le : 2 ^ r ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hM_lt : M < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hr_lt_d : r < d := by
    by_contra hge; push Not at hge
    have : 2 ^ d ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge; omega
  let H : AddSubgroup (Fin D → ZMod 2) :=
    { carrier := { x : Fin D → ZMod 2 | ∃ hx : x ∈ U, ∀ i : Fin d, r ≤ i.val → e ⟨x, hx⟩ i = 0 }
      zero_mem' := ⟨U.zero_mem, fun i _ ↦ by change e 0 i = 0; rw [map_zero]; rfl⟩
      add_mem' := fun {a b} ⟨ha, ha0⟩ ⟨hb, hb0⟩ ↦ ⟨U.add_mem ha hb, fun i hi ↦ by
        change e (⟨a, ha⟩ + ⟨b, hb⟩) i = 0
        rw [map_add, Pi.add_apply, ha0 i hi, hb0 i hi, add_zero]⟩
      neg_mem' := fun {a} ⟨ha, ha0⟩ ↦ ⟨U.neg_mem ha, fun i hi ↦ by
        change e (-⟨a, ha⟩) i = 0; rw [map_neg, Pi.neg_apply, ha0 i hi, neg_zero]⟩ }
  let eH : H ≃ (Fin r → ZMod 2) :=
    { toFun := fun x i ↦ e ⟨x.val, x.property.1⟩ ⟨i.val, by omega⟩
      invFun := fun w ↦
        ⟨(e.symm (fun i : Fin d ↦ if h : i.val < r then w ⟨i.val, h⟩ else 0) : Fin D → ZMod 2),
          ⟨(e.symm _).property, fun i hi ↦ by
            have hnot : ¬ i.val < r := by omega
            change e (e.symm _) i = 0; rw [LinearEquiv.apply_symm_apply]; simp [hnot]⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; change (e.symm _ : Fin D → ZMod 2) = x.val
        have hEq : e.symm (fun i : Fin d ↦
            if h : i.val < r then e ⟨x.val, x.property.1⟩ ⟨i.val, by omega⟩ else 0) =
                ⟨x.val, x.property.1⟩ := by
          apply e.injective; rw [LinearEquiv.apply_symm_apply]; ext i
          by_cases hi : i.val < r <;> [simp [hi]; simp [hi, x.property.2 i (by omega)]]
        exact congrArg Subtype.val hEq
      right_inv := fun w ↦ by
        ext i; change e (e.symm _) ⟨i.val, _⟩ = w i
        rw [LinearEquiv.apply_symm_apply]; simp [i.isLt] }
  have hH_card : Nat.card H = 2 ^ r := by rw [Nat.card_congr eH, hcard_fin]
  let s : (Fin (d - r) → ZMod 2) → (Fin D → ZMod 2) := fun y ↦
    (e.symm (fun i : Fin d ↦ if h : r ≤ i.val then y ⟨i.val - r, by omega⟩ else 0) : Fin D → ZMod 2)
  let R : Finset (Fin D → ZMod 2) := univ.image s
  have hR_card : #R ≤ 2 ^ (d - r) :=
    card_image_le.trans_eq (by rw [card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin])
  refine ⟨H, R, fun _ hx ↦ hx.1, hH_card.trans_le h2r_le,
    by rw [hH_card, ← pow_succ']; exact hM_lt, ?_, fun x hx ↦ ?_⟩
  · rw [hH_card, hU_card]
    exact (Nat.mul_le_mul_right _ hR_card).trans_eq
      (by rw [← Nat.pow_add, Nat.sub_add_cancel hr_lt_d.le])
  · let y : Fin (d - r) → ZMod 2 := fun j ↦ e ⟨x, hx⟩ ⟨r + j.val, by omega⟩
    have hdiff_H : x - s y ∈ H := by
      refine ⟨U.sub_mem hx (e.symm _).property, fun i hi ↦ ?_⟩
      have hsub_eq : (⟨x - s y, U.sub_mem hx (e.symm _).property⟩ : Usub) = (⟨x, hx⟩ : Usub) -
          e.symm (fun j : Fin d ↦ if h : r ≤ j.val then y ⟨j.val - r, by omega⟩ else 0) :=
        Subtype.ext rfl
      rw [hsub_eq, map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply]
      simp only [hi, ↓reduceDIte, y]
      have hidx : (⟨r + (i.val - r), by omega⟩ : Fin d) = i := by
        apply Fin.ext; change r + (i.val - r) = i.val; omega
      rw [hidx, sub_self]
    exact ⟨s y, mem_coe.mpr (mem_image_of_mem s (mem_univ y)),
      x - s y, hdiff_H, add_sub_cancel (s y) x⟩

private lemma exists_addSubgroup_cover_of_zero_mem_zmod2 {D : ℕ}
    {A₀ : Finset (Fin D → ZMod 2)} (h0A₀ : (0 : Fin D → ZMod 2) ∈ A₀) {K : ℝ}
    (hA₀K : (#(A₀ + A₀) : ℝ) ≤ K * (#A₀ : ℝ)) {t : ℕ} (ht1 : 1 ≤ t) :
    ∃ (H : AddSubgroup (Fin D → ZMod 2)) (F₀ : Finset (Fin D → ZMod 2)),
      Nat.card H ≤ #A₀ ∧
      (#F₀ : ℝ) ≤ Real.exp (1 + ((2 * (8 * 5 ^ t) + 1 : ℕ) : ℝ) * Real.log (max K (Real.exp 1)) +
        3 * (changSubgroupLossConst * (125 : ℝ) ^ t) *
          (Real.log (max K (Real.exp 1))) ^ (3 + 1 / (t : ℝ))) ∧
      (A₀ : Set (Fin D → ZMod 2)) ⊆ (F₀ : Set (Fin D → ZMod 2)) + (H : Set (Fin D → ZMod 2)) := by
  let r : ℕ := 8 * 5 ^ t; let Lt : ℝ := changSubgroupLossConst * (125 : ℝ) ^ t
  let u : ℝ := Real.log (max K (Real.exp 1))
  have hA₀_ne : A₀.Nonempty := ⟨0, h0A₀⟩
  have hA₀_pos : (0 : ℝ) < (#A₀ : ℝ) := Nat.cast_pos.mpr hA₀_ne.card_pos
  have hLt_pos : 0 < Lt := mul_pos changSubgroupLossConst_pos (pow_pos (by norm_num) t)
  have hu1 : 1 ≤ u :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_max_right K _))
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  obtain ⟨X, m, k, U, U_fin, h0X, hm1, _, hmX_sub, hk_le, hU_coe, hX_U, hU_dens, hA_le_U⟩ :=
    exists_addSubgroup_chang_covering_of_card_add_le two_nsmul_eq_zero_zmod2 h0A₀ hA₀K ht1
  have hX_sub_rA₀ : X ⊆ r • A₀ :=
    (one_nsmul X).symm.subset.trans ((nsmul_mono_of_zero_mem h0X hm1).trans hmX_sub)
  have h2k_le : (2 : ℝ) ^ (k : ℝ) ≤ Real.exp (Lt * u ^ (3 + 1 / (t : ℝ))) := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      simpa [Real.log_exp] using
        Real.log_le_log two_pos (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
    rw [Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hlog2_le1 (Nat.cast_nonneg k)).trans
      ((one_mul (k : ℝ)).trans_le hk_le))
  have hU_lt_2kX : (#U_fin : ℝ) < (2 : ℝ) ^ (k : ℝ) * (#X : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hU_dens (Real.rpow_pos_of_pos two_pos (k : ℝ))
    rwa [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  have hA₀_le_U : (#A₀ : ℝ) ≤ Real.exp (Lt * u ^ (3 + 1 / (t : ℝ))) * (#U_fin : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hA_le_U (Real.exp_pos (Lt * u ^ (3 + 1 / (t : ℝ)))).le
    have hcancel : Real.exp (Lt * u ^ (3 + 1 / (t : ℝ))) *
        Real.exp (-changSubgroupLossConst * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ))) = 1 := by
      rw [← Real.exp_add, show Lt * u ^ (3 + 1 / (t : ℝ)) +
        -changSubgroupLossConst * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)) = 0 by dsimp [Lt]; ring,
        Real.exp_zero]
    rw [← mul_assoc] at hmul
    change (Real.exp (Lt * u ^ (3 + 1 / (t : ℝ))) *
      Real.exp (-changSubgroupLossConst * (125 : ℝ) ^ t * u ^ (3 + 1 / (t : ℝ)))) * (#A₀ : ℝ) ≤
      Real.exp (Lt * u ^ (3 + 1 / (t : ℝ))) * (#U_fin : ℝ) at hmul
    rwa [hcancel, one_mul] at hmul
  have hA₀_le_X : (#A₀ : ℝ) ≤ Real.exp (2 * Lt * u ^ (3 + 1 / (t : ℝ))) * (#X : ℝ) := by
    calc (#A₀ : ℝ) ≤ Real.exp (Lt * u ^ (3 + 1 / (t : ℝ))) * (#U_fin : ℝ) := hA₀_le_U
      _ ≤ Real.exp (Lt * u ^ (3 + 1 / (t : ℝ))) * ((2 : ℝ) ^ (k : ℝ) * (#X : ℝ)) := by gcongr
      _ ≤ Real.exp (Lt * u ^ (3 + 1 / (t : ℝ))) *
            (Real.exp (Lt * u ^ (3 + 1 / (t : ℝ))) * (#X : ℝ)) := by gcongr
      _ = Real.exp (2 * Lt * u ^ (3 + 1 / (t : ℝ))) * (#X : ℝ) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  let E₁ : ℝ := ((r + 1 : ℕ) : ℝ) * u + 2 * Lt * u ^ (3 + 1 / (t : ℝ))
  have hA₀X_card : (#(A₀ + X) : ℝ) ≤ Real.exp E₁ * (#X : ℝ) := by
    have hsub : A₀ + X ⊆ (r + 1) • A₀ :=
      (add_subset_add_left hX_sub_rA₀).trans (succ_nsmul' A₀ r).symm.subset
    calc (#(A₀ + X) : ℝ) ≤ (#((r + 1) • A₀) : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ Real.exp (((r + 1 : ℕ) : ℝ) * u) * (#A₀ : ℝ) :=
        card_nsmul_le_exp_mul_card_zmod2 hA₀_ne hA₀K (r + 1)
      _ ≤ Real.exp (((r + 1 : ℕ) : ℝ) * u) *
            (Real.exp (2 * Lt * u ^ (3 + 1 / (t : ℝ))) * (#X : ℝ)) := by gcongr
      _ = Real.exp E₁ * (#X : ℝ) := by rw [← mul_assoc, ← Real.exp_add]
  obtain ⟨F₁, _, hF₁_card, hA₀_cov_F₁⟩ := ruzsa_covering_add ⟨0, h0X⟩ hA₀X_card
  have hA₀_cov_U : (A₀ : Set (Fin D → ZMod 2)) ⊆
      (F₁ : Set (Fin D → ZMod 2)) + (U : Set (Fin D → ZMod 2)) := fun x hx ↦ by
    obtain ⟨f, hf, d, hd, rfl⟩ := mem_add.mp (hA₀_cov_F₁ (mem_coe.mp hx))
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_sub.mp hd
    have hxU : ∀ y ∈ X, y ∈ U := fun y hy ↦ by
      change y ∈ (U : Set (Fin D → ZMod 2)); rw [hU_coe]; exact mem_coe.mpr (hX_U hy)
    exact ⟨f, mem_coe.mpr hf, x₁ - x₂, U.sub_mem (hxU x₁ hx₁) (hxU x₂ hx₂), rfl⟩
  have hU_natCard : Nat.card U = #U_fin := by
    have hEq := congrArg (fun S : Set (Fin D → ZMod 2) ↦ Nat.card S) hU_coe
    change Nat.card (U : Set (Fin D → ZMod 2)) = #U_fin
    rw [hEq, Nat.card_eq_fintype_card]; exact Fintype.card_coe U_fin
  rcases le_or_gt (Nat.card U) #A₀ with hU_le | hA₀_lt_U
  · refine ⟨U, F₁, hU_le, hF₁_card.trans (Real.exp_le_exp.mpr ?_), hA₀_cov_U⟩
    have hr_le : ((r + 1 : ℕ) : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : r + 1 ≤ 2 * r + 1)
    have hLt_le : 2 * Lt * u ^ (3 + 1 / (t : ℝ)) ≤ 3 * Lt * u ^ (3 + 1 / (t : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu_pos.le _)
    dsimp [E₁]; nlinarith
  · obtain ⟨H, R, _, hH_le, hA₀_lt_2H, hRH_le, hU_cov⟩ :=
      exists_addSubgroup_le_and_coset_cover U hA₀_ne.card_pos hA₀_lt_U
    have hR_le : (#R : ℝ) ≤ Real.exp (1 + (r : ℝ) * u + Lt * u ^ (3 + 1 / (t : ℝ))) := by
      have hX_le : (#X : ℝ) ≤ Real.exp ((r : ℝ) * u) * (#A₀ : ℝ) :=
        (Nat.cast_le.mpr (card_le_card hX_sub_rA₀)).trans
          (card_nsmul_le_exp_mul_card_zmod2 hA₀_ne hA₀K r)
      have h1 : (#R : ℝ) * (#A₀ : ℝ) ≤ 2 * (#U_fin : ℝ) := by
        have hA2H : (#A₀ : ℝ) ≤ 2 * (Nat.card H : ℝ) := by exact_mod_cast hA₀_lt_2H.le
        have hRH : (#R : ℝ) * (Nat.card H : ℝ) ≤ (Nat.card U : ℝ) := by exact_mod_cast hRH_le
        rw [← hU_natCard]; linarith [mul_le_mul_of_nonneg_left hA2H (Nat.cast_nonneg #R)]
      have hR_mul : (#R : ℝ) * (#A₀ : ℝ) ≤
          2 * (2 : ℝ) ^ (k : ℝ) * Real.exp ((r : ℝ) * u) * (#A₀ : ℝ) := by
        calc (#R : ℝ) * (#A₀ : ℝ) ≤ 2 * (#U_fin : ℝ) := h1
          _ ≤ 2 * ((2 : ℝ) ^ (k : ℝ) * (#X : ℝ)) := by linarith
          _ ≤ 2 * ((2 : ℝ) ^ (k : ℝ) * (Real.exp ((r : ℝ) * u) * (#A₀ : ℝ))) := by gcongr
          _ = 2 * (2 : ℝ) ^ (k : ℝ) * Real.exp ((r : ℝ) * u) * (#A₀ : ℝ) := by ring
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (#R : ℝ) ≤ 2 * (2 : ℝ) ^ (k : ℝ) * Real.exp ((r : ℝ) * u) :=
          le_of_mul_le_mul_right hR_mul hA₀_pos
        _ ≤ Real.exp 1 * Real.exp (Lt * u ^ (3 + 1 / (t : ℝ))) * Real.exp ((r : ℝ) * u) := by gcongr
        _ = Real.exp (1 + (r : ℝ) * u + Lt * u ^ (3 + 1 / (t : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hA₀_cov_H : (A₀ : Set (Fin D → ZMod 2)) ⊆
        ((F₁ + R : Finset (Fin D → ZMod 2)) : Set (Fin D → ZMod 2)) +
          (H : Set (Fin D → ZMod 2)) := fun x hx ↦ by
      obtain ⟨f, hf, u₀, hu₀, rfl⟩ := hA₀_cov_U hx; obtain ⟨ρ, hρ, h, hh, rfl⟩ := hU_cov hu₀
      exact ⟨f + ρ, mem_coe.mpr (add_mem_add (mem_coe.mp hf) (mem_coe.mp hρ)), h, hh,
        add_assoc f ρ h⟩
    refine ⟨H, F₁ + R, hH_le, ?_, hA₀_cov_H⟩
    calc (#(F₁ + R) : ℝ) ≤ (#F₁ : ℝ) * (#R : ℝ) := by exact_mod_cast card_add_le
      _ ≤ Real.exp E₁ * Real.exp (1 + (r : ℝ) * u + Lt * u ^ (3 + 1 / (t : ℝ))) :=
        mul_le_mul hF₁_card hR_le (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (1 + ((2 * r + 1 : ℕ) : ℝ) * u + 3 * Lt * u ^ (3 + 1 / (t : ℝ))) := by
        rw [← Real.exp_add]; congr 1; dsimp [E₁]; push_cast; ring

/-- **Unconditional Sanders--Konyagin covering theorem over `𝔽₂`**: every real exponent `c > 3`
is an `𝔽₂`-PFR covering exponent. -/
public theorem hasF2PFRCoveringExponent_of_three_lt {c : ℝ} (hc : 3 < c) :
    HasF2PFRCoveringExponent c := by
  let t : ℕ := max 1 ⌈1 / (c - 3)⌉₊; have ht1 : 1 ≤ t := le_max_left 1 _
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hexp_le : 3 + 1 / (t : ℝ) ≤ c := by
    have h1 : 1 ≤ (t : ℝ) * (c - 3) := (div_le_iff₀ (by linarith : 0 < c - 3)).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _)))
    linarith [(div_le_iff₀ ht_pos).mpr (by linarith : 1 ≤ (c - 3) * (t : ℝ))]
  let r : ℕ := 8 * 5 ^ t; let Lt : ℝ := changSubgroupLossConst * (125 : ℝ) ^ t
  have hLt_pos : 0 < Lt := mul_pos changSubgroupLossConst_pos (pow_pos (by norm_num) t)
  let C : ℝ := 1 + ((2 * r + 1 : ℕ) : ℝ) + 3 * Lt
  refine ⟨C, by positivity, fun D A K hA hK1 hAK ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := hA; let A₀ : Finset (Fin D → ZMod 2) := a₀ +ᵥ A
  have h0A₀ : (0 : Fin D → ZMod 2) ∈ A₀ :=
    mem_vadd_finset.mpr ⟨a₀, ha₀, add_self_eq_zero_zmod2 a₀⟩
  have hA₀_card : #A₀ = #A := card_vadd_finset a₀ A
  have hA₀K : (#(A₀ + A₀) : ℝ) ≤ K * (#A₀ : ℝ) := by
    have hadd : A₀ + A₀ = (a₀ + a₀) +ᵥ (A + A) := by
      ext z; simp only [A₀, mem_add, mem_vadd_finset, vadd_eq_add]; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨a₀ + x, ⟨x, hx, rfl⟩, a₀ + y, ⟨y, hy, rfl⟩, by abel⟩
    rw [hadd, card_vadd_finset, hA₀_card]; exact hAK
  obtain ⟨H, F₀, hH_le, hF₀_le, hA₀_cov⟩ :=
    exists_addSubgroup_cover_of_zero_mem_zmod2 h0A₀ hA₀K ht1
  let u : ℝ := Real.log (max K (Real.exp 1))
  have hu1 : 1 ≤ u :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_max_right K _))
  have hu_pow_le : u ^ (3 + 1 / (t : ℝ)) ≤ 1 + (Real.log K) ^ c := by
    have huc : u ^ c ≤ 1 + (Real.log K) ^ c := by
      rcases le_or_gt K (Real.exp 1) with hKe | hKe
      · rw [show u = 1 by simp [u, max_eq_right hKe], Real.one_rpow]
        linarith [Real.rpow_nonneg (Real.log_nonneg hK1) c]
      · rw [show u = Real.log K by simp [u, max_eq_left hKe.le]]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le hu1 hexp_le).trans huc
  have hu_le : u ≤ 1 + (Real.log K) ^ c := by
    have hu_le_pow : u ≤ u ^ (3 + 1 / (t : ℝ)) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1
        (by linarith [show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity] : (1 : ℝ) ≤ 3 + 1 / (t : ℝ))
    exact hu_le_pow.trans hu_pow_le
  let instH : Fintype H := Fintype.ofFinite H
  refine ⟨H, instH, a₀ +ᵥ F₀,
    (Nat.card_eq_fintype_card (α := H)).symm.trans_le (hH_le.trans_eq hA₀_card), ?_, fun a ha ↦ ?_⟩
  · rw [card_vadd_finset]; refine hF₀_le.trans (Real.exp_le_exp.mpr ?_)
    have hru : ((2 * r + 1 : ℕ) : ℝ) * u ≤ ((2 * r + 1 : ℕ) : ℝ) * (1 + (Real.log K) ^ c) :=
      mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg _)
    have hLu : 3 * Lt * u ^ (3 + 1 / (t : ℝ)) ≤ 3 * Lt * (1 + (Real.log K) ^ c) :=
      mul_le_mul_of_nonneg_left hu_pow_le (by linarith)
    dsimp [C]; linarith
  · obtain ⟨f, hf, h, hh, hfh⟩ :=
      hA₀_cov (mem_coe.mpr (mem_vadd_finset.mpr ⟨a, mem_coe.mp ha, rfl⟩))
    have hfh' : f + h = a₀ + a := hfh
    refine ⟨a₀ + f, mem_coe.mpr (mem_vadd_finset.mpr ⟨f, mem_coe.mp hf, rfl⟩), h, hh, ?_⟩
    calc a₀ + f + h = a₀ + (f + h) := add_assoc a₀ f h
      _ = a₀ + (a₀ + a) := by rw [hfh']
      _ = (a₀ + a₀) + a := (add_assoc a₀ a₀ a).symm
      _ = a := by rw [add_self_eq_zero_zmod2 a₀, zero_add]

/-- **Sanders's `c = 4` covering theorem over `𝔽₂`**: `4` is an unconditional `𝔽₂`-PFR covering
exponent. -/
public theorem hasF2PFRCoveringExponent_four : HasF2PFRCoveringExponent 4 :=
  hasF2PFRCoveringExponent_of_three_lt (by norm_num)

/-- Sharpness witness for the additive `1 +` constant term near `K = 1` in
`Finset.HasF2PFRCoveringExponent`: for every `n ≥ 2`, the punctured cube
`A = Finset.univ.erase 0 ⊆ Fin n → ZMod 2` is nonempty with doubling
`2 ^ n / (2 ^ n - 1)`, yet any subgroup `H` with `Fintype.card H ≤ #A` covering `A` by cosets
`F + H` requires at least `2` cosets. -/
public theorem exists_punctured_f2_needs_two_cosets {n : ℕ} (hn : 2 ≤ n) :
    let A : Finset (Fin n → ZMod 2) := Finset.univ.erase 0
    A.Nonempty ∧
    (#(A + A) : ℝ) = ((2 ^ n : ℝ) / ((2 ^ n : ℝ) - 1)) * (#A : ℝ) ∧
    ∀ (H : AddSubgroup (Fin n → ZMod 2)) [Fintype H] (F : Finset (Fin n → ZMod 2)),
      Fintype.card H ≤ #A →
      (A : Set (Fin n → ZMod 2)) ⊆
        (F : Set (Fin n → ZMod 2)) + (H : Set (Fin n → ZMod 2)) →
      2 ≤ #F := by
  intro A
  have hG_card : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  have h2n_ge4 : 4 ≤ 2 ^ n :=
    (by decide : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hn)
  have hA_card : #A = 2 ^ n - 1 := by
    dsimp [A]; rw [card_erase_of_mem (mem_univ (0 : Fin n → ZMod 2)), card_univ, hG_card]
  have hA_ne : A.Nonempty := card_pos.mp (by omega)
  have hAA_univ : A + A = univ := by
    refine eq_univ_iff_forall.mpr fun z ↦ ?_
    have hgt : #({0, z} : Finset (Fin n → ZMod 2)) < #(univ : Finset (Fin n → ZMod 2)) := by
      have hle : #({0, z} : Finset (Fin n → ZMod 2)) ≤ 2 := card_le_two
      rw [card_univ, hG_card]; omega
    obtain ⟨x, -, hx_not⟩ := exists_mem_notMem_of_card_lt_card hgt
    have hx0 : x ≠ 0 := fun h ↦ hx_not (by simp [h])
    have hxz : x ≠ z := fun h ↦ hx_not (by simp [h])
    have hzx0 : z + x ≠ 0 := fun h ↦ hxz <| by
      rw [← zero_add x, ← h, add_assoc, add_self_eq_zero_zmod2 x, add_zero]
    have hsum : (z + x) + x = z := by rw [add_assoc, add_self_eq_zero_zmod2 x, add_zero]
    exact hsum ▸ add_mem_add
      (mem_erase.mpr ⟨hzx0, mem_univ (z + x)⟩) (mem_erase.mpr ⟨hx0, mem_univ x⟩)
  have hAA_eq : (#(A + A) : ℝ) = ((2 ^ n : ℝ) / ((2 ^ n : ℝ) - 1)) * (#A : ℝ) := by
    have hA_real : (#A : ℝ) = (2 ^ n : ℝ) - 1 := by
      rw [hA_card, Nat.cast_sub (by omega : 1 ≤ 2 ^ n)]; push_cast; rfl
    have hdenom_ne : (2 ^ n : ℝ) - 1 ≠ 0 := by
      have h4 : ((4 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr h2n_ge4
      push_cast at h4; linarith
    have huniv_real : (#(univ : Finset (Fin n → ZMod 2)) : ℝ) = (2 ^ n : ℝ) := by
      rw [card_univ, hG_card]; push_cast; rfl
    rw [hAA_univ, huniv_real, hA_real]; field_simp [hdenom_ne]
  refine ⟨hA_ne, hAA_eq, fun H _ F hH_le hcov ↦ ?_⟩
  have hH_dvd : Fintype.card H ∣ 2 ^ n := by
    have hmul : Nat.card H * H.index = Nat.card (Fin n → ZMod 2) := H.card_mul_index
    rw [Nat.card_eq_fintype_card (α := Fin n → ZMod 2), hG_card, Nat.card_eq_fintype_card] at hmul
    exact ⟨H.index, hmul.symm⟩
  have hH_lt_A : Fintype.card H < #A := by
    obtain ⟨q, hq⟩ := hH_dvd
    have hq_ge2 : 2 ≤ q := by
      by_contra hlt
      have hH_ge : 2 ^ n ≤ Fintype.card H :=
        hq.trans_le ((Nat.mul_le_mul_left _ (by omega : q ≤ 1)).trans_eq (mul_one _))
      omega
    have h2H_le : 2 * Fintype.card H ≤ 2 ^ n :=
      (mul_comm 2 _).trans_le ((Nat.mul_le_mul_left _ hq_ge2).trans_eq hq.symm)
    omega
  by_contra hF_lt
  rcases eq_or_lt_of_le (Nat.zero_le #F) with hF0 | hF_pos
  · have hFe : F = ∅ := card_eq_zero.mp hF0.symm
    obtain ⟨a, ha⟩ := hA_ne; obtain ⟨f, hf, -, -, -⟩ := hcov (mem_coe.mpr ha); simp [hFe] at hf
  · have hF1 : #F = 1 := by omega
    obtain ⟨f, rfl⟩ := card_eq_one.mp hF1
    have hA_sub_H : ∀ a ∈ A, a - f ∈ H := fun a ha ↦ by
      obtain ⟨f', hf', h, hh, hfh⟩ := hcov (mem_coe.mpr ha)
      have hfh' : f + h = a := by simpa [show f' = f by simpa using hf'] using hfh
      exact (show a - f = h by rw [← hfh', add_sub_cancel_left]) ▸ hh
    have hA_le_H : #A ≤ Fintype.card H := by
      let g : { a : Fin n → ZMod 2 // a ∈ A } → H := fun a ↦ ⟨a.val - f, hA_sub_H a.val a.property⟩
      have hle := Fintype.card_le_of_injective g fun a₁ a₂ h ↦
        Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))
      rwa [Fintype.card_coe] at hle
    omega

end SandersKonyagin

end Finset
