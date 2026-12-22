module

public import PaperLib.Analysis.Normed.BanachLattice.LatticeAlgebra

import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Kakutani Representation Theorems, Dual AM–AL Duality, and Bidual Lattice Preservation

This module establishes the duality and representation theory of abstract `M`- and `L`-spaces:

1. **Dual AM–AL duality and canonical unit**:
   - `OrderedDual.instHasALNorm` and `OrderedDual.instHasAMNorm`: the ordered dual of an
     `AM`-space is an `AL`-space, and the ordered dual of an `AL`-space is an `AM`-space.
   - `OrderedDual.isAMSpaceWithUnit_alNormFunctional` and
     `OrderedDual.isAMSpaceWithUnit_doubleDual`: the ordered dual of an `AL`-space (and in
     particular the bidual of an `AM`-space) is an `AM`-space with order unit
     `OrderedDual.toOrderedDual (NormedSpace.alNormFunctional)`.
2. **Huijsmans–de Pagter bidual lattice preservation**:
   - `OrderedDual.inclusionCLM_sup`, `OrderedDual.inclusionCLM_inf`,
     `OrderedDual.inclusionCLM_abs`, `OrderedDual.inclusionCLM_posPart`,
     `OrderedDual.inclusionCLM_negPart`: the canonical bidual embedding `OrderedDual.inclusionCLM`
     into `OrderedDual (OrderedDual Z)` is a vector lattice homomorphism for every normed Riesz
     space `Z`.
3. **Kakutani's representation theorem for AM-spaces with unit**:
   - `BanachLattice.KakutaniSpectrum`, `BanachLattice.kakutaniEquiv`,
     `BanachLattice.kakutaniOrderIso`, `BanachLattice.kakutaniLatticeHom`, and
     `exists_compactSpace_linearIsometryEquiv_continuousMap_of_isAMSpaceWithUnit`: every real
     Banach lattice with an AM-unit `e` is lattice-isometrically isomorphic to `C(K, ℝ)` for a
     compact Hausdorff space `K`, sending `e` to `1`.
4. **Kakutani's closed-sublattice theorem and representation of general AM-spaces**:
   - `ContinuousMap.closed_sublattice_eq_setOf_pair_mul_le_one`: every norm-closed vector
     sublattice of `C(K₀, ℝ)` on a compact Hausdorff space `K₀` is cut out by homogeneous
     two-point relations `f (t i) = lam i * f (s i)` with `0 ≤ lam i ≤ 1`.
   - `exists_compactSpace_linearIsometry_continuousMap_of_hasAMNorm`: every real AM-Banach lattice
     embeds via a lattice-preserving linear isometry `Φ : X →ₗᵢ[ℝ] C(K, ℝ)` onto a closed
     sublattice `{f : C(K, ℝ) | ∀ i, f (t i) = lam i * f (s i)}` with `0 ≤ lam i < 1`.

## Main declarations

- `OrderedDual.instHasALNorm`, `OrderedDual.instHasAMNorm`,
  `OrderedDual.isAMSpaceWithUnit_alNormFunctional`, `OrderedDual.isAMSpaceWithUnit_doubleDual`
- `OrderedDual.inclusionCLM_sup`, `OrderedDual.inclusionCLM_inf`, `OrderedDual.inclusionCLM_abs`,
  `OrderedDual.inclusionCLM_posPart`, `OrderedDual.inclusionCLM_negPart`
- `BanachLattice.KakutaniSpectrum`, `BanachLattice.kakutaniEvalLinearIsometry`,
  `BanachLattice.kakutaniEvalLinearIsometry_apply`,
  `BanachLattice.kakutaniEvalLinearIsometry_surjective`, `BanachLattice.kakutaniEquiv`,
  `BanachLattice.kakutaniOrderIso`, `BanachLattice.kakutaniLatticeHom`,
  `exists_compactSpace_linearIsometryEquiv_continuousMap_of_isAMSpaceWithUnit`
- `ContinuousMap.closed_sublattice_eq_setOf_pair_mul_le_one`,
  `exists_compactSpace_linearIsometry_continuousMap_of_hasAMNorm`

## Source correspondence

- Standard Kakutani AM/AL representation theory and Huijsmans–de Pagter bidual theorem supporting
  `PaperLib.Analysis.Normed.BanachLattice`.

## References

* David Muñoz-Lahoz, Pedro Tradacete, *Banach lattice AM-algebras*, arXiv:2409.18500 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open BanachLattice Filter Metric Set Topology
open scoped ContinuousMap

/-! ### Dual AM–AL Duality and Canonical AM-Unit -/

namespace OrderedDual

section DualAMAL

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Kakutani dual `AL`-norm on `OrderedDual X` when `X` has an `AM`-norm. -/
instance instHasALNorm [HasAMNorm X] : HasALNorm (OrderedDual X) where
  norm_add_eq_add {φ ψ} hφ hψ := by
    rw [← norm_ofOrderedDual (φ + ψ), ← norm_ofOrderedDual φ, ← norm_ofOrderedDual ψ, map_add]
    exact StrongDual.norm_add_eq_add_of_hasAMNorm (ofOrderedDual φ) (ofOrderedDual ψ)
      (fun _ hx ↦ nonneg_iff.mp hφ _ hx) (fun _ hx ↦ nonneg_iff.mp hψ _ hx)

/-- Kakutani dual `AM`-norm on `OrderedDual X` when `X` has an `AL`-norm. -/
instance instHasAMNorm [HasALNorm X] : HasAMNorm (OrderedDual X) where
  norm_sup_eq_max {φ ψ} hφ hψ := by
    rw [sup_eq_rieszKantorovichSup hφ hψ, norm_toOrderedDual, ← norm_ofOrderedDual φ,
      ← norm_ofOrderedDual ψ]
    exact StrongDual.norm_rieszKantorovichSup_eq_max_of_hasALNorm (ofOrderedDual φ)
      (ofOrderedDual ψ) (fun _ hx ↦ nonneg_iff.mp hφ _ hx) (fun _ hx ↦ nonneg_iff.mp hψ _ hx)

/-- The ordered dual of an `AL`-space `F` is an `AM`-space with order unit
`toOrderedDual (NormedSpace.alNormFunctional (E := F))`. -/
theorem isAMSpaceWithUnit_alNormFunctional (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [HasALNorm F] :
    IsAMSpaceWithUnit (OrderedDual F) (toOrderedDual (NormedSpace.alNormFunctional (E := F))) where
  nonneg_unit x hx := by
    change 0 ≤ ofOrderedDual (toOrderedDual (NormedSpace.alNormFunctional (E := F))) x
    rw [ofOrderedDual_toOrderedDual]
    exact NormedSpace.alNormFunctional_nonneg_of_nonneg hx
  norm_eq_sInf φ := by
    let e : OrderedDual F := toOrderedDual (NormedSpace.alNormFunctional (E := F))
    have he_apply : ∀ {x : F}, 0 ≤ x → ofOrderedDual e x = ‖x‖ := fun {x} hx ↦ by
      simpa only [e, ofOrderedDual_toOrderedDual] using
        NormedSpace.alNormFunctional_apply_of_nonneg hx
    have hmem_norm : |φ| ≤ ‖φ‖ • e := fun x hx ↦ by
      rw [map_smul, smul_apply, smul_eq_mul, he_apply hx]
      exact abs_apply_le_norm_mul φ hx
    have hbdd : BddBelow {r : ℝ | 0 < r ∧ |φ| ≤ r • e} := ⟨0, fun _ hr ↦ hr.1.le⟩
    have hle_of_mem : ∀ r ∈ {r : ℝ | 0 < r ∧ |φ| ≤ r • e}, ‖φ‖ ≤ r := fun r ⟨hr0, hrle⟩ ↦ by
      rw [← norm_ofOrderedDual φ]
      refine ContinuousLinearMap.opNorm_le_bound _ hr0.le fun x ↦ ?_
      rw [Real.norm_eq_abs]
      have hpos_bound : ∀ z : F, ofOrderedDual φ z ≤ ofOrderedDual |φ| |z| := fun z ↦ by
        have h1 : ofOrderedDual φ z⁺ ≤ ofOrderedDual |φ| z⁺ :=
          le_abs_self φ z⁺ (posPart_nonneg z)
        have h2 : -(ofOrderedDual φ z⁻) ≤ ofOrderedDual |φ| z⁻ := by
          simpa only [map_neg, neg_apply] using neg_le_abs φ z⁻ (negPart_nonneg z)
        have h3 : ofOrderedDual φ z = ofOrderedDual φ z⁺ - ofOrderedDual φ z⁻ := by
          rw [← map_sub, posPart_sub_negPart]
        have h4 : ofOrderedDual |φ| |z| = ofOrderedDual |φ| z⁺ + ofOrderedDual |φ| z⁻ := by
          rw [← map_add, posPart_add_negPart]
        linarith
      have hle_abs : ofOrderedDual |φ| |x| ≤ r * ‖x‖ := by
        have h1 := hrle |x| (abs_nonneg x)
        rw [map_smul, smul_apply, smul_eq_mul, he_apply (abs_nonneg x), norm_abs_eq_norm] at h1
        exact h1
      have hneg := hpos_bound (-x)
      rw [map_neg, abs_neg] at hneg
      exact abs_le.mpr ⟨by linarith, (hpos_bound x).trans hle_abs⟩
    by_cases hφ0 : ‖φ‖ = 0
    · have hset : {r : ℝ | 0 < r ∧ |φ| ≤ r • e} = Set.Ioi 0 := by
        ext r
        refine ⟨fun hr ↦ hr.1, fun hr ↦ ⟨hr, fun x hx ↦ ?_⟩⟩
        have hφ_eq : φ = 0 := norm_eq_zero.mp hφ0
        have h0 : (0 : ℝ) ≤ r * ‖x‖ := mul_nonneg hr.le (norm_nonneg x)
        rw [hφ_eq, abs_zero]
        change ofOrderedDual (0 : OrderedDual F) x ≤ ofOrderedDual (r • e) x
        rw [map_zero, zero_apply, map_smul, smul_apply, smul_eq_mul, he_apply hx]
        exact h0
      rw [hφ0, hset, csInf_Ioi]
    · have hφpos : 0 < ‖φ‖ := (norm_nonneg φ).lt_of_ne' hφ0
      have hne : {r : ℝ | 0 < r ∧ |φ| ≤ r • e}.Nonempty := ⟨‖φ‖, hφpos, hmem_norm⟩
      exact le_antisymm (le_csInf hne hle_of_mem) (csInf_le hbdd ⟨hφpos, hmem_norm⟩)

/-- For any normed Riesz space `X` with `HasAMNorm X`, the ordered bidual
`OrderedDual (OrderedDual X)` is an `AM`-space with order unit
`toOrderedDual (NormedSpace.alNormFunctional (E := OrderedDual X))`. -/
theorem isAMSpaceWithUnit_doubleDual [HasAMNorm X] :
    IsAMSpaceWithUnit (OrderedDual (OrderedDual X))
      (toOrderedDual (NormedSpace.alNormFunctional (E := OrderedDual X))) :=
  isAMSpaceWithUnit_alNormFunctional (OrderedDual X)

end DualAMAL

/-! ### Huijsmans–de Pagter Bidual Lattice Preservation -/

section HuijsmansDePagter

private noncomputable def bandRestriction {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    (φ : OrderedDual Z) (hφ : 0 ≤ φ) (u : Z) (hu : 0 ≤ u) : OrderedDual Z :=
  let S : Z → Set ℝ := fun w ↦ {r : ℝ | ∃ n : ℕ, r = ofOrderedDual φ (w ⊓ n • u)}
  have hSne : ∀ w : Z, (S w).Nonempty := fun w ↦ ⟨ofOrderedDual φ (w ⊓ 0 • u), 0, rfl⟩
  have hSbdd : ∀ {w : Z}, 0 ≤ w → BddAbove (S w) := fun {w} _ ↦
    ⟨ofOrderedDual φ w, by
      rintro _ ⟨n, rfl⟩
      have hsub := nonneg_iff.mp hφ (w - w ⊓ n • u) (sub_nonneg.mpr inf_le_left)
      rw [map_sub] at hsub
      linarith⟩
  let σ : Z → ℝ := fun w ↦ sSup (S w)
  have hσ_nonneg : ∀ {w : Z}, 0 ≤ w → 0 ≤ σ w := fun {w} hw ↦
    le_csSup (hSbdd hw) ⟨0, by simp [inf_eq_right.mpr hw]⟩
  have hσ_le : ∀ {w : Z}, 0 ≤ w → σ w ≤ ofOrderedDual φ w := fun {w} hw ↦
    csSup_le (hSne w) fun _ ⟨n, hn⟩ ↦ by
      rw [hn]
      have hsub := nonneg_iff.mp hφ (w - w ⊓ n • u) (sub_nonneg.mpr inf_le_left)
      rw [map_sub] at hsub
      linarith
  have hσ_mono_seq : ∀ {w : Z} {m n : ℕ}, m ≤ n →
      ofOrderedDual φ (w ⊓ m • u) ≤ ofOrderedDual φ (w ⊓ n • u) := fun {w} {m n} hmn ↦ by
    have hle : w ⊓ m • u ≤ w ⊓ n • u := inf_le_inf_left w (nsmul_le_nsmul_left hu hmn)
    have hsub := nonneg_iff.mp hφ _ (sub_nonneg.mpr hle)
    rw [map_sub] at hsub
    linarith
  have hσ_add : ∀ {w₁ w₂ : Z}, 0 ≤ w₁ → 0 ≤ w₂ → σ (w₁ + w₂) = σ w₁ + σ w₂ :=
    fun {w₁ w₂} hw₁ hw₂ ↦ by
      refine le_antisymm ?_ ?_
      · refine csSup_le (hSne (w₁ + w₂)) ?_
        rintro _ ⟨n, rfl⟩
        have hinf : (w₁ + w₂) ⊓ n • u ≤ w₁ ⊓ n • u + w₂ ⊓ n • u :=
          BanachLattice.add_inf_le_add_inf hw₁ hw₂ (nsmul_nonneg hu n)
        have hsub := nonneg_iff.mp hφ _ (sub_nonneg.mpr hinf)
        rw [map_sub, map_add] at hsub
        have h1 := le_csSup (hSbdd hw₁) ⟨n, rfl⟩
        have h2 := le_csSup (hSbdd hw₂) ⟨n, rfl⟩
        linarith
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨_, ⟨m, rfl⟩, hm⟩ :=
          exists_lt_of_lt_csSup (hSne w₁) (sub_lt_self (σ w₁) (half_pos hε))
        obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
          exists_lt_of_lt_csSup (hSne w₂) (sub_lt_self (σ w₂) (half_pos hε))
        let k : ℕ := max m n
        have hm' : ofOrderedDual φ (w₁ ⊓ m • u) ≤ ofOrderedDual φ (w₁ ⊓ k • u) :=
          hσ_mono_seq (le_max_left m n)
        have hn' : ofOrderedDual φ (w₂ ⊓ n • u) ≤ ofOrderedDual φ (w₂ ⊓ k • u) :=
          hσ_mono_seq (le_max_right m n)
        have hinf : w₁ ⊓ k • u + w₂ ⊓ k • u ≤ (w₁ + w₂) ⊓ (2 * k) • u :=
          le_inf (add_le_add inf_le_left inf_le_left)
            (by rw [two_mul, add_nsmul]; exact add_le_add inf_le_right inf_le_right)
        have hsub := nonneg_iff.mp hφ _ (sub_nonneg.mpr hinf)
        rw [map_sub, map_add] at hsub
        have hsup := le_csSup (hSbdd (add_nonneg hw₁ hw₂)) ⟨2 * k, rfl⟩
        linarith
  have hσ_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ {w : Z}, 0 ≤ w → σ (c • w) = c * σ w :=
    fun {c} hc {w} hw ↦ by
      rcases hc.eq_or_lt with rfl | hcpos
      · refine le_antisymm ?_ ?_
        · simp only [zero_smul, zero_mul]
          exact (hσ_le le_rfl).trans (by simp)
        · simp only [zero_smul, zero_mul]
          exact hσ_nonneg le_rfl
      · have hinf_smul : ∀ (a : ℝ) (_ : 0 < a) (y z : Z), a • (y ⊓ z) = (a • y) ⊓ (a • z) :=
          fun a ha y z ↦ (OrderIso.smulRight (β := Z) ha).map_inf y z
        refine le_antisymm ?_ ?_
        · refine csSup_le (hSne (c • w)) ?_
          rintro _ ⟨n, rfl⟩
          obtain ⟨k, hk⟩ := exists_nat_ge (c⁻¹ * (n : ℝ))
          have hle_u : n • u ≤ c • (k • u) := by
            rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
            refine smul_le_smul_of_nonneg_right ?_ hu
            calc (n : ℝ) = c * (c⁻¹ * (n : ℝ)) := by field_simp [hcpos.ne']
              _ ≤ c * (k : ℝ) := mul_le_mul_of_nonneg_left hk hcpos.le
          have hle1 : (c • w) ⊓ n • u ≤ c • (w ⊓ k • u) := by
            rw [hinf_smul c hcpos]
            exact inf_le_inf_left (c • w) hle_u
          have hsub := nonneg_iff.mp hφ _ (sub_nonneg.mpr hle1)
          rw [map_sub, map_smul, smul_eq_mul] at hsub
          have hsup := le_csSup (hSbdd hw) ⟨k, rfl⟩
          nlinarith
        · rw [← le_div_iff₀' hcpos]
          refine csSup_le (hSne w) ?_
          rintro _ ⟨n, rfl⟩
          rw [le_div_iff₀' hcpos]
          obtain ⟨k, hk⟩ := exists_nat_ge (c * (n : ℝ))
          have hle_u : c • (n • u) ≤ k • u := by
            rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
            exact smul_le_smul_of_nonneg_right hk hu
          have hle1 : c • (w ⊓ n • u) ≤ (c • w) ⊓ k • u := by
            rw [hinf_smul c hcpos]
            exact inf_le_inf_left (c • w) hle_u
          have hsub := nonneg_iff.mp hφ _ (sub_nonneg.mpr hle1)
          rw [map_sub, map_smul, smul_eq_mul] at hsub
          have hsup := le_csSup (hSbdd (smul_nonneg hcpos.le hw)) ⟨k, rfl⟩
          linarith
  let ψ₀ : Z →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ σ w⁺ - σ w⁻
      map_add' := fun x y ↦ by
        have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
          sub_eq_sub_iff_add_eq_add.mp <| by
            rw [posPart_sub_negPart]
            conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
            abel
        have hσ := congrArg σ h
        rw [hσ_add (posPart_nonneg _) (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
          hσ_add (negPart_nonneg x) (negPart_nonneg y),
          hσ_add (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg _),
          hσ_add (posPart_nonneg x) (posPart_nonneg y)] at hσ
        linarith
      map_smul' := fun c x ↦ by
        have hpos : ∀ {a : ℝ} (_ : 0 ≤ a) (z : Z), (a • z)⁺ = a • z⁺ := fun {a} ha z ↦ by
          rcases ha.eq_or_lt with rfl | hapos
          · simp
          · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
              ((OrderIso.smulRight (β := Z) hapos).map_sup z 0).symm
        have hneg : ∀ {a : ℝ} (_ : 0 ≤ a) (z : Z), (a • z)⁻ = a • z⁻ := fun {a} ha z ↦ by
          rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
        simp only [RingHom.id_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · rw [hpos hc, hneg hc, hσ_smul hc (posPart_nonneg x),
            hσ_smul hc (negPart_nonneg x), mul_sub]
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
            hσ_smul hnc (negPart_nonneg x), hσ_smul hnc (posPart_nonneg x)]
          ring }
  have hbound : ∀ w : Z, ‖ψ₀ w‖ ≤ ‖φ‖ * ‖w‖ := fun w ↦ by
    change ‖σ w⁺ - σ w⁻‖ ≤ ‖φ‖ * ‖w‖
    rw [Real.norm_eq_abs]
    have hp0 := hσ_nonneg (posPart_nonneg w)
    have hn0 := hσ_nonneg (negPart_nonneg w)
    have hsum : σ w⁺ + σ w⁻ ≤ ofOrderedDual φ |w| := by
      rw [← hσ_add (posPart_nonneg w) (negPart_nonneg w), posPart_add_negPart]
      exact hσ_le (abs_nonneg w)
    have hφabs : ofOrderedDual φ |w| ≤ ‖φ‖ * ‖w‖ := by
      calc ofOrderedDual φ |w| ≤ ‖ofOrderedDual φ |w|‖ := Real.le_norm_self _
        _ ≤ ‖ofOrderedDual φ‖ * ‖|w|‖ := (ofOrderedDual φ).le_opNorm |w|
        _ = ‖φ‖ * ‖w‖ := by rw [norm_ofOrderedDual, norm_abs_eq_norm]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hsum.trans hφabs)
  toOrderedDual (ψ₀.mkContinuous ‖φ‖ hbound)

private lemma bandRestriction_apply_of_nonneg {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    (φ : OrderedDual Z) (hφ : 0 ≤ φ) (u : Z) (hu : 0 ≤ u) {w : Z} (hw : 0 ≤ w) :
    ofOrderedDual (bandRestriction φ hφ u hu) w =
      sSup {r : ℝ | ∃ n : ℕ, r = ofOrderedDual φ (w ⊓ n • u)} := by
  have h0 : sSup {r : ℝ | ∃ n : ℕ, r = ofOrderedDual φ ((0 : Z) ⊓ n • u)} = 0 := by
    have hset : {r : ℝ | ∃ n : ℕ, r = ofOrderedDual φ ((0 : Z) ⊓ n • u)} = {0} := by
      ext r
      refine ⟨?_, fun hr ↦ ⟨0, by simp [mem_singleton_iff.mp hr]⟩⟩
      rintro ⟨n, rfl⟩
      rw [inf_eq_left.mpr (nsmul_nonneg hu n), map_zero, mem_singleton_iff]
    rw [hset, csSup_singleton]
  change sSup {r : ℝ | ∃ n : ℕ, r = ofOrderedDual φ (w⁺ ⊓ n • u)} -
      sSup {r : ℝ | ∃ n : ℕ, r = ofOrderedDual φ (w⁻ ⊓ n • u)} = _
  rw [posPart_eq_self.mpr hw, negPart_eq_zero.mpr hw, h0, sub_zero]

private lemma bandRestriction_nonneg_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    (φ : OrderedDual Z) (hφ : 0 ≤ φ) (u : Z) (hu : 0 ≤ u) :
    0 ≤ bandRestriction φ hφ u hu ∧ bandRestriction φ hφ u hu ≤ φ := by
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · change 0 ≤ ofOrderedDual (bandRestriction φ hφ u hu) w
    rw [bandRestriction_apply_of_nonneg φ hφ u hu hw]
    refine le_csSup ⟨ofOrderedDual φ w, ?_⟩ ⟨0, by simp [inf_eq_right.mpr hw]⟩
    rintro _ ⟨n, rfl⟩
    have hsub := nonneg_iff.mp hφ _ (sub_nonneg.mpr (inf_le_left : w ⊓ n • u ≤ w))
    rw [map_sub] at hsub
    linarith
  · rw [bandRestriction_apply_of_nonneg φ hφ u hu hw]
    refine csSup_le ⟨ofOrderedDual φ (w ⊓ 0 • u), 0, rfl⟩ ?_
    rintro _ ⟨n, rfl⟩
    have hsub := nonneg_iff.mp hφ _ (sub_nonneg.mpr (inf_le_left : w ⊓ n • u ≤ w))
    rw [map_sub] at hsub
    linarith

private lemma bandRestriction_apply_self {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    (φ : OrderedDual Z) (hφ : 0 ≤ φ) (u : Z) (hu : 0 ≤ u) :
    ofOrderedDual (bandRestriction φ hφ u hu) u = ofOrderedDual φ u := by
  rw [bandRestriction_apply_of_nonneg φ hφ u hu hu]
  refine le_antisymm (csSup_le ⟨ofOrderedDual φ (u ⊓ 0 • u), 0, rfl⟩ ?_) ?_
  · rintro _ ⟨n, rfl⟩
    have hsub := nonneg_iff.mp hφ _ (sub_nonneg.mpr (inf_le_left : u ⊓ n • u ≤ u))
    rw [map_sub] at hsub
    linarith
  · refine le_csSup ⟨ofOrderedDual φ u, ?_⟩ ⟨1, by simp⟩
    rintro _ ⟨n, rfl⟩
    have hsub := nonneg_iff.mp hφ _ (sub_nonneg.mpr (inf_le_left : u ⊓ n • u ≤ u))
    rw [map_sub] at hsub
    linarith

private lemma bandRestriction_apply_of_inf_eq_zero {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    (φ : OrderedDual Z) (hφ : 0 ≤ φ) {u v : Z} (hu : 0 ≤ u) (hv : 0 ≤ v) (hdisj : v ⊓ u = 0) :
    ofOrderedDual (bandRestriction φ hφ u hu) v = 0 := by
  rw [bandRestriction_apply_of_nonneg φ hφ u hu hv]
  have hset : {r : ℝ | ∃ n : ℕ, r = ofOrderedDual φ (v ⊓ n • u)} = {0} := by
    ext r
    refine ⟨?_, fun hr ↦ ⟨0, by simp [mem_singleton_iff.mp hr, inf_eq_right.mpr hv]⟩⟩
    rintro ⟨n, rfl⟩
    rw [BanachLattice.inf_nsmul_eq_zero hv hu hdisj n, map_zero, mem_singleton_iff]
  rw [hset, csSup_singleton]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z]
  [PosSMulMono ℝ Z] [HasSolidNorm Z]

/-- **Huijsmans–de Pagter bidual lattice preservation (`⁺`)**: `OrderedDual.inclusionCLM`
preserves positive parts for every normed Riesz space `Z`. -/
@[simp, grind =]
theorem inclusionCLM_posPart (z : Z) : inclusionCLM z⁺ = (inclusionCLM z)⁺ := by
  refine le_antisymm ?_ ?_
  · intro φ hφ
    let ψ := bandRestriction φ hφ z⁺ (posPart_nonneg z)
    obtain ⟨hψ0, hψφ⟩ := bandRestriction_nonneg_le φ hφ z⁺ (posPart_nonneg z)
    have hψ_pos : ofOrderedDual ψ z⁺ = ofOrderedDual φ z⁺ :=
      bandRestriction_apply_self φ hφ z⁺ (posPart_nonneg z)
    have hψ_neg : ofOrderedDual ψ z⁻ = 0 :=
      bandRestriction_apply_of_inf_eq_zero φ hφ (posPart_nonneg z) (negPart_nonneg z)
        (by rw [inf_comm]; exact posPart_inf_negPart_eq_zero z)
    have hψ_z : ofOrderedDual ψ z = ofOrderedDual φ z⁺ := by
      calc ofOrderedDual ψ z = ofOrderedDual ψ (z⁺ - z⁻) := by rw [posPart_sub_negPart]
        _ = ofOrderedDual ψ z⁺ - ofOrderedDual ψ z⁻ := map_sub _ _ _
        _ = ofOrderedDual φ z⁺ := by rw [hψ_pos, hψ_neg, sub_zero]
    have h1 : ofOrderedDual (inclusionCLM z) ψ ≤ ofOrderedDual (inclusionCLM z)⁺ ψ :=
      (le_posPart (inclusionCLM z) : inclusionCLM z ≤ (inclusionCLM z)⁺) ψ hψ0
    have h2 : ofOrderedDual (inclusionCLM z)⁺ ψ ≤ ofOrderedDual (inclusionCLM z)⁺ φ := by
      have hsub := nonneg_iff.mp (posPart_nonneg (inclusionCLM z)) (φ - ψ) (sub_nonneg.mpr hψφ)
      rw [map_sub] at hsub
      linarith
    have hle := h1.trans h2
    rw [inclusionCLM_apply] at hle
    change ofOrderedDual (inclusionCLM z⁺) φ ≤ ofOrderedDual (inclusionCLM z)⁺ φ
    rw [inclusionCLM_apply]
    linarith [hψ_z]
  · exact sup_le (inclusion_le_iff.mpr (le_posPart z))
      (by rw [← map_zero inclusionCLM, inclusion_le_iff]; exact posPart_nonneg z)

/-- **Huijsmans–de Pagter bidual lattice preservation (`⊔`)**: `OrderedDual.inclusionCLM`
preserves binary suprema for every normed Riesz space `Z`. -/
@[simp, grind =]
theorem inclusionCLM_sup (x y : Z) :
    inclusionCLM (x ⊔ y) = inclusionCLM x ⊔ inclusionCLM y := by
  have hx : x ⊔ y = (x - y)⁺ + y := by
    rw [posPart_def, sup_add, sub_add_cancel, zero_add]
  have hy : inclusionCLM x ⊔ inclusionCLM y =
      (inclusionCLM x - inclusionCLM y)⁺ + inclusionCLM y := by
    rw [posPart_def, sup_add, sub_add_cancel, zero_add]
  rw [hx, map_add, inclusionCLM_posPart, map_sub, ← hy]

/-- **Huijsmans–de Pagter bidual lattice preservation (`⊓`)**: `OrderedDual.inclusionCLM`
preserves binary infima for every normed Riesz space `Z`. -/
@[simp, grind =]
theorem inclusionCLM_inf (x y : Z) :
    inclusionCLM (x ⊓ y) = inclusionCLM x ⊓ inclusionCLM y := by
  have h := inclusionCLM_sup (-x) (-y)
  rw [← neg_inf, map_neg, map_neg, map_neg, ← neg_inf] at h
  exact neg_inj.mp h

/-- **Huijsmans–de Pagter bidual lattice preservation (`⁻`)**: `OrderedDual.inclusionCLM`
preserves negative parts for every normed Riesz space `Z`. -/
@[simp, grind =]
theorem inclusionCLM_negPart (z : Z) : inclusionCLM z⁻ = (inclusionCLM z)⁻ := by
  have h : z⁻ = (-z)⁺ := (posPart_neg z).symm
  have h2 : (inclusionCLM z)⁻ = (-inclusionCLM z)⁺ := (posPart_neg (inclusionCLM z)).symm
  rw [h, h2, inclusionCLM_posPart, map_neg]

/-- **Huijsmans–de Pagter bidual lattice preservation (`|·|`)**: `OrderedDual.inclusionCLM`
preserves lattice absolute values for every normed Riesz space `Z`. -/
@[simp, grind =]
theorem inclusionCLM_abs (z : Z) : inclusionCLM |z| = |inclusionCLM z| := by
  rw [← posPart_add_negPart z, map_add, inclusionCLM_posPart, inclusionCLM_negPart,
    posPart_add_negPart]

end HuijsmansDePagter

end OrderedDual

/-! ### Kakutani's Representation Theorem for AM-Spaces with Unit -/

namespace BanachLattice

section KakutaniUnit

/-- The compact Hausdorff spectrum `K` of an ordered real normed space `(X, e)` consisting of
positive norm-`≤ 1` weak-\* functionals satisfying `φ e = 1` and `φ (x ⊔ y) = max (φ x) (φ y)`. -/
def KakutaniSpectrum (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    (e : X) : Type _ :=
  {φ : WeakDual ℝ X //
    (∀ x : X, 0 ≤ x → 0 ≤ φ x) ∧ φ e = 1 ∧ ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧
      ∀ x y : X, φ (x ⊔ y) = max (φ x) (φ y)}

instance instTopologicalSpaceKakutaniSpectrum {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] (e : X) : TopologicalSpace (KakutaniSpectrum X e) :=
  inferInstanceAs <| TopologicalSpace {φ : WeakDual ℝ X //
    (∀ x : X, 0 ≤ x → 0 ≤ φ x) ∧ φ e = 1 ∧ ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧
      ∀ x y : X, φ (x ⊔ y) = max (φ x) (φ y)}

instance instT2SpaceKakutaniSpectrum {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] (e : X) : T2Space (KakutaniSpectrum X e) :=
  inferInstanceAs <| T2Space {φ : WeakDual ℝ X //
    (∀ x : X, 0 ≤ x → 0 ≤ φ x) ∧ φ e = 1 ∧ ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧
      ∀ x y : X, φ (x ⊔ y) = max (φ x) (φ y)}

private def kakutaniUnitStateSet (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Preorder X] (e : X) : Set (WeakDual ℝ X) :=
  {φ : WeakDual ℝ X | (∀ x : X, 0 ≤ x → 0 ≤ φ x) ∧ φ e = 1 ∧ ‖WeakDual.toStrongDual φ‖ ≤ 1}

private lemma isClosed_kakutaniUnitStateSet {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Preorder X] (e : X) :
    IsClosed (kakutaniUnitStateSet X e) := by
  have heq : kakutaniUnitStateSet X e =
      (⋂ x : {x : X // 0 ≤ x}, (fun φ : WeakDual ℝ X ↦ φ x.val) ⁻¹' Ici 0) ∩
      ((fun φ : WeakDual ℝ X ↦ φ e) ⁻¹' {1}) ∩
      (WeakDual.toStrongDual ⁻¹' closedBall 0 1) := by
    ext φ
    simp only [kakutaniUnitStateSet, mem_inter_iff, mem_iInter, mem_preimage, mem_Ici,
      mem_singleton_iff, Metric.mem_closedBall, dist_zero_right, Subtype.forall]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun a ha ↦ h1 a ha, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun a ha ↦ h1 a ha, h2, h3⟩
  rw [heq]
  exact ((isClosed_iInter fun x : {x : X // 0 ≤ x} ↦
      isClosed_Ici.preimage (WeakDual.continuous_eval continuous_id x.val)).inter
    (isClosed_singleton.preimage (WeakDual.continuous_eval continuous_id e))).inter
    (WeakDual.isClosed_closedBall 0 1)

private lemma isCompact_kakutaniUnitStateSet {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Preorder X] (e : X) :
    IsCompact (kakutaniUnitStateSet X e) :=
  (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1).of_isClosed_subset
    (isClosed_kakutaniUnitStateSet e) fun _ h ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using h.2.2

private lemma convex_kakutaniUnitStateSet {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Preorder X] (e : X) :
    Convex ℝ (kakutaniUnitStateSet X e) := by
  rintro φ hφ ψ hψ a b ha hb hab
  refine ⟨fun x hx ↦ add_nonneg (mul_nonneg ha (hφ.1 x hx)) (mul_nonneg hb (hψ.1 x hx)), ?_, ?_⟩
  · change a * φ e + b * ψ e = 1
    rw [hφ.2.1, hψ.2.1]
    linarith
  · change ‖a • WeakDual.toStrongDual φ + b • WeakDual.toStrongDual ψ‖ ≤ 1
    calc ‖a • WeakDual.toStrongDual φ + b • WeakDual.toStrongDual ψ‖
        ≤ ‖a • WeakDual.toStrongDual φ‖ + ‖b • WeakDual.toStrongDual ψ‖ := norm_add_le _ _
      _ = a * ‖WeakDual.toStrongDual φ‖ + b * ‖WeakDual.toStrongDual ψ‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hφ.2.2 ha) (mul_le_mul_of_nonneg_left hψ.2.2 hb)
      _ = 1 := by linarith

instance instCompactSpaceKakutaniSpectrum {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] (e : X) : CompactSpace (KakutaniSpectrum X e) := by
  let S : Set (WeakDual ℝ X) :=
    {φ : WeakDual ℝ X | (∀ x : X, 0 ≤ x → 0 ≤ φ x) ∧ φ e = 1 ∧ ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧
      ∀ x y : X, φ (x ⊔ y) = max (φ x) (φ y)}
  have hS_eq : S = kakutaniUnitStateSet X e ∩
      ⋂ p : X × X, {φ : WeakDual ℝ X | φ (p.1 ⊔ p.2) = max (φ p.1) (φ p.2)} := by
    ext φ
    simp only [S, kakutaniUnitStateSet, mem_inter_iff, mem_iInter, Prod.forall]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine (isClosed_kakutaniUnitStateSet e).inter (isClosed_iInter fun p ↦ ?_)
    exact isClosed_eq (WeakDual.continuous_eval continuous_id (p.1 ⊔ p.2))
      ((WeakDual.continuous_eval continuous_id p.1).max
        (WeakDual.continuous_eval continuous_id p.2))
  have hS_comp : IsCompact S :=
    (isCompact_kakutaniUnitStateSet e).of_isClosed_subset hS_closed fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  exact isCompact_iff_compactSpace.mp hS_comp

private lemma mem_kakutaniSpectrum_of_mem_extremePoints {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) {φ : WeakDual ℝ X}
    (hφ : φ ∈ (kakutaniUnitStateSet X e).extremePoints ℝ) :
    ∀ x y : X, φ (x ⊔ y) = max (φ x) (φ y) := by
  have : HasSolidNorm X := he.hasSolidNorm
  have hφS := hφ.1
  let φ₀ : OrderedDual X := OrderedDual.toOrderedDual (WeakDual.toStrongDual φ)
  have hφ₀_pos : 0 ≤ φ₀ := OrderedDual.nonneg_iff.mpr fun x hx ↦ hφS.1 x hx
  have hdisj : ∀ ⦃u v : X⦄, 0 ≤ u → 0 ≤ v → u ⊓ v = 0 → φ u = 0 ∨ φ v = 0 := by
    intro u v hu hv huv
    let ψ : OrderedDual X := OrderedDual.bandRestriction φ₀ hφ₀_pos u hu
    obtain ⟨hψ0, hψφ⟩ := OrderedDual.bandRestriction_nonneg_le φ₀ hφ₀_pos u hu
    let t : ℝ := OrderedDual.ofOrderedDual ψ e
    have ht0 : 0 ≤ t := hψ0 e he.nonneg_unit
    have ht1 : t ≤ 1 := by
      have h1 := hψφ e he.nonneg_unit
      change t ≤ φ e at h1
      rwa [hφS.2.1] at h1
    have hψ_norm : ‖ψ‖ = t :=
      ((isAMSpaceWithUnit_iff_forall_orderedDual_apply_eq_norm.mp he).2 ψ hψ0).symm
    have hφψ_norm : ‖φ₀ - ψ‖ = 1 - t := by
      have h1 := ((isAMSpaceWithUnit_iff_forall_orderedDual_apply_eq_norm.mp he).2 (φ₀ - ψ)
        (sub_nonneg.mpr hψφ)).symm
      change ‖φ₀ - ψ‖ = OrderedDual.ofOrderedDual (φ₀ - ψ) e at h1
      rw [map_sub] at h1
      have hφe : OrderedDual.ofOrderedDual φ₀ e = 1 := hφS.2.1
      change ‖φ₀ - ψ‖ = OrderedDual.ofOrderedDual φ₀ e - OrderedDual.ofOrderedDual ψ e at h1
      rw [hφe] at h1
      exact h1
    by_cases ht0_eq : t = 0
    · have hψ_zero : ψ = 0 := norm_eq_zero.mp (hψ_norm.trans ht0_eq)
      left
      have hself := OrderedDual.bandRestriction_apply_self φ₀ hφ₀_pos u hu
      simpa [ψ, hψ_zero, φ₀] using hself.symm
    · by_cases ht1_eq : t = 1
      · have hdiff_zero : φ₀ - ψ = 0 := norm_eq_zero.mp (by rw [hφψ_norm, ht1_eq, sub_self])
        have hψ_eq : ψ = φ₀ := (sub_eq_zero.mp hdiff_zero).symm
        right
        have hzero := OrderedDual.bandRestriction_apply_of_inf_eq_zero φ₀ hφ₀_pos hu hv
          (inf_comm v u ▸ huv)
        simpa [ψ, hψ_eq, φ₀] using hzero
      · have htpos : 0 < t := ht0.lt_of_ne' ht0_eq
        have htlt1 : t < 1 := ht1.lt_of_ne ht1_eq
        let φ₁ : WeakDual ℝ X := StrongDual.toWeakDual (OrderedDual.ofOrderedDual (t⁻¹ • ψ))
        let φ₂ : WeakDual ℝ X :=
          StrongDual.toWeakDual (OrderedDual.ofOrderedDual ((1 - t)⁻¹ • (φ₀ - ψ)))
        have hφ₁S : φ₁ ∈ kakutaniUnitStateSet X e := by
          refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
          · change 0 ≤ t⁻¹ * OrderedDual.ofOrderedDual ψ x
            exact mul_nonneg (inv_nonneg.mpr htpos.le) (hψ0 x hx)
          · change t⁻¹ * OrderedDual.ofOrderedDual ψ e = 1
            exact inv_mul_cancel₀ ht0_eq
          · rw [StrongDual.toStrongDual_toWeakDual, OrderedDual.norm_ofOrderedDual, norm_smul,
              Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos), hψ_norm,
              inv_mul_cancel₀ ht0_eq]
        have hφ₂S : φ₂ ∈ kakutaniUnitStateSet X e := by
          refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
          · change 0 ≤ (1 - t)⁻¹ * (φ x - OrderedDual.ofOrderedDual ψ x)
            exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr htlt1).le)
              (sub_nonneg.mpr (hψφ x hx))
          · change (1 - t)⁻¹ * (φ e - OrderedDual.ofOrderedDual ψ e) = 1
            rw [hφS.2.1]
            exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm ht1_eq))
          · rw [StrongDual.toStrongDual_toWeakDual, OrderedDual.norm_ofOrderedDual, norm_smul,
              Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr htlt1)), hφψ_norm,
              inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm ht1_eq))]
        have hseg : φ ∈ openSegment ℝ φ₁ φ₂ := by
          refine ⟨t, 1 - t, htpos, sub_pos.mpr htlt1, by ring, ?_⟩
          refine DFunLike.ext _ _ fun x ↦ ?_
          change t * (t⁻¹ * OrderedDual.ofOrderedDual ψ x) +
            (1 - t) * ((1 - t)⁻¹ * (φ x - OrderedDual.ofOrderedDual ψ x)) = φ x
          rw [mul_inv_cancel_left₀ ht0_eq, mul_inv_cancel_left₀ (sub_ne_zero.mpr (Ne.symm ht1_eq))]
          ring
        have hφ₁_eq : φ₁ = φ := hφ.2 hφ₁S hφ₂S hseg
        have hψ_eq : ψ = t • φ₀ := by
          ext x
          have hx := congrArg (fun f : WeakDual ℝ X ↦ f x) hφ₁_eq
          change t⁻¹ * OrderedDual.ofOrderedDual ψ x = φ x at hx
          calc OrderedDual.ofOrderedDual ψ x = t * (t⁻¹ * OrderedDual.ofOrderedDual ψ x) :=
                (mul_inv_cancel_left₀ ht0_eq _).symm
            _ = t * φ x := by rw [hx]
            _ = OrderedDual.ofOrderedDual (t • φ₀) x := rfl
        right
        have hzero := OrderedDual.bandRestriction_apply_of_inf_eq_zero φ₀ hφ₀_pos hu hv
          (inf_comm v u ▸ huv)
        change OrderedDual.ofOrderedDual ψ v = 0 at hzero
        rw [hψ_eq, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left ht0_eq
  intro x y
  let u : X := (x - y)⁺
  let v : X := (x - y)⁻
  have hu : 0 ≤ u := posPart_nonneg (x - y)
  have hv : 0 ≤ v := negPart_nonneg (x - y)
  have huv : u ⊓ v = 0 := posPart_inf_negPart_eq_zero (x - y)
  rcases hdisj hu hv huv with hfu | hfv
  · have hxy_eq : x ⊔ y = y + u := by
      have h1 : x ⊔ y = (x - y)⁺ + y := by
        rw [posPart_def, sup_add, sub_add_cancel, zero_add]
      rw [h1, add_comm]
    have hxy_le : φ x ≤ φ y := by
      have hsub : x - y = u - v := (posPart_sub_negPart (x - y)).symm
      have hv_eq : φ x - φ y = -φ v := by
        calc φ x - φ y = φ (x - y) := (map_sub φ x y).symm
          _ = φ (u - v) := by rw [hsub]
          _ = φ u - φ v := map_sub φ u v
          _ = -φ v := by rw [hfu, zero_sub]
      linarith [hφS.1 v hv]
    rw [hxy_eq, map_add, hfu, add_zero, max_eq_right hxy_le]
  · have hyx_eq : x ⊔ y = x + v := by
      have h1 : y ⊔ x = (y - x)⁺ + x := by
        rw [posPart_def, sup_add, sub_add_cancel, zero_add]
      rw [sup_comm, h1, show y - x = -(x - y) by abel, posPart_neg, add_comm]
    have hyx_le : φ y ≤ φ x := by
      have hsub : x - y = u - v := (posPart_sub_negPart (x - y)).symm
      have hv_eq : φ x - φ y = φ u := by
        calc φ x - φ y = φ (x - y) := (map_sub φ x y).symm
          _ = φ (u - v) := by rw [hsub]
          _ = φ u - φ v := map_sub φ u v
          _ = φ u := by rw [hfv, sub_zero]
      linarith [hφS.1 u hu]
    rw [hyx_eq, map_add, hfv, add_zero, max_eq_left hyx_le]

private lemma exists_kakutaniSpectrum_abs_apply_eq_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) {x : X} (hx : x ≠ 0) :
    ∃ φ : KakutaniSpectrum X e, |φ.val x| = ‖x‖ := by
  have : HasSolidNorm X := he.hasSolidNorm
  obtain ⟨η, hη_norm, hηx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  let ψ : OrderedDual X := |OrderedDual.toOrderedDual η|
  have hψ0 : 0 ≤ ψ := abs_nonneg _
  have hψ_norm : ‖ψ‖ ≤ 1 := by
    change ‖|OrderedDual.toOrderedDual η|‖ ≤ 1
    rw [norm_abs_eq_norm, OrderedDual.norm_toOrderedDual]
    exact hη_norm.le
  have hψe : OrderedDual.ofOrderedDual ψ e = ‖ψ‖ :=
    (isAMSpaceWithUnit_iff_forall_orderedDual_apply_eq_norm.mp he).2 ψ hψ0
  have hψ_ge : ‖x‖ ≤ OrderedDual.ofOrderedDual ψ |x| := by
    have h1 : OrderedDual.ofOrderedDual (OrderedDual.toOrderedDual η) x ≤
        OrderedDual.ofOrderedDual ψ |x| := by
      have hpos : OrderedDual.ofOrderedDual (OrderedDual.toOrderedDual η) x⁺ ≤
          OrderedDual.ofOrderedDual ψ x⁺ :=
        (le_abs_self (OrderedDual.toOrderedDual η)) x⁺ (posPart_nonneg x)
      have hneg : -(OrderedDual.ofOrderedDual (OrderedDual.toOrderedDual η) x⁻) ≤
          OrderedDual.ofOrderedDual ψ x⁻ := by
        have hle := (neg_le_abs (OrderedDual.toOrderedDual η)) x⁻ (negPart_nonneg x)
        rw [map_neg] at hle
        exact hle
      have hx_sub : OrderedDual.ofOrderedDual (OrderedDual.toOrderedDual η) x =
          OrderedDual.ofOrderedDual (OrderedDual.toOrderedDual η) x⁺ -
            OrderedDual.ofOrderedDual (OrderedDual.toOrderedDual η) x⁻ := by
        rw [← map_sub, posPart_sub_negPart]
      have hψ_add : OrderedDual.ofOrderedDual ψ |x| =
          OrderedDual.ofOrderedDual ψ x⁺ + OrderedDual.ofOrderedDual ψ x⁻ := by
        rw [← map_add, posPart_add_negPart]
      linarith
    rwa [OrderedDual.ofOrderedDual_toOrderedDual, hηx] at h1
  have hψ_le : OrderedDual.ofOrderedDual ψ |x| ≤ ‖x‖ := by
    calc OrderedDual.ofOrderedDual ψ |x| ≤ ‖OrderedDual.ofOrderedDual ψ |x|‖ := Real.le_norm_self _
      _ ≤ ‖OrderedDual.ofOrderedDual ψ‖ * ‖|x|‖ := (OrderedDual.ofOrderedDual ψ).le_opNorm |x|
      _ ≤ 1 * ‖x‖ := by
        rw [OrderedDual.norm_ofOrderedDual]
        have habs : ‖|x|‖ = ‖x‖ := norm_abs_eq_norm x
        rw [habs]
        exact mul_le_mul_of_nonneg_right hψ_norm (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖
  have hψ_eq : OrderedDual.ofOrderedDual ψ |x| = ‖x‖ := le_antisymm hψ_le hψ_ge
  have hψ_norm_eq : ‖ψ‖ = 1 := by
    refine le_antisymm hψ_norm ?_
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : ‖x‖ ≤ ‖ψ‖ * ‖x‖ := by
      calc ‖x‖ = OrderedDual.ofOrderedDual ψ |x| := hψ_eq.symm
        _ ≤ ‖OrderedDual.ofOrderedDual ψ |x|‖ := Real.le_norm_self _
        _ ≤ ‖OrderedDual.ofOrderedDual ψ‖ * ‖|x|‖ := (OrderedDual.ofOrderedDual ψ).le_opNorm |x|
        _ = ‖ψ‖ * ‖x‖ := by
          rw [OrderedDual.norm_ofOrderedDual]
          have habs : ‖|x|‖ = ‖x‖ := norm_abs_eq_norm x
          rw [habs]
    exact one_le_of_le_mul_right₀ hxp h1
  let ψw : WeakDual ℝ X := StrongDual.toWeakDual (OrderedDual.ofOrderedDual ψ)
  have hψwS : ψw ∈ kakutaniUnitStateSet X e := by
    refine ⟨fun y hy ↦ hψ0 y hy, ?_, ?_⟩
    · change OrderedDual.ofOrderedDual ψ e = 1
      rw [hψe, hψ_norm_eq]
    · rw [StrongDual.toStrongDual_toWeakDual, OrderedDual.norm_ofOrderedDual]
      exact hψ_norm
  let l : StrongDual ℝ (WeakDual ℝ X) :=
    { toLinearMap :=
        { toFun := fun φ ↦ φ |x|
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := WeakDual.continuous_eval continuous_id |x| }
  let F : Set (WeakDual ℝ X) := l.toExposed (kakutaniUnitStateSet X e)
  have hF_exp : IsExposed ℝ (kakutaniUnitStateSet X e) F := ContinuousLinearMap.toExposed.isExposed
  have hψwF : ψw ∈ F := by
    refine ⟨hψwS, fun φ hφS ↦ ?_⟩
    change φ |x| ≤ ψw |x|
    have hle : φ |x| ≤ ‖x‖ := by
      calc φ |x| ≤ ‖WeakDual.toStrongDual φ |x|‖ := Real.le_norm_self _
        _ ≤ ‖WeakDual.toStrongDual φ‖ * ‖|x|‖ := (WeakDual.toStrongDual φ).le_opNorm |x|
        _ ≤ 1 * ‖x‖ := by
          rw [norm_abs_eq_norm]; exact mul_le_mul_of_nonneg_right hφS.2.2 (norm_nonneg x)
        _ = ‖x‖ := one_mul ‖x‖
    have hψw_eq : ψw |x| = ‖x‖ := hψ_eq
    linarith
  have hF_comp : IsCompact F := hF_exp.isCompact (isCompact_kakutaniUnitStateSet e)
  have : LocallyConvexSpace ℝ (WeakDual ℝ X) := WeakBilin.locallyConvexSpace
  obtain ⟨φ, hφ_ext⟩ := hF_comp.extremePoints_nonempty ⟨ψw, hψwF⟩
  have hφS_ext : φ ∈ (kakutaniUnitStateSet X e).extremePoints ℝ :=
    hF_exp.isExtreme.extremePoints_subset_extremePoints hφ_ext
  have hφK : φ ∈ {φ : WeakDual ℝ X | (∀ z : X, 0 ≤ z → 0 ≤ φ z) ∧ φ e = 1 ∧
      ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ ∀ u v : X, φ (u ⊔ v) = max (φ u) (φ v)} :=
    ⟨hφS_ext.1.1, hφS_ext.1.2.1, hφS_ext.1.2.2,
      mem_kakutaniSpectrum_of_mem_extremePoints he hφS_ext⟩
  have hφ_abs_ge : ‖x‖ ≤ φ |x| := by
    have h1 := hφ_ext.1.2 ψw hψwS
    change ψw |x| ≤ φ |x| at h1
    have hψw_eq : ψw |x| = ‖x‖ := hψ_eq
    linarith
  have hφ_abs_le : φ |x| ≤ ‖x‖ := by
    calc φ |x| ≤ ‖WeakDual.toStrongDual φ |x|‖ := Real.le_norm_self _
      _ ≤ ‖WeakDual.toStrongDual φ‖ * ‖|x|‖ := (WeakDual.toStrongDual φ).le_opNorm |x|
      _ ≤ 1 * ‖x‖ := by
        rw [norm_abs_eq_norm]; exact mul_le_mul_of_nonneg_right hφK.2.2.1 (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖
  have hφ_abs_eq : φ |x| = ‖x‖ := le_antisymm hφ_abs_le hφ_abs_ge
  have hφ_neg : φ (-x) = -φ x := map_neg φ x
  have hmax : φ |x| = max (φ x) (-φ x) := by
    change φ (x ⊔ -x) = max (φ x) (-φ x)
    rw [hφK.2.2.2 x (-x), hφ_neg]
  refine ⟨⟨φ, hφK⟩, ?_⟩
  rw [← abs_eq_max_neg] at hmax
  exact hmax.symm.trans hφ_abs_eq

/-- Evaluation linear isometry `X →ₗᵢ[ℝ] C(KakutaniSpectrum X e, ℝ)` for an AM-space with unit `e`.
-/
noncomputable def kakutaniEvalLinearIsometry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) : X →ₗᵢ[ℝ] C(KakutaniSpectrum X e, ℝ) where
  toFun x := ⟨fun φ ↦ φ.val x,
    (WeakDual.continuous_eval continuous_id x).comp continuous_subtypeVal⟩
  map_add' _ _ := by ext φ; simp
  map_smul' _ _ := by ext φ; simp
  norm_map' x := by
    have : HasSolidNorm X := he.hasSolidNorm
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun φ ↦ ?_
      change ‖φ.val x‖ ≤ ‖x‖
      calc ‖φ.val x‖ ≤ ‖WeakDual.toStrongDual φ.val‖ * ‖x‖ :=
          (WeakDual.toStrongDual φ.val).le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right φ.property.2.2.1 (norm_nonneg x)
        _ = ‖x‖ := one_mul ‖x‖
    · by_cases hx : x = 0
      · simp [hx]
      · obtain ⟨φ, hφ⟩ := exists_kakutaniSpectrum_abs_apply_eq_norm he hx
        let g : C(KakutaniSpectrum X e, ℝ) :=
          ⟨fun φ : KakutaniSpectrum X e ↦ φ.val x,
            (WeakDual.continuous_eval continuous_id x).comp continuous_subtypeVal⟩
        calc ‖x‖ = ‖g φ‖ := by simp [g, Real.norm_eq_abs, hφ]
          _ ≤ ‖g‖ := g.norm_coe_le_norm φ

@[simp, grind =]
theorem kakutaniEvalLinearIsometry_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) (x : X) (φ : KakutaniSpectrum X e) :
    kakutaniEvalLinearIsometry he x φ = φ.val x := rfl

/-- The evaluation linear isometry `kakutaniEvalLinearIsometry he` is surjective onto
`C(KakutaniSpectrum X e, ℝ)` whenever `X` is complete. -/
theorem kakutaniEvalLinearIsometry_surjective {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) :
    Function.Surjective (kakutaniEvalLinearIsometry he) := by
  let ev := kakutaniEvalLinearIsometry he
  let L : Set C(KakutaniSpectrum X e, ℝ) := Set.range ev
  have hsup : ∀ x y : X, ev (x ⊔ y) = ev x ⊔ ev y := fun x y ↦ by
    ext φ; exact φ.property.2.2.2 x y
  have hinf : ∀ x y : X, ev (x ⊓ y) = ev x ⊓ ev y := fun x y ↦ by
    have h := hsup (-x) (-y)
    rw [← neg_inf, map_neg, map_neg, map_neg, ← neg_inf] at h
    exact neg_inj.mp h
  have hL_sup : ∀ f ∈ L, ∀ g ∈ L, f ⊔ g ∈ L := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊔ y, hsup x y⟩
  have hL_inf : ∀ f ∈ L, ∀ g ∈ L, f ⊓ g ∈ L := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊓ y, hinf x y⟩
  have hev_one : ev e = 1 := by
    ext φ; exact φ.property.2.1
  have hL_sep : L.SeparatesPointsStrongly := fun v φ₁ φ₂ ↦ by
    by_cases hφ : φ₁ = φ₂
    · subst hφ
      exact ⟨ev (v φ₁ • e), ⟨_, rfl⟩, by simp [hev_one], by simp [hev_one]⟩
    · have hne : (φ₁.val : WeakDual ℝ X) ≠ φ₂.val := Subtype.coe_ne_coe.mpr hφ
      obtain ⟨z, hz⟩ : ∃ z : X, φ₁.val z ≠ φ₂.val z := by
        by_contra! hall
        exact hne (DFunLike.ext _ _ hall)
      let d : ℝ := φ₁.val z - φ₂.val z
      have hd : d ≠ 0 := sub_ne_zero.mpr hz
      let a : ℝ := (v φ₁ - v φ₂) / d
      let b : ℝ := v φ₁ - a * φ₁.val z
      let x : X := a • z + b • e
      refine ⟨ev x, ⟨x, rfl⟩, ?_, ?_⟩
      · change ev (a • z + b • e) φ₁ = v φ₁
        rw [map_add, map_smul, map_smul, add_apply, smul_apply,
          smul_apply, hev_one, one_apply, smul_eq_mul, smul_eq_mul]
        change a * φ₁.val z + b * 1 = v φ₁
        dsimp [b]
        ring
      · change ev (a • z + b • e) φ₂ = v φ₂
        rw [map_add, map_smul, map_smul, add_apply, smul_apply,
          smul_apply, hev_one, one_apply, smul_eq_mul, smul_eq_mul]
        change a * φ₂.val z + b * 1 = v φ₂
        dsimp [a, b, d]
        field_simp [hd]
        ring
  have hclosure : closure L = ⊤ :=
    ContinuousMap.sublattice_closure_eq_top L ⟨0, 0, map_zero ev⟩ hL_inf hL_sup hL_sep
  have hclosed : IsClosed L :=
    ev.isometry.antilipschitzWith.isClosed_range ev.isometry.uniformContinuous
  rw [hclosed.closure_eq] at hclosure
  intro f
  have hf : f ∈ L := by rw [hclosure]; trivial
  exact hf

/-- Canonical Kakutani linear isometric equivalence `X ≃ₗᵢ[ℝ] C(KakutaniSpectrum X e, ℝ)` for a
complete AM-space with unit `e`. -/
noncomputable def kakutaniEquiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) : X ≃ₗᵢ[ℝ] C(KakutaniSpectrum X e, ℝ) :=
  LinearIsometryEquiv.ofSurjective (kakutaniEvalLinearIsometry he)
    (kakutaniEvalLinearIsometry_surjective he)

@[simp, grind =]
theorem kakutaniEquiv_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) (x : X) (φ : KakutaniSpectrum X e) :
    kakutaniEquiv he x φ = φ.val x := rfl

@[simp, grind =]
theorem kakutaniEquiv_unit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) :
    kakutaniEquiv he e = 1 := by
  ext φ
  rw [kakutaniEquiv_apply]
  exact φ.property.2.1

@[simp, grind =]
theorem kakutaniEquiv_sup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) (x y : X) :
    kakutaniEquiv he (x ⊔ y) = kakutaniEquiv he x ⊔ kakutaniEquiv he y := by
  ext φ
  rw [kakutaniEquiv_apply, ContinuousMap.sup_apply, kakutaniEquiv_apply, kakutaniEquiv_apply]
  exact φ.property.2.2.2 x y

@[simp, grind =]
theorem kakutaniEquiv_inf {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) (x y : X) :
    kakutaniEquiv he (x ⊓ y) = kakutaniEquiv he x ⊓ kakutaniEquiv he y := by
  have h := kakutaniEquiv_sup he (-x) (-y)
  rw [← neg_inf, map_neg, map_neg, map_neg, ← neg_inf] at h
  exact neg_inj.mp h

@[simp, grind =]
theorem kakutaniEquiv_le_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) {x y : X} :
    kakutaniEquiv he x ≤ kakutaniEquiv he y ↔ x ≤ y := by
  rw [← sup_eq_right, ← sup_eq_right, ← kakutaniEquiv_sup, (kakutaniEquiv he).injective.eq_iff]

/-- Canonical Kakutani lattice homomorphism `X →Latt C(KakutaniSpectrum X e, ℝ)`. -/
noncomputable def kakutaniLatticeHom {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) : LatticeHom X C(KakutaniSpectrum X e, ℝ) where
  toFun := kakutaniEquiv he
  map_sup' := kakutaniEquiv_sup he
  map_inf' := kakutaniEquiv_inf he

@[simp, grind =]
theorem kakutaniLatticeHom_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) (x : X) :
    kakutaniLatticeHom he x = kakutaniEquiv he x := rfl

/-- Canonical Kakutani order isomorphism `X ≃o C(KakutaniSpectrum X e, ℝ)`. -/
noncomputable def kakutaniOrderIso {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) : X ≃o C(KakutaniSpectrum X e, ℝ) where
  toEquiv := (kakutaniEquiv he).toEquiv
  map_rel_iff' := kakutaniEquiv_le_iff he

@[simp, grind =]
theorem kakutaniOrderIso_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {e : X} (he : IsAMSpaceWithUnit X e) (x : X) :
    kakutaniOrderIso he x = kakutaniEquiv he x := rfl

end KakutaniUnit

section KakutaniUnitTheorem

universe u

/-- **Kakutani's representation theorem, Part (1)**: every complete real AM-space with order unit
`e` is lattice-isometrically isomorphic to `C(K, ℝ)` for a compact Hausdorff space `K`, mapping
`e` to `1`. -/
theorem exists_compactSpace_linearIsometryEquiv_continuousMap_of_isAMSpaceWithUnit
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {e : X} (he : IsAMSpaceWithUnit X e) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (Φ : X ≃ₗᵢ[ℝ] C(K, ℝ)),
      Φ e = 1 ∧ (∀ x y, Φ (x ⊔ y) = Φ x ⊔ Φ y) ∧ (∀ x y, Φ (x ⊓ y) = Φ x ⊓ Φ y) ∧
      ∀ {x y}, Φ x ≤ Φ y ↔ x ≤ y :=
  ⟨KakutaniSpectrum X e, inferInstance, inferInstance, inferInstance,
    kakutaniEquiv he,
    kakutaniEquiv_unit he,
    kakutaniEquiv_sup he,
    kakutaniEquiv_inf he,
    kakutaniEquiv_le_iff he⟩

end KakutaniUnitTheorem

end BanachLattice

/-! ### Kakutani Theorem 3 and General AM-Space Representation -/

namespace ContinuousMap

section ClosedSublattice

universe u

private lemma mem_closure_sublattice_of_forall_exists_eq {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (L : Set C(K, ℝ)) (hL_nonempty : L.Nonempty)
    (hL_inf : ∀ f ∈ L, ∀ g ∈ L, f ⊓ g ∈ L) (hL_sup : ∀ f ∈ L, ∀ g ∈ L, f ⊔ g ∈ L)
    (f : C(K, ℝ)) (hpair : ∀ x y : K, ∃ g ∈ L, g x = f x ∧ g y = f y) :
    f ∈ closure L := by
  refine Filter.Frequently.mem_closure
    ((Filter.HasBasis.frequently_iff Metric.nhds_basis_ball).mpr fun ε hε ↦ ?_)
  simp only [Metric.mem_ball]
  by_cases nK : Nonempty K
  swap
  · exact ⟨hL_nonempty.some, (dist_lt_iff hε).mpr fun x ↦ False.elim (nK ⟨x⟩),
      hL_nonempty.choose_spec⟩
  choose g hg w₁ w₂ using hpair
  let U : K → K → Set K := fun x y ↦ {z | f z - ε < g x y z}
  have hU_nhds : ∀ x y, U x y ∈ 𝓝 y := fun x y ↦
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp [w₂, hε])
  let ys : K → Finset K := fun x ↦ (CompactSpace.elim_nhds_subcover (U x) (hU_nhds x)).choose
  have hys_cov : ∀ x, ⋃ y ∈ ys x, U x y = ⊤ :=
    fun x ↦ (CompactSpace.elim_nhds_subcover (U x) (hU_nhds x)).choose_spec
  have hys_ne : ∀ x, (ys x).Nonempty :=
    fun x ↦ Set.nonempty_of_union_eq_top_of_nonempty _ _ nK (hys_cov x)
  let h : K → L := fun x ↦
    ⟨(ys x).sup' (hys_ne x) fun y ↦ g x y,
      Finset.sup'_mem _ hL_sup _ _ _ fun y _ ↦ hg x y⟩
  have hlt : ∀ x z, f z - ε < (h x : C(K, ℝ)) z := fun x z ↦ by
    obtain ⟨y, ym, zm⟩ := Set.exists_set_mem_of_union_eq_top _ _ (hys_cov x) z
    dsimp [h]
    simp only [coe_sup', Finset.sup'_apply, Finset.lt_sup'_iff]
    exact ⟨y, ym, zm⟩
  have heq : ∀ x, (h x : C(K, ℝ)) x = f x := fun x ↦ by simp [h, w₁]
  let W : K → Set K := fun x ↦ {z | (h x : C(K, ℝ)) z < f z + ε}
  have hW_nhds : ∀ x, W x ∈ 𝓝 x := fun x ↦
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp [heq, hε])
  let xs : Finset K := (CompactSpace.elim_nhds_subcover W hW_nhds).choose
  have hxs_cov : ⋃ x ∈ xs, W x = ⊤ :=
    (CompactSpace.elim_nhds_subcover W hW_nhds).choose_spec
  have hxs_ne : xs.Nonempty := Set.nonempty_of_union_eq_top_of_nonempty _ _ nK hxs_cov
  let k : L :=
    ⟨xs.inf' hxs_ne fun x ↦ (h x : C(K, ℝ)),
      Finset.inf'_mem _ hL_inf _ _ _ fun x _ ↦ (h x).property⟩
  refine ⟨k.val, ?_, k.property⟩
  rw [dist_lt_iff hε]
  intro z
  rw [show ∀ a b ε : ℝ, dist a b < ε ↔ a < b + ε ∧ b - ε < a by
    intros; simp only [← Metric.mem_ball, Real.ball_eq_Ioo, Set.mem_Ioo, and_comm]]
  constructor
  · simp only [k, Finset.inf'_lt_iff, ContinuousMap.inf'_apply]
    exact Set.exists_set_mem_of_union_eq_top _ _ hxs_cov z
  · simp only [k, Finset.lt_inf'_iff, ContinuousMap.inf'_apply]
    rintro x -
    exact hlt x z

private lemma two_point_submodule_dichotomy (W : Submodule ℝ (ℝ × ℝ))
    (habs : ∀ p ∈ W, (|p.1|, |p.2|) ∈ W) :
    W = ⊤ ∨
      (∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∀ p ∈ W, p.1 = lam * p.2) ∨
      (∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∀ p ∈ W, p.2 = lam * p.1) := by
  by_cases htop : W = ⊤
  · exact Or.inl htop
  right
  by_cases hzero : ∀ p ∈ W, p = (0 : ℝ × ℝ)
  · exact Or.inl ⟨0, le_rfl, zero_le_one, fun p hp ↦ by simp [hzero p hp]⟩
  push Not at hzero
  obtain ⟨⟨a, b⟩, habW, hab0⟩ := hzero
  have hcol : ∀ q ∈ W, ∃ c : ℝ, q = c • (a, b) := fun ⟨x, y⟩ hxyW ↦ by
    by_cases hdet : a * y - b * x = 0
    · by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := fun h ↦ hab0 (Prod.ext ha0 h)
        have hbx : b * x = 0 := by
          have : a * y = 0 := by simp [ha0]
          linarith
        have hx0 : x = 0 := (mul_eq_zero.mp hbx).resolve_left hb0
        exact ⟨y / b, Prod.ext (by simp [ha0, hx0]) (by
          change y = y / b * b
          exact (div_mul_cancel₀ y hb0).symm)⟩
      · refine ⟨x / a, Prod.ext ?_ ?_⟩
        · change x = x / a * a
          exact (div_mul_cancel₀ x ha0).symm
        · change y = x / a * b
          have hay : a * y = b * x := sub_eq_zero.mp hdet
          calc y = (a * y) / a := by field_simp [ha0]
            _ = (b * x) / a := by rw [hay]
            _ = x / a * b := by ring
    · exfalso
      apply htop
      rw [eq_top_iff]
      rintro ⟨r₁, r₂⟩ -
      let d : ℝ := a * y - b * x
      let c₁ : ℝ := (y * r₁ - x * r₂) / d
      let c₂ : ℝ := (a * r₂ - b * r₁) / d
      have hlin : c₁ • (a, b) + c₂ • (x, y) = (r₁, r₂) := by
        ext
        · change c₁ * a + c₂ * x = r₁
          dsimp [c₁, c₂, d]
          have hd' : a * y - b * x ≠ 0 := hdet
          calc (y * r₁ - x * r₂) / (a * y - b * x) * a +
                (a * r₂ - b * r₁) / (a * y - b * x) * x
              = ((y * r₁ - x * r₂) * a + (a * r₂ - b * r₁) * x) / (a * y - b * x) := by ring
            _ = ((a * y - b * x) * r₁) / (a * y - b * x) := by ring
            _ = r₁ := by field_simp [hd']
        · change c₁ * b + c₂ * y = r₂
          dsimp [c₁, c₂, d]
          have hd' : a * y - b * x ≠ 0 := hdet
          calc (y * r₁ - x * r₂) / (a * y - b * x) * b +
                (a * r₂ - b * r₁) / (a * y - b * x) * y
              = ((y * r₁ - x * r₂) * b + (a * r₂ - b * r₁) * y) / (a * y - b * x) := by ring
            _ = ((a * y - b * x) * r₂) / (a * y - b * x) := by ring
            _ = r₂ := by field_simp [hd']
      rw [← hlin]
      exact W.add_mem (W.smul_mem c₁ habW) (W.smul_mem c₂ hxyW)
  have hsame_sign : 0 ≤ a * b := by
    by_contra! hneg
    obtain ⟨c, hc⟩ := hcol (|a|, |b|) (habs (a, b) habW)
    have hca : |a| = c * a := congrArg Prod.fst hc
    have hcb : |b| = c * b := congrArg Prod.snd hc
    rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
    · nlinarith
    · simp at hneg
    · have hc_eq : c = -1 := by
        rw [abs_of_neg ha] at hca
        exact mul_right_cancel₀ ha.ne (by linarith)
      rw [hc_eq, abs_of_pos hb] at hcb
      linarith
    · simp at hneg
    · simp at hneg
    · simp at hneg
    · have hc_eq : c = 1 := by
        rw [abs_of_pos ha] at hca
        exact mul_right_cancel₀ ha.ne' (by linarith)
      rw [hc_eq, abs_of_neg hb] at hcb
      linarith
    · simp at hneg
    · nlinarith
  rcases le_total |a| |b| with hle | hle
  · have hb0 : b ≠ 0 := fun hb ↦ hab0 (Prod.ext (by
      rw [hb, abs_zero, abs_nonpos_iff] at hle; exact hle) hb)
    have hnonneg : 0 ≤ a / b := by
      rw [div_eq_mul_inv, show a * b⁻¹ = (a * b) * (b⁻¹) ^ 2 by field_simp [hb0]]
      exact mul_nonneg hsame_sign (sq_nonneg _)
    refine Or.inl ⟨a / b, hnonneg, ?_, fun ⟨x, y⟩ hxyW ↦ ?_⟩
    · rw [← abs_of_nonneg hnonneg, abs_div, div_le_one (abs_pos.mpr hb0)]
      exact hle
    · obtain ⟨c, hc⟩ := hcol (x, y) hxyW
      have hx : x = c * a := congrArg Prod.fst hc
      have hy : y = c * b := congrArg Prod.snd hc
      rw [hx, hy]; field_simp [hb0]
  · have ha0 : a ≠ 0 := fun ha ↦ hab0 (Prod.ext ha (by
      rw [ha, abs_zero, abs_nonpos_iff] at hle; exact hle))
    have hnonneg : 0 ≤ b / a := by
      rw [div_eq_mul_inv, show b * a⁻¹ = (a * b) * (a⁻¹) ^ 2 by field_simp [ha0]]
      exact mul_nonneg hsame_sign (sq_nonneg _)
    refine Or.inr ⟨b / a, hnonneg, ?_, fun ⟨x, y⟩ hxyW ↦ ?_⟩
    · rw [← abs_of_nonneg hnonneg, abs_div, div_le_one (abs_pos.mpr ha0)]
      exact hle
    · obtain ⟨c, hc⟩ := hcol (x, y) hxyW
      have hx : x = c * a := congrArg Prod.fst hc
      have hy : y = c * b := congrArg Prod.snd hc
      rw [hx, hy]; field_simp [ha0]

/-- **Kakutani Theorem 3**: on a compact space `K₀`, any norm-closed vector sublattice
`L` of `C(K₀, ℝ)` is the set of functions satisfying a family of homogeneous two-point equations
`f (t i) = lam i * f (s i)` with `0 ≤ lam i ≤ 1`. -/
theorem closed_sublattice_eq_setOf_pair_mul_le_one {K₀ : Type u} [TopologicalSpace K₀]
    [CompactSpace K₀] (L : Submodule ℝ C(K₀, ℝ))
    (hL_closed : IsClosed (L : Set C(K₀, ℝ)))
    (hL_sup : ∀ f ∈ L, ∀ g ∈ L, f ⊔ g ∈ L)
    (hL_inf : ∀ f ∈ L, ∀ g ∈ L, f ⊓ g ∈ L) :
    ∃ (I : Type u) (t s : I → K₀) (lam : I → ℝ),
      (∀ i : I, 0 ≤ lam i ∧ lam i ≤ 1) ∧
        (L : Set C(K₀, ℝ)) = {f : C(K₀, ℝ) | ∀ i : I, f (t i) = lam i * f (s i)} := by
  let I : Type u := {p : K₀ × K₀ × ℝ // 0 ≤ p.2.2 ∧ p.2.2 ≤ 1 ∧
    ∀ f ∈ L, f p.1 = p.2.2 * f p.2.1}
  let t : I → K₀ := fun i ↦ i.val.1
  let s : I → K₀ := fun i ↦ i.val.2.1
  let lam : I → ℝ := fun i ↦ i.val.2.2
  refine ⟨I, t, s, lam, fun i ↦ ⟨i.property.1, i.property.2.1⟩, ?_⟩
  ext f
  refine ⟨fun hf i ↦ i.property.2.2 f hf, fun hf ↦ ?_⟩
  rw [← hL_closed.closure_eq]
  refine mem_closure_sublattice_of_forall_exists_eq (L : Set C(K₀, ℝ)) ⟨0, L.zero_mem⟩
    hL_inf hL_sup f fun u v ↦ ?_
  let eval : C(K₀, ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun g ↦ (g u, g v)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let W : Submodule ℝ (ℝ × ℝ) := L.map eval
  have habs_L : ∀ g ∈ L, |g| ∈ L := fun g hg ↦ hL_sup g hg (-g) (L.neg_mem hg)
  have habs_W : ∀ p ∈ W, (|p.1|, |p.2|) ∈ W := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨|g|, habs_L g hg, rfl⟩
  have h_of_eq : ∀ {a b : K₀} {l : ℝ}, 0 ≤ l → l ≤ 1 → (∀ g ∈ L, g a = l * g b) →
      ∃ g ∈ L, g a = f a ∧ g b = f b := fun {a b l} hl0 hl1 hrel ↦ by
    have hf_rel : f a = l * f b := hf ⟨(a, b, l), hl0, hl1, hrel⟩
    by_cases h0 : ∀ g ∈ L, g b = 0
    · have hfb0 : f b = 0 := by
        have hf_self : f b = 0 * f b := hf ⟨(b, b, 0), le_rfl, zero_le_one, fun g hg ↦ by
          simp [h0 g hg]⟩
        simpa using hf_self
      have hfa0 : f a = 0 := by rw [hf_rel, hfb0, mul_zero]
      exact ⟨0, L.zero_mem, by simp [hfa0], by simp [hfb0]⟩
    · push Not at h0
      obtain ⟨g₀, hg₀L, hg₀b⟩ := h0
      let g : C(K₀, ℝ) := (f b / g₀ b) • g₀
      refine ⟨g, L.smul_mem _ hg₀L, ?_, ?_⟩
      · have hg₀a := hrel g₀ hg₀L
        change (f b / g₀ b) * g₀ a = f a
        rw [hg₀a, show f b / g₀ b * (l * g₀ b) = l * f b * (g₀ b / g₀ b) by ring,
          div_self hg₀b, mul_one, hf_rel]
      · change (f b / g₀ b) * g₀ b = f b
        exact div_mul_cancel₀ (f b) hg₀b
  rcases two_point_submodule_dichotomy W habs_W with
    htop | ⟨l, hl0, hl1, hrel⟩ | ⟨l, hl0, hl1, hrel⟩
  · have hmem : (f u, f v) ∈ W := by rw [htop]; trivial
    obtain ⟨g, hg, hguv⟩ := hmem
    exact ⟨g, hg, congrArg Prod.fst hguv, congrArg Prod.snd hguv⟩
  · exact h_of_eq hl0 hl1 fun g hg ↦ hrel (g u, g v) ⟨g, hg, rfl⟩
  · obtain ⟨g, hg, hgv, hgu⟩ := h_of_eq hl0 hl1 fun g hg ↦ hrel (g u, g v) ⟨g, hg, rfl⟩
    exact ⟨g, hg, hgu, hgv⟩

end ClosedSublattice

end ContinuousMap

namespace BanachLattice

section KakutaniGeneral

universe u

/-- **Kakutani's representation theorem, Part (2)**: every complete real AM-space `X` admits a
compact Hausdorff space `K` and a lattice-homomorphic linear isometry `Φ : X →ₗᵢ[ℝ] C(K, ℝ)`
whose range is cut out by homogeneous two-point equations `f (t i) = lam i * f (s i)` with
`0 ≤ lam i < 1`. -/
theorem exists_compactSpace_linearIsometry_continuousMap_of_hasAMNorm {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [HasAMNorm X] :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (I : Type u) (t s : I → K) (lam : I → ℝ)
      (Φ : X →ₗᵢ[ℝ] C(K, ℝ)),
      (∀ i : I, 0 ≤ lam i ∧ lam i < 1) ∧
      (∀ x y, Φ (x ⊔ y) = Φ x ⊔ Φ y) ∧
      (∀ x y, Φ (x ⊓ y) = Φ x ⊓ Φ y) ∧
      (∀ {x y}, Φ x ≤ Φ y ↔ x ≤ y) ∧
      Set.range Φ = {f : C(K, ℝ) | ∀ i : I, f (t i) = lam i * f (s i)} := by
  have he : IsAMSpaceWithUnit (OrderedDual (OrderedDual X))
      (OrderedDual.toOrderedDual (NormedSpace.alNormFunctional (E := OrderedDual X))) :=
    OrderedDual.isAMSpaceWithUnit_doubleDual
  obtain ⟨K₀, _, _, _, Ψ, _, hΨ_sup, hΨ_inf, hΨ_le⟩ :=
    exists_compactSpace_linearIsometryEquiv_continuousMap_of_isAMSpaceWithUnit he
  let Φ₀ : X →ₗᵢ[ℝ] C(K₀, ℝ) :=
    { toLinearMap := Ψ.toLinearMap.comp OrderedDual.inclusionCLM.toLinearMap
      norm_map' := fun x ↦ by
        change ‖Ψ (OrderedDual.inclusionCLM x)‖ = ‖x‖
        rw [Ψ.norm_map, OrderedDual.norm_inclusionCLM_apply] }
  have hΦ₀_sup : ∀ x y : X, Φ₀ (x ⊔ y) = Φ₀ x ⊔ Φ₀ y := fun x y ↦ by
    change Ψ (OrderedDual.inclusionCLM (x ⊔ y)) =
      Ψ (OrderedDual.inclusionCLM x) ⊔ Ψ (OrderedDual.inclusionCLM y)
    rw [OrderedDual.inclusionCLM_sup, hΨ_sup]
  have hΦ₀_inf : ∀ x y : X, Φ₀ (x ⊓ y) = Φ₀ x ⊓ Φ₀ y := fun x y ↦ by
    change Ψ (OrderedDual.inclusionCLM (x ⊓ y)) =
      Ψ (OrderedDual.inclusionCLM x) ⊓ Ψ (OrderedDual.inclusionCLM y)
    rw [OrderedDual.inclusionCLM_inf, hΨ_inf]
  have hΦ₀_le : ∀ {x y : X}, Φ₀ x ≤ Φ₀ y ↔ x ≤ y := fun {x y} ↦ by
    change Ψ (OrderedDual.inclusionCLM x) ≤ Ψ (OrderedDual.inclusionCLM y) ↔ x ≤ y
    rw [hΨ_le, OrderedDual.inclusion_le_iff]
  let L₀ : Submodule ℝ C(K₀, ℝ) := LinearMap.range Φ₀.toLinearMap
  have hL₀_closed : IsClosed (L₀ : Set C(K₀, ℝ)) := by
    change IsClosed (Set.range Φ₀)
    exact Φ₀.isometry.antilipschitzWith.isClosed_range Φ₀.isometry.uniformContinuous
  have hL₀_sup : ∀ f ∈ L₀, ∀ g ∈ L₀, f ⊔ g ∈ L₀ := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊔ y, hΦ₀_sup x y⟩
  have hL₀_inf : ∀ f ∈ L₀, ∀ g ∈ L₀, f ⊓ g ∈ L₀ := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊓ y, hΦ₀_inf x y⟩
  obtain ⟨I₀, t₀, s₀, lam₀, hlam₀, hL₀_eq⟩ :=
    ContinuousMap.closed_sublattice_eq_setOf_pair_mul_le_one L₀ hL₀_closed hL₀_sup hL₀_inf
  let rSetoid : Setoid K₀ :=
    { r := fun a b ↦ ∀ f ∈ L₀, f a = f b
      iseqv := ⟨fun _ _ _ ↦ rfl, fun h f hf ↦ (h f hf).symm,
        fun h1 h2 f hf ↦ (h1 f hf).trans (h2 f hf)⟩ }
  let K : Type u := Quotient rSetoid
  let q : K₀ → K := Quotient.mk rSetoid
  have hq_cont : Continuous q := continuous_quotient_mk'
  have hq_surj : Function.Surjective q := Quotient.mk_surjective
  have : CompactSpace K := isCompact_univ_iff.mp <| by
    rw [← hq_surj.range_eq, ← Set.image_univ]
    exact isCompact_univ.image hq_cont
  let descend : ∀ f ∈ L₀, C(K, ℝ) := fun f hf ↦
    ⟨Quotient.lift f (fun _ _ (h : ∀ g ∈ L₀, g _ = g _) ↦ h f hf),
      f.continuous.quotient_lift (fun _ _ (h : ∀ g ∈ L₀, g _ = g _) ↦ h f hf)⟩
  have hdescend_apply : ∀ (f : C(K₀, ℝ)) (hf : f ∈ L₀) (x : K₀), descend f hf (q x) = f x :=
    fun _ _ _ ↦ rfl
  have : T2Space K := ⟨fun {a b} hab ↦ by
    obtain ⟨x, rfl⟩ := hq_surj a
    obtain ⟨y, rfl⟩ := hq_surj b
    have hnot : ¬ rSetoid.r x y := fun h ↦ hab (Quotient.sound h)
    change ¬ (∀ f ∈ L₀, f x = f y) at hnot
    push Not at hnot
    obtain ⟨f, hfL, hfne⟩ := hnot
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hfne
    exact ⟨(descend f hfL) ⁻¹' U, (descend f hfL) ⁻¹' V,
      hU.preimage (descend f hfL).continuous, hV.preimage (descend f hfL).continuous,
      hxU, hyV, hUV.preimage (descend f hfL)⟩⟩
  let Φ : X →ₗᵢ[ℝ] C(K, ℝ) :=
    { toFun := fun x ↦ descend (Φ₀ x) ⟨x, rfl⟩
      map_add' := fun x y ↦ by
        ext p
        obtain ⟨a, rfl⟩ := hq_surj p
        rw [add_apply, hdescend_apply (Φ₀ (x + y)) ⟨x + y, rfl⟩ a,
          hdescend_apply (Φ₀ x) ⟨x, rfl⟩ a, hdescend_apply (Φ₀ y) ⟨y, rfl⟩ a,
          map_add, add_apply]
      map_smul' := fun c x ↦ by
        ext p
        obtain ⟨a, rfl⟩ := hq_surj p
        rw [RingHom.id_apply, smul_apply,
          hdescend_apply (Φ₀ (c • x)) ⟨c • x, rfl⟩ a, hdescend_apply (Φ₀ x) ⟨x, rfl⟩ a,
          map_smul, smul_apply]
      norm_map' := fun x ↦ by
        rw [← Φ₀.norm_map x]
        refine le_antisymm ?_ ?_
        · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun p ↦ ?_
          obtain ⟨a, rfl⟩ := hq_surj p
          have hmem : Φ₀ x ∈ L₀ := ⟨x, rfl⟩
          change ‖descend (Φ₀ x) ⟨x, rfl⟩ (q a)‖ ≤ ‖Φ₀ x‖
          rw [hdescend_apply (Φ₀ x) hmem a]
          exact (Φ₀ x).norm_coe_le_norm a
        · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun a ↦ ?_
          rw [← hdescend_apply (Φ₀ x) ⟨x, rfl⟩ a]
          exact (descend (Φ₀ x) ⟨x, rfl⟩).norm_coe_le_norm (q a) }
  have hΦ_apply : ∀ (x : X) (a : K₀), Φ x (q a) = Φ₀ x a := fun _ _ ↦ rfl
  have hΦ_sup : ∀ x y : X, Φ (x ⊔ y) = Φ x ⊔ Φ y := fun x y ↦ by
    ext p
    obtain ⟨a, rfl⟩ := hq_surj p
    simp [hΦ_apply, hΦ₀_sup]
  have hΦ_inf : ∀ x y : X, Φ (x ⊓ y) = Φ x ⊓ Φ y := fun x y ↦ by
    ext p
    obtain ⟨a, rfl⟩ := hq_surj p
    simp [hΦ_apply, hΦ₀_inf]
  have hΦ_le : ∀ {x y : X}, Φ x ≤ Φ y ↔ x ≤ y := fun {x y} ↦ by
    rw [← hΦ₀_le]
    refine ⟨fun h a ↦ ?_, fun h p ↦ ?_⟩
    · simpa [hΦ_apply] using h (q a)
    · obtain ⟨a, rfl⟩ := hq_surj p
      simpa [hΦ_apply] using h a
  let I : Type u := {i : I₀ // lam₀ i < 1}
  let t : I → K := fun i ↦ q (t₀ i.val)
  let s : I → K := fun i ↦ q (s₀ i.val)
  let lam : I → ℝ := fun i ↦ lam₀ i.val
  refine ⟨K, inferInstance, inferInstance, inferInstance, I, t, s, lam, Φ,
    fun i ↦ ⟨(hlam₀ i.val).1, i.property⟩, hΦ_sup, hΦ_inf, hΦ_le, ?_⟩
  ext g
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨x, rfl⟩ i
    change Φ x (q (t₀ i.val)) = lam₀ i.val * Φ x (q (s₀ i.val))
    rw [hΦ_apply, hΦ_apply]
    have hmem : Φ₀ x ∈ (L₀ : Set C(K₀, ℝ)) := ⟨x, rfl⟩
    rw [hL₀_eq] at hmem
    exact hmem i.val
  · let g₀ : C(K₀, ℝ) := g.comp ⟨q, hq_cont⟩
    have hg₀ : g₀ ∈ (L₀ : Set C(K₀, ℝ)) := by
      rw [hL₀_eq]
      intro i
      by_cases hi : lam₀ i = 1
      · have hrel : rSetoid.r (t₀ i) (s₀ i) := fun f hf ↦ by
          have hf' : f ∈ (L₀ : Set C(K₀, ℝ)) := hf
          rw [hL₀_eq] at hf'
          have := hf' i
          rwa [hi, one_mul] at this
        have hqeq : q (t₀ i) = q (s₀ i) := Quotient.sound hrel
        simp [g₀, hi, hqeq]
      · have hlt : lam₀ i < 1 := (hlam₀ i).2.lt_of_ne hi
        exact hg ⟨i, hlt⟩
    obtain ⟨x, hx⟩ := hg₀
    refine ⟨x, ?_⟩
    ext p
    obtain ⟨a, rfl⟩ := hq_surj p
    rw [hΦ_apply]
    exact congrArg (fun u : C(K₀, ℝ) ↦ u a) hx

end KakutaniGeneral

end BanachLattice

end
