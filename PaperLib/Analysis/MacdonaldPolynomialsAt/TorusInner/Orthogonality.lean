module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.TorusInner.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HallInner

import TauCeti.Data.Fin.StrictAnti

/-!
# Weyl--Macdonald Schur Orthonormality, Hall Inner Identification, and Constant-Term Orthogonality

This module establishes the orthogonality theorems for the Macdonald torus inner product and
constant-term torus pairing: Weyl--Macdonald Schur orthonormality at $t = q$
(`TauCeti.macdonaldTorusInner_self_schurPoly`,
`TauCeti.macdonaldTorusInner_self_schurPoly_of_ne_deg`), identification of
`TauCeti.macdonaldTorusInner σ q q` on `TauCeti.symmetricHomogeneousSubmodule σ ℂ n` with the
algebraic Hall inner product `TauCeti.hallInner`, Hermitian symmetry, strict positive-definiteness,
and monomial symmetric orthogonality for `TauCeti.torusConstInner`, and concrete `Fin 2` witnesses.

## Main declarations

- `TauCeti.macdonaldTorusInner_self_schurPoly`,
  `TauCeti.macdonaldTorusInner_self_schurPoly_of_ne_deg`,
  `TauCeti.macdonaldTorusInner_self_eq_hallInner`: Weyl--Macdonald Schur orthonormality at $t = q$
  and identification with `TauCeti.hallInner`.
- `TauCeti.torusConstInner_eq_sum_coeff`, `TauCeti.star_torusConstInner`,
  `TauCeti.re_torusConstInner_self_pos_iff`, `TauCeti.torusConstInner_self_eq_zero_iff`,
  `TauCeti.torusConstInner_msymm_of_ne`, `TauCeti.torusConstInner_msymm_of_ne_deg`,
  `TauCeti.re_torusConstInner_msymm_self_pos`: monomial-coefficient formula, Hermitian symmetry,
  strict positive-definiteness, and monomial symmetric orthogonality at $t = 1$.
- `TauCeti.re_macdonaldTorusInner_fin2_X_pos`, `TauCeti.macdonaldTorusInner_fin2_schurPoly_eq_zero`:
  concrete `Fin 2` strict-positivity and Schur orthogonality witnesses.

## Source correspondence

- `TauCeti.star_torusConstInner`,
  `TauCeti.torusConstInner_self_eq_zero_iff`, `TauCeti.re_torusConstInner_self_pos_iff`.
- `TauCeti.macdonaldTorusInner_self_schurPoly`,
  `TauCeti.macdonaldTorusInner_self_schurPoly_of_ne_deg`,
  `TauCeti.macdonaldTorusInner_self_eq_hallInner`, `TauCeti.torusConstInner_eq_sum_coeff`,
  `TauCeti.torusConstInner_msymm_of_ne`, `TauCeti.torusConstInner_msymm_of_ne_deg`,
  `TauCeti.re_torusConstInner_msymm_self_pos`, `TauCeti.re_macdonaldTorusInner_fin2_X_pos`,
  `TauCeti.macdonaldTorusInner_fin2_schurPoly_eq_zero`.
-/

@[expose] public section

namespace TauCeti

open MeasureTheory

/-! ### Weyl--Macdonald Schur orthonormality at $t = q$ -/

section Orthogonality

private theorem integral_comp_equiv_unitAddTorus {σ τ : Type*} [Fintype σ] [Fintype τ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : σ ≃ τ)
    (F : UnitAddTorus σ → E) :
    ∫ z : UnitAddTorus τ, F (z ∘ e) = ∫ w : UnitAddTorus σ, F w := by
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : σ ↦ UnitAddCircle) e.symm
  have heq : (fun z : UnitAddTorus τ ↦ F (z ∘ e)) =
      F ∘ MeasurableEquiv.piCongrLeft (fun _ : σ ↦ UnitAddCircle) e.symm := by
    ext z
    congr 1
    ext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [heq]
  exact hmp.integral_comp' F

private theorem integral_torusEval_alternant_mul_star {N : ℕ} {α β : Fin N → ℕ}
    (hα : StrictAnti α) (hβ : StrictAnti β) :
    ∫ z : UnitAddTorus (Fin N),
      torusEval (Fin N) (alternant (Fin N) ℂ α) z *
        star (torusEval (Fin N) (alternant (Fin N) ℂ β) z) =
      if α = β then (N.factorial : ℂ) else 0 := by
  rw [integral_torusEval_mul_star]
  have hsupp : ∀ {γ : Fin N → ℕ} (hγ : Function.Injective γ),
      (alternant (Fin N) ℂ γ).support =
        (Finset.univ : Finset (Equiv.Perm (Fin N))).image
          (fun τ : Equiv.Perm (Fin N) ↦ Finsupp.equivFunOnFinite.symm (γ ∘ ⇑τ)) := by
    intro γ hγ
    ext d
    simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
    constructor
    · intro hd
      rw [coeff_alternant] at hd
      obtain ⟨τ, hτ, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      have hcomp : ⇑d ∘ ⇑τ = γ := (Finset.mem_filter.mp hτ).2
      refine ⟨τ⁻¹, Finset.mem_univ _, ?_⟩
      ext i
      simp [← hcomp]
    · rintro ⟨τ, _, rfl⟩
      rw [coeff_alternant_of_injective hγ τ]
      exact Int.cast_ne_zero.mpr (Units.ne_zero (Equiv.Perm.sign τ))
  rw [hsupp hα.injective, Finset.sum_image]
  · simp_rw [coeff_alternant_of_injective hα.injective]
    by_cases hαβ : α = β
    · subst hαβ
      rw [ite_eq_left rfl]
      simp_rw [coeff_alternant_of_injective hα.injective]
      have hunit : ∀ τ : Equiv.Perm (Fin N),
          (((Equiv.Perm.sign τ : ℤ) : ℂ) * star ((Equiv.Perm.sign τ : ℤ) : ℂ)) = 1 := by
        intro τ
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      simp_rw [hunit]
      simp [Finset.card_univ, Fintype.card_perm]
    · rw [ite_eq_right hαβ]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      have hzero : (alternant (Fin N) ℂ β).coeff
          (Finsupp.equivFunOnFinite.symm (α ∘ ⇑τ)) = 0 := by
        rw [coeff_alternant]
        refine Finset.sum_eq_zero fun ρ hρ ↦ absurd ?_ hαβ
        have hraw : (α ∘ ⇑τ) ∘ ⇑ρ = β := by simpa using (Finset.mem_filter.mp hρ).2
        have hcomp : α ∘ ⇑(ρ.trans τ) = β := funext fun i ↦ congrFun hraw i
        have h1 : StrictAnti (α ∘ ⇑(1 : Equiv.Perm (Fin N))) := hα
        have h2 : StrictAnti (α ∘ ⇑(ρ.trans τ)) := hcomp.symm ▸ hβ
        have hp : (1 : Equiv.Perm (Fin N)) = ρ.trans τ := StrictAnti.perm_eq h1 h2
        rw [← hp] at hcomp
        exact hcomp
      rw [hzero, star_zero, mul_zero]
  · intro τ₁ _ τ₂ _ h
    ext i
    exact congrArg Fin.val (hα.injective (DFunLike.congr_fun h i))

private theorem macdonaldTorusInner_self_diagram {σ : Type*} [Fintype σ] {q : ℂ} (hq : ‖q‖ < 1)
    (D₁ D₂ : YoungDiagram) [Decidable (D₁ = D₂)] (hD₁ : D₁.colLen 0 ≤ Fintype.card σ)
    (hD₂ : D₂.colLen 0 ≤ Fintype.card σ) :
    macdonaldTorusInner σ q q
        (MvPolynomial.rename (Fintype.equivFin σ).symm
          (diagramSchurPoly (Fintype.card σ) ℂ D₁))
        (MvPolynomial.rename (Fintype.equivFin σ).symm
          (diagramSchurPoly (Fintype.card σ) ℂ D₂)) =
      if D₁ = D₂ then 1 else 0 := by
  let N := Fintype.card σ
  let e := Fintype.equivFin σ
  rw [macdonaldTorusInner_def]
  have hintegrand : ∫ z : UnitAddTorus σ,
        torusEval σ (MvPolynomial.rename e.symm (diagramSchurPoly N ℂ D₁)) z *
          star (torusEval σ (MvPolynomial.rename e.symm (diagramSchurPoly N ℂ D₂)) z) *
          macdonaldTorusWeight σ q q z =
      ∫ z : UnitAddTorus σ,
        torusEval (Fin N) (alternant (Fin N) ℂ fun j ↦ D₁.betaNumber N j) (z ∘ e.symm) *
          star (torusEval (Fin N)
            (alternant (Fin N) ℂ fun j ↦ D₂.betaNumber N j) (z ∘ e.symm)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [macdonaldTorusWeight_self_eq_norm_sq_alternant hq z]
    have hnorm : ((‖torusEval σ
        (MvPolynomial.rename e.symm (alternant (Fin N) ℂ fun j ↦ N - 1 - (j : ℕ))) z‖ ^ 2 : ℝ) :
          ℂ) =
        torusEval σ (MvPolynomial.rename e.symm (alternant (Fin N) ℂ fun j ↦ N - 1 - (j : ℕ))) z *
          star (torusEval σ
            (MvPolynomial.rename e.symm (alternant (Fin N) ℂ fun j ↦ N - 1 - (j : ℕ))) z) := by
      change _ = _ * (starRingEnd ℂ) _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, torusEval_rename, torusEval_rename, torusEval_rename]
    have hb₁ := diagramSchurPoly_mul_alternant (R := ℂ) N D₁ hD₁
    have hb₂ := diagramSchurPoly_mul_alternant (R := ℂ) N D₂ hD₂
    rw [← hb₁, ← hb₂, map_mul, map_mul, mul_apply, mul_apply,
      star_mul']
    ring
  rw [hintegrand,
    integral_comp_equiv_unitAddTorus e.symm
      (fun w ↦ torusEval (Fin N) (alternant (Fin N) ℂ fun j ↦ D₁.betaNumber N j) w *
        star (torusEval (Fin N) (alternant (Fin N) ℂ fun j ↦ D₂.betaNumber N j) w)),
    integral_torusEval_alternant_mul_star (D₁.strictAnti_betaNumber N) (D₂.strictAnti_betaNumber N)]
  have hiff : ((fun j : Fin N ↦ D₁.betaNumber N j) = fun j : Fin N ↦ D₂.betaNumber N j) ↔
      D₁ = D₂ := by
    refine ⟨fun h ↦ D₁.eq_of_betaNumber_eq hD₁ hD₂ fun i hi ↦ congrFun h ⟨i, hi⟩,
      fun h ↦ h ▸ rfl⟩
  rw [if_congr hiff rfl rfl]
  by_cases hD : D₁ = D₂
  · rw [ite_eq_left hD, ite_eq_left hD,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]
  · rw [ite_eq_right hD, ite_eq_right hD, mul_zero]

/-- **Weyl--Macdonald Schur orthonormality at $t = q$**: for partitions `μ, ν` of `n` with
`ν.parts.card ≤ Fintype.card σ` and `‖q‖ < 1`, the Schur polynomials `schurPoly σ ℂ μ` and
`schurPoly σ ℂ ν` are orthonormal with respect to `macdonaldTorusInner σ q q`. -/
theorem macdonaldTorusInner_self_schurPoly {σ : Type*} [Fintype σ] {n : ℕ} {q : ℂ}
    (hq : ‖q‖ < 1) (μ ν : n.Partition) (hν : ν.parts.card ≤ Fintype.card σ) :
    macdonaldTorusInner σ q q (schurPoly σ ℂ μ) (schurPoly σ ℂ ν) =
      if μ = ν then 1 else 0 := by
  classical
  by_cases hμ : μ.parts.card ≤ Fintype.card σ
  · rw [schurPoly_eq_rename, schurPoly_eq_rename,
      macdonaldTorusInner_self_diagram hq _ _
        (by rwa [YoungDiagram.colLen_zero_ofPartition])
        (by rwa [YoungDiagram.colLen_zero_ofPartition])]
    have hiff : YoungDiagram.ofPartition μ = YoungDiagram.ofPartition ν ↔ μ = ν :=
      ⟨fun h ↦ YoungDiagram.ofPartition_injective h, fun h ↦ h ▸ rfl⟩
    exact if_congr hiff rfl rfl
  · have hlt : Fintype.card σ < μ.parts.card := not_le.mp hμ
    have hne : μ ≠ ν := fun h ↦ hμ (h ▸ hν)
    rw [schurPoly_eq_zero_of_card_lt μ hlt, macdonaldTorusInner_zero_left, ite_eq_right hne]

/-- **Degree orthogonality of Schur polynomials at $t = q$**: for partitions `μ : m.Partition` and
`ν : n.Partition` of distinct degrees `m ≠ n` and `‖q‖ < 1`,
`macdonaldTorusInner σ q q (schurPoly σ ℂ μ) (schurPoly σ ℂ ν) = 0`. -/
theorem macdonaldTorusInner_self_schurPoly_of_ne_deg {σ : Type*} [Fintype σ] {m n : ℕ} {q : ℂ}
    (hq : ‖q‖ < 1) (μ : m.Partition) (ν : n.Partition) (hmn : m ≠ n) :
    macdonaldTorusInner σ q q (schurPoly σ ℂ μ) (schurPoly σ ℂ ν) = 0 := by
  classical
  rcases le_or_gt μ.parts.card (Fintype.card σ) with hμ | hμ
  · rcases le_or_gt ν.parts.card (Fintype.card σ) with hν | hν
    · rw [schurPoly_eq_rename, schurPoly_eq_rename,
        macdonaldTorusInner_self_diagram hq _ _
          (by rwa [YoungDiagram.colLen_zero_ofPartition])
          (by rwa [YoungDiagram.colLen_zero_ofPartition]),
        ite_eq_right]
      intro hD
      have hc := congrArg YoungDiagram.card hD
      rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at hc
      exact hmn hc
    · rw [schurPoly_eq_zero_of_card_lt ν hν, macdonaldTorusInner_zero_right]
  · rw [schurPoly_eq_zero_of_card_lt μ hμ, macdonaldTorusInner_zero_left]

private theorem map_star_mem_symmetricHomogeneousSubmodule {σ : Type*} {n : ℕ}
    (r : symmetricHomogeneousSubmodule σ ℂ n) :
    MvPolynomial.map (starRingEnd ℂ) r.val ∈ symmetricHomogeneousSubmodule σ ℂ n := by
  obtain ⟨hsym, hhom⟩ := mem_symmetricHomogeneousSubmodule.mp r.property
  refine mem_symmetricHomogeneousSubmodule.mpr ⟨fun e ↦ ?_, ?_⟩
  · rw [← MvPolynomial.map_rename, hsym e]
  · intro d hd
    rw [MvPolynomial.coeff_map] at hd
    exact hhom ((map_ne_zero (starRingEnd ℂ)).mp hd)

private theorem repr_map_star_schurPolyBasis {σ : Type*} [Fintype σ] {n : ℕ}
    (r : symmetricHomogeneousSubmodule σ ℂ n)
    (μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ}) :
    (schurPolyBasis σ ℂ n).repr
        ⟨MvPolynomial.map (starRingEnd ℂ) r.val, map_star_mem_symmetricHomogeneousSubmodule r⟩ μ =
      star ((schurPolyBasis σ ℂ n).repr r μ) := by
  have hr : r.val = ∑ ν, (schurPolyBasis σ ℂ n).repr r ν • schurPoly σ ℂ ν.val := by
    have h := congrArg Subtype.val ((schurPolyBasis σ ℂ n).sum_repr r)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_schurPolyBasis] using h.symm
  have hmap : MvPolynomial.map (starRingEnd ℂ) r.val =
      ∑ ν, star ((schurPolyBasis σ ℂ n).repr r ν) • schurPoly σ ℂ ν.val := by
    conv_lhs => rw [hr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_schurPoly,
      starRingEnd_apply, MvPolynomial.smul_eq_C_mul]
  have hsub : (⟨MvPolynomial.map (starRingEnd ℂ) r.val,
      map_star_mem_symmetricHomogeneousSubmodule r⟩ : symmetricHomogeneousSubmodule σ ℂ n) =
      ∑ ν, star ((schurPolyBasis σ ℂ n).repr r ν) • schurPolyBasis σ ℂ n ν := by
    ext1
    simp only [hmap, Submodule.coe_sum, Submodule.coe_smul, coe_schurPolyBasis]
  rw [hsub, Module.Basis.repr_sum_self]

private theorem macdonaldTorusInner_sum_left {σ : Type*} [Fintype σ] {ι : Type*} (s : Finset ι)
    {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (f : ι → MvPolynomial σ ℂ) (g : MvPolynomial σ ℂ) :
    macdonaldTorusInner σ q t (∑ i ∈ s, f i) g =
      ∑ i ∈ s, macdonaldTorusInner σ q t (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, macdonaldTorusInner_add_left hq ht, ih, Finset.sum_insert ha]

private theorem macdonaldTorusInner_sum_right {σ : Type*} [Fintype σ] {ι : Type*} (s : Finset ι)
    {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (f : MvPolynomial σ ℂ) (g : ι → MvPolynomial σ ℂ) :
    macdonaldTorusInner σ q t f (∑ i ∈ s, g i) =
      ∑ i ∈ s, macdonaldTorusInner σ q t f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, macdonaldTorusInner_add_right hq ht, ih, Finset.sum_insert ha]

/-- **Identification with the Hall inner product at $t = q$**: for symmetric homogeneous
polynomials `p, r : symmetricHomogeneousSubmodule σ ℂ n` and `‖q‖ < 1`, pairing `p` with the
coefficient-conjugate of `r` under `macdonaldTorusInner σ q q` recovers `hallInner σ ℂ n p r`. -/
theorem macdonaldTorusInner_self_eq_hallInner {σ : Type*} [Fintype σ] {n : ℕ} {q : ℂ}
    (hq : ‖q‖ < 1) (p r : symmetricHomogeneousSubmodule σ ℂ n) :
    macdonaldTorusInner σ q q p.val (MvPolynomial.map (starRingEnd ℂ) r.val) =
      hallInner σ ℂ n p r := by
  classical
  have hp : p.val = ∑ μ, (schurPolyBasis σ ℂ n).repr p μ • schurPoly σ ℂ μ.val := by
    have h := congrArg Subtype.val ((schurPolyBasis σ ℂ n).sum_repr p)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_schurPolyBasis] using h.symm
  let r' : symmetricHomogeneousSubmodule σ ℂ n :=
    ⟨MvPolynomial.map (starRingEnd ℂ) r.val, map_star_mem_symmetricHomogeneousSubmodule r⟩
  have hr' : MvPolynomial.map (starRingEnd ℂ) r.val =
      ∑ ν, (schurPolyBasis σ ℂ n).repr r' ν • schurPoly σ ℂ ν.val := by
    have h := congrArg Subtype.val ((schurPolyBasis σ ℂ n).sum_repr r')
    simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_schurPolyBasis] using h.symm
  rw [hp, hr', macdonaldTorusInner_sum_left _ hq hq, hallInner_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [macdonaldTorusInner_smul_left, macdonaldTorusInner_sum_right _ hq hq, Finset.mul_sum,
    Finset.sum_eq_single μ]
  · rw [macdonaldTorusInner_smul_right, repr_map_star_schurPolyBasis r μ, star_star,
      macdonaldTorusInner_self_schurPoly hq μ.val μ.val μ.property, ite_eq_left rfl, mul_one]
  · intro ν _ hne
    have hne' : μ.val ≠ ν.val := fun h ↦ hne (Subtype.ext h.symm)
    rw [macdonaldTorusInner_smul_right, macdonaldTorusInner_self_schurPoly hq μ.val ν.val
        ν.property,
      ite_eq_right hne', mul_zero, mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_univ μ) hmem

/-! ### Constant-term ($t = 1$) torus pairing and monomial orthogonality -/

/-- Explicit monomial-coefficient formula for `torusConstInner σ f g`. -/
theorem torusConstInner_eq_sum_coeff {σ : Type*} [Fintype σ] (f g : MvPolynomial σ ℂ) :
    torusConstInner σ f g =
      ((Fintype.card σ).factorial : ℂ)⁻¹ * ∑ d ∈ f.support, f.coeff d * star (g.coeff d) := by
  rw [torusConstInner_def, integral_torusEval_mul_star]

/-- Hermitian conjugate symmetry of the constant-term torus pairing `torusConstInner`. -/
theorem star_torusConstInner {σ : Type*} [Fintype σ] (f g : MvPolynomial σ ℂ) :
    star (torusConstInner σ f g) = torusConstInner σ g f := by
  rw [torusConstInner_def, torusConstInner_def, star_mul', star_inv₀, star_natCast]
  congr 1
  change (starRingEnd ℂ) _ = _
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  change star (torusEval σ f z * star (torusEval σ g z)) = _
  rw [star_mul', star_star, mul_comm]

/-- `(torusConstInner σ f f).re > 0` if and only if `f ≠ 0`. -/
theorem re_torusConstInner_self_pos_iff {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) :
    0 < (torusConstInner σ f f).re ↔ f ≠ 0 := by
  have hre_eq : (torusConstInner σ f f).re =
      ((Fintype.card σ).factorial : ℝ)⁻¹ * ∫ z : UnitAddTorus σ, ‖torusEval σ f z‖ ^ 2 := by
    rw [torusConstInner_def]
    have hnorm : (fun z : UnitAddTorus σ ↦ torusEval σ f z * star (torusEval σ f z)) =
        fun z ↦ ((‖torusEval σ f z‖ ^ 2 : ℝ) : ℂ) := by
      ext z
      change torusEval σ f z * (starRingEnd ℂ) (torusEval σ f z) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, integral_complex_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨fun hpos hf ↦ by simp [hf] at hpos, fun hf ↦ ?_⟩
  rw [hre_eq, integral_norm_sq_torusEval]
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hf
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))) ?_
  have hpos : 0 < ‖f.coeff d‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hd)) 2
  have hle : ‖f.coeff d‖ ^ 2 ≤ ∑ d' ∈ f.support, ‖f.coeff d'‖ ^ 2 :=
    Finset.single_le_sum (f := fun d' ↦ ‖f.coeff d'‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hd
  linarith

/-- Strict positive-definiteness of `torusConstInner`: `torusConstInner σ f f = 0` if and only if
`f = 0`. -/
theorem torusConstInner_self_eq_zero_iff {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) :
    torusConstInner σ f f = 0 ↔ f = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hf ↦ by simp [hf]⟩
  by_contra hne
  have hpos := (re_torusConstInner_self_pos_iff f).mpr hne
  simp [hzero] at hpos

/-- Monomial symmetric polynomials `MvPolynomial.msymm` of distinct partitions `μ ≠ ν` of the same
degree `n` are orthogonal with respect to `torusConstInner` (the $t = 1$ limit). -/
theorem torusConstInner_msymm_of_ne {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {μ ν : n.Partition} (h : μ ≠ ν) :
    torusConstInner σ (MvPolynomial.msymm σ ℂ μ) (MvPolynomial.msymm σ ℂ ν) = 0 := by
  rw [torusConstInner_eq_sum_coeff]
  suffices hsum : ∑ d ∈ (MvPolynomial.msymm σ ℂ μ).support,
      (MvPolynomial.msymm σ ℂ μ).coeff d * star ((MvPolynomial.msymm σ ℂ ν).coeff d) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd_ne : (MvPolynomial.msymm σ ℂ μ).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  by_cases hdeg : d.degree = n
  · rw [coeff_msymm ℂ μ hdeg] at hd_ne ⊢
    rw [coeff_msymm ℂ ν hdeg]
    by_cases hw : weightPartition d hdeg = μ
    · have hwν : weightPartition d hdeg ≠ ν := hw ▸ h
      rw [ite_eq_right hwν, star_zero, mul_zero]
    · exact absurd (ite_eq_right hw) hd_ne
  · exact absurd (coeff_msymm_eq_zero_of_degree_ne ℂ μ hdeg) hd_ne

/-- Monomial symmetric polynomials `MvPolynomial.msymm` of partitions of distinct degrees `m ≠ n`
are orthogonal with respect to `torusConstInner`. -/
theorem torusConstInner_msymm_of_ne_deg {σ : Type*} [Fintype σ] [DecidableEq σ] {m n : ℕ}
    (μ : m.Partition) (ν : n.Partition) (h : m ≠ n) :
    torusConstInner σ (MvPolynomial.msymm σ ℂ μ) (MvPolynomial.msymm σ ℂ ν) = 0 := by
  rw [torusConstInner_eq_sum_coeff]
  suffices hsum : ∑ d ∈ (MvPolynomial.msymm σ ℂ μ).support,
      (MvPolynomial.msymm σ ℂ μ).coeff d * star ((MvPolynomial.msymm σ ℂ ν).coeff d) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd_ne : (MvPolynomial.msymm σ ℂ μ).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  by_cases hdeg : d.degree = m
  · have hdegν : d.degree ≠ n := hdeg ▸ h
    rw [coeff_msymm_eq_zero_of_degree_ne ℂ ν hdegν, star_zero, mul_zero]
  · exact absurd (coeff_msymm_eq_zero_of_degree_ne ℂ μ hdeg) hd_ne

/-- For any partition `μ` of `n` with `μ.parts.card ≤ Fintype.card σ`, the self-pairing of
`MvPolynomial.msymm σ ℂ μ` under `torusConstInner` has strictly positive real part. -/
theorem re_torusConstInner_msymm_self_pos {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (μ : n.Partition) (hμ : μ.parts.card ≤ Fintype.card σ) :
    0 < (torusConstInner σ (MvPolynomial.msymm σ ℂ μ) (MvPolynomial.msymm σ ℂ μ)).re := by
  rw [re_torusConstInner_self_pos_iff]
  intro hzero
  have h1 : (MvPolynomial.msymm σ ℂ μ).coeff (partWeight σ μ) = 1 := by
    rw [coeff_msymm_partWeight ℂ μ μ hμ, ite_eq_left rfl]
  simp [hzero] at h1

/-! ### Domain-authentic non-vacuity witnesses on `Fin 2` -/

/-- Concrete strict-positivity witness on `Fin 2` for `macdonaldTorusInner` at
$(q, t) = (1/2, 1/4)$ on `MvPolynomial.X 0`. -/
theorem re_macdonaldTorusInner_fin2_X_pos :
    0 < (macdonaldTorusInner (Fin 2) ((1 / 2 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ)
      (MvPolynomial.X 0) (MvPolynomial.X 0)).re := by
  have hq : |(1 / 2 : ℝ)| < 1 := by norm_num
  have ht : |(1 / 4 : ℝ)| < 1 := by norm_num
  exact (re_macdonaldTorusInner_self_ofReal_pos_iff hq ht (MvPolynomial.X 0)).mpr
    (MvPolynomial.X_ne_zero 0)

/-- Concrete orthogonality witness on `Fin 2` for Schur polynomials of distinct partitions of `2`
at $t = q = 1/2$. -/
theorem macdonaldTorusInner_fin2_schurPoly_eq_zero :
    macdonaldTorusInner (Fin 2) (1 / 2 : ℂ) (1 / 2 : ℂ)
      (schurPoly (Fin 2) ℂ (Nat.Partition.indiscrete 2))
      (schurPoly (Fin 2) ℂ (Nat.Partition.ofSums 2 {1, 1} rfl)) = 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hcard : (Nat.Partition.ofSums 2 {1, 1} rfl).parts.card ≤ Fintype.card (Fin 2) := by
    decide
  have hne : Nat.Partition.indiscrete 2 ≠ Nat.Partition.ofSums 2 {1, 1} rfl := by
    decide
  rw [macdonaldTorusInner_self_schurPoly hq _ _ hcard, ite_eq_right hne]

end Orthogonality

end TauCeti
