/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldHasse
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Regular
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Place.Map

/-!
# Galois Twists and the Full Hasse–Weil Theorem for Algebraic Function Fields

This module completes the Stepanov–Bombieri proof of the Hasse–Weil theorem for geometric
algebraic function fields over finite fields:

1. **Galois twists** (`exists_galoisTwist`): given a finite Galois extension `E / M` of geometric
   function fields over a finite field `K` and `σ ∈ Gal(E / M)`, constructs by semilinear Galois
   descent a twisted function field `Eσ / M` of the same genus `g(Eσ / K) = g(E / K)` whose
   degree-1 places over any unramified degree-1 place `P` of `M / K` with Frobenius `φ₀` count
   precisely `|{g ∈ Gal(E / M) | g * φ₀ * g⁻¹ = σ}|`.
2. **Full Hasse–Weil theorem** (`norm_root_zetaRecipPoly_eq_sqrt`,
   `abs_weightedPlaceCount_sub_le`, `abs_ncard_degree_one_sub_le`): combining `exists_galoisTwist`,
   Bombieri's upper bound (`ncard_degree_one_le_bombieri`), and the Pringsheim lemma
   (`pringsheim_root_bound`) proves `‖ω‖ = √q` for every root of the reciprocal
   `L`-polynomial.
-/

public section

open scoped BigOperators IntermediateField TensorProduct

namespace TauCeti.FunctionField

/-! ### 1. Galois twists of geometric function fields -/

section GaloisTwist

/-- Every finite extension of finite fields is Galois. -/
lemma isGalois_of_finite {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] : IsGalois K L :=
  GaloisField.instIsGaloisOfFinite

/-- If `φ` generates a group `G` and `orderOf σ ∣ orderOf φ`, there is a homomorphism
`ψ : G →* H` sending `φ ↦ σ`. -/
lemma exists_hom_of_orderOf_dvd {G H : Type*} [Group G] [Group H]
    (φ : G) (hgen : ∀ g : G, ∃ n : ℕ, φ ^ n = g) (σ : H)
    (hdvd : orderOf σ ∣ orderOf φ) :
    ∃ ψ : G →* H, ψ φ = σ := by
  have hzgen : ∀ g : G, g ∈ Subgroup.zpowers φ := fun g ↦ by
    obtain ⟨n, rfl⟩ := hgen g
    exact ⟨n, zpow_natCast φ n⟩
  exact ⟨monoidHomOfForallMemZpowers hzgen hdvd,
    monoidHomOfForallMemZpowers_apply_gen hzgen hdvd⟩

/-- In a finite Galois extension `E / M` over a finite field `K`, for an unramified degree-1
place `P` of `M / K` and `Q₀ | P`, the decomposition group of `Q₀` over `M` is cyclic generated
by the Frobenius automorphism `φ₀`. -/
private lemma decompositionSubgroup_eq_zpowers_of_degree_one {K M E : Type*}
    [Field K] [Finite K] [Field M] [Field E] [Algebra K M] [Algebra K E] [Algebra M E]
    [IsScalarTower K M E] [FiniteDimensional M E] [IsGalois M E]
    (hM : IsFunctionField K M) {P : Place K M} (hP_deg : P.degree = 1)
    (hP_unram : P.IsUnramified (k' := K) (F' := E)) {Q₀ : Place K E}
    (hQ₀ : Q₀.restrict K M = P) {φ₀ : E ≃ₐ[M] E}
    (hφ₀ : φ₀ ∈ Q₀.integers.decompositionSubgroup M)
    (hfrob : ∀ x : Q₀.ResidueField,
      Place.residueAut M Q₀ ⟨φ₀, hφ₀⟩ x = x ^ Nat.card K) :
    Q₀.integers.decompositionSubgroup M = Subgroup.zpowers φ₀ := by
  have hE : IsFunctionField K E := hM.finite_extension
  have _ : FiniteDimensional K (Q₀.restrict K M).ResidueField :=
    hQ₀ ▸ P.finiteDimensional_residueField hM
  have _ : FiniteDimensional K Q₀.ResidueField := Q₀.finiteDimensional_residueField hE
  have _ : Finite (Q₀.restrict K M).ResidueField := Module.finite_of_finite K
  have _ : Finite Q₀.ResidueField := Module.finite_of_finite K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (Q₀.restrict K M).ResidueField := Fintype.ofFinite _
  have hcard_res : Fintype.card (Q₀.restrict K M).ResidueField = Nat.card K := by
    rw [Module.card_eq_pow_finrank (K := K) (V := (Q₀.restrict K M).ResidueField),
      ← Place.degree_eq_finrank, hQ₀, hP_deg, pow_one, Nat.card_eq_fintype_card]
  have hres_eq : Place.residueAut M Q₀ ⟨φ₀, hφ₀⟩ =
      FiniteField.frobeniusAlgEquivOfAlgebraic
        (Q₀.restrict K M).ResidueField Q₀.ResidueField := by
    ext x
    rw [hfrob, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, hcard_res]
  have _ : Algebra.IsSeparable (Q₀.restrict K M).ResidueField Q₀.ResidueField :=
    hP_unram.isSeparable hQ₀
  have hinertia : Nat.card (Q₀.integers.inertiaSubgroup M) = 1 := by
    rw [Place.card_inertiaSubgroup M Q₀, hP_unram.ramificationIdx_eq_one hQ₀]
  have hinj : Function.Injective (Place.residueAut M Q₀) := by
    rw [← MonoidHom.ker_eq_bot_iff, Place.ker_residueAut]
    ext g
    simp only [Subgroup.mem_bot]
    refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ Subgroup.one_mem _⟩
    exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hinertia).1.elim ⟨g, hg⟩ 1)
  ext g
  constructor
  · intro hg
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      (Q₀.restrict K M).ResidueField Q₀.ResidueField).2 (Place.residueAut M Q₀ ⟨g, hg⟩)
    have heq :
        (⟨φ₀, hφ₀⟩ : Q₀.integers.decompositionSubgroup M) ^ n.val = ⟨g, hg⟩ := by
      apply hinj
      rw [map_pow, hres_eq]
      exact hn
    have hval : φ₀ ^ n.val = g := congrArg Subtype.val heq
    exact ⟨(n.val : ℤ), by simpa [zpow_natCast] using hval⟩
  · rintro ⟨k, rfl⟩
    exact Subgroup.zpow_mem _ hφ₀ k

/-- For any intermediate field `F` of a finite Galois extension `E / M` over a finite field `K`,
and any unramified degree-1 place `P` of `M / K` with Frobenius `φ₀` at `Q₀ | P`, the number of
degree-1 places of `F / K` above `P` satisfies
`|Gal(E/F)| · N₁(F | P) = |{g ∈ Gal(E/M) | g φ₀ g⁻¹ ∈ Gal(E/F)}|`. -/
lemma card_fixingSubgroup_mul_ncard_degree_one_fiber {K M E : Type*}
    [Field K] [Finite K] [Field M] [Field E] [Algebra K M] [Algebra K E] [Algebra M E]
    [IsScalarTower K M E] [FiniteDimensional M E] [IsGalois M E]
    (hM : IsFunctionField K M) (F : IntermediateField M E)
    {P : Place K M} (hP_deg : P.degree = 1) (hP_unram : P.IsUnramified (k' := K) (F' := E))
    {Q₀ : Place K E} (hQ₀ : Q₀.restrict K M = P) {φ₀ : E ≃ₐ[M] E}
    (hφ₀ : φ₀ ∈ Q₀.integers.decompositionSubgroup M)
    (hfrob : ∀ x : Q₀.ResidueField,
      Place.residueAut M Q₀ ⟨φ₀, hφ₀⟩ x = x ^ Nat.card K) :
    Nat.card F.fixingSubgroup *
        ({R : Place K F | R.restrict K M = P ∧ R.degree = 1}).ncard =
      ({g : E ≃ₐ[M] E | g * φ₀ * g⁻¹ ∈ F.fixingSubgroup}).ncard := by
  classical
  have hE : IsFunctionField K E := hM.finite_extension
  have hF : IsFunctionField K F := hM.finite_extension
  have hD₀ : Q₀.integers.decompositionSubgroup M = Subgroup.zpowers φ₀ :=
    decompositionSubgroup_eq_zpowers_of_degree_one hM hP_deg hP_unram hQ₀ hφ₀ hfrob
  have hD_smul (g : E ≃ₐ[M] E) :
      (g • Q₀).integers.decompositionSubgroup M = Subgroup.zpowers (g * φ₀ * g⁻¹) := by
    ext x
    rw [Place.decompositionSubgroup_integers_smul, hD₀]
    simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by rw [conj_zpow]; rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨φ₀ ^ k, ⟨k, rfl⟩, by rw [conj_zpow]; rfl⟩
  let π : (E ≃ₐ[M] E) → Place K F := fun g ↦ (g • Q₀).restrict K F
  let W : Set (E ≃ₐ[M] E) := {g : E ≃ₐ[M] E | g * φ₀ * g⁻¹ ∈ F.fixingSubgroup}
  let T : Set (Place K F) := {R : Place K F | R.restrict K M = P ∧ R.degree = 1}
  have hmem_iff (g : E ≃ₐ[M] E) : g ∈ W ↔ π g ∈ T := by
    have hR_res : (π g).restrict K M = P := by
      simp [π, Place.restrict_restrict, Place.restrict_smul, hQ₀]
    have hram_E : Place.ramificationIdx M (g • Q₀) = 1 := by
      rw [Place.ramificationIdx_smul]
      exact hP_unram.ramificationIdx_eq_one hQ₀
    have hram_F : Place.ramificationIdx M (π g) = 1 := by
      have hmul :=
        Place.ramificationIdx_restrict_mul (k₁ := K) (F₀ := M) (F₁ := F) (g • Q₀)
      rw [hram_E] at hmul
      exact (mul_eq_one.mp hmul.symm).2
    have hdeg_eq : (π g).degree = Place.relativeDegree K M (π g) := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree K M (π g), hR_res, hP_deg, one_mul]
    have hrel := Place.ramificationIdx_mul_relativeDegree_restrict_eq_relIndex M (g • Q₀) F
    rw [hram_F, one_mul] at hrel
    have hdeg1 : (π g).degree = 1 ↔
        (g • Q₀).integers.decompositionSubgroup M ≤ F.fixingSubgroup := by
      rw [hdeg_eq, hrel, Subgroup.relIndex_eq_one]
    simp only [W, T, Set.mem_ofPred_eq, hR_res, true_and, hdeg1, hD_smul,
      Subgroup.zpowers_le]
  have hsurj : ∀ R ∈ T, ∃ g ∈ W, π g = R := by
    intro R hR
    obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k := K) (k' := K) hF hE R
    change Q.restrict K F = R at hQ
    have hQM : Q.restrict K M = Q₀.restrict K M := by
      rw [← Place.restrict_restrict (k₁ := K) (F₁ := F) Q, hQ, hR.1, hQ₀]
    obtain ⟨g, hg⟩ := Place.exists_smul_eq_of_restrict_eq hQM.symm
    have hπg : π g = R := by simp [π, hg, hQ]
    exact ⟨g, (hmem_iff g).mpr (hπg ▸ hR), hπg⟩
  have hW_fin : W.Finite := Set.toFinite W
  have hT_fin : T.Finite := (Place.finite_setOf_degree_le hF 1).subset fun _ h ↦ h.2.le
  rw [Set.ncard_eq_toFinset_card W hW_fin, Set.ncard_eq_toFinset_card T hT_fin]
  have hfib_sum : hW_fin.toFinset.card =
      ∑ R ∈ hT_fin.toFinset, (hW_fin.toFinset.filter fun g ↦ π g = R).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := π) (t := hT_fin.toFinset)]
    intro g hg
    rw [Finset.mem_coe, hT_fin.mem_toFinset]
    exact (hmem_iff g).mp (hW_fin.mem_toFinset.mp hg)
  rw [hfib_sum]
  have hfib_card : ∀ R ∈ hT_fin.toFinset,
      (hW_fin.toFinset.filter fun g ↦ π g = R).card = Nat.card F.fixingSubgroup := by
    intro R hR
    have hRT : R ∈ T := hT_fin.mem_toFinset.mp hR
    obtain ⟨g₁, hg₁W, hg₁π⟩ := hsurj R hRT
    have hD₁_le : (g₁ • Q₀).integers.decompositionSubgroup M ≤ F.fixingSubgroup := by
      rw [hD_smul, Subgroup.zpowers_le]
      exact hg₁W
    have hfib_eq (g : E ≃ₐ[M] E) :
        g ∈ hW_fin.toFinset.filter (fun g ↦ π g = R) ↔
          ∃ h : F.fixingSubgroup, (h : E ≃ₐ[M] E) * g₁ = g := by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨_, hπg⟩
        have hres : (g • Q₀).restrict K F = (g₁ • Q₀).restrict K F :=
          hπg.trans hg₁π.symm
        obtain ⟨η, hη⟩ := Place.exists_smul_eq_of_restrict_eq hres.symm
        let η' : E ≃ₐ[M] E := η.restrictScalars M
        have hη'_mem : η' ∈ F.fixingSubgroup :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ η.commutes ⟨x, hx⟩
        have hη'_smul : η' • (g₁ • Q₀) = g • Q₀ := by
          simpa [η', Place.restrictScalars_smul] using hη
        have hstab : (η'⁻¹ * (g * g₁⁻¹)) • (g₁ • Q₀) = g₁ • Q₀ := by
          rw [mul_smul, mul_smul, inv_smul_smul, ← hη'_smul, inv_smul_smul]
        have hstab_mem :
            η'⁻¹ * (g * g₁⁻¹) ∈ (g₁ • Q₀).integers.decompositionSubgroup M := by
          rw [← Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
          exact hstab
        have hmem : g * g₁⁻¹ ∈ F.fixingSubgroup := by
          have hmul := F.fixingSubgroup.mul_mem hη'_mem (hD₁_le hstab_mem)
          simpa [mul_assoc] using hmul
        exact ⟨⟨g * g₁⁻¹, hmem⟩, by simp [mul_assoc]⟩
      · rintro ⟨h, rfl⟩
        have hπ_eq : π ((h : E ≃ₐ[M] E) * g₁) = R := by
          let η : E ≃ₐ[F] E := F.fixingSubgroupEquiv h
          have hη_res : η.restrictScalars M = (h : E ≃ₐ[M] E) := by
            ext x
            exact congrFun (IntermediateField.coe_fixingSubgroupEquiv_apply F h) x
          calc π ((h : E ≃ₐ[M] E) * g₁)
              = (η • (g₁ • Q₀)).restrict K F := by
                simp only [π, mul_smul, ← hη_res, Place.restrictScalars_smul]
            _ = (g₁ • Q₀).restrict K F := Place.restrict_smul η (g₁ • Q₀)
            _ = R := hg₁π
        exact ⟨(hmem_iff _).mpr (hπ_eq ▸ hRT), hπ_eq⟩
    let φ : F.fixingSubgroup → (hW_fin.toFinset.filter fun g ↦ π g = R) :=
      fun h ↦ ⟨(h : E ≃ₐ[M] E) * g₁, (hfib_eq _).mpr ⟨h, rfl⟩⟩
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun h₁ h₂ heq ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
      · have hval : (h₁ : E ≃ₐ[M] E) * g₁ = (h₂ : E ≃ₐ[M] E) * g₁ :=
          congrArg Subtype.val heq
        exact Subtype.ext (mul_right_cancel hval)
      · obtain ⟨h, hh⟩ := (hfib_eq g).mp hg
        exact ⟨h, Subtype.ext hh⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofBijective φ hφ_bij)).symm
  rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]

/-- For a finite Galois extension `E / M` of geometric function fields over a finite field `K` and
a finite constant extension `K' / K` with `E' = E · K'`, the extension `E' / M` is finite Galois
with Galois group canonically isomorphic to `Gal(K' / K) × Gal(E / M)`. -/
private lemma constantCompositum_galois_prod {K K' M E E' : Type*}
    [Field K] [Finite K] [Field K'] [Finite K'] [Field M] [Field E] [Field E']
    [Algebra K K'] [Algebra K M] [Algebra K E] [Algebra K E'] [Algebra M E] [Algebra M E']
    [Algebra E E'] [Algebra K' E'] [IsScalarTower K M E]
    [IsScalarTower M E E'] [IsScalarTower K E E'] [IsScalarTower K K' E']
    [FiniteDimensional K K'] [FiniteDimensional M E] [IsGalois M E]
    (hM : IsFunctionField K M) (hexE : IsIntegrallyClosedIn K E)
    (hE'_top : constantCompositum E K' E' = ⊤) :
    ∃ (act : ((K' ≃ₐ[K] K') × (E ≃ₐ[M] E)) ≃* (E' ≃ₐ[M] E')),
      FiniteDimensional M E' ∧ IsGalois M E' ∧
      (∀ α g e, act (α, g) (algebraMap E E' e) = algebraMap E E' (g e)) ∧
      (∀ α g c, act (α, g) (algebraMap K' E' c) = algebraMap K' E' (α c)) := by
  have hE : IsFunctionField K E := hM.finite_extension
  have _ : Algebra.IsSeparable K K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hE'_fd_E : FiniteDimensional E E' :=
    finiteDimensional_of_constantCompositum_eq_top (k := K) hE'_top
  have hE'_fd_M : FiniteDimensional M E' := Module.Finite.trans E E'
  have hE'_rank_E : Module.finrank E E' = Module.finrank K K' := by
    have htop := (IntermediateField.topEquiv (F := E) (E := E')).toLinearEquiv.finrank_eq
    rw [← htop, ← hE'_top]
    exact finrank_constantCompositum_eq_finrank_of_isSeparable (k := K) E K' E' hexE
  have hE'_rank_M : Module.finrank M E' = Module.finrank M E * Module.finrank K K' := by
    rw [← Module.finrank_mul_finrank M E E', hE'_rank_E]
  obtain ⟨x_sep, hx_sep, _⟩ :=
    IsFunctionField.exists_transcendental_and_isSeparable_adjoin_of_perfectField hE
  have hμ_bij : Function.Bijective
      (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
        (IsScalarTower.toAlgHom K K' E')) :=
    productMap_bijective_of_separating hexE hx_sep hE'_top
  let eTensor : E ⊗[K] K' ≃ₐ[K] E' := AlgEquiv.ofBijective _ hμ_bij
  have heTensor_tmul (e : E) (c : K') :
      eTensor (e ⊗ₜ[K] c) = algebraMap E E' e * algebraMap K' E' c := rfl
  have heTensor_left (e : E) : eTensor (e ⊗ₜ[K] 1) = algebraMap E E' e := by
    rw [heTensor_tmul, map_one, mul_one]
  have heTensor_right (c : K') : eTensor (1 ⊗ₜ[K] c) = algebraMap K' E' c := by
    rw [heTensor_tmul, map_one, one_mul]
  have hcongr_tmul (g : E ≃ₐ[M] E) (α : K' ≃ₐ[K] K') (e : E) (c : K') :
      Algebra.TensorProduct.congr (g.restrictScalars K) α (e ⊗ₜ[K] c) =
        g e ⊗ₜ[K] α c := rfl
  let actFun (p : (K' ≃ₐ[K] K') × (E ≃ₐ[M] E)) : E' ≃ₐ[M] E' :=
    let fK : E' ≃ₐ[K] E' :=
      (eTensor.symm.trans (Algebra.TensorProduct.congr (p.2.restrictScalars K) p.1)).trans eTensor
    AlgEquiv.ofCommutes fK.toRingEquiv fun m ↦ by
      change fK (algebraMap M E' m) = algebraMap M E' m
      rw [IsScalarTower.algebraMap_apply M E E']
      have harg : eTensor.symm (algebraMap E E' (algebraMap M E m)) =
          algebraMap M E m ⊗ₜ[K] 1 :=
        eTensor.injective (by rw [AlgEquiv.apply_symm_apply, heTensor_left])
      simp only [fK, AlgEquiv.trans_apply, harg]
      rw [hcongr_tmul, AlgEquiv.commutes, map_one, heTensor_left]
  have hact_E (α : K' ≃ₐ[K] K') (g : E ≃ₐ[M] E) (e : E) :
      actFun (α, g) (algebraMap E E' e) = algebraMap E E' (g e) := by
    have harg : eTensor.symm (algebraMap E E' e) = e ⊗ₜ[K] 1 :=
      eTensor.injective (by rw [AlgEquiv.apply_symm_apply, heTensor_left])
    change eTensor (Algebra.TensorProduct.congr (g.restrictScalars K) α
      (eTensor.symm (algebraMap E E' e))) = _
    rw [harg, hcongr_tmul, map_one, heTensor_left]
  have hact_K' (α : K' ≃ₐ[K] K') (g : E ≃ₐ[M] E) (c : K') :
      actFun (α, g) (algebraMap K' E' c) = algebraMap K' E' (α c) := by
    have harg : eTensor.symm (algebraMap K' E' c) = 1 ⊗ₜ[K] c :=
      eTensor.injective (by rw [AlgEquiv.apply_symm_apply, heTensor_right])
    change eTensor (Algebra.TensorProduct.congr (g.restrictScalars K) α
      (eTensor.symm (algebraMap K' E' c))) = _
    rw [harg, hcongr_tmul, map_one, heTensor_right]
  let actHom : ((K' ≃ₐ[K] K') × (E ≃ₐ[M] E)) →* (E' ≃ₐ[M] E') :=
    { toFun := actFun
      map_one' := by
        refine AlgEquiv.ext fun z ↦ ?_
        obtain ⟨t, rfl⟩ := eTensor.surjective z
        induction t using TensorProduct.inductionOn with
        | tmul e c =>
          rw [heTensor_tmul, map_mul, AlgEquiv.one_apply]
          change actFun (1, 1) (algebraMap E E' e) * actFun (1, 1) (algebraMap K' E' c) = _
          rw [hact_E, hact_K', AlgEquiv.one_apply, AlgEquiv.one_apply]
        | add a b ha hb =>
          rw [map_add, map_add, ha, hb, AlgEquiv.one_apply, AlgEquiv.one_apply,
            AlgEquiv.one_apply]
      map_mul' := fun p₁ p₂ ↦ by
        refine AlgEquiv.ext fun z ↦ ?_
        obtain ⟨t, rfl⟩ := eTensor.surjective z
        induction t using TensorProduct.inductionOn with
        | tmul e c =>
          rw [heTensor_tmul, map_mul, AlgEquiv.mul_apply, map_mul, map_mul]
          change actFun (p₁.1 * p₂.1, p₁.2 * p₂.2) (algebraMap E E' e) *
            actFun (p₁.1 * p₂.1, p₁.2 * p₂.2) (algebraMap K' E' c) =
            actFun p₁ (actFun p₂ (algebraMap E E' e)) *
            actFun p₁ (actFun p₂ (algebraMap K' E' c))
          rw [hact_E, hact_K', hact_E, hact_K', hact_E, hact_K',
            AlgEquiv.mul_apply, AlgEquiv.mul_apply]
        | add a b ha hb =>
          simp only [map_add, AlgEquiv.mul_apply] at ha hb ⊢
          rw [ha, hb] }
  have hact_inj : Function.Injective actHom := by
    rintro ⟨α₁, g₁⟩ ⟨α₂, g₂⟩ heq
    have h1 : α₁ = α₂ := by
      refine AlgEquiv.ext fun c ↦ (algebraMap K' E').injective ?_
      rw [← hact_K' α₁ g₁ c, ← hact_K' α₂ g₂ c]
      exact DFunLike.congr_fun heq (algebraMap K' E' c)
    have h2 : g₁ = g₂ := by
      refine AlgEquiv.ext fun e ↦ (algebraMap E E').injective ?_
      rw [← hact_E α₁ g₁ e, ← hact_E α₂ g₂ e]
      exact DFunLike.congr_fun heq (algebraMap E E' e)
    exact Prod.ext h1 h2
  have hcard_dom : Nat.card ((K' ≃ₐ[K] K') × (E ≃ₐ[M] E)) = Module.finrank M E' := by
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank K K', IsGalois.card_aut_eq_finrank M E,
      hE'_rank_M, mul_comm]
  have hcard_E' : Nat.card (E' ≃ₐ[M] E') = Module.finrank M E' := by
    refine le_antisymm ?_ ?_
    · have hle := card_algHom_le_finrank M E' E'
      have hcard_le : Nat.card (E' ≃ₐ[M] E') ≤ Nat.card (E' →ₐ[M] E') :=
        Nat.card_le_card_of_injective (fun f ↦ f.toAlgHom) fun f₁ f₂ h ↦
          AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x
      exact hcard_le.trans hle
    · rw [← hcard_dom]
      exact Nat.card_le_card_of_injective actHom hact_inj
  have hE'_gal_M : IsGalois M E' := IsGalois.of_card_aut_eq_finrank (F := M) (E := E') hcard_E'
  have hact_bij : Function.Bijective actHom :=
    hact_inj.bijective_of_nat_card_le (by rw [hcard_dom, hcard_E'])
  exact ⟨MulEquiv.ofBijective actHom hact_bij, hE'_fd_M, hE'_gal_M, hact_E, hact_K'⟩

/-- Lifting an unramified degree-1 place `P` of `M / K` through `E' = E · K'`: `P` stays
unramified in `E' / M`, and at any `Q''₀ | Q₀ | P` the Frobenius automorphism of `Q''₀ / M`
equals `act (φ, φ₀)`. -/
private lemma frobenius_constantCompositum_eq {K K' M E E' : Type*}
    [Field K] [Finite K] [Field K'] [Finite K'] [Field M] [Field E] [Field E']
    [Algebra K K'] [Algebra K M] [Algebra K E] [Algebra K E'] [Algebra M E] [Algebra M E']
    [Algebra E E'] [Algebra K' E'] [IsScalarTower K M E] [IsScalarTower K M E']
    [IsScalarTower M E E'] [IsScalarTower K E E'] [IsScalarTower K K' E']
    [FiniteDimensional M E] [IsGalois M E] [FiniteDimensional M E'] [IsGalois M E']
    (hM : IsFunctionField K M) (hE'_top : constantCompositum E K' E' = ⊤)
    (act : ((K' ≃ₐ[K] K') × (E ≃ₐ[M] E)) ≃* (E' ≃ₐ[M] E'))
    (hact_E : ∀ α g e, act (α, g) (algebraMap E E' e) = algebraMap E E' (g e))
    (hact_K' : ∀ α g c, act (α, g) (algebraMap K' E' c) = algebraMap K' E' (α c))
    (φ : K' ≃ₐ[K] K') (hφ : ∀ c : K', φ c = c ^ Nat.card K)
    {P : Place K M} (hP_deg : P.degree = 1) (hP_unram : P.IsUnramified (k' := K) (F' := E))
    {Q₀ : Place K E} (hQ₀ : Q₀.restrict K M = P) {φ₀ : E ≃ₐ[M] E}
    (hφ₀ : φ₀ ∈ Q₀.integers.decompositionSubgroup M)
    (hfrob : ∀ x : Q₀.ResidueField,
      Place.residueAut M Q₀ ⟨φ₀, hφ₀⟩ x = x ^ Nat.card K) :
    ∃ Q''₀ : Place K E', Q''₀.restrict K M = P ∧ P.IsUnramified (k' := K) (F' := E') ∧
      ∃ hτ : act (φ, φ₀) ∈ Q''₀.integers.decompositionSubgroup M,
        ∀ x : Q''₀.ResidueField,
          Place.residueAut M Q''₀ ⟨act (φ, φ₀), hτ⟩ x = x ^ Nat.card K := by
  have hE : IsFunctionField K E := hM.finite_extension
  have hE'_fn_K : IsFunctionField K E' := hM.finite_extension
  have _ : FiniteDimensional E E' := FiniteDimensional.right M E E'
  have _ : Algebra.IsSeparable K K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨Q''₀, hQ''₀_E⟩ :=
    Place.restrict_surjective_of_finiteDimensional (k := K) (k' := K) hE hE'_fn_K Q₀
  change Q''₀.restrict K E = Q₀ at hQ''₀_E
  have hQ''₀_M : Q''₀.restrict K M = P := by
    rw [← Place.restrict_restrict (k₁ := K) (F₁ := E) Q''₀, hQ''₀_E, hQ₀]
  have hram_E'E : Place.ramificationIdx E Q''₀ = 1 := by
    have hconst := Place.ramificationIdx_eq_one_of_constantCompositum_eq_top
      (k := K) (k' := K') hE'_top (Place.constantsEquiv K K' E' Q''₀)
    simpa [Place.ramificationIdx_def] using hconst
  have hram_E'M : Place.ramificationIdx M Q''₀ = 1 := by
    rw [Place.ramificationIdx_restrict_mul (k₁ := K) (F₀ := M) (F₁ := E) Q''₀,
      hram_E'E, one_mul, hQ''₀_E]
    exact hP_unram.ramificationIdx_eq_one hQ₀
  have hP_unram_E' : P.IsUnramified (k' := K) (F' := E') := by
    rw [Place.isUnramified_iff]
    refine ⟨⟨Q''₀, hQ''₀_M⟩, fun Q'' hQ'' ↦ ?_⟩
    obtain ⟨γ, rfl⟩ := Place.exists_smul_eq_of_restrict_eq (hQ''₀_M.trans hQ''.symm)
    refine ⟨by rw [Place.ramificationIdx_smul, hram_E'M], ?_⟩
    have _ : FiniteDimensional K ((γ • Q''₀).restrict K M).ResidueField :=
      hQ'' ▸ P.finiteDimensional_residueField hM
    have _ : Finite ((γ • Q''₀).restrict K M).ResidueField := Module.finite_of_finite K
    have _ : FiniteDimensional K (γ • Q''₀).ResidueField :=
      (γ • Q''₀).finiteDimensional_residueField hE'_fn_K
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hres_frob_exists : ∃ τ : Q''₀.integers.decompositionSubgroup M,
      ∀ x : Q''₀.ResidueField, Place.residueAut M Q''₀ τ x = x ^ Nat.card K := by
    have _ : FiniteDimensional K (Q''₀.restrict K M).ResidueField :=
      hQ''₀_M ▸ P.finiteDimensional_residueField hM
    have _ : Finite (Q''₀.restrict K M).ResidueField := Module.finite_of_finite K
    let _ : Fintype (Q''₀.restrict K M).ResidueField := Fintype.ofFinite _
    have hcardP' : Fintype.card (Q''₀.restrict K M).ResidueField = Nat.card K := by
      rw [Module.card_eq_pow_finrank (K := K) (V := (Q''₀.restrict K M).ResidueField),
        ← Place.degree_eq_finrank, hQ''₀_M, hP_deg, pow_one, Nat.card_eq_fintype_card]
    obtain ⟨τ, hτ⟩ := Place.residueAut_surjective M Q''₀
      (FiniteField.frobeniusAlgEquivOfAlgebraic
        (Q''₀.restrict K M).ResidueField Q''₀.ResidueField)
    refine ⟨τ, fun x ↦ ?_⟩
    rw [hτ, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, hcardP']
  obtain ⟨τ, hτ_frob⟩ := hres_frob_exists
  obtain ⟨⟨α, g⟩, hαg⟩ := act.surjective (τ : E' ≃ₐ[M] E')
  have hα_eq : α = φ := by
    refine AlgEquiv.ext fun c ↦ ?_
    have hc_int : algebraMap K' E' c ∈ Q''₀.integers :=
      Q''₀.mem_integers_of_mem_algebraicClosure
        (mem_algebraicClosure_iff.mpr (Algebra.IsAlgebraic.isAlgebraic c).algebraMap)
    let c' : Q''₀.integers := ⟨algebraMap K' E' c, hc_int⟩
    have hres_zero : IsLocalRing.residue Q''₀.integers (τ • c' - c' ^ Nat.card K) = 0 := by
      rw [map_sub, map_pow, ← Place.residueAut_residue M Q''₀ τ c', hτ_frob, sub_self]
    have hlt : Q''₀.valuation ((τ : E' ≃ₐ[M] E') (algebraMap K' E' c) -
        (algebraMap K' E' c) ^ Nat.card K) < 1 := by
      simpa [c', ValuationSubring.coe_decompositionSubgroup_smul] using
        Q''₀.residue_eq_zero_iff_valuation_lt_one.mp hres_zero
    have hsub_eq : (τ : E' ≃ₐ[M] E') (algebraMap K' E' c) - (algebraMap K' E' c) ^ Nat.card K =
        algebraMap K' E' (α c - φ c) := by
      rw [← hαg, map_sub, hact_K' α g c, ← map_pow, hφ c]
    rw [hsub_eq] at hlt
    by_contra hne
    have hne0 : algebraMap K' E' (α c - φ c) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K' E').injective).mpr (sub_ne_zero.mpr hne)
    have halg : IsAlgebraic K (algebraMap K' E' (α c - φ c)) :=
      (Algebra.IsAlgebraic.isAlgebraic (α c - φ c)).algebraMap
    exact lt_irrefl 1 (Q''₀.valuation_eq_one_of_isAlgebraic halg hne0 ▸ hlt)
  have hg_eq : g = φ₀ := by
    have hact_res : (act (α, g) • Q''₀).restrict K E = g • Q₀ := by
      apply Place.integers_injective
      ext e
      have hinv : (act (α, g)).symm (algebraMap E E' e) = algebraMap E E' (g.symm e) := by
        apply (act (α, g)).injective
        rw [AlgEquiv.apply_symm_apply, hact_E, AlgEquiv.apply_symm_apply]
      rw [Place.mem_integers_restrict_iff, Place.mem_integers_smul_iff,
        Place.mem_integers_smul_iff, hinv, ← Place.mem_integers_restrict_iff K E Q''₀,
        hQ''₀_E]
    have hg_fix : g • Q₀ = Q₀ := by
      have hτ_fix : act (α, g) • Q''₀ = Q''₀ := by
        rw [hαg]
        exact MulAction.mem_stabilizer_iff.mp
          ((Place.stabilizer_eq_decompositionSubgroup (F := M) Q''₀).symm ▸ τ.property)
      rw [← hact_res, hτ_fix, hQ''₀_E]
    have hg_mem : g ∈ Q₀.integers.decompositionSubgroup M := by
      rw [← Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
      exact hg_fix
    have hres_g :
        Place.residueAut M Q₀ ⟨g, hg_mem⟩ = Place.residueAut M Q₀ ⟨φ₀, hφ₀⟩ := by
      ext z
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := Q₀.integers) z
      rw [hfrob, Place.residueAut_residue]
      have hx_int : algebraMap E E' (x : E) ∈ Q''₀.integers := by
        rw [← Place.mem_integers_restrict_iff K E Q''₀, hQ''₀_E]
        exact x.property
      let x' : Q''₀.integers := ⟨algebraMap E E' (x : E), hx_int⟩
      have hres0 : IsLocalRing.residue Q''₀.integers (τ • x' - x' ^ Nat.card K) = 0 := by
        rw [map_sub, map_pow, ← Place.residueAut_residue M Q''₀ τ x', hτ_frob, sub_self]
      have hlt : Q''₀.valuation ((τ : E' ≃ₐ[M] E') (algebraMap E E' (x : E)) -
          (algebraMap E E' (x : E)) ^ Nat.card K) < 1 := by
        simpa [x', ValuationSubring.coe_decompositionSubgroup_smul] using
          Q''₀.residue_eq_zero_iff_valuation_lt_one.mp hres0
      have hlt₀ : Q₀.valuation (g (x : E) - (x : E) ^ Nat.card K) < 1 := by
        let d : E := g (x : E) - (x : E) ^ Nat.card K
        have hd : Q''₀.valuation (algebraMap E E' d) < 1 := by
          simpa only [d, map_sub, map_pow, ← hact_E α g (x : E), hαg] using hlt
        rw [Place.valuation_algebraMap_restrict K E Q''₀ d, hQ''₀_E] at hd
        by_contra hge
        exact not_lt.mpr (one_le_pow₀ (not_lt.mp hge)) hd
      have hres₀ : IsLocalRing.residue Q₀.integers
          ((⟨g, hg_mem⟩ : Q₀.integers.decompositionSubgroup M) • x -
            x ^ Nat.card K) = 0 := by
        rw [Q₀.residue_eq_zero_iff_valuation_lt_one]
        simpa [ValuationSubring.coe_decompositionSubgroup_smul] using hlt₀
      rw [map_sub, map_pow, sub_eq_zero] at hres₀
      exact hres₀
    have _ : Algebra.IsSeparable (Q₀.restrict K M).ResidueField Q₀.ResidueField :=
      hP_unram.isSeparable hQ₀
    have hinertia : Nat.card (Q₀.integers.inertiaSubgroup M) = 1 := by
      rw [Place.card_inertiaSubgroup M Q₀, hP_unram.ramificationIdx_eq_one hQ₀]
    have hker :
        (⟨g, hg_mem⟩ : Q₀.integers.decompositionSubgroup M)⁻¹ * ⟨φ₀, hφ₀⟩ ∈
          Q₀.integers.inertiaSubgroup M := by
      rw [← Place.ker_residueAut M Q₀, MonoidHom.mem_ker, map_mul, map_inv, hres_g,
        inv_mul_cancel]
    have h1 :
        (⟨g, hg_mem⟩ : Q₀.integers.decompositionSubgroup M)⁻¹ * ⟨φ₀, hφ₀⟩ = 1 :=
      congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hinertia).1.elim ⟨_, hker⟩ 1)
    exact congrArg Subtype.val (inv_mul_eq_one.mp h1)
  have hτ_eq : (τ : E' ≃ₐ[M] E') = act (φ, φ₀) := by rw [← hαg, hα_eq, hg_eq]
  have hτ_mem : act (φ, φ₀) ∈ Q''₀.integers.decompositionSubgroup M := hτ_eq ▸ τ.property
  have hτ_sub_eq :
      (⟨act (φ, φ₀), hτ_mem⟩ : Q''₀.integers.decompositionSubgroup M) = τ :=
    Subtype.ext hτ_eq.symm
  exact ⟨Q''₀, hQ''₀_M, hP_unram_E', hτ_mem,
    fun x ↦ by rw [hτ_sub_eq]; exact hτ_frob x⟩

universe u v w

/-- **Galois twist of a geometric function field**: given a finite Galois extension `E / M` of
geometric function fields over a finite field `K` and `σ ∈ Gal(E / M)`, there exists a finite
extension `Eσ / M` with exact constant field `K`, the same genus `g(Eσ / K) = g(E / K)`, and the
exact fiber-counting property: for every unramified degree-1 place `P` of `M / K` with Frobenius
`φ₀` at `Q₀ | P`, the number of degree-1 places of `Eσ / K` above `P` equals
`|{g ∈ Gal(E / M) | g * φ₀ * g⁻¹ = σ}|`. -/
theorem exists_galoisTwist {K : Type u} {M : Type v} {E : Type w}
    [Field K] [Finite K] [Field M] [Field E]
    [Algebra K M] [Algebra K E] [Algebra M E] [IsScalarTower K M E]
    [FiniteDimensional M E] [IsGalois M E]
    (hM : IsFunctionField K M) (hexE : IsIntegrallyClosedIn K E)
    (σ : E ≃ₐ[M] E) :
    ∃ (Eσ : Type w) (_ : Field Eσ) (_ : Algebra K Eσ) (_ : Algebra M Eσ)
      (_ : IsScalarTower K M Eσ) (_ : FiniteDimensional M Eσ),
      IsFunctionField K Eσ ∧
      IsIntegrallyClosedIn K Eσ ∧
      genus K Eσ = genus K E ∧
      ∀ (P : Place K M), P.degree = 1 → P.IsUnramified (k' := K) (F' := E) →
        ∀ (Q₀ : Place K E), Q₀.restrict K M = P →
        ∀ (φ₀ : E ≃ₐ[M] E) (hφ₀ : φ₀ ∈ Q₀.integers.decompositionSubgroup M),
          (∀ x : Q₀.ResidueField,
            Place.residueAut M Q₀ ⟨φ₀, hφ₀⟩ x = x ^ Nat.card K) →
          ({Q' : Place K Eσ | Q'.restrict K M = P ∧ Q'.degree = 1}).ncard =
            ({g : E ≃ₐ[M] E | g * φ₀ * g⁻¹ = σ}).ncard := by
  classical
  have hE : IsFunctionField K E := hM.finite_extension
  let _ : Fintype K := Fintype.ofFinite K
  let d : ℕ := orderOf σ
  have hd_pos : 1 ≤ d := orderOf_pos σ
  let Ω : Type w := AlgebraicClosure E
  let K' : IntermediateField K Ω := finiteConstSubfield K Ω d
  have hK'_fin : Finite K' := finite_finiteConstSubfield K Ω hd_pos
  have hK'_fd : FiniteDimensional K K' := finiteDimensional_finiteConstSubfield K Ω hd_pos
  have hK'_rank : Module.finrank K K' = d := finrank_finiteConstSubfield K Ω hd_pos
  have _ : Algebra.IsSeparable K K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let φ : K' ≃ₐ[K] K' := FiniteField.frobeniusAlgEquivOfAlgebraic K K'
  have hφ_apply (c : K') : φ c = c ^ Nat.card K := by
    change c ^ Fintype.card K = c ^ Nat.card K
    rw [Nat.card_eq_fintype_card]
  have hφ_ord : orderOf φ = d :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K K').trans hK'_rank
  have hφ_gen : ∀ α : K' ≃ₐ[K] K', ∃ n : ℕ, φ ^ n = α := fun α ↦ by
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K K').2 α
    exact ⟨n.val, hn⟩
  have hφ_zgen : ∀ α : K' ≃ₐ[K] K', α ∈ Subgroup.zpowers φ := fun α ↦ by
    obtain ⟨n, rfl⟩ := hφ_gen α
    exact ⟨n, zpow_natCast φ n⟩
  have hσ_dvd : orderOf σ ∣ orderOf φ := by rw [hφ_ord]
  let ψ : (K' ≃ₐ[K] K') →* (E ≃ₐ[M] E) := monoidHomOfForallMemZpowers hφ_zgen hσ_dvd
  have hψ_φ : ψ φ = σ := monoidHomOfForallMemZpowers_apply_gen hφ_zgen hσ_dvd
  let E' : IntermediateField E Ω := constantCompositum E K' Ω
  let _ : Algebra K' E' := constantCompositumAlgebra E K' Ω
  have _ : IsScalarTower K' E' Ω := isScalarTower_constantCompositum E K' Ω
  have _ : IsScalarTower K K' E' := isScalarTower_base_constantCompositum K E K' Ω
  have _ : IsScalarTower K M E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K E E', IsScalarTower.algebraMap_apply M E E',
      ← IsScalarTower.algebraMap_apply K M E]
  have hE'_top : constantCompositum E K' E' = ⊤ :=
    (constantCompositum_eq_top_iff E K' Ω E').mpr rfl
  have hE'_ex_K' : IsIntegrallyClosedIn K' E' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := K) hexE hE'_top
  have hE'_genus : genus K' E' = genus K E :=
    genus_eq_genus_of_constantCompositum_eq_top hE hexE hE'_top
  obtain ⟨act, hE'_fd_M, hE'_gal_M, hact_E, hact_K'⟩ :=
    constantCompositum_galois_prod hM hexE hE'_top
  let ρ : (K' ≃ₐ[K] K') →* (E' ≃ₐ[M] E') :=
    { toFun := fun α ↦ act (α, ψ α)
      map_one' := by
        change act (1, ψ 1) = 1
        rw [map_one]
        exact map_one act
      map_mul' := fun α₁ α₂ ↦ by
        change act (α₁ * α₂, ψ (α₁ * α₂)) =
          act (α₁, ψ α₁) * act (α₂, ψ α₂)
        rw [map_mul ψ]
        exact map_mul act (α₁, ψ α₁) (α₂, ψ α₂) }
  let ρK : (K' ≃ₐ[K] K') →* (E' ≃ₐ[K] E') := (AlgEquiv.restrictScalarsHom K).comp ρ
  have hρK_semi : ∀ α c, ρK α (algebraMap K' E' c) = algebraMap K' E' (α c) := fun α c ↦
    hact_K' α (ψ α) c
  let Eσ : IntermediateField M E' := IntermediateField.fixedField ρ.range
  let EσK : IntermediateField K E' := IntermediateField.fixedField ρK.range
  have hEσ_eq_set : (Eσ : Set E') = (EσK : Set E') := by
    ext z
    simp only [Eσ, EσK, SetLike.mem_coe, IntermediateField.mem_fixedField_iff,
      MonoidHom.mem_range]
    constructor
    · rintro hz _ ⟨α, rfl⟩
      exact hz (ρ α) ⟨α, rfl⟩
    · rintro hz _ ⟨α, rfl⟩
      exact hz (ρK α) ⟨α, rfl⟩
  have hEσ_comp : constantCompositum Eσ K' E' = ⊤ := by
    have hcompK : constantCompositum EσK K' E' = ⊤ :=
      GaloisDescent.constantCompositum_fixedField_eq_top hρK_semi
    refine (constantCompositum_eq_top_iff_of_range_eq (E := Eσ) (F := EσK) (k' := K') (F' := E')
      ?_).mpr hcompK
    ext z
    simp only [RingHom.mem_range]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨x, (Set.ext_iff.mp hEσ_eq_set x).mp hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨x, (Set.ext_iff.mp hEσ_eq_set x).mpr hx⟩, rfl⟩
  have hEσ_ex : IsIntegrallyClosedIn K Eσ := by
    have hexK : IsIntegrallyClosedIn K EσK :=
      GaloisDescent.isIntegrallyClosedIn_fixedField hρK_semi hE'_ex_K'
    refine (isIntegrallyClosedIn_iff).mpr ⟨(algebraMap K Eσ).injective, fun {z} hz ↦ ?_⟩
    let zK : EσK := ⟨z.val, (Set.ext_iff.mp hEσ_eq_set z.val).mp z.property⟩
    have hzK : IsIntegral K zK := by
      have hmap : IsIntegral K (z.val : E') := hz.map (IsScalarTower.toAlgHom K Eσ E')
      exact (isIntegral_algebraMap_iff (R := K) (A := EσK) (B := E')).mp hmap
    obtain ⟨c, hc⟩ := hexK.isIntegral_iff.mp hzK
    have hval : (algebraMap K Eσ c : E') = z.val := by
      calc (algebraMap K Eσ c : E')
          = algebraMap M E' (algebraMap K M c) := by
              rw [IsScalarTower.algebraMap_apply K M Eσ]; rfl
        _ = algebraMap K E' c := (IsScalarTower.algebraMap_apply K M E' c).symm
        _ = z.val := congrArg Subtype.val hc
    exact ⟨c, Subtype.ext hval⟩
  have hEσ_fd_M : FiniteDimensional M Eσ := FiniteDimensional.left M Eσ E'
  have hEσ_fn : IsFunctionField K Eσ := hM.finite_extension
  have hEσ_genus : genus K Eσ = genus K E := by
    rw [← genus_eq_genus_of_constantCompositum_eq_top hEσ_fn hEσ_ex hEσ_comp, hE'_genus]
  refine ⟨Eσ, inferInstance, inferInstance, inferInstance, inferInstance, hEσ_fd_M,
    hEσ_fn, hEσ_ex, hEσ_genus, ?_⟩
  intro P hP_deg hP_unram Q₀ hQ₀ φ₀ hφ₀ hfrob
  obtain ⟨Q''₀, hQ''₀_M, hP_unram_E', hτ_mem, hτ_frob⟩ :=
    frobenius_constantCompositum_eq hM hE'_top act hact_E hact_K' φ hφ_apply
      hP_deg hP_unram hQ₀ hφ₀ hfrob
  have hfib := card_fixingSubgroup_mul_ncard_degree_one_fiber hM Eσ hP_deg hP_unram_E' hQ''₀_M
    hτ_mem hτ_frob
  have hfix_Eσ : Eσ.fixingSubgroup = ρ.range :=
    IntermediateField.fixingSubgroup_fixedField ρ.range
  have hρ_inj : Function.Injective ρ := fun α₁ α₂ h ↦
    congrArg Prod.fst (act.injective h)
  have hcard_fix : Nat.card Eσ.fixingSubgroup = d := by
    have hbij : Function.Bijective (fun α ↦ (⟨ρ α, ⟨α, rfl⟩⟩ : ρ.range)) :=
      ⟨fun _ _ h ↦ hρ_inj (congrArg Subtype.val h),
        fun ⟨_, ⟨α, hα⟩⟩ ↦ ⟨α, Subtype.ext hα⟩⟩
    rw [hfix_Eσ, ← Nat.card_congr (Equiv.ofBijective _ hbij),
      IsGalois.card_aut_eq_finrank K K', hK'_rank]
  have hRHS_card :
      ({γ : E' ≃ₐ[M] E' | γ * act (φ, φ₀) * γ⁻¹ ∈ Eσ.fixingSubgroup}).ncard =
        d * ({g : E ≃ₐ[M] E | g * φ₀ * g⁻¹ = σ}).ncard := by
    have hcomm_K' : ∀ α : K' ≃ₐ[K] K', α * φ * α⁻¹ = φ := fun α ↦ by
      obtain ⟨n, rfl⟩ := hφ_gen α
      rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
    have hmem_iff (α : K' ≃ₐ[K] K') (g : E ≃ₐ[M] E) :
        act (α, g) * act (φ, φ₀) * (act (α, g))⁻¹ ∈ Eσ.fixingSubgroup ↔
          g * φ₀ * g⁻¹ = σ := by
      have hconj :
          act (α, g) * act (φ, φ₀) * (act (α, g))⁻¹ = act (φ, g * φ₀ * g⁻¹) := by
        rw [← map_inv, ← map_mul, ← map_mul]
        congr 1
        exact Prod.ext (hcomm_K' α) rfl
      rw [hconj, hfix_Eσ]
      simp only [MonoidHom.mem_range]
      constructor
      · rintro ⟨β, hβ⟩
        have hpair := act.injective hβ
        have hβφ : β = φ := congrArg Prod.fst hpair
        have hψβ : ψ β = g * φ₀ * g⁻¹ := congrArg Prod.snd hpair
        rw [← hψβ, hβφ, hψ_φ]
      · intro h
        exact ⟨φ, by change act (φ, ψ φ) = _; rw [hψ_φ, h]⟩
    let S1 : Set (E' ≃ₐ[M] E') := {γ | γ * act (φ, φ₀) * γ⁻¹ ∈ Eσ.fixingSubgroup}
    let S2 : Set ((K' ≃ₐ[K] K') × (E ≃ₐ[M] E)) :=
      Set.univ ×ˢ {g : E ≃ₐ[M] E | g * φ₀ * g⁻¹ = σ}
    have hbij_S : Set.BijOn act S2 S1 := by
      refine ⟨fun ⟨α, g⟩ ⟨_, hg⟩ ↦ (hmem_iff α g).mpr hg,
        fun _ _ _ _ h ↦ act.injective h, fun γ hγ ↦ ?_⟩
      obtain ⟨⟨α, g⟩, rfl⟩ := act.surjective γ
      exact ⟨(α, g), ⟨trivial, (hmem_iff α g).mp hγ⟩, rfl⟩
    have heq_ncard : S1.ncard = S2.ncard := hbij_S.ncard_eq.symm
    change S1.ncard = _
    rw [heq_ncard, Set.ncard_prod, Set.ncard_univ, IsGalois.card_aut_eq_finrank K K', hK'_rank]
  rw [hcard_fix, hRHS_card] at hfib
  exact Nat.eq_of_mul_eq_mul_left hd_pos hfib

end GaloisTwist

/-! ### 2. Full Hasse–Weil theorem -/

section HasseWeil

/-- Every geometric algebraic function field of genus `0` over `Fq` has exactly `|Fq| + 1` places
of degree `1`. -/
lemma ncard_degree_one_of_genus_zero {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    (hg : genus Fq F = 0) :
    ({P : Place Fq F | P.degree = 1}).ncard = Nat.card Fq + 1 := by
  have h1 := weightedPlaceCount_eq_sub_sum_roots hF hex (r := 1) le_rfl
  have ⟨_, _, hcard⟩ := zetaRecipPoly_monic_and_degree hF hex
  rw [hg, mul_zero] at hcard
  have hempty : (zetaRecipPoly Fq F).roots = 0 := Multiset.card_eq_zero.mp hcard
  rw [weightedPlaceCount_one, hempty, Multiset.map_zero, Multiset.sum_zero, sub_zero,
    pow_one] at h1
  exact_mod_cast h1

/-- Summing degree-1 fibers over a finite set `U` of places of `M / K` is bounded by the total
number of degree-1 places of any finite extension `L / M`. -/
private lemma sum_ncard_degree_one_fiber_le {K M L : Type*} [Field K] [Finite K] [Field M]
    [Field L] [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [FiniteDimensional M L] (hM : IsFunctionField K M) (U : Finset (Place K M)) :
    ∑ P ∈ U, ({Q : Place K L | Q.restrict K M = P ∧ Q.degree = 1}).ncard ≤
      ({Q : Place K L | Q.degree = 1}).ncard := by
  classical
  have hL : IsFunctionField K L := hM.finite_extension
  have hfin : ({Q : Place K L | Q.degree = 1}).Finite :=
    (Place.finite_setOf_degree_le hL 1).subset fun _ h ↦ h.le
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have heq : ∀ P ∈ U, ({Q : Place K L | Q.restrict K M = P ∧ Q.degree = 1}).ncard =
      (hfin.toFinset.filter fun Q ↦ Q.restrict K M = P).card := fun P _ ↦ by
    have hPfin : ({Q : Place K L | Q.restrict K M = P ∧ Q.degree = 1}).Finite :=
      hfin.subset fun _ h ↦ h.2
    rw [Set.ncard_eq_toFinset_card _ hPfin]
    congr 1
    ext Q
    simp [and_comm]
  rw [Finset.sum_congr rfl heq, ← Finset.card_biUnion]
  · refine Finset.card_le_card fun Q hQ ↦ ?_
    obtain ⟨_, _, hQ'⟩ := Finset.mem_biUnion.mp hQ
    exact (Finset.mem_filter.mp hQ').1
  · intro P₁ _ P₂ _ hne
    refine Finset.disjoint_left.mpr fun Q h1 h2 ↦ hne ?_
    exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2

/-- Averaging `exists_galoisTwist` and `ncard_degree_one_le_bombieri` over all twists `σ ∉ H` in
a geometric Galois extension `E / M` over a square finite field `|K| = Q²` yields a lower bound on
the degree-1 place count of any intermediate field `F' ≤ E`. -/
private lemma stepanov_lower_bound_step {K M E : Type*} [Field K] [Finite K] [Field M] [Field E]
    [Algebra K M] [Algebra K E] [Algebra M E] [IsScalarTower K M E]
    [FiniteDimensional M E] [IsGalois M E]
    (hM : IsFunctionField K M) (hexE : IsIntegrallyClosedIn K E)
    (F' : IntermediateField M E) {Q : ℕ} (hK_card : Nat.card K = Q ^ 2)
    (hQ_gt : (genus K E + 1) ^ 2 < Q) (U : Finset (Place K M))
    (hU : ∀ P ∈ U, P.degree = 1 ∧ P.IsUnramified (k' := K) (F' := E)) :
    Nat.card (E ≃ₐ[M] E) * U.card ≤
      Nat.card F'.fixingSubgroup * ({R : Place K F' | R.degree = 1}).ncard +
        (Nat.card (E ≃ₐ[M] E) - Nat.card F'.fixingSubgroup) *
          (Q ^ 2 + (2 * genus K E + 1) * Q) := by
  classical
  let _ : Fintype (E ≃ₐ[M] E) := Fintype.ofFinite _
  let _ : Fintype K := Fintype.ofFinite K
  -- Pick a place `Q₀ P | P` and Frobenius `φ₀ P` for every `P ∈ U`.
  have hpick : ∀ P : U,
      ∃ (Q₀ : Place K E) (_ : Q₀.restrict K M = P.val) (φ₀ : E ≃ₐ[M] E)
        (hφ₀ : φ₀ ∈ Q₀.integers.decompositionSubgroup M),
        ∀ x : Q₀.ResidueField,
          Place.residueAut M Q₀ ⟨φ₀, hφ₀⟩ x = x ^ Nat.card K := by
    rintro ⟨P, hP⟩
    have ⟨hP_deg, hP_unram⟩ := hU P hP
    obtain ⟨Q₀, hQ₀⟩ := hP_unram.exists_restrict_eq
    have _ : FiniteDimensional K (Q₀.restrict K M).ResidueField :=
      hQ₀ ▸ P.finiteDimensional_residueField hM
    have _ : Finite (Q₀.restrict K M).ResidueField := Module.finite_of_finite K
    let _ : Fintype (Q₀.restrict K M).ResidueField := Fintype.ofFinite _
    have hcardP : Fintype.card (Q₀.restrict K M).ResidueField = Nat.card K := by
      rw [Module.card_eq_pow_finrank (K := K) (V := (Q₀.restrict K M).ResidueField),
        ← Place.degree_eq_finrank, hQ₀, hP_deg, pow_one, Nat.card_eq_fintype_card]
    obtain ⟨τ, hτ⟩ := Place.residueAut_surjective M Q₀
      (FiniteField.frobeniusAlgEquivOfAlgebraic (Q₀.restrict K M).ResidueField Q₀.ResidueField)
    refine ⟨Q₀, hQ₀, τ.val, τ.property, fun x ↦ ?_⟩
    rw [hτ, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, hcardP]
  let Q₀ : U → Place K E := fun P ↦ Classical.choose (hpick P)
  have hQ₀ (P : U) : (Q₀ P).restrict K M = P.val :=
    Classical.choose (Classical.choose_spec (hpick P))
  let φ₀ : U → (E ≃ₐ[M] E) := fun P ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hpick P)))
  have hφ₀_mem (P : U) : φ₀ P ∈ (Q₀ P).integers.decompositionSubgroup M :=
    Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hpick P))))
  have hfrob (P : U) (x : (Q₀ P).ResidueField) :
      Place.residueAut M (Q₀ P) ⟨φ₀ P, hφ₀_mem P⟩ x = x ^ Nat.card K :=
    Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hpick P)))) x
  let H := F'.fixingSubgroup
  let H_in : Finset (E ≃ₐ[M] E) := Finset.univ.filter (· ∈ H)
  let H_out : Finset (E ≃ₐ[M] E) := Finset.univ.filter (· ∉ H)
  -- Per-place identity: `|G| = |H| N₁(F'|P) + ∑_{σ ∉ H} #{g : g φ₀(P) g⁻¹ = σ}`.
  have hper_place (P : U) :
      Nat.card (E ≃ₐ[M] E) =
        Nat.card H * ({R : Place K F' | R.restrict K M = P.val ∧ R.degree = 1}).ncard +
          ∑ σ ∈ H_out, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard := by
    have hsum_all :
        ∑ σ : E ≃ₐ[M] E, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard =
          Nat.card (E ≃ₐ[M] E) := by
      have hcard_eq : ∀ σ : E ≃ₐ[M] E,
          ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard =
            (Finset.univ.filter fun g : E ≃ₐ[M] E ↦
              g * φ₀ P * g⁻¹ = σ).card := fun σ ↦ by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        congr 1; ext g; simp
      rw [Finset.sum_congr rfl fun σ _ ↦ hcard_eq σ,
        ← Finset.card_eq_sum_card_fiberwise (f := fun g : E ≃ₐ[M] E ↦ g * φ₀ P * g⁻¹)
          (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
        Nat.card_eq_fintype_card, Finset.card_univ]
    have hsplit : ∑ σ : E ≃ₐ[M] E, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard =
        (∑ σ ∈ H_in, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard) +
          ∑ σ ∈ H_out, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H) _).symm
    have hsum_in : ∑ σ ∈ H_in, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard =
        Nat.card H * ({R : Place K F' | R.restrict K M = P.val ∧ R.degree = 1}).ncard := by
      have hcard_eq : ∀ σ ∈ H_in, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard =
          ((Finset.univ.filter fun g : E ≃ₐ[M] E ↦ g * φ₀ P * g⁻¹ ∈ H).filter
            fun g ↦ g * φ₀ P * g⁻¹ = σ).card := fun σ hσ ↦ by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        congr 1; ext g
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hσ).2, h⟩, fun h ↦ h.2⟩
      rw [Finset.sum_congr rfl hcard_eq,
        ← Finset.card_eq_sum_card_fiberwise (f := fun g : E ≃ₐ[M] E ↦ g * φ₀ P * g⁻¹)
          (s := Finset.univ.filter fun g : E ≃ₐ[M] E ↦ g * φ₀ P * g⁻¹ ∈ H) (t := H_in)
          (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)]
      have hnc : (Finset.univ.filter fun g : E ≃ₐ[M] E ↦ g * φ₀ P * g⁻¹ ∈ H).card =
          ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ ∈ H}).ncard := by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        congr 1; ext g; simp
      rw [hnc]
      exact (card_fixingSubgroup_mul_ncard_degree_one_fiber hM F' (hU P.val P.property).1
        (hU P.val P.property).2 (hQ₀ P) (hφ₀_mem P) (hfrob P)).symm
    omega
  -- Twist + Bombieri upper bound for each individual `σ ∈ Gal(E/M)`.
  have htwist_bound (σ : E ≃ₐ[M] E) :
      ∑ P : U, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard ≤
        Q ^ 2 + (2 * genus K E + 1) * Q := by
    obtain ⟨Eσ, _, _, _, _, _, hEσ_fn, hEσ_ex, hEσ_genus, hEσ_fib⟩ :=
      exists_galoisTwist hM hexE σ
    have heq_P : ∀ P : U, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard =
        ({Q' : Place K Eσ | Q'.restrict K M = P.val ∧ Q'.degree = 1}).ncard := fun P ↦
      (hEσ_fib P.val (hU P.val P.property).1 (hU P.val P.property).2 (Q₀ P) (hQ₀ P) (φ₀ P)
          (hφ₀_mem P)
        (hfrob P)).symm
    calc ∑ P : U, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard
        = ∑ P : U, ({Q' : Place K Eσ | Q'.restrict K M = P.val ∧ Q'.degree = 1}).ncard :=
          Finset.sum_congr rfl fun P _ ↦ heq_P P
      _ = ∑ P ∈ U, ({Q' : Place K Eσ | Q'.restrict K M = P ∧ Q'.degree = 1}).ncard :=
          Finset.sum_coe_sort U (fun P ↦
            ({Q' : Place K Eσ | Q'.restrict K M = P ∧ Q'.degree = 1}).ncard)
      _ ≤ ({Q' : Place K Eσ | Q'.degree = 1}).ncard := sum_ncard_degree_one_fiber_le hM U
      _ ≤ Q ^ 2 + (2 * genus K Eσ + 1) * Q :=
          ncard_degree_one_le_bombieri hEσ_fn hEσ_ex hK_card (hEσ_genus.symm ▸ hQ_gt)
      _ = Q ^ 2 + (2 * genus K E + 1) * Q := by rw [hEσ_genus]
  -- Sum the per-place identity over all `P ∈ U`.
  have htotal : Nat.card (E ≃ₐ[M] E) * U.card =
      Nat.card H * (∑ P ∈ U, ({R : Place K F' | R.restrict K M = P ∧ R.degree = 1}).ncard) +
        ∑ σ ∈ H_out, ∑ P : U, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard := by
    have h1 : ∑ _ : U, Nat.card (E ≃ₐ[M] E) = Nat.card (E ≃ₐ[M] E) * U.card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
    rw [← h1, Finset.sum_congr rfl fun P _ ↦ hper_place P, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_coe_sort U (fun P ↦
        ({R : Place K F' | R.restrict K M = P ∧ R.degree = 1}).ncard)]
  have hH_out_card : H_out.card = Nat.card (E ≃ₐ[M] E) - Nat.card H := by
    have hH_in : H_in.card = Nat.card H := by
      have hset : (H_in : Set (E ≃ₐ[M] E)) = (H : Set (E ≃ₐ[M] E)) := by ext g; simp [H_in]
      rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq]; rfl
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun g : E ≃ₐ[M] E ↦ g ∈ H)
    change H_in.card + H_out.card = (Finset.univ : Finset (E ≃ₐ[M] E)).card at hadd
    rw [hH_in, Finset.card_univ, ← Nat.card_eq_fintype_card] at hadd
    omega
  rw [htotal]
  refine Nat.add_le_add
    (Nat.mul_le_mul_left _ (sum_ncard_degree_one_fiber_le hM U)) ?_
  calc ∑ σ ∈ H_out, ∑ P : U, ({g : E ≃ₐ[M] E | g * φ₀ P * g⁻¹ = σ}).ncard
      ≤ ∑ _ ∈ H_out, (Q ^ 2 + (2 * genus K E + 1) * Q) :=
        Finset.sum_le_sum fun σ _ ↦ htwist_bound σ
    _ = H_out.card * (Q ^ 2 + (2 * genus K E + 1) * Q) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = (Nat.card (E ≃ₐ[M] E) - Nat.card H) * (Q ^ 2 + (2 * genus K E + 1) * Q) := by
        rw [hH_out_card]

/-- Monotonicity of `constantCompositum` in the base function field inside an ambient field `Ω`. -/
private lemma constantCompositum_subset {A B K' Ω : Type*} [Field A] [Field B] [Field K']
    [Field Ω] [Algebra A B] [Algebra A Ω] [Algebra B Ω] [Algebra K' Ω] [IsScalarTower A B Ω] :
    (constantCompositum A K' Ω : Set Ω) ⊆ (constantCompositum B K' Ω : Set Ω) := by
  let T : IntermediateField A Ω :=
    { carrier := (constantCompositum B K' Ω : Set Ω)
      add_mem' := fun ha hb ↦ add_mem ha hb
      mul_mem' := fun ha hb ↦ mul_mem ha hb
      zero_mem' := zero_mem _
      one_mem' := one_mem _
      inv_mem' := fun _ ha ↦ inv_mem ha
      algebraMap_mem' := fun a ↦ by
        change algebraMap A Ω a ∈ constantCompositum B K' Ω
        rw [IsScalarTower.algebraMap_apply A B Ω]
        exact IntermediateField.algebraMap_mem _ _ }
  have hle : constantCompositum A K' Ω ≤ T := by
    rw [constantCompositum_def]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    exact algebraMap_mem_constantCompositum B K' Ω c
  exact fun _ hx ↦ hle hx

/-- Lifting a finite Galois extension `E₀ / M₀` along a constant extension `K'` preserves
Galoisness and does not increase the degree: `[E' : M'] ≤ [E₀ : M₀]`. -/
private lemma isGalois_and_finrank_le_constantCompositum {K' M₀ E₀ M' E' : Type*}
    [Field K'] [Field M₀] [Field E₀] [Field M'] [Field E']
    [Algebra M₀ E₀] [Algebra M₀ M'] [Algebra M₀ E'] [Algebra M' E'] [Algebra E₀ E']
    [Algebra K' M'] [Algebra K' E'] [IsScalarTower M₀ E₀ E'] [IsScalarTower M₀ M' E']
    [IsScalarTower K' M' E'] [FiniteDimensional M₀ E₀] [IsGalois M₀ E₀]
    (hE'_top : constantCompositum E₀ K' E' = ⊤) :
    FiniteDimensional M' E' ∧ IsGalois M' E' ∧
      Module.finrank M' E' ≤ Module.finrank M₀ E₀ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element M₀ E₀
  let α' : E' := algebraMap E₀ E' α
  have hα_int : IsIntegral M₀ α := Algebra.IsIntegral.isIntegral α
  have hp_monic : (minpoly M₀ α).Monic := minpoly.monic hα_int
  let p' : Polynomial M' := (minpoly M₀ α).map (algebraMap M₀ M')
  have hp'_monic : p'.Monic := hp_monic.map _
  have hp'_aeval : Polynomial.aeval α' p' = 0 := by
    rw [Polynomial.aeval_map_algebraMap,
      show α' = IsScalarTower.toAlgHom M₀ E₀ E' α from rfl,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hα'_int : IsIntegral M' α' := ⟨p', hp'_monic, hp'_aeval⟩
  have hgen : M'⟮α'⟯ = ⊤ := by
    have hE₀_le : ∀ e : E₀, algebraMap E₀ E' e ∈ M'⟮α'⟯ := fun e ↦ by
      have he : e ∈ M₀⟮α⟯ := hα.symm ▸ IntermediateField.mem_top
      let S : IntermediateField M₀ E₀ :=
        { carrier := {x : E₀ | algebraMap E₀ E' x ∈ M'⟮α'⟯}
          add_mem' := fun ha hb ↦ by simpa [map_add] using add_mem ha hb
          mul_mem' := fun ha hb ↦ by simpa [map_mul] using mul_mem ha hb
          zero_mem' := by simp [map_zero], one_mem' := by simp [map_one]
          inv_mem' := fun _ ha ↦ by
            change algebraMap E₀ E' _⁻¹ ∈ M'⟮α'⟯; rw [map_inv₀]; exact inv_mem ha
          algebraMap_mem' := fun m ↦ by
            change algebraMap E₀ E' (algebraMap M₀ E₀ m) ∈ M'⟮α'⟯
            rw [← IsScalarTower.algebraMap_apply M₀ E₀ E',
              IsScalarTower.algebraMap_apply M₀ M' E']
            exact IntermediateField.algebraMap_mem _ _ }
      have hle : M₀⟮α⟯ ≤ S :=
        IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self M' α')
      exact hle he
    let T : IntermediateField E₀ E' :=
      { carrier := (M'⟮α'⟯ : Set E')
        add_mem' := fun ha hb ↦ add_mem ha hb, mul_mem' := fun ha hb ↦ mul_mem ha hb
        zero_mem' := zero_mem M'⟮α'⟯, one_mem' := one_mem M'⟮α'⟯
        inv_mem' := fun _ ha ↦ inv_mem ha, algebraMap_mem' := hE₀_le }
    have hcomp_le : constantCompositum E₀ K' E' ≤ T := by
      rw [constantCompositum_def]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      change algebraMap K' E' c ∈ M'⟮α'⟯
      rw [IsScalarTower.algebraMap_apply K' M' E']; exact IntermediateField.algebraMap_mem _ _
    rw [eq_top_iff]; intro z _
    exact hcomp_le (hE'_top.symm ▸ IntermediateField.mem_top)
  have _ : FiniteDimensional M' M'⟮α'⟯ := IntermediateField.adjoin.finiteDimensional hα'_int
  let eTop : M'⟮α'⟯ ≃ₐ[M'] E' :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  have hfd : FiniteDimensional M' E' := Module.Finite.equiv eTop.toLinearEquiv
  have hfinrank_le : Module.finrank M' E' ≤ Module.finrank M₀ E₀ := by
    have h1 : Module.finrank M' E' = (minpoly M' α').natDegree := by
      rw [← eTop.toLinearEquiv.finrank_eq, IntermediateField.adjoin.finrank hα'_int]
    have h2 : Module.finrank M₀ E₀ = (minpoly M₀ α).natDegree := by
      let e0 : M₀⟮α⟯ ≃ₐ[M₀] E₀ :=
        (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
      rw [← e0.toLinearEquiv.finrank_eq, IntermediateField.adjoin.finrank hα_int]
    rw [h1, h2]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd M' α' hp'_aeval) hp'_monic.ne_zero).trans
      Polynomial.natDegree_map_le
  have hp_sep : (minpoly M₀ α).Separable := Algebra.IsSeparable.isSeparable M₀ α
  have hp'_splits : (p'.map (algebraMap M' E')).Splits := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq M₀ M' E',
      IsScalarTower.algebraMap_eq M₀ E₀ E', ← Polynomial.map_map]
    exact (Normal.splits (inferInstance : Normal M₀ E₀) α).map (algebraMap E₀ E')
  have hp'_adjoin : Algebra.adjoin M' (p'.rootSet E') = ⊤ := by
    rw [eq_top_iff]
    have hsub_top : Algebra.adjoin M' {α'} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        hα'_int.isAlgebraic, hgen]
      rfl
    rw [← hsub_top]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
      ((Polynomial.mem_rootSet_of_ne hp'_monic.ne_zero).mpr hp'_aeval))
  have _ : p'.IsSplittingField M' E' := ⟨hp'_splits, hp'_adjoin⟩
  exact ⟨hfd, IsGalois.of_separable_splitting_field (p := p') hp_sep.map, hfinrank_le⟩

/-- Pure arithmetic rearrangement converting the integer inequality from
`stepanov_lower_bound_step` into the real lower bound `Q² - N (R₀ + 2 gE + 1) Q ≤ W`. -/
private lemma real_lower_bound_of_stepanov {Gc Hc N Q gE R₀ W Ucard : ℕ}
    (hHc_pos : 1 ≤ Hc) (hHc_le_Gc : Hc ≤ Gc) (hGc_le_N : Gc ≤ N) (hQ_pos : 1 ≤ Q)
    (hU_card : Q ^ 2 + 1 ≤ Ucard + R₀)
    (hstep : Gc * Ucard ≤ Hc * W + (Gc - Hc) * (Q ^ 2 + (2 * gE + 1) * Q)) :
    (Q : ℝ) ^ 2 - (N : ℝ) * ((R₀ + (2 * gE + 1) : ℕ) : ℝ) * (Q : ℝ) ≤ (W : ℝ) := by
  have hnat_ineq :
      Gc * (Q ^ 2 + 1) ≤ Hc * W + (Gc - Hc) * (Q ^ 2 + (2 * gE + 1) * Q) + Gc * R₀ := by
    have hmul := Nat.mul_le_mul_left Gc hU_card
    rw [mul_add Gc Ucard R₀] at hmul
    exact hmul.trans (Nat.add_le_add_right hstep _)
  have hreal_ineq :
      (Gc : ℝ) * ((Q : ℝ) ^ 2 + 1) ≤ (Hc : ℝ) * (W : ℝ) +
        ((Gc : ℝ) - (Hc : ℝ)) * ((Q : ℝ) ^ 2 + (2 * (gE : ℝ) + 1) * (Q : ℝ)) +
        (Gc : ℝ) * (R₀ : ℝ) := by
    have hcast : ((Gc * (Q ^ 2 + 1) : ℕ) : ℝ) ≤
        ((Hc * W + (Gc - Hc) * (Q ^ 2 + (2 * gE + 1) * Q) + Gc * R₀ : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    push_cast [Nat.cast_sub hHc_le_Gc] at hcast
    linarith
  set C : ℝ := (N : ℝ) * ((R₀ + (2 * gE + 1) : ℕ) : ℝ)
  have hHc_pos_r : (0 : ℝ) < (Hc : ℝ) := Nat.cast_pos.mpr hHc_pos
  have hHc_ge1_r : (1 : ℝ) ≤ (Hc : ℝ) := by exact_mod_cast hHc_pos
  have hGc_le_N_r : (Gc : ℝ) ≤ (N : ℝ) := by exact_mod_cast hGc_le_N
  have hQ_ge1_r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
  have hC_ge :
      (Gc : ℝ) * (R₀ : ℝ) + ((Gc : ℝ) - (Hc : ℝ)) * (2 * (gE : ℝ) + 1) * (Q : ℝ) ≤
        (Hc : ℝ) * (C * (Q : ℝ)) := by
    have h1 : (Gc : ℝ) * (R₀ : ℝ) ≤ (N : ℝ) * (R₀ : ℝ) * (Q : ℝ) :=
      (mul_le_mul_of_nonneg_right hGc_le_N_r (Nat.cast_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) hQ_ge1_r)
    have h2 : ((Gc : ℝ) - (Hc : ℝ)) * (2 * (gE : ℝ) + 1) * (Q : ℝ) ≤
        (N : ℝ) * (2 * (gE : ℝ) + 1) * (Q : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (2 * (gE : ℝ) + 1) * (Q : ℝ) by positivity]
    have h3 : (N : ℝ) * (R₀ : ℝ) * (Q : ℝ) + (N : ℝ) * (2 * (gE : ℝ) + 1) * (Q : ℝ) =
        C * (Q : ℝ) := by dsimp only [C]; push_cast; ring
    have h4 : C * (Q : ℝ) ≤ (Hc : ℝ) * (C * (Q : ℝ)) :=
      le_mul_of_one_le_left (by positivity) hHc_ge1_r
    linarith
  exact le_of_mul_le_mul_left (by nlinarith) hHc_pos_r

/-- Constructs the finset `U` of degree-1 places of `M_r / K_r` unramified in `E_r` with
`Q² + 1 ≤ U.card + ∑_{P₀ ∈ B₀} deg(P₀)`. -/
private lemma exists_unramified_degree_one_finset {Fq K₀ K_r M₀ E₀ M_r E_r : Type*}
    [Field Fq] [Finite Fq] [Field K₀] [Finite K₀] [Field K_r] [Finite K_r]
    [Field M₀] [Field E₀] [Field M_r] [Field E_r]
    [Algebra Fq K_r] [Algebra K₀ K_r]
    [Algebra Fq M₀] [Algebra Fq E₀] [Algebra K₀ E₀]
    [Algebra M₀ E₀] [IsScalarTower Fq M₀ E₀] [Algebra Fq M_r] [Algebra Fq E_r]
    [Algebra K_r M_r] [Algebra K_r E_r] [IsScalarTower Fq K_r M_r] [IsScalarTower Fq K_r E_r]
    [Algebra M₀ M_r] [Algebra M₀ E_r] [Algebra E₀ E_r] [Algebra M_r E_r]
    [Algebra K₀ E_r] [IsScalarTower K₀ K_r E_r] [IsScalarTower K₀ E₀ E_r]
    [IsScalarTower Fq M₀ M_r] [IsScalarTower Fq E₀ E_r] [IsScalarTower Fq M₀ E_r]
    [IsScalarTower M₀ M_r E_r] [IsScalarTower M₀ E₀ E_r]
    [IsScalarTower K_r M_r E_r] [FiniteDimensional M₀ E₀] [FiniteDimensional M_r E_r]
    (hM₀_fn : IsFunctionField Fq M₀) (hM₀_ex : IsIntegrallyClosedIn Fq M₀)
    (hM₀_genus : genus Fq M₀ = 0) (hMr_top : constantCompositum M₀ K_r M_r = ⊤)
    (hEr_top : constantCompositum E₀ K_r E_r = ⊤)
    {Q m : ℕ} (hKr_card : Nat.card K_r = Q ^ 2) (hKr_rank : Module.finrank Fq K_r = m)
    {B₀ : Set (Place Fq M₀)} (hB₀_fin : B₀.Finite)
    (hB₀_cov : ∀ Q₀ : Place Fq E₀,
      Place.ramificationIdx M₀ Q₀ ≠ 1 → Q₀.restrict Fq M₀ ∈ B₀) :
    ∃ U : Finset (Place K_r M_r),
      (∀ P ∈ U, P.degree = 1 ∧ P.IsUnramified (k' := K_r) (F' := E_r)) ∧
      Q ^ 2 + 1 ≤ U.card + ∑ P₀ ∈ hB₀_fin.toFinset, P₀.degree := by
  classical
  have _ : FiniteDimensional Fq K_r := Module.Finite.of_finite
  have _ : FiniteDimensional K₀ K_r := Module.Finite.of_finite
  have _ : Algebra.IsSeparable Fq K_r := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have _ : Algebra.IsSeparable K₀ K_r := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have _ : FiniteDimensional M₀ M_r :=
    finiteDimensional_of_constantCompositum_eq_top (k := Fq) hMr_top
  have _ : FiniteDimensional E₀ E_r :=
    finiteDimensional_of_constantCompositum_eq_top (k := K₀) hEr_top
  have _ : FiniteDimensional M₀ E_r := Module.Finite.trans M_r E_r
  have hMr_fn : IsFunctionField K_r M_r := hM₀_fn.of_constantCompositum_eq_top hMr_top
  have hMr_ex : IsIntegrallyClosedIn K_r M_r :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := Fq) hM₀_ex hMr_top
  have hMr_genus : genus K_r M_r = 0 := by
    rw [genus_eq_genus_of_constantCompositum_eq_top hM₀_fn hM₀_ex hMr_top, hM₀_genus]
  let S1 : Set (Place K_r M_r) := {P : Place K_r M_r | P.degree = 1}
  have hS1_fin : S1.Finite := (Place.finite_setOf_degree_le hMr_fn 1).subset fun _ h ↦ h.le
  have hS1_card : S1.ncard = Q ^ 2 + 1 := by
    rw [ncard_degree_one_of_genus_zero hMr_fn hMr_ex hMr_genus, hKr_card]
  let U : Finset (Place K_r M_r) := hS1_fin.toFinset.filter fun P ↦ P.restrict Fq M₀ ∉ B₀
  refine ⟨U, fun P hP ↦ ?_, ?_⟩
  · have hP_deg : P.degree = 1 := hS1_fin.mem_toFinset.mp (Finset.mem_filter.mp hP).1
    have hP_notB : P.restrict Fq M₀ ∉ B₀ := (Finset.mem_filter.mp hP).2
    refine ⟨hP_deg, (Place.isUnramified_iff P).mpr ?_⟩
    have hEr_fn : IsFunctionField K_r E_r := hMr_fn.finite_extension
    refine ⟨Place.restrict_surjective_of_finiteDimensional (k := K_r) (k' := K_r)
      hMr_fn hEr_fn P, fun Q_r hQr ↦ ⟨?_, ?_⟩⟩
    · have h1 := Place.ramificationIdx_restrict_mul (k₁ := K_r) (F₀ := M₀) (F₁ := M_r) Q_r
      have h2 := Place.ramificationIdx_restrict_mul (k₁ := Fq) (F₀ := M₀) (F₁ := E₀) Q_r
      have he_Mr : Place.ramificationIdx M₀ P = 1 :=
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := Fq) (k' := K_r) hMr_top P
      have he_Er : Place.ramificationIdx E₀ Q_r = 1 :=
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top
          (k := K₀) (k' := K_r) hEr_top Q_r
      have hres_eq : (Q_r.restrict Fq E₀).restrict Fq M₀ = P.restrict Fq M₀ := by
        rw [Place.restrict_restrict, ← hQr, Place.restrict_restrict]
      have he_E₀ : Place.ramificationIdx M₀ (Q_r.restrict Fq E₀) = 1 := by
        by_contra hne; exact hP_notB (hres_eq ▸ hB₀_cov (Q_r.restrict Fq E₀) hne)
      rw [hQr, he_Mr, mul_one] at h1; rw [he_Er, one_mul, he_E₀] at h2
      exact h1.symm.trans h2
    · have _ : FiniteDimensional K_r (Q_r.restrict K_r M_r).ResidueField :=
        hQr ▸ P.finiteDimensional_residueField hMr_fn
      have _ : Finite (Q_r.restrict K_r M_r).ResidueField := Module.finite_of_finite K_r
      have _ : FiniteDimensional K_r Q_r.ResidueField := Q_r.finiteDimensional_residueField hEr_fn
      exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  · have hbad_le :
        (hS1_fin.toFinset.filter fun P ↦ P.restrict Fq M₀ ∈ B₀).card ≤
          ∑ P₀ ∈ hB₀_fin.toFinset, P₀.degree := by
      have hfib_le (P₀ : Place Fq M₀) :
          (hS1_fin.toFinset.filter fun P ↦ P.restrict Fq M₀ = P₀).card ≤ P₀.degree := by
        have hsub_fib : ({P : Place K_r M_r | P.restrict Fq M₀ = P₀}).Finite :=
          Place.finite_setOf_restrict_eq (k' := K_r) (F' := M_r) Fq M₀ P₀
        calc (hS1_fin.toFinset.filter fun P ↦ P.restrict Fq M₀ = P₀).card
            ≤ ({P : Place K_r M_r | P.restrict Fq M₀ = P₀}).ncard := by
              rw [Set.ncard_eq_toFinset_card _ hsub_fib]
              exact Finset.card_le_card fun P hP ↦
                hsub_fib.mem_toFinset.mpr (Finset.mem_filter.mp hP).2
          _ = Nat.gcd m P₀.degree := by
              have h := ncard_fiber_constantCompositum (Fq := Fq) (F := M₀) (k' := K_r)
                (F' := M_r) hM₀_fn hM₀_ex hMr_top P₀
              rwa [hKr_rank] at h
          _ ≤ P₀.degree := Nat.gcd_le_right m (P₀.one_le_degree_of_isFunctionField hM₀_fn)
      calc (hS1_fin.toFinset.filter fun P ↦ P.restrict Fq M₀ ∈ B₀).card
          = ∑ P₀ ∈ hB₀_fin.toFinset,
              ((hS1_fin.toFinset.filter fun P ↦ P.restrict Fq M₀ ∈ B₀).filter
                fun P ↦ P.restrict Fq M₀ = P₀).card := by
            rw [← Finset.card_eq_sum_card_fiberwise
              (f := fun P : Place K_r M_r ↦ P.restrict Fq M₀) (t := hB₀_fin.toFinset)]
            intro P hP
            exact Finset.mem_coe.mpr (hB₀_fin.mem_toFinset.mpr (Finset.mem_filter.mp hP).2)
        _ ≤ ∑ P₀ ∈ hB₀_fin.toFinset, P₀.degree := Finset.sum_le_sum fun P₀ _ ↦
            (Finset.card_le_card fun P hP ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1,
                (Finset.mem_filter.mp hP).2⟩).trans (hfib_le P₀)
    have hsplit := Finset.card_filter_add_card_filter_not (s := hS1_fin.toFinset)
      (fun P : Place K_r M_r ↦ P.restrict Fq M₀ ∈ B₀)
    have hS1_fin_card : hS1_fin.toFinset.card = Q ^ 2 + 1 := by
      rw [← Set.ncard_eq_toFinset_card S1 hS1_fin, hS1_card]
    change (hS1_fin.toFinset.filter fun P ↦ P.restrict Fq M₀ ∈ B₀).card + U.card =
      hS1_fin.toFinset.card at hsplit
    omega

/-- Fixed-`r` step of the Stepanov–Bombieri asymptotic lower bound. -/
private lemma eventually_weightedPlaceCount_ge_step
    {Fq M₀ F E₀ K₀ Ω : Type*} [Field Fq] [Finite Fq] [Field M₀] [Field F] [Field E₀]
    [Field K₀] [Finite K₀] [Field Ω] [Algebra Fq M₀] [Algebra Fq F] [Algebra Fq E₀]
    [Algebra Fq K₀] [Algebra Fq Ω] [Algebra M₀ F] [Algebra M₀ E₀] [Algebra F E₀]
    [Algebra K₀ E₀] [Algebra M₀ Ω] [Algebra F Ω] [Algebra E₀ Ω]
    [IsScalarTower Fq M₀ E₀] [IsScalarTower Fq K₀ E₀] [IsScalarTower Fq M₀ Ω]
    [IsScalarTower Fq F Ω] [IsScalarTower Fq E₀ Ω] [IsScalarTower M₀ F Ω]
    [IsScalarTower M₀ E₀ Ω] [IsScalarTower F E₀ Ω]
    [FiniteDimensional M₀ E₀] [IsGalois M₀ E₀] [IsAlgClosed Ω]
    (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    (hM₀_fn : IsFunctionField Fq M₀) (hM₀_ex : IsIntegrallyClosedIn Fq M₀)
    (hM₀_genus : genus Fq M₀ = 0)
    (hE₀_fn_K₀ : IsFunctionField K₀ E₀) (hE₀_ex_K₀ : IsIntegrallyClosedIn K₀ E₀)
    {B₀ : Set (Place Fq M₀)} (hB₀_fin : B₀.Finite)
    (hB₀_cov : ∀ Q₀ : Place Fq E₀,
      Place.ramificationIdx M₀ Q₀ ≠ 1 → Q₀.restrict Fq M₀ ∈ B₀)
    {r : ℕ} (hr : (genus K₀ E₀ + 1) ^ 2 + 1 ≤ r) :
    ((Nat.card Fq : ℝ) ^ (Module.finrank Fq K₀ * r)) ^ 2 -
        (Module.finrank M₀ E₀ : ℝ) *
          ((∑ P₀ ∈ hB₀_fin.toFinset, P₀.degree + (2 * genus K₀ E₀ + 1) : ℕ) : ℝ) *
          (Nat.card Fq : ℝ) ^ (Module.finrank Fq K₀ * r) ≤
      (weightedPlaceCount Fq F (2 * Module.finrank Fq K₀ * r) : ℝ) := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  have _ : FiniteDimensional Fq K₀ := Module.Finite.of_finite
  set d₀ : ℕ := Module.finrank Fq K₀
  have hd₀_pos : 1 ≤ d₀ := Module.finrank_pos
  have hr_pos : 1 ≤ r := by omega
  let m : ℕ := 2 * d₀ * r
  have hm_pos : 1 ≤ m := by dsimp only [m]; nlinarith
  let Q : ℕ := Nat.card Fq ^ (d₀ * r)
  have hQ_sq : Q ^ 2 = Nat.card Fq ^ m := by
    dsimp only [Q, m]; rw [← pow_mul, show d₀ * r * 2 = 2 * d₀ * r by ring]
  have hQ_gt : (genus K₀ E₀ + 1) ^ 2 < Q := by
    have h2 : r < Q := calc r ≤ d₀ * r := Nat.le_mul_of_pos_left r hd₀_pos
      _ < 2 ^ (d₀ * r) := Nat.lt_two_pow_self
      _ ≤ Nat.card Fq ^ (d₀ * r) := Nat.pow_le_pow_left Finite.one_lt_card _
    omega
  let K_r : IntermediateField Fq Ω := finiteConstSubfield Fq Ω m
  have _ : Finite K_r := finite_finiteConstSubfield Fq Ω hm_pos
  have _ : FiniteDimensional Fq K_r := finiteDimensional_finiteConstSubfield Fq Ω hm_pos
  have _ : Algebra.IsSeparable Fq K_r := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hKr_card : Nat.card K_r = Q ^ 2 := by
    rw [natCard_finiteConstSubfield Fq Ω hm_pos, hQ_sq]
  have hKr_rank : Module.finrank Fq K_r = m := finrank_finiteConstSubfield Fq Ω hm_pos
  let M_r : IntermediateField M₀ Ω := constantCompositum M₀ K_r Ω
  let _ : Algebra K_r M_r := constantCompositumAlgebra M₀ K_r Ω
  have _ : IsScalarTower K_r M_r Ω := isScalarTower_constantCompositum M₀ K_r Ω
  have _ : IsScalarTower Fq K_r M_r := isScalarTower_base_constantCompositum Fq M₀ K_r Ω
  have hMr_top : constantCompositum M₀ K_r M_r = ⊤ :=
    (constantCompositum_eq_top_iff M₀ K_r Ω M_r).mpr rfl
  have hMr_fn : IsFunctionField K_r M_r := hM₀_fn.of_constantCompositum_eq_top hMr_top
  let F_r : IntermediateField F Ω := constantCompositum F K_r Ω
  let _ : Algebra K_r F_r := constantCompositumAlgebra F K_r Ω
  have _ : IsScalarTower K_r F_r Ω := isScalarTower_constantCompositum F K_r Ω
  have _ : IsScalarTower Fq K_r F_r := isScalarTower_base_constantCompositum Fq F K_r Ω
  have hFr_top : constantCompositum F K_r F_r = ⊤ :=
    (constantCompositum_eq_top_iff F K_r Ω F_r).mpr rfl
  have hFr_count : ({P : Place K_r F_r | P.degree = 1}).ncard = weightedPlaceCount Fq F m := by
    have h := ncard_degree_one_constantCompositum (Fq := Fq) (F := F) (k' := K_r) (F' := F_r)
      hF hex hFr_top
    rwa [hKr_rank] at h
  let E_r : IntermediateField E₀ Ω := constantCompositum E₀ K_r Ω
  let _ : Algebra K_r E_r := constantCompositumAlgebra E₀ K_r Ω
  have _ : IsScalarTower K_r E_r Ω := isScalarTower_constantCompositum E₀ K_r Ω
  have _ : IsScalarTower Fq K_r E_r := isScalarTower_base_constantCompositum Fq E₀ K_r Ω
  have hEr_top : constantCompositum E₀ K_r E_r = ⊤ :=
    (constantCompositum_eq_top_iff E₀ K_r Ω E_r).mpr rfl
  have hK₀_mem : ∀ c : K₀, algebraMap E₀ Ω (algebraMap K₀ E₀ c) ∈ K_r := fun c ↦ by
    have hpow : (algebraMap E₀ Ω (algebraMap K₀ E₀ c)) ^ (Nat.card Fq ^ d₀) =
        algebraMap E₀ Ω (algebraMap K₀ E₀ c) := by
      let _ : Fintype K₀ := Fintype.ofFinite K₀
      have hcardK₀ : Fintype.card K₀ = Nat.card Fq ^ d₀ := by
        rw [Module.card_eq_pow_finrank (K := Fq) (V := K₀), Nat.card_eq_fintype_card]
      have hc := FiniteField.pow_card c; rw [hcardK₀] at hc; rw [← map_pow, ← map_pow, hc]
    exact finiteConstSubfield_le_of_dvd Fq Ω ⟨2 * r, by dsimp only [m]; ring⟩
      ((mem_finiteConstSubfield_iff Fq).mpr hpow)
  let iK₀ : K₀ →+* K_r :=
    { toFun := fun c ↦ ⟨algebraMap E₀ Ω (algebraMap K₀ E₀ c), hK₀_mem c⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  let _ : Algebra K₀ K_r := iK₀.toAlgebra
  have _ : IsScalarTower Fq K₀ K_r := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap Fq Ω c = algebraMap E₀ Ω (algebraMap K₀ E₀ (algebraMap Fq K₀ c))
    rw [← IsScalarTower.algebraMap_apply Fq K₀ E₀,
      ← IsScalarTower.algebraMap_apply Fq E₀ Ω]
  have _ : FiniteDimensional K₀ K_r := FiniteDimensional.right Fq K₀ K_r
  have _ : Algebra.IsSeparable K₀ K_r := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let _ : Algebra K₀ E_r := ((algebraMap K_r E_r).comp (algebraMap K₀ K_r)).toAlgebra
  have _ : IsScalarTower K₀ K_r E_r := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K₀ E₀ E_r := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have hEr_ex : IsIntegrallyClosedIn K_r E_r :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := K₀) hE₀_ex_K₀ hEr_top
  have hEr_genus : genus K_r E_r = genus K₀ E₀ :=
    genus_eq_genus_of_constantCompositum_eq_top hE₀_fn_K₀ hE₀_ex_K₀ hEr_top
  have hMr_sub_Er : (M_r : Set Ω) ⊆ (E_r : Set Ω) :=
    constantCompositum_subset (A := M₀) (B := E₀) (K' := K_r) (Ω := Ω)
  have hFr_sub_Er : (F_r : Set Ω) ⊆ (E_r : Set Ω) :=
    constantCompositum_subset (A := F) (B := E₀) (K' := K_r) (Ω := Ω)
  have hMr_sub_Fr : (M_r : Set Ω) ⊆ (F_r : Set Ω) :=
    constantCompositum_subset (A := M₀) (B := F) (K' := K_r) (Ω := Ω)
  let iME : M_r →+* E_r :=
    { toFun := fun z ↦ ⟨z.val, hMr_sub_Er z.property⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let _ : Algebra M_r E_r := iME.toAlgebra
  have _ : IsScalarTower K_r M_r E_r := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower M₀ M_r E_r := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have _ : IsScalarTower Fq M₀ E_r := IsScalarTower.of_algebraMap_eq fun c ↦
    (algebraMap E_r Ω).injective <| by
      rw [← IsScalarTower.algebraMap_apply Fq E_r Ω]
      rw [← IsScalarTower.algebraMap_apply M₀ E_r Ω,
        ← IsScalarTower.algebraMap_apply Fq M₀ Ω]
  have _ : IsScalarTower Fq M_r E_r := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply Fq K_r M_r, ← IsScalarTower.algebraMap_apply K_r M_r E_r,
      ← IsScalarTower.algebraMap_apply Fq K_r E_r]
  obtain ⟨hEr_fd_Mr, hEr_gal_Mr, hEr_rank_le⟩ :=
    isGalois_and_finrank_le_constantCompositum (K' := K_r) (M₀ := M₀) (E₀ := E₀)
      (M' := M_r) (E' := E_r) hEr_top
  let F' : IntermediateField M_r E_r :=
    { carrier := {z : E_r | z.val ∈ F_r}
      add_mem' := fun ha hb ↦ add_mem ha hb, mul_mem' := fun ha hb ↦ mul_mem ha hb
      zero_mem' := zero_mem F_r, one_mem' := one_mem F_r
      inv_mem' := fun _ ha ↦ inv_mem ha, algebraMap_mem' := fun z ↦ hMr_sub_Fr z.property }
  let eF' : F_r ≃ₐ[K_r] F' :=
    AlgEquiv.ofCommutes
      { toFun := fun z ↦ ⟨⟨z.val, hFr_sub_Er z.property⟩, z.property⟩
        invFun := fun z ↦ ⟨z.val.val, z.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      fun _ ↦ rfl
  have hF'_count : ({R : Place K_r F' | R.degree = 1}).ncard = weightedPlaceCount Fq F m := by
    rw [← hFr_count]
    have hbij : Set.BijOn (Place.mapEquiv eF') {P : Place K_r F_r | P.degree = 1}
        {R : Place K_r F' | R.degree = 1} :=
      ⟨fun P hP ↦ by simpa [Place.mapEquiv_apply, Place.degree_map] using hP,
        fun _ _ _ _ h ↦ (Place.mapEquiv eF').injective h,
        fun R hR ↦ ⟨(Place.mapEquiv eF').symm R, by
          simpa [Place.mapEquiv_symm_apply, Place.degree_map] using hR,
          (Place.mapEquiv eF').apply_symm_apply R⟩⟩
    exact hbij.ncard_eq.symm
  obtain ⟨U, hU_unram, hU_card⟩ := exists_unramified_degree_one_finset (Fq := Fq) (K₀ := K₀)
    (K_r := K_r) (M₀ := M₀) (E₀ := E₀) (M_r := M_r) (E_r := E_r)
    hM₀_fn hM₀_ex hM₀_genus hMr_top hEr_top hKr_card hKr_rank hB₀_fin hB₀_cov
  have hstep := stepanov_lower_bound_step hMr_fn hEr_ex F' hKr_card
    (hEr_genus.symm ▸ hQ_gt) U hU_unram
  rw [hF'_count, hEr_genus] at hstep
  have hHc_le_Gc : Nat.card F'.fixingSubgroup ≤ Nat.card (E_r ≃ₐ[M_r] E_r) := by
    let _ : Fintype (E_r ≃ₐ[M_r] E_r) := Fintype.ofFinite _
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hGc_le_N : Nat.card (E_r ≃ₐ[M_r] E_r) ≤ Module.finrank M₀ E₀ := by
    rw [IsGalois.card_aut_eq_finrank M_r E_r]; exact hEr_rank_le
  have hQ_cast : (Q : ℝ) = (Nat.card Fq : ℝ) ^ (d₀ * r) := by dsimp only [Q]; push_cast; rfl
  rw [← hQ_cast]
  exact real_lower_bound_of_stepanov Nat.card_pos hHc_le_Gc hGc_le_N (by omega) hU_card hstep

/-- **Stepanov–Bombieri asymptotic lower bound**: for every geometric algebraic function field
`F / Fq`, there exist `d₀ ≥ 1`, `C ≥ 0`, and `r₀` such that for all `r ≥ r₀`,
`N_{2 d₀ r}(F / Fq) ≥ |Fq|^{2 d₀ r} - C |Fq|^{d₀ r}`. -/
private lemma eventually_weightedPlaceCount_ge {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F) :
    ∃ (d₀ : ℕ) (C : ℝ) (r₀ : ℕ), 1 ≤ d₀ ∧ 0 ≤ C ∧
      ∀ r : ℕ, r₀ ≤ r →
        ((Nat.card Fq : ℝ) ^ (d₀ * r)) ^ 2 - C * (Nat.card Fq : ℝ) ^ (d₀ * r) ≤
          (weightedPlaceCount Fq F (2 * d₀ * r) : ℝ) := by
  classical
  obtain ⟨x, hx, hsep_F⟩ :=
    IsFunctionField.exists_transcendental_and_isSeparable_adjoin_of_perfectField hF
  let M₀ : IntermediateField Fq F := Fq⟮x⟯
  have hM₀_fn : IsFunctionField Fq M₀ := hx.isFunctionField_adjoin
  have hM₀_genus : genus Fq M₀ = 0 := genus_adjoin_simple_eq_zero
  have hM₀_ex : IsIntegrallyClosedIn Fq M₀ := by
    let eRat : RatFunc Fq ≃ₐ[Fq] M₀ := RatFunc.algEquivOfTranscendental x hx
    refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun y hy ↦ ?_
    obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
      (isIntegrallyClosedIn_ratFunc (k := Fq)) (eRat.symm y) (hy.algHom eRat.symm.toAlgHom)
    exact ⟨c, by rw [← eRat.commutes c, hc, eRat.apply_symm_apply]⟩
  have _ : FiniteDimensional M₀ F := hF.finiteDimensional_adjoin hx
  let Ω := AlgebraicClosure F
  have _ : Normal M₀ Ω :=
    { toIsAlgebraic := Algebra.IsAlgebraic.trans M₀ F Ω
      splits' := fun _ ↦ IsAlgClosed.splits _ }
  let E₀ : IntermediateField M₀ Ω := IntermediateField.normalClosure M₀ F Ω
  have _ : FiniteDimensional M₀ E₀ := normalClosure.is_finiteDimensional M₀ F Ω
  have _ : IsGalois M₀ E₀ := IsGalois.normalClosure_of_isSeparable M₀ F Ω
  have _ : IsScalarTower Fq F E₀ := IsScalarTower.of_algebraMap_eq fun c ↦
    (algebraMap E₀ Ω).injective <| by
      rw [← IsScalarTower.algebraMap_apply Fq E₀ Ω,
        ← IsScalarTower.algebraMap_apply F E₀ Ω, ← IsScalarTower.algebraMap_apply Fq F Ω]
  have hE₀_fn : IsFunctionField Fq E₀ := hM₀_fn.finite_extension
  let K₀ : IntermediateField Fq E₀ := algebraicClosure Fq E₀
  have _ : FiniteDimensional Fq K₀ := hE₀_fn.finiteDimensional_algebraicClosure
  have _ : Finite K₀ := Module.finite_of_finite Fq
  have hE₀_fn_K₀ : IsFunctionField K₀ E₀ := IsFunctionField.algebraicClosure hE₀_fn
  let B₀ : Set (Place Fq M₀) :=
    {P₀ : Place Fq M₀ | ∃ Q₀ : Place Fq E₀,
      Q₀.restrict Fq M₀ = P₀ ∧ Place.ramificationIdx M₀ Q₀ ≠ 1}
  have hB₀_fin : B₀.Finite :=
    ((Place.finite_setOf_ramificationIdx_ne_one (k' := Fq) (F' := E₀) Fq M₀ hM₀_fn).image
      (fun Q₀ : Place Fq E₀ ↦ Q₀.restrict Fq M₀)).subset
      fun P₀ ⟨Q₀, h1, h2⟩ ↦ ⟨Q₀, h2, h1⟩
  refine ⟨Module.finrank Fq K₀,
    (Module.finrank M₀ E₀ : ℝ) *
      ((∑ P₀ ∈ hB₀_fin.toFinset, P₀.degree + (2 * genus K₀ E₀ + 1) : ℕ) : ℝ),
    (genus K₀ E₀ + 1) ^ 2 + 1, Module.finrank_pos, by positivity, fun r hr ↦ ?_⟩
  exact eventually_weightedPlaceCount_ge_step (Fq := Fq) (M₀ := M₀) (F := F) (E₀ := E₀)
    (K₀ := K₀) (Ω := Ω) hF hex hM₀_fn hM₀_ex hM₀_genus hE₀_fn_K₀ inferInstance
    hB₀_fin (fun Q₀ hne ↦ ⟨Q₀, rfl, hne⟩) hr

/-- **Riemann Hypothesis for curves over finite fields (Hasse–Weil theorem)**: every reciprocal
root `ω ∈ ℂ` of the `L`-polynomial `zetaRecipPoly Fq F` of a geometric algebraic function field
`F / Fq` has absolute value `‖ω‖ = √|Fq|`. -/
theorem norm_root_zetaRecipPoly_eq_sqrt {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    {ω : ℂ} (hω : ω ∈ (zetaRecipPoly Fq F).roots) :
    ‖ω‖ = Real.sqrt (Nat.card Fq) := by
  obtain ⟨d₀, C, r₀, hd₀_pos, hC0, hlow⟩ := eventually_weightedPlaceCount_ge hF hex
  let q : ℝ := (Nat.card Fq : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (Finite.one_lt_card (α := Fq)).le
  let B : ℝ := q ^ d₀
  have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ hq1
  let T : Multiset ℂ := (zetaRecipPoly Fq F).roots.map (· ^ (2 * d₀))
  have hT_pow (r : ℕ) : (T.map (· ^ r)).sum =
      ((zetaRecipPoly Fq F).roots.map (· ^ (2 * d₀ * r))).sum := by
    simp only [T, Multiset.map_map, Function.comp_def, ← pow_mul]
  have hT_eq (r : ℕ) (hr : 1 ≤ r) :
      (T.map (· ^ r)).sum =
        ((Nat.card Fq ^ (2 * d₀ * r) : ℕ) : ℂ) + 1 -
          (weightedPlaceCount Fq F (2 * d₀ * r) : ℂ) := by
    have h := weightedPlaceCount_eq_sub_sum_roots hF hex (r := 2 * d₀ * r) (by nlinarith)
    rw [hT_pow r, h]; push_cast; ring
  have hreal : ∀ r : ℕ, 1 ≤ r → ((T.map (· ^ r)).sum).im = 0 := fun r hr ↦ by
    rw [hT_eq r hr]
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.natCast_im,
      sub_self, add_zero]
  have hre :
      ∃ r₁ : ℕ, ∀ r : ℕ, r₁ ≤ r → ((T.map (· ^ r)).sum).re ≤ 1 + C * B ^ r := by
    refine ⟨max r₀ 1, fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_right r₀ 1).trans hr
    have hrr₀ : r₀ ≤ r := (le_max_left r₀ 1).trans hr
    rw [hT_eq r hr1]
    have hre_calc :
        (((Nat.card Fq ^ (2 * d₀ * r) : ℕ) : ℂ) + 1 -
            (weightedPlaceCount Fq F (2 * d₀ * r) : ℂ)).re =
          (q ^ (d₀ * r)) ^ 2 + 1 - (weightedPlaceCount Fq F (2 * d₀ * r) : ℝ) := by
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.natCast_re, q]
      rw [Nat.cast_pow, ← pow_mul, show d₀ * r * 2 = 2 * d₀ * r by ring]
    have hBr : B ^ r = q ^ (d₀ * r) := by dsimp only [B]; rw [← pow_mul]
    rw [hre_calc, hBr]; linarith [hlow r hrr₀]
  have hbound : ∀ z ∈ (zetaRecipPoly Fq F).roots, ‖z‖ ≤ Real.sqrt q := fun z hz ↦ by
    have hle : ‖z ^ (2 * d₀)‖ ≤ B :=
      pringsheim_root_bound T hB1 hC0 hreal hre (z ^ (2 * d₀))
        (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)
    rw [norm_pow] at hle
    have hB_eq : B = (Real.sqrt q) ^ (2 * d₀) := by
      dsimp only [B]; rw [pow_mul, Real.sq_sqrt (by positivity)]
    rw [hB_eq] at hle
    exact le_of_pow_le_pow_left₀ (by positivity) (Real.sqrt_nonneg q) hle
  have hle_ω : ‖ω‖ ≤ Real.sqrt q := hbound ω hω
  obtain ⟨hω_ne, hdual⟩ := zetaRecipPoly_root_ne_zero_and_dual hF hex hω
  have hle_dual : ‖(Nat.card Fq : ℂ) / ω‖ ≤ Real.sqrt q := hbound _ hdual
  rw [norm_div, Complex.norm_natCast] at hle_dual
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω_ne
  have hq_eq_sq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt (by positivity)).symm
  have hge_ω : Real.sqrt q ≤ ‖ω‖ := by
    have hmul : Real.sqrt q * Real.sqrt q ≤ Real.sqrt q * ‖ω‖ := by
      rw [← hq_eq_sq]
      exact (div_le_iff₀ hω_pos).mp hle_dual
    exact le_of_mul_le_mul_left hmul (Real.sqrt_pos.mpr (by linarith))
  exact le_antisymm hle_ω hge_ω

/-- **Hasse–Weil bound for weighted place counts** `N_r(F / Fq)`: for every geometric algebraic
function field `F / Fq` and `r ≥ 1`,
`|N_r(F / Fq) - (|Fq|^r + 1)| ≤ 2 g(F / Fq) |Fq|^{r / 2}`. -/
theorem abs_weightedPlaceCount_sub_le {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F)
    {r : ℕ} (hr : 1 ≤ r) :
    |(weightedPlaceCount Fq F r : ℝ) - ((Nat.card Fq : ℝ) ^ r + 1)| ≤
      2 * (genus Fq F : ℝ) * (Nat.card Fq : ℝ) ^ ((r : ℝ) / 2) := by
  have h := weightedPlaceCount_eq_sub_sum_roots hF hex hr
  have ⟨_, _, hcard⟩ := zetaRecipPoly_monic_and_degree hF hex
  have hdiff : ((((weightedPlaceCount Fq F r : ℝ) - ((Nat.card Fq : ℝ) ^ r + 1)) : ℝ) : ℂ) =
      -(((zetaRecipPoly Fq F).roots.map (· ^ r)).sum) := by
    push_cast; linear_combination h
  have habs : |(weightedPlaceCount Fq F r : ℝ) - ((Nat.card Fq : ℝ) ^ r + 1)| =
      ‖((zetaRecipPoly Fq F).roots.map (· ^ r)).sum‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_neg]
  rw [habs]
  have htri : ‖((zetaRecipPoly Fq F).roots.map (· ^ r)).sum‖ ≤
      (((zetaRecipPoly Fq F).roots.map (· ^ r)).map norm).sum :=
    norm_multiset_sum_le _
  have hterm : (((zetaRecipPoly Fq F).roots.map (· ^ r)).map norm) =
      Multiset.replicate (2 * genus Fq F) ((Nat.card Fq : ℝ) ^ ((r : ℝ) / 2)) := by
    have hpow_eq : (Real.sqrt (Nat.card Fq)) ^ r = (Nat.card Fq : ℝ) ^ ((r : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      ring_nf
    refine Multiset.eq_replicate.mpr ⟨by simp [hcard], fun x hx ↦ ?_⟩
    rw [Multiset.map_map] at hx
    obtain ⟨ω, hω, rfl⟩ := Multiset.mem_map.mp hx
    simp only [Function.comp_def, norm_pow, norm_root_zetaRecipPoly_eq_sqrt hF hex hω, hpow_eq]
  refine htri.trans ?_
  rw [hterm, Multiset.sum_replicate, nsmul_eq_mul]
  push_cast; ring_nf; rfl

/-- **Hasse–Weil bound for degree-1 places**: for every geometric algebraic function field
`F / Fq`, `|N_1(F / Fq) - (|Fq| + 1)| ≤ 2 g(F / Fq) √|Fq|`. -/
theorem abs_ncard_degree_one_sub_le {Fq F : Type*} [Field Fq] [Finite Fq] [Field F]
    [Algebra Fq F] (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F) :
    |(({P : Place Fq F | P.degree = 1}).ncard : ℝ) - ((Nat.card Fq : ℝ) + 1)| ≤
      2 * (genus Fq F : ℝ) * Real.sqrt (Nat.card Fq) := by
  have h := abs_weightedPlaceCount_sub_le hF hex (r := 1) le_rfl
  rw [weightedPlaceCount_one, pow_one, Nat.cast_one] at h
  rwa [Real.sqrt_eq_rpow]

end HasseWeil

end TauCeti.FunctionField
