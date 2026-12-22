module

public import PaperLib.Dynamics.ReactionNetwork.Kinetics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Log-Parametrization, Multistationarity, and Independent Decompositions

Reusable algebraic and log-parametrization theory for chemical reaction networks
(`Dynamics.ReactionNetwork`):

1. **Multistationarity, co-conservativity, openness, and Euclidean orthogonal complements**:
   `ReactionNetwork.IsMultistationary`, `ReactionNetwork.IsMonostationary`,
   `ReactionNetwork.IsCoConservative`, `ReactionNetwork.IsOpenNetwork`,
   `Dynamics.speciesHyperplane`, `Dynamics.stdOrtho`, `Dynamics.piDualEquiv`,
   `Dynamics.finrank_add_finrank_stdOrtho`, and `Dynamics.stdOrtho_stdOrtho`.
2. **PLP/CLP log-parametrization and the Müller–Regensburger theorem**:
   `ReactionNetwork.IsPLP`, `ReactionNetwork.IsCLP`,
   `ReactionNetwork.IsAbsolutelyComplexBalanced`,
   `ReactionNetwork.hasACR_iff_stdOrtho_le_speciesHyperplane_of_isPLP`,
   `ReactionNetwork.numACRSpecies_le_finrank_of_isPLP`,
   `ReactionNetwork.isCLP_of_isWeaklyReversible_plRdk`, and
   `ReactionNetwork.isPLP_of_isWeaklyReversible_deficiencyZero_plRdk`.
3. **Independent reaction decompositions and subnetwork ACR**:
   `ReactionNetwork.ReactionDecomposition`, `ReactionDecomposition.IsIndependent`,
   `ReactionNetwork.posEquilibria_eq_iInter_of_isIndependent`,
   `ReactionNetwork.mem_activeSpeciesSet_of_hasACR_embeddedSubnetwork`, and
   `ReactionNetwork.hasACR_embeddedSubnetwork_iff_nonEmbedded`.

## Main declarations

- `Dynamics.ReactionNetwork.IsMultistationary`, `Dynamics.ReactionNetwork.IsMonostationary`,
  `Dynamics.ReactionNetwork.IsCoConservative`, `Dynamics.ReactionNetwork.IsOpenNetwork`
- `Dynamics.speciesHyperplane`, `Dynamics.stdOrtho`, `Dynamics.piDualEquiv`,
  `Dynamics.finrank_add_finrank_stdOrtho`, `Dynamics.stdOrtho_stdOrtho`
- `Dynamics.ReactionNetwork.IsPLP`, `Dynamics.ReactionNetwork.IsCLP`,
  `Dynamics.ReactionNetwork.IsAbsolutelyComplexBalanced`,
  `Dynamics.ReactionNetwork.nonempty_of_isPLP`,
  `Dynamics.ReactionNetwork.nonempty_of_isCLP`,
  `Dynamics.ReactionNetwork.hasACR_iff_stdOrtho_le_speciesHyperplane_of_isPLP`,
  `Dynamics.ReactionNetwork.numACRSpecies_le_finrank_of_isPLP`
- `Dynamics.ReactionNetwork.isCLP_of_isWeaklyReversible_plRdk`,
  `Dynamics.ReactionNetwork.isPLP_of_isWeaklyReversible_deficiencyZero_plRdk`
- `Dynamics.ReactionNetwork.ReactionDecomposition`,
  `Dynamics.ReactionNetwork.ReactionDecomposition.IsIndependent`,
  `Dynamics.ReactionNetwork.posEquilibria_eq_iInter_of_isIndependent`,
  `Dynamics.ReactionNetwork.mem_activeSpeciesSet_of_hasACR_embeddedSubnetwork`,
  `Dynamics.ReactionNetwork.hasACR_embeddedSubnetwork_iff_nonEmbedded`

## References

* Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, Lauro L. Fontanil, *Absolute
  Concentration Robustness in Rank-One Kinetic Systems*, arXiv:2304.03611 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Dynamics

/-! ### 1. Multistationarity, Co-Conservativity, Hyperplanes, and Euclidean Duals -/

section MultistationarityAndOrthogonality
variable {S : Type*} (N : ReactionNetwork S)

/-- Multistationarity: existence of two distinct positive steady states in the same stoichiometric
compatibility class (`x₁ - x₂ ∈ S_N`). -/
def ReactionNetwork.IsMultistationary (K : (S → ℝ) → ↥N.reactions → ℝ) : Prop :=
  ∃ x₁ ∈ N.posEquilibria K, ∃ x₂ ∈ N.posEquilibria K, x₁ ≠ x₂ ∧ x₁ - x₂ ∈ N.stoichSubspace

theorem ReactionNetwork.isMultistationary_def (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.IsMultistationary K =
      (∃ x₁ ∈ N.posEquilibria K, ∃ x₂ ∈ N.posEquilibria K,
        x₁ ≠ x₂ ∧ x₁ - x₂ ∈ N.stoichSubspace) := rfl

@[simp, grind =]
theorem ReactionNetwork.isMultistationary_iff (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.IsMultistationary K ↔
      ∃ x₁ ∈ N.posEquilibria K, ∃ x₂ ∈ N.posEquilibria K,
        x₁ ≠ x₂ ∧ x₁ - x₂ ∈ N.stoichSubspace := Iff.rfl

/-- Monostationarity: every stoichiometric compatibility class contains at most one positive steady
state. -/
def ReactionNetwork.IsMonostationary (K : (S → ℝ) → ↥N.reactions → ℝ) : Prop :=
  ¬ N.IsMultistationary K

theorem ReactionNetwork.isMonostationary_def (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.IsMonostationary K = ¬ N.IsMultistationary K := rfl

theorem ReactionNetwork.isMonostationary_iff (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.IsMonostationary K ↔ ¬ N.IsMultistationary K := Iff.rfl

/-- Co-conservativity: `S_N` contains a strictly positive vector. -/
def ReactionNetwork.IsCoConservative : Prop :=
  ∃ v ∈ N.stoichSubspace, ∀ s : S, 0 < v s

theorem ReactionNetwork.isCoConservative_def :
    N.IsCoConservative = (∃ v ∈ N.stoichSubspace, ∀ s : S, 0 < v s) := rfl

@[simp, grind =]
theorem ReactionNetwork.isCoConservative_iff :
    N.IsCoConservative ↔ ∃ v ∈ N.stoichSubspace, ∀ s : S, 0 < v s := Iff.rfl

/-- Openness of a reaction network: `S_N = ℝ^S` (single stoichiometric compatibility class). -/
def ReactionNetwork.IsOpenNetwork : Prop :=
  N.stoichSubspace = ⊤

theorem ReactionNetwork.isOpenNetwork_def :
    N.IsOpenNetwork = (N.stoichSubspace = ⊤) := rfl

@[simp, grind =]
theorem ReactionNetwork.isOpenNetwork_iff :
    N.IsOpenNetwork ↔ N.stoichSubspace = ⊤ := Iff.rfl

/-- Species hyperplane `H_X = {x : S → ℝ | x X = 0}`. -/
def speciesHyperplane (S : Type*) (X : S) : Submodule ℝ (S → ℝ) where
  carrier := {x | x X = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by simp_all
  smul_mem' c {a} ha := by simp_all

@[simp]
theorem mem_speciesHyperplane_iff (X : S) (x : S → ℝ) :
    x ∈ speciesHyperplane S X ↔ x X = 0 := Iff.rfl

/-- Characterization of ACR in `X` via differences lying in the species hyperplane `H_X`. -/
theorem ReactionNetwork.hasACR_iff_forall_mem_speciesHyperplane
    (K : (S → ℝ) → ↥N.reactions → ℝ) (X : S) :
    N.HasACR K X ↔
      (N.posEquilibria K).Nonempty ∧
        ∀ x ∈ N.posEquilibria K, ∀ y ∈ N.posEquilibria K, x - y ∈ speciesHyperplane S X := by
  simp [ReactionNetwork.hasACR_iff, mem_speciesHyperplane_iff, sub_eq_zero]

/-- Orthogonal complement in `ℝ^S` via the standard Euclidean dot product. -/
def stdOrtho [Fintype S] (W : Submodule ℝ (S → ℝ)) : Submodule ℝ (S → ℝ) where
  carrier := {u | ∀ w ∈ W, (∑ s : S, w s * u s) = 0}
  zero_mem' w _ := by simp
  add_mem' {u₁ u₂} h₁ h₂ w hw := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h₁ w hw, h₂ w hw, add_zero]
  smul_mem' c {u} hu w hw := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hu w hw, mul_zero]

@[simp]
theorem mem_stdOrtho_iff [Fintype S] (W : Submodule ℝ (S → ℝ)) (u : S → ℝ) :
    u ∈ stdOrtho W ↔ ∀ w ∈ W, (∑ s : S, w s * u s) = 0 := Iff.rfl

/-- Linear equivalence `(S → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (S → ℝ)` induced by the Euclidean pairing. -/
noncomputable def piDualEquiv [Fintype S] : (S → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (S → ℝ) where
  toFun u :=
    { toFun := fun w ↦ ∑ s : S, w s * u s
      map_add' := fun w₁ w₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by simp [mul_assoc, Finset.mul_sum] }
  map_add' u₁ u₂ := by ext w; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by ext w; simp [mul_left_comm, ← Finset.mul_sum]
  invFun φ s := by classical exact φ (Pi.single (M := fun _ : S ↦ ℝ) s (1 : ℝ))
  left_inv u := by
    classical
    ext s
    change (∑ t : S, (Pi.single (M := fun _ : S ↦ ℝ) s (1 : ℝ)) t * u t) = u s
    rw [Finset.sum_eq_single s (fun t _ ht ↦ by simp [Pi.single_eq_of_ne ht])
      (fun hs ↦ absurd (Finset.mem_univ s) hs)]
    simp
  right_inv φ := by
    classical
    apply LinearMap.ext
    intro w
    have hw : w = ∑ t : S, w t • (Pi.single (M := fun _ : S ↦ ℝ) t (1 : ℝ)) := by
      ext s
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul]

@[simp]
theorem piDualEquiv_apply [Fintype S] (u w : S → ℝ) :
    piDualEquiv u w = ∑ s : S, w s * u s := rfl

@[simp]
theorem piDualEquiv_symm_apply [Fintype S] [DecidableEq S]
    (φ : Module.Dual ℝ (S → ℝ)) (s : S) :
    piDualEquiv.symm φ s = φ (Pi.single s (1 : ℝ)) := by
  change φ (@Pi.single S (fun _ ↦ ℝ) inferInstance (Classical.decEq S) s 1) =
    φ (Pi.single s (1 : ℝ))
  congr 1
  ext t
  simp [Pi.single_apply]

/-- Dimension-complement formula `dim W + dim W^⊥ = |S|` in `ℝ^S`. -/
theorem finrank_add_finrank_stdOrtho [Fintype S] (W : Submodule ℝ (S → ℝ)) :
    Module.finrank ℝ W + Module.finrank ℝ (stdOrtho W) = Fintype.card S := by
  have hmap :
      Submodule.map (piDualEquiv (S := S)).toLinearMap (stdOrtho W) = W.dualAnnihilator := by
    ext φ
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_stdOrtho_iff,
      Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨u, hu, rfl⟩ w hw
      exact hu w hw
    · intro hφ
      refine ⟨piDualEquiv.symm φ, fun w hw ↦ ?_, piDualEquiv.apply_symm_apply φ⟩
      have h_eq : (∑ s : S, w s * piDualEquiv.symm φ s) = (piDualEquiv (piDualEquiv.symm φ)) w :=
        rfl
      rw [h_eq, piDualEquiv.apply_symm_apply φ]
      exact hφ w hw
  have hfin : Module.finrank ℝ (stdOrtho W) = Module.finrank ℝ W.dualAnnihilator := by
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq (piDualEquiv (S := S)) (stdOrtho W)).symm
  rw [hfin]
  simpa [Module.finrank_pi] using Subspace.finrank_add_finrank_dualAnnihilator_eq W

/-- Double orthogonal complement identity `(W^⊥)^⊥ = W` in `ℝ^S`. -/
theorem stdOrtho_stdOrtho [Fintype S] (W : Submodule ℝ (S → ℝ)) :
    stdOrtho (stdOrtho W) = W := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · intro w hw
    rw [mem_stdOrtho_iff]
    intro u hu
    simpa [mul_comm] using hu w hw
  · have h1 := finrank_add_finrank_stdOrtho W
    have h2 := finrank_add_finrank_stdOrtho (stdOrtho W)
    omega

end MultistationarityAndOrthogonality

/-! ### 2. Log-Parametrization (PLP/CLP) and the Müller–Regensburger Theorem -/

section LogParametrization
variable {S : Type*} (N : ReactionNetwork S)

/-- PLP (positively equilibrated-log parametrized) property with flux subspace `P_E`:
`E_+(N, K) = {x > 0 | log x - log x* ∈ P_E^⊥}`. -/
def ReactionNetwork.IsPLP [Fintype S] (K : (S → ℝ) → ↥N.reactions → ℝ)
    (P_E : Submodule ℝ (S → ℝ)) : Prop :=
  ∃ x₀ : S → ℝ, (∀ s, 0 < x₀ s) ∧
    ∀ x : S → ℝ, x ∈ N.posEquilibria K ↔
      (∀ s, 0 < x s) ∧ (fun s ↦ Real.log (x s) - Real.log (x₀ s)) ∈ stdOrtho P_E

theorem ReactionNetwork.isPLP_def [Fintype S] (K : (S → ℝ) → ↥N.reactions → ℝ)
    (P_E : Submodule ℝ (S → ℝ)) :
    N.IsPLP K P_E =
      (∃ x₀ : S → ℝ, (∀ s, 0 < x₀ s) ∧
        ∀ x : S → ℝ, x ∈ N.posEquilibria K ↔
          (∀ s, 0 < x s) ∧ (fun s ↦ Real.log (x s) - Real.log (x₀ s)) ∈ stdOrtho P_E) := rfl

/-- CLP (complex-balanced log parametrized) property with subspace `P_Z`:
`Z_+(N, K) = {x > 0 | log x - log x* ∈ P_Z^⊥}`. -/
def ReactionNetwork.IsCLP [Fintype S] (K : (S → ℝ) → ↥N.reactions → ℝ)
    (P_Z : Submodule ℝ (S → ℝ)) : Prop :=
  ∃ x₀ : S → ℝ, (∀ s, 0 < x₀ s) ∧
    ∀ x : S → ℝ, x ∈ N.complexBalancedEquilibria K ↔
      (∀ s, 0 < x s) ∧ (fun s ↦ Real.log (x s) - Real.log (x₀ s)) ∈ stdOrtho P_Z

theorem ReactionNetwork.isCLP_def [Fintype S] (K : (S → ℝ) → ↥N.reactions → ℝ)
    (P_Z : Submodule ℝ (S → ℝ)) :
    N.IsCLP K P_Z =
      (∃ x₀ : S → ℝ, (∀ s, 0 < x₀ s) ∧
        ∀ x : S → ℝ, x ∈ N.complexBalancedEquilibria K ↔
          (∀ s, 0 < x s) ∧ (fun s ↦ Real.log (x s) - Real.log (x₀ s)) ∈ stdOrtho P_Z) := rfl

/-- A kinetic system is absolutely complex balanced if `E_+(N, K) = Z_+(N, K)`. -/
def ReactionNetwork.IsAbsolutelyComplexBalanced (K : (S → ℝ) → ↥N.reactions → ℝ) : Prop :=
  N.posEquilibria K = N.complexBalancedEquilibria K

theorem ReactionNetwork.isAbsolutelyComplexBalanced_def (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.IsAbsolutelyComplexBalanced K =
      (N.posEquilibria K = N.complexBalancedEquilibria K) := rfl

@[simp, grind =]
theorem ReactionNetwork.isAbsolutelyComplexBalanced_iff (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.IsAbsolutelyComplexBalanced K ↔
      N.posEquilibria K = N.complexBalancedEquilibria K := Iff.rfl

/-- Every PLP kinetic system admits at least one positive steady state. -/
theorem ReactionNetwork.nonempty_of_isPLP [Fintype S]
    {K : (S → ℝ) → ↥N.reactions → ℝ} {P_E : Submodule ℝ (S → ℝ)}
    (hplp : N.IsPLP K P_E) : (N.posEquilibria K).Nonempty := by
  obtain ⟨x₀, hx₀_pos, hchar⟩ := hplp
  exact ⟨x₀, (hchar x₀).mpr ⟨hx₀_pos, by simp⟩⟩

/-- Every CLP kinetic system admits at least one complex-balanced positive steady state. -/
theorem ReactionNetwork.nonempty_of_isCLP [Fintype S]
    {K : (S → ℝ) → ↥N.reactions → ℝ} {P_Z : Submodule ℝ (S → ℝ)}
    (hclp : N.IsCLP K P_Z) : (N.complexBalancedEquilibria K).Nonempty := by
  obtain ⟨x₀, hx₀_pos, hchar⟩ := hclp
  exact ⟨x₀, (hchar x₀).mpr ⟨hx₀_pos, by simp⟩⟩

/-- Every deficiency-zero kinetic system is absolutely complex balanced. -/
theorem ReactionNetwork.isAbsolutelyComplexBalanced_of_deficiency_zero
    (K : (S → ℝ) → ↥N.reactions → ℝ) (hδ : N.deficiency = 0) :
    N.IsAbsolutelyComplexBalanced K :=
  N.posEquilibria_eq_complexBalanced_of_deficiency_zero K hδ

/-- **Species hyperplane criterion for PLP systems**: in any PLP system with flux subspace `P_E`,
species `X` has ACR iff `P_E^⊥ ≤ H_X`. -/
theorem ReactionNetwork.hasACR_iff_stdOrtho_le_speciesHyperplane_of_isPLP [Fintype S]
    {K : (S → ℝ) → ↥N.reactions → ℝ} {P_E : Submodule ℝ (S → ℝ)}
    (hplp : N.IsPLP K P_E) (X : S) :
    N.HasACR K X ↔ stdOrtho P_E ≤ speciesHyperplane S X := by
  obtain ⟨x₀, hx₀_pos, hchar⟩ := hplp
  have hx₀_mem : x₀ ∈ N.posEquilibria K := (hchar x₀).mpr ⟨hx₀_pos, by simp⟩
  constructor
  · intro ⟨_, hacr⟩ u hu
    let x : S → ℝ := fun s ↦ x₀ s * Real.exp (u s)
    have hx_pos : ∀ s, 0 < x s := fun s ↦ mul_pos (hx₀_pos s) (Real.exp_pos _)
    have hx_log : (fun s ↦ Real.log (x s) - Real.log (x₀ s)) = u := by
      ext s
      simp [x, Real.log_mul (hx₀_pos s).ne' (Real.exp_pos _).ne']
    have hx_mem : x ∈ N.posEquilibria K := (hchar x).mpr ⟨hx_pos, hx_log.symm ▸ hu⟩
    have hxeq := hacr x hx_mem x₀ hx₀_mem
    have hexp : Real.exp (u X) = 1 := by
      have : x₀ X * Real.exp (u X) = x₀ X * 1 := by simpa [x] using hxeq
      exact mul_left_cancel₀ (hx₀_pos X).ne' this
    exact Real.exp_injective (hexp.trans Real.exp_zero.symm)
  · intro hle
    refine ⟨⟨x₀, hx₀_mem⟩, fun x hx y hy ↦ ?_⟩
    have hx' := (hchar x).mp hx
    have hy' := (hchar y).mp hy
    have hx0 : Real.log (x X) - Real.log (x₀ X) = 0 := hle hx'.2
    have hy0 : Real.log (y X) - Real.log (x₀ X) = 0 := hle hy'.2
    have hlog : Real.log (x X) = Real.log (y X) := by linarith
    exact Real.log_injOn_pos (hx'.1 X) (hy'.1 X) hlog

/-- Lower bound on `m - m_ACR` for PLP systems: `m - dim P_E ≤ m - m_ACR`, i.e.,
`m_ACR ≤ dim P_E`. -/
theorem ReactionNetwork.numACRSpecies_le_finrank_of_isPLP [Fintype S]
    {K : (S → ℝ) → ↥N.reactions → ℝ} {P_E : Submodule ℝ (S → ℝ)}
    (hplp : N.IsPLP K P_E) :
    N.numACRSpecies K ≤ Module.finrank ℝ P_E := by
  classical
  let coordBasis : ↥(Finset.univ.filter fun X ↦ N.HasACR K X) → (S → ℝ) :=
    fun X s ↦ if s = X.val then 1 else 0
  have hsub : Set.range coordBasis ⊆ (P_E : Set (S → ℝ)) := by
    rintro _ ⟨⟨X, hX⟩, rfl⟩
    rw [← stdOrtho_stdOrtho P_E]
    intro u hu
    have hXacr : N.HasACR K X := (Finset.mem_filter.mp hX).2
    have huX : u X = 0 :=
      (N.hasACR_iff_stdOrtho_le_speciesHyperplane_of_isPLP hplp X).mp hXacr hu
    simp [coordBasis, huX]
  have hli : LinearIndependent ℝ coordBasis := by
    rw [Fintype.linearIndependent_iff]
    intro c hc X
    have hX := congrFun hc X.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, coordBasis] at hX
    rw [Finset.sum_eq_single X (fun Y _ hY ↦ by
      simp [show X.val ≠ Y.val from fun h ↦ hY (Subtype.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ X) h)] at hX
    simpa using hX
  have hspan : Submodule.span ℝ (Set.range coordBasis) ≤ P_E := Submodule.span_le.mpr hsub
  have hcard : Fintype.card ↥(Finset.univ.filter fun X ↦ N.HasACR K X) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range coordBasis)) :=
    (finrank_span_eq_card hli).symm
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range coordBasis)) ≤ Module.finrank ℝ P_E :=
    Submodule.finrank_mono hspan
  rw [← hcard, Fintype.card_coe] at hle
  rw [ReactionNetwork.numACRSpecies_def]
  exact hle

private lemma sum_mul_incidenceMap_eq {S : Type*} (N : ReactionNetwork S)
    (φ : ↥N.complexes → ℝ) (v : ↥N.reactions → ℝ) :
    ∑ y : ↥N.complexes, φ y * N.incidenceMap v y =
      ∑ r : ↥N.reactions,
        v r * (φ ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
          φ ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩) := by
  classical
  have h1 : ∀ y : ↥N.complexes,
      φ y * N.incidenceMap v y =
        φ y * (∑ r : ↥N.reactions, @ite _ (r.val.2 = y.val) (Classical.propDecidable _) (v r) 0) -
          φ y * (∑ r : ↥N.reactions,
            @ite _ (r.val.1 = y.val) (Classical.propDecidable _) (v r) 0) := by
    intro y
    rw [N.incidenceMap_apply]
    ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.mul_sum]
  have hswap : ∀ (p : ↥N.reactions → S → ℕ) (hp : ∀ r : ↥N.reactions, p r ∈ N.complexes),
      ∑ y : ↥N.complexes, ∑ r : ↥N.reactions,
          φ y * (@ite _ (p r = y.val) (Classical.propDecidable _) (v r) 0) =
        ∑ r : ↥N.reactions, v r * φ ⟨p r, hp r⟩ := by
    intro p hp
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single ⟨p r, hp r⟩
      (fun y _ hy ↦ by simp [show p r ≠ y.val from fun h ↦ hy (Subtype.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [mul_comm]
  rw [hswap (fun r ↦ r.val.2) (fun r ↦ (N.reactions_subset r.val r.property).2),
    hswap (fun r ↦ r.val.1) (fun r ↦ (N.reactions_subset r.val r.property).1),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma powerLaw_rate_eq_mul_exp {S : Type*} [Fintype S] {N : ReactionNetwork S}
    (K : PowerLawKinetics N) {x x₀ : S → ℝ} (hx : ∀ s, 0 < x s) (hx₀ : ∀ s, 0 < x₀ s)
    (r : ↥N.reactions) :
    K.rate x r =
      K.rate x₀ r *
        Real.exp (∑ s : S, K.kineticOrder r s * (Real.log (x s) - Real.log (x₀ s))) := by
  rw [PowerLawKinetics.rate_apply, PowerLawKinetics.rate_apply]
  have hexp :
      Real.exp (∑ s : S, K.kineticOrder r s * (Real.log (x s) - Real.log (x₀ s))) =
        ∏ s : S, Real.rpow (x s / x₀ s) (K.kineticOrder r s) := by
    simp only [Real.rpow_eq_pow]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Real.rpow_def_of_pos (div_pos (hx s) (hx₀ s)), Real.log_div (hx s).ne' (hx₀ s).ne']
    ring_nf
  rw [hexp, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simp only [Real.rpow_eq_pow]
  rw [Real.div_rpow (hx s).le (hx₀ s).le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hx₀ s) _).ne']

/-- **Müller–Regensburger Theorem** for weakly reversible PL-RDK systems: if `N` is weakly
reversible and `K` is PL-RDK with a complex-balanced equilibrium `x* ∈ Z_+(N, K)`, then
`(N, K)` is CLP with `P_Z = S̃` (`kineticSubspace`). -/
theorem ReactionNetwork.isCLP_of_isWeaklyReversible_plRdk [Fintype S]
    (hwr : N.IsWeaklyReversible) (K : PowerLawKinetics N) (hrdk : K.IsReactantDetermined)
    {x₀ : S → ℝ} (hx₀ : x₀ ∈ N.complexBalancedEquilibria K.rate) :
    N.IsCLP K.rate (K.kineticSubspace hwr.isCycleTerminal) := by
  have hct : N.IsCycleTerminal := hwr.isCycleTerminal
  let F_c : ↥N.complexes → S → ℝ := fun y ↦
    K.kineticOrder (Classical.choose
        (PowerLawKinetics.exists_reaction_of_isCycleTerminal hct y.property))
  have hF_eq : ∀ r : ↥N.reactions,
      K.kineticOrder r = F_c ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩ := fun r ↦
    hrdk r (Classical.choose
      (PowerLawKinetics.exists_reaction_of_isCycleTerminal hct
          (N.reactions_subset r.val r.property).1))
      (Classical.choose_spec
        (PowerLawKinetics.exists_reaction_of_isCycleTerminal hct
          (N.reactions_subset r.val r.property).1)).symm
  refine ⟨x₀, hx₀.1, fun x ↦ ?_⟩
  simp only [ReactionNetwork.mem_complexBalancedEquilibria_iff]
  constructor
  · rintro ⟨hx_pos, hcx⟩
    refine ⟨hx_pos, ?_⟩
    let u : S → ℝ := fun s ↦ Real.log (x s) - Real.log (x₀ s)
    let z : ↥N.complexes → ℝ := fun y ↦ ∑ s : S, F_c y s * u s
    have hK_rel : ∀ r : ↥N.reactions,
        K.rate x r = K.rate x₀ r * Real.exp (z ⟨r.val.1,
            (N.reactions_subset r.val r.property).1⟩) := by
      intro r
      simpa [z, u, ← hF_eq r] using powerLaw_rate_eq_mul_exp K hx_pos hx₀.1 r
    have hid1 : ∑ r : ↥N.reactions,
        K.rate x r * (z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
          z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩) = 0 := by
      rw [← sum_mul_incidenceMap_eq N z (K.rate x)]
      change ∑ y : ↥N.complexes, z y * N.complexRate K.rate x y = 0
      simp [hcx]
    have hid2 : ∑ r : ↥N.reactions,
        K.rate x r * (Real.exp (z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
          z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩) - 1) = 0 := by
      have hterm : ∑ r : ↥N.reactions,
          K.rate x r * (Real.exp (z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
            z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩) - 1) =
          ∑ r : ↥N.reactions, K.rate x₀ r *
            (Real.exp (z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩) -
              Real.exp (z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hK_rel r, Real.exp_sub, mul_assoc, mul_sub]
        have hpos := Real.exp_pos (z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩)
        field_simp [hpos.ne']
      rw [hterm, ← sum_mul_incidenceMap_eq N (fun y ↦ Real.exp (z y)) (K.rate x₀)]
      change ∑ y : ↥N.complexes, Real.exp (z y) * N.complexRate K.rate x₀ y = 0
      simp [hx₀.2]
    have hdiff_sum : ∑ r : ↥N.reactions,
        K.rate x r * (Real.exp (z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
          z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩) - 1 -
          (z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
            z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩)) = 0 := by
      have hsub := congrArg₂ (· - ·) hid2 hid1
      rw [sub_zero, ← Finset.sum_sub_distrib] at hsub
      convert hsub using 1
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have heach := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (K.rate_pos hx_pos r).le (by
        linarith [Real.add_one_le_exp
          (z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
            z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩)])).mp hdiff_sum
    rw [mem_stdOrtho_iff]
    intro w hw
    rw [PowerLawKinetics.kineticSubspace_def] at hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨r, rfl⟩ := hv
      have hfac : Real.exp (z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
            z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩) - 1 -
            (z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
              z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩) = 0 :=
        (mul_eq_zero.mp (heach r (Finset.mem_univ r))).resolve_left (K.rate_pos hx_pos r).ne'
      have ht0 : z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
          z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩ = 0 := by
        by_contra hne
        linarith [Real.add_one_lt_exp hne]
      have hord2 : K.kineticOrder (Classical.choose
          (PowerLawKinetics.exists_reaction_of_isCycleTerminal hct
            (N.reactions_subset r.val r.property).2)) =
          F_c ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ := rfl
      have heq_ord : (∑ s : S,
          (K.kineticOrder (Classical.choose
            (PowerLawKinetics.exists_reaction_of_isCycleTerminal hct
              (N.reactions_subset r.val r.property).2)) -
            K.kineticOrder r) s * u s) =
          z ⟨r.val.2, (N.reactions_subset r.val r.property).2⟩ -
            z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩ := by
        simp only [z, Pi.sub_apply, hord2, hF_eq r, sub_mul, Finset.sum_sub_distrib]
      exact heq_ord.trans ht0
    | zero => simp
    | add a b _ _ ha hb => simp [add_mul, Finset.sum_add_distrib, ha, hb]
    | smul c a _ ha =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [ha, mul_zero]
  · rintro ⟨hx_pos, hu⟩
    refine ⟨hx_pos, ?_⟩
    let u : S → ℝ := fun s ↦ Real.log (x s) - Real.log (x₀ s)
    let z : ↥N.complexes → ℝ := fun y ↦ ∑ s : S, F_c y s * u s
    have hz_adj : ∀ u₁ u₂ : ↥N.complexes, N.reactionDigraph.Adj u₁ u₂ → z u₁ = z u₂ := by
      intro u₁ u₂ hadj
      let r : ↥N.reactions := ⟨(u₁.val, u₂.val), hadj⟩
      have hmem : K.kineticOrder (Classical.choose
          (PowerLawKinetics.exists_reaction_of_isCycleTerminal hct
            (N.reactions_subset r.val r.property).2)) -
          K.kineticOrder r ∈ K.kineticSubspace hct :=
        Submodule.subset_span ⟨r, rfl⟩
      have h_eq : K.kineticOrder (Classical.choose
          (PowerLawKinetics.exists_reaction_of_isCycleTerminal hct
            (N.reactions_subset r.val r.property).2)) = F_c u₂ := rfl
      have hdiff : z u₂ - z u₁ = 0 := by
        simpa [z, u, h_eq, hF_eq r, sub_mul, Finset.sum_sub_distrib] using hu _ hmem
      linarith
    have hz_wcc : ∀ u₁ u₂ : ↥N.complexes,
        N.reactionDigraph.toWCC u₁ = N.reactionDigraph.toWCC u₂ → z u₁ = z u₂ := by
      intro u₁ u₂ hW
      obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp hW
      clear hW
      induction p with
      | nil => rfl
      | @cons a b c hab _ ih =>
        rcases hab with ⟨_, hdir | hdir⟩
        · exact (hz_adj a b hdir).trans ih
        · exact (hz_adj b a hdir).symm.trans ih
    have hK_rel : ∀ r : ↥N.reactions,
        K.rate x r = Real.exp (z ⟨r.val.1,
            (N.reactions_subset r.val r.property).1⟩) * K.rate x₀ r := by
      intro r
      rw [mul_comm]
      simpa [z, u, ← hF_eq r] using powerLaw_rate_eq_mul_exp K hx_pos hx₀.1 r
    ext y
    change N.incidenceMap (K.rate x) y = 0
    rw [N.incidenceMap_apply]
    classical
    have hconst_in : ∀ r : ↥N.reactions, r.val.2 = y.val →
        Real.exp (z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩) = Real.exp (z y) := by
      intro r hr2
      congr 1
      apply hz_wcc
      have hadj : N.reactionDigraph.Adj ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩ y := by
        change (r.val.1, y.val) ∈ N.reactions
        rw [← hr2]
        exact r.property
      exact Digraph.toWCC_eq_of_adj hadj
    have hsum_scale : ∀ (p : ↥N.reactions → S → ℕ),
        (∀ r, p r = y.val →
          Real.exp (z ⟨r.val.1, (N.reactions_subset r.val r.property).1⟩) = Real.exp (z y)) →
        (∑ r : ↥N.reactions,
          @ite _ (p r = y.val) (Classical.propDecidable _) (K.rate x r) 0) =
          Real.exp (z y) * (∑ r : ↥N.reactions,
            @ite _ (p r = y.val) (Classical.propDecidable _) (K.rate x₀ r) 0) := by
      intro p hp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with h <;> [rw [hK_rel r, hp r h]; simp]
    rw [hsum_scale (fun r ↦ r.val.2) hconst_in,
      hsum_scale (fun r ↦ r.val.1) fun r hr1 ↦ by congr 2; exact Subtype.ext hr1, ← mul_sub]
    have hx₀_y : N.complexRate K.rate x₀ y = 0 := congrFun hx₀.2 y
    change N.incidenceMap (K.rate x₀) y = 0 at hx₀_y
    rw [N.incidenceMap_apply] at hx₀_y
    rw [hx₀_y, mul_zero]

/-- For a weakly reversible, deficiency-zero PL-RDK system with `E_+(N, K) ≠ ∅`, `(N, K)` is
both CLP and PLP with `P_E = P_Z = S̃` (`kineticSubspace`). -/
theorem ReactionNetwork.isPLP_of_isWeaklyReversible_deficiencyZero_plRdk [Fintype S]
    (hwr : N.IsWeaklyReversible) (hδ : N.deficiency = 0)
    (K : PowerLawKinetics N) (hrdk : K.IsReactantDetermined)
    (hne : (N.posEquilibria K.rate).Nonempty) :
    N.IsPLP K.rate (K.kineticSubspace hwr.isCycleTerminal) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hEq : N.posEquilibria K.rate = N.complexBalancedEquilibria K.rate :=
    N.posEquilibria_eq_complexBalanced_of_deficiency_zero K.rate hδ
  have hx₀' : x₀ ∈ N.complexBalancedEquilibria K.rate := hEq ▸ hx₀
  obtain ⟨x₁, hx₁_pos, hclp⟩ :=
    N.isCLP_of_isWeaklyReversible_plRdk hwr K hrdk hx₀'
  refine ⟨x₁, hx₁_pos, fun x ↦ ?_⟩
  rw [hEq]
  exact hclp x

end LogParametrization

/-! ### 3. Independent Reaction Decompositions and Subnetwork Equilibria -/

section DecompositionsAndSubnetworks
variable {S : Type*} (N : ReactionNetwork S)

/-- An independent reaction decomposition `ℛ = ⊔_i ℛ_i` indexed by `ι` with `dim S_N = ∑_i dim S_i`.
-/
@[ext]
structure ReactionNetwork.ReactionDecomposition (ι : Type*) [Fintype ι] where
  /-- Reaction subset `ℛ_i ⊆ ℛ` for each component `i : ι`. -/
  part : ι → Finset ((S → ℕ) × (S → ℕ))
  /-- Each part is contained in `N.reactions`. -/
  subset : ∀ i, part i ⊆ N.reactions
  /-- Each part is nonempty. -/
  nonempty : ∀ i, (part i).Nonempty
  /-- Parts are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (part i) (part j)
  /-- Parts cover all reactions of `N`. -/
  mem_iff : ∀ r, r ∈ N.reactions ↔ ∃ i, r ∈ part i

/-- The union of all parts of a reaction decomposition equals `N.reactions`. -/
theorem ReactionNetwork.ReactionDecomposition.biUnion_eq {ι : Type*} [Fintype ι]
    [DecidableEq ((S → ℕ) × (S → ℕ))] {N : ReactionNetwork S}
    (D : N.ReactionDecomposition ι) :
    Finset.univ.biUnion D.part = N.reactions := by
  ext r
  simp [Finset.mem_biUnion, D.mem_iff]

/-- Independence of a reaction decomposition: `dim S_N = ∑_i dim S_i`. -/
def ReactionNetwork.ReactionDecomposition.IsIndependent {ι : Type*} [Fintype ι]
    {N : ReactionNetwork S} (D : N.ReactionDecomposition ι) : Prop :=
  N.rank = ∑ i : ι, (N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i)).rank

theorem ReactionNetwork.ReactionDecomposition.isIndependent_def {ι : Type*} [Fintype ι]
    {N : ReactionNetwork S} (D : N.ReactionDecomposition ι) :
    D.IsIndependent =
      (N.rank = ∑ i : ι, (N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i)).rank) :=
  rfl

@[simp, grind =]
theorem ReactionNetwork.ReactionDecomposition.isIndependent_iff {ι : Type*} [Fintype ι]
    {N : ReactionNetwork S} (D : N.ReactionDecomposition ι) :
    D.IsIndependent ↔
      N.rank = ∑ i : ι, (N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i)).rank :=
  Iff.rfl

/-- In an independent decomposition, `E_+(N, K) = ⋂_i E_+(N_i, K_i)` unconditionally for any
kinetics `K`. -/
theorem ReactionNetwork.posEquilibria_eq_iInter_of_isIndependent {ι : Type*} [Fintype ι]
    (D : N.ReactionDecomposition ι) (hInd : D.IsIndependent)
    (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.posEquilibria K =
      ⋂ i : ι, (N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i)).posEquilibria
        (fun x r ↦ K x ⟨r.val, D.subset i r.property⟩) := by
  classical
  let S_i : ι → Submodule ℝ (S → ℝ) :=
    fun i ↦ (N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i)).stoichSubspace
  have hfin_sub : ∀ i : ι, Module.Finite ℝ (S_i i) := by
    intro i
    rw [show S_i i = LinearMap.range
      (N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i)).stoichMap from
      ((N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i)).range_stoichMap_eq).symm]
    exact LinearMap.finiteDimensional_range _
  have hfin_N : Module.Finite ℝ N.stoichSubspace := by
    rw [show N.stoichSubspace = LinearMap.range N.stoichMap from N.range_stoichMap_eq.symm]
    exact LinearMap.finiteDimensional_range _
  have hsum_eq : (⨆ i : ι, S_i i) = N.stoichSubspace := by
    apply le_antisymm
    · exact iSup_le fun i ↦ N.embeddedSubnetwork_stoichSubspace_le (D.part i) (D.subset i)
        (D.nonempty i)
    · rw [ReactionNetwork.stoichSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨i, hri⟩ := (D.mem_iff r).mp hr
      exact le_iSup S_i i
        ((N.embeddedSubnetwork (D.part i) (D.subset i)
          (D.nonempty i)).reactionVector_mem_stoichSubspace hri)
  let Φ : (Π i : ι, S_i i) →ₗ[ℝ] N.stoichSubspace :=
    { toFun := fun v ↦ ⟨∑ i : ι, (v i : S → ℝ), Submodule.sum_mem _ fun i _ ↦
        N.embeddedSubnetwork_stoichSubspace_le (D.part i) (D.subset i) (D.nonempty i)
            (v i).property⟩
      map_add' := fun v w ↦ by ext s; simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext s; simp [Finset.mul_sum] }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨w, hw⟩
    rw [← hsum_eq, Submodule.mem_iSup_iff_exists_finsupp] at hw
    obtain ⟨f, hf, rfl⟩ := hw
    refine ⟨fun i ↦ ⟨f i, hf i⟩, Subtype.ext ?_⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum]
    rw [Finset.sum_subset (Finset.subset_univ f.support) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]]
  have hfin_dom : Module.finrank ℝ (Π i : ι, S_i i) = Module.finrank ℝ N.stoichSubspace := by
    rw [Module.finrank_pi_fintype]
    exact hInd.symm
  have hΦ_inj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dom).mpr hΦ_surj
  have hrate_sum : ∀ x : S → ℝ,
      N.speciesRate K x = ∑ i : ι,
        (N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i)).speciesRate
          (fun y r ↦ K y ⟨r.val, D.subset i r.property⟩) x := by
    intro x
    ext s
    simp only [ReactionNetwork.speciesRate_apply, Finset.sum_apply]
    let term : ((S → ℕ) × (S → ℕ)) → ℝ := fun r ↦
      if hr : r ∈ N.reactions then K x ⟨r, hr⟩ * ReactionNetwork.reactionVector r s else 0
    have hpart : ∀ i : ι,
        (∑ r : ↥(N.embeddedSubnetwork (D.part i) (D.subset i) (D.nonempty i)).reactions,
          K x ⟨r.val, D.subset i r.property⟩ * ReactionNetwork.reactionVector r.val s) =
        ∑ r ∈ D.part i, term r := by
      intro i
      change (∑ r ∈ (D.part i).attach,
        K x ⟨r.val, D.subset i r.property⟩ * ReactionNetwork.reactionVector r.val s) = _
      rw [← Finset.sum_attach (D.part i) term]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [term, D.subset i r.property]
    have hmain : (∑ r : ↥N.reactions, K x r * ReactionNetwork.reactionVector r.val s) =
        ∑ r ∈ N.reactions, term r := by
      change (∑ r ∈ N.reactions.attach, K x r * ReactionNetwork.reactionVector r.val s) = _
      rw [← Finset.sum_attach N.reactions term]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [term, r.property]
    rw [hmain]
    simp_rw [hpart]
    have hbu := Finset.sum_biUnion (f := term) (s := (Finset.univ : Finset ι)) (t := D.part)
      fun i _ j _ hij ↦ D.pairwise_disjoint hij
    rw [← hbu, D.biUnion_eq]
  ext x
  simp only [Set.mem_iInter, ReactionNetwork.mem_posEquilibria_iff]
  constructor
  · rintro ⟨hx, hrate⟩ i
    refine ⟨hx, ?_⟩
    let v : Π j : ι, S_i j := fun j ↦
      ⟨(N.embeddedSubnetwork (D.part j) (D.subset j) (D.nonempty j)).speciesRate
          (fun y r ↦ K y ⟨r.val, D.subset j r.property⟩) x,
        (N.embeddedSubnetwork (D.part j) (D.subset j) (D.nonempty j)).speciesRate_mem_stoichSubspace
          _ x⟩
    have hv0 : Φ v = 0 := Subtype.ext (by
      change (∑ j : ι, (v j : S → ℝ)) = 0
      rw [← hrate_sum x, hrate])
    exact congrArg Subtype.val (congrFun (hΦ_inj (hv0.trans (map_zero Φ).symm)) i)
  · intro hAll
    have hx : ∀ s, 0 < x s := by
      have hne_i : (Finset.univ : Finset ι).Nonempty := by
        by_contra h
        have hempty : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        have hN := N.reactions_nonempty
        rw [← D.biUnion_eq, hempty, Finset.biUnion_empty] at hN
        exact Finset.not_nonempty_empty hN
      obtain ⟨i, _⟩ := hne_i
      exact (hAll i).1
    refine ⟨hx, ?_⟩
    rw [hrate_sum x]
    exact Finset.sum_eq_zero fun i _ ↦ (hAll i).2

/-- If the restriction `K'` of a kinetics to a subnetwork `R' ⊆ N.reactions` depends only on
active species coordinates `S' = activeSpeciesSet R'`, then every ACR species of the embedded
subnetwork lies in `S'`. -/
theorem ReactionNetwork.mem_activeSpeciesSet_of_hasACR_embeddedSubnetwork
    (R' : Finset ((S → ℕ) × (S → ℕ))) (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty)
    (K' : (S → ℝ) → ↥(N.embeddedSubnetwork R' hsub hne).reactions → ℝ)
    (hdep : ∀ x y : S → ℝ, (∀ s ∈ ReactionNetwork.activeSpeciesSet R', x s = y s) →
      K' x = K' y)
    {X : S} (hacr : (N.embeddedSubnetwork R' hsub hne).HasACR K' X) :
    X ∈ ReactionNetwork.activeSpeciesSet R' := by
  classical
  by_contra hnot
  obtain ⟨⟨x, hx⟩, huniq⟩ := hacr
  let y : S → ℝ := fun s ↦ if s = X then 2 * x X else x s
  have hy_pos : ∀ s, 0 < y s := fun s ↦ by
    by_cases hs : s = X
    · simp only [y, hs, ite_true]; exact mul_pos two_pos (hx.1 X)
    · simp only [y, hs, ite_false]; exact hx.1 s
  have hxy_active : ∀ s ∈ ReactionNetwork.activeSpeciesSet R', x s = y s := fun s hs ↦ by
    have hsne : s ≠ X := fun h ↦ hnot (h ▸ hs)
    simp [y, hsne]
  have hy_mem : y ∈ (N.embeddedSubnetwork R' hsub hne).posEquilibria K' :=
    ⟨hy_pos, by rw [ReactionNetwork.speciesRate_def, (hdep x y hxy_active).symm]; exact hx.2⟩
  have heq : x X = y X := huniq x ⟨hx.1, hx.2⟩ y hy_mem
  simp only [y, ite_true] at heq
  linarith [hx.1 X]

/-- Equivalence of ACR in an active species `X ∈ S'` between the embedded and non-embedded
subnetworks generated by `R' ⊆ N.reactions`, assuming the restricted kinetics agrees on `S'`. -/
theorem ReactionNetwork.hasACR_embeddedSubnetwork_iff_nonEmbedded
    (R' : Finset ((S → ℕ) × (S → ℕ))) (hsub : R' ⊆ N.reactions) (hne : R'.Nonempty)
    (K' : (S → ℝ) → ↥(N.embeddedSubnetwork R' hsub hne).reactions → ℝ)
    (K_non : (ReactionNetwork.ActiveSpecies R' → ℝ) →
      ↥(N.nonEmbeddedSubnetwork R' hsub hne).reactions → ℝ)
    (hmatch : ∀ (x : S → ℝ) (r : ↥(N.embeddedSubnetwork R' hsub hne).reactions),
      K' x r = K_non (fun s ↦ x s.val)
        ⟨(ReactionNetwork.restrictComplex R' r.val.1, ReactionNetwork.restrictComplex R' r.val.2),
          (N.mem_nonEmbeddedSubnetwork_reactions hsub hne).mpr ⟨r.val, r.property, rfl⟩⟩)
    (X : ReactionNetwork.ActiveSpecies R') :
    (N.embeddedSubnetwork R' hsub hne).HasACR K' X.val ↔
      (N.nonEmbeddedSubnetwork R' hsub hne).HasACR K_non X := by
  classical
  let proj : ↥(N.embeddedSubnetwork R' hsub hne).reactions →
      ↥(N.nonEmbeddedSubnetwork R' hsub hne).reactions := fun r ↦
    ⟨(ReactionNetwork.restrictComplex R' r.val.1, ReactionNetwork.restrictComplex R' r.val.2),
      (N.mem_nonEmbeddedSubnetwork_reactions hsub hne).mpr ⟨r.val, r.property, rfl⟩⟩
  have hproj_bij : Bijective proj := by
    constructor
    · rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ h
      have h12 := congrArg Subtype.val h
      have hfst := ReactionNetwork.restrictComplex_injOn R'
        (ReactionNetwork.mem_subnetworkComplexes_iff.mpr ⟨r₁, hr₁, Or.inl rfl⟩)
        (ReactionNetwork.mem_subnetworkComplexes_iff.mpr ⟨r₂, hr₂, Or.inl rfl⟩)
        (congrArg Prod.fst h12)
      have hsnd := ReactionNetwork.restrictComplex_injOn R'
        (ReactionNetwork.mem_subnetworkComplexes_iff.mpr ⟨r₁, hr₁, Or.inr rfl⟩)
        (ReactionNetwork.mem_subnetworkComplexes_iff.mpr ⟨r₂, hr₂, Or.inr rfl⟩)
        (congrArg Prod.snd h12)
      exact Subtype.ext (Prod.ext hfst hsnd)
    · rintro ⟨p, hp⟩
      obtain ⟨r, hr, rfl⟩ := (N.mem_nonEmbeddedSubnetwork_reactions hsub hne).mp hp
      exact ⟨⟨r, hr⟩, rfl⟩
  have hrate_iff : ∀ x : S → ℝ,
      (N.embeddedSubnetwork R' hsub hne).speciesRate K' x = 0 ↔
        (N.nonEmbeddedSubnetwork R' hsub hne).speciesRate K_non (fun s ↦ x s.val) = 0 := by
    intro x
    have hcoord : ∀ s : S,
        (N.embeddedSubnetwork R' hsub hne).speciesRate K' x s =
          if hs : s ∈ ReactionNetwork.activeSpeciesSet R' then
            (N.nonEmbeddedSubnetwork R' hsub hne).speciesRate K_non (fun s' ↦ x s'.val) ⟨s, hs⟩
          else 0 := by
      intro s
      by_cases hs : s ∈ ReactionNetwork.activeSpeciesSet R'
      · rw [dite_eq_left hs, ReactionNetwork.speciesRate_apply, ReactionNetwork.speciesRate_apply]
        exact Fintype.sum_bijective proj hproj_bij _ _ fun r ↦ by rw [hmatch x r]; rfl
      · rw [dite_eq_right hs, ReactionNetwork.speciesRate_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have h10 : r.val.1 s = 0 := by
          by_contra hne0
          exact hs ⟨r.val.1, ReactionNetwork.mem_subnetworkComplexes_iff.mpr
            ⟨r.val, r.property, Or.inl rfl⟩, Nat.pos_of_ne_zero hne0⟩
        have h20 : r.val.2 s = 0 := by
          by_contra hne0
          exact hs ⟨r.val.2, ReactionNetwork.mem_subnetworkComplexes_iff.mpr
            ⟨r.val, r.property, Or.inr rfl⟩, Nat.pos_of_ne_zero hne0⟩
        simp [ReactionNetwork.reactionVector_apply, h10, h20]
    constructor
    · intro h0
      ext ⟨s, hs⟩
      have hs0 := congrFun h0 s
      rwa [hcoord s, dite_eq_left hs] at hs0
    · intro h0
      ext s
      rw [hcoord s]
      by_cases hs : s ∈ ReactionNetwork.activeSpeciesSet R'
      · rw [dite_eq_left hs]; exact congrFun h0 ⟨s, hs⟩
      · exact dite_eq_right hs
  let extend : (ReactionNetwork.ActiveSpecies R' → ℝ) → (S → ℝ) :=
    fun w s ↦ if hs : s ∈ ReactionNetwork.activeSpeciesSet R' then w ⟨s, hs⟩ else 1
  have hext_pos : ∀ w, (∀ s, 0 < w s) → ∀ s, 0 < extend w s := fun w hw s ↦ by
    change 0 < (if hs : s ∈ ReactionNetwork.activeSpeciesSet R' then w ⟨s, hs⟩ else 1)
    split_ifs with hs <;> [exact hw ⟨s, hs⟩; exact one_pos]
  have hext_proj : ∀ w : ReactionNetwork.ActiveSpecies R' → ℝ,
      (fun s : ReactionNetwork.ActiveSpecies R' ↦ extend w s.val) = w := fun w ↦ by
    ext ⟨s, hs⟩
    change (if hs' : s ∈ ReactionNetwork.activeSpeciesSet R' then w ⟨s, hs'⟩ else 1) = w ⟨s, hs⟩
    rw [dite_eq_left hs]
  constructor
  · rintro ⟨⟨x, hx_pos, hx_rate⟩, hacr⟩
    refine ⟨⟨fun s ↦ x s.val, fun s ↦ hx_pos s.val, (hrate_iff x).mp hx_rate⟩, ?_⟩
    intro u ⟨hu_pos, hu_rate⟩ v ⟨hv_pos, hv_rate⟩
    have hu_mem : extend u ∈ (N.embeddedSubnetwork R' hsub hne).posEquilibria K' :=
      ⟨hext_pos u hu_pos, (hrate_iff (extend u)).mpr (by rw [hext_proj]; exact hu_rate)⟩
    have hv_mem : extend v ∈ (N.embeddedSubnetwork R' hsub hne).posEquilibria K' :=
      ⟨hext_pos v hv_pos, (hrate_iff (extend v)).mpr (by rw [hext_proj]; exact hv_rate)⟩
    have huX : extend u X.val = u X := by simpa using congrFun (hext_proj u) X
    have hvX : extend v X.val = v X := by simpa using congrFun (hext_proj v) X
    rw [← huX, ← hvX]
    exact hacr (extend u) hu_mem (extend v) hv_mem
  · rintro ⟨⟨u, hu_pos, hu_rate⟩, hacr⟩
    have hx₀_rate : (N.embeddedSubnetwork R' hsub hne).speciesRate K' (extend u) = 0 :=
      (hrate_iff (extend u)).mpr (by rw [hext_proj]; exact hu_rate)
    refine ⟨⟨extend u, hext_pos u hu_pos, hx₀_rate⟩, ?_⟩
    intro x ⟨hx_pos, hx_rate⟩ y ⟨hy_pos, hy_rate⟩
    exact hacr (fun s ↦ x s.val) ⟨fun s ↦ hx_pos s.val, (hrate_iff x).mp hx_rate⟩
      (fun s ↦ y s.val) ⟨fun s ↦ hy_pos s.val, (hrate_iff y).mp hy_rate⟩

end DecompositionsAndSubnetworks
end Dynamics
