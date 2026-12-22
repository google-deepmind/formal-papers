module

public import PaperLib.Dynamics.ReactionNetwork.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Chemical Kinetics, Linear Stability, Power-Law Systems, and ACR

Reusable kinetic and dynamical foundations for chemical reaction networks
(`Dynamics.ReactionNetwork`):

1. **Species and complex formation rates, steady states, and linear stability**:
   `Dynamics.posOrthant`, `ReactionNetwork.speciesRate`, `ReactionNetwork.complexRate`,
   `ReactionNetwork.posEquilibria`, `ReactionNetwork.complexBalancedEquilibria`,
   `ReactionNetwork.stoichJacobian`, and `ReactionNetwork.IsLinearlyStableOnStoich`, together with
   Feinberg's deficiency-zero equilibrium theorem
   (`ReactionNetwork.posEquilibria_eq_complexBalanced_of_deficiency_zero`) and the rank-one
   stability characterization (`ReactionNetwork.isLinearlyStableOnStoich_iff_of_rank_one`).
2. **Power-law, PL-RDK, and mass-action kinetics, and PFF-equivalence**:
   `Dynamics.PowerLawKinetics`, `PowerLawKinetics.IsReactantDetermined`,
   `PowerLawKinetics.IsSFPair`, `PowerLawKinetics.kineticSubspace`,
   `Dynamics.MassActionKinetics`, `MassActionKinetics.toPowerLawKinetics`, differentiability and
   positivity on the positive orthant, and positive function factor equivalence
   (`ReactionNetwork.ArePffEquivalent`) preserving equilibria and linear stability.
3. **Absolute concentration robustness (ACR)**:
   `ReactionNetwork.HasACR`, `ReactionNetwork.HasStableACR`, `ReactionNetwork.acrSpecies`, and
   `ReactionNetwork.numACRSpecies`.

## Main declarations

- `Dynamics.posOrthant`, `Dynamics.isOpen_posOrthant`
- `Dynamics.ReactionNetwork.speciesRate`, `Dynamics.ReactionNetwork.complexRate`,
  `Dynamics.ReactionNetwork.posEquilibria`, `Dynamics.ReactionNetwork.complexBalancedEquilibria`,
  `Dynamics.ReactionNetwork.posEquilibria_eq_complexBalanced_of_deficiency_zero`
- `Dynamics.ReactionNetwork.stoichJacobian`, `Dynamics.ReactionNetwork.IsLinearlyStableOnStoich`,
  `Dynamics.ReactionNetwork.isLinearlyStableOnStoich_iff_of_rank_one`
- `Dynamics.PowerLawKinetics`, `Dynamics.PowerLawKinetics.rate`,
  `Dynamics.PowerLawKinetics.IsReactantDetermined`, `Dynamics.PowerLawKinetics.IsSFPair`,
  `Dynamics.PowerLawKinetics.kineticSubspace`
- `Dynamics.MassActionKinetics`, `Dynamics.MassActionKinetics.toPowerLawKinetics`,
  `Dynamics.MassActionKinetics.rate_eq_prod_pow`
- `Dynamics.ReactionNetwork.ArePffEquivalent`,
  `Dynamics.ReactionNetwork.posEquilibria_eq_of_arePffEquivalent`,
  `Dynamics.ReactionNetwork.complexBalancedEquilibria_eq_of_arePffEquivalent`,
  `Dynamics.ReactionNetwork.isLinearlyStableOnStoich_iff_of_pff_factor`
- `Dynamics.ReactionNetwork.HasACR`, `Dynamics.ReactionNetwork.HasStableACR`,
  `Dynamics.ReactionNetwork.acrSpecies`, `Dynamics.ReactionNetwork.numACRSpecies`,
  `Dynamics.ReactionNetwork.numACRSpecies_le_numSpecies`

## References

* Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, Lauro L. Fontanil, *Absolute
  Concentration Robustness in Rank-One Kinetic Systems*, arXiv:2304.03611 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function
open scoped TensorProduct

namespace Dynamics

/-! ### 1. Rates, Steady States, Deficiency-Zero, and Linear Stability -/

section RatesAndEquilibria
variable {S : Type*} (N : ReactionNetwork S)

/-- Positive orthant `{x : S → ℝ | ∀ s, 0 < x s}`. -/
def posOrthant (S : Type*) : Set (S → ℝ) := {x | ∀ s, 0 < x s}

theorem mem_posOrthant_iff {x : S → ℝ} : x ∈ posOrthant S ↔ ∀ s, 0 < x s := Iff.rfl

/-- For finite species `S`, the positive orthant is an open subset of `S → ℝ`. -/
theorem isOpen_posOrthant (S : Type*) [Finite S] : IsOpen (posOrthant S) := by
  have : posOrthant S = ⋂ s : S, {x : S → ℝ | 0 < x s} := by ext x; simp [posOrthant]
  rw [this]
  exact isOpen_iInter_of_finite fun s ↦ isOpen_lt continuous_const (continuous_apply s)

/-- Species formation rate function `f(x) = N K(x) : S → ℝ`. -/
noncomputable def ReactionNetwork.speciesRate (K : (S → ℝ) → ↥N.reactions → ℝ)
    (x : S → ℝ) : S → ℝ :=
  N.stoichMap (K x)

theorem ReactionNetwork.speciesRate_def (K : (S → ℝ) → ↥N.reactions → ℝ) (x : S → ℝ) :
    N.speciesRate K x = N.stoichMap (K x) := rfl

@[simp, grind =]
theorem ReactionNetwork.speciesRate_apply (K : (S → ℝ) → ↥N.reactions → ℝ) (x : S → ℝ)
    (s : S) :
    N.speciesRate K x s = ∑ r : ↥N.reactions, K x r * ReactionNetwork.reactionVector r.val s :=
  N.stoichMap_apply (K x) s

/-- The species formation rate vector always lies in the stoichiometric subspace `S_N`. -/
theorem ReactionNetwork.speciesRate_mem_stoichSubspace
    (K : (S → ℝ) → ↥N.reactions → ℝ) (x : S → ℝ) :
    N.speciesRate K x ∈ N.stoichSubspace := by
  rw [ReactionNetwork.speciesRate_def, ← N.range_stoichMap_eq]
  exact ⟨K x, rfl⟩

/-- Complex formation rate function `g(x) = I_a K(x) : ↥N.complexes → ℝ`. -/
noncomputable def ReactionNetwork.complexRate (K : (S → ℝ) → ↥N.reactions → ℝ)
    (x : S → ℝ) : ↥N.complexes → ℝ :=
  N.incidenceMap (K x)

theorem ReactionNetwork.complexRate_def (K : (S → ℝ) → ↥N.reactions → ℝ) (x : S → ℝ) :
    N.complexRate K x = N.incidenceMap (K x) := rfl

/-- Set of positive steady states `E_+(N, K)`. -/
def ReactionNetwork.posEquilibria (K : (S → ℝ) → ↥N.reactions → ℝ) : Set (S → ℝ) :=
  {x | (∀ s, 0 < x s) ∧ N.speciesRate K x = 0}

theorem ReactionNetwork.posEquilibria_def (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.posEquilibria K = {x | (∀ s, 0 < x s) ∧ N.speciesRate K x = 0} := rfl

@[simp, grind =]
theorem ReactionNetwork.mem_posEquilibria_iff (K : (S → ℝ) → ↥N.reactions → ℝ)
    {x : S → ℝ} :
    x ∈ N.posEquilibria K ↔ (∀ s, 0 < x s) ∧ N.speciesRate K x = 0 := Iff.rfl

/-- Set of complex-balanced positive steady states `Z_+(N, K)`. -/
def ReactionNetwork.complexBalancedEquilibria (K : (S → ℝ) → ↥N.reactions → ℝ) :
    Set (S → ℝ) :=
  {x | (∀ s, 0 < x s) ∧ N.complexRate K x = 0}

theorem ReactionNetwork.complexBalancedEquilibria_def (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.complexBalancedEquilibria K = {x | (∀ s, 0 < x s) ∧ N.complexRate K x = 0} := rfl

@[simp, grind =]
theorem ReactionNetwork.mem_complexBalancedEquilibria_iff
    (K : (S → ℝ) → ↥N.reactions → ℝ) {x : S → ℝ} :
    x ∈ N.complexBalancedEquilibria K ↔ (∀ s, 0 < x s) ∧ N.complexRate K x = 0 := Iff.rfl

/-- Every complex-balanced steady state is a positive steady state: `Z_+(N, K) ⊆ E_+(N, K)`. -/
theorem ReactionNetwork.complexBalancedEquilibria_subset_posEquilibria
    (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.complexBalancedEquilibria K ⊆ N.posEquilibria K := by
  intro x ⟨hx, hcx⟩
  refine ⟨hx, ?_⟩
  rw [ReactionNetwork.speciesRate_def, ReactionNetwork.stoichMap_def, LinearMap.comp_apply]
  change N.mapOfComplexes (N.complexRate K x) = 0
  rw [hcx, map_zero]

/-- **Feinberg's deficiency-zero theorem**: if `δ = 0`, then `E_+(N, K) = Z_+(N, K)` for every
kinetics `K`. -/
theorem ReactionNetwork.posEquilibria_eq_complexBalanced_of_deficiency_zero
    (K : (S → ℝ) → ↥N.reactions → ℝ) (hδ : N.deficiency = 0) :
    N.posEquilibria K = N.complexBalancedEquilibria K := by
  apply Set.Subset.antisymm _ (N.complexBalancedEquilibria_subset_posEquilibria K)
  intro x ⟨hx, hsx⟩
  exact ⟨hx, (N.stoichMap_eq_zero_iff_incidenceMap_eq_zero_of_deficiency_zero hδ (K x)).mp hsx⟩

end RatesAndEquilibria

section Stability
variable {S : Type*} (N : ReactionNetwork S)

/-- Every directional derivative of `N.speciesRate K` belongs to `N.stoichSubspace`. -/
theorem ReactionNetwork.fderiv_speciesRate_mem_stoichSubspace [Finite S]
    (K : (S → ℝ) → ↥N.reactions → ℝ) (x : S → ℝ) (v : S → ℝ) :
    fderiv ℝ (N.speciesRate K) x v ∈ N.stoichSubspace := by
  let _ : Fintype S := Fintype.ofFinite S
  by_cases hd : DifferentiableAt ℝ (N.speciesRate K) x
  · have hclosed : IsClosed (N.stoichSubspace : Set (S → ℝ)) :=
      N.stoichSubspace.isClosed_of_finiteDimensional
    have hlim : Filter.Tendsto
        (fun t : ℝ ↦ t⁻¹ • (N.speciesRate K (x + t • v) - N.speciesRate K x))
        (nhdsWithin 0 {0}ᶜ) (nhds (fderiv ℝ (N.speciesRate K) x v)) := by
      let γ : ℝ → (S → ℝ) := fun t ↦ x + t • v
      have hγ : HasDerivAt γ v 0 := by
        simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
      have hγ0 : γ 0 = x := by simp [γ]
      have hfd : HasFDerivAt (N.speciesRate K) (fderiv ℝ (N.speciesRate K) x) (γ 0) := by
        rw [hγ0]
        exact hd.hasFDerivAt
      have hderiv : HasDerivAt (fun t : ℝ ↦ N.speciesRate K (x + t • v))
          (fderiv ℝ (N.speciesRate K) x v) 0 :=
        hfd.comp_hasDerivAt 0 hγ
      simpa [hasDerivAt_iff_tendsto_slope, slope_def_module, vsub_eq_sub] using
        hderiv.tendsto_slope_zero
    refine hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun t ↦ ?_)
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (N.speciesRate_mem_stoichSubspace K _) (N.speciesRate_mem_stoichSubspace K _))
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]
    exact Submodule.zero_mem _

/-- Restricted Jacobian linear endomorphism `Df(x)|_{S_N} : S_N →ₗ[ℝ] S_N`. -/
noncomputable def ReactionNetwork.stoichJacobian [Fintype S]
    (K : (S → ℝ) → ↥N.reactions → ℝ) (x : S → ℝ) : Module.End ℝ N.stoichSubspace where
  toFun v := ⟨fderiv ℝ (N.speciesRate K) x v.val, N.fderiv_speciesRate_mem_stoichSubspace K x v.val⟩
  map_add' u v := by ext1; simp
  map_smul' c u := by ext1; simp

@[simp]
theorem ReactionNetwork.stoichJacobian_apply_coe [Fintype S]
    (K : (S → ℝ) → ↥N.reactions → ℝ) (x : S → ℝ) (v : N.stoichSubspace) :
    ((N.stoichJacobian K x v : N.stoichSubspace) : S → ℝ) = fderiv ℝ (N.speciesRate K) x v.val :=
  rfl

/-- Linear stability of a steady state within its stoichiometric compatibility class: `f` is
Fréchet differentiable at `x` and every complex eigenvalue of the complexified restricted Jacobian
`Df(x)|_{S_N}` has strictly negative real part. -/
def ReactionNetwork.IsLinearlyStableOnStoich [Fintype S]
    (K : (S → ℝ) → ↥N.reactions → ℝ) (x : S → ℝ) : Prop :=
  DifferentiableAt ℝ (N.speciesRate K) x ∧
    ∀ μ : ℂ, Module.End.HasEigenvalue ((N.stoichJacobian K x).baseChange ℂ) μ → μ.re < 0

theorem ReactionNetwork.isLinearlyStableOnStoich_def [Fintype S]
    (K : (S → ℝ) → ↥N.reactions → ℝ) (x : S → ℝ) :
    N.IsLinearlyStableOnStoich K x =
      (DifferentiableAt ℝ (N.speciesRate K) x ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue ((N.stoichJacobian K x).baseChange ℂ) μ → μ.re < 0) :=
  rfl

private lemma baseChange_smul_id_eq (V : Type*) [AddCommGroup V] [Module ℝ V] (μ : ℝ) :
    (μ • (LinearMap.id : Module.End ℝ V)).baseChange ℂ =
      (μ : ℂ) • (LinearMap.id : Module.End ℂ (ℂ ⊗[ℝ] V)) := by
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_id]
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    change μ • (a ⊗ₜ[ℝ] v) = (μ : ℂ) • (a ⊗ₜ[ℝ] v)
    rw [TensorProduct.smul_tmul', Algebra.smul_def]
    rfl
  | add x y hx hy => simp [map_add, hx, hy]

private lemma hasEigenvalue_smul_id_iff (W : Type*) [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (μ ν : ℂ) :
    Module.End.HasEigenvalue (μ • (LinearMap.id : Module.End ℂ W)) ν ↔ ν = μ := by
  constructor
  · intro h
    rw [Module.End.hasEigenvalue_iff, ne_eq, Submodule.eq_bot_iff] at h
    push Not at h
    obtain ⟨w, hwmem, hwne⟩ := h
    rw [Module.End.mem_eigenspace_iff] at hwmem
    have hzero : (μ - ν) • w = 0 := by
      calc (μ - ν) • w = μ • w - ν • w := sub_smul μ ν w
        _ = (μ • (LinearMap.id : Module.End ℂ W)) w - ν • w := rfl
        _ = ν • w - ν • w := by rw [hwmem]
        _ = 0 := sub_self _
    rcases smul_eq_zero.mp hzero with hsub | hw0
    · exact (sub_eq_zero.mp hsub).symm
    · exact absurd hw0 hwne
  · rintro rfl
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr rfl, hw⟩

/-- On a rank-one reaction network (`dim S_N = 1`), linear stability at `x` is equivalent to
differentiability together with `μ < 0` where `Df(x) v = μ • v` for any nonzero `v ∈ S_N`. -/
theorem ReactionNetwork.isLinearlyStableOnStoich_iff_of_rank_one [Fintype S]
    (hrank : N.rank = 1) (K : (S → ℝ) → ↥N.reactions → ℝ) (x : S → ℝ)
    {v : S → ℝ} (hv_mem : v ∈ N.stoichSubspace) (hv_ne : v ≠ 0)
    {μ : ℝ} (hμ : fderiv ℝ (N.speciesRate K) x v = μ • v) :
    N.IsLinearlyStableOnStoich K x ↔ DifferentiableAt ℝ (N.speciesRate K) x ∧ μ < 0 := by
  have h1 : Module.finrank ℝ N.stoichSubspace = 1 := hrank
  let v₀ : N.stoichSubspace := ⟨v, hv_mem⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv_ne (congrArg Subtype.val h0)
  have hspan : Submodule.span ℝ {v₀} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [h1, finrank_span_singleton hv₀_ne]
  have hjac : N.stoichJacobian K x = μ • (LinearMap.id : Module.End ℝ N.stoichSubspace) := by
    ext1 w
    have hw : w ∈ Submodule.span ℝ {v₀} := hspan ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    apply Subtype.ext
    ext s
    simp only [LinearMap.smul_apply, LinearMap.id_apply, SetLike.val_smul,
      ReactionNetwork.stoichJacobian_apply_coe, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hμ]
    simp [v₀]
  have _inst : Nontrivial (ℂ ⊗[ℝ] N.stoichSubspace) := by
    have hcard : Module.finrank ℂ (ℂ ⊗[ℝ] N.stoichSubspace) = 1 := by
      let e₁ : N.stoichSubspace ≃ₗ[ℝ] ℝ :=
        LinearEquiv.ofFinrankEq _ _ (by simp [h1])
      let e := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) e₁
      let e₂ : (ℂ ⊗[ℝ] N.stoichSubspace) ≃ₗ[ℂ] ℂ :=
        e.trans (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ)
      rw [e₂.finrank_eq, Module.finrank_self]
    exact Module.nontrivial_of_finrank_eq_succ hcard
  simp only [ReactionNetwork.isLinearlyStableOnStoich_def, hjac, baseChange_smul_id_eq]
  constructor
  · rintro ⟨hd, heig⟩
    refine ⟨hd, ?_⟩
    have hroot : Module.End.HasEigenvalue
        ((μ : ℂ) • (LinearMap.id : Module.End ℂ (ℂ ⊗[ℝ] N.stoichSubspace))) (μ : ℂ) :=
      (hasEigenvalue_smul_id_iff _ _ _).mpr rfl
    simpa using heig (μ : ℂ) hroot
  · rintro ⟨hd, hlt⟩
    refine ⟨hd, fun ν hν ↦ ?_⟩
    rw [hasEigenvalue_smul_id_iff] at hν
    subst hν
    simpa using hlt

end Stability

/-! ### 2. Power-Law Kinetics, PL-RDK, Mass-Action Kinetics, and PFF-Equivalence -/

section PowerLawAndMassAction

/-- Power-law kinetics (PLK) on `N`: positive rate constants `k : ↥N.reactions → ℝ` and a real
kinetic order matrix `F : ↥N.reactions → S → ℝ`. -/
@[ext]
structure PowerLawKinetics {S : Type*} (N : ReactionNetwork S) where
  /-- Positive rate constant `k_r > 0` for each reaction `r`. -/
  rateConst : ↥N.reactions → ℝ
  /-- Strict positivity of every rate constant. -/
  rateConst_pos : ∀ r, 0 < rateConst r
  /-- Kinetic order matrix `F_{r, s} ∈ ℝ`. -/
  kineticOrder : ↥N.reactions → S → ℝ

namespace PowerLawKinetics
variable {S : Type*} {N : ReactionNetwork S}

/-- Evaluation of the power-law rate function `K_r(x) = k_r ∏_s x_s^{F_{r,s}}`. -/
noncomputable def rate [Fintype S] (K : PowerLawKinetics N) (x : S → ℝ) (r : ↥N.reactions) : ℝ :=
  K.rateConst r * ∏ s : S, Real.rpow (x s) (K.kineticOrder r s)

theorem rate_def [Fintype S] (K : PowerLawKinetics N) (x : S → ℝ) (r : ↥N.reactions) :
    K.rate x r = K.rateConst r * ∏ s : S, Real.rpow (x s) (K.kineticOrder r s) := rfl

@[simp, grind =]
theorem rate_apply [Fintype S] (K : PowerLawKinetics N) (x : S → ℝ) (r : ↥N.reactions) :
    K.rate x r = K.rateConst r * ∏ s : S, Real.rpow (x s) (K.kineticOrder r s) := rfl

/-- Every power-law reaction rate is strictly positive on `posOrthant S`. -/
theorem rate_pos [Fintype S] (K : PowerLawKinetics N) {x : S → ℝ} (hx : ∀ s, 0 < x s)
    (r : ↥N.reactions) : 0 < K.rate x r := by
  rw [rate_apply]
  exact mul_pos (K.rateConst_pos r) (Finset.prod_pos fun s _ ↦ Real.rpow_pos_of_pos (hx s) _)

/-- On `posOrthant S`, each coordinate rate function `y ↦ K.rate y r` is Fréchet differentiable. -/
theorem differentiableAt_rate [Fintype S] (K : PowerLawKinetics N) {x : S → ℝ}
    (hx : ∀ s, 0 < x s) (r : ↥N.reactions) :
    DifferentiableAt ℝ (fun y ↦ K.rate y r) x := by
  classical
  let term : S → (S → ℝ) → ℝ := fun s y ↦ Real.rpow (y s) (K.kineticOrder r s)
  have hpt : ∀ s : S, DifferentiableAt ℝ (term s) x := by
    intro s
    have hcoord : DifferentiableAt ℝ (fun y : S → ℝ ↦ y s) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s).differentiableAt
    exact hcoord.rpow_const (Or.inl (hx s).ne')
  have hprod : DifferentiableAt ℝ (fun y : S → ℝ ↦ ∏ s : S, term s y) x := by
    have hgen : ∀ u : Finset S, DifferentiableAt ℝ (fun y : S → ℝ ↦ ∏ s ∈ u, term s y) x := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hpt a).mul ih
    exact hgen Finset.univ
  have hmul : DifferentiableAt ℝ (fun y : S → ℝ ↦ K.rateConst r * ∏ s : S, term s y) x :=
    (differentiableAt_const (K.rateConst r)).mul hprod
  simpa [rate_def, term] using hmul

/-- On `posOrthant S`, the species formation rate function `N.speciesRate K.rate` is Fréchet
differentiable. -/
theorem differentiableAt_speciesRate [Fintype S] (K : PowerLawKinetics N) {x : S → ℝ}
    (hx : ∀ s, 0 < x s) : DifferentiableAt ℝ (N.speciesRate K.rate) x := by
  have hK : DifferentiableAt ℝ K.rate x := differentiableAt_pi.mpr (K.differentiableAt_rate hx)
  let fCLM : (↥N.reactions → ℝ) →L[ℝ] (S → ℝ) :=
    ⟨N.stoichMap, N.stoichMap.continuous_of_finiteDimensional⟩
  change DifferentiableAt ℝ (fun y ↦ fCLM (K.rate y)) x
  exact fCLM.differentiableAt.comp x hK

/-- A PLK system has reactant-determined interactions (PL-RDK) if reactions sharing the same
reactant complex have identical kinetic order vectors. -/
def IsReactantDetermined (K : PowerLawKinetics N) : Prop :=
  ∀ r₁ r₂ : ↥N.reactions, r₁.val.1 = r₂.val.1 → K.kineticOrder r₁ = K.kineticOrder r₂

theorem isReactantDetermined_def (K : PowerLawKinetics N) :
    K.IsReactantDetermined =
      (∀ r₁ r₂ : ↥N.reactions, r₁.val.1 = r₂.val.1 → K.kineticOrder r₁ = K.kineticOrder r₂) := rfl

@[simp, grind =]
theorem isReactantDetermined_iff (K : PowerLawKinetics N) :
    K.IsReactantDetermined ↔
      ∀ r₁ r₂ : ↥N.reactions, r₁.val.1 = r₂.val.1 → K.kineticOrder r₁ = K.kineticOrder r₂ := Iff.rfl

/-- Two reactions form a Shinar–Feinberg pair (SF-pair) in species `X` if their kinetic order rows
agree on every species `s ≠ X`. -/
def IsSFPair (K : PowerLawKinetics N) (X : S) (r₁ r₂ : ↥N.reactions) : Prop :=
  ∀ s : S, s ≠ X → K.kineticOrder r₁ s = K.kineticOrder r₂ s

theorem isSFPair_def (K : PowerLawKinetics N) (X : S) (r₁ r₂ : ↥N.reactions) :
    K.IsSFPair X r₁ r₂ = (∀ s : S, s ≠ X → K.kineticOrder r₁ s = K.kineticOrder r₂ s) := rfl

@[simp, grind =]
theorem isSFPair_iff (K : PowerLawKinetics N) (X : S) (r₁ r₂ : ↥N.reactions) :
    K.IsSFPair X r₁ r₂ ↔ ∀ s : S, s ≠ X → K.kineticOrder r₁ s = K.kineticOrder r₂ s := Iff.rfl

/-- Every complex in a cycle-terminal network appears as the reactant complex of some reaction. -/
theorem exists_reaction_of_isCycleTerminal (hct : N.IsCycleTerminal)
    {y : S → ℕ} (hy : y ∈ N.complexes) : ∃ r : ↥N.reactions, r.val.1 = y := by
  have hyr : y ∈ N.reactantComplexes := by
    rwa [N.isCycleTerminal_iff_reactantComplexes_eq.mp hct]
  obtain ⟨y', hy'⟩ := N.mem_reactantComplexes_iff.mp hyr
  exact ⟨⟨(y, y'), hy'⟩, rfl⟩

/-- Kinetic-order subspace `S̃ = span{F_{y'} - F_y | (y, y') ∈ ℛ}` on a cycle-terminal network. -/
noncomputable def kineticSubspace (K : PowerLawKinetics N)
    (hct : N.IsCycleTerminal) : Submodule ℝ (S → ℝ) :=
  Submodule.span ℝ (Set.range fun r : ↥N.reactions ↦
    K.kineticOrder
        (Classical.choose (exists_reaction_of_isCycleTerminal hct
            (N.reactions_subset r.val r.property).2)) -
      K.kineticOrder r)

theorem kineticSubspace_def (K : PowerLawKinetics N) (hct : N.IsCycleTerminal) :
    K.kineticSubspace hct =
      Submodule.span ℝ (Set.range fun r : ↥N.reactions ↦
        K.kineticOrder (Classical.choose
            (exists_reaction_of_isCycleTerminal hct (N.reactions_subset r.val r.property).2)) -
          K.kineticOrder r) := rfl

end PowerLawKinetics

/-- Mass-action kinetics (MAK) on `N`, specified by positive rate constants `k_r > 0`. -/
@[ext]
structure MassActionKinetics {S : Type*} (N : ReactionNetwork S) where
  /-- Positive rate constant `k_r > 0` for each reaction `r`. -/
  rateConst : ↥N.reactions → ℝ
  /-- Strict positivity of every rate constant. -/
  rateConst_pos : ∀ r, 0 < rateConst r

namespace MassActionKinetics
variable {S : Type*} {N : ReactionNetwork S}

/-- View a mass-action kinetics as a power-law kinetics with `F_{r,s} = y_{r,s}`. -/
def toPowerLawKinetics (K : MassActionKinetics N) : PowerLawKinetics N where
  rateConst := K.rateConst
  rateConst_pos := K.rateConst_pos
  kineticOrder r s := (r.val.1 s : ℝ)

@[simp]
theorem toPowerLawKinetics_rateConst (K : MassActionKinetics N) :
    K.toPowerLawKinetics.rateConst = K.rateConst := rfl

@[simp]
theorem toPowerLawKinetics_kineticOrder (K : MassActionKinetics N) (r : ↥N.reactions) (s : S) :
    K.toPowerLawKinetics.kineticOrder r s = (r.val.1 s : ℝ) := rfl

/-- Every mass-action kinetics has reactant-determined kinetic orders. -/
theorem isReactantDetermined (K : MassActionKinetics N) :
    K.toPowerLawKinetics.IsReactantDetermined := by
  intro r₁ r₂ h
  ext s
  simp [h]

/-- Exact monomial formula for mass-action kinetics on `posOrthant S`. -/
theorem rate_eq_prod_pow [Fintype S] (K : MassActionKinetics N) (x : S → ℝ)
    (r : ↥N.reactions) :
    K.toPowerLawKinetics.rate x r = K.rateConst r * ∏ s : S, (x s) ^ (r.val.1 s) := by
  simp only [PowerLawKinetics.rate_apply, toPowerLawKinetics_rateConst,
    toPowerLawKinetics_kineticOrder]
  congr 1
  exact Finset.prod_congr rfl fun s _ ↦ Real.rpow_natCast (x s) (r.val.1 s)

end MassActionKinetics

section PFFEquivalence
variable {S : Type*} (N : ReactionNetwork S)

/-- Two kinetics `K₁, K₂` on `N` are positive function factor equivalent (PFF-equivalent) if
there exists `φ : (S → ℝ) → ℝ` strictly positive on `posOrthant S` such that
`K₁ x r = φ x * K₂ x r` on `posOrthant S`. -/
def ReactionNetwork.ArePffEquivalent (K₁ K₂ : (S → ℝ) → ↥N.reactions → ℝ) : Prop :=
  ∃ φ : (S → ℝ) → ℝ, (∀ x, (∀ s, 0 < x s) → 0 < φ x) ∧
    ∀ x, (∀ s, 0 < x s) → ∀ r, K₁ x r = φ x * K₂ x r

theorem ReactionNetwork.arePffEquivalent_def (K₁ K₂ : (S → ℝ) → ↥N.reactions → ℝ) :
    N.ArePffEquivalent K₁ K₂ =
      (∃ φ : (S → ℝ) → ℝ, (∀ x, (∀ s, 0 < x s) → 0 < φ x) ∧
        ∀ x, (∀ s, 0 < x s) → ∀ r, K₁ x r = φ x * K₂ x r) := rfl

/-- PFF-equivalent kinetics share the same positive steady states. -/
theorem ReactionNetwork.posEquilibria_eq_of_arePffEquivalent
    {K₁ K₂ : (S → ℝ) → ↥N.reactions → ℝ} (hpff : N.ArePffEquivalent K₁ K₂) :
    N.posEquilibria K₁ = N.posEquilibria K₂ := by
  obtain ⟨φ, hφ_pos, hφ_eq⟩ := hpff
  ext x
  simp only [ReactionNetwork.mem_posEquilibria_iff]
  constructor <;> rintro ⟨hx, hrate⟩ <;> refine ⟨hx, ?_⟩
  · have hK : K₁ x = φ x • K₂ x := funext (hφ_eq x hx)
    rw [ReactionNetwork.speciesRate_def, hK, map_smul, smul_eq_zero] at hrate
    exact hrate.resolve_left (hφ_pos x hx).ne'
  · have hK : K₁ x = φ x • K₂ x := funext (hφ_eq x hx)
    rw [ReactionNetwork.speciesRate_def, hK, map_smul, ← ReactionNetwork.speciesRate_def,
      hrate, smul_zero]

/-- PFF-equivalent kinetics share the same complex-balanced steady states. -/
theorem ReactionNetwork.complexBalancedEquilibria_eq_of_arePffEquivalent
    {K₁ K₂ : (S → ℝ) → ↥N.reactions → ℝ} (hpff : N.ArePffEquivalent K₁ K₂) :
    N.complexBalancedEquilibria K₁ = N.complexBalancedEquilibria K₂ := by
  obtain ⟨φ, hφ_pos, hφ_eq⟩ := hpff
  ext x
  simp only [ReactionNetwork.mem_complexBalancedEquilibria_iff]
  constructor <;> rintro ⟨hx, hrate⟩ <;> refine ⟨hx, ?_⟩
  · have hK : K₁ x = φ x • K₂ x := funext (hφ_eq x hx)
    rw [ReactionNetwork.complexRate_def, hK, map_smul, smul_eq_zero] at hrate
    exact hrate.resolve_left (hφ_pos x hx).ne'
  · have hK : K₁ x = φ x • K₂ x := funext (hφ_eq x hx)
    rw [ReactionNetwork.complexRate_def, hK, map_smul, ← ReactionNetwork.complexRate_def,
      hrate, smul_zero]

private lemma hasEigenvalue_smul_pos_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Module.End ℂ W) {c : ℝ} (hc : 0 < c) (μ : ℂ) :
    Module.End.HasEigenvalue ((c : ℂ) • T) μ ↔ Module.End.HasEigenvalue T ((c⁻¹ : ℂ) * μ) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsub : ((c : ℂ) • T).eigenspace μ = T.eigenspace ((c⁻¹ : ℂ) * μ) := by
    ext w
    simp only [Module.End.mem_eigenspace_iff, LinearMap.smul_apply]
    constructor
    · intro h
      have h1 := congrArg ((c⁻¹ : ℂ) • ·) h
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
      simpa [smul_smul] using h1
    · intro h
      have h1 := congrArg ((c : ℂ) • ·) h
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at h1
      exact h1
  simp only [Module.End.hasEigenvalue_iff]
  rw [hsub]

/-- Differentiable positive function factor equivalence preserves linear stability at every
positive steady state. -/
theorem ReactionNetwork.isLinearlyStableOnStoich_iff_of_pff_factor [Fintype S]
    {K₁ K₂ : (S → ℝ) → ↥N.reactions → ℝ} {φ : (S → ℝ) → ℝ}
    (hφ_pos : ∀ x, (∀ s, 0 < x s) → 0 < φ x)
    (hφ_eq : ∀ x, (∀ s, 0 < x s) → ∀ r, K₁ x r = φ x * K₂ x r)
    {x : S → ℝ} (hx : x ∈ N.posEquilibria K₂)
    (hφ_diff : DifferentiableAt ℝ φ x) (hK2_diff : DifferentiableAt ℝ (N.speciesRate K₂) x) :
    N.IsLinearlyStableOnStoich K₁ x ↔ N.IsLinearlyStableOnStoich K₂ x := by
  have heq : N.speciesRate K₁ =ᶠ[nhds x] fun y ↦ φ y • N.speciesRate K₂ y := by
    filter_upwards [(isOpen_posOrthant S).mem_nhds hx.1] with y hy
    have hK : K₁ y = φ y • K₂ y := funext (hφ_eq y hy)
    rw [ReactionNetwork.speciesRate_def, hK, map_smul, ← ReactionNetwork.speciesRate_def]
  have hderiv : HasFDerivAt (N.speciesRate K₁)
      (φ x • fderiv ℝ (N.speciesRate K₂) x) x := by
    let f₂ : (S → ℝ) → (S → ℝ) := N.speciesRate K₂
    have hmul := hφ_diff.hasFDerivAt.smul (hK2_diff.hasFDerivAt : HasFDerivAt f₂ _ x)
    have hmul' : HasFDerivAt (fun y ↦ φ y • N.speciesRate K₂ y)
        (φ x • fderiv ℝ (N.speciesRate K₂) x) x := by
      simpa [f₂, hx.2] using hmul
    exact hmul'.congr_of_eventuallyEq heq
  have hK1_diff : DifferentiableAt ℝ (N.speciesRate K₁) x := hderiv.differentiableAt
  have hfd : fderiv ℝ (N.speciesRate K₁) x = φ x • fderiv ℝ (N.speciesRate K₂) x :=
    hderiv.fderiv
  have hjac : N.stoichJacobian K₁ x = φ x • N.stoichJacobian K₂ x := by
    ext1 v
    apply Subtype.ext
    ext s
    simp [ReactionNetwork.stoichJacobian_apply_coe, hfd]
  simp only [ReactionNetwork.isLinearlyStableOnStoich_def, hK1_diff, hK2_diff, true_and, hjac]
  have hbc : ((φ x • N.stoichJacobian K₂ x).baseChange ℂ) =
      (φ x : ℂ) • (N.stoichJacobian K₂ x).baseChange ℂ := by
    rw [LinearMap.baseChange_smul]
    apply LinearMap.ext
    intro z
    exact (IsScalarTower.algebraMap_smul ℂ (φ x) _).symm
  rw [hbc]
  have hφc : 0 < φ x := hφ_pos x hx.1
  constructor
  · intro h μ hμ
    have hμ' : Module.End.HasEigenvalue ((φ x : ℂ) • (N.stoichJacobian K₂ x).baseChange ℂ)
        ((φ x : ℂ) * μ) := by
      rw [hasEigenvalue_smul_pos_iff _ hφc]
      have hc0 : (φ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφc.ne'
      simpa [← mul_assoc, inv_mul_cancel₀ hc0] using hμ
    have hre := h ((φ x : ℂ) * μ) hμ'
    have hre' : φ x * μ.re < 0 := by simpa using hre
    exact neg_pos.mp ((mul_pos_iff_of_pos_left hφc).mp (by simpa using neg_pos.mpr hre'))
  · intro h μ hμ
    rw [hasEigenvalue_smul_pos_iff _ hφc] at hμ
    have hre := h _ hμ
    have hre' : (φ x)⁻¹ * μ.re < 0 := by simpa using hre
    have hinv : 0 < (φ x)⁻¹ := inv_pos.mpr hφc
    exact neg_pos.mp ((mul_pos_iff_of_pos_left hinv).mp (by simpa using neg_pos.mpr hre'))

end PFFEquivalence

end PowerLawAndMassAction

/-! ### 3. Absolute Concentration Robustness (ACR) -/

section ACR
variable {S : Type*} (N : ReactionNetwork S)

/-- Absolute concentration robustness (ACR) in species `X`: `E_+(N, K)` is nonempty and all
positive steady states share the same `X`-coordinate. -/
def ReactionNetwork.HasACR (K : (S → ℝ) → ↥N.reactions → ℝ) (X : S) : Prop :=
  (N.posEquilibria K).Nonempty ∧
    ∀ x ∈ N.posEquilibria K, ∀ y ∈ N.posEquilibria K, x X = y X

theorem ReactionNetwork.hasACR_def (K : (S → ℝ) → ↥N.reactions → ℝ) (X : S) :
    N.HasACR K X =
      ((N.posEquilibria K).Nonempty ∧
        ∀ x ∈ N.posEquilibria K, ∀ y ∈ N.posEquilibria K, x X = y X) := rfl

@[simp, grind =]
theorem ReactionNetwork.hasACR_iff (K : (S → ℝ) → ↥N.reactions → ℝ) (X : S) :
    N.HasACR K X ↔
      (N.posEquilibria K).Nonempty ∧
        ∀ x ∈ N.posEquilibria K, ∀ y ∈ N.posEquilibria K, x X = y X := Iff.rfl

/-- Stable ACR in species `X`: ACR in `X` and every positive steady state is linearly stable on
the stoichiometric subspace. -/
def ReactionNetwork.HasStableACR [Fintype S] (K : (S → ℝ) → ↥N.reactions → ℝ) (X : S) :
    Prop :=
  N.HasACR K X ∧ ∀ x ∈ N.posEquilibria K, N.IsLinearlyStableOnStoich K x

theorem ReactionNetwork.hasStableACR_def [Fintype S] (K : (S → ℝ) → ↥N.reactions → ℝ)
    (X : S) :
    N.HasStableACR K X =
      (N.HasACR K X ∧ ∀ x ∈ N.posEquilibria K, N.IsLinearlyStableOnStoich K x) := rfl

@[simp, grind =]
theorem ReactionNetwork.hasStableACR_iff [Fintype S] (K : (S → ℝ) → ↥N.reactions → ℝ)
    (X : S) :
    N.HasStableACR K X ↔
      N.HasACR K X ∧ ∀ x ∈ N.posEquilibria K, N.IsLinearlyStableOnStoich K x := Iff.rfl

/-- Set of ACR species of `(N, K)`. -/
def ReactionNetwork.acrSpecies (K : (S → ℝ) → ↥N.reactions → ℝ) : Set S :=
  {X | N.HasACR K X}

@[simp]
theorem ReactionNetwork.mem_acrSpecies_iff (K : (S → ℝ) → ↥N.reactions → ℝ) (X : S) :
    X ∈ N.acrSpecies K ↔ N.HasACR K X := Iff.rfl

/-- Number of ACR species `m_ACR` of `(N, K)`. -/
noncomputable def ReactionNetwork.numACRSpecies [Fintype S]
    (K : (S → ℝ) → ↥N.reactions → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun X ↦ N.HasACR K X).card

theorem ReactionNetwork.numACRSpecies_def [Fintype S] (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.numACRSpecies K = @Finset.card S
      (@Finset.filter S (fun X ↦ N.HasACR K X) (Classical.decPred _) Finset.univ) := rfl

/-- The number of ACR species never exceeds the total number of species. -/
theorem ReactionNetwork.numACRSpecies_le_numSpecies [Fintype S]
    (K : (S → ℝ) → ↥N.reactions → ℝ) :
    N.numACRSpecies K ≤ N.numSpecies := by
  classical
  rw [ReactionNetwork.numACRSpecies_def, ReactionNetwork.numSpecies_def]
  exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) le_rfl

end ACR
end Dynamics
