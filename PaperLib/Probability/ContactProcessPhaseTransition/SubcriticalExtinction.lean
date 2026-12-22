module

public import PaperLib.Probability.ContactProcessPhaseTransition.FiniteSemigroup
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Expected-Mass Subcritical Decay, Finite Exhaustion, and Connected Critical Invariance

On an arbitrary simple graph $G = (V, E)$, this module defines `ProbabilityTheory.infectedMassObs`,
finite-exhaustion contact survival `ProbabilityTheory.exhaustionSurvProb` and
`ProbabilityTheory.contactTheta`, vertex forms `ProbabilityTheory.exhaustionSurvProbVert` and
`ProbabilityTheory.contactThetaVert`, and critical rate `ProbabilityTheory.contactCritRate`.

## Main declarations
* `ProbabilityTheory.infectedMassObs`, `ProbabilityTheory.finiteSubgraphSurv`,
  `ProbabilityTheory.exhaustionSurvProb`, `ProbabilityTheory.contactTheta`,
  `ProbabilityTheory.exhaustionSurvProbVert`, `ProbabilityTheory.contactThetaVert`,
  `ProbabilityTheory.contactCritRate`.
* `ProbabilityTheory.exhaustionSurvProb_eq_contactSemigroup`,
  `ProbabilityTheory.contactTheta_eq_zero_of_finite`,
  `ProbabilityTheory.contactCritRate_eq_top_of_finite`,
  `SimpleGraph.Hom.exhaustionSurvProb_le_of_injective`,
  `SimpleGraph.Hom.contactTheta_le_of_injective`, `SimpleGraph.Iso.contactTheta_eq`,
  `SimpleGraph.Iso.contactCritRate_eq`, `ProbabilityTheory.contactTheta_union_le`,
  `ProbabilityTheory.tendsto_exhaustionSurvProb_atTop`.
* `ProbabilityTheory.contactGenerator_infectedMassObs_le`,
  `ProbabilityTheory.contactSemigroup_infectedMassObs_le`,
  `ProbabilityTheory.integrableOn_contactSemigroup_infectedMassObs_Ioi`,
  `ProbabilityTheory.integral_contactSemigroup_infectedMassObs_Ioi_le`,
  `ProbabilityTheory.exhaustionSurvProb_le_card_mul_exp`,
  `ProbabilityTheory.contactTheta_eq_zero_of_neighborSet_ncard_le`,
  `ProbabilityTheory.le_contactCritRate_of_neighborSet_ncard_le`,
  `ProbabilityTheory.le_contactCritRate_of_degree_le`,
  `SimpleGraph.IsRegularOfDegree.le_contactCritRate`.
* `SimpleGraph.Walk.le_exhaustionSurvProbVert`, `SimpleGraph.Walk.le_contactThetaVert`,
  `SimpleGraph.Connected.contactThetaVert_pos_iff`, `SimpleGraph.Connected.contactCritRate_eq`,
  `ProbabilityTheory.contactThetaVert_eq_zero_of_lt_contactCritRate`,
  `ProbabilityTheory.contactThetaVert_pos_of_contactCritRate_lt`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology
namespace ProbabilityTheory
section InfectedMass
variable {W : Type*}
/-- Infected mass observable $\mathcal{N}_W(\xi) = \lvert \xi \rvert$ on `Finset W`. -/
def infectedMassObs (ξ : Finset W) : ℝ := (ξ.card : ℝ)

/-- Evaluation formula `infectedMassObs ξ = (ξ.card : ℝ)`. -/
@[simp, grind =] theorem infectedMassObs_apply (ξ : Finset W) :
    infectedMassObs ξ = (ξ.card : ℝ) := rfl

/-- The infected mass observable vanishes on the empty set `∅`. -/
theorem infectedMassObs_empty : infectedMassObs (∅ : Finset W) = 0 := by simp

/-- Nonnegativity `0 ≤ infectedMassObs ξ` for every finite subset `ξ`. -/
theorem infectedMassObs_nonneg (ξ : Finset W) : 0 ≤ infectedMassObs ξ := Nat.cast_nonneg ξ.card

/-- Inclusion monotonicity of `infectedMassObs`. -/
theorem infectedMassObs_mono : Monotone (infectedMassObs (W := W)) := fun _ _ h ↦
  Nat.cast_le.mpr (Finset.card_le_card h)

/-- Pointwise domination $\mathbf{1}_{\mathrm{surv}}(\xi) \le \mathcal{N}_W(\xi)$. -/
theorem contactSurvObs_le_infectedMassObs (ξ : Finset W) :
    contactSurvObs ξ ≤ infectedMassObs ξ := by
  by_cases hξ : ξ.Nonempty
  · rw [contactSurvObs_of_nonempty hξ, infectedMassObs_apply]
    exact_mod_cast Finset.one_le_card.mpr hξ
  · rw [Finset.not_nonempty_iff_eq_empty.mp hξ, contactSurvObs_empty, infectedMassObs_empty]

/-- Union subadditivity of `infectedMassObs`. -/
theorem infectedMassObs_union_le [DecidableEq W] (ξ₁ ξ₂ : Finset W) :
    infectedMassObs (ξ₁ ∪ ξ₂) ≤ infectedMassObs ξ₁ + infectedMassObs ξ₂ := by
  simp only [infectedMassObs_apply]; exact_mod_cast Finset.card_union_le ξ₁ ξ₂
end InfectedMass
section Definitions
variable {V : Type*}
/-- Finite-subgraph contact survival $(P_t^{G[F], \lambda}\mathbf{1}_{\mathrm{surv}})(A)$. -/
def finiteSubgraphSurv (G : SimpleGraph V) (rate t : ℝ) (F A : Finset V) : ℝ :=
  @contactSemigroup ↥(F : Set V) F.fintypeCoeSort (G.induce (F : Set V)) rate t contactSurvObs
    (@restrictFinset V (F : Set V) F.fintypeCoeSort A)

/-- Definitional unfolding of `finiteSubgraphSurv G rate t F A`. -/
theorem finiteSubgraphSurv_def (G : SimpleGraph V) (rate t : ℝ) (F A : Finset V) :
    finiteSubgraphSurv G rate t F A =
      @contactSemigroup ↥(F : Set V) F.fintypeCoeSort (G.induce (F : Set V)) rate t contactSurvObs
        (@restrictFinset V (F : Set V) F.fintypeCoeSort A) := rfl

/-- At time $t = 0$, `finiteSubgraphSurv G rate 0 F A` equals `contactSurvObs A` whenever
`A ⊆ F`. -/
@[simp] theorem finiteSubgraphSurv_zero (G : SimpleGraph V) (rate : ℝ) {F A : Finset V}
    (hAF : A ⊆ F) : finiteSubgraphSurv G rate 0 F A = contactSurvObs A := by
  let : Fintype ↥(F : Set V) := F.fintypeCoeSort
  change contactSemigroup (G.induce (F : Set V)) rate 0 contactSurvObs
    (restrictFinset (F : Set V) A) = contactSurvObs A
  rw [contactSemigroup_zero]
  by_cases hA : A.Nonempty
  · obtain ⟨x, hx⟩ := hA; rw [contactSurvObs_of_nonempty ⟨⟨x, hAF hx⟩, mem_restrictFinset.mpr hx⟩,
      contactSurvObs_of_nonempty ⟨x, hx⟩]
  · have hem : restrictFinset (F : Set V) A = ∅ := by
      ext ⟨x, _⟩; simp [Finset.not_nonempty_iff_eq_empty.mp hA]
    rw [hem, Finset.not_nonempty_iff_eq_empty.mp hA, contactSurvObs_empty, contactSurvObs_empty]

/-- Starting from the empty set `∅`, `finiteSubgraphSurv G rate t F ∅` vanishes identically. -/
@[simp] theorem finiteSubgraphSurv_empty (G : SimpleGraph V) (rate t : ℝ) (F : Finset V) :
    finiteSubgraphSurv G rate t F ∅ = 0 := by
  let : Fintype ↥(F : Set V) := F.fintypeCoeSort
  change contactSemigroup (G.induce (F : Set V)) rate t contactSurvObs
    (restrictFinset (F : Set V) ∅) = 0
  rw [restrictFinset_empty, contactSemigroup_empty, contactSurvObs_empty]

/-- Exhaustion contact survival probability $s_t^{\mathrm{cp}}(G, \lambda, A)$ on `G`. -/
def exhaustionSurvProb (G : SimpleGraph V) (rate t : ℝ) (A : Finset V) : ℝ :=
  sSup ((fun F : Finset V ↦ finiteSubgraphSurv G rate t F A) '' {F : Finset V | A ⊆ F})

/-- Definitional supremum formula for `exhaustionSurvProb G rate t A`. -/
theorem exhaustionSurvProb_def (G : SimpleGraph V) (rate t : ℝ) (A : Finset V) :
    exhaustionSurvProb G rate t A =
      sSup ((fun F : Finset V ↦ finiteSubgraphSurv G rate t F A) '' {F : Finset V | A ⊆ F}) := rfl

/-- Asymptotic contact survival probability $\theta_G^{\mathrm{cp}}(\lambda, A)$ on `G`. -/
def contactTheta (G : SimpleGraph V) (rate : ℝ) (A : Finset V) : ℝ :=
  sInf ((fun t : ℝ ↦ exhaustionSurvProb G rate t A) '' Set.Ici 0)

/-- Definitional infimum formula for `contactTheta G rate A`. -/
theorem contactTheta_def (G : SimpleGraph V) (rate : ℝ) (A : Finset V) :
    contactTheta G rate A = sInf ((fun t : ℝ ↦ exhaustionSurvProb G rate t A) '' Set.Ici 0) := rfl

/-- Single-vertex exhaustion survival probability $s_t^{\mathrm{cp}}(G, \lambda, v)$. -/
def exhaustionSurvProbVert (G : SimpleGraph V) (rate t : ℝ) (v : V) : ℝ :=
  exhaustionSurvProb G rate t {v}

/-- Unfolding `exhaustionSurvProbVert G rate t v = exhaustionSurvProb G rate t {v}`. -/
@[simp, grind =] theorem exhaustionSurvProbVert_apply (G : SimpleGraph V) (rate t : ℝ) (v : V) :
    exhaustionSurvProbVert G rate t v = exhaustionSurvProb G rate t {v} := rfl

/-- Single-vertex asymptotic contact survival probability $\theta_G^{\mathrm{cp}}(\lambda, v)$. -/
def contactThetaVert (G : SimpleGraph V) (rate : ℝ) (v : V) : ℝ := contactTheta G rate {v}

/-- Unfolding `contactThetaVert G rate v = contactTheta G rate {v}`. -/
@[simp, grind =] theorem contactThetaVert_apply (G : SimpleGraph V) (rate : ℝ) (v : V) :
    contactThetaVert G rate v = contactTheta G rate {v} := rfl

/-- Critical infection rate $\lambda_c^{\mathrm{cp}}(G, v) \in [0, \infty]$. -/
def contactCritRate (G : SimpleGraph V) (v : V) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {rate : ℝ | 0 ≤ rate ∧ 0 < contactThetaVert G rate v})

/-- Definitional infimum formula for `contactCritRate G v`. -/
theorem contactCritRate_def (G : SimpleGraph V) (v : V) :
    contactCritRate G v =
      sInf (ENNReal.ofReal '' {rate : ℝ | 0 ≤ rate ∧ 0 < contactThetaVert G rate v}) := rfl
end Definitions
section ExhaustionProperties
variable {V W : Type*}
private theorem finiteSubgraphSurv_le_one (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (F A : Finset V) : finiteSubgraphSurv G rate t F A ≤ 1 := by
  let : Fintype ↥(F : Set V) := F.fintypeCoeSort
  exact contactSemigroup_contactSurvObs_le_one (G.induce (F : Set V)) rate ht _

private theorem finiteSubgraphSurv_image_nonempty (G : SimpleGraph V) (rate t : ℝ)
    (A : Finset V) :
    ((fun F : Finset V ↦ finiteSubgraphSurv G rate t F A) '' {F : Finset V | A ⊆ F}).Nonempty :=
  ⟨finiteSubgraphSurv G rate t A A, A, Finset.Subset.refl A, rfl⟩

private theorem finiteSubgraphSurv_image_bddAbove (G : SimpleGraph V) (rate : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (A : Finset V) :
    BddAbove ((fun F : Finset V ↦ finiteSubgraphSurv G rate t F A) '' {F : Finset V | A ⊆ F}) :=
  ⟨1, by rintro _ ⟨F, -, rfl⟩; exact finiteSubgraphSurv_le_one G rate ht F A⟩

/-- Monotonicity of `finiteSubgraphSurv` in $F_1 \subseteq F_2$ containing $A$ for $t \ge 0$. -/
theorem finiteSubgraphSurv_mono_finset (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {A F₁ F₂ : Finset V} (hAF : A ⊆ F₁) (hF : F₁ ⊆ F₂) :
    finiteSubgraphSurv G rate t F₁ A ≤ finiteSubgraphSurv G rate t F₂ A := by
  let : Fintype ↥(F₁ : Set V) := F₁.fintypeCoeSort
  let : Fintype ↥(F₂ : Set V) := F₂.fintypeCoeSort
  let φ : G.induce (F₁ : Set V) →g G.induce (F₂ : Set V) :=
    { toFun := fun x ↦ ⟨x.val, hF x.property⟩, map_rel' := fun {_ _} h ↦ h }
  have hφ : Function.Injective φ :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := (· ∈ (F₂ : Set V)))) h)
  have hmap : (restrictFinset (F₁ : Set V) A).map ⟨φ, hφ⟩ = restrictFinset (F₂ : Set V) A := by
    ext ⟨y, hy⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_restrictFinset, Subtype.ext_iff, φ]
    exact ⟨fun ⟨⟨_, _⟩, hxA, hxy⟩ ↦ hxy ▸ hxA, fun hyA ↦ ⟨⟨y, hAF hyA⟩, hyA, rfl⟩⟩
  simpa [finiteSubgraphSurv_def, hmap] using
    φ.contactSemigroup_contactSurvObs_le_of_injective hφ rate ht (restrictFinset (F₁ : Set V) A)

/-- Any finite window `F` containing `A` lower-bounds `exhaustionSurvProb G rate t A` for
$t \ge 0$. -/
theorem le_exhaustionSurvProb (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {F A : Finset V} (hAF : A ⊆ F) :
    finiteSubgraphSurv G rate t F A ≤ exhaustionSurvProb G rate t A :=
  le_csSup (finiteSubgraphSurv_image_bddAbove G rate ht A) ⟨F, hAF, rfl⟩

/-- Upper-bound characterization of `exhaustionSurvProb G rate t A ≤ c` in terms of all finite
windows `F ⊇ A` for $t \ge 0$. -/
theorem exhaustionSurvProb_le_iff (G : SimpleGraph V) (rate : ℝ) {t c : ℝ} (ht : 0 ≤ t)
    (A : Finset V) : exhaustionSurvProb G rate t A ≤ c ↔
      ∀ F : Finset V, A ⊆ F → finiteSubgraphSurv G rate t F A ≤ c := by
  rw [exhaustionSurvProb_def, csSup_le_iff (finiteSubgraphSurv_image_bddAbove G rate ht A)
    (finiteSubgraphSurv_image_nonempty G rate t A)]
  refine ⟨fun h F hAF ↦ h _ (Set.mem_image_of_mem _ hAF), ?_⟩
  rintro h _ ⟨F, hAF, rfl⟩; exact h F hAF

/-- Nonnegativity $0 \le s_t^{\mathrm{cp}}(G, \lambda, A)$ for $t \ge 0$. -/
theorem exhaustionSurvProb_nonneg (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset V) : 0 ≤ exhaustionSurvProb G rate t A := by
  let : Fintype ↥(A : Set V) := A.fintypeCoeSort
  exact (contactSemigroup_contactSurvObs_nonneg (G.induce (A : Set V)) rate ht _).trans
    (le_exhaustionSurvProb G rate ht (Finset.Subset.refl A))

/-- Upper bound $s_t^{\mathrm{cp}}(G, \lambda, A) \le 1$ for $t \ge 0$. -/
theorem exhaustionSurvProb_le_one (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset V) : exhaustionSurvProb G rate t A ≤ 1 :=
  (exhaustionSurvProb_le_iff G rate ht A).mpr fun F _ ↦ finiteSubgraphSurv_le_one G rate ht F A

/-- Starting from `∅`, `exhaustionSurvProb G rate t ∅ = 0` for all $t \ge 0$. -/
@[simp] theorem exhaustionSurvProb_empty (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    exhaustionSurvProb G rate t ∅ = 0 :=
  le_antisymm ((exhaustionSurvProb_le_iff G rate ht ∅).mpr fun F _ ↦ by simp)
    (exhaustionSurvProb_nonneg G rate ht ∅)

/-- At time $t = 0$, `exhaustionSurvProb G rate 0 A` equals `contactSurvObs A`. -/
@[simp] theorem exhaustionSurvProb_zero (G : SimpleGraph V) (rate : ℝ) (A : Finset V) :
    exhaustionSurvProb G rate 0 A = contactSurvObs A := by
  refine le_antisymm ((exhaustionSurvProb_le_iff G rate le_rfl A).mpr fun F hAF ↦
    (finiteSubgraphSurv_zero G rate hAF).le) ?_
  simpa [finiteSubgraphSurv_zero G rate (Finset.Subset.refl A)] using
    le_exhaustionSurvProb G rate le_rfl (Finset.Subset.refl A)

private theorem exhaustionSurvProb_image_nonempty (G : SimpleGraph V) (rate : ℝ) (A : Finset V) :
    ((fun t : ℝ ↦ exhaustionSurvProb G rate t A) '' Set.Ici 0).Nonempty :=
  ⟨exhaustionSurvProb G rate 0 A, 0, le_rfl, rfl⟩

private theorem exhaustionSurvProb_image_bddBelow (G : SimpleGraph V) (rate : ℝ) (A : Finset V) :
    BddBelow ((fun t : ℝ ↦ exhaustionSurvProb G rate t A) '' Set.Ici 0) :=
  ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact exhaustionSurvProb_nonneg G rate ht A⟩

/-- Asymptotic survival `contactTheta G rate A` never exceeds `exhaustionSurvProb G rate t A`
at any time $t \ge 0$. -/
theorem contactTheta_le_exhaustionSurvProb (G : SimpleGraph V) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset V) : contactTheta G rate A ≤ exhaustionSurvProb G rate t A :=
  csInf_le (exhaustionSurvProb_image_bddBelow G rate A) ⟨t, ht, rfl⟩

/-- Lower-bound characterization `c ≤ contactTheta G rate A` via uniform bounds on
`exhaustionSurvProb G rate t A` for all $t \ge 0$. -/
theorem le_contactTheta_iff (G : SimpleGraph V) (rate c : ℝ) (A : Finset V) :
    c ≤ contactTheta G rate A ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → c ≤ exhaustionSurvProb G rate t A := by
  rw [contactTheta_def, le_csInf_iff (exhaustionSurvProb_image_bddBelow G rate A)
    (exhaustionSurvProb_image_nonempty G rate A)]
  refine ⟨fun h t ht ↦ h _ (Set.mem_image_of_mem _ ht), ?_⟩
  rintro h _ ⟨t, ht, rfl⟩; exact h ht

/-- Nonnegativity $0 \le \theta_G^{\mathrm{cp}}(\lambda, A)$. -/
theorem contactTheta_nonneg (G : SimpleGraph V) (rate : ℝ) (A : Finset V) :
    0 ≤ contactTheta G rate A :=
  (le_contactTheta_iff G rate 0 A).mpr fun _ ht ↦ exhaustionSurvProb_nonneg G rate ht A

/-- Upper bound $\theta_G^{\mathrm{cp}}(\lambda, A) \le 1$. -/
theorem contactTheta_le_one (G : SimpleGraph V) (rate : ℝ) (A : Finset V) :
    contactTheta G rate A ≤ 1 :=
  (contactTheta_le_exhaustionSurvProb G rate le_rfl A).trans
    (exhaustionSurvProb_le_one G rate le_rfl A)

/-- Asymptotic contact survival from the empty set vanishes: `contactTheta G rate ∅ = 0`. -/
@[simp] theorem contactTheta_empty (G : SimpleGraph V) (rate : ℝ) :
    contactTheta G rate ∅ = 0 :=
  le_antisymm ((contactTheta_le_exhaustionSurvProb G rate le_rfl ∅).trans_eq
    (exhaustionSurvProb_empty G rate le_rfl)) (contactTheta_nonneg G rate ∅)

/-- Finite-graph consistency: when `V` is finite, $s_t^{\mathrm{cp}}(G, \lambda, A) =
(P_t^{G, \lambda} \mathbf{1}_{\mathrm{surv}})(A)$ for all $t \ge 0$. -/
theorem exhaustionSurvProb_eq_contactSemigroup [Fintype V] (G : SimpleGraph V) (rate : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (A : Finset V) :
    exhaustionSurvProb G rate t A = contactSemigroup G rate t contactSurvObs A := by
  let U : Set V := ((Finset.univ : Finset V) : Set V)
  let : Fintype ↥U := (Finset.univ : Finset V).fintypeCoeSort
  let e : G.induce U ≃g G :=
    { toEquiv := { toFun := Subtype.val, invFun := fun v ↦ ⟨v, Finset.mem_coe.2 (Finset.mem_univ v)⟩
                   left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }, map_rel_iff' := Iff.rfl }
  have hsurv (η : Finset ↥U) :
      contactSurvObs (η.map e.toEquiv.toEmbedding) = contactSurvObs η := by
    by_cases h : η.Nonempty
    · rw [contactSurvObs_of_nonempty h.map, contactSurvObs_of_nonempty h]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hmap : (restrictFinset U A).map e.toEquiv.toEmbedding = A := by
    ext x; simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_restrictFinset, e]
    exact ⟨fun ⟨⟨y, _⟩, hyA, hyx⟩ ↦ hyx ▸ hyA,
      fun hxA ↦ ⟨⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩, hxA, rfl⟩⟩
  have huniv : finiteSubgraphSurv G rate t Finset.univ A =
      contactSemigroup G rate t contactSurvObs A := by
    calc finiteSubgraphSurv G rate t Finset.univ A
        = contactSemigroup (G.induce U) rate t
            (fun η ↦ contactSurvObs (η.map e.toEquiv.toEmbedding)) (restrictFinset U A) := by
            simp only [hsurv]; rfl
      _ = contactSemigroup G rate t contactSurvObs A := by rw [e.contactSemigroup_eq, hmap]
  refine le_antisymm ((exhaustionSurvProb_le_iff G rate ht A).mpr fun F hAF ↦
    (finiteSubgraphSurv_mono_finset G rate ht hAF (Finset.subset_univ F)).trans_eq huniv)
    (huniv ▸ le_exhaustionSurvProb G rate ht (Finset.subset_univ A))

/-- Finite-graph asymptotic extinction: when `V` is finite,
$\theta_G^{\mathrm{cp}}(\lambda, A) = 0$. -/
theorem contactTheta_eq_zero_of_finite [Finite V] (G : SimpleGraph V) (rate : ℝ)
    (A : Finset V) : contactTheta G rate A = 0 := by
  let : Fintype V := Fintype.ofFinite V
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (contactTheta_nonneg G rate A)
  rw [zero_add]
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_contactSemigroup_contactSurvObs_atTop G rate A).eventually (ge_mem_nhds hε))
  exact (contactTheta_le_exhaustionSurvProb G rate (le_max_right t₀ 0) A).trans <|
    (exhaustionSurvProb_eq_contactSemigroup G rate (le_max_right t₀ 0) A).trans_le
      (ht₀ (max t₀ 0) (le_max_left t₀ 0))

/-- Finite-graph critical rate: when `V` is finite, $\lambda_c^{\mathrm{cp}}(G, v) = \infty$. -/
theorem contactCritRate_eq_top_of_finite [Finite V] (G : SimpleGraph V) (v : V) :
    contactCritRate G v = ⊤ := by
  rw [contactCritRate_def]
  have hem : ENNReal.ofReal '' {rate : ℝ | 0 ≤ rate ∧ 0 < contactThetaVert G rate v} = ∅ := by
    ext x; simp [contactTheta_eq_zero_of_finite]
  rw [hem, sInf_empty]

/-- Time-antitonicity of $t \mapsto s_t^{\mathrm{cp}}(G, \lambda, A)$ on $[0, \infty)$. -/
theorem exhaustionSurvProb_anti (G : SimpleGraph V) (rate : ℝ) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (A : Finset V) :
    exhaustionSurvProb G rate t₂ A ≤ exhaustionSurvProb G rate t₁ A := by
  refine (exhaustionSurvProb_le_iff G rate (ht₁.trans ht₁₂) A).mpr fun F hAF ↦ ?_
  let : Fintype ↥(F : Set V) := F.fintypeCoeSort
  exact (contactSemigroup_contactSurvObs_anti (G.induce (F : Set V)) rate ht₁ ht₁₂ _).trans
    (le_exhaustionSurvProb G rate ht₁ hAF)

/-- Convergence $\lim_{t \to \infty} s_t^{\mathrm{cp}}(G, \lambda, A) =
\theta_G^{\mathrm{cp}}(\lambda, A)$. -/
theorem tendsto_exhaustionSurvProb_atTop (G : SimpleGraph V) (rate : ℝ) (A : Finset V) :
    Tendsto (fun t : ℝ ↦ exhaustionSurvProb G rate t A) atTop (𝓝 (contactTheta G rate A)) := by
  let g : Set.Ici (0 : ℝ) → ℝ := fun x ↦ exhaustionSurvProb G rate x.val A
  have hg_anti : Antitone g := fun x y hxy ↦ exhaustionSurvProb_anti G rate x.property hxy A
  have hrange : Set.range g = (fun t : ℝ ↦ exhaustionSurvProb G rate t A) '' Set.Ici 0 := by
    ext y; simp [g]
  have hbdd : BddBelow (Set.range g) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact exhaustionSurvProb_nonneg G rate x.property A⟩
  have hlim : Tendsto g atTop (𝓝 (contactTheta G rate A)) := by
    rw [contactTheta_def, ← hrange, ← iInf]; exact tendsto_atTop_ciInf hg_anti hbdd
  rw [tendsto_order] at hlim ⊢; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨⟨t₀, ht₀⟩, hgt⟩ := Filter.eventually_atTop.mp (hlim.1 b hb)
    exact Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ hgt ⟨t, ht₀.trans ht⟩ ht⟩
  · obtain ⟨⟨t₀, ht₀⟩, hlt⟩ := Filter.eventually_atTop.mp (hlim.2 b hb)
    exact Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ hlt ⟨t, ht₀.trans ht⟩ ht⟩

/-- Monotonicity of `exhaustionSurvProb` in the graph, rate, and initial subset for $t \ge 0$. -/
theorem exhaustionSurvProb_mono {G₁ G₂ : SimpleGraph V} {rate₁ rate₂ t : ℝ} {A₁ A₂ : Finset V}
    (hG : G₁ ≤ G₂) (hrate : rate₁ ≤ rate₂) (hA : A₁ ⊆ A₂) (ht : 0 ≤ t) :
    exhaustionSurvProb G₁ rate₁ t A₁ ≤ exhaustionSurvProb G₂ rate₂ t A₂ := by
  classical
  refine (exhaustionSurvProb_le_iff G₁ rate₁ ht A₁).mpr fun F hAF ↦ ?_
  let F' : Finset V := F ∪ A₂; let : Fintype ↥(F' : Set V) := F'.fintypeCoeSort
  have hG_ind : G₁.induce (F' : Set V) ≤ G₂.induce (F' : Set V) := fun _ _ hadj ↦ hG hadj
  have hsemi : finiteSubgraphSurv G₁ rate₁ t F' A₁ ≤ finiteSubgraphSurv G₂ rate₂ t F' A₂ :=
    (contactSemigroup_le_of_le contactSurvObs_mono hG_ind hrate ht _).trans
      (contactSurvObs_mono.contactSemigroup ht (restrictFinset_mono (F' : Set V) hA))
  exact (finiteSubgraphSurv_mono_finset G₁ rate₁ ht hAF Finset.subset_union_left).trans <|
    hsemi.trans (le_exhaustionSurvProb G₂ rate₂ ht Finset.subset_union_right)

/-- Monotonicity of `contactTheta` in the graph, rate, and initial subset. -/
theorem contactTheta_mono {G₁ G₂ : SimpleGraph V} {rate₁ rate₂ : ℝ} {A₁ A₂ : Finset V}
    (hG : G₁ ≤ G₂) (hrate : rate₁ ≤ rate₂) (hA : A₁ ⊆ A₂) :
    contactTheta G₁ rate₁ A₁ ≤ contactTheta G₂ rate₂ A₂ :=
  (le_contactTheta_iff G₂ rate₂ _ A₂).mpr fun _ ht ↦
    (contactTheta_le_exhaustionSurvProb G₁ rate₁ ht A₁).trans
      (exhaustionSurvProb_mono hG hrate hA ht)

/-- Monotonicity of `exhaustionSurvProb` under an injective graph homomorphism for $t \ge 0$. -/
theorem _root_.SimpleGraph.Hom.exhaustionSurvProb_le_of_injective
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H →g G) (hφ : Function.Injective φ)
    (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) (A : Finset W) :
    ProbabilityTheory.exhaustionSurvProb H rate t A ≤
      ProbabilityTheory.exhaustionSurvProb G rate t (A.map ⟨φ, hφ⟩) := by
  refine (exhaustionSurvProb_le_iff H rate ht A).mpr fun F hAF ↦ ?_
  let emb : W ↪ V := ⟨φ, hφ⟩; let F' : Finset V := F.map emb
  let : Fintype ↥(F : Set W) := F.fintypeCoeSort; let : Fintype ↥(F' : Set V) := F'.fintypeCoeSort
  let ψ : H.induce (F : Set W) →g G.induce (F' : Set V) :=
    { toFun := fun x ↦ ⟨φ x.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem emb x.property)⟩
      map_rel' := fun {_ _} h ↦ φ.map_adj h }
  have hψ : Function.Injective ψ :=
    fun _ _ h ↦ Subtype.ext (hφ (congrArg (Subtype.val (p := (· ∈ (F' : Set V)))) h))
  have hmap : (restrictFinset (F : Set W) A).map ⟨ψ, hψ⟩ =
      restrictFinset (F' : Set V) (A.map emb) := by
    ext ⟨y, hy⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_restrictFinset, Subtype.ext_iff,
      emb, ψ]
    exact ⟨fun ⟨⟨x, _⟩, hxA, hxy⟩ ↦ ⟨x, hxA, hxy⟩, fun ⟨x, hxA, hxy⟩ ↦ ⟨⟨x, hAF hxA⟩, hxA, hxy⟩⟩
  have hle : finiteSubgraphSurv H rate t F A ≤ finiteSubgraphSurv G rate t F' (A.map emb) := by
    simpa [finiteSubgraphSurv, hmap] using
      ψ.contactSemigroup_contactSurvObs_le_of_injective hψ rate ht (restrictFinset (F : Set W) A)
  exact hle.trans (le_exhaustionSurvProb G rate ht (Finset.map_subset_map.mpr hAF))

/-- Monotonicity of `contactTheta` under an injective graph homomorphism $H \hookrightarrow G$. -/
theorem _root_.SimpleGraph.Hom.contactTheta_le_of_injective
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H →g G) (hφ : Function.Injective φ)
    (rate : ℝ) (A : Finset W) :
    ProbabilityTheory.contactTheta H rate A ≤
      ProbabilityTheory.contactTheta G rate (A.map ⟨φ, hφ⟩) :=
  (le_contactTheta_iff G rate _ _).mpr fun _ ht ↦
    (contactTheta_le_exhaustionSurvProb H rate ht A).trans
      (φ.exhaustionSurvProb_le_of_injective hφ rate ht A)

/-- Reverse monotonicity of `contactCritRate` under an injective graph homomorphism. -/
theorem _root_.SimpleGraph.Hom.le_contactCritRate_of_injective
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H →g G) (hφ : Function.Injective φ) (w : W) :
    ProbabilityTheory.contactCritRate G (φ w) ≤ ProbabilityTheory.contactCritRate H w := by
  rw [contactCritRate_def, contactCritRate_def]; refine le_sInf ?_
  rintro _ ⟨rate, ⟨hrate, hpos⟩, rfl⟩
  refine sInf_le (Set.mem_image_of_mem _ ⟨hrate, hpos.trans_le ?_⟩)
  simpa [contactThetaVert_apply] using φ.contactTheta_le_of_injective hφ rate {w}

/-- Graph isomorphism invariance of `exhaustionSurvProb` for $t \ge 0$. -/
theorem _root_.SimpleGraph.Iso.exhaustionSurvProb_eq {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) (A : Finset W) :
    ProbabilityTheory.exhaustionSurvProb H rate t A =
      ProbabilityTheory.exhaustionSurvProb G rate t (A.map e.toEquiv.toEmbedding) :=
  le_antisymm (e.toHom.exhaustionSurvProb_le_of_injective e.injective rate ht A) <| by
    simpa [Finset.map_map] using
      e.symm.toHom.exhaustionSurvProb_le_of_injective e.symm.injective rate ht
        (A.map e.toEquiv.toEmbedding)

/-- Graph isomorphism invariance of `contactTheta`. -/
theorem _root_.SimpleGraph.Iso.contactTheta_eq {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) (rate : ℝ) (A : Finset W) :
    ProbabilityTheory.contactTheta H rate A =
      ProbabilityTheory.contactTheta G rate (A.map e.toEquiv.toEmbedding) :=
  le_antisymm (e.toHom.contactTheta_le_of_injective e.injective rate A) <| by
    simpa [Finset.map_map] using
      e.symm.toHom.contactTheta_le_of_injective e.symm.injective rate
        (A.map e.toEquiv.toEmbedding)

/-- Graph isomorphism invariance of `contactCritRate`. -/
theorem _root_.SimpleGraph.Iso.contactCritRate_eq {H : SimpleGraph W} {G : SimpleGraph V}
    (e : H ≃g G) (w : W) :
    ProbabilityTheory.contactCritRate H w = ProbabilityTheory.contactCritRate G (e w) :=
  le_antisymm (by simpa using e.symm.toHom.le_contactCritRate_of_injective e.symm.injective (e w))
    (e.toHom.le_contactCritRate_of_injective e.injective w)

/-- Union subadditivity of `exhaustionSurvProb` at nonnegative times $t \ge 0$. -/
theorem exhaustionSurvProb_union_le [DecidableEq V] (G : SimpleGraph V) (rate : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (A B : Finset V) :
    exhaustionSurvProb G rate t (A ∪ B) ≤
      exhaustionSurvProb G rate t A + exhaustionSurvProb G rate t B := by
  refine (exhaustionSurvProb_le_iff G rate ht (A ∪ B)).mpr fun F hFAB ↦ ?_
  let : Fintype ↥(F : Set V) := F.fintypeCoeSort
  have hrest : restrictFinset (F : Set V) (A ∪ B) =
      restrictFinset (F : Set V) A ∪ restrictFinset (F : Set V) B := by
    ext y; rw [Finset.mem_union, mem_restrictFinset, mem_restrictFinset, mem_restrictFinset,
      Finset.mem_union]
  have hobs_union (η₁ η₂ : Finset ↥(F : Set V)) :
      contactSurvObs (η₁ ∪ η₂) ≤ contactSurvObs η₁ + contactSurvObs η₂ := by
    by_cases h₁ : η₁.Nonempty
    · rw [contactSurvObs_of_nonempty h₁,
        contactSurvObs_of_nonempty (h₁.mono Finset.subset_union_left)]
      linarith [contactSurvObs_nonneg η₂]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h₁, Finset.empty_union, contactSurvObs_empty,
        zero_add]
  have hsemi : finiteSubgraphSurv G rate t F (A ∪ B) ≤
      finiteSubgraphSurv G rate t F A + finiteSubgraphSurv G rate t F B := by
    change contactSemigroup (G.induce (F : Set V)) rate t contactSurvObs
      (restrictFinset (F : Set V) (A ∪ B)) ≤ _
    rw [hrest]; exact contactSemigroup_union_le (G.induce (F : Set V)) rate hobs_union ht _ _
  exact hsemi.trans <| add_le_add
    (le_exhaustionSurvProb G rate ht (Finset.subset_union_left.trans hFAB))
    (le_exhaustionSurvProb G rate ht (Finset.subset_union_right.trans hFAB))

/-- Union subadditivity $\theta_G^{\mathrm{cp}}(\lambda, A \cup B) \le
\theta_G^{\mathrm{cp}}(\lambda, A) + \theta_G^{\mathrm{cp}}(\lambda, B)$. -/
theorem contactTheta_union_le [DecidableEq V] (G : SimpleGraph V) (rate : ℝ) (A B : Finset V) :
    contactTheta G rate (A ∪ B) ≤ contactTheta G rate A + contactTheta G rate B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨tA, htA, rfl⟩, hltA⟩ := exists_lt_of_csInf_lt
    (exhaustionSurvProb_image_nonempty G rate A)
    (lt_add_of_pos_right (contactTheta G rate A) (half_pos hε))
  obtain ⟨_, ⟨tB, htB, rfl⟩, hltB⟩ := exists_lt_of_csInf_lt
    (exhaustionSurvProb_image_nonempty G rate B)
    (lt_add_of_pos_right (contactTheta G rate B) (half_pos hε))
  let t : ℝ := max tA tB; have ht : 0 ≤ t := htA.trans (le_max_left tA tB)
  have hleA := (exhaustionSurvProb_anti G rate htA (le_max_left tA tB) A).trans hltA.le
  have hleB := (exhaustionSurvProb_anti G rate htB (le_max_right tA tB) B).trans hltB.le
  linarith [contactTheta_le_exhaustionSurvProb G rate ht (A ∪ B),
    exhaustionSurvProb_union_le G rate ht A B]
end ExhaustionProperties
section BoundedDegreeDecay
section FiniteGraphMassDecay
variable {W : Type*} [Fintype W]
/-- Generator drift bound $(\mathcal{L}_{H, \lambda} \mathcal{N}_W)(\xi) \le
(\lambda_+ \Delta - 1)\,\mathcal{N}_W(\xi)$ on a finite graph $H$ of maximum degree $\le \Delta$. -/
theorem contactGenerator_infectedMassObs_le (H : SimpleGraph W) (rate : ℝ) {Δ : ℕ}
    (hdeg : ∀ v : W, (H.neighborSet v).ncard ≤ Δ) (ξ : Finset W) :
    contactGenerator H rate infectedMassObs ξ ≤ (max rate 0 * Δ - 1) * infectedMassObs ξ := by
  classical
  rw [contactGenerator_apply]
  have hrec : ∑ u : W, (infectedMassObs (contactRecoveryJump u ξ) - infectedMassObs ξ) =
      -(ξ.card : ℝ) := by
    have hterm (u : W) : infectedMassObs (contactRecoveryJump u ξ) - infectedMassObs ξ =
        if u ∈ ξ then -1 else 0 := by
      rw [infectedMassObs_apply, infectedMassObs_apply, contactRecoveryJump_def]
      by_cases hu : u ∈ ξ
      · simp only [hu, ↓reduceIte, Finset.card_erase_of_mem hu,
          Nat.cast_sub (Finset.one_le_card.mpr ⟨u, hu⟩)]; ring
      · simp [hu]
    simp_rw [hterm]; simp
  have harr_u (u : W) :
      (∑ v : W, Set.indicator {p : W × W | H.Adj p.1 p.2}
        (fun p ↦ infectedMassObs (contactArrowJump H p.1 p.2 ξ) - infectedMassObs ξ) (u, v)) ≤
      if u ∈ ξ then (Δ : ℝ) else 0 := by
    by_cases hu : u ∈ ξ
    · simp only [hu, ↓reduceIte]
      have hle_v (v : W) : Set.indicator {p : W × W | H.Adj p.1 p.2}
          (fun p ↦ infectedMassObs (contactArrowJump H p.1 p.2 ξ) - infectedMassObs ξ) (u, v) ≤
          if v ∈ H.neighborFinset u then 1 else 0 := by
        by_cases hadj : H.Adj u v
        · rw [Set.indicator_of_mem (show (u, v) ∈ {p : W × W | H.Adj p.1 p.2} from hadj),
            infectedMassObs_apply, infectedMassObs_apply, contactArrowJump_def]
          simp only [hu, hadj, and_self, (H.mem_neighborFinset u v).mpr hadj, ↓reduceIte]
          by_cases hv : v ∈ ξ <;>
            [(rw [Finset.insert_eq_of_mem hv, sub_self]; norm_num);
             (rw [Finset.card_insert_of_notMem hv]; push_cast; linarith)]
        · rw [Set.indicator_of_notMem (show (u, v) ∉ {p : W × W | H.Adj p.1 p.2} from hadj)]
          simp [show v ∉ H.neighborFinset u from fun hm ↦ hadj ((H.mem_neighborFinset u v).mp hm)]
      refine (Finset.sum_le_sum fun v _ ↦ hle_v v).trans ?_
      have hsum : (∑ v : W, if v ∈ H.neighborFinset u then (1 : ℝ) else 0) = (H.degree u : ℝ) := by
        simp [← H.card_neighborFinset_eq_degree u, SimpleGraph.neighborFinset_eq_filter]
      rw [hsum]; exact_mod_cast (show H.degree u ≤ Δ by simpa [H.ncard_neighborSet u] using hdeg u)
    · simp only [hu, ↓reduceIte]; refine Finset.sum_nonpos fun v _ ↦ ?_
      by_cases hadj : H.Adj u v
      · rw [Set.indicator_of_mem (show (u, v) ∈ {p : W × W | H.Adj p.1 p.2} from hadj),
          infectedMassObs_apply, infectedMassObs_apply, contactArrowJump_def]; simp [hu]
      · rw [Set.indicator_of_notMem (show (u, v) ∉ {p : W × W | H.Adj p.1 p.2} from hadj)]
  have harr : (∑ u : W, ∑ v : W, Set.indicator {p : W × W | H.Adj p.1 p.2}
      (fun p ↦ infectedMassObs (contactArrowJump H p.1 p.2 ξ) - infectedMassObs ξ) (u, v)) ≤
      (Δ : ℝ) * (ξ.card : ℝ) := (Finset.sum_le_sum fun u _ ↦ harr_u u).trans (by simp [mul_comm])
  have hm := mul_le_mul_of_nonneg_left harr (le_max_right rate 0)
  have hgoal : -(ξ.card : ℝ) + max rate 0 * ((Δ : ℝ) * (ξ.card : ℝ)) =
      (max rate 0 * Δ - 1) * infectedMassObs ξ := by rw [infectedMassObs_apply]; ring
  rw [hrec]; linarith

/-- Expected-mass exponential bound $(P_t^{H, \lambda} \mathcal{N}_W)(\xi) \le
\lvert \xi \rvert e^{-(1 - \lambda_+ \Delta) t}$ on a finite graph $H$ for $t \ge 0$. -/
theorem contactSemigroup_infectedMassObs_le (H : SimpleGraph W) (rate : ℝ) {Δ : ℕ}
    (hdeg : ∀ v : W, (H.neighborSet v).ncard ≤ Δ) {t : ℝ} (ht : 0 ≤ t) (ξ : Finset W) :
    contactSemigroup H rate t infectedMassObs ξ ≤
      (ξ.card : ℝ) * Real.exp (-(1 - max rate 0 * Δ) * t) := by
  let c : ℝ := max rate 0 * Δ - 1
  let g : ℝ → ℝ := fun s ↦ contactSemigroup H rate s infectedMassObs ξ
  let Ψ : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * g s
  have hg_deriv (s : ℝ) :
      HasDerivAt g (contactSemigroup H rate s (contactGenerator H rate infectedMassObs) ξ) s :=
    hasDerivAt_jumpSemigroup_backward (contactJumpRate H rate) infectedMassObs ξ s
  have hexp_deriv (s : ℝ) : HasDerivAt (fun r ↦ Real.exp (-c * r)) (-c * Real.exp (-c * s)) s := by
    simpa only [mul_one, mul_comm (Real.exp (-c * s)) (-c)] using
      ((hasDerivAt_id' s).const_mul (-c)).exp
  have hΨ_deriv (s : ℝ) : HasDerivAt Ψ
      ((-c * Real.exp (-c * s)) * g s +
        Real.exp (-c * s) * contactSemigroup H rate s (contactGenerator H rate infectedMassObs) ξ)
      s := (hexp_deriv s).mul (hg_deriv s)
  have hanti : AntitoneOn Ψ (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (continuous_iff_continuousAt.mpr fun s ↦ (hΨ_deriv s).continuousAt).continuousOn
      (Differentiable.differentiableOn fun s ↦ (hΨ_deriv s).differentiableAt) fun s hs ↦ ?_
    have hgle : contactSemigroup H rate s (contactGenerator H rate infectedMassObs) ξ ≤
        c * g s := by
      refine (contactSemigroup_mono_fun H rate (interior_subset hs).1
        (g := c • infectedMassObs) (contactGenerator_infectedMassObs_le H rate hdeg) ξ).trans ?_
      rw [contactSemigroup_def, map_smul, Pi.smul_apply, smul_eq_mul, ← contactSemigroup_def]
    rw [(hΨ_deriv s).deriv]; nlinarith [Real.exp_pos (-c * s)]
  have hle : Real.exp (-c * t) * g t ≤ Real.exp (-c * 0) * g 0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul, contactSemigroup_zero, infectedMassObs_apply] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (c * t))
  have hcancel : Real.exp (c * t) *
      (Real.exp (-c * t) * contactSemigroup H rate t infectedMassObs ξ) =
      contactSemigroup H rate t infectedMassObs ξ := by
    rw [← mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel, mul_comm (Real.exp (c * t)),
    show c * t = -(1 - max rate 0 * Δ) * t by dsimp only [c]; ring] at hmul
  exact hmul

/-- Finite-graph survival comparison $(P_t^{H, \lambda} \mathbf{1}_{\mathrm{surv}})(\xi) \le
(P_t^{H, \lambda} \mathcal{N}_W)(\xi) \le \lvert \xi \rvert e^{-(1 - \lambda_+ \Delta) t}$. -/
theorem contactSemigroup_contactSurvObs_le_card_mul_exp (H : SimpleGraph W) (rate : ℝ) {Δ : ℕ}
    (hdeg : ∀ v : W, (H.neighborSet v).ncard ≤ Δ) {t : ℝ} (ht : 0 ≤ t) (ξ : Finset W) :
    contactSemigroup H rate t contactSurvObs ξ ≤ contactSemigroup H rate t infectedMassObs ξ ∧
      contactSemigroup H rate t infectedMassObs ξ ≤
        (ξ.card : ℝ) * Real.exp (-(1 - max rate 0 * Δ) * t) :=
  ⟨contactSemigroup_mono_fun H rate ht contactSurvObs_le_infectedMassObs ξ,
    contactSemigroup_infectedMassObs_le H rate hdeg ht ξ⟩

/-- Integrability of $t \mapsto (P_t^{H, \lambda} \mathcal{N}_W)(\xi)$ on $(0, \infty)$ when
$\lambda_+ \Delta < 1$. -/
theorem integrableOn_contactSemigroup_infectedMassObs_Ioi (H : SimpleGraph W) (rate : ℝ) {Δ : ℕ}
    (hdeg : ∀ v : W, (H.neighborSet v).ncard ≤ Δ) (hrate : max rate 0 * Δ < 1) (ξ : Finset W) :
    IntegrableOn (fun t ↦ contactSemigroup H rate t infectedMassObs ξ) (Set.Ioi 0) := by
  let a : ℝ := -(1 - max rate 0 * Δ); have ha : a < 0 := by dsimp only [a]; linarith
  have hcont : Continuous (fun t ↦ contactSemigroup H rate t infectedMassObs ξ) :=
    continuous_jumpSemigroup_eval (contactJumpRate H rate) infectedMassObs ξ
  refine ((integrableOn_exp_mul_Ioi ha 0).const_mul (ξ.card : ℝ)).mono'
    hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (contactSemigroup_nonneg H rate (le_of_lt ht) infectedMassObs_nonneg ξ)]
  exact contactSemigroup_infectedMassObs_le H rate hdeg (le_of_lt ht) ξ

/-- Space-time susceptibility bound $\int_0^\infty (P_t^{H, \lambda} \mathcal{N}_W)(\xi)\,
\mathrm{d}t \le \lvert \xi \rvert / (1 - \lambda_+ \Delta)$ when $\lambda_+ \Delta < 1$. -/
theorem integral_contactSemigroup_infectedMassObs_Ioi_le (H : SimpleGraph W) (rate : ℝ) {Δ : ℕ}
    (hdeg : ∀ v : W, (H.neighborSet v).ncard ≤ Δ) (hrate : max rate 0 * Δ < 1) (ξ : Finset W) :
    ∫ t in Set.Ioi 0, contactSemigroup H rate t infectedMassObs ξ ≤
      (ξ.card : ℝ) / (1 - max rate 0 * Δ) := by
  let a : ℝ := -(1 - max rate 0 * Δ); have ha : a < 0 := by dsimp only [a]; linarith
  have hle := setIntegral_mono_on (integrableOn_contactSemigroup_infectedMassObs_Ioi H rate hdeg
      hrate ξ) ((integrableOn_exp_mul_Ioi ha 0).const_mul (ξ.card : ℝ)) measurableSet_Ioi fun t ht ↦
    contactSemigroup_infectedMassObs_le H rate hdeg (le_of_lt ht) ξ
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi ha 0, mul_zero, Real.exp_zero]; dsimp only [a]
  field_simp [show (1 : ℝ) - max rate 0 * Δ ≠ 0 by linarith]
end FiniteGraphMassDecay

section ArbitraryGraphHammersley
variable {V : Type*}
/-- Infinite-volume exhaustion exponential bound $s_t^{\mathrm{cp}}(G, \lambda, A) \le
\lvert A \rvert e^{-(1 - \lambda_+ \Delta) t}$ on graphs of finite degree $\le \Delta$. -/
theorem exhaustionSurvProb_le_card_mul_exp (G : SimpleGraph V) (rate : ℝ) {Δ : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ Δ) {t : ℝ}
    (ht : 0 ≤ t) (A : Finset V) :
    exhaustionSurvProb G rate t A ≤ (A.card : ℝ) * Real.exp (-(1 - max rate 0 * Δ) * t) := by
  refine (exhaustionSurvProb_le_iff G rate ht A).mpr fun F hAF ↦ ?_
  let : Fintype ↥(F : Set V) := F.fintypeCoeSort
  have hdegF (x : ↥(F : Set V)) : ((G.induce (F : Set V)).neighborSet x).ncard ≤ Δ := by
    rw [G.neighborSet_induce]
    exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
      ((Set.ncard_le_ncard (Set.image_preimage_subset _ _) (hdeg x.val).1).trans (hdeg x.val).2)
  have hcard : (restrictFinset (F : Set V) A).card = A.card :=
    Finset.card_bij (fun (x : ↥(F : Set V)) _ ↦ x.val) (fun _ hx ↦ mem_restrictFinset.mp hx)
      (fun _ _ _ _ hxy ↦ Subtype.ext hxy) fun y hy ↦ ⟨⟨y, hAF hy⟩, mem_restrictFinset.mpr hy, rfl⟩
  obtain ⟨h₁, h₂⟩ := contactSemigroup_contactSurvObs_le_card_mul_exp (G.induce (F : Set V)) rate
    hdegF ht (restrictFinset (F : Set V) A)
  rw [hcard] at h₂; exact h₁.trans h₂

/-- Subcritical extinction $\theta_G^{\mathrm{cp}}(\lambda, A) = 0$ when $\lambda_+ \Delta < 1$. -/
theorem contactTheta_eq_zero_of_neighborSet_ncard_le (G : SimpleGraph V) {rate : ℝ} {Δ : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ Δ)
    (hrate : max rate 0 * Δ < 1) (A : Finset V) :
    contactTheta G rate A = 0 := by
  let a : ℝ := -(1 - max rate 0 * Δ); have ha : a < 0 := by dsimp only [a]; linarith
  have hlim_exp : Tendsto (fun t : ℝ ↦ (A.card : ℝ) * Real.exp (a * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)).const_mul (A.card : ℝ))
  have hlim : Tendsto (fun t : ℝ ↦ exhaustionSurvProb G rate t A) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp ?_ ?_ <;>
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht <;>
      [exact exhaustionSurvProb_nonneg G rate ht A;
       exact exhaustionSurvProb_le_card_mul_exp G rate hdeg ht A]
  exact tendsto_nhds_unique (tendsto_exhaustionSurvProb_atTop G rate A) hlim

/-- **Hammersley's critical lower bound** $\lambda_c^{\mathrm{cp}}(G, v) \ge 1 / \Delta$ for
$\Delta \ge 1$ on graphs with finite vertex neighborhoods of size $\le \Delta$. -/
theorem le_contactCritRate_of_neighborSet_ncard_le (G : SimpleGraph V) {Δ : ℕ}
    (hdeg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ Δ) (hΔ : 1 ≤ Δ)
    (v : V) : ENNReal.ofReal ((Δ : ℝ)⁻¹) ≤ contactCritRate G v := by
  rw [contactCritRate_def]; refine le_sInf ?_
  rintro _ ⟨rate, ⟨hrate0, hpos⟩, rfl⟩; refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt; push Not at hlt
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hΔ))
  have hsub : max rate 0 * Δ < 1 := by
    rw [max_eq_left hrate0]
    exact (mul_lt_mul_of_pos_right hlt hΔpos).trans_eq (inv_mul_cancel₀ hΔpos.ne')
  linarith [show contactThetaVert G rate v = 0 from
    contactTheta_eq_zero_of_neighborSet_ncard_le G hdeg hsub {v}]

/-- On the edgeless graph $\bot$, $\lambda_c^{\mathrm{cp}}(\bot, v) = \infty$ for every $v$. -/
@[simp] theorem contactCritRate_bot (v : V) : contactCritRate (⊥ : SimpleGraph V) v = ⊤ := by
  rw [contactCritRate_def]
  have hdeg (w : V) : ((⊥ : SimpleGraph V).neighborSet w).Finite ∧
      ((⊥ : SimpleGraph V).neighborSet w).ncard ≤ 0 := by simp
  have hem : ENNReal.ofReal ''
      {rate : ℝ | 0 ≤ rate ∧ 0 < contactThetaVert (⊥ : SimpleGraph V) rate v} = ∅ := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rate, ⟨-, hpos⟩, -⟩
    have hzero := contactTheta_eq_zero_of_neighborSet_ncard_le (⊥ : SimpleGraph V) (rate := rate)
      hdeg (by simp) {v}
    rw [contactThetaVert_apply, hzero] at hpos; exact lt_irrefl 0 hpos
  rw [hem, sInf_empty]

/-- Locally finite convenience form of `exhaustionSurvProb_le_card_mul_exp`. -/
theorem exhaustionSurvProb_le_card_mul_exp_of_degree_le (G : SimpleGraph V) [G.LocallyFinite]
    (rate : ℝ) {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {t : ℝ} (ht : 0 ≤ t) (A : Finset V) :
    exhaustionSurvProb G rate t A ≤ (A.card : ℝ) * Real.exp (-(1 - max rate 0 * Δ) * t) :=
  exhaustionSurvProb_le_card_mul_exp G rate
    (fun v ↦ ⟨Set.toFinite _, by simpa [G.ncard_neighborSet v] using hdeg v⟩) ht A

/-- Locally finite convenience form of subcritical extinction in terms of `G.degree v ≤ Δ`. -/
theorem contactTheta_eq_zero_of_degree_le (G : SimpleGraph V) [G.LocallyFinite] {rate : ℝ} {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (hrate : max rate 0 * Δ < 1) (A : Finset V) :
    contactTheta G rate A = 0 :=
  contactTheta_eq_zero_of_neighborSet_ncard_le G
    (fun v ↦ ⟨Set.toFinite _, by simpa [G.ncard_neighborSet v] using hdeg v⟩) hrate A

/-- Locally finite convenience form of Hammersley's $1 / \Delta$ critical lower bound. -/
theorem le_contactCritRate_of_degree_le (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (hΔ : 1 ≤ Δ) (v : V) :
    ENNReal.ofReal ((Δ : ℝ)⁻¹) ≤ contactCritRate G v :=
  le_contactCritRate_of_neighborSet_ncard_le G
    (fun v ↦ ⟨Set.toFinite _, by simpa [G.ncard_neighborSet v] using hdeg v⟩) hΔ v

/-- Subcritical extinction on a $\Delta$-regular locally finite graph for $\lambda_+ \Delta < 1$. -/
theorem _root_.SimpleGraph.IsRegularOfDegree.contactTheta_eq_zero {G : SimpleGraph V}
    [G.LocallyFinite] {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) {rate : ℝ}
    (hrate : max rate 0 * Δ < 1) (A : Finset V) :
    ProbabilityTheory.contactTheta G rate A = 0 :=
  contactTheta_eq_zero_of_degree_le G (fun v ↦ (hreg v).le) hrate A

/-- Hammersley's $1 / \Delta$ critical lower bound on a $\Delta$-regular locally finite graph. -/
theorem _root_.SimpleGraph.IsRegularOfDegree.le_contactCritRate {G : SimpleGraph V}
    [G.LocallyFinite] {Δ : ℕ} (hreg : G.IsRegularOfDegree Δ) (hΔ : 1 ≤ Δ) (v : V) :
    ENNReal.ofReal ((Δ : ℝ)⁻¹) ≤ ProbabilityTheory.contactCritRate G v :=
  le_contactCritRate_of_degree_le G (fun w ↦ (hreg w).le) hΔ v
end ArbitraryGraphHammersley
end BoundedDegreeDecay

section WalkPropagationAndDichotomy
variable {V : Type*}
/-- Single-edge survival propagation: for $u \sim_G v$, $\lambda \ge 0$, $t \ge 0$, and $h \ge 0$,
$s_{t + h}^{\mathrm{cp}}(G, \lambda, u) \ge
e^{-h}(1 - e^{-\lambda h})\,s_t^{\mathrm{cp}}(G, \lambda, v)$. -/
theorem le_exhaustionSurvProbVert_of_adj {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    {rate : ℝ} (hrate : 0 ≤ rate) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    Real.exp (-h) * (1 - Real.exp (-rate * h)) * exhaustionSurvProbVert G rate t v ≤
      exhaustionSurvProbVert G rate (t + h) u := by
  classical
  let α : ℝ := Real.exp (-h) * (1 - Real.exp (-rate * h))
  have hα : 0 ≤ α :=
    mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  by_cases hα0 : α = 0
  · simp only [α] at hα0; rw [hα0, zero_mul]
    exact exhaustionSurvProb_nonneg G rate (add_nonneg ht hh) {u}
  · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    rw [exhaustionSurvProbVert_apply, exhaustionSurvProbVert_apply, ← le_div_iff₀' hαpos]
    refine (exhaustionSurvProb_le_iff G rate ht {v}).mpr fun F₀ hvF₀ ↦ ?_
    rw [le_div_iff₀' hαpos]; have hv : v ∈ F₀ := hvF₀ (Finset.mem_singleton_self v)
    let F : Finset V := insert u F₀
    let : Fintype ↥(F₀ : Set V) := F₀.fintypeCoeSort; let : Fintype ↥(F : Set V) := F.fintypeCoeSort
    let u' : ↥(F : Set V) := ⟨u, Finset.mem_insert_self u F₀⟩
    let v' : ↥(F : Set V) := ⟨v, Finset.mem_insert_of_mem hv⟩
    have hadj' : (G.induce (F : Set V)).Adj u' v' := hadj
    have hru : restrictFinset (F : Set V) ({u} : Finset V) = {u'} := by
      ext y; rw [mem_restrictFinset, Finset.mem_singleton, Finset.mem_singleton, Subtype.ext_iff]
    let g := contactSemigroup (G.induce (F : Set V)) rate t contactSurvObs
    have hg_mono : Monotone g := contactSurvObs_mono.contactSemigroup ht
    have hg_nn (η : Finset ↥(F : Set V)) : 0 ≤ g η :=
      contactSemigroup_contactSurvObs_nonneg (G.induce (F : Set V)) rate ht η
    have hpt (η : Finset ↥(F : Set V)) : g {v'} * coalescingHitting η {v'} ≤ g η := by
      by_cases hv_mem : v' ∈ η
      · rw [coalescingHitting_eq_one_iff.mpr ⟨v', hv_mem, Finset.mem_singleton_self v'⟩, mul_one]
        exact hg_mono (Finset.singleton_subset_iff.mpr hv_mem)
      · rw [coalescingHitting_eq_zero_iff.mpr fun x hx hxv ↦ by
          rcases Finset.mem_singleton.mp hxv with rfl; exact hv_mem hx, mul_zero]
        exact hg_nn η
    have hsemi : g {v'} * contactSemigroup (G.induce (F : Set V)) rate h
          (fun η ↦ coalescingHitting η {v'}) {u'} ≤
        contactSemigroup (G.induce (F : Set V)) rate (t + h) contactSurvObs {u'} := by
      rw [add_comm t h, contactSemigroup_add]
      refine le_trans ?_ (contactSemigroup_mono_fun (G.induce (F : Set V)) rate hh hpt {u'})
      have hlin : contactSemigroup (G.induce (F : Set V)) rate h
          (g {v'} • fun η ↦ coalescingHitting η {v'}) {u'} =
          g {v'} * contactSemigroup (G.induce (F : Set V)) rate h
            (fun η ↦ coalescingHitting η {v'}) {u'} := by
        rw [contactSemigroup_def, map_smul, Pi.smul_apply, smul_eq_mul, ← contactSemigroup_def]
      exact hlin.symm.le
    let φ : G.induce (F₀ : Set V) →g G.induce (F : Set V) :=
      { toFun := fun x ↦ ⟨x.val, Finset.mem_insert_of_mem x.property⟩, map_rel' := fun {_ _} h ↦ h }
    have hφ : Function.Injective φ :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := (· ∈ (F : Set V)))) h)
    have hmap : (restrictFinset (F₀ : Set V) ({v} : Finset V)).map ⟨φ, hφ⟩ = {v'} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_restrictFinset,
        Finset.mem_singleton, Subtype.ext_iff, φ, v']
      exact ⟨fun ⟨⟨_, _⟩, hyv, hyx⟩ ↦ hyx ▸ hyv, fun hxv ↦ ⟨⟨v, hv⟩, rfl, hxv.symm⟩⟩
    have hmono_F : finiteSubgraphSurv G rate t F₀ {v} ≤ g {v'} := by
      simpa [finiteSubgraphSurv, g, hmap] using
        φ.contactSemigroup_contactSurvObs_le_of_injective hφ rate ht
          (restrictFinset (F₀ : Set V) {v})
    have hstep : α * finiteSubgraphSurv G rate t F₀ {v} ≤
        finiteSubgraphSurv G rate (t + h) F {u} := by
      have htarget : contactSemigroup (G.induce (F : Set V)) rate (t + h) contactSurvObs {u'} =
          finiteSubgraphSurv G rate (t + h) F {u} := by rw [finiteSubgraphSurv_def, hru]
      exact (mul_le_mul_of_nonneg_left hmono_F hα).trans <|
        (((mul_le_mul_of_nonneg_right (le_contactSemigroup_coalescingHitting_singleton hadj' hrate
          hh) (hg_nn {v'})).trans_eq (mul_comm _ _)).trans hsemi).trans_eq htarget
    exact hstep.trans (le_exhaustionSurvProb G rate (add_nonneg ht hh)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u F₀)))

/-- Walk survival propagation along `w : G.Walk u v` for $\lambda \ge 0$, $t \ge 0$, $h \ge 0$. -/
theorem _root_.SimpleGraph.Walk.le_exhaustionSurvProbVert {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {rate : ℝ} (hrate : 0 ≤ rate) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    (Real.exp (-h) * (1 - Real.exp (-rate * h))) ^ w.length *
        ProbabilityTheory.exhaustionSurvProbVert G rate t v ≤
      ProbabilityTheory.exhaustionSurvProbVert G rate (t + w.length * h) u := by
  have hα : 0 ≤ Real.exp (-h) * (1 - Real.exp (-rate * h)) :=
    mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hlen : (SimpleGraph.Walk.cons hadj w').length = w'.length + 1 := rfl
    rw [hlen, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hα).trans
      (le_exhaustionSurvProbVert_of_adj hadj hrate
        (add_nonneg ht (mul_nonneg (Nat.cast_nonneg _) hh)) hh)

/-- Asymptotic walk survival propagation along `w : G.Walk u v` for $\lambda \ge 0$, $h \ge 0$. -/
theorem _root_.SimpleGraph.Walk.le_contactThetaVert {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {rate : ℝ} (hrate : 0 ≤ rate) {h : ℝ} (hh : 0 ≤ h) :
    (Real.exp (-h) * (1 - Real.exp (-rate * h))) ^ w.length *
        ProbabilityTheory.contactThetaVert G rate v ≤
      ProbabilityTheory.contactThetaVert G rate u := by
  rw [contactThetaVert_apply, contactThetaVert_apply, le_contactTheta_iff]; intro t ht
  by_cases h0 : h = 0
  · subst h0; cases w <;>
      [simpa using contactTheta_le_exhaustionSurvProb G rate ht {u};
       simp [exhaustionSurvProb_nonneg G rate ht {u}]]
  · have hα : 0 ≤ (Real.exp (-h) * (1 - Real.exp (-rate * h))) ^ w.length :=
      pow_nonneg (mul_nonneg (Real.exp_nonneg _)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))) _
    by_cases ht_ge : (w.length : ℝ) * h ≤ t
    · let t₀ : ℝ := t - w.length * h; have ht₀ : 0 ≤ t₀ := sub_nonneg.mpr ht_ge
      have hwalk := w.le_exhaustionSurvProbVert hrate ht₀ hh
      rw [sub_add_cancel t _, exhaustionSurvProbVert_apply, exhaustionSurvProbVert_apply] at hwalk
      exact (mul_le_mul_of_nonneg_left (contactTheta_le_exhaustionSurvProb G rate ht₀ {v})
        hα).trans hwalk
    · push Not at ht_ge
      have hwalk := w.le_exhaustionSurvProbVert hrate le_rfl hh
      rw [zero_add, exhaustionSurvProbVert_apply, exhaustionSurvProbVert_apply] at hwalk
      exact (mul_le_mul_of_nonneg_left (contactTheta_le_exhaustionSurvProb G rate le_rfl {v})
        hα).trans (hwalk.trans (exhaustionSurvProb_anti G rate ht ht_ge.le {u}))

private theorem contactSemigroup_nonpos_or_bot_singleton {U : Type*} [Fintype U]
    (H : SimpleGraph U) (rate t : ℝ) (h : rate ≤ 0 ∨ H = ⊥) (w : U) :
    contactSemigroup H rate t contactSurvObs {w} = Real.exp (-t) := by
  classical
  have hobs : (contactSurvObs : Finset U → ℝ) = fun ξ ↦ coalescingHitting ξ Finset.univ := by
    ext ξ; by_cases hξ : ξ.Nonempty
    · obtain ⟨x, hx⟩ := hξ; rw [contactSurvObs_of_nonempty ⟨x, hx⟩,
        coalescingHitting_eq_one_iff.mpr ⟨x, hx, Finset.mem_univ x⟩]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hξ, contactSurvObs_empty,
        coalescingHitting_empty_left]
  rw [hobs, contactSemigroup_coalescingHitting_comm]
  let f : Finset U → ℝ := coalescingHitting {w}
  have hf_apply (η : Finset U) : f η = if w ∈ η then 1 else 0 := by
    dsimp only [f]; by_cases hw : w ∈ η
    · simp only [hw, ↓reduceIte]
      exact coalescingHitting_eq_one_iff.mpr ⟨w, Finset.mem_singleton_self w, hw⟩
    · simp only [hw, ↓reduceIte]; exact coalescingHitting_eq_zero_iff.mpr fun x hxw hxη ↦ by
        rcases Finset.mem_singleton.mp hxw with rfl; exact hw hxη
  have hgen : contactGenerator H rate f = (-1 : ℝ) • f := by
    ext η; rw [contactGenerator_apply, Pi.smul_apply, smul_eq_mul]
    have harr0 : max rate 0 * (∑ u : U, ∑ v : U, Set.indicator {p : U × U | H.Adj p.1 p.2}
        (fun p ↦ f (contactArrowJump H p.1 p.2 η) - f η) (u, v)) = 0 := by
      rcases h with hrate | rfl <;> [rw [max_eq_right hrate, zero_mul]; simp]
    have hrec (u : U) : f (contactRecoveryJump u η) - f η = if u = w ∧ w ∈ η then -1 else 0 := by
      simp only [hf_apply, mem_contactRecoveryJump]
      by_cases huw : u = w <;> [(subst huw; by_cases hw : u ∈ η <;> simp [hw]);
        simp [huw, Ne.symm huw]]
    rw [harr0, add_zero]; simp_rw [hrec]; by_cases hw : w ∈ η <;> simp [hf_apply, hw]
  let g : ℝ → ℝ := fun s ↦ Real.exp s * contactSemigroup H rate s f Finset.univ
  have hg_deriv (s : ℝ) : HasDerivAt g 0 s := by
    have hd₂ : HasDerivAt (fun r ↦ contactSemigroup H rate r f Finset.univ)
        (-contactSemigroup H rate s f Finset.univ) s := by
      refine
        (hasDerivAt_jumpSemigroup_backward (contactJumpRate H rate) f Finset.univ s).congr_deriv ?_
      change jumpSemigroup (contactJumpRate H rate) s (contactGenerator H rate f) Finset.univ = _
      rw [hgen, map_smul, Pi.smul_apply, smul_eq_mul, ← contactSemigroup_def]; ring
    exact ((Real.hasDerivAt_exp s).mul hd₂).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) t 0
  dsimp only [g] at hconst
  rw [Real.exp_zero, one_mul, contactSemigroup_zero, show f Finset.univ = 1 by simp [hf_apply]]
    at hconst
  have hexp_mul : Real.exp (-t) * (Real.exp t * contactSemigroup H rate t f Finset.univ) =
      Real.exp (-t) * 1 := congrArg (Real.exp (-t) * ·) hconst
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hexp_mul

/-- Exact pure-recovery evaluation: for $\lambda \le 0$ and $t \ge 0$,
$s_t^{\mathrm{cp}}(G, \lambda, v) = e^{-t}$. -/
theorem exhaustionSurvProbVert_eq_exp_neg_of_nonpos (G : SimpleGraph V) {rate : ℝ}
    (hrate : rate ≤ 0) {t : ℝ} (ht : 0 ≤ t) (v : V) :
    exhaustionSurvProbVert G rate t v = Real.exp (-t) := by
  have hF (F : Finset V) (hvF : ({v} : Finset V) ⊆ F) :
      finiteSubgraphSurv G rate t F {v} = Real.exp (-t) := by
    let : Fintype ↥(F : Set V) := F.fintypeCoeSort
    let v' : ↥(F : Set V) := ⟨v, hvF (Finset.mem_singleton_self v)⟩
    have hrv : restrictFinset (F : Set V) ({v} : Finset V) = {v'} := by
      ext y; rw [mem_restrictFinset, Finset.mem_singleton, Finset.mem_singleton, Subtype.ext_iff]
    rw [finiteSubgraphSurv_def, hrv]
    exact contactSemigroup_nonpos_or_bot_singleton (G.induce (F : Set V)) rate t (Or.inl hrate) v'
  rw [exhaustionSurvProbVert_apply]
  refine le_antisymm ((exhaustionSurvProb_le_iff G rate ht {v}).mpr fun F hvF ↦ (hF F hvF).le) ?_
  simpa [hF {v} (Finset.Subset.refl {v})] using
    le_exhaustionSurvProb G rate ht (Finset.Subset.refl {v})

/-- Extinction at nonpositive rates: when $\lambda \le 0$,
$\theta_G^{\mathrm{cp}}(\lambda, v) = 0$. -/
theorem contactThetaVert_eq_zero_of_nonpos (G : SimpleGraph V) {rate : ℝ} (hrate : rate ≤ 0)
    (v : V) : contactThetaVert G rate v = 0 := by
  have hlim : Tendsto (fun t : ℝ ↦ exhaustionSurvProb G rate t {v}) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact (exhaustionSurvProbVert_eq_exp_neg_of_nonpos G hrate ht v).symm
  exact tendsto_nhds_unique (tendsto_exhaustionSurvProb_atTop G rate {v}) hlim

/-- Connectedness invariance of survival positivity on connected graphs. -/
theorem _root_.SimpleGraph.Connected.contactThetaVert_pos_iff {G : SimpleGraph V}
    (hconn : G.Connected) (rate : ℝ) (u v : V) :
    0 < ProbabilityTheory.contactThetaVert G rate u ↔
      0 < ProbabilityTheory.contactThetaVert G rate v := by
  by_cases hrate : rate ≤ 0
  · rw [contactThetaVert_eq_zero_of_nonpos G hrate u, contactThetaVert_eq_zero_of_nonpos G hrate v]
  · push Not at hrate
    have hfactor : 0 < Real.exp (-1) * (1 - Real.exp (-rate * 1)) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have imp_pos {a b : V} (hab : G.Reachable a b) (hb : 0 < contactThetaVert G rate b) :
        0 < contactThetaVert G rate a :=
      let ⟨w⟩ := hab
      (mul_pos (pow_pos hfactor w.length) hb).trans_le (w.le_contactThetaVert hrate.le zero_le_one)
    exact ⟨imp_pos (hconn.preconnected v u), imp_pos (hconn.preconnected u v)⟩

/-- Connectedness invariance of $\lambda_c^{\mathrm{cp}}(G, u) = \lambda_c^{\mathrm{cp}}(G, v)$. -/
theorem _root_.SimpleGraph.Connected.contactCritRate_eq {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) :
    ProbabilityTheory.contactCritRate G u = ProbabilityTheory.contactCritRate G v := by
  rw [contactCritRate_def, contactCritRate_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun rate ↦ by rw [hconn.contactThetaVert_pos_iff rate u v]

/-- **Subcritical phase dichotomy**: $\mathrm{ofReal}(\max(\lambda, 0)) <
\lambda_c^{\mathrm{cp}}(G, v) \implies \theta_G^{\mathrm{cp}}(\lambda, v) = 0$. -/
theorem contactThetaVert_eq_zero_of_lt_contactCritRate (G : SimpleGraph V) {rate : ℝ} {v : V}
    (hlt : ENNReal.ofReal (max rate 0) < contactCritRate G v) :
    contactThetaVert G rate v = 0 := by
  by_cases hrate : rate ≤ 0
  · exact contactThetaVert_eq_zero_of_nonpos G hrate v
  · push Not at hrate; rw [max_eq_left hrate.le] at hlt; by_contra hne
    have hpos : 0 < contactThetaVert G rate v :=
      lt_of_le_of_ne (contactTheta_nonneg G rate {v}) (Ne.symm hne)
    have hle : contactCritRate G v ≤ ENNReal.ofReal rate := by
      rw [contactCritRate_def]; exact sInf_le ⟨rate, ⟨hrate.le, hpos⟩, rfl⟩
    exact (not_le_of_gt hlt) hle

/-- **Supercritical phase dichotomy**: for $\lambda \ge 0$,
$\lambda_c^{\mathrm{cp}}(G, v) < \mathrm{ofReal}(\lambda) \implies
\theta_G^{\mathrm{cp}}(\lambda, v) > 0$. -/
theorem contactThetaVert_pos_of_contactCritRate_lt (G : SimpleGraph V) {rate : ℝ}
    (hrate : 0 ≤ rate) {v : V} (hlt : contactCritRate G v < ENNReal.ofReal rate) :
    0 < contactThetaVert G rate v := by
  rw [contactCritRate_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨r₀, ⟨hr₀, hpos₀⟩, rfl⟩, hr₀_lt⟩ := hlt
  have hle_rate : r₀ ≤ rate :=
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr₀).mp hr₀_lt).le.trans
      (le_max_left rate 0 |>.trans (max_eq_left hrate).le)
  exact hpos₀.trans_le (contactTheta_mono le_rfl hle_rate (Finset.Subset.refl {v}))
end WalkPropagationAndDichotomy

section Witnesses
/-- Finite nontrivial witness on $\top$: strictly positive finite-horizon survival at distinct
vertices alongside $\theta_\top^{\mathrm{cp}}(\lambda, u) = 0$ and
$\lambda_c^{\mathrm{cp}}(\top, u) = \infty$. -/
theorem exists_exhaustionSurvProbVert_pos_and_contactCritRate_eq_top {V : Type*} [Finite V]
    [Nontrivial V] :
    ∃ (G : SimpleGraph V) (u v : V), u ≠ v ∧ G.Connected ∧
      0 < exhaustionSurvProbVert G 1 1 u ∧ contactThetaVert G 1 u = 0 ∧
      contactCritRate G u = ⊤ ∧ contactCritRate G v = ⊤ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; have hadj : (⊤ : SimpleGraph V).Adj u v := huv
  have hconn : (⊤ : SimpleGraph V).Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable ⊤).mpr
      ⟨u, fun w ↦ SimpleGraph.preconnected_top u w⟩
  have hwalk := (hadj.toWalk).le_exhaustionSurvProbVert (rate := 1) (t := 0) (h := 1)
    zero_le_one le_rfl zero_le_one
  have hv0 : exhaustionSurvProbVert (⊤ : SimpleGraph V) 1 0 v = 1 := by
    rw [exhaustionSurvProbVert_apply, exhaustionSurvProb_zero,
      contactSurvObs_of_nonempty (Finset.singleton_nonempty v)]
  have hpos : 0 < exhaustionSurvProbVert (⊤ : SimpleGraph V) 1 1 u := by
    have hlen : hadj.toWalk.length = 1 := rfl
    rw [hlen, hv0, Nat.cast_one, one_mul, zero_add, pow_one, mul_one] at hwalk
    exact (mul_pos (Real.exp_pos _)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))).trans_le hwalk
  exact ⟨⊤, u, v, huv, hconn, hpos, contactTheta_eq_zero_of_finite ⊤ 1 {u},
    contactCritRate_eq_top_of_finite ⊤ u, contactCritRate_eq_top_of_finite ⊤ v⟩

/-- Infinite bounded-degree witness on $\mathbb{N}$: the half-line graph $n \sim n + 1$ is
connected of maximum degree $\le 2$, satisfies $\lambda_c^{\mathrm{cp}}(G, 0) \ge 1 / 2$ and
$\theta_G^{\mathrm{cp}}(1 / 4, 0) = 0$, while $\lambda_c^{\mathrm{cp}}(\bot, 0) = \infty$. -/
theorem exists_infinite_connected_hammersley_witness :
    ∃ G : SimpleGraph ℕ, G.Connected ∧
      (∀ w : ℕ, (G.neighborSet w).Finite ∧ (G.neighborSet w).ncard ≤ 2) ∧
      contactThetaVert G (1 / 4) 0 = 0 ∧
      ENNReal.ofReal (2 : ℝ)⁻¹ ≤ contactCritRate G 0 ∧
      contactCritRate G 0 = contactCritRate G 1 ∧
      contactCritRate (⊥ : SimpleGraph ℕ) 0 = ⊤ := by
  let G : SimpleGraph ℕ := SimpleGraph.fromRel fun x y ↦ y = x + 1
  have hadj (x : ℕ) : G.Adj x (x + 1) := ⟨by omega, Or.inl rfl⟩
  have hconn : G.Connected := (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
    ⟨0, fun n ↦ Nat.rec .rfl (fun k ih ↦ ih.trans (hadj k).reachable) n⟩
  have hdeg (w : ℕ) : (G.neighborSet w).Finite ∧ (G.neighborSet w).ncard ≤ 2 := by
    have hsub : G.neighborSet w ⊆ ({w - 1, w + 1} : Set ℕ) := fun y ⟨_, hrel⟩ ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rcases hrel with rfl | rfl <;> omega
    have hfin : ({w - 1, w + 1} : Set ℕ).Finite := (Set.finite_singleton _).insert _
    exact ⟨hfin.subset hsub,
      (Set.ncard_le_ncard hsub hfin).trans ((Set.ncard_insert_le _ _).trans (by simp))⟩
  exact ⟨G, hconn, hdeg,
    contactTheta_eq_zero_of_neighborSet_ncard_le G hdeg (by norm_num) {0},
    le_contactCritRate_of_neighborSet_ncard_le G hdeg (by omega) 0,
    hconn.contactCritRate_eq 0 1, contactCritRate_bot 0⟩
end Witnesses
end ProbabilityTheory
end
