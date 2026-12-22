module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.MeasureTheory.Constructions.Cylinders

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Föllmer Oscillation Contraction and Dobrushin's Uniqueness Theorem

Coordinate-update closed subsets, Föllmer's single-site oscillation contraction operator,
quasilocal preservation of uniform locality under single-site conditional expectations, finite-sweep
total oscillation contraction, and Dobrushin's uniqueness theorem (restricted, full-space,
finite-volume, and product-subset forms) on $\Omega = \prod_{i \in I} \Xi_i$.

## Main declarations (`ProbabilityTheory.*`)

- `IsCoordUpdateClosed`, `isCoordUpdateClosed_univ_pi`, `IsCoordUpdateClosed.spliceConfig_mem`,
  `IsUniformlyLocalOn.abs_sub_le_tsum_of_single_site`: coordinate-update closure, splicing closure,
  and restricted global oscillation bounds.
- `cylinderEvents_eq_comap_restrict`, `isUniformlyLocalOn_indicator_of_cylinderEvents`,
  `isUniformlyLocalOn_indicator_of_comap_restrict`, `indicator_finset_pi_props`: cylinder
  $\sigma$-algebra restriction characterization and uniform locality / oscillation bounds for
  $\mathcal{F}_\Lambda$-measurable and finite cylinder-rectangle indicators.
- `dobrushinOscStep`, `summable_dobrushinOscStep`, `tsum_dobrushinOscStep_le`: Föllmer's
  single-site oscillation step $D_i^A(\pi) b$ and its row-sum contraction estimate.
- `IsUniformlyLocalOn.siteCondExp`, `abs_siteCondExp_sub_le_dobrushinOscStep`,
  `exists_list_foldl_dobrushinOscStep_tsum_le`,
  `SatisfiesDobrushinOn.exists_list_foldl_dobrushinOscStep`: quasilocal locality preservation and
  single-site / finite-sweep Föllmer oscillation contraction.
- `eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn`,
  `eq_of_isSiteDLRCompatible_of_satisfiesDobrushin`,
  `eq_of_isVolDLRCompatible_of_satisfiesDobrushin`,
  `eq_of_isSiteDLRCompatible_univ_pi_of_satisfiesDobrushinOn`,
  `eq_of_isSiteDLRCompatible_univ_pi_of_countable`: Dobrushin's uniqueness theorem and its global,
  finite-volume specification, and product-subset corollaries.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Coordinate-update closure and restricted global oscillation -/

section CoordUpdateClosed
variable {I : Type*} {Ξ : I → Type*}

/-- Coordinate-update closure of $A \subseteq \prod_{k \in I} \Xi_k$: replacing coordinate $j$ of
$\eta \in A$ by $\zeta_j$ ($\zeta \in A$) remains in $A$. -/
def IsCoordUpdateClosed (A : Set (∀ k, Ξ k)) : Prop :=
  ∀ η ∈ A, ∀ ζ ∈ A, ∀ j : I, updateCoord η j (ζ j) ∈ A

/-- Definitional unfolding of `IsCoordUpdateClosed`. -/
theorem isCoordUpdateClosed_def (A : Set (∀ k, Ξ k)) :
    IsCoordUpdateClosed A = ∀ η ∈ A, ∀ ζ ∈ A, ∀ j : I, updateCoord η j (ζ j) ∈ A := rfl

/-- Characterization of coordinate-update closure of $A$ by invariance under single-site
coordinate replacement. -/
@[simp, grind =] theorem isCoordUpdateClosed_iff {A : Set (∀ k, Ξ k)} :
    IsCoordUpdateClosed A ↔ ∀ η ∈ A, ∀ ζ ∈ A, ∀ j : I, updateCoord η j (ζ j) ∈ A := Iff.rfl

/-- Applying `updateCoord η j (ζ j)` stays inside a coordinate-update closed set $A$. -/
theorem IsCoordUpdateClosed.updateCoord_mem {A : Set (∀ k, Ξ k)} (hA : IsCoordUpdateClosed A)
    {η ζ : ∀ k, Ξ k} (hη : η ∈ A) (hζ : ζ ∈ A) (j : I) :
    updateCoord η j (ζ j) ∈ A := hA η hη ζ hζ j

/-- The empty configuration set is vacuously coordinate-update closed. -/
theorem isCoordUpdateClosed_empty : IsCoordUpdateClosed (∅ : Set (∀ k, Ξ k)) := fun _ hη ↦ hη.elim

/-- The full configuration space `Set.univ` is coordinate-update closed. -/
theorem isCoordUpdateClosed_univ : IsCoordUpdateClosed (Set.univ : Set (∀ k, Ξ k)) :=
  fun _ _ _ _ _ ↦ mem_univ _

/-- Every singleton configuration set `{ξ}` is coordinate-update closed. -/
theorem isCoordUpdateClosed_singleton (ξ : ∀ k, Ξ k) :
    IsCoordUpdateClosed ({ξ} : Set (∀ k, Ξ k)) := by simp

/-- Coordinate-update closed subsets are closed under binary intersection. -/
theorem IsCoordUpdateClosed.inter {A B : Set (∀ k, Ξ k)} (hA : IsCoordUpdateClosed A)
    (hB : IsCoordUpdateClosed B) : IsCoordUpdateClosed (A ∩ B) :=
  fun _ hη _ hζ j ↦ ⟨hA.updateCoord_mem hη.1 hζ.1 j, hB.updateCoord_mem hη.2 hζ.2 j⟩

/-- Every product subset $\prod_{k \in I} S_k$ (`Set.univ.pi S`) is coordinate-update closed. -/
theorem isCoordUpdateClosed_univ_pi (S : ∀ k, Set (Ξ k)) :
    IsCoordUpdateClosed (Set.univ.pi S) := fun η hη ζ hζ j k hk ↦ by
  rcases eq_or_ne k j with rfl | hkj
  · simpa using hζ k hk
  · simpa [updateCoord_of_ne hkj] using hη k hk

/-- A coordinate-update closed subset $A$ is closed under finite-subset configuration splicing
$\mathrm{sp}_\Gamma(\eta, \zeta)$. -/
theorem IsCoordUpdateClosed.spliceConfig_mem {A : Set (∀ k, Ξ k)} (hA : IsCoordUpdateClosed A)
    (Γ : Finset I) {η ζ : ∀ k, Ξ k} (hη : η ∈ A) (hζ : ζ ∈ A) : spliceConfig Γ η ζ ∈ A := by
  induction Γ using Finset.cons_induction with
  | empty => simpa using hζ
  | cons i Γ hi ih => rw [spliceConfig_cons hi]; exact hA.updateCoord_mem ih hη i

/-- Restricted finite-subset telescoping splice bound on a coordinate-update closed set $A$. -/
theorem abs_spliceConfig_sub_le_sum_of_single_site_on {A : Set (∀ k, Ξ k)}
    (hA : IsCoordUpdateClosed A) {g : (∀ k, Ξ k) → ℝ} {b : I → ℝ}
    (hb : ∀ j, ∀ η ∈ A, ∀ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b j)
    (Γ : Finset I) {η ζ : ∀ k, Ξ k} (hη : η ∈ A) (hζ : ζ ∈ A) :
    |g (spliceConfig Γ η ζ) - g ζ| ≤ ∑ j ∈ Γ, b j := by
  induction Γ using Finset.cons_induction with
  | empty => simp
  | cons i Γ hi ih =>
    have hsp : spliceConfig Γ η ζ ∈ A := hA.spliceConfig_mem Γ hη hζ
    have hcons : spliceConfig (Γ.cons i hi) η ζ ∈ A := hA.spliceConfig_mem (Γ.cons i hi) hη hζ
    rw [Finset.sum_cons]
    refine (abs_sub_le _ (g (spliceConfig Γ η ζ)) _).trans (add_le_add ?_ ih)
    refine hb i _ hcons _ hsp fun k hk ↦ ?_
    rw [spliceConfig_cons hi, updateCoord_of_ne hk]

/-- Restricted global oscillation bound $|g(\eta) - g(\zeta)| \le \sum_{j \in I} b_j$ for
$\eta, \zeta \in A$ when $A$ is coordinate-update closed and $g$ is uniformly local on $A$. -/
theorem IsUniformlyLocalOn.abs_sub_le_tsum_of_single_site {A : Set (∀ k, Ξ k)}
    {g : (∀ k, Ξ k) → ℝ} (hg : IsUniformlyLocalOn A g) (hA : IsCoordUpdateClosed A)
    {b : I → ℝ} (hsumm : Summable b) (hb_nonneg : ∀ j, 0 ≤ b j)
    (hb : ∀ j, ∀ η ∈ A, ∀ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b j)
    {η ζ : ∀ k, Ξ k} (hη : η ∈ A) (hζ : ζ ∈ A) : |g η - g ζ| ≤ ∑' j, b j := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨W, hW⟩ := isUniformlyLocalOn_iff.mp hg ε hε
  have hsp : spliceConfig W η ζ ∈ A := hA.spliceConfig_mem W hη hζ
  have h1 : |g η - g (spliceConfig W η ζ)| ≤ ε :=
    hW η hη (spliceConfig W η ζ) hsp fun k hk ↦ (spliceConfig_of_mem hk).symm
  have h2 : |g (spliceConfig W η ζ) - g ζ| ≤ ∑' j, b j :=
    (abs_spliceConfig_sub_le_sum_of_single_site_on hA hb W hη hζ).trans
      (hsumm.sum_le_tsum W fun j _ ↦ hb_nonneg j)
  linarith [abs_sub_le (g η) (g (spliceConfig W η ζ)) (g ζ)]
end CoordUpdateClosed

/-! ### Cylinder $\sigma$-algebra events and finite cylinder-rectangle indicators -/

section CylinderIndicatorLocality
variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- The cylinder $\sigma$-algebra $\mathcal{F}_\Delta = \sigma(\sigma_k : k \in \Delta)$ coincides
with the pullback of the product $\sigma$-algebra under coordinate restriction to $\Delta$. -/
theorem cylinderEvents_eq_comap_restrict (Δ : Set I) :
    cylinderEvents (X := Ξ) Δ =
      MeasurableSpace.comap (fun (ξ : ∀ k, Ξ k) (k : Δ) ↦ ξ k.val) inferInstance := by
  change (⨆ i ∈ Δ, MeasurableSpace.comap (fun σ : ∀ k, Ξ k ↦ σ i) inferInstance) =
    MeasurableSpace.comap (fun (ξ : ∀ k, Ξ k) (k : Δ) ↦ ξ k.val)
      (⨆ k : Δ, MeasurableSpace.comap (fun σ : ∀ j : Δ, Ξ j.val ↦ σ k) inferInstance)
  rw [MeasurableSpace.comap_iSup, iSup_subtype']
  exact iSup_congr fun _ ↦ by rw [MeasurableSpace.comap_comp]; rfl

/-- Summability of the finite-window indicator profile $b_j^0 = \mathbf{1}_{j \in \Lambda}$. -/
theorem summable_indicator_finset_one (Λ : Finset I) :
    Summable ((Λ : Set I).indicator (1 : I → ℝ)) :=
  summable_of_ne_finset_zero (s := Λ) fun _ hj ↦ indicator_of_notMem hj _

/-- Total sum $\sum_{j \in I} \mathbf{1}_{j \in \Lambda} = |\Lambda|$ for finite $\Lambda$. -/
theorem tsum_indicator_finset_one (Λ : Finset I) :
    ∑' j, (Λ : Set I).indicator (1 : I → ℝ) j = Λ.card := by
  rw [tsum_eq_sum (s := Λ) fun _ hj ↦ indicator_of_notMem hj _]
  exact (Finset.sum_congr rfl fun _ hj ↦ indicator_of_mem (Finset.mem_coe.mpr hj) _).trans (by simp)

private lemma indicator_eq_of_cylinderEvents {Δ : Set I} {E : Set (∀ k, Ξ k)}
    (hE : MeasurableSet[cylinderEvents Δ] E) {η ζ : ∀ k, Ξ k} (heq : ∀ k ∈ Δ, η k = ζ k) :
    E.indicator (1 : (∀ k, Ξ k) → ℝ) η = E.indicator (1 : (∀ k, Ξ k) → ℝ) ζ := by
  have hE' : MeasurableSet[MeasurableSpace.comap
      (fun (ξ : ∀ k, Ξ k) (k : Δ) ↦ ξ k.val) inferInstance] E :=
    cylinderEvents_eq_comap_restrict (Ξ := Ξ) Δ ▸ hE
  obtain ⟨B, _, rfl⟩ := hE'
  have hres : (fun k : Δ ↦ η k.val) = fun k : Δ ↦ ζ k.val := funext fun k ↦ heq k.val k.property
  exact indicator_const_eq_indicator_const (by simp [mem_preimage, hres])

/-- Every $\mathcal{F}_\Lambda$-measurable event has a product-measurable real indicator. -/
theorem measurable_indicator_one_of_cylinderEvents {Λ : Finset I} {E : Set (∀ k, Ξ k)}
    (hE : MeasurableSet[cylinderEvents (Λ : Set I)] E) :
    Measurable (E.indicator (1 : (∀ k, Ξ k) → ℝ)) :=
  measurable_const.indicator (cylinderEvents_le_pi E hE)

/-- For any finite $\Lambda \subseteq I$ and $\mathcal{F}_\Lambda$-measurable $E$, $\mathbf{1}_E$ is
uniformly local on every subset $A \subseteq \Omega$. -/
theorem isUniformlyLocalOn_indicator_of_cylinderEvents {Λ : Finset I} {E : Set (∀ k, Ξ k)}
    (hE : MeasurableSet[cylinderEvents (Λ : Set I)] E) (A : Set (∀ k, Ξ k)) :
    IsUniformlyLocalOn A (E.indicator (1 : (∀ k, Ξ k) → ℝ)) := by
  refine isUniformlyLocalOn_iff.mpr fun _ hε ↦ ⟨Λ, fun η _ ζ _ heq ↦ ?_⟩
  rw [indicator_eq_of_cylinderEvents hE fun k hk ↦ heq k (Finset.mem_coe.mp hk)]; simpa using hε.le

/-- Pullback-measurable formulation of `isUniformlyLocalOn_indicator_of_cylinderEvents`. -/
theorem isUniformlyLocalOn_indicator_of_comap_restrict {Λ : Finset I} {E : Set (∀ k, Ξ k)}
    (hE : MeasurableSet[MeasurableSpace.comap
      (fun (ξ : ∀ k, Ξ k) (k : Λ) ↦ ξ k.val) inferInstance] E) (A : Set (∀ k, Ξ k)) :
    IsUniformlyLocalOn A (E.indicator (1 : (∀ k, Ξ k) → ℝ)) :=
  isUniformlyLocalOn_indicator_of_cylinderEvents
    ((cylinderEvents_eq_comap_restrict (Ξ := Ξ) (Λ : Set I)).symm ▸ hE) A

/-- Single-site differences of an $\mathcal{F}_\Lambda$-measurable indicator satisfy
$|\mathbf{1}_E(\eta) - \mathbf{1}_E(\zeta)| \le \mathbf{1}_{j \in \Lambda}$. -/
theorem abs_indicator_sub_le_of_cylinderEvents {Λ : Finset I} {E : Set (∀ k, Ξ k)}
    (hE : MeasurableSet[cylinderEvents (Λ : Set I)] E) {j : I} {η ζ : ∀ k, Ξ k}
    (heq : ∀ k, k ≠ j → η k = ζ k) :
    |E.indicator (1 : (∀ k, Ξ k) → ℝ) η - E.indicator (1 : (∀ k, Ξ k) → ℝ) ζ| ≤
      (Λ : Set I).indicator (1 : I → ℝ) j := by
  by_cases hj : j ∈ (Λ : Set I)
  · rw [indicator_of_mem hj, Pi.one_apply]
    by_cases hη : η ∈ E <;> by_cases hζ : ζ ∈ E <;> simp [hη, hζ]
  · rw [indicator_of_notMem hj,
      indicator_eq_of_cylinderEvents hE fun k hk ↦ heq k fun hkj ↦ hj (hkj ▸ hk), sub_self,
      abs_zero]

/-- Single-site oscillation bound $\delta_j(\mathbf{1}_E; A) \le \mathbf{1}_{j \in \Lambda}$ for any
$\mathcal{F}_\Lambda$-measurable event $E$. -/
theorem siteOscOn_indicator_le_of_cylinderEvents {Λ : Finset I} {E : Set (∀ k, Ξ k)}
    (hE : MeasurableSet[cylinderEvents (Λ : Set I)] E) (A : Set (∀ k, Ξ k)) (j : I) :
    siteOscOn (E.indicator (1 : (∀ k, Ξ k) → ℝ)) A j ≤ (Λ : Set I).indicator (1 : I → ℝ) j :=
  siteOscOn_le_of_forall (indicator_nonneg (fun _ _ ↦ zero_le_one) j)
    fun _ _ _ _ heq ↦ abs_indicator_sub_le_of_cylinderEvents hE heq

/-- Packaged boundedness, measurability, uniform locality, and single-site oscillation bounds for
the indicator of any event measurable with respect to the pullback $\sigma$-algebra on $\Lambda$. -/
theorem indicator_cylinderEvents_props {Λ : Finset I} {E : Set (∀ k, Ξ k)}
    (hE : MeasurableSet[MeasurableSpace.comap
      (fun (ξ : ∀ k, Ξ k) (k : Λ) ↦ ξ k.val) inferInstance] E) (A : Set (∀ k, Ξ k)) :
    (∀ ξ, |E.indicator (1 : (∀ k, Ξ k) → ℝ) ξ| ≤ 1) ∧
      Measurable (E.indicator (1 : (∀ k, Ξ k) → ℝ)) ∧
      IsUniformlyLocalOn A (E.indicator (1 : (∀ k, Ξ k) → ℝ)) ∧
      (∀ j η ζ, (∀ k, k ≠ j → η k = ζ k) →
        |E.indicator (1 : (∀ k, Ξ k) → ℝ) η - E.indicator (1 : (∀ k, Ξ k) → ℝ) ζ| ≤
          (Λ : Set I).indicator (1 : I → ℝ) j) ∧
      Summable ((Λ : Set I).indicator (1 : I → ℝ)) ∧
      ∑' j, (Λ : Set I).indicator (1 : I → ℝ) j = Λ.card := by
  have hE' : MeasurableSet[cylinderEvents (Λ : Set I)] E :=
    (cylinderEvents_eq_comap_restrict (Ξ := Ξ) (Λ : Set I)).symm ▸ hE
  exact ⟨fun ξ ↦ by by_cases hξ : ξ ∈ E <;> simp [hξ],
    measurable_indicator_one_of_cylinderEvents hE',
    isUniformlyLocalOn_indicator_of_cylinderEvents hE' A,
    fun _ _ _ heq ↦ abs_indicator_sub_le_of_cylinderEvents hE' heq,
    summable_indicator_finset_one Λ, tsum_indicator_finset_one Λ⟩

/-- Every finite cylinder rectangle `(Λ : Set I).pi B` (`⋂ k ∈ Λ, Function.eval k ⁻¹' B k`) with
measurable factors is measurable with respect to `cylinderEvents (Λ : Set I)`. -/
theorem measurableSet_cylinderEvents_finset_pi {Λ : Finset I} {B : ∀ k, Set (Ξ k)}
    (hB : ∀ k ∈ Λ, MeasurableSet (B k)) :
    MeasurableSet[cylinderEvents (Λ : Set I)] ((Λ : Set I).pi B) := by
  rw [Set.pi_def]; exact MeasurableSet.biInter (Finset.countable_toSet Λ) fun k hk ↦
    (measurable_cylinderEvent_apply hk) (hB k (Finset.mem_coe.mp hk))

/-- Packaged boundedness, measurability, uniform locality, and single-site oscillation bounds for
any finite cylinder rectangle `(Λ : Set I).pi B = ⋂ k ∈ Λ, Function.eval k ⁻¹' B k`. -/
theorem indicator_finset_pi_props {Λ : Finset I} {B : ∀ k, Set (Ξ k)}
    (hB : ∀ k ∈ Λ, MeasurableSet (B k)) (A : Set (∀ k, Ξ k)) :
    (Λ : Set I).pi B = (⋂ k ∈ Λ, Function.eval k ⁻¹' B k) ∧
      (∀ ξ, |((Λ : Set I).pi B).indicator (1 : (∀ k, Ξ k) → ℝ) ξ| ≤ 1) ∧
      Measurable (((Λ : Set I).pi B).indicator (1 : (∀ k, Ξ k) → ℝ)) ∧
      IsUniformlyLocalOn A (((Λ : Set I).pi B).indicator (1 : (∀ k, Ξ k) → ℝ)) ∧
      (∀ j η ζ, (∀ k, k ≠ j → η k = ζ k) →
        |((Λ : Set I).pi B).indicator (1 : (∀ k, Ξ k) → ℝ) η -
          ((Λ : Set I).pi B).indicator (1 : (∀ k, Ξ k) → ℝ) ζ| ≤
          (Λ : Set I).indicator (1 : I → ℝ) j) ∧
      Summable ((Λ : Set I).indicator (1 : I → ℝ)) ∧
      ∑' j, (Λ : Set I).indicator (1 : I → ℝ) j = Λ.card := by
  have hmeas : MeasurableSet[MeasurableSpace.comap
      (fun (ξ : ∀ k, Ξ k) (k : Λ) ↦ ξ k.val) inferInstance] ((Λ : Set I).pi B) :=
    cylinderEvents_eq_comap_restrict (Ξ := Ξ) (Λ : Set I) ▸
      measurableSet_cylinderEvents_finset_pi hB
  exact ⟨by ext ξ; simp [Set.mem_pi], indicator_cylinderEvents_props hmeas A⟩
end CylinderIndicatorLocality

/-! ### Föllmer's single-site oscillation step -/

section DobrushinOscStep
variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Föllmer's single-site oscillation step $(D_i^A(\pi) b)_j$, equal to $0$ at $j = i$ and
$b_j + b_i C_{i, j}^A(\pi)$ for $j \neq i$. -/
noncomputable def dobrushinOscStep (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) (i : I) (b : I → ℝ) (j : I) : ℝ :=
  @ite _ (j = i) (Classical.propDecidable (j = i)) 0 (b j + b i * dobrushinEntryOn π A i j)

/-- Definitional unfolding of Föllmer's single-site oscillation step `dobrushinOscStep`. -/
theorem dobrushinOscStep_def (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (A : Set (∀ k, Ξ k))
    (i : I) (b : I → ℝ) (j : I) : dobrushinOscStep π A i b j =
      @ite _ (j = i) (Classical.propDecidable (j = i))
        0 (b j + b i * dobrushinEntryOn π A i j) := rfl

/-- Evaluating Föllmer's oscillation step $D_i^A(\pi) b$ at the updated site $i$ yields $0$. -/
@[simp, grind =] theorem dobrushinOscStep_same (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) (i : I) (b : I → ℝ) :
    dobrushinOscStep π A i b i = 0 := by simp [dobrushinOscStep_def]

/-- At any site $j \neq i$, $(D_i^A(\pi) b)_j = b_j + b_i C_{i, j}^A(\pi)$. -/
@[simp, grind =] theorem dobrushinOscStep_of_ne (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) {i j : I} (h : j ≠ i) (b : I → ℝ) :
    dobrushinOscStep π A i b j = b j + b i * dobrushinEntryOn π A i j := by
  simp [dobrushinOscStep_def, h]

/-- Applying Föllmer's oscillation step $D_i^A(\pi)$ to the zero oscillation profile yields $0$. -/
@[simp, grind =] theorem dobrushinOscStep_zero (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    (A : Set (∀ k, Ξ k)) (i j : I) : dobrushinOscStep π A i 0 j = 0 := by
  rcases eq_or_ne j i with rfl | hj <;> [simp; simp [dobrushinOscStep_of_ne π A hj]]

/-- Nonnegativity of Föllmer's oscillation step $D_i^A(\pi) b$ for nonnegative $b$. -/
theorem dobrushinOscStep_nonneg (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (A : Set (∀ k, Ξ k))
    (i : I) {b : I → ℝ} (hb : ∀ k, 0 ≤ b k) (j : I) : 0 ≤ dobrushinOscStep π A i b j := by
  rcases eq_or_ne j i with rfl | hj; · simp
  rw [dobrushinOscStep_of_ne π A hj]
  exact add_nonneg (hb j) (mul_nonneg (hb i) (dobrushinEntryOn_nonneg π A i j))

/-- Pointwise monotonicity of Föllmer's oscillation step $D_i^A(\pi)$. -/
theorem dobrushinOscStep_mono (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (A : Set (∀ k, Ξ k))
    (i : I) {b₁ b₂ : I → ℝ} (h : ∀ k, b₁ k ≤ b₂ k) (j : I) :
    dobrushinOscStep π A i b₁ j ≤ dobrushinOscStep π A i b₂ j := by
  rcases eq_or_ne j i with rfl | hj; · simp
  rw [dobrushinOscStep_of_ne π A hj, dobrushinOscStep_of_ne π A hj]
  exact add_le_add (h j) (mul_le_mul_of_nonneg_right (h i) (dobrushinEntryOn_nonneg π A i j))

/-- At every off-diagonal coordinate $j \neq i$, $(D_i^A(\pi) b)_j \ge b_j$ whenever $b_i \ge 0$. -/
theorem le_dobrushinOscStep_of_ne (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (A : Set (∀ k, Ξ k))
    {i j : I} (h : j ≠ i) {b : I → ℝ} (hbi : 0 ≤ b i) : b j ≤ dobrushinOscStep π A i b j := by
  rw [dobrushinOscStep_of_ne π A h]
  exact le_add_of_nonneg_right (mul_nonneg hbi (dobrushinEntryOn_nonneg π A i j))

/-- Summability of $D_i^A(\pi) b$ for nonnegative summable $b$ and summable $i$-th Dobrushin row. -/
theorem summable_dobrushinOscStep {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} {A : Set (∀ k, Ξ k)}
    {i : I} {b : I → ℝ} (hb_nonneg : ∀ k, 0 ≤ b k) (hb_summ : Summable b)
    (hrow_summ : Summable (dobrushinEntryOn π A i)) : Summable (dobrushinOscStep π A i b) := by
  refine Summable.of_nonneg_of_le (dobrushinOscStep_nonneg π A i hb_nonneg) (fun j ↦ ?_)
    (hb_summ.add (hrow_summ.mul_left (b i)))
  rcases eq_or_ne j i with rfl | hj
  · rw [dobrushinOscStep_same]
    exact add_nonneg (hb_nonneg j) (mul_nonneg (hb_nonneg j) (dobrushinEntryOn_nonneg π A j j))
  · rw [dobrushinOscStep_of_ne π A hj]

/-- One-step total oscillation bound $\sum_{k \in I} (D_i^A(\pi) b)_k \le \sum_{k \in I} b_k -
(1 - c) b_i$ when $\pi$ is boundary-only and $\sum_{k \in I} C_{i, k}^A(\pi) \le c$. -/
theorem tsum_dobrushinOscStep_le {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    (hπ : IsBoundaryOnlySiteKernel π) {A : Set (∀ k, Ξ k)} {i : I}
    {b : I → ℝ} (hb_nonneg : ∀ k, 0 ≤ b k) (hb_summ : Summable b)
    (hrow_summ : Summable (dobrushinEntryOn π A i))
    {c : ℝ} (hrow : ∑' k, dobrushinEntryOn π A i k ≤ c) :
    ∑' k, dobrushinOscStep π A i b k ≤ ∑' k, b k - (1 - c) * b i := by
  classical
  have hstep_summ : Summable (dobrushinOscStep π A i b) :=
    summable_dobrushinOscStep hb_nonneg hb_summ hrow_summ
  have hite_summ : Summable (fun k : I ↦ if k = i then b i else 0) :=
    summable_of_ne_finset_zero (s := {i}) fun k hk ↦ by simp [show k ≠ i by simpa using hk]
  have hlhs : (∑' k, dobrushinOscStep π A i b k) + b i =
      ∑' k, (dobrushinOscStep π A i b k + if k = i then b i else 0) := by
    rw [hstep_summ.tsum_add hite_summ, tsum_ite_eq]
  have hrhs : (∑' k, b k) + b i * ∑' k, dobrushinEntryOn π A i k =
      ∑' k, (b k + b i * dobrushinEntryOn π A i k) := by
    rw [hb_summ.tsum_add (hrow_summ.mul_left (b i)), tsum_mul_left]
  have hident : (∑' k, dobrushinOscStep π A i b k) + b i =
      (∑' k, b k) + b i * ∑' k, dobrushinEntryOn π A i k := by
    rw [hlhs, hrhs]; refine tsum_congr fun k ↦ ?_
    rcases eq_or_ne k i with rfl | hki <;> [simp [dobrushinEntryOn_self_eq_zero hπ A k]; simp [hki]]
  have hmul : b i * ∑' k, dobrushinEntryOn π A i k ≤ b i * c :=
    mul_le_mul_of_nonneg_left hrow (hb_nonneg i)
  linarith
end DobrushinOscStep

/-! ### Quasilocal locality preservation and Föllmer's single-site & finite-sweep contraction -/

section FollmerContraction
variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

private lemma ae_of_measure_eq_one_of_subset {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {S T : Set E}
    (hS : μ S = 1) (hT : MeasurableSet T) (hST : S ⊆ T) : ∀ᵐ x ∂μ, x ∈ T :=
  ae_iff.mpr ((prob_compl_eq_zero_iff hT).mpr (le_antisymm prob_le_one (hS ▸ measure_mono hST)))

private lemma abs_integral_sub_le_of_measure_eq_one {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {f₁ f₂ : E → ℝ} {M B : ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hM₁ : ∀ x, |f₁ x| ≤ M) (hM₂ : ∀ x, |f₂ x| ≤ M)
    {S : Set E} (hS : μ S = 1) (hB : ∀ x ∈ S, |f₁ x - f₂ x| ≤ B) :
    |∫ x, f₁ x ∂μ - ∫ x, f₂ x ∂μ| ≤ B := by
  rw [← integral_sub (integrable_of_abs_le μ hf₁ hM₁) (integrable_of_abs_le μ hf₂ hM₂)]
  have hT : MeasurableSet {x : E | ‖f₁ x - f₂ x‖ ≤ B} :=
    measurableSet_le (hf₁.sub hf₂).norm measurable_const
  have hae : ∀ᵐ x ∂μ, ‖f₁ x - f₂ x‖ ≤ B :=
    ae_of_measure_eq_one_of_subset hS hT fun x hx ↦ by
      rw [mem_ofPred_eq, Real.norm_eq_abs]; exact hB x hx
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae

private lemma exists_center_abs_sub_le_half_osc {α : Type*} {f : α → ℝ} {M B : ℝ}
    (hM : ∀ x, |f x| ≤ M) {S : Set α} (hosc : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ B) :
    ∃ m : ℝ, ∀ x ∈ S, |f x - m| ≤ B / 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, fun _ hx ↦ hx.elim⟩
  · have hbddA : BddAbove (f '' S) := by
      refine ⟨M, ?_⟩; rintro _ ⟨x, _, rfl⟩; exact (le_abs_self _).trans (hM x)
    have hbddB : BddBelow (f '' S) := by
      refine ⟨-M, ?_⟩; rintro _ ⟨x, _, rfl⟩; exact neg_le.mp ((neg_le_abs _).trans (hM x))
    let supS := sSup (f '' S); let infS := sInf (f '' S)
    have hdiff : supS - infS ≤ B := by
      rw [sub_le_iff_le_add]; refine csSup_le (hSne.image f) ?_; rintro _ ⟨x, hx, rfl⟩
      have hinf : f x - B ≤ infS := by
        refine le_csInf (hSne.image f) ?_; rintro _ ⟨y, hy, rfl⟩
        linarith [(abs_sub_le_iff.mp (hosc x hx y hy)).1]
      linarith
    refine ⟨(supS + infS) / 2, fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [csInf_le hbddB ⟨x, hx, rfl⟩, hdiff]
    · linarith [le_csSup hbddA ⟨x, hx, rfl⟩, hdiff]

/-- Under coordinate-update closure, single-site kernel invariance of $A$, and total-variation
quasilocality on $A$, `siteCondExp π i` preserves uniform locality on $A$ for bounded measurable
observables. -/
theorem IsUniformlyLocalOn.siteCondExp {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    {A : Set (∀ k, Ξ k)} (hA : IsCoordUpdateClosed A)
    (hA_inv : ∀ i, ∀ η ∈ A, π i η {x | updateCoord η i x ∈ A} = 1)
    (hql : IsTVQuasilocalOn π A) (i : I) [IsMarkovKernel (π i)]
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M)
    (hg_loc : IsUniformlyLocalOn A g) :
    IsUniformlyLocalOn A (ProbabilityTheory.siteCondExp π i g) := by
  refine isUniformlyLocalOn_iff.mpr fun ε hε ↦ ?_; classical
  let M' : ℝ := max M 0 + 1; have hM'_pos : 0 < M' := by positivity
  have hM' : ∀ ξ, |g ξ| ≤ M' := fun ξ ↦ (hM ξ).trans (by dsimp [M']; linarith [le_max_left M 0])
  obtain ⟨W₁, hW₁⟩ := isUniformlyLocalOn_iff.mp hg_loc (ε / 2) (half_pos hε)
  obtain ⟨W₂, hW₂⟩ := isTVQuasilocalOn_iff.mp hql i (ε / (4 * M')) (div_pos hε (by positivity))
  refine ⟨W₁ ∪ W₂, fun η hη ζ hζ heq ↦ ?_⟩
  rw [siteCondExp_apply, siteCondExp_apply]
  let fη : Ξ i → ℝ := fun x ↦ g (updateCoord η i x)
  let fζ : Ξ i → ℝ := fun x ↦ g (updateCoord ζ i x)
  have hfη_meas : Measurable fη := hg_meas.comp (measurable_updateCoord_right η i)
  have hfζ_meas : Measurable fζ := hg_meas.comp (measurable_updateCoord_right ζ i)
  have htv : probTvDist (π i η) (π i ζ) ≤ ε / (4 * M') :=
    hW₂ η hη ζ hζ fun k hk ↦ heq k (Finset.mem_union_right W₁ hk)
  have hpart1 : |∫ x, fη x ∂(π i η) - ∫ x, fη x ∂(π i ζ)| ≤ ε / 2 := by
    have hb := abs_integral_sub_integral_le_two_mul_probTvDist (π i η) (π i ζ) hfη_meas hM'_pos.le
      (Eventually.of_forall fun x ↦ hM' (updateCoord η i x))
      (Eventually.of_forall fun x ↦ hM' (updateCoord η i x))
    have hmul : 2 * M' * (ε / (4 * M')) = ε / 2 := by field_simp [hM'_pos.ne']; ring
    exact hb.trans ((mul_le_mul_of_nonneg_left htv (by positivity)).trans_eq hmul)
  have hpart2 : |∫ x, fη x ∂(π i ζ) - ∫ x, fζ x ∂(π i ζ)| ≤ ε / 2 :=
    abs_integral_sub_le_of_measure_eq_one hfη_meas hfζ_meas
      (fun x ↦ hM' (updateCoord η i x)) (fun x ↦ hM' (updateCoord ζ i x)) (hA_inv i ζ hζ)
      fun x hx ↦ by
        have hxη : updateCoord η i x ∈ A := by
          simpa using hA.updateCoord_mem hη (hx : updateCoord ζ i x ∈ A) i
        refine hW₁ _ hxη _ hx fun k hk ↦ ?_; rcases eq_or_ne k i with rfl | hki; · simp
        rw [updateCoord_of_ne hki, updateCoord_of_ne hki, heq k (Finset.mem_union_left W₂ hk)]
  linarith [abs_sub_le (∫ x, fη x ∂(π i η)) (∫ x, fη x ∂(π i ζ)) (∫ x, fζ x ∂(π i ζ))]

/-- A boundary-only single-site conditional expectation $\Pi_i g$ has zero oscillation at $i$. -/
theorem abs_siteCondExp_sub_eq_zero_of_eq_outside
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (hπ : IsBoundaryOnlySiteKernel π)
    (i : I) (g : (∀ k, Ξ k) → ℝ) {η ζ : ∀ k, Ξ k} (heq : ∀ k, k ≠ i → η k = ζ k) :
    |siteCondExp π i g η - siteCondExp π i g ζ| = 0 := by
  have hker : π i η = π i ζ := isBoundaryOnlySiteKernel_iff.mp hπ i η ζ heq
  have hfun : (fun x : Ξ i ↦ g (updateCoord η i x)) = fun x : Ξ i ↦ g (updateCoord ζ i x) := by
    ext x; congr 1; ext k; rcases eq_or_ne k i with rfl | hki
    · simp
    · rw [updateCoord_of_ne hki, updateCoord_of_ne hki, heq k hki]
  rw [siteCondExp_apply, siteCondExp_apply, hker, hfun, sub_self, abs_zero]

/-- Föllmer's single-site oscillation contraction bound: if $|g(\eta) - g(\zeta)| \le b_k$ on $A$
for pairs agreeing outside $\{k\}$, then $|(\Pi_i g)(\eta) - (\Pi_i g)(\zeta)| \le
(D_i^A(\pi) b)_j$ on $A$ for pairs agreeing outside $\{j\}$. -/
theorem abs_siteCondExp_sub_le_dobrushinOscStep
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (hπ : IsBoundaryOnlySiteKernel π)
    {A : Set (∀ k, Ξ k)} (hA : IsCoordUpdateClosed A)
    (hA_inv : ∀ i, ∀ η ∈ A, π i η {x | updateCoord η i x ∈ A} = 1)
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M)
    {b : I → ℝ}
    (hb : ∀ k, ∀ η ∈ A, ∀ ζ ∈ A, (∀ l, l ≠ k → η l = ζ l) → |g η - g ζ| ≤ b k)
    (i j : I) [IsMarkovKernel (π i)]
    {η ζ : ∀ k, Ξ k} (hη : η ∈ A) (hζ : ζ ∈ A) (heq : ∀ k, k ≠ j → η k = ζ k) :
    |siteCondExp π i g η - siteCondExp π i g ζ| ≤ dobrushinOscStep π A i b j := by
  rcases eq_or_ne j i with rfl | hij
  · rw [dobrushinOscStep_same, abs_siteCondExp_sub_eq_zero_of_eq_outside hπ j g heq]
  · rw [dobrushinOscStep_of_ne π A hij, siteCondExp_apply, siteCondExp_apply]
    have hbi : 0 ≤ b i := by simpa using hb i η hη η hη fun _ _ ↦ rfl
    let fη : Ξ i → ℝ := fun x ↦ g (updateCoord η i x)
    let fζ : Ξ i → ℝ := fun x ↦ g (updateCoord ζ i x)
    have hfη_meas : Measurable fη := hg_meas.comp (measurable_updateCoord_right η i)
    have hfζ_meas : Measurable fζ := hg_meas.comp (measurable_updateCoord_right ζ i)
    have hfη_int_η : Integrable fη (π i η) :=
      integrable_of_abs_le (π i η) hfη_meas fun x ↦ hM (updateCoord η i x)
    have hfη_int_ζ : Integrable fη (π i ζ) :=
      integrable_of_abs_le (π i ζ) hfη_meas fun x ↦ hM (updateCoord η i x)
    let S : Set (Ξ i) := {x : Ξ i | updateCoord η i x ∈ A}
    have hoscS : ∀ x ∈ S, ∀ y ∈ S, |fη x - fη y| ≤ b i := fun x hx y hy ↦
      hb i _ hx _ hy fun l hli ↦ by rw [updateCoord_of_ne hli, updateCoord_of_ne hli]
    obtain ⟨m, hmS⟩ := exists_center_abs_sub_le_half_osc (fun x ↦ hM (updateCoord η i x)) hoscS
    have hEm_meas : MeasurableSet {x : Ξ i | ‖fη x - m‖ ≤ b i / 2} :=
      measurableSet_le (hfη_meas.sub_const m).norm measurable_const
    have hmS' : S ⊆ {x : Ξ i | ‖fη x - m‖ ≤ b i / 2} := fun x hx ↦ by
      rw [mem_ofPred_eq, Real.norm_eq_abs]; exact hmS x hx
    have hSζ_sub : {x : Ξ i | updateCoord ζ i x ∈ A} ⊆ S := fun x hx ↦ by
      have hupd : updateCoord η i x = updateCoord η i (updateCoord ζ i x i) := by simp
      rw [mem_ofPred_eq, hupd]; exact hA.updateCoord_mem hη hx i
    have hpart1 : |∫ x, fη x ∂(π i η) - ∫ x, fη x ∂(π i ζ)| ≤
        b i * dobrushinEntryOn π A i j := by
      have hshift : ∫ x, fη x ∂(π i η) - ∫ x, fη x ∂(π i ζ) =
          ∫ x, (fη x - m) ∂(π i η) - ∫ x, (fη x - m) ∂(π i ζ) := by
        rw [integral_sub hfη_int_η (integrable_const m),
          integral_sub hfη_int_ζ (integrable_const m), integral_const, integral_const]
        simp
      rw [hshift]
      have htv := abs_integral_sub_integral_le_two_mul_probTvDist (π i η) (π i ζ)
        (hfη_meas.sub_const m) (div_nonneg hbi zero_le_two)
        ((ae_of_measure_eq_one_of_subset (hA_inv i η hη) hEm_meas hmS').mono fun _ hx ↦ by
          rwa [← Real.norm_eq_abs])
        ((ae_of_measure_eq_one_of_subset (hA_inv i ζ hζ) hEm_meas
          (hSζ_sub.trans hmS')).mono fun _ hx ↦ by rwa [← Real.norm_eq_abs])
      rw [show 2 * (b i / 2) = b i by ring] at htv; exact htv.trans
        (mul_le_mul_of_nonneg_left (probTvDist_le_dobrushinEntryOn π A i j hη hζ heq) hbi)
    have hpart2 : |∫ x, fη x ∂(π i ζ) - ∫ x, fζ x ∂(π i ζ)| ≤ b j :=
      abs_integral_sub_le_of_measure_eq_one hfη_meas hfζ_meas
        (fun x ↦ hM (updateCoord η i x)) (fun x ↦ hM (updateCoord ζ i x)) (hA_inv i ζ hζ)
        fun x hx ↦ hb j _ (hSζ_sub hx) _ hx fun l hlj ↦ by
          rcases eq_or_ne l i with rfl | hli; · simp
          rw [updateCoord_of_ne hli, updateCoord_of_ne hli, heq l hlj]
    linarith [abs_sub_le (∫ x, fη x ∂(π i η)) (∫ x, fη x ∂(π i ζ)) (∫ x, fζ x ∂(π i ζ))]

/-- Oscillation-supremum formulation $\delta_j(\Pi_i g; A) \le (D_i^A(\pi) b)_j$. -/
theorem siteOscOn_siteCondExp_le_dobrushinOscStep
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (hπ : IsBoundaryOnlySiteKernel π)
    {A : Set (∀ k, Ξ k)} (hA : IsCoordUpdateClosed A)
    (hA_inv : ∀ i, ∀ η ∈ A, π i η {x | updateCoord η i x ∈ A} = 1)
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M)
    {b : I → ℝ} (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb : ∀ k, ∀ η ∈ A, ∀ ζ ∈ A, (∀ l, l ≠ k → η l = ζ l) → |g η - g ζ| ≤ b k)
    (i j : I) [IsMarkovKernel (π i)] :
    siteOscOn (siteCondExp π i g) A j ≤ dobrushinOscStep π A i b j :=
  siteOscOn_le_of_forall (dobrushinOscStep_nonneg π A i hb_nonneg j) fun _ hη _ hζ heq ↦
    abs_siteCondExp_sub_le_dobrushinOscStep hπ hA hA_inv hg_meas hM hb i j hη hζ heq

private lemma foldl_dobrushinOscStep_props
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (hπ : IsBoundaryOnlySiteKernel π)
    {A : Set (∀ k, Ξ k)} (hsumm : ∀ i, Summable (dobrushinEntryOn π A i))
    {c : ℝ} (hc : c ≤ 1) (hrow : ∀ i, ∑' j, dobrushinEntryOn π A i j ≤ c)
    {L : List I} (hL : L.Nodup) {b : I → ℝ} (hb_nonneg : ∀ k, 0 ≤ b k) (hb_summ : Summable b) :
    (∀ k, 0 ≤ L.foldl (fun u i ↦ dobrushinOscStep π A i u) b k) ∧
      Summable (L.foldl (fun u i ↦ dobrushinOscStep π A i u) b) ∧
      ∑' k, L.foldl (fun u i ↦ dobrushinOscStep π A i u) b k ≤
        ∑' k, b k - (1 - c) * (L.map b).sum := by
  induction L generalizing b with
  | nil => simp [hb_nonneg, hb_summ]
  | cons i L ih =>
    obtain ⟨hiL, hL'⟩ := List.nodup_cons.mp hL
    let b' := dobrushinOscStep π A i b
    have hb'_nonneg : ∀ k, 0 ≤ b' k := dobrushinOscStep_nonneg π A i hb_nonneg
    have hb'_summ : Summable b' := summable_dobrushinOscStep hb_nonneg hb_summ (hsumm i)
    obtain ⟨hnn, hsm, htsum⟩ := ih hL' hb'_nonneg hb'_summ
    have hstep : ∑' k, b' k ≤ ∑' k, b k - (1 - c) * b i :=
      tsum_dobrushinOscStep_le hπ hb_nonneg hb_summ (hsumm i) (hrow i)
    have hmap_le : (L.map b).sum ≤ (L.map b').sum :=
      List.sum_le_sum fun j hj ↦
        le_dobrushinOscStep_of_ne π A (fun hji : j = i ↦ hiL (hji ▸ hj)) (hb_nonneg i)
    have hmul_le : (1 - c) * (L.map b).sum ≤ (1 - c) * (L.map b').sum :=
      mul_le_mul_of_nonneg_left hmap_le (sub_nonneg.mpr hc)
    refine ⟨hnn, hsm, ?_⟩; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; linarith

/-- Finite-sweep total oscillation contraction: if $\pi$ is boundary-only and every row of
$C^A(\pi)$ is summable with sum $\le c < 1$, then for every nonnegative summable profile $b$ there
exists a duplicate-free finite sweep $L$ contracting $\sum_k b_k$ by at most $1 - (1 - c) / 2$. -/
theorem exists_list_foldl_dobrushinOscStep_tsum_le
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (hπ : IsBoundaryOnlySiteKernel π)
    {A : Set (∀ k, Ξ k)} (hsumm : ∀ i, Summable (dobrushinEntryOn π A i))
    {c : ℝ} (hc : c < 1) (hrow : ∀ i, ∑' j, dobrushinEntryOn π A i j ≤ c)
    {b : I → ℝ} (hb_nonneg : ∀ k, 0 ≤ b k) (hb_summ : Summable b) :
    ∃ L : List I, L.Nodup ∧
      (∀ k, 0 ≤ L.foldl (fun u i ↦ dobrushinOscStep π A i u) b k) ∧
      Summable (L.foldl (fun u i ↦ dobrushinOscStep π A i u) b) ∧
      ∑' k, L.foldl (fun u i ↦ dobrushinOscStep π A i u) b k ≤
        (1 - (1 - c) / 2) * ∑' k, b k := by
  classical
  have hS_nn : 0 ≤ ∑' k, b k := tsum_nonneg hb_nonneg
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · refine ⟨[], List.nodup_nil, hb_nonneg, hb_summ, ?_⟩; simp [← hS0]
  · have hhalf : (1 / 2 : ℝ) * ∑' k, b k < ∑' k, b k := by linarith
    obtain ⟨F, hF⟩ := ((tendsto_order.mp hb_summ.hasSum).1 _ hhalf).exists
    obtain ⟨hnn, hsm, htsum⟩ :=
      foldl_dobrushinOscStep_props hπ hsumm hc.le hrow F.nodup_toList hb_nonneg hb_summ
    refine ⟨F.toList, F.nodup_toList, hnn, hsm, ?_⟩
    rw [show (F.toList.map b).sum = ∑ k ∈ F, b k by simp] at htsum
    have hdrop : (1 - c) * ((1 / 2 : ℝ) * ∑' k, b k) ≤ (1 - c) * ∑ k ∈ F, b k :=
      mul_le_mul_of_nonneg_left hF.le (sub_nonneg.mpr hc.le)
    linarith

/-- Uniform finite-sweep contraction factor $\theta \in (0, 1)$ under `SatisfiesDobrushinOn π A`. -/
theorem SatisfiesDobrushinOn.exists_list_foldl_dobrushinOscStep
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (hπ : IsBoundaryOnlySiteKernel π)
    {A : Set (∀ k, Ξ k)} (hdob : SatisfiesDobrushinOn π A) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ b : I → ℝ, (∀ k, 0 ≤ b k) → Summable b →
      ∃ L : List I, L.Nodup ∧
        (∀ k, 0 ≤ L.foldl (fun u i ↦ dobrushinOscStep π A i u) b k) ∧
        Summable (L.foldl (fun u i ↦ dobrushinOscStep π A i u) b) ∧
        ∑' k, L.foldl (fun u i ↦ dobrushinOscStep π A i u) b k ≤ θ * ∑' k, b k := by
  obtain ⟨hsumm, c₀, hc₀, hrow₀⟩ := satisfiesDobrushinOn_iff.mp hdob
  let c : ℝ := max c₀ 0
  have hrow : ∀ i, ∑' j, dobrushinEntryOn π A i j ≤ c := fun i ↦ (hrow₀ i).trans (le_max_left _ _)
  refine ⟨1 - (1 - c) / 2, ⟨by linarith [le_max_right c₀ 0, max_lt hc₀ zero_lt_one],
    by linarith [max_lt hc₀ zero_lt_one]⟩, fun _ hb_nn hb_sm ↦
    exists_list_foldl_dobrushinOscStep_tsum_le hπ hsumm (max_lt hc₀ zero_lt_one) hrow hb_nn
      hb_sm⟩
end FollmerContraction

/-! ### Restricted, global, finite-volume, and product-subset Dobrushin uniqueness -/

section DobrushinUniqueness
variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

private lemma abs_integral_sub_const_le_of_ae {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {f : α → ℝ} (hf : Integrable f Q) {c D : ℝ}
    (hae : ∀ᵐ x ∂Q, |f x - c| ≤ D) : |∫ x, f x ∂Q - c| ≤ D := by
  have hsub : ∫ x, f x ∂Q - c = ∫ x, (f x - c) ∂Q := by
    rw [integral_sub hf (integrable_const c), integral_const]; simp
  have hb : ∀ᵐ x ∂Q, ‖f x - c‖ ≤ D := hae.mono fun _ hx ↦ by rwa [Real.norm_eq_abs]
  rw [hsub]; simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb

private lemma foldl_siteCondExp_props
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π) {A : Set (∀ k, Ξ k)} (hA : IsCoordUpdateClosed A)
    (hA_inv : ∀ i, ∀ η ∈ A, π i η {x | updateCoord η i x ∈ A} = 1)
    (hql : IsTVQuasilocalOn π A) (L : List I)
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M)
    (hg_loc : IsUniformlyLocalOn A g) {b : I → ℝ}
    (hb : ∀ j, ∀ η ∈ A, ∀ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b j) :
    Measurable (L.foldl (fun f i ↦ siteCondExp π i f) g) ∧
      (∀ ξ, |L.foldl (fun f i ↦ siteCondExp π i f) g ξ| ≤ M) ∧
      IsUniformlyLocalOn A (L.foldl (fun f i ↦ siteCondExp π i f) g) ∧
      ∀ j, ∀ η ∈ A, ∀ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) →
        |L.foldl (fun f i ↦ siteCondExp π i f) g η -
          L.foldl (fun f i ↦ siteCondExp π i f) g ζ| ≤
          L.foldl (fun u i ↦ dobrushinOscStep π A i u) b j := by
  induction L generalizing g b with
  | nil => exact ⟨hg_meas, hM, hg_loc, hb⟩
  | cons i L ih =>
    exact ih (measurable_siteCondExp π i hg_meas) (abs_siteCondExp_le π i hM)
      (hg_loc.siteCondExp hA hA_inv hql i hg_meas hM)
      fun j _ hη _ hζ heq ↦
        abs_siteCondExp_sub_le_dobrushinOscStep hπ hA hA_inv hg_meas hM hb i j hη hζ heq

private lemma integral_foldl_siteCondExp_eq
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    {Q : Measure (∀ k, Ξ k)} (hQ : IsSiteDLRCompatible π Q) (L : List I)
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M) :
    ∫ ξ, L.foldl (fun f i ↦ siteCondExp π i f) g ξ ∂Q = ∫ ξ, g ξ ∂Q := by
  induction L generalizing g with
  | nil => rfl
  | cons i L ih =>
    exact (ih (measurable_siteCondExp π i hg_meas) (abs_siteCondExp_le π i hM)).trans
      (isSiteDLRCompatible_iff.mp hQ i g hg_meas ⟨M, hM⟩).symm

/-- Under the restricted Dobrushin hypotheses on $A$, any two $\pi$-compatible probability measures
concentrated on $A$ assign identical expectations to every bounded measurable observable uniformly
local on $A$ with summable single-site oscillations on $A$. -/
theorem integral_eq_of_isUniformlyLocalOn_of_satisfiesDobrushinOn
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π)
    {A : Set (∀ k, Ξ k)} (hA_meas : MeasurableSet A) (hA : IsCoordUpdateClosed A)
    (hA_inv : ∀ i, ∀ η ∈ A, π i η {x | updateCoord η i x ∈ A} = 1)
    (hql : IsTVQuasilocalOn π A) (hdob : SatisfiesDobrushinOn π A)
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsSiteDLRCompatible π Q₁) (hQ₂ : IsSiteDLRCompatible π Q₂)
    (hQ₁A : Q₁ A = 1) (hQ₂A : Q₂ A = 1)
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M)
    (hg_loc : IsUniformlyLocalOn A g)
    {b₀ : I → ℝ} (hb₀_nonneg : ∀ j, 0 ≤ b₀ j) (hb₀_summ : Summable b₀)
    (hb₀ : ∀ j, ∀ η ∈ A, ∀ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b₀ j) :
    ∫ ξ, g ξ ∂Q₁ = ∫ ξ, g ξ ∂Q₂ := by
  obtain ⟨η₀, hη₀⟩ : A.Nonempty := nonempty_of_measure_ne_zero (hQ₁A.symm ▸ one_ne_zero)
  have hQ₁_ae : ∀ᵐ ξ ∂Q₁, ξ ∈ A := ae_iff.mpr ((prob_compl_eq_zero_iff hA_meas).mpr hQ₁A)
  have hQ₂_ae : ∀ᵐ ξ ∂Q₂, ξ ∈ A := ae_iff.mpr ((prob_compl_eq_zero_iff hA_meas).mpr hQ₂A)
  obtain ⟨θ, ⟨hθ_pos, hθ_lt⟩, hcontract⟩ := hdob.exists_list_foldl_dobrushinOscStep hπ
  have hiter : ∀ n : ℕ, ∃ (gn : (∀ k, Ξ k) → ℝ) (bn : I → ℝ),
      (∫ ξ, gn ξ ∂Q₁ = ∫ ξ, g ξ ∂Q₁) ∧ (∫ ξ, gn ξ ∂Q₂ = ∫ ξ, g ξ ∂Q₂) ∧
      (∀ j, 0 ≤ bn j) ∧ Summable bn ∧ Measurable gn ∧ (∀ ξ, |gn ξ| ≤ M) ∧
      IsUniformlyLocalOn A gn ∧
      (∀ j, ∀ η ∈ A, ∀ ζ ∈ A, (∀ k, k ≠ j → η k = ζ k) → |gn η - gn ζ| ≤ bn j) ∧
      ∑' j, bn j ≤ θ ^ n * ∑' j, b₀ j := by
    intro n; induction n with
    | zero => exact ⟨g, b₀, rfl, rfl, hb₀_nonneg, hb₀_summ, hg_meas, hM, hg_loc, hb₀, by simp⟩
    | succ n ih =>
      obtain ⟨gn, bn, hI₁, hI₂, hbn_nn, hbn_sm, hgn_m, hgn_M, hgn_loc, hbn_osc, hbn_tsum⟩ := ih
      obtain ⟨L, _, hb'_nn, hb'_sm, hb'_tsum⟩ := hcontract bn hbn_nn hbn_sm
      obtain ⟨hg'_m, hg'_M, hg'_loc, hg'_osc⟩ :=
        foldl_siteCondExp_props hπ hA hA_inv hql L hgn_m hgn_M hgn_loc hbn_osc
      refine ⟨L.foldl (fun f i ↦ siteCondExp π i f) gn,
        L.foldl (fun u i ↦ dobrushinOscStep π A i u) bn,
        (integral_foldl_siteCondExp_eq hQ₁ L hgn_m hgn_M).trans hI₁,
        (integral_foldl_siteCondExp_eq hQ₂ L hgn_m hgn_M).trans hI₂,
        hb'_nn, hb'_sm, hg'_m, hg'_M, hg'_loc, hg'_osc, ?_⟩
      calc ∑' j, L.foldl (fun u i ↦ dobrushinOscStep π A i u) bn j
        _ ≤ θ * ∑' j, bn j := hb'_tsum
        _ ≤ θ * (θ ^ n * ∑' j, b₀ j) := mul_le_mul_of_nonneg_left hbn_tsum hθ_pos.le
        _ = θ ^ (n + 1) * ∑' j, b₀ j := by rw [pow_succ', mul_assoc]
  have hbound : ∀ n : ℕ, |∫ ξ, g ξ ∂Q₁ - ∫ ξ, g ξ ∂Q₂| ≤ 2 * (θ ^ n * ∑' j, b₀ j) := by
    intro n
    obtain ⟨gn, bn, hI₁, hI₂, hbn_nn, hbn_sm, hgn_m, hgn_M, hgn_loc, hbn_osc, hbn_tsum⟩ := hiter n
    rw [← hI₁, ← hI₂]
    have hglob : ∀ ξ ∈ A, |gn ξ - gn η₀| ≤ θ ^ n * ∑' j, b₀ j := fun ξ hξ ↦
      (hgn_loc.abs_sub_le_tsum_of_single_site hA hbn_sm hbn_nn hbn_osc hξ hη₀).trans hbn_tsum
    have hb₁ := abs_integral_sub_const_le_of_ae Q₁ (integrable_of_abs_le Q₁ hgn_m hgn_M)
      (hQ₁_ae.mono hglob)
    have hb₂ := abs_integral_sub_const_le_of_ae Q₂ (integrable_of_abs_le Q₂ hgn_m hgn_M)
      (hQ₂_ae.mono hglob)
    have htri := abs_sub_le (∫ ξ, gn ξ ∂Q₁) (gn η₀) (∫ ξ, gn ξ ∂Q₂)
    rw [abs_sub_comm (gn η₀)] at htri
    linarith
  have htend : Tendsto (fun n : ℕ ↦ 2 * (θ ^ n * ∑' j, b₀ j)) atTop (𝓝 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).mul_const (∑' j, b₀ j)).const_mul 2
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' htend hbound))

/-- **Restricted Dobrushin uniqueness theorem**: if $\pi$ is a boundary-only single-site Markov
kernel family and $A \subseteq \Omega$ is a measurable coordinate-update closed subset invariant
under $\pi$ on which $\pi$ is total-variation quasilocal and satisfies Dobrushin's uniqueness
condition, then at most one $\pi$-compatible probability measure gives full mass to $A$. -/
theorem eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π)
    {A : Set (∀ k, Ξ k)} (hA_meas : MeasurableSet A) (hA : IsCoordUpdateClosed A)
    (hA_inv : ∀ i, ∀ η ∈ A, π i η {x | updateCoord η i x ∈ A} = 1)
    (hql : IsTVQuasilocalOn π A) (hdob : SatisfiesDobrushinOn π A)
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsSiteDLRCompatible π Q₁) (hQ₂ : IsSiteDLRCompatible π Q₂)
    (hQ₁A : Q₁ A = 1) (hQ₂A : Q₂ A = 1) : Q₁ = Q₂ := by
  refine ext_of_generate_finite (squareCylinders fun i ↦ {s : Set (Ξ i) | MeasurableSet s})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      fun _ ↦ MeasurableSet.univ)
    (fun E hE ↦ ?_) (by simp)
  obtain ⟨Λ, B, hB_univ, rfl⟩ := hE
  have hB : ∀ k ∈ Λ, MeasurableSet (B k) := fun k _ ↦ hB_univ k (mem_univ k)
  obtain ⟨_, h_bdd, h_meas, h_loc, h_osc, h_summ, _⟩ := indicator_finset_pi_props hB A
  have hE_meas : MeasurableSet ((Λ : Set I).pi B) :=
    MeasurableSet.pi (Finset.countable_toSet Λ) fun k hk ↦ hB k (Finset.mem_coe.mp hk)
  have hint := integral_eq_of_isUniformlyLocalOn_of_satisfiesDobrushinOn
    hπ hA_meas hA hA_inv hql hdob hQ₁ hQ₂ hQ₁A hQ₂A h_meas h_bdd h_loc
    (fun j ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) j) h_summ
    fun j η _ ζ _ heq ↦ h_osc j η ζ heq
  rw [integral_indicator_one hE_meas, integral_indicator_one hE_meas,
    measureReal_def, measureReal_def] at hint
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q₁ _) (measure_ne_top Q₂ _)).mp hint

/-- **Full-space Dobrushin uniqueness theorem**: if $\pi$ is boundary-only, total-variation
quasilocal, and satisfies Dobrushin's uniqueness condition on $\Omega$, then at most one probability
measure is single-site DLR Gibbs compatible with $\pi$. -/
theorem eq_of_isSiteDLRCompatible_of_satisfiesDobrushin
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π) (hql : IsTVQuasilocal π) (hdob : SatisfiesDobrushin π)
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsSiteDLRCompatible π Q₁) (hQ₂ : IsSiteDLRCompatible π Q₂) : Q₁ = Q₂ :=
  eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn hπ MeasurableSet.univ isCoordUpdateClosed_univ
    (fun i η _ ↦ by simp) (isTVQuasilocal_def π ▸ hql) (satisfiesDobrushin_def π ▸ hdob)
    hQ₁ hQ₂ measure_univ measure_univ

/-- Restricted Dobrushin uniqueness for finite-volume specifications $\gamma$ via their induced
single-site marginals `inducedSiteKernel γ`. -/
theorem eq_of_isVolDLRCompatible_of_satisfiesDobrushinOn
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} [∀ i, IsMarkovKernel (γ {i})]
    (hγ : IsBoundaryOnlyVolKernel γ)
    {A : Set (∀ k, Ξ k)} (hA_meas : MeasurableSet A) (hA : IsCoordUpdateClosed A)
    (hA_inv : ∀ i, ∀ η ∈ A, inducedSiteKernel γ i η {x | updateCoord η i x ∈ A} = 1)
    (hql : IsTVQuasilocalOn (inducedSiteKernel γ) A)
    (hdob : SatisfiesDobrushinOn (inducedSiteKernel γ) A)
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsVolDLRCompatible γ Q₁) (hQ₂ : IsVolDLRCompatible γ Q₂)
    (hQ₁A : Q₁ A = 1) (hQ₂A : Q₂ A = 1) : Q₁ = Q₂ :=
  eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn hγ.inducedSiteKernel hA_meas hA hA_inv hql hdob
    hQ₁.isSiteDLRCompatible_inducedSiteKernel hQ₂.isSiteDLRCompatible_inducedSiteKernel hQ₁A hQ₂A

/-- **Finite-volume specification Dobrushin uniqueness**: if $\gamma$ is boundary-only and its
single-site marginal family `inducedSiteKernel γ` is total-variation quasilocal and satisfies
Dobrushin's condition, then at most one probability measure is finite-volume DLR Gibbs compatible
with $\gamma$. -/
theorem eq_of_isVolDLRCompatible_of_satisfiesDobrushin
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} [∀ i, IsMarkovKernel (γ {i})]
    (hγ : IsBoundaryOnlyVolKernel γ)
    (hql : IsTVQuasilocal (inducedSiteKernel γ))
    (hdob : SatisfiesDobrushin (inducedSiteKernel γ))
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsVolDLRCompatible γ Q₁) (hQ₂ : IsVolDLRCompatible γ Q₂) : Q₁ = Q₂ :=
  eq_of_isSiteDLRCompatible_of_satisfiesDobrushin hγ.inducedSiteKernel hql hdob
    hQ₁.isSiteDLRCompatible_inducedSiteKernel hQ₂.isSiteDLRCompatible_inducedSiteKernel

/-- **Product-subset Dobrushin uniqueness**: on a measurable product subset
$A = \prod_{i \in I} S_i$ (`Set.univ.pi S`) with $\pi_i(\eta, S_i) = 1$ for all $\eta \in A$,
quasilocality and Dobrushin's condition on $A$ force uniqueness of compatible probability measures
concentrated on $A$. -/
theorem eq_of_isSiteDLRCompatible_univ_pi_of_satisfiesDobrushinOn
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π)
    {S : ∀ i, Set (Ξ i)} (hS_meas : MeasurableSet (Set.univ.pi S))
    (hS_inv : ∀ i, ∀ η ∈ Set.univ.pi S, π i η (S i) = 1)
    (hql : IsTVQuasilocalOn π (Set.univ.pi S))
    (hdob : SatisfiesDobrushinOn π (Set.univ.pi S))
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsSiteDLRCompatible π Q₁) (hQ₂ : IsSiteDLRCompatible π Q₂)
    (hQ₁S : Q₁ (Set.univ.pi S) = 1) (hQ₂S : Q₂ (Set.univ.pi S) = 1) : Q₁ = Q₂ := by
  refine eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn hπ hS_meas
    (isCoordUpdateClosed_univ_pi S) (fun i η hη ↦ ?_) hql hdob hQ₁ hQ₂ hQ₁S hQ₂S
  have hset : {x : Ξ i | updateCoord η i x ∈ Set.univ.pi S} = S i := by
    ext x; simp only [mem_ofPred_eq, mem_univ_pi]
    refine ⟨fun h ↦ by simpa using h i, fun hx k ↦ ?_⟩
    rcases eq_or_ne k i with rfl | hki
    · simpa using hx
    · rw [updateCoord_of_ne hki]; exact hη k (mem_univ k)
  rw [hset]; exact hS_inv i η hη

/-- Countable-index product-subset Dobrushin uniqueness, discharging product measurability
automatically from coordinatewise measurability `∀ i, MeasurableSet (S i)`. -/
theorem eq_of_isSiteDLRCompatible_univ_pi_of_countable [Countable I]
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (hπ : IsBoundaryOnlySiteKernel π)
    {S : ∀ i, Set (Ξ i)} (hS_meas : ∀ i, MeasurableSet (S i))
    (hS_inv : ∀ i, ∀ η ∈ Set.univ.pi S, π i η (S i) = 1)
    (hql : IsTVQuasilocalOn π (Set.univ.pi S))
    (hdob : SatisfiesDobrushinOn π (Set.univ.pi S))
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsSiteDLRCompatible π Q₁) (hQ₂ : IsSiteDLRCompatible π Q₂)
    (hQ₁S : Q₁ (Set.univ.pi S) = 1) (hQ₂S : Q₂ (Set.univ.pi S) = 1) : Q₁ = Q₂ :=
  eq_of_isSiteDLRCompatible_univ_pi_of_satisfiesDobrushinOn hπ (MeasurableSet.univ_pi hS_meas)
    hS_inv hql hdob hQ₁ hQ₂ hQ₁S hQ₂S
end DobrushinUniqueness

/-! ### Non-vacuity and separating witnesses on nontrivial product spaces -/

section Witnesses

private lemma isSiteDLRCompatible_dirac_of_eq {I : Type*} {Ξ : I → Type*}
    [∀ k, MeasurableSpace (Ξ k)]
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} [∀ i, IsMarkovKernel (π i)]
    (ξ₀ : ∀ k, Ξ k) (hπ : ∀ i, π i ξ₀ = Measure.dirac (ξ₀ i)) :
    IsSiteDLRCompatible π (Measure.dirac ξ₀) := by
  rw [isSiteDLRCompatible_iff_forall_measurableSet]
  intro i E hE
  have hmeas : Measurable fun ξ ↦ π i ξ {x | updateCoord ξ i x ∈ E} :=
    Kernel.measurable_kernel_prodMk_left (hE.preimage (measurable_uncurry_updateCoord i))
  have hEx : MeasurableSet {x | updateCoord ξ₀ i x ∈ E} :=
    hE.preimage (measurable_updateCoord_right ξ₀ i)
  rw [Measure.dirac_apply' _ hE, lintegral_dirac' _ hmeas, hπ i, Measure.dirac_apply' _ hEx]
  classical rw [Set.indicator_apply, Set.indicator_apply]; by_cases h : ξ₀ ∈ E <;> simp [h]

/-- Nontrivial positive witness for `IsCoordUpdateClosed`: a proper, multi-element product subset
of `ℕ → Bool` that is coordinate-update closed. -/
theorem exists_nontrivial_isCoordUpdateClosed_witness :
    Nontrivial (ℕ → Bool) ∧ ∃ A : Set (ℕ → Bool),
      (∃ η ∈ A, ∃ ζ ∈ A, η ≠ ζ) ∧ A ≠ Set.univ ∧ IsCoordUpdateClosed A := by
  let S : ℕ → Set Bool := fun k ↦ if k = 0 then {true} else Set.univ
  let A : Set (ℕ → Bool) := Set.univ.pi S
  refine ⟨inferInstance, A, ⟨fun _ ↦ true, ?_, fun k ↦ k == 0, ?_, ?_⟩, ?_,
    isCoordUpdateClosed_univ_pi S⟩
  · intro k _; by_cases hk : k = 0 <;> simp [S, hk]
  · intro k _; by_cases hk : k = 0 <;> simp [S, hk]
  · intro h; exact Bool.false_ne_true (congrFun h 1).symm
  · intro h; have h0 := (h ▸ mem_univ (fun _ : ℕ ↦ false)) 0 (mem_univ 0); simp [S] at h0

/-- Nontrivial negative witness for `IsCoordUpdateClosed`: the measurable multi-element diagonal
subset `{ξ : ℕ → Bool | ξ 0 = ξ 1}` is not coordinate-update closed. -/
theorem exists_nontrivial_not_isCoordUpdateClosed_witness :
    Nontrivial (ℕ → Bool) ∧ ∃ A : Set (ℕ → Bool),
      (∃ η ∈ A, ∃ ζ ∈ A, η ≠ ζ) ∧ MeasurableSet A ∧ ¬ IsCoordUpdateClosed A := by
  let A : Set (ℕ → Bool) := {ξ | ξ 0 = ξ 1}
  have hmeas : MeasurableSet A :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  refine ⟨inferInstance, A, ⟨fun _ ↦ true, rfl, fun _ ↦ false, rfl, fun h ↦
    Bool.false_ne_true (congrFun h 0).symm⟩, hmeas, fun hA ↦ ?_⟩
  have hmem : updateCoord (fun _ : ℕ ↦ true) 0 false ∈ A :=
    hA.updateCoord_mem (η := fun _ ↦ true) rfl (ζ := fun _ ↦ false) rfl 0
  change updateCoord (fun _ : ℕ ↦ true) 0 false 0 =
    updateCoord (fun _ : ℕ ↦ true) 0 false 1 at hmem
  rw [updateCoord_same, updateCoord_of_ne (by decide : (1 : ℕ) ≠ 0)] at hmem
  exact Bool.false_ne_true hmem

/-- Active non-vacuity witness on the nontrivial product space `ℕ → Fin 3`: a proper, multi-element
coordinate-update closed subset `A` and boundary-only Markov kernel family `π` satisfying all
hypotheses of `eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn` and uniquely determining `Q`. -/
theorem exists_nontrivial_dobrushin_uniqueness_witness :
    Nontrivial (ℕ → Fin 3) ∧
      ∃ (A : Set (ℕ → Fin 3)) (π : ∀ _ : ℕ, Kernel (ℕ → Fin 3) (Fin 3))
        (Q : Measure (ℕ → Fin 3)),
        (∃ η ∈ A, ∃ ζ ∈ A, η ≠ ζ) ∧ A ≠ Set.univ ∧ MeasurableSet A ∧ IsCoordUpdateClosed A ∧
        (∀ i, IsMarkovKernel (π i)) ∧ IsBoundaryOnlySiteKernel π ∧
        (∀ i, ∀ η ∈ A, π i η {x | updateCoord η i x ∈ A} = 1) ∧
        IsTVQuasilocalOn π A ∧ SatisfiesDobrushinOn π A ∧
        IsProbabilityMeasure Q ∧ IsSiteDLRCompatible π Q ∧ Q A = 1 ∧
        ∀ Q' : Measure (ℕ → Fin 3), IsProbabilityMeasure Q' →
          IsSiteDLRCompatible π Q' → Q' A = 1 → Q' = Q := by
  let S : ℕ → Set (Fin 3) := fun _ ↦ ({0, 1} : Set (Fin 3))
  let A : Set (ℕ → Fin 3) := Set.univ.pi S
  let ξ₀ : ℕ → Fin 3 := fun _ ↦ 0
  let π : ∀ _ : ℕ, Kernel (ℕ → Fin 3) (Fin 3) :=
    fun _ ↦ Kernel.const (ℕ → Fin 3) (Measure.dirac (0 : Fin 3))
  let Q : Measure (ℕ → Fin 3) := Measure.dirac ξ₀
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  have hA_closed : IsCoordUpdateClosed A := isCoordUpdateClosed_univ_pi S
  have hπ_bo : IsBoundaryOnlySiteKernel π := isBoundaryOnlySiteKernel_iff.mpr fun _ _ _ _ ↦ rfl
  have hA_inv : ∀ i, ∀ η ∈ A, π i η {x | updateCoord η i x ∈ A} = 1 := by
    intro i η hη
    have h0 : updateCoord η i 0 ∈ A := fun k _ ↦ by
      rcases eq_or_ne k i with rfl | hki
      · simp [S]
      · rw [updateCoord_of_ne hki]; exact hη k (mem_univ k)
    simp [π, Measure.dirac_apply' _ MeasurableSet.of_discrete, h0]
  have hql : IsTVQuasilocalOn π A := by
    refine isTVQuasilocalOn_iff.mpr fun i _ hε ↦ ⟨∅, fun η _ ζ _ _ ↦ ?_⟩
    rw [show π i η = π i ζ from rfl, probTvDist_self]; exact hε.le
  have hdob : SatisfiesDobrushinOn π A := by
    rw [satisfiesDobrushinOn_iff]
    have hzero : ∀ i j, dobrushinEntryOn π A i j = 0 := fun i j ↦
      le_antisymm (dobrushinEntryOn_le_of_forall le_rfl fun η _ ζ _ _ ↦ by
        rw [show π i η = π i ζ from rfl, probTvDist_self]) (dobrushinEntryOn_nonneg π A i j)
    have hfun : ∀ i, dobrushinEntryOn π A i = 0 := fun i ↦ funext (hzero i)
    simp_rw [hfun]; exact ⟨fun _ ↦ summable_zero, 0, zero_lt_one, fun _ ↦ by simp⟩
  have hQ_dlr : IsSiteDLRCompatible π Q := isSiteDLRCompatible_dirac_of_eq ξ₀ fun _ ↦ rfl
  have hQA : Q A = 1 := by
    rw [Measure.dirac_apply' _ hA_meas]
    have hξ₀ : ξ₀ ∈ A := fun _ _ ↦ by simp [ξ₀, S]
    simp [hξ₀]
  refine ⟨⟨ξ₀, fun _ ↦ 1, fun h ↦ by simpa [ξ₀] using congrFun h 0⟩, A, π, Q,
    ⟨ξ₀, fun _ _ ↦ by simp [ξ₀, S], fun _ ↦ 1, fun _ _ ↦ by simp [S],
      fun h ↦ by simpa [ξ₀] using congrFun h 0⟩,
    fun h ↦ ?_, hA_meas, hA_closed, fun _ ↦ inferInstance, hπ_bo, hA_inv, hql, hdob,
    inferInstance, hQ_dlr, hQA, fun Q' hQ'_prob hQ'_dlr hQ'A ↦
      @eq_of_isSiteDLRCompatible_of_satisfiesDobrushinOn _ _ _ _ _ hπ_bo _ hA_meas hA_closed
        hA_inv hql hdob Q' Q hQ'_prob inferInstance hQ'_dlr hQ_dlr hQ'A hQA⟩
  have h20 := (h ▸ mem_univ (fun _ : ℕ ↦ (2 : Fin 3))) 0 (mem_univ 0); simp [S] at h20

/-- Threshold sharpness witness on `Fin 2 → Bool`: a boundary-only, quasilocal Markov kernel family
violating `SatisfiesDobrushin` (row sums equal to $1$) that admits two distinct compatible Gibbs
probability measures. -/
theorem exists_nontrivial_nonunique_of_not_satisfiesDobrushin_witness :
    Nontrivial (Fin 2 → Bool) ∧
      ∃ (π : ∀ _ : Fin 2, Kernel (Fin 2 → Bool) Bool) (Q₁ Q₂ : Measure (Fin 2 → Bool)),
        (∀ i, IsMarkovKernel (π i)) ∧ IsBoundaryOnlySiteKernel π ∧ IsTVQuasilocal π ∧
        ¬ SatisfiesDobrushin π ∧ IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
        IsSiteDLRCompatible π Q₁ ∧ IsSiteDLRCompatible π Q₂ ∧ Q₁ ≠ Q₂ := by
  let other : Fin 2 → Fin 2 := ![1, 0]
  have hother_ne : ∀ i : Fin 2, other i ≠ i := by decide
  let f : Fin 2 → (Fin 2 → Bool) → Bool := fun i ξ ↦ ξ (other i)
  have hf : ∀ i, Measurable (f i) := fun i ↦ measurable_pi_apply (other i)
  let π : ∀ _ : Fin 2, Kernel (Fin 2 → Bool) Bool :=
    fun i ↦ (Kernel.id : Kernel (Fin 2 → Bool) (Fin 2 → Bool)).map (f i)
  have hπ_apply : ∀ i ξ, π i ξ = Measure.dirac (ξ (other i)) := fun i ξ ↦ by
    rw [Kernel.map_apply _ (hf i) ξ, Kernel.id_apply, Measure.map_dirac' (hf i)]
  have hM : ∀ i, IsMarkovKernel (π i) := fun i ↦ Kernel.IsMarkovKernel.map _ (hf i)
  have hbo : IsBoundaryOnlySiteKernel π := isBoundaryOnlySiteKernel_iff.mpr fun i η ζ heq ↦ by
    rw [hπ_apply, hπ_apply, heq (other i) (hother_ne i)]
  have hql : IsTVQuasilocal π := isTVQuasilocal_def π ▸ isTVQuasilocalOn_of_finite π Set.univ
  let ξ₁ : Fin 2 → Bool := fun _ ↦ true; let ξ₂ : Fin 2 → Bool := fun _ ↦ false
  let Q₁ : Measure (Fin 2 → Bool) := Measure.dirac ξ₁
  let Q₂ : Measure (Fin 2 → Bool) := Measure.dirac ξ₂
  have hdlr_const : ∀ b : Bool, IsSiteDLRCompatible π (Measure.dirac fun _ : Fin 2 ↦ b) :=
    fun b ↦ isSiteDLRCompatible_dirac_of_eq (fun _ ↦ b) fun i ↦ hπ_apply i _
  have hne : Q₁ ≠ Q₂ := fun heq ↦ by
    have happ := Measure.ext_iff.mp heq {ξ₁} MeasurableSet.of_discrete
    have h12 : ξ₂ ≠ ξ₁ := fun h ↦ Bool.false_ne_true (congrFun h 0)
    simp [Q₁, Q₂, h12] at happ
  have hnot_dob : ¬ SatisfiesDobrushin π := fun hdob ↦
    hne (eq_of_isSiteDLRCompatible_of_satisfiesDobrushin hbo hql hdob
      (hdlr_const true) (hdlr_const false))
  exact ⟨inferInstance, π, Q₁, Q₂, hM, hbo, hql, hnot_dob, inferInstance, inferInstance,
    hdlr_const true, hdlr_const false, hne⟩

end Witnesses
end ProbabilityTheory
