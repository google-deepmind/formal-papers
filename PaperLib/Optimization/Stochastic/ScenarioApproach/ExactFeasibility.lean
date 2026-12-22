module

public import PaperLib.Optimization.Stochastic.ScenarioApproach.Basic
public import PaperLib.Optimization.Stochastic.ScenarioApproach.TailCalibration
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Moments.Determinacy

/-!
# Subsamples, Leave-One-Out Support, and Exact Beta Distribution in Scenario Optimization

Finite-sample support definitions and exact distributional reliability guarantees for scenario
programs over an arbitrary measurable decision space `X` and probability uncertainty space
`(Ξ, P)`:

1. **Subsamples, coordinate deletion, and leave-one-out support (`PaperLib.Optimization.subSample`,
   `PaperLib.Optimization.removeCoord`, `PaperLib.Optimization.leaveOneOutSupport`)**:
   order-preserving restriction `ω|_I` onto a finite coordinate subset `I : Finset (Fin M)`,
   single-coordinate deletion `ω_{-i}`, Borel measurability of the leave-one-out support set
   `S*_M(ω) = {i : Fin M | sol (M - 1) (removeCoord ω i) ≠ sol M ω}`, and permutation equivariance
   under symmetric sample solvers.
2. **Campi–Garatti exact Beta distribution under full support
   (`PaperLib.Optimization.campiGaratti_exact_beta_of_full_support` and
   `PaperLib.Optimization.campiGaratti_prob_violation_gt_eq_of_full_support`)**: for `1 ≤ h ≤ N`
   and a symmetric, consistent, almost-surely feasible solver family whose leave-one-out support
   has exact cardinality `h` almost surely, the violation probability `scenarioViolationProb P Xset
   (sol N ω)` follows the exact `ProbabilityTheory.betaMeasure h (N - h + 1)` law, yielding
   `(P^N).real {ω | ε < scenarioViolationProb P Xset (sol N ω)} = scenarioBinomialTail N h ε` for
   all `ε ∈ [0, 1]`.

## Main declarations

- `PaperLib.Optimization.subSample`, `PaperLib.Optimization.removeCoord`,
  `PaperLib.Optimization.leaveOneOutSupport`, `PaperLib.Optimization.leaveOneOutSupport_comp_perm`.
- `PaperLib.Optimization.campiGaratti_exact_beta_of_full_support`,
  `PaperLib.Optimization.campiGaratti_prob_violation_gt_eq_of_full_support`.

## References

* Qian Zhang, Apurv Shukla, Le Xie, *Efficient Scenario Generation for Chance-constrained
  Economic Dispatch Considering Ambient Wind Conditions*, arXiv:2311.02250 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.Optimization

/-! ### 1. Subsamples, coordinate deletion, and leave-one-out support -/

section LeaveOneOutSupport

/-- Order-preserving restriction `ω|_I` of a finite sample `ω : Fin M → Ξ` to a subset
`I : Finset (Fin M)` of cardinality `k`. -/
@[expose] def subSample {Ξ : Type*} {M k : ℕ} (I : Finset (Fin M)) (hI : I.card = k)
    (ω : Fin M → Ξ) : Fin k → Ξ := fun j ↦ ω (I.orderEmbOfFin hI j)

/-- Unfolded definition of `PaperLib.Optimization.subSample`. -/
theorem subSample_def {Ξ : Type*} {M k : ℕ} (I : Finset (Fin M)) (hI : I.card = k)
    (ω : Fin M → Ξ) : subSample I hI ω = fun j ↦ ω (I.orderEmbOfFin hI j) := rfl

@[simp]
theorem subSample_apply {Ξ : Type*} {M k : ℕ} (I : Finset (Fin M)) (hI : I.card = k)
    (ω : Fin M → Ξ) (j : Fin k) : subSample I hI ω j = ω (I.orderEmbOfFin hI j) := rfl

/-- Restricting a sample to `Finset.univ` recovers the original sample. -/
theorem subSample_univ {Ξ : Type*} {M : ℕ} (hI : (Finset.univ : Finset (Fin M)).card = M)
    (ω : Fin M → Ξ) : subSample Finset.univ hI ω = ω := by
  have hemb := Finset.orderEmbOfFin_unique hI (fun _ ↦ Finset.mem_univ _) strictMono_id
  funext j; exact congrArg ω (congrFun hemb j).symm

/-- Measurability of the subsample map `ω ↦ subSample I hI ω`. -/
@[fun_prop]
theorem measurable_subSample {Ξ : Type*} [MeasurableSpace Ξ] {M k : ℕ}
    (I : Finset (Fin M)) (hI : I.card = k) : Measurable (subSample (Ξ := Ξ) I hI) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (I.orderEmbOfFin hI j)

/-- Single-coordinate deletion `ω_{-i} : Fin (M - 1) → Ξ` obtained by omitting index `i`. -/
@[expose] def removeCoord {Ξ : Type*} {M : ℕ} (ω : Fin M → Ξ) (i : Fin M) : Fin (M - 1) → Ξ :=
  fun j ↦ ω (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos))
    ((Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)).symm i).succAbove j))

/-- Unfolded definition of `PaperLib.Optimization.removeCoord`. -/
theorem removeCoord_def {Ξ : Type*} {M : ℕ} (ω : Fin M → Ξ) (i : Fin M) :
    removeCoord ω i = fun j ↦ ω (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos))
      ((Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)).symm i).succAbove j)) := rfl

@[simp]
theorem removeCoord_apply {Ξ : Type*} {M : ℕ} (ω : Fin M → Ξ) (i : Fin M) (j : Fin (M - 1)) :
    removeCoord ω i j = ω (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos))
      ((Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)).symm i).succAbove j)) := rfl

/-- Measurability of single-coordinate deletion `ω ↦ removeCoord ω i`. -/
@[fun_prop]
theorem measurable_removeCoord {Ξ : Type*} [MeasurableSpace Ξ] {M : ℕ} (i : Fin M) :
    Measurable (fun ω : Fin M → Ξ ↦ removeCoord ω i) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private def removeCoordIndex {M : ℕ} (i : Fin M) (j : Fin (M - 1)) : Fin M :=
  Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos))
    ((Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)).symm i).succAbove j)

private lemma removeCoordIndex_injective {M : ℕ} (i : Fin M) :
    Function.Injective (removeCoordIndex i) := fun j₁ j₂ h ↦ by
  have h' := congrArg (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)).symm) h
  simp only [removeCoordIndex, Fin.cast_cast, Fin.cast_eq_self] at h'
  exact Fin.succAbove_right_injective h'

private lemma range_removeCoordIndex {M : ℕ} (i : Fin M) :
    Set.range (removeCoordIndex i) = ({i} : Set (Fin M))ᶜ := by
  ext m; simp only [Set.mem_range, removeCoordIndex, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hm ↦ ?_⟩
  · rintro ⟨j, rfl⟩ h
    have h' := congrArg (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)).symm) h
    simp only [Fin.cast_cast, Fin.cast_eq_self] at h'; exact Fin.succAbove_ne _ j h'
  · let hM := Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq
      (fun h ↦ hm (by simpa using congrArg (Fin.cast hM) h) :
        Fin.cast hM.symm m ≠ Fin.cast hM.symm i)
    exact ⟨j, by simpa [hM] using congrArg (Fin.cast hM) hj⟩

private lemma removeCoordIndex_eq_orderEmbOfFin {M : ℕ} (i : Fin M) :
    (removeCoordIndex i : Fin (M - 1) → Fin M) =
      (Finset.univ.erase i).orderEmbOfFin (by simp) := by
  apply Finset.orderEmbOfFin_unique (by simp)
  · intro j; have hmem : removeCoordIndex i j ∈ Set.range (removeCoordIndex i) := ⟨j, rfl⟩
    rw [range_removeCoordIndex i, Set.mem_compl_iff, Set.mem_singleton_iff] at hmem
    exact Finset.mem_erase.mpr ⟨hmem, Finset.mem_univ _⟩
  · intro a b hab; simp only [removeCoordIndex, Fin.lt_def, Fin.val_cast] at hab ⊢
    exact Fin.strictMono_succAbove _ hab

private lemma removeCoord_eq_subSample_erase {Ξ : Type*} {M : ℕ} (ω : Fin M → Ξ) (i : Fin M) :
    removeCoord ω i = subSample (Finset.univ.erase i) (by simp) ω :=
  funext fun j ↦ congrArg ω (congrFun (removeCoordIndex_eq_orderEmbOfFin i) j)

private lemma mem_finset_iff_orderEmbOfFin {M k : ℕ} {I : Finset (Fin M)} (hI : I.card = k)
    {x : Fin M} : x ∈ I ↔ ∃ r : Fin k, I.orderEmbOfFin hI r = x := by
  rw [← SetLike.mem_coe, ← Finset.range_orderEmbOfFin I hI, Set.mem_range]

private lemma subSample_comp_orderEmb {Ξ : Type*} {M k r : ℕ} (I : Finset (Fin M))
    (hI : I.card = k) (J : Finset (Fin k)) (hJ : J.card = r) (K : Finset (Fin M))
    (hK : K.card = r) (hmap : J.map (I.orderEmbOfFin hI).toEmbedding = K) (ω : Fin M → Ξ) :
    subSample J hJ (subSample I hI ω) = subSample K hK ω := by
  have hemb := Finset.orderEmbOfFin_unique hK
    (fun t ↦ hmap ▸ Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem J hJ t, rfl⟩)
    ((I.orderEmbOfFin hI).strictMono.comp (J.orderEmbOfFin hJ).strictMono)
  funext t; exact congrArg ω (congrFun hemb t)

private lemma exists_subSample_subset_eq {Ξ : Type*} {M k r : ℕ} (I : Finset (Fin M))
    (hI : I.card = k) {K : Finset (Fin M)} (hKI : K ⊆ I) (hK : K.card = r) :
    ∃ (J : Finset (Fin k)) (hJ : J.card = r), J.map (I.orderEmbOfFin hI).toEmbedding = K ∧
      ∀ ω : Fin M → Ξ, subSample J hJ (subSample I hI ω) = subSample K hK ω := by
  let J : Finset (Fin k) := Finset.univ.filter fun t : Fin k ↦ I.orderEmbOfFin hI t ∈ K
  have hmap : J.map (I.orderEmbOfFin hI).toEmbedding = K := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, J]
    refine ⟨fun ⟨_, ht, htx⟩ ↦ htx ▸ ht, fun hxK ↦ ?_⟩
    obtain ⟨t, rfl⟩ := (mem_finset_iff_orderEmbOfFin hI).mp (hKI hxK); exact ⟨t, hxK, rfl⟩
  exact ⟨J, by rw [← hK, ← hmap, Finset.card_map], hmap,
    fun ω ↦ subSample_comp_orderEmb I hI J _ K hK hmap ω⟩

private lemma measurable_of_finite_codomain {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Finite β] {f : α → β} (h : ∀ y : β, MeasurableSet (f ⁻¹' {y})) : Measurable f := fun s _ ↦ by
  rw [show f ⁻¹' s = ⋃ y ∈ s.toFinite.toFinset, f ⁻¹' {y} by ext x; simp]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun y _ ↦ h y

private lemma exists_perm_removeCoord_comp {M : ℕ} (σ : Equiv.Perm (Fin M)) (i : Fin M) :
    ∃ τ : Equiv.Perm (Fin (M - 1)),
      ∀ j : Fin (M - 1), σ (removeCoordIndex i j) = removeCoordIndex (σ i) (τ j) := by
  let f₁ : Fin (M - 1) → Fin M := fun j ↦ σ (removeCoordIndex i j)
  let f₂ : Fin (M - 1) → Fin M := removeCoordIndex (σ i)
  have hr : Set.range f₁ = Set.range f₂ := by
    ext m; rw [Set.mem_range, range_removeCoordIndex (σ i), Set.mem_compl_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, fun hm ↦ ?_⟩
    · rintro ⟨j, rfl⟩ h
      have hj : removeCoordIndex i j ∈ Set.range (removeCoordIndex i) := ⟨j, rfl⟩
      rw [range_removeCoordIndex i, Set.mem_compl_iff, Set.mem_singleton_iff] at hj
      exact hj (σ.injective h)
    · have hne : σ.symm m ∈ ({i} : Set (Fin M))ᶜ := fun h ↦ hm (by simpa using congrArg σ h)
      rw [← range_removeCoordIndex i] at hne; obtain ⟨j, hj⟩ := hne
      exact ⟨j, by simpa [f₁] using congrArg σ hj⟩
  let eqRange : Set.range f₁ ≃ Set.range f₂ :=
    { toFun := fun x ↦ ⟨x.val, hr ▸ x.property⟩, invFun := fun x ↦ ⟨x.val, hr.symm ▸ x.property⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  refine ⟨((Equiv.ofInjective f₁ (σ.injective.comp (removeCoordIndex_injective i))).trans
    eqRange).trans (Equiv.ofInjective f₂ (removeCoordIndex_injective (σ i))).symm, fun j ↦
      (congrArg Subtype.val
        ((Equiv.ofInjective f₂ (removeCoordIndex_injective (σ i))).apply_symm_apply
          (eqRange (Equiv.ofInjective f₁
            (σ.injective.comp (removeCoordIndex_injective i)) j)))).symm⟩

/-- Canonical leave-one-out support set
`S*_M(ω) = {i : Fin M | sol (M - 1) (removeCoord ω i) ≠ sol M ω}` of indices whose omission alters
the sample solution. -/
@[expose] noncomputable def leaveOneOutSupport {X Ξ : Type*}
    (sol : (M : ℕ) → (Fin M → Ξ) → X) (M : ℕ) (ω : Fin M → Ξ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i : Fin M ↦ sol (M - 1) (removeCoord ω i) ≠ sol M ω

/-- Unfolded definition of `PaperLib.Optimization.leaveOneOutSupport`. -/
theorem leaveOneOutSupport_def {X Ξ : Type*}
    (sol : (M : ℕ) → (Fin M → Ξ) → X) (M : ℕ) (ω : Fin M → Ξ) :
    leaveOneOutSupport sol M ω = by
      classical
      exact Finset.univ.filter fun i : Fin M ↦ sol (M - 1) (removeCoord ω i) ≠ sol M ω := rfl

@[simp, grind =]
theorem mem_leaveOneOutSupport_iff {X Ξ : Type*} {sol : (M : ℕ) → (Fin M → Ξ) → X} {M : ℕ}
    {ω : Fin M → Ξ} {i : Fin M} :
    i ∈ leaveOneOutSupport sol M ω ↔ sol (M - 1) (removeCoord ω i) ≠ sol M ω := by
  simp only [leaveOneOutSupport_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- At sample size `0`, the leave-one-out support set is empty. -/
@[simp]
theorem leaveOneOutSupport_zero {X Ξ : Type*} (sol : (M : ℕ) → (Fin M → Ξ) → X)
    (ω : Fin 0 → Ξ) : leaveOneOutSupport sol 0 ω = ∅ := by ext i; exact Fin.elim0 i

/-- The leave-one-out support cardinality never exceeds the sample size `M`. -/
theorem leaveOneOutSupport_card_le {X Ξ : Type*} (sol : (M : ℕ) → (Fin M → Ξ) → X) (M : ℕ)
    (ω : Fin M → Ξ) : (leaveOneOutSupport sol M ω).card ≤ M :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)

/-- Measurability of `ω ↦ leaveOneOutSupport sol M ω` when `sol (M - 1)` and `sol M` are
measurable and `X` has measurable diagonal (`[MeasurableEq X]`). -/
theorem measurable_leaveOneOutSupport {X Ξ : Type*} [MeasurableSpace X] [MeasurableEq X]
    [MeasurableSpace Ξ] {sol : (M : ℕ) → (Fin M → Ξ) → X} {M : ℕ}
    (hMeasPrev : Measurable (sol (M - 1))) (hMeasCurr : Measurable (sol M)) :
    Measurable (leaveOneOutSupport sol M) := by
  refine measurable_of_finite_codomain fun S ↦ ?_
  rw [show leaveOneOutSupport sol M ⁻¹' ({S} : Set (Finset (Fin M))) =
      (⋂ i ∈ S, {ω | sol (M - 1) (removeCoord ω i) ≠ sol M ω}) ∩
        (⋂ i ∈ (Finset.univ \ S), {ω | sol (M - 1) (removeCoord ω i) = sol M ω}) by
    ext ω; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, mem_ofPred_eq, Finset.ext_iff, mem_leaveOneOutSupport_iff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦ not_not.mp fun hne ↦ hi ((h i).mp hne)⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨fun hne ↦ by_contra fun hi ↦ hne (h2 i hi), fun hi ↦ h1 i hi⟩⟩]
  exact (MeasurableSet.biInter S.countable_toSet fun i _ ↦
      (measurableSet_eq_fun (hMeasPrev.comp (measurable_removeCoord i)) hMeasCurr).compl).inter
    (MeasurableSet.biInter (Finset.univ \ S).countable_toSet fun i _ ↦
      measurableSet_eq_fun (hMeasPrev.comp (measurable_removeCoord i)) hMeasCurr)

/-- Permutation equivariance of `leaveOneOutSupport` under symmetric sample solvers. -/
theorem leaveOneOutSupport_comp_perm {X Ξ : Type*} {sol : (M : ℕ) → (Fin M → Ξ) → X} {M : ℕ}
    (hPermPrev : ∀ (τ : Equiv.Perm (Fin (M - 1))) (η : Fin (M - 1) → Ξ),
      sol (M - 1) (η ∘ τ) = sol (M - 1) η)
    (hPermCurr : ∀ (σ : Equiv.Perm (Fin M)) (ω : Fin M → Ξ), sol M (ω ∘ σ) = sol M ω)
    (σ : Equiv.Perm (Fin M)) (ω : Fin M → Ξ) :
    leaveOneOutSupport sol M (ω ∘ σ) =
      (leaveOneOutSupport sol M ω).preimage σ σ.injective.injOn := by
  ext i; simp only [mem_leaveOneOutSupport_iff, Finset.mem_preimage]
  obtain ⟨τ, hτ⟩ := exists_perm_removeCoord_comp σ i
  rw [show removeCoord (ω ∘ σ) i = removeCoord ω (σ i) ∘ τ from
    funext fun j ↦ congrArg ω (hτ j), hPermPrev τ, hPermCurr σ]

theorem mem_leaveOneOutSupport_comp_perm_iff {X Ξ : Type*}
    {sol : (M : ℕ) → (Fin M → Ξ) → X} {M : ℕ}
    (hPermPrev : ∀ (τ : Equiv.Perm (Fin (M - 1))) (η : Fin (M - 1) → Ξ),
      sol (M - 1) (η ∘ τ) = sol (M - 1) η)
    (hPermCurr : ∀ (σ : Equiv.Perm (Fin M)) (ω : Fin M → Ξ), sol M (ω ∘ σ) = sol M ω)
    (σ : Equiv.Perm (Fin M)) (ω : Fin M → Ξ) (i : Fin M) :
    i ∈ leaveOneOutSupport sol M (ω ∘ σ) ↔ σ i ∈ leaveOneOutSupport sol M ω := by
  rw [leaveOneOutSupport_comp_perm hPermPrev hPermCurr σ ω, Finset.mem_preimage]

end LeaveOneOutSupport

/-! ### 2. Product-measure projections, Tonelli fiber integral, and Beta moments -/

section ProductHelpers

private lemma measurePreserving_perm {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ ω ∘ σ)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin M ↦ P)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin M ↦ P) σ).symm

private lemma measurePreserving_castLE {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {k M : ℕ} (hk : k ≤ M) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ fun j : Fin k ↦ ω (Fin.castLE hk j))
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) :=
  (measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin k ⊕ Fin (M - k) ↦ P))).comp (measurePreserving_piCongrLeft
      (fun _ : Fin M ↦ P) (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)))).symm

private lemma measurePreserving_comp_injective {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {k M : ℕ} (f : Fin k → Fin M) (hf : Function.Injective f) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ ω ∘ f)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) := by
  have hk : k ≤ M := by simpa using Fintype.card_le_of_injective f hf
  let I : Finset (Fin M) := Finset.univ.image f
  have hI : I.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let Ic : Finset (Fin M) := Finset.univ \ I
  have hIc : Ic.card = M - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      Fintype.card_fin, hI]
  let σFun : Fin M → Fin M := fun m ↦
    if hm : m.val < k then f ⟨m.val, hm⟩ else Ic.orderEmbOfFin hIc ⟨m.val - k, by omega⟩
  have hσInj : Function.Injective σFun := fun a b hab ↦ by
    dsimp only [σFun] at hab; split_ifs at hab with ha hb hb
    · ext; simpa using congrArg Fin.val (hf hab)
    · exfalso; have h1 : f ⟨a.val, ha⟩ ∈ I := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [hab] at h1; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc _)).2 h1
    · exfalso; have h2 : f ⟨b.val, hb⟩ ∈ I := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [← hab] at h2; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc _)).2 h2
    · have hval : a.val - k = b.val - k := congrArg Fin.val ((Ic.orderEmbOfFin hIc).injective hab)
      have _ha' := Nat.le_of_not_lt ha; have _hb' := Nat.le_of_not_lt hb; ext; omega
  let σ := Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσInj, rfl⟩)
  rw [show (fun ω : Fin M → Ξ ↦ ω ∘ f) =
      (fun η : Fin M → Ξ ↦ fun j : Fin k ↦ η (Fin.castLE hk j)) ∘ (fun ω ↦ ω ∘ σ) by
    funext ω j; dsimp [σ, σFun]; simp [j.isLt]]
  exact (measurePreserving_castLE hk).comp (measurePreserving_perm σ)

private lemma measurePreserving_removeCoord {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {M : ℕ} (i : Fin M) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ removeCoord ω i)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin (M - 1) ↦ P)) :=
  measurePreserving_comp_injective (removeCoordIndex i) (removeCoordIndex_injective i)

private lemma measurePreserving_subSample {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {M k : ℕ} (I : Finset (Fin M)) (hI : I.card = k) :
    MeasurePreserving (subSample (Ξ := Ξ) I hI)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) :=
  measurePreserving_comp_injective (I.orderEmbOfFin hI) (I.orderEmbOfFin hI).injective

private lemma measurableSet_feasibleFiber {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2}) (x : X) :
    MeasurableSet {ξ : Ξ | x ∈ Xset ξ} :=
  hXset.preimage (measurable_const.prodMk measurable_id)

private lemma measureReal_split_forall_mem {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2})
    {M a b : ℕ} (I : Finset (Fin M)) (hI : I.card = a) (hIc : (Finset.univ \ I).card = b)
    {f : (Fin a → Ξ) → X} (hf : Measurable f) {S : Set X} (hS : MeasurableSet S) :
    (Measure.pi (fun _ : Fin M ↦ P)).real
        {ω : Fin M → Ξ | f (subSample I hI ω) ∈ S ∧ ∀ j ∉ I, f (subSample I hI ω) ∈ Xset (ω j)} =
      ∫ ω₁ in (f ⁻¹' S),
        (1 - scenarioViolationProb P Xset (f ω₁)) ^ b ∂Measure.pi (fun _ : Fin a ↦ P) := by
  let Ic := Finset.univ \ I
  have hab : a + b = M := by
    have hIle : I.card ≤ M := (Finset.card_le_univ I).trans_eq (Fintype.card_fin M)
    rw [← hI, ← hIc, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      Fintype.card_fin]; exact Nat.add_sub_of_le hIle
  let σFun : Fin a ⊕ Fin b → Fin M := Sum.elim (I.orderEmbOfFin hI) (Ic.orderEmbOfFin hIc)
  have hσInj : Function.Injective σFun := by
    rintro (r₁ | r₁) (r₂ | r₂) h
    · exact congrArg Sum.inl ((I.orderEmbOfFin hI).injective h)
    · exfalso; have h1 := Finset.orderEmbOfFin_mem I hI r₁
      change I.orderEmbOfFin hI r₁ = Ic.orderEmbOfFin hIc r₂ at h
      rw [h] at h1; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc r₂)).2 h1
    · exfalso; have h2 := Finset.orderEmbOfFin_mem I hI r₂
      change Ic.orderEmbOfFin hIc r₁ = I.orderEmbOfFin hI r₂ at h
      rw [← h] at h2; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc r₁)).2 h2
    · exact congrArg Sum.inr ((Ic.orderEmbOfFin hIc).injective h)
  let σ := Equiv.ofBijective σFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσInj, by simp [hab]⟩)
  let Φ := ((MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ Ξ) σ).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ Ξ))
  have hΦ : MeasurePreserving Φ (Measure.pi (fun _ : Fin M ↦ P))
      ((Measure.pi (fun _ : Fin a ↦ P)).prod (Measure.pi (fun _ : Fin b ↦ P))) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ P)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin M ↦ P) σ).symm
  let E : Set ((Fin a → Ξ) × (Fin b → Ξ)) := {p | f p.1 ∈ S ∧ ∀ r : Fin b, f p.1 ∈ Xset (p.2 r)}
  have hE_meas : MeasurableSet E := by
    rw [show E = ((f ⁻¹' S) ×ˢ (Set.univ : Set (Fin b → Ξ))) ∩
        ⋂ r : Fin b, {p | f p.1 ∈ Xset (p.2 r)} by ext p; simp [E]]
    exact ((hS.preimage hf).prod MeasurableSet.univ).inter (MeasurableSet.iInter fun r ↦
      hXset.preimage ((hf.comp measurable_fst).prodMk
        ((measurable_pi_apply r).comp measurable_snd)))
  have hpre : {ω : Fin M → Ξ | f (subSample I hI ω) ∈ S ∧
      ∀ j ∉ I, f (subSample I hI ω) ∈ Xset (ω j)} = Φ ⁻¹' E := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, E]; refine and_congr_right fun _ ↦ ⟨fun h r ↦
        h _ (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc r)).2, fun h j hj ↦ ?_⟩
    obtain ⟨r, rfl⟩ := (mem_finset_iff_orderEmbOfFin hIc).mp
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩); exact h r
  rw [hpre, hΦ.measureReal_preimage hE_meas.nullMeasurableSet, Measure.real,
    Measure.prod_apply hE_meas]
  let g : (Fin a → Ξ) → ℝ :=
    (f ⁻¹' S).indicator fun ω₁ ↦ (1 - scenarioViolationProb P Xset (f ω₁)) ^ b
  have hg_meas : Measurable g := (Measurable.pow_const ((measurable_const.sub
    ((measurable_scenarioViolationProb P hXset).comp hf))) b).indicator (hS.preimage hf)
  have hg_eq : ∀ ω₁, ENNReal.ofReal (g ω₁) = Measure.pi (fun _ : Fin b ↦ P) (Prod.mk ω₁ ⁻¹' E) :=
    fun ω₁ ↦ by
      by_cases hω₁ : ω₁ ∈ f ⁻¹' S
      · simp only [g, indicator_of_mem hω₁]
        rw [show Prod.mk ω₁ ⁻¹' E = Set.univ.pi (fun _ : Fin b ↦ {ξ : Ξ | f ω₁ ∈ Xset ξ}) by
            ext ω₂; simp [E, mem_preimage.mp hω₁],
          Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          scenarioViolationProb_eq_one_sub P (measurableSet_feasibleFiber hXset (f ω₁)),
          sub_sub_cancel, ENNReal.ofReal_pow measureReal_nonneg,
          Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
      · simp only [g, indicator_of_notMem hω₁, ENNReal.ofReal_zero]
        rw [show Prod.mk ω₁ ⁻¹' E = ∅ by
          ext ω₂; simp only [E, mem_preimage, mem_empty_iff_false, iff_false]
          exact fun h ↦ absurd h.1 hω₁, measure_empty]
  have hint := integral_eq_lintegral_of_nonneg_ae (μ := Measure.pi (fun _ : Fin a ↦ P))
    (ae_of_all _ fun ω₁ ↦ indicator_nonneg (fun ω₁ _ ↦
      pow_nonneg (by linarith [scenarioViolationProb_le_one P Xset (f ω₁)]) b) ω₁)
    hg_meas.aestronglyMeasurable
  rw [← integral_indicator (hS.preimage hf), lintegral_congr fun ω₁ ↦ (hg_eq ω₁).symm, ← hint]

private lemma integral_one_sub_pow_betaMeasure {h N : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N) (k : ℕ) :
    ∫ t, (1 - t) ^ k ∂ProbabilityTheory.betaMeasure h (N - h + 1 : ℕ) =
      (N.choose h : ℝ) / ((N + k).choose h : ℝ) := by
  have ha : (0 : ℝ) < h := by exact_mod_cast hh
  have ha0 : (0 : ℝ) < (h : ℝ) + 0 := by simpa using ha
  have hb : (0 : ℝ) < (N - h + 1 : ℕ) := by positivity
  have hk : (0 : ℝ) < ((N - h + 1 : ℕ) : ℝ) + (k : ℝ) := by positivity
  rw [show (∫ t, (1 - t) ^ k ∂ProbabilityTheory.betaMeasure h (N - h + 1 : ℕ)) =
      ProbabilityTheory.beta (h + 0) (((N - h + 1 : ℕ) : ℝ) + k) /
        ProbabilityTheory.beta h (N - h + 1 : ℕ) by
    rw [← TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure ha hb ha0 hk]
    congr with t; rw [Real.rpow_zero, one_mul, Real.rpow_natCast]]
  have h2 : ((N - h + 1 : ℕ) : ℝ) + (k : ℝ) = ((N - h + k : ℕ) : ℝ) + 1 := by push_cast; ring
  have h3 : (h : ℝ) + (((N - h + k : ℕ) : ℝ) + 1) = ((N + k : ℕ) : ℝ) + 1 := by
    have hc : ((h + (N - h + k) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) := by
      exact_mod_cast (show h + (N - h + k) = N + k by omega)
    push_cast at hc ⊢; linarith
  have h4 : ((N - h + 1 : ℕ) : ℝ) = ((N - h : ℕ) : ℝ) + 1 := by push_cast; ring
  have h5 : (h : ℝ) + (((N - h : ℕ) : ℝ) + 1) = (N : ℝ) + 1 := by
    have hc : ((h + (N - h) : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.add_sub_of_le hhN
    push_cast at hc ⊢; linarith
  rw [add_zero, h2, ProbabilityTheory.beta, ProbabilityTheory.beta, h3, h4, h5,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hc1 : (N.choose h : ℝ) * (h.factorial : ℝ) * ((N - h).factorial : ℝ) =
      (N.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hhN
  have hc2 : ((N + k).choose h : ℝ) * (h.factorial : ℝ) * ((N - h + k).factorial : ℝ) =
      ((N + k).factorial : ℝ) := by
    rw [← (show N + k - h = N - h + k by omega)]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hhN.trans (Nat.le_add_right N k))
  rw [← hc1, ← hc2]
  field_simp [(Real.Gamma_pos_of_pos ha).ne',
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (h.factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((N - h).factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((N - h + k).factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (N.factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((N + k).factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (hhN.trans (Nat.le_add_right N k))).ne' :
      ((N + k).choose h : ℝ) ≠ 0)]

private lemma integrable_one_sub_pow_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hIcc : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (k : ℕ) : Integrable (fun t : ℝ ↦ (1 - t) ^ k) μ := by
  refine Integrable.of_bound ((continuous_const.sub continuous_id).pow k).aestronglyMeasurable 1 ?_
  filter_upwards [hIcc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k)]
  exact pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])

private lemma measure_eq_betaMeasure_of_integral_one_sub_pow_eq
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hIcc : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    {h N : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N)
    (hmom : ∀ k : ℕ, ∫ t, (1 - t) ^ k ∂μ = (N.choose h : ℝ) / ((N + k).choose h : ℝ)) :
    μ = ProbabilityTheory.betaMeasure h (N - h + 1 : ℕ) := by
  let ν := ProbabilityTheory.betaMeasure h (N - h + 1 : ℕ)
  have ha : (0 : ℝ) < h := by exact_mod_cast hh
  have hb : (0 : ℝ) < (N - h + 1 : ℕ) := by positivity
  have hνProb : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hνIcc : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1 := TauCeti.Probability.ae_mem_Icc_betaMeasure _ _
  have hpow : ∀ n : ℕ, ∫ t, t ^ n ∂μ = ∫ t, t ^ n ∂ν := fun n ↦ by
    have hexp : ∀ t : ℝ, t ^ n =
        ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (1 - t) ^ k := fun t ↦ by
      have hbin := add_pow (-(1 - t)) (1 : ℝ) n
      rw [show -(1 - t) + (1 : ℝ) = t by ring] at hbin; rw [hbin]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
    simp_rw [hexp]
    suffices hlin : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
        (∀ᵐ t ∂m, t ∈ Icc (0 : ℝ) 1) → ∀ s : Finset ℕ,
          Integrable (fun t ↦ ∑ k ∈ s, ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (1 - t) ^ k) m ∧
          ∫ t, ∑ k ∈ s, ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (1 - t) ^ k ∂m =
            ∑ k ∈ s, ∫ t, ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (1 - t) ^ k ∂m by
      rw [(hlin μ hIcc _).2, (hlin ν hνIcc _).2]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul, integral_const_mul, hmom k,
          integral_one_sub_pow_betaMeasure hh hhN k]
    intro m _ hmIcc s
    have hint_k : ∀ k : ℕ,
        Integrable (fun t : ℝ ↦ ((n.choose k : ℝ) * (-1 : ℝ) ^ k) * (1 - t) ^ k) m :=
      fun k ↦ (integrable_one_sub_pow_of_ae_mem_Icc hmIcc k).const_mul _
    induction s using Finset.induction_on with
    | empty => exact ⟨integrable_zero _ _ _, by simp⟩
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_k a).add ih.1, by rw [integral_add (hint_k a) ih.1, ih.2]⟩
  have hμExp : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    rw [show integrableExpSet id μ = Set.univ by
      ext t; simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq, id_eq]
      exact integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable hIcc]
    simp
  have hνExp : (0 : ℝ) ∈ interior (integrableExpSet id ν) := by
    rw [TauCeti.Probability.integrableExpSet_id_betaMeasure ha hb, interior_univ]
    exact Set.mem_univ _
  exact TauCeti.Measure.ext_of_forall_integral_pow_eq hμExp hνExp hpow

end ProductHelpers

/-! ### 3. Campi–Garatti exact Beta distribution under full support -/

section ExactBeta

private lemma prefixEmb_orderEmbOfFin {N k : ℕ}
    (hI : (Finset.univ.map (Fin.castAddOrderEmb k : Fin N ↪o Fin (N + k)).toEmbedding).card = N) :
    ((Finset.univ.map (Fin.castAddOrderEmb k : Fin N ↪o Fin (N + k)).toEmbedding).orderEmbOfFin hI :
      Fin N → Fin (N + k)) = Fin.castAddOrderEmb k :=
  (Finset.orderEmbOfFin_unique hI (fun j ↦ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    (Fin.castAddOrderEmb k).strictMono).symm

private lemma prob_leaveOneOutSupport_subset_prefix {X Ξ : Type*} [MeasurableSpace X]
    [MeasurableEq X] [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {h N k : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N) (sol : (M : ℕ) → (Fin M → Ξ) → X)
    (hMeas : ∀ M : ℕ, h ≤ M → Measurable (sol M))
    (hPerm : ∀ M : ℕ, h ≤ M → ∀ (σ : Equiv.Perm (Fin M)) (ω : Fin M → Ξ), sol M (ω ∘ σ) = sol M ω)
    (hFull : ∀ M : ℕ, h < M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∃ hCard : (leaveOneOutSupport sol M ω).card = h,
        sol h (subSample (leaveOneOutSupport sol M ω) hCard ω) = sol M ω)
    (hk : 1 ≤ k) :
    let I₀ := Finset.univ.map (Fin.castAddOrderEmb k : Fin N ↪o Fin (N + k)).toEmbedding
    (Measure.pi (fun _ : Fin (N + k) ↦ P)).real
        {ω : Fin (N + k) → Ξ | leaveOneOutSupport sol (N + k) ω ⊆ I₀} =
      (N.choose h : ℝ) / ((N + k).choose h : ℝ) := by
  intro I₀; let M := N + k; have hM : h < M := by omega
  let μM := Measure.pi (fun _ : Fin M ↦ P)
  have hMeasS : Measurable (leaveOneOutSupport sol M) :=
    measurable_leaveOneOutSupport (hMeas (M - 1) (by omega)) (hMeas M (by omega))
  have haeCard : ∀ᵐ ω ∂μM, (leaveOneOutSupport sol M ω).card = h :=
    (hFull M hM).mono fun _ ⟨hCard, _⟩ ↦ hCard
  have heq_prob : ∀ (J₁ J₂ : Finset (Fin M)), J₁.card = h → J₂.card = h →
      μM.real {ω | leaveOneOutSupport sol M ω = J₁} =
        μM.real {ω | leaveOneOutSupport sol M ω = J₂} :=
    fun J₁ J₂ hJ₁ hJ₂ ↦ by
      let eJ : J₂ ≃ J₁ := (Fintype.equivFinOfCardEq (by simpa using hJ₂)).trans
        (Fintype.equivFinOfCardEq (by simpa using hJ₁)).symm
      let σ : Equiv.Perm (Fin M) := Equiv.extendSubtype eJ
      have hσ_mem : ∀ i : Fin M, σ i ∈ J₁ ↔ i ∈ J₂ := fun i ↦ by
        refine ⟨fun hσi ↦ ?_, fun hi ↦ ?_⟩
        · have hi₀ := (eJ.symm ⟨σ i, hσi⟩).property
          have hσ_eq : σ (eJ.symm ⟨σ i, hσi⟩).val = σ i := by
            rw [Equiv.extendSubtype_apply_of_mem eJ _ hi₀]
            exact congrArg Subtype.val (eJ.apply_symm_apply ⟨σ i, hσi⟩)
          exact σ.injective hσ_eq ▸ hi₀
        · rw [Equiv.extendSubtype_apply_of_mem eJ i hi]; exact (eJ ⟨i, hi⟩).property
      have hpre : {ω : Fin M → Ξ | leaveOneOutSupport sol M ω = J₁} =
          (fun ω ↦ ω ∘ σ) ⁻¹' {ω : Fin M → Ξ | leaveOneOutSupport sol M ω = J₂} := by
        ext ω; simp only [mem_ofPred_eq, mem_preimage, Finset.ext_iff,
          mem_leaveOneOutSupport_comp_perm_iff (hPerm (M - 1) (by omega)) (hPerm M (by omega)) σ ω]
        exact ⟨fun h i ↦ (h (σ i)).trans (hσ_mem i), fun h i ↦ by
          have := (h (σ.symm i)).trans (hσ_mem (σ.symm i)).symm; simpa using this⟩
      rw [hpre]; exact (measurePreserving_perm (P := P) σ).measureReal_preimage
        ((measurableSet_singleton J₂).preimage hMeasS).nullMeasurableSet
  let J₀ : Finset (Fin M) := (I₀.powersetCard h).toList[0]'(by
    rw [List.length_pos_iff_ne_nil, ne_eq, Finset.toList_eq_nil, Finset.powersetCard_eq_empty]
    have : I₀.card = N := by simp [I₀]
    omega)
  have hJ₀ : J₀.card = h :=
    (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.getElem_mem _))).2
  let p₀ : ℝ := μM.real {ω | leaveOneOutSupport sol M ω = J₀}
  have hsum_univ : μM.real {ω | (leaveOneOutSupport sol M ω).card = h} = (M.choose h : ℝ) * p₀ := by
    rw [show {ω : Fin M → Ξ | (leaveOneOutSupport sol M ω).card = h} =
        ⋃ J ∈ (Finset.univ : Finset (Fin M)).powersetCard h,
          {ω : Fin M → Ξ | leaveOneOutSupport sol M ω = J} by ext ω; simp,
      measureReal_biUnion_finset]
    · rw [Finset.sum_congr rfl fun J hJ ↦ heq_prob J J₀ (Finset.mem_powersetCard.mp hJ).2 hJ₀]
      simp [p₀]
    · intro _ _ _ _ hne; exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    · intro J _; exact (measurableSet_singleton J).preimage hMeasS
  have huniv_one : μM.real {ω | (leaveOneOutSupport sol M ω).card = h} = 1 := by
    have hm : MeasurableSet {ω : Fin M → Ξ | (leaveOneOutSupport sol M ω).card = h} :=
      (measurableSet_singleton h).preimage
        ((measurable_of_countable (Finset.card : Finset (Fin M) → ℕ)).comp hMeasS)
    rw [ae_iff] at haeCard
    have h1 : μM {ω : Fin M → Ξ | (leaveOneOutSupport sol M ω).card = h} = 1 := by
      rw [← prob_compl_eq_zero_iff hm]; simpa [Set.compl_def, ne_eq] using haeCard
    simp [Measure.real, h1]
  have hsum_sub : μM.real {ω | leaveOneOutSupport sol M ω ⊆ I₀} = (N.choose h : ℝ) * p₀ := by
    rw [measureReal_congr (haeCard.mono fun ω hω ↦
        show (ω ∈ {ω | leaveOneOutSupport sol M ω ⊆ I₀}) ↔
          (ω ∈ {ω | leaveOneOutSupport sol M ω ⊆ I₀ ∧ (leaveOneOutSupport sol M ω).card = h}) by
          simp [hω]),
      show {ω : Fin M → Ξ |
          leaveOneOutSupport sol M ω ⊆ I₀ ∧ (leaveOneOutSupport sol M ω).card = h} =
        ⋃ J ∈ I₀.powersetCard h, {ω : Fin M → Ξ | leaveOneOutSupport sol M ω = J} by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_powersetCard, exists_prop]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ heq ▸ h⟩,
      measureReal_biUnion_finset]
    · rw [Finset.sum_congr rfl fun J hJ ↦ heq_prob J J₀ (Finset.mem_powersetCard.mp hJ).2 hJ₀]
      simp [I₀, p₀]
    · intro _ _ _ _ hne; exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    · intro J _; exact (measurableSet_singleton J).preimage hMeasS
  have hp₀ : p₀ = 1 / (M.choose h : ℝ) := eq_div_of_mul_eq
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (hhN.trans (Nat.le_add_right N k))).ne')
    (by linarith [hsum_univ, huniv_one])
  rw [hsum_sub, hp₀]; ring

/-- **Campi–Garatti Exact Beta Distribution under Full Support**:
For `1 ≤ h ≤ N` and a measurable, permutation-invariant, almost-surely feasible, consistent solver
family `(sol M)_{M ≥ h}` whose leave-one-out support `leaveOneOutSupport sol M ω` has exact
cardinality `h` and compresses `sol M ω` almost surely for `M > h`, the violation probability
`scenarioViolationProb P Xset (sol N ω)` under `P^N` has the exact
`ProbabilityTheory.betaMeasure h (N - h + 1)` distribution. -/
theorem campiGaratti_exact_beta_of_full_support
    {X Ξ : Type*} [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2})
    {h N : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N) (sol : (M : ℕ) → (Fin M → Ξ) → X)
    (hMeas : ∀ M : ℕ, h ≤ M → Measurable (sol M))
    (hPerm : ∀ M : ℕ, h ≤ M → ∀ (σ : Equiv.Perm (Fin M)) (ω : Fin M → Ξ), sol M (ω ∘ σ) = sol M ω)
    (hFeas : ∀ M : ℕ, h ≤ M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∀ i : Fin M, sol M ω ∈ Xset (ω i))
    (hCons : ∀ M : ℕ, h ≤ M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∀ {N' : ℕ}, h ≤ N' → N' < M → ∀ (I : Finset (Fin M)) (hI : I.card = N'),
        (∀ j ∉ I, sol N' (subSample I hI ω) ∈ Xset (ω j)) → sol M ω = sol N' (subSample I hI ω))
    (hFull : ∀ M : ℕ, h < M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∃ hCard : (leaveOneOutSupport sol M ω).card = h,
        sol h (subSample (leaveOneOutSupport sol M ω) hCard ω) = sol M ω) :
    (Measure.pi (fun _ : Fin N ↦ P)).map (fun ω ↦ scenarioViolationProb P Xset (sol N ω)) =
      ProbabilityTheory.betaMeasure h (N - h + 1 : ℕ) := by
  let v : (Fin N → Ξ) → ℝ := fun ω ↦ scenarioViolationProb P Xset (sol N ω)
  have hv_meas : Measurable v := (measurable_scenarioViolationProb P hXset).comp (hMeas N hhN)
  have hμProb : IsProbabilityMeasure ((Measure.pi (fun _ : Fin N ↦ P)).map v) :=
    (Measure.isProbabilityMeasure_map_iff hv_meas.aemeasurable).mpr inferInstance
  have hμIcc : ∀ᵐ t ∂(Measure.pi (fun _ : Fin N ↦ P)).map v, t ∈ Icc (0 : ℝ) 1 :=
    (MeasureTheory.ae_map_iff (f := v) hv_meas.aemeasurable measurableSet_Icc).mpr (ae_of_all _
      fun ω ↦ ⟨scenarioViolationProb_nonneg P Xset _, scenarioViolationProb_le_one P Xset _⟩)
  refine measure_eq_betaMeasure_of_integral_one_sub_pow_eq hμIcc hh hhN fun k ↦ ?_
  change ∫ t, (fun x : ℝ ↦ (1 - x) ^ k) t ∂(Measure.pi (fun _ : Fin N ↦ P)).map v = _
  rw [MeasureTheory.integral_map hv_meas.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, add_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hhN).ne')).symm
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0; let M := N + k
    let I₀ := Finset.univ.map (Fin.castAddOrderEmb k : Fin N ↪o Fin M).toEmbedding
    have hI₀ : I₀.card = N := by simp [I₀]
    have hI₀c : (Finset.univ \ I₀).card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_fin, hI₀]; omega
    have hton := measureReal_split_forall_mem (P := P) hXset I₀ hI₀ hI₀c (hMeas N hhN)
      MeasurableSet.univ
    simp only [preimage_univ, Measure.restrict_univ] at hton; rw [← hton]
    have hsub_eq : ∀ ω : Fin M → Ξ, subSample I₀ hI₀ ω = fun r : Fin N ↦ ω (Fin.castAdd k r) :=
      fun ω ↦ by funext r; dsimp only [subSample, I₀]; rw [prefixEmb_orderEmbOfFin]; rfl
    have hae_rem_cons : ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
        ∀ r : Fin M, ∀ {N' : ℕ}, h ≤ N' → N' < M - 1 →
          ∀ (I : Finset (Fin (M - 1))) (hI : I.card = N'),
            (∀ j ∉ I, sol N' (subSample I hI (removeCoord ω r)) ∈ Xset (removeCoord ω r j)) →
              sol (M - 1) (removeCoord ω r) = sol N' (subSample I hI (removeCoord ω r)) := by
      rw [ae_all_iff]; intro r
      exact (measurePreserving_removeCoord (P := P) r).quasiMeasurePreserving.ae
        (hCons (M - 1) (by omega))
    have hae_equiv : {ω : Fin M → Ξ | sol N (subSample I₀ hI₀ ω) ∈ Set.univ ∧
        ∀ j ∉ I₀, sol N (subSample I₀ hI₀ ω) ∈ Xset (ω j)} =ᵐ[Measure.pi (fun _ : Fin M ↦ P)]
        {ω : Fin M → Ξ | leaveOneOutSupport sol M ω ⊆ I₀} := by
      filter_upwards [hFeas M (by omega), hCons M (by omega), hFull M (by omega), hae_rem_cons,
        (measurePreserving_subSample (P := P) I₀ hI₀).quasiMeasurePreserving.ae (hCons N hhN)]
        with ω hωFeas hωCons hωFull hωRemCons hωSubCons
      simp only [Set.mem_univ, true_and]; refine ⟨fun hE ↦ ?_, fun hSsub ↦ ?_⟩
      · have hsolM : sol M ω = sol N (subSample I₀ hI₀ ω) := hωCons hhN (by omega) I₀ hI₀ hE
        intro r hr; by_contra hrI₀; rw [mem_leaveOneOutSupport_iff] at hr
        have hI₀_sub : I₀ ⊆ Finset.univ.erase r := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxr ↦ hrI₀ (hxr ▸ hx), Finset.mem_univ x⟩
        obtain ⟨I', hI', hI'map, hsub_raw⟩ := exists_subSample_subset_eq
          (Finset.univ.erase r) (by simp : (Finset.univ.erase r).card = M - 1) hI₀_sub hI₀
        have hsub' : subSample I' hI' (removeCoord ω r) = subSample I₀ hI₀ ω := by
          rw [removeCoord_eq_subSample_erase]; exact hsub_raw ω
        rcases eq_or_lt_of_le (show N ≤ M - 1 by omega) with hNM1 | hNM1
        · have hI'univ : I' = Finset.univ := Finset.eq_univ_of_card I' (by simp [hI', hNM1])
          have hsol_id : sol N (subSample I' hI' (removeCoord ω r)) =
              sol (M - 1) (removeCoord ω r) := by
            have h1 : ∀ (n : ℕ) (_ : n = M - 1) (J : Finset (Fin (M - 1))) (hJ : J.card = n)
                (_ : J = Finset.univ),
                sol n (subSample J hJ (removeCoord ω r)) = sol (M - 1) (removeCoord ω r) := by
              rintro _ rfl J hJ rfl; rw [subSample_univ]
            exact h1 N hNM1 I' hI' hI'univ
          exact hr (by rw [← hsol_id, congrArg (sol N) hsub', ← hsolM])
        · have hcons' := hωRemCons r hhN hNM1 I' hI' fun j hj ↦ by
            have hjI₀ : removeCoordIndex r j ∉ I₀ := fun hmem ↦ by
              have hmem' : (Finset.univ.erase r).orderEmbOfFin (by simp) j ∈ I₀ := by
                rwa [← congrFun (removeCoordIndex_eq_orderEmbOfFin r) j]
              obtain ⟨t, ht, heq'⟩ := Finset.mem_map.mp (hI'map.symm ▸ hmem')
              exact hj ((Finset.orderEmbOfFin _ _).injective heq' ▸ ht)
            rw [hsub']; exact hE (removeCoordIndex r j) hjI₀
          exact hr (hcons'.trans ((congrArg (sol N) hsub').trans hsolM.symm))
      · obtain ⟨hCard, hcomp⟩ := hωFull
        obtain ⟨S', hS', _, hsub_raw⟩ := exists_subSample_subset_eq I₀ hI₀ hSsub hCard
        have hsubS' := hsub_raw ω
        have hsolN : sol N (subSample I₀ hI₀ ω) = sol M ω := by
          rcases eq_or_lt_of_le hhN with rfl | hhNlt
          · have hS'univ : S' = Finset.univ := Finset.eq_univ_of_card S' (by simp [hS'])
            have hsub_id : subSample S' hS' (subSample I₀ hI₀ ω) = subSample I₀ hI₀ ω := by
              subst hS'univ; exact subSample_univ hS' _
            rw [← hsub_id, hsubS', hcomp]
          · refine (hωSubCons le_rfl hhNlt S' hS' fun t _ ↦ ?_).trans
              ((congrArg (sol h) hsubS').trans hcomp)
            rw [hsubS', hcomp, hsub_eq]; exact hωFeas (Fin.castAdd k t)
        intro j _; rw [hsolN]; exact hωFeas j
    rw [measureReal_congr hae_equiv]
    exact prob_leaveOneOutSupport_subset_prefix hh hhN sol hMeas hPerm hFull hk

/-- **Campi–Garatti Exact Beta Tail Probability under Full Support**:
Under the hypotheses of `campiGaratti_exact_beta_of_full_support`, for every `ε ∈ [0, 1]`,
`(P^N).real {ω | ε < scenarioViolationProb P Xset (sol N ω)} = scenarioBinomialTail N h ε`. -/
theorem campiGaratti_prob_violation_gt_eq_of_full_support
    {X Ξ : Type*} [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2})
    {h N : ℕ} (hh : 1 ≤ h) (hhN : h ≤ N) (sol : (M : ℕ) → (Fin M → Ξ) → X)
    (hMeas : ∀ M : ℕ, h ≤ M → Measurable (sol M))
    (hPerm : ∀ M : ℕ, h ≤ M → ∀ (σ : Equiv.Perm (Fin M)) (ω : Fin M → Ξ), sol M (ω ∘ σ) = sol M ω)
    (hFeas : ∀ M : ℕ, h ≤ M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∀ i : Fin M, sol M ω ∈ Xset (ω i))
    (hCons : ∀ M : ℕ, h ≤ M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∀ {N' : ℕ}, h ≤ N' → N' < M → ∀ (I : Finset (Fin M)) (hI : I.card = N'),
        (∀ j ∉ I, sol N' (subSample I hI ω) ∈ Xset (ω j)) → sol M ω = sol N' (subSample I hI ω))
    (hFull : ∀ M : ℕ, h < M → ∀ᵐ ω ∂Measure.pi (fun _ : Fin M ↦ P),
      ∃ hCard : (leaveOneOutSupport sol M ω).card = h,
        sol h (subSample (leaveOneOutSupport sol M ω) hCard ω) = sol M ω)
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin N ↦ P)).real {ω | ε < scenarioViolationProb P Xset (sol N ω)} =
      scenarioBinomialTail N h ε := by
  let v : (Fin N → Ξ) → ℝ := fun ω ↦ scenarioViolationProb P Xset (sol N ω)
  have hv_meas : Measurable v := (measurable_scenarioViolationProb P hXset).comp (hMeas N hhN)
  have hmap : ((Measure.pi (fun _ : Fin N ↦ P)).map v).real (Ioi ε) =
      (Measure.pi (fun _ : Fin N ↦ P)).real (v ⁻¹' Ioi ε) := by
    rw [Measure.real, Measure.map_apply hv_meas measurableSet_Ioi]; rfl
  rw [show {ω | ε < scenarioViolationProb P Xset (sol N ω)} = v ⁻¹' Ioi ε from rfl, ← hmap,
    campiGaratti_exact_beta_of_full_support hXset hh hhN sol hMeas hPerm hFeas hCons hFull,
    scenarioBinomialTail_eq_betaMeasure_Ioi hh hhN hε]

end ExactBeta

end PaperLib.Optimization
