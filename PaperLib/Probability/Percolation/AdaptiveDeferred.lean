module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Independence.InfinitePi

/-!
# Adaptive Deferred Decisions and Staged Output Completion

This module formalizes the principle of adaptive deferred decisions for countable-index
independent families and staged adaptive output assignments:

1. **Unused-coordinate product identities (`ProbabilityTheory.UnusedCoordProductLaw`)**:
   a sub-$\sigma$-algebra $\mathcal{F} \le \mathcal{M}_\Omega$ together with a random revealed
   label set $R : \Omega \to \mathrm{Set}\, I$ preserves the original product law of a source
   family $Z : \forall i : I, \Omega \to \alpha_i$ on every deterministic finite subset
   $F \subseteq I$ disjoint from $R(\omega)$, extended to general measurable cylinders,
   Lebesgue observables, and Bochner observables.
2. **Base, step, countable-limit, and phase preservation**:
   starting from $\mathcal{F}_0$ independent of $(Z_i)_{i \in I}$, adaptive reveals of finite
   $\mathcal{F}_n$-measurable blocks $D_n$ disjoint from $R_n$ preserve `UnusedCoordProductLaw`
   across single steps, $\mathbb{N}$-indexed limits, and $\mathbb{N} \times \mathbb{N}$ phases.
3. **Staged output completion (`ProbabilityTheory.CompletedProductLaw`)**:
   given countable output labels $J$, laws $(\nu_j)_{j \in J}$, and an $\mathcal{F}_t$-adaptive
   assignment of disjoint finite blocks with conditional law $\bigotimes_{j \in d} \nu_j$,
   enlarging by independent fillers preserves finite-dimensional marginals across steps and
   limits, yielding `P.map Y = Measure.infinitePi ν` and independence from $\mathcal{F}_0$.
4. **Sharpness witnesses**:
   nontrivial positive and negative witnesses on `ℕ → Bool` and `Fin 2 → Bool` showing adaptive
   fresh-coordinate selection preserves the product law whereas peeking breaks it.

## Main declarations

- `ProbabilityTheory.UnusedCoordProductLaw`, `ProbabilityTheory.unusedCoordProductLaw_iff`,
  `ProbabilityTheory.UnusedCoordProductLaw.mono_sigma`: unused-coordinate product law and
  monotonicity in the history $\sigma$-algebra.
- `ProbabilityTheory.unusedCoordProductLaw_initial`, `ProbabilityTheory.unusedCoordProductLaw_step`,
  `ProbabilityTheory.unusedCoordProductLaw_iSup`,
  `ProbabilityTheory.unusedCoordProductLaw_nat_limit`,
  `ProbabilityTheory.unusedCoordProductLaw_phase_limit`: base, adaptive step, countable limit,
  and two-level phase-limit preservation theorems.
- `ProbabilityTheory.UnusedCoordProductLaw.map_restrict_eq`,
  `ProbabilityTheory.UnusedCoordProductLaw.measure_inter_restrict_eq`,
  `ProbabilityTheory.UnusedCoordProductLaw.lintegral_indicator_mul_eq`,
  `ProbabilityTheory.UnusedCoordProductLaw.integral_indicator_mul_eq`: pushforward, general
  measurable cylinder, Lebesgue, and Bochner integral forms.
- `ProbabilityTheory.CompletedProductLaw`, `ProbabilityTheory.completedProductLaw_iff`,
  `ProbabilityTheory.completedProductLaw_empty`, `ProbabilityTheory.completedProductLaw_step`,
  `ProbabilityTheory.completedProductLaw_iSup`: completed finite-rectangle product law and
  preservation under adaptive assignments and limits.
- `ProbabilityTheory.map_and_indep_of_completedProductLaw_final`,
  `ProbabilityTheory.adaptive_deferred_output_nat`,
  `ProbabilityTheory.adaptive_deferred_output_phases`: final filler replacement and single- and
  two-level output-completion product law + independence theorems.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal NNReal

/-! ### Auxiliary π-λ, measurability, and product-measure lemmas -/

section AuxPiLambda

private theorem iSup_eq_generateFrom_iUnion {Ω : Type*} {m : ℕ → MeasurableSpace Ω} :
    (⨆ n, m n) =
      MeasurableSpace.generateFrom (⋃ n, {s : Set Ω | MeasurableSet[m n] s}) := by
  refine le_antisymm
    (iSup_le fun n s hs ↦ MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨n, hs⟩))
    (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
  rcases Set.mem_iUnion.mp hs with ⟨n, hn⟩; exact le_iSup m n s hn

private theorem isPiSystem_iUnion_measurableSet {Ω : Type*} {m : ℕ → MeasurableSpace Ω}
    (hmono : Monotone m) :
    IsPiSystem (⋃ n, {s : Set Ω | MeasurableSet[m n] s}) := by
  rintro s hs t ht _
  rcases Set.mem_iUnion.mp hs with ⟨n₁, hn₁⟩
  rcases Set.mem_iUnion.mp ht with ⟨n₂, hn₂⟩
  exact Set.mem_iUnion.mpr
    ⟨max n₁ n₂, (hmono (le_max_left n₁ n₂) s hn₁).inter (hmono (le_max_right n₁ n₂) t hn₂)⟩

private theorem measurableSet_forall_mem {Ω ι : Type*} {γ : ι → Type*}
    {m : MeasurableSpace Ω} [∀ i, MeasurableSpace (γ i)]
    {F : Finset ι} {f : ∀ i, Ω → γ i} (hf : ∀ i, @Measurable Ω (γ i) m _ (f i))
    {C : ∀ i, Set (γ i)} (hC : ∀ i ∈ F, MeasurableSet (C i)) :
    MeasurableSet[m] {ω | ∀ i ∈ F, f i ω ∈ C i} := by
  rw [show {ω | ∀ i ∈ F, f i ω ∈ C i} = ⋂ i ∈ F, f i ⁻¹' C i by ext; simp]
  exact @Finset.measurableSet_biInter Ω ι m _ F fun i hi ↦ hf i (hC i hi)

private theorem measurableSet_mem_iff_mem {Ω J : Type*} {m : MeasurableSpace Ω}
    {A : Ω → Set J} (hA : ∀ j, MeasurableSet[m] {ω | j ∈ A ω}) (F S : Finset J) :
    MeasurableSet[m] {ω | ∀ j ∈ F, j ∈ A ω ↔ j ∈ S} := by
  classical
  have heq : {ω | ∀ j ∈ F, j ∈ A ω ↔ j ∈ S} =
      ⋂ j ∈ F, if j ∈ S then {ω | j ∈ A ω} else {ω | j ∈ A ω}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_iInter]
    exact forall₂_congr fun j _ ↦ by by_cases hjS : j ∈ S <;> simp [hjS]
  rw [heq]
  exact @Finset.measurableSet_biInter Ω J m _ F fun j _ ↦ by
    by_cases hjS : j ∈ S <;> simp only [hjS, ↓reduceIte]; exacts [hA j, (hA j).compl]

private theorem pairwiseDisjoint_powerset_piece {Ω J : Type*}
    (E : Set Ω) (A : Ω → Set J) (F : Finset J) :
    (F.powerset : Set (Finset J)).PairwiseDisjoint
      (fun S ↦ E ∩ {ω | ∀ j ∈ F, j ∈ A ω ↔ j ∈ S}) := by
  intro S₁ hS₁ S₂ hS₂ hne; rw [Function.onFun, Set.disjoint_left]
  rintro ω ⟨_, h1⟩ ⟨_, h2⟩; apply hne; ext j
  by_cases hj : j ∈ F
  · rw [← h1 j hj, h2 j hj]
  · have h1' : j ∉ S₁ := fun hm ↦ hj (Finset.mem_powerset.mp hS₁ hm)
    have h2' : j ∉ S₂ := fun hm ↦ hj (Finset.mem_powerset.mp hS₂ hm)
    simp [h1', h2']

private theorem measure_eq_smul_pi_of_rect {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ' : Measure (∀ i, α i)}
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hrect : ∀ (C : ∀ i, Set (α i)), (∀ i, MeasurableSet (C i)) →
      μ' (Set.univ.pi C) = c * ∏ i, ν i (C i)) :
    μ' = c • Measure.pi ν := by
  have _hfin : IsFiniteMeasure μ' := by
    constructor
    have huniv := hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
    simpa [Set.pi_univ] using huniv.trans_lt (by simpa [lt_top_iff_ne_top] using hc)
  have hgen : (MeasurableSpace.pi : MeasurableSpace (∀ i, α i)) =
      MeasurableSpace.generateFrom
        (Set.pi Set.univ '' Set.pi Set.univ (fun i ↦ {s : Set (α i) | MeasurableSet s})) :=
    (generateFrom_eq_pi (fun _ ↦ MeasurableSpace.generateFrom_measurableSet)
      (fun _ ↦ ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, Set.iUnion_const _⟩)).symm
  refine ext_of_generate_finite _ hgen
    (IsPiSystem.pi fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) ?_ ?_
  · rintro _ ⟨C, hC, rfl⟩
    rw [Set.mem_univ_pi] at hC; rw [hrect C hC, smul_apply, smul_eq_mul, Measure.pi_pi]
  · simpa [Set.pi_univ, smul_apply, smul_eq_mul] using
      hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)

private theorem map_restrict_eq_smul_pi {Ω ι : Type*} {α : ι → Type*}
    {mΩ : MeasurableSpace Ω} [∀ i, MeasurableSpace (α i)]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    {A : Set Ω} {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i)) (F : Finset ι)
    (hrect : ∀ (C : ∀ i, Set (α i)), (∀ i ∈ F, MeasurableSet (C i)) →
      P (A ∩ {ω | ∀ i ∈ F, Z i ω ∈ C i}) = P A * ∏ i ∈ F, ν i (C i)) :
    (P.restrict A).map (fun ω (i : F) ↦ Z i ω) = P A • Measure.pi (fun i : F ↦ ν i) := by
  have hZF : Measurable (fun ω (i : F) ↦ Z i ω) := measurable_pi_iff.mpr fun i ↦ hZ i
  refine measure_eq_smul_pi_of_rect (fun i : F ↦ ν i) (P A) (measure_ne_top P A) fun C hC ↦ ?_
  classical
  let B : ∀ i, Set (α i) := fun i ↦ if hi : i ∈ F then C ⟨i, hi⟩ else Set.univ
  have hB : ∀ i ∈ F, MeasurableSet (B i) := fun i hi ↦ by
    simp only [B, hi, ↓reduceDIte]; exact hC ⟨i, hi⟩
  have hpre : (fun ω (i : F) ↦ Z i ω) ⁻¹' Set.univ.pi C = {ω | ∀ i ∈ F, Z i ω ∈ B i} := by
    ext ω; simp only [mem_preimage, Set.mem_univ_pi, mem_ofPred_eq]
    exact ⟨fun h i hi ↦ by simpa only [B, hi, ↓reduceDIte] using h ⟨i, hi⟩,
      fun h ⟨i, hi⟩ ↦ by simpa only [B, hi, ↓reduceDIte] using h i hi⟩
  have hprod : ∏ i : F, ν i (C i) = ∏ i ∈ F, ν i (B i) := by
    rw [← Finset.prod_attach F (fun i ↦ ν i (B i))]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [B, i.property, ↓reduceDIte]
  rw [Measure.map_apply hZF (MeasurableSet.univ_pi hC),
    Measure.restrict_apply (hZF (MeasurableSet.univ_pi hC)),
    hpre, Set.inter_comm, hrect B hB, hprod]

private theorem measure_prod_pi_finset {Ω J : Type*} {β : J → Type*}
    {mΩ : MeasurableSpace Ω} [∀ j, MeasurableSpace (β j)]
    {P : @Measure Ω mΩ}
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    {A : Set Ω} (F : Finset J) {C : ∀ j, Set (β j)} (hC : ∀ j ∈ F, MeasurableSet (C j)) :
    (P.prod (Measure.infinitePi ν))
      {p : Ω × (∀ j, β j) | p.1 ∈ A ∧ ∀ j ∈ F, p.2 j ∈ C j} = P A * ∏ j ∈ F, ν j (C j) := by
  rw [show {p : Ω × (∀ j, β j) | p.1 ∈ A ∧ ∀ j ∈ F, p.2 j ∈ C j} =
      A ×ˢ Set.pi (F : Set J) C by ext ⟨ω, φ⟩; simp [Set.mem_pi],
    Measure.prod_prod, Measure.infinitePi_pi ν hC]

private theorem pi_eq_of_measure_inter_rect {Ω J : Type*} {β : J → Type*}
    {m₀ mΩ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ) [∀ j, MeasurableSpace (β j)]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    {Y : ∀ j, Ω → β j} (hY : ∀ j, Measurable (Y j))
    (hrect : ∀ (E : Set Ω), MeasurableSet[m₀] E →
      ∀ (F : Finset J) (C : ∀ j, Set (β j)), (∀ j ∈ F, MeasurableSet (C j)) →
        P (E ∩ {ω | ∀ j ∈ F, Y j ω ∈ C j}) = P E * ∏ j ∈ F, ν j (C j)) :
    P.map (fun ω j ↦ Y j ω) = Measure.infinitePi ν ∧
      Indep m₀ (MeasurableSpace.comap (fun ω j ↦ Y j ω) MeasurableSpace.pi) P := by
  have hY_meas : Measurable (fun ω j ↦ Y j ω) := measurable_pi_iff.mpr hY
  have hmap : P.map (fun ω j ↦ Y j ω) = Measure.infinitePi ν := by
    refine Measure.eq_infinitePi ν fun F C hC ↦ ?_
    rw [Measure.map_apply hY_meas (MeasurableSet.pi F.countable_toSet fun j hj ↦ hC j hj),
      show (fun ω j ↦ Y j ω) ⁻¹' Set.pi (F : Set J) C = univ ∩ {ω | ∀ j ∈ F, Y j ω ∈ C j} by
        ext; simp [Set.mem_pi],
      hrect univ MeasurableSet.univ F C (fun j hj ↦ hC j hj), measure_univ, one_mul]
  refine ⟨hmap, (indep_iff_forall_indepSet P).mpr fun t₁ t₂ ht₁ ⟨S, hS, hpre⟩ ↦ ?_⟩
  subst hpre
  let μ₁ : Measure (∀ j, β j) := (P.restrict t₁).map (fun ω j ↦ Y j ω)
  let μ₂ : Measure (∀ j, β j) := P t₁ • Measure.infinitePi ν
  have _hfin₁ : IsFiniteMeasure μ₁ := ⟨by
    simp only [μ₁]; rw [Measure.map_apply hY_meas MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]; exact measure_lt_top P t₁⟩
  have hμ₁_eq : μ₁ = μ₂ := by
    refine ext_of_generate_finite (measurableCylinders β)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro s hs; rcases (mem_measurableCylinders s).mp hs with ⟨F, U, hU, rfl⟩
      have hF_eq : μ₁.map F.restrict = P t₁ • Measure.pi (fun j : F ↦ ν j) := by
        rw [show μ₁.map F.restrict = (P.restrict t₁).map (fun ω (j : F) ↦ Y j ω) by
          simp only [μ₁]; rw [Measure.map_map (Finset.measurable_restrict F) hY_meas]; rfl]
        exact map_restrict_eq_smul_pi ν hY F (hrect t₁ ht₁ F)
      rw [show μ₁ (cylinder F U) = (μ₁.map F.restrict) U by
            rw [Measure.map_apply (Finset.measurable_restrict F) hU]; rfl,
        show μ₂ (cylinder F U) = (P t₁ • Measure.pi (fun j : F ↦ ν j)) U by
            rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
              ← Measure.infinitePi_map_restrict (μ := ν) (I := F),
              Measure.map_apply (Finset.measurable_restrict F) hU]; rfl, hF_eq]
    · simp only [μ₁, μ₂, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [Measure.map_apply hY_meas MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hgen := congrArg (fun m : Measure (∀ j, β j) ↦ m S) hμ₁_eq
  rw [show μ₁ S = P (t₁ ∩ (fun ω j ↦ Y j ω) ⁻¹' S) by
    simp only [μ₁]; rw [Measure.map_apply hY_meas hS, Measure.restrict_apply (hY_meas hS),
      Set.inter_comm],
    show μ₂ S = P t₁ * Measure.infinitePi ν S by simp [μ₂]] at hgen
  exact (indepSet_iff_measure_inter_eq_mul (hm₀ _ ht₁) (hY_meas hS) P).mpr
    (by simpa [← hmap, Measure.map_apply hY_meas hS] using hgen)

end AuxPiLambda

/-! ### Part 1: Unused-Coordinate Product Law and Adaptive Reveal Preservation -/

section UnusedCoord

variable {Ω I : Type*} {α : I → Type*} [∀ i, MeasurableSpace (α i)]

/-- **Unused-coordinate product law** for $\mathcal{F} \le \mathcal{M}_\Omega$ and random revealed
label set $R : \Omega \to \mathrm{Set}\, I$ relative to a source family
$Z : \forall i, \Omega \to \alpha_i$ with prescribed marginals $\mu_i$:
for every $A \in \mathcal{F}$, every deterministic finite set $F \subseteq I$, and every family of
measurable sets $(B_i)_{i \in I}$,
$$P\bigl(A \cap \{F \cap R = \emptyset\} \cap \{\forall i \in F, Z_i \in B_i\}\bigr)
  = P\bigl(A \cap \{F \cap R = \emptyset\}\bigr) \prod_{i \in F} \mu_i(B_i).$$ -/
def UnusedCoordProductLaw {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (Z : ∀ i, Ω → α i) (μ : ∀ i, Measure (α i))
    (ℱ : MeasurableSpace Ω) (R : Ω → Set I) : Prop :=
  ∀ (A : Set Ω), MeasurableSet[ℱ] A →
    ∀ (F : Finset I) (B : ∀ i, Set (α i)), (∀ i ∈ F, MeasurableSet (B i)) →
      P (A ∩ {ω | Disjoint (F : Set I) (R ω)} ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i}) =
        P (A ∩ {ω | Disjoint (F : Set I) (R ω)}) * ∏ i ∈ F, μ i (B i)

/-- Characterization of `UnusedCoordProductLaw` by its defining rectangle identity. -/
theorem unusedCoordProductLaw_iff {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (Z : ∀ i, Ω → α i) (μ : ∀ i, Measure (α i))
    (ℱ : MeasurableSpace Ω) (R : Ω → Set I) :
    UnusedCoordProductLaw P Z μ ℱ R ↔
      ∀ (A : Set Ω), MeasurableSet[ℱ] A →
        ∀ (F : Finset I) (B : ∀ i, Set (α i)), (∀ i ∈ F, MeasurableSet (B i)) →
          P (A ∩ {ω | Disjoint (F : Set I) (R ω)} ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i}) =
            P (A ∩ {ω | Disjoint (F : Set I) (R ω)}) * ∏ i ∈ F, μ i (B i) :=
  Iff.rfl

/-- `UnusedCoordProductLaw` is antitone in the history $\sigma$-algebra $\mathcal{F}$. -/
theorem UnusedCoordProductLaw.mono_sigma {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {Z : ∀ i, Ω → α i} {μ : ∀ i, Measure (α i)} {ℱ₁ ℱ₂ : MeasurableSpace Ω} {R : Ω → Set I}
    (h : UnusedCoordProductLaw P Z μ ℱ₂ R) (hle : ℱ₁ ≤ ℱ₂) :
    UnusedCoordProductLaw P Z μ ℱ₁ R :=
  fun A hA F B hB ↦ h A (hle A hA) F B hB

/-- Under `UnusedCoordProductLaw`, the restricted pushforward of $Z|_F$ on
$A \cap \{F \cap R = \emptyset\}$ equals
$P(A \cap \{F \cap R = \emptyset\}) \cdot \bigotimes_{i \in F} \mu_i$. -/
theorem UnusedCoordProductLaw.map_restrict_eq {ℱ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i))
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {R : Ω → Set I} (hU : UnusedCoordProductLaw P Z μ ℱ R)
    {A : Set Ω} (hA : MeasurableSet[ℱ] A) (F : Finset I) :
    (P.restrict (A ∩ {ω | Disjoint (F : Set I) (R ω)})).map (fun ω (i : F) ↦ Z i ω) =
      P (A ∩ {ω | Disjoint (F : Set I) (R ω)}) • Measure.pi (fun i : F ↦ μ i) :=
  map_restrict_eq_smul_pi μ hZ F (hU A hA F)

/-- Extension of `UnusedCoordProductLaw` from rectangles to arbitrary measurable cylinder sets
$S \subseteq \prod_{i \in F} \alpha_i$. -/
theorem UnusedCoordProductLaw.measure_inter_restrict_eq {ℱ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i))
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {R : Ω → Set I} (hU : UnusedCoordProductLaw P Z μ ℱ R)
    {A : Set Ω} (hA : MeasurableSet[ℱ] A) (F : Finset I)
    {S : Set (∀ i : F, α i)} (hS : MeasurableSet S) :
    P (A ∩ {ω | Disjoint (F : Set I) (R ω)} ∩ {ω | (fun i : F ↦ Z i ω) ∈ S}) =
      P (A ∩ {ω | Disjoint (F : Set I) (R ω)}) * (Measure.pi fun i : F ↦ μ i) S := by
  have hZF : Measurable (fun ω (i : F) ↦ Z i ω) := measurable_pi_iff.mpr fun i ↦ hZ i
  have hmap := congrArg (fun m : Measure (∀ i : F, α i) ↦ m S) (hU.map_restrict_eq hZ hA F)
  rw [Measure.map_apply hZF hS, Measure.restrict_apply (hZF hS), smul_apply, smul_eq_mul,
    Set.inter_comm] at hmap
  exact hmap

/-- Lebesgue-integral form of `UnusedCoordProductLaw` for nonnegative measurable observables
$g : (\forall i : F, \alpha_i) \to [0, \infty]$. -/
theorem UnusedCoordProductLaw.lintegral_indicator_mul_eq {ℱ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i))
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {R : Ω → Set I} (hU : UnusedCoordProductLaw P Z μ ℱ R)
    {A : Set Ω} (hA : MeasurableSet[ℱ] A) (F : Finset I)
    {g : (∀ i : F, α i) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in A ∩ {ω | Disjoint (F : Set I) (R ω)}, g (fun i : F ↦ Z i ω) ∂P =
      P (A ∩ {ω | Disjoint (F : Set I) (R ω)}) * ∫⁻ z, g z ∂Measure.pi (fun i : F ↦ μ i) := by
  have hZF : Measurable (fun ω (i : F) ↦ Z i ω) := measurable_pi_iff.mpr fun i ↦ hZ i
  rw [← lintegral_map hg hZF, hU.map_restrict_eq hZ hA F, lintegral_smul_measure, smul_eq_mul]

/-- Bochner-integral form of `UnusedCoordProductLaw` for real-valued measurable observables
$g : (\forall i : F, \alpha_i) \to \mathbb{R}$:
$$\mathbb{E}[\mathbf{1}_{A \cap \{F \cap R = \emptyset\}} \, g(Z|_F)]
  = P(A \cap \{F \cap R = \emptyset\}) \int g \, d\Bigl(\bigotimes_{i \in F} \mu_i\Bigr).$$ -/
theorem UnusedCoordProductLaw.integral_indicator_mul_eq {ℱ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i))
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {R : Ω → Set I} (hU : UnusedCoordProductLaw P Z μ ℱ R)
    {A : Set Ω} (hA : MeasurableSet[ℱ] A) (F : Finset I)
    {g : (∀ i : F, α i) → ℝ} (hg : Measurable g) :
    ∫ ω in A ∩ {ω | Disjoint (F : Set I) (R ω)}, g (fun i : F ↦ Z i ω) ∂P =
      P.real (A ∩ {ω | Disjoint (F : Set I) (R ω)}) *
        ∫ z, g z ∂Measure.pi (fun i : F ↦ μ i) := by
  have hZF : Measurable (fun ω (i : F) ↦ Z i ω) := measurable_pi_iff.mpr fun i ↦ hZ i
  change ∫ ω, g (fun i : F ↦ Z i ω) ∂(P.restrict (A ∩ {ω | Disjoint (F : Set I) (R ω)})) = _
  rw [← integral_map hZF.aemeasurable hg.aestronglyMeasurable,
    hU.map_restrict_eq hZ hA F, integral_smul_measure, smul_eq_mul, measureReal_def]

/-- **Base case**: if the source coordinates $(Z_i)_{i \in I}$ are mutually independent with
laws $\mu_i$, and the initial $\sigma$-algebra $\mathcal{F}_0$ is independent of the entire source
family $\sigma(Z_i : i \in I)$, then `UnusedCoordProductLaw` holds at $R = \emptyset$. -/
theorem unusedCoordProductLaw_initial {ℱ₀ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ}
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z P)
    {μ : ∀ i, Measure (α i)} (hZ_law : ∀ i, P.map (Z i) = μ i)
    (h0_indep : Indep ℱ₀ (TauCeti.Probability.blockSigma Z Set.univ) P) :
    UnusedCoordProductLaw P Z μ ℱ₀ (fun _ ↦ ∅) := by
  intro A hA F B hB
  have hrect_mem : MeasurableSet[TauCeti.Probability.blockSigma Z Set.univ]
      {ω | ∀ i ∈ F, Z i ω ∈ B i} := by
    rw [show {ω | ∀ i ∈ F, Z i ω ∈ B i} = ⋂ i ∈ F, Z i ⁻¹' B i by ext; simp]
    exact @Finset.measurableSet_biInter Ω I (TauCeti.Probability.blockSigma Z Set.univ) _ F
      fun i hi ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_univ i) (hB i hi)
  have h_inter := ((indep_iff_forall_indepSet P).mp h0_indep A {ω | ∀ i ∈ F, Z i ω ∈ B i}
    hA hrect_mem).measure_inter_eq_mul
  rw [show {ω : Ω | Disjoint (F : Set I) ∅} = Set.univ by ext; simp, Set.inter_univ, h_inter]
  congr 1
  rw [show {ω | ∀ i ∈ F, Z i ω ∈ B i} = ⋂ i ∈ F, Z i ⁻¹' B i by ext; simp,
    hZ_indep.meas_biInter (S := F) (s := fun i ↦ Z i ⁻¹' B i) (fun i hi ↦ ⟨B i, hB i hi, rfl⟩)]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [← hZ_law i, Measure.map_apply (hZ i) (hB i hi)]

private theorem sup_blockSigma_generateFrom_piSystem {Ω I : Type*} {α : I → Type*}
    [∀ i, MeasurableSpace (α i)] (ℱ : MeasurableSpace Ω) (Z : ∀ i, Ω → α i) (d : Finset I) :
    let 𝒞 : Set (Set Ω) :=
      {S : Set Ω | ∃ (G : Set Ω) (C : ∀ i, Set (α i)),
        MeasurableSet[ℱ] G ∧ (∀ i ∈ d, MeasurableSet (C i)) ∧
        S = G ∩ {ω | ∀ i ∈ d, Z i ω ∈ C i}}
    IsPiSystem 𝒞 ∧
      ℱ ⊔ TauCeti.Probability.blockSigma Z (d : Set I) = MeasurableSpace.generateFrom 𝒞 := by
  classical
  intro 𝒞
  refine ⟨?_, le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)⟩
  · rintro _ ⟨G₁, C₁, hG₁, hC₁, rfl⟩ _ ⟨G₂, C₂, hG₂, hC₂, rfl⟩ _
    refine ⟨G₁ ∩ G₂, fun i ↦ C₁ i ∩ C₂ i, hG₁.inter hG₂,
      fun i hi ↦ (hC₁ i hi).inter (hC₂ i hi), ?_⟩
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h3⟩, fun i hi ↦ ⟨h2 i hi, h4 i hi⟩⟩,
      fun ⟨⟨h1, h3⟩, h⟩ ↦ ⟨⟨h1, fun i hi ↦ (h i hi).1⟩, ⟨h3, fun i hi ↦ (h i hi).2⟩⟩⟩
  · exact fun G hG ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨G, fun _ ↦ Set.univ, hG, fun _ _ ↦ MeasurableSet.univ, by ext; simp⟩
  · rw [TauCeti.Probability.blockSigma_def]
    refine iSup₂_le fun i hi _ ⟨U, hU, hpre⟩ ↦ ?_; subst hpre
    let C : ∀ j, Set (α j) := fun j ↦ if hji : j = i then hji ▸ U else Set.univ
    have hC : ∀ j ∈ d, MeasurableSet (C j) := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa [C] using hU
      · simp [C, hji]
    refine MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, C, MeasurableSet.univ, hC, ?_⟩
    ext ω; simp only [mem_preimage, univ_inter, mem_ofPred_eq]
    refine ⟨fun h j _ ↦ ?_, fun h ↦ by simpa [C] using h i hi⟩
    by_cases hji : j = i
    · subst hji; simpa [C] using h
    · simp [C, hji]
  · rintro _ ⟨G, C, hG, hC, rfl⟩
    refine (le_sup_left (a := ℱ) (b := TauCeti.Probability.blockSigma Z (d : Set I)) _ hG).inter ?_
    rw [show {ω | ∀ i ∈ d, Z i ω ∈ C i} = ⋂ i ∈ d, Z i ⁻¹' C i by ext; simp]
    exact le_sup_right (a := ℱ) (b := TauCeti.Probability.blockSigma Z (d : Set I)) _
      (@Finset.measurableSet_biInter Ω I (TauCeti.Probability.blockSigma Z (d : Set I)) _ d
        fun i hi ↦ TauCeti.Probability.measurable_blockSigma_of_mem hi (hC i hi))

private theorem unusedCoordProductLaw_step_disjoint {Ω I : Type*} {α : I → Type*}
    [∀ i, MeasurableSpace (α i)] {ℱ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i))
    {μ : ∀ i, Measure (α i)}
    (hℱ : ℱ ≤ mΩ) {R : Ω → Set I}
    (hR : ∀ F : Finset I, MeasurableSet[ℱ] {ω | Disjoint (F : Set I) (R ω)})
    (hU : UnusedCoordProductLaw P Z μ ℱ R) {D : Ω → Finset I}
    (hD_meas : ∀ d : Finset I, MeasurableSet[ℱ] {ω | D ω = d})
    (hD_disj : ∀ ω, Disjoint (D ω : Set I) (R ω))
    {F d : Finset I} (hFd : Disjoint F d) {B : ∀ i, Set (α i)} (hB : ∀ i ∈ F, MeasurableSet (B i))
    {A'' : Set Ω}
    (hA''_meas : MeasurableSet[ℱ ⊔ TauCeti.Probability.blockSigma Z (d : Set I)] A'') :
    P (A'' ∩ ({ω | D ω = d} ∩ {ω | Disjoint (F : Set I) (R ω)}) ∩
        {ω | ∀ i ∈ F, Z i ω ∈ B i}) =
      P (A'' ∩ ({ω | D ω = d} ∩ {ω | Disjoint (F : Set I) (R ω)})) * ∏ i ∈ F, μ i (B i) := by
  classical
  have hD_sub : {ω | D ω = d} ⊆ {ω | Disjoint (d : Set I) (R ω)} := fun ω hω ↦ hω ▸ hD_disj ω
  let E₀ : Set Ω := {ω | D ω = d} ∩ {ω | Disjoint (F : Set I) (R ω)}
  have hmSup_le : ℱ ⊔ TauCeti.Probability.blockSigma Z (d : Set I) ≤ mΩ :=
    sup_le hℱ (TauCeti.Probability.blockSigma_le (d : Set I) fun i _ ↦ hZ i)
  obtain ⟨h𝒞_pi, hmSup_eq⟩ := sup_blockSigma_generateFrom_piSystem ℱ Z d
  let μL : Measure Ω := P.restrict (E₀ ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i})
  let μR : Measure Ω := (∏ i ∈ F, μ i (B i)) • P.restrict E₀
  have _hfinL : IsFiniteMeasure μL :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top P _⟩
  have h𝒞_eq : ∀ S ∈ {S : Set Ω | ∃ (G : Set Ω) (C : ∀ i, Set (α i)),
      MeasurableSet[ℱ] G ∧ (∀ i ∈ d, MeasurableSet (C i)) ∧
      S = G ∩ {ω | ∀ i ∈ d, Z i ω ∈ C i}}, μL S = μR S := by
    rintro S ⟨G, C, hG, hC, rfl⟩
    have hS_mΩ : MeasurableSet (G ∩ {ω | ∀ i ∈ d, Z i ω ∈ C i}) :=
      hmSup_le _ (hmSup_eq ▸ MeasurableSpace.measurableSet_generateFrom ⟨G, C, hG, hC, rfl⟩)
    let BC : ∀ i, Set (α i) := fun i ↦ if i ∈ F then B i else C i
    have hBC : ∀ i ∈ F ∪ d, MeasurableSet (BC i) := fun i hi ↦ by
      by_cases hiF : i ∈ F
      · simp only [BC, hiF, ↓reduceIte]; exact hB i hiF
      · simp only [BC, hiF, ↓reduceIte]; exact hC i ((Finset.mem_union.mp hi).resolve_left hiF)
    have hL_set :
        (G ∩ {ω | ∀ i ∈ d, Z i ω ∈ C i}) ∩ (E₀ ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i}) =
        (G ∩ {ω | D ω = d}) ∩ {ω | Disjoint ((F ∪ d : Finset I) : Set I) (R ω)} ∩
          {ω | ∀ i ∈ F ∪ d, Z i ω ∈ BC i} := by
      ext ω; simp only [E₀, mem_inter_iff, mem_ofPred_eq, Finset.coe_union, disjoint_union_left,
        Finset.mem_union]
      refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ ↦ ⟨⟨⟨h1, h3⟩, h4, hD_sub h3⟩, fun i hi ↦ ?_⟩,
        fun ⟨⟨⟨h1, h3⟩, h4, _⟩, h5⟩ ↦ ⟨⟨h1, fun i hid ↦ ?_⟩, ⟨h3, h4⟩, fun i hiF ↦ ?_⟩⟩
      · rcases hi with hiF | hid
        · simp only [BC, hiF, ↓reduceIte]; exact h5 i hiF
        · simp only [BC, Finset.disjoint_right.mp hFd hid, ↓reduceIte]; exact h2 i hid
      · simpa only [BC, Finset.disjoint_right.mp hFd hid, ↓reduceIte] using h5 i (Or.inr hid)
      · simpa only [BC, hiF, ↓reduceIte] using h5 i (Or.inl hiF)
    have hR_set :
        (G ∩ {ω | ∀ i ∈ d, Z i ω ∈ C i}) ∩ E₀ =
        ((G ∩ {ω | D ω = d}) ∩ {ω | Disjoint (F : Set I) (R ω)}) ∩
          {ω | Disjoint (d : Set I) (R ω)} ∩ {ω | ∀ i ∈ d, Z i ω ∈ C i} := by
      ext ω; simp only [E₀, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨⟨⟨h1, h3⟩, h4⟩, hD_sub h3⟩, h2⟩,
        fun ⟨⟨⟨⟨h1, h3⟩, h4⟩, _⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩⟩
    have hmid_eq :
        (G ∩ {ω | D ω = d}) ∩ {ω | Disjoint ((F ∪ d : Finset I) : Set I) (R ω)} =
        (G ∩ {ω | D ω = d} ∩ {ω | Disjoint (F : Set I) (R ω)}) ∩
          {ω | Disjoint (d : Set I) (R ω)} := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, Finset.coe_union, disjoint_union_left]; tauto
    have hprod_BC : ∏ i ∈ F ∪ d, μ i (BC i) =
        (∏ i ∈ F, μ i (B i)) * (∏ i ∈ d, μ i (C i)) := by
      rw [Finset.prod_union hFd]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ by simp [BC, hi])
        (Finset.prod_congr rfl fun i hi ↦ by simp [BC, Finset.disjoint_right.mp hFd hi])
    rw [Measure.restrict_apply hS_mΩ, smul_apply, smul_eq_mul, Measure.restrict_apply hS_mΩ,
      hL_set, hR_set, hU (G ∩ {ω | D ω = d}) (hG.inter (hD_meas d)) (F ∪ d) BC hBC,
      hU (G ∩ {ω | D ω = d} ∩ {ω | Disjoint (F : Set I) (R ω)})
        ((hG.inter (hD_meas d)).inter (hR F)) d C hC, hmid_eq, hprod_BC]
    ring
  have huniv : μL Set.univ = μR Set.univ :=
    h𝒞_eq Set.univ ⟨Set.univ, fun _ ↦ Set.univ, MeasurableSet.univ,
      fun _ _ ↦ MeasurableSet.univ, by ext; simp⟩
  have hres := ext_on_measurableSpace_of_generate_finite mΩ _ h𝒞_eq hmSup_le hmSup_eq h𝒞_pi
    huniv hA''_meas
  rw [show μL A'' = P (A'' ∩ (E₀ ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i})) from
      Measure.restrict_apply (hmSup_le _ hA''_meas),
    show μR A'' = (∏ i ∈ F, μ i (B i)) * P (A'' ∩ E₀) by
      simp [μR, Measure.restrict_apply (hmSup_le _ hA''_meas)]] at hres
  simpa only [E₀, Set.inter_assoc, mul_comm] using hres

/-- **Successor-step preservation**: suppose `(ℱ, R)` satisfies `UnusedCoordProductLaw`, and an
$\mathcal{F}$-measurable finite block $D : \Omega \to \mathrm{Finset}\, I$ is chosen disjoint from
$R$. Updating $R'(\omega) = R(\omega) \cup D(\omega)$ and adjoining the revealed values
$(Z_i)_{i \in D(\omega)}$ (so that on each event $\{D = d\}$, every $A' \in \mathcal{F}'$ agrees
with a set in $\mathcal{F} \vee \sigma(Z_i : i \in d)$) preserves `UnusedCoordProductLaw`. -/
theorem unusedCoordProductLaw_step [Countable I]
    {ℱ ℱ' mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i))
    {μ : ∀ i, Measure (α i)}
    (hℱ : ℱ ≤ mΩ) (hℱ' : ℱ' ≤ mΩ)
    {R : Ω → Set I} (hR : ∀ F : Finset I, MeasurableSet[ℱ] {ω | Disjoint (F : Set I) (R ω)})
    (hU : UnusedCoordProductLaw P Z μ ℱ R)
    {D : Ω → Finset I}
    (hD_meas : ∀ d : Finset I, MeasurableSet[ℱ] {ω | D ω = d})
    (hD_disj : ∀ ω, Disjoint (D ω : Set I) (R ω))
    (hℱ'_le : ∀ (d : Finset I) (A' : Set Ω), MeasurableSet[ℱ'] A' →
      ∃ A'' : Set Ω,
        MeasurableSet[ℱ ⊔ TauCeti.Probability.blockSigma Z (d : Set I)] A'' ∧
        A' ∩ {ω | D ω = d} = A'' ∩ {ω | D ω = d}) :
    UnusedCoordProductLaw P Z μ ℱ' (fun ω ↦ R ω ∪ (D ω : Set I)) := by
  intro A' hA' F B hB
  have hpart : ∀ (S : Set Ω), S = ⋃ d : Finset I, S ∩ {ω | D ω = d} := fun S ↦ by ext; simp
  have hpair : Pairwise (fun d₁ d₂ : Finset I ↦ Disjoint {ω | D ω = d₁} {ω | D ω = d₂}) := by
    intro d₁ d₂ hne; rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hmeas_D : ∀ d : Finset I, MeasurableSet {ω | D ω = d} := fun d ↦ hℱ _ (hD_meas d)
  have hmeas_disj : MeasurableSet {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))} := by
    rw [show {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))} =
        {ω | Disjoint (F : Set I) (R ω)} ∩ ⋃ (d : Finset I) (_ : Disjoint F d), {ω | D ω = d} by
      ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop,
        disjoint_union_right, Finset.disjoint_coe]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, D ω, h2, rfl⟩, fun ⟨h1, d, hd, heq⟩ ↦ ⟨h1, heq ▸ hd⟩⟩]
    exact (hℱ _ (hR F)).inter
      (MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun _ ↦ hmeas_D d)
  have hmeas_B : MeasurableSet {ω | ∀ i ∈ F, Z i ω ∈ B i} := measurableSet_forall_mem hZ hB
  have hL_eq : P (A' ∩ {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))} ∩
        {ω | ∀ i ∈ F, Z i ω ∈ B i}) =
      ∑' d : Finset I, P (A' ∩ {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))} ∩
        {ω | ∀ i ∈ F, Z i ω ∈ B i} ∩ {ω | D ω = d}) := by
    conv_lhs => rw [hpart (A' ∩ {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))} ∩
      {ω | ∀ i ∈ F, Z i ω ∈ B i})]
    exact measure_iUnion (fun d₁ d₂ hne ↦ (hpair hne).mono inter_subset_right inter_subset_right)
      fun d ↦ (((hℱ' _ hA').inter hmeas_disj).inter hmeas_B).inter (hmeas_D d)
  have hR_eq : P (A' ∩ {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))}) =
      ∑' d : Finset I, P (A' ∩ {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))} ∩
        {ω | D ω = d}) := by
    conv_lhs => rw [hpart (A' ∩ {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))})]
    exact measure_iUnion (fun d₁ d₂ hne ↦ (hpair hne).mono inter_subset_right inter_subset_right)
      fun d ↦ ((hℱ' _ hA').inter hmeas_disj).inter (hmeas_D d)
  rw [hL_eq, hR_eq, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun d ↦ ?_
  by_cases hFd : Disjoint F d
  · rcases hℱ'_le d A' hA' with ⟨A'', hA''_meas, hA''_eq⟩
    have hA''_iff : ∀ ω, D ω = d → (ω ∈ A' ↔ ω ∈ A'') := fun ω hω ↦ by
      simpa [hω] using congrArg (fun S : Set Ω ↦ ω ∈ S) hA''_eq
    rw [show A' ∩ {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))} ∩
          {ω | ∀ i ∈ F, Z i ω ∈ B i} ∩ {ω | D ω = d} =
        A'' ∩ ({ω | D ω = d} ∩ {ω | Disjoint (F : Set I) (R ω)}) ∩
          {ω | ∀ i ∈ F, Z i ω ∈ B i} by
        ext ω; simp only [mem_inter_iff, mem_ofPred_eq, disjoint_union_right, Finset.disjoint_coe]
        exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨⟨(hA''_iff ω h4).mp h1, h4, (h4 ▸ h2).1⟩, h3⟩,
          fun ⟨⟨h1, h4, h2⟩, h3⟩ ↦ ⟨⟨⟨(hA''_iff ω h4).mpr h1, h2, h4 ▸ hFd⟩, h3⟩, h4⟩⟩,
      show A' ∩ {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))} ∩ {ω | D ω = d} =
        A'' ∩ ({ω | D ω = d} ∩ {ω | Disjoint (F : Set I) (R ω)}) by
        ext ω; simp only [mem_inter_iff, mem_ofPred_eq, disjoint_union_right, Finset.disjoint_coe]
        exact ⟨fun ⟨⟨h1, h2⟩, h4⟩ ↦ ⟨(hA''_iff ω h4).mp h1, h4, (h4 ▸ h2).1⟩,
          fun ⟨h1, h4, h2⟩ ↦ ⟨⟨(hA''_iff ω h4).mpr h1, h2, h4 ▸ hFd⟩, h4⟩⟩]
    exact unusedCoordProductLaw_step_disjoint hZ hℱ hR hU hD_meas hD_disj hFd hB hA''_meas
  · have hemp_r : A' ∩ {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))} ∩ {ω | D ω = d} = ∅ := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 h4; rw [h4, disjoint_union_right] at h1; exact hFd (Finset.disjoint_coe.mp h1.2.2)
    have hemp_l : A' ∩ {ω | Disjoint (F : Set I) (R ω ∪ (D ω : Set I))} ∩
        {ω | ∀ i ∈ F, Z i ω ∈ B i} ∩ {ω | D ω = d} = ∅ :=
      Set.subset_empty_iff.mp fun ω hω ↦ hemp_r ▸ ⟨⟨hω.1.1.1, hω.1.1.2⟩, hω.2⟩
    rw [hemp_l, hemp_r, measure_empty, zero_mul]

/-- **Countable monotone limit preservation**: if `(ℱ_n, R_n)` is an increasing sequence satisfying
`UnusedCoordProductLaw`, then the limit $(\bigvee_n \mathcal{F}_n, \bigcup_n R_n)$ also satisfies
`UnusedCoordProductLaw`. -/
theorem unusedCoordProductLaw_iSup {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i))
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_le : ∀ n, ℱ n ≤ mΩ) (hℱ_mono : Monotone ℱ)
    {R : ℕ → Ω → Set I} (hR_mono : Monotone R)
    (hR_meas : ∀ n (F : Finset I), MeasurableSet[ℱ n] {ω | Disjoint (F : Set I) (R n ω)})
    (hU : ∀ n, UnusedCoordProductLaw P Z μ (ℱ n) (R n)) :
    UnusedCoordProductLaw P Z μ (⨆ n, ℱ n) (fun ω ↦ ⋃ n, R n ω) := by
  intro A hA F B hB
  let U_n : ℕ → Set Ω := fun n ↦ {ω | Disjoint (F : Set I) (R n ω)}
  let U_inf : Set Ω := {ω | Disjoint (F : Set I) (⋃ n, R n ω)}
  have hU_eq : U_inf = ⋂ n, U_n n := by ext ω; simp [U_inf, U_n, disjoint_iUnion_right]
  have hU_anti : Antitone U_n := fun n₁ n₂ hle ω hω ↦ hω.mono_right (hR_mono hle ω)
  have hU_meas : ∀ n, MeasurableSet (U_n n) := fun n ↦ hℱ_le n _ (hR_meas n F)
  have hB_meas : MeasurableSet {ω | ∀ i ∈ F, Z i ω ∈ B i} := measurableSet_forall_mem hZ hB
  let 𝒞 : Set (Set Ω) := ⋃ n, {S : Set Ω | MeasurableSet[ℱ n] S}
  let μL : Measure Ω := P.restrict (U_inf ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i})
  let μR : Measure Ω := (∏ i ∈ F, μ i (B i)) • P.restrict U_inf
  have _hfinL : IsFiniteMeasure μL :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top P _⟩
  have h𝒞_eq : ∀ S ∈ 𝒞, μL S = μR S := by
    intro S hS; rcases Set.mem_iUnion.mp hS with ⟨n₀, hn₀⟩
    have hS_mΩ : MeasurableSet S := hℱ_le n₀ _ hn₀
    have hS_U : S ∩ U_inf = ⋂ k : ℕ, S ∩ U_n (n₀ + k) := by
      ext ω; simp only [hU_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨h1, h2⟩ k ↦ ⟨h1, h2 (n₀ + k)⟩,
        fun h ↦ ⟨(h 0).1, fun m ↦ hU_anti (Nat.le_add_left m n₀) (h m).2⟩⟩
    have htendL : Tendsto (fun k : ℕ ↦ P (S ∩ U_n (n₀ + k) ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i}))
        atTop (nhds (P (S ∩ (U_inf ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i})))) := by
      rw [show S ∩ (U_inf ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i}) =
          ⋂ k : ℕ, S ∩ U_n (n₀ + k) ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i} by
        rw [← Set.inter_assoc, hS_U, Set.iInter_inter]]
      exact tendsto_measure_iInter_atTop
        (fun k ↦ ((hS_mΩ.inter (hU_meas (n₀ + k))).inter hB_meas).nullMeasurableSet)
        (fun k₁ k₂ hle ↦ Set.inter_subset_inter_left _ (Set.inter_subset_inter_right _
          (hU_anti (Nat.add_le_add_left hle n₀))))
        ⟨0, measure_ne_top P _⟩
    have htendR : Tendsto (fun k : ℕ ↦ (∏ i ∈ F, μ i (B i)) * P (S ∩ U_n (n₀ + k)))
        atTop (nhds ((∏ i ∈ F, μ i (B i)) * P (S ∩ U_inf))) := by
      rw [hS_U]
      refine ENNReal.Tendsto.const_mul (tendsto_measure_iInter_atTop
        (fun k ↦ (hS_mΩ.inter (hU_meas (n₀ + k))).nullMeasurableSet)
        (fun k₁ k₂ hle ↦ Set.inter_subset_inter_right _ (hU_anti (Nat.add_le_add_left hle n₀)))
        ⟨0, measure_ne_top P _⟩) (Or.inr (ENNReal.prod_ne_top (fun i _ ↦ measure_ne_top _ _)))
    simp_rw [show ∀ k : ℕ, P (S ∩ U_n (n₀ + k) ∩ {ω | ∀ i ∈ F, Z i ω ∈ B i}) =
        (∏ i ∈ F, μ i (B i)) * P (S ∩ U_n (n₀ + k)) from fun k ↦ by
      rw [hU (n₀ + k) S (hℱ_mono (Nat.le_add_right n₀ k) _ hn₀) F B hB, mul_comm]] at htendL
    simp only [μL, μR, Measure.restrict_apply hS_mΩ, smul_apply, smul_eq_mul]
    exact tendsto_nhds_unique htendL htendR
  have hres := ext_on_measurableSpace_of_generate_finite mΩ 𝒞 h𝒞_eq (iSup_le hℱ_le)
    iSup_eq_generateFrom_iUnion (isPiSystem_iUnion_measurableSet hℱ_mono)
    (h𝒞_eq Set.univ (Set.mem_iUnion.mpr ⟨0, MeasurableSet.univ⟩)) hA
  simpa only [μL, μR, Measure.restrict_apply (iSup_le hℱ_le _ hA), smul_apply,
    smul_eq_mul, mul_comm, Set.inter_assoc] using hres

/-- **$\mathbb{N}$-step adaptive reveal limit**: an $\mathbb{N}$-indexed sequence of adaptive
fresh-block reveals starting from a base `(ℱ 0, R 0)` satisfying `UnusedCoordProductLaw`
preserves `UnusedCoordProductLaw` at every finite step `n` and at the countable limit
$(\bigvee_n \mathcal{F}_n, \bigcup_n R_n)$. -/
theorem unusedCoordProductLaw_nat_limit [Countable I] {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i))
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_le : ∀ n, ℱ n ≤ mΩ) (hℱ_mono : Monotone ℱ)
    {R : ℕ → Ω → Set I}
    (hR_meas : ∀ n (F : Finset I), MeasurableSet[ℱ n] {ω | Disjoint (F : Set I) (R n ω)})
    {D : ℕ → Ω → Finset I}
    (hR_step : ∀ n ω, R (n + 1) ω = R n ω ∪ (D n ω : Set I))
    (hD_meas : ∀ n (d : Finset I), MeasurableSet[ℱ n] {ω | D n ω = d})
    (hD_disj : ∀ n ω, Disjoint (D n ω : Set I) (R n ω))
    (hℱ_step : ∀ n (d : Finset I) (A' : Set Ω), MeasurableSet[ℱ (n + 1)] A' →
      ∃ A'' : Set Ω,
        MeasurableSet[ℱ n ⊔ TauCeti.Probability.blockSigma Z (d : Set I)] A'' ∧
        A' ∩ {ω | D n ω = d} = A'' ∩ {ω | D n ω = d})
    (h0 : UnusedCoordProductLaw P Z μ (ℱ 0) (R 0)) :
    (∀ n, UnusedCoordProductLaw P Z μ (ℱ n) (R n)) ∧
      UnusedCoordProductLaw P Z μ (⨆ n, ℱ n) (fun ω ↦ ⋃ n, R n ω) := by
  have hall : ∀ n, UnusedCoordProductLaw P Z μ (ℱ n) (R n) := fun n ↦ by
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hstep := unusedCoordProductLaw_step hZ (hℱ_le n) (hℱ_le (n + 1)) (hR_meas n) ih
        (hD_meas n) (hD_disj n) (hℱ_step n)
      rwa [show (fun ω ↦ R n ω ∪ (D n ω : Set I)) = R (n + 1) from
        funext fun ω ↦ (hR_step n ω).symm] at hstep
  have hR_mono : Monotone R := monotone_nat_of_le_succ fun n ω ↦ by
    rw [hR_step n ω]; exact subset_union_left
  exact ⟨hall, unusedCoordProductLaw_iSup hZ hℱ_le hℱ_mono hR_mono hR_meas hall⟩

/-- **Two-level ($\mathbb{N} \times \mathbb{N}$) phase adaptive reveal limit**:
for phases $m \in \mathbb{N}$ of adaptive fresh-block reveals $n \in \mathbb{N}$,
`UnusedCoordProductLaw` holds at every `(m, n)`, at every phase limit, and at the grand union
$(\bigvee_m \bigvee_n \mathcal{F}_{m, n}, \bigcup_{m, n} R_{m, n})$. -/
theorem unusedCoordProductLaw_phase_limit [Countable I] {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {Z : ∀ i, Ω → α i} (hZ : ∀ i, Measurable (Z i))
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_le : ∀ m n, ℱ m n ≤ mΩ) (hℱ_mono : ∀ m, Monotone (ℱ m))
    (hℱ_phase : ∀ m, ℱ (m + 1) 0 = ⨆ n, ℱ m n)
    {R : ℕ → ℕ → Ω → Set I}
    (hR_meas : ∀ m n (F : Finset I), MeasurableSet[ℱ m n] {ω | Disjoint (F : Set I) (R m n ω)})
    {D : ℕ → ℕ → Ω → Finset I}
    (hR_step : ∀ m n ω, R m (n + 1) ω = R m n ω ∪ (D m n ω : Set I))
    (hR_phase : ∀ m ω, R (m + 1) 0 ω = ⋃ n, R m n ω)
    (hD_meas : ∀ m n (d : Finset I), MeasurableSet[ℱ m n] {ω | D m n ω = d})
    (hD_disj : ∀ m n ω, Disjoint (D m n ω : Set I) (R m n ω))
    (hℱ_step : ∀ m n (d : Finset I) (A' : Set Ω), MeasurableSet[ℱ m (n + 1)] A' →
      ∃ A'' : Set Ω,
        MeasurableSet[ℱ m n ⊔ TauCeti.Probability.blockSigma Z (d : Set I)] A'' ∧
        A' ∩ {ω | D m n ω = d} = A'' ∩ {ω | D m n ω = d})
    (h0 : UnusedCoordProductLaw P Z μ (ℱ 0 0) (R 0 0)) :
    (∀ m n, UnusedCoordProductLaw P Z μ (ℱ m n) (R m n)) ∧
      (∀ m, UnusedCoordProductLaw P Z μ (⨆ n, ℱ m n) (fun ω ↦ ⋃ n, R m n ω)) ∧
      UnusedCoordProductLaw P Z μ (⨆ m, ⨆ n, ℱ m n) (fun ω ↦ ⋃ m, ⋃ n, R m n ω) := by
  have hphase_all : ∀ m, (∀ n, UnusedCoordProductLaw P Z μ (ℱ m n) (R m n)) ∧
      UnusedCoordProductLaw P Z μ (⨆ n, ℱ m n) (fun ω ↦ ⋃ n, R m n ω) := fun m ↦ by
    induction m with
    | zero =>
      exact unusedCoordProductLaw_nat_limit hZ (hℱ_le 0) (hℱ_mono 0) (hR_meas 0)
        (hR_step 0) (hD_meas 0) (hD_disj 0) (hℱ_step 0) h0
    | succ m ih =>
      have hinit : UnusedCoordProductLaw P Z μ (ℱ (m + 1) 0) (R (m + 1) 0) := by
        rw [hℱ_phase m, show R (m + 1) 0 = fun ω ↦ ⋃ n, R m n ω from funext (hR_phase m)]
        exact ih.2
      exact unusedCoordProductLaw_nat_limit hZ (hℱ_le (m + 1)) (hℱ_mono (m + 1)) (hR_meas (m + 1))
        (hR_step (m + 1)) (hD_meas (m + 1)) (hD_disj (m + 1)) (hℱ_step (m + 1)) hinit
  refine ⟨fun m n ↦ (hphase_all m).1 n, fun m ↦ (hphase_all m).2, ?_⟩
  let 𝒢 : ℕ → MeasurableSpace Ω := fun m ↦ ⨆ n, ℱ m n
  let S : ℕ → Ω → Set I := fun m ω ↦ ⋃ n, R m n ω
  have h𝒢_mono : Monotone 𝒢 := monotone_nat_of_le_succ fun m ↦
    (hℱ_phase m).symm.trans_le (le_iSup (ℱ (m + 1)) 0)
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun m ω ↦
    (hR_phase m ω).symm.subset.trans (subset_iUnion (fun n ↦ R (m + 1) n ω) 0)
  have hS_meas : ∀ m (F : Finset I), MeasurableSet[𝒢 m] {ω | Disjoint (F : Set I) (S m ω)} :=
    fun m F ↦ by
      rw [show {ω | Disjoint (F : Set I) (S m ω)} = ⋂ n, {ω | Disjoint (F : Set I) (R m n ω)} by
        ext; simp [S, disjoint_iUnion_right]]
      exact @MeasurableSet.iInter Ω ℕ (𝒢 m) _ _ fun n ↦ (le_iSup (ℱ m) n) _ (hR_meas m n F)
  exact unusedCoordProductLaw_iSup hZ (fun m ↦ iSup_le (hℱ_le m)) h𝒢_mono hS_mono hS_meas
    fun m ↦ (hphase_all m).2

end UnusedCoord

/-! ### Part 2: Staged Output Completion and Product Law -/

section CompletedArrayDef

variable {Ω J : Type*} {β : J → Type*}

/-- Completed output array on the enlarged space $\Omega \times \prod_{j \in J} \beta_j$:
retains the assigned value $Y_j(\omega)$ for $j \in A(\omega)$ and substitutes the independent
filler coordinate $\varphi_j$ for $j \notin A(\omega)$. -/
noncomputable def completedArray (A : Ω → Set J) (Y : ∀ j, Ω → β j)
    (p : Ω × ∀ j, β j) (j : J) : β j := by
  classical
  exact if j ∈ A p.1 then Y j p.1 else p.2 j

/-- Definitional expansion of `completedArray`. -/
theorem completedArray_def (A : Ω → Set J) (Y : ∀ j, Ω → β j) (p : Ω × ∀ j, β j) (j : J) :
    completedArray A Y p j =
      @ite (β j) (j ∈ A p.1) (Classical.propDecidable _) (Y j p.1) (p.2 j) := rfl

/-- Evaluating `completedArray` at an assigned label $j \in A(\omega)$ returns $Y_j(\omega)$. -/
@[simp, grind =]
theorem completedArray_of_mem {A : Ω → Set J} {Y : ∀ j, Ω → β j} {p : Ω × ∀ j, β j} {j : J}
    (hj : j ∈ A p.1) :
    completedArray A Y p j = Y j p.1 := by
  classical simp [completedArray_def, hj]

/-- Evaluating `completedArray` at an unassigned label $j \notin A(\omega)$ returns the filler
coordinate $\varphi_j$. -/
@[simp, grind =]
theorem completedArray_of_notMem {A : Ω → Set J} {Y : ∀ j, Ω → β j} {p : Ω × ∀ j, β j} {j : J}
    (hj : j ∉ A p.1) :
    completedArray A Y p j = p.2 j := by
  classical simp [completedArray_def, hj]

end CompletedArrayDef

section OutputCompletion

variable {Ω J : Type*} {β : J → Type*} [∀ j, MeasurableSpace (β j)]

/-- **Completed finite-rectangle product law** relative to an initial $\sigma$-algebra
$m_0 \le \mathcal{M}_\Omega$: on the enlarged product space
$(\Omega \times \prod_j \beta_j, P \otimes \bigotimes_j \nu_j)$, every $E \in m_0$ and finite
measurable rectangle $\prod_{j \in F} C_j$ satisfy
$$(P \otimes \bigotimes_j \nu_j)\bigl((E \times \mathrm{univ}) \cap
  \{\forall j \in F, X_j \in C_j\}\bigr) = P(E) \prod_{j \in F} \nu_j(C_j),$$
where $X = \mathrm{completedArray}\, A\, Y$. -/
def CompletedProductLaw {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ) (m₀ : MeasurableSpace Ω)
    (ν : ∀ j, Measure (β j)) (A : Ω → Set J) (Y : ∀ j, Ω → β j) : Prop :=
  ∀ (E : Set Ω), MeasurableSet[m₀] E →
    ∀ (F : Finset J) (C : ∀ j, Set (β j)), (∀ j ∈ F, MeasurableSet (C j)) →
      (@Measure.prod Ω (∀ j, β j) mΩ _ P (Measure.infinitePi ν))
        {p : Ω × (∀ j, β j) | p.1 ∈ E ∧ ∀ j ∈ F, completedArray A Y p j ∈ C j} =
        P E * ∏ j ∈ F, ν j (C j)

/-- Characterization of `CompletedProductLaw` by its defining finite-rectangle identity. -/
theorem completedProductLaw_iff {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (m₀ : MeasurableSpace Ω) (ν : ∀ j, Measure (β j)) (A : Ω → Set J) (Y : ∀ j, Ω → β j) :
    CompletedProductLaw P m₀ ν A Y ↔
      ∀ (E : Set Ω), MeasurableSet[m₀] E →
        ∀ (F : Finset J) (C : ∀ j, Set (β j)), (∀ j ∈ F, MeasurableSet (C j)) →
          (@Measure.prod Ω (∀ j, β j) mΩ _ P (Measure.infinitePi ν))
            {p : Ω × (∀ j, β j) | p.1 ∈ E ∧ ∀ j ∈ F, completedArray A Y p j ∈ C j} =
            P E * ∏ j ∈ F, ν j (C j) :=
  Iff.rfl

/-- **Base case**: when no output labels have been assigned ($A = \emptyset$), `completedArray`
reduces to the independent filler coordinates and satisfies `CompletedProductLaw`. -/
theorem completedProductLaw_empty {m₀ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ}
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    (Y : ∀ j, Ω → β j) :
    CompletedProductLaw P m₀ ν (fun _ ↦ ∅) Y := by
  intro E _ F C hC
  have hset : {p : Ω × (∀ j, β j) | p.1 ∈ E ∧ ∀ j ∈ F, completedArray (fun _ ↦ ∅) Y p j ∈ C j} =
      {p : Ω × (∀ j, β j) | p.1 ∈ E ∧ ∀ j ∈ F, p.2 j ∈ C j} := by
    ext ⟨ω, φ⟩; simp
  rw [hset, measure_prod_pi_finset ν F hC]

private theorem measurableSet_completedArray_rect {mΩ : MeasurableSpace Ω}
    {E : Set Ω} (hE : MeasurableSet E)
    {F : Finset J} {C : ∀ j, Set (β j)} (hC : ∀ j ∈ F, MeasurableSet (C j))
    {A : Ω → Set J} (hA : ∀ j, MeasurableSet {ω | j ∈ A ω})
    {Y : ∀ j, Ω → β j} (hY : ∀ j, Measurable (Y j)) :
    MeasurableSet {p : Ω × (∀ j, β j) | p.1 ∈ E ∧ ∀ j ∈ F, completedArray A Y p j ∈ C j} := by
  have heq : {p : Ω × (∀ j, β j) | p.1 ∈ E ∧ ∀ j ∈ F, completedArray A Y p j ∈ C j} =
      {p | p.1 ∈ E} ∩ ⋂ j ∈ F,
        (({p | p.1 ∈ {ω | j ∈ A ω}} ∩ {p | Y j p.1 ∈ C j}) ∪
          ({p | p.1 ∈ {ω | j ∈ A ω}ᶜ} ∩ {p | p.2 j ∈ C j})) := by
    ext ⟨ω, φ⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
    by_cases hmem : j ∈ A ω <;> simp [hmem]
  rw [heq]
  refine (hE.preimage measurable_fst).inter (Finset.measurableSet_biInter F fun j hj ↦ ?_)
  exact ((hA j).preimage measurable_fst |>.inter (((hY j) (hC j hj)).preimage measurable_fst)).union
    (((hA j).compl.preimage measurable_fst).inter
      (((measurable_pi_apply j) (hC j hj)).preimage measurable_snd))

private theorem completedArray_piece_eq_prod {Ω J : Type*} {β : J → Type*} [DecidableEq J]
    {E : Set Ω} {F d S : Finset J} (hS : S ⊆ F \ d)
    {C : ∀ j, Set (β j)} {A : Ω → Set J} {B : Ω → Finset J} {Y : ∀ j, Ω → β j}
    (hB_disj : ∀ ω, Disjoint (B ω : Set J) (A ω)) :
    let piece := (E ∩ {ω | B ω = d}) ∩ {ω | ∀ j ∈ F \ d, j ∈ A ω ↔ j ∈ S}
    let E_S := piece ∩ {ω | ∀ j ∈ S, Y j ω ∈ C j}
    ({p : Ω × ∀ j, β j | p.1 ∈ E ∧ ∀ j ∈ F, completedArray A Y p j ∈ C j} ∩
        (piece ×ˢ Set.univ) =
      {p : Ω × ∀ j, β j | p.1 ∈ E_S ∧ ∀ j ∈ F \ S, p.2 j ∈ C j}) ∧
    ({p : Ω × ∀ j, β j | p.1 ∈ E ∧
        ∀ j ∈ F, completedArray (fun ω ↦ A ω ∪ (B ω : Set J)) Y p j ∈ C j} ∩
        (piece ×ˢ Set.univ) =
      {p : Ω × ∀ j, β j |
        p.1 ∈ (E_S ∩ {ω | ∀ j ∈ F ∩ d, Y j ω ∈ C j}) ∧ ∀ j ∈ (F \ d) \ S, p.2 j ∈ C j}) := by
  classical
  intro piece E_S
  have hjA_not : ∀ ω j, (∀ j ∈ F \ d, j ∈ A ω ↔ j ∈ S) → B ω = d → j ∈ F → j ∉ S →
      j ∉ A ω := fun ω j hAω hBω hjF hjS hm ↦ by
    by_cases hjd : j ∈ d
    · exact Set.disjoint_left.mp (hB_disj ω) (hBω ▸ hjd) hm
    · exact hjS ((hAω j (Finset.mem_sdiff.mpr ⟨hjF, hjd⟩)).mp hm)
  refine ⟨?_, ?_⟩ <;> ext ⟨ω, φ⟩ <;>
    simp only [E_S, piece, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true] <;>
    constructor
  · rintro ⟨⟨_, hF⟩, ⟨hEω, hBω⟩, hAω⟩
    refine ⟨⟨⟨⟨hEω, hBω⟩, hAω⟩, fun j hjS ↦ ?_⟩, fun j hjFS ↦ ?_⟩
    · simpa [(hAω j (hS hjS)).mpr hjS] using hF j (Finset.sdiff_subset (hS hjS))
    · rcases Finset.mem_sdiff.mp hjFS with ⟨hjF, hjS⟩
      simpa [hjA_not ω j hAω hBω hjF hjS] using hF j hjF
  · rintro ⟨⟨⟨⟨hEω, hBω⟩, hAω⟩, hYS⟩, hφ⟩
    refine ⟨⟨hEω, fun j hjF ↦ ?_⟩, ⟨hEω, hBω⟩, hAω⟩
    by_cases hjS : j ∈ S
    · rw [completedArray_of_mem (p := (ω, φ)) ((hAω j (hS hjS)).mpr hjS)]; exact hYS j hjS
    · rw [completedArray_of_notMem (p := (ω, φ)) (hjA_not ω j hAω hBω hjF hjS)]
      exact hφ j (Finset.mem_sdiff.mpr ⟨hjF, hjS⟩)
  · rintro ⟨⟨_, hF⟩, ⟨hEω, hBω⟩, hAω⟩
    refine ⟨⟨⟨⟨⟨hEω, hBω⟩, hAω⟩, fun j hjS ↦ ?_⟩, fun j hjFd ↦ ?_⟩, fun j hjFdS ↦ ?_⟩
    · simpa [Or.inl ((hAω j (hS hjS)).mpr hjS)] using hF j (Finset.sdiff_subset (hS hjS))
    · rcases Finset.mem_inter.mp hjFd with ⟨hjF, hjd⟩
      simpa [Or.inr (hBω ▸ hjd)] using hF j hjF
    · rcases Finset.mem_sdiff.mp hjFdS with ⟨hjFd, hjS⟩
      rcases Finset.mem_sdiff.mp hjFd with ⟨hjF, hjd⟩
      have hjA : j ∉ A ω ∪ (B ω : Set J) :=
        fun h ↦ h.elim (fun h1 ↦ hjS ((hAω j hjFd).mp h1)) (fun h2 ↦ hjd (hBω ▸ h2))
      simpa [hjA] using hF j hjF
  · rintro ⟨⟨⟨⟨⟨hEω, hBω⟩, hAω⟩, hYS⟩, hYFd⟩, hφ⟩
    refine ⟨⟨hEω, fun j hjF ↦ ?_⟩, ⟨hEω, hBω⟩, hAω⟩
    by_cases hjd : j ∈ d
    · rw [completedArray_of_mem (p := (ω, φ)) (Or.inr (hBω ▸ hjd))]
      exact hYFd j (Finset.mem_inter.mpr ⟨hjF, hjd⟩)
    · by_cases hjS : j ∈ S
      · rw [completedArray_of_mem (p := (ω, φ)) (Or.inl ((hAω j (hS hjS)).mpr hjS))]
        exact hYS j hjS
      · have hjFd : j ∈ F \ d := Finset.mem_sdiff.mpr ⟨hjF, hjd⟩
        have hjA : j ∉ A ω ∪ (B ω : Set J) :=
          fun h ↦ h.elim (fun h1 ↦ hjS ((hAω j hjFd).mp h1)) (fun h2 ↦ hjd (hBω ▸ h2))
        rw [completedArray_of_notMem (p := (ω, φ)) hjA]
        exact hφ j (Finset.mem_sdiff.mpr ⟨hjFd, hjS⟩)

private theorem completedProductLaw_step_piece {Ω J : Type*} {β : J → Type*}
    [∀ j, MeasurableSpace (β j)] [DecidableEq J] {ℱ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ}
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    {E : Set Ω} (hE_ℱ : MeasurableSet[ℱ] E)
    {F : Finset J} {C : ∀ j, Set (β j)} (hC : ∀ j ∈ F, MeasurableSet (C j))
    {A : Ω → Set J} {Y : ∀ j, Ω → β j}
    (hA_meas : ∀ j, MeasurableSet[ℱ] {ω | j ∈ A ω})
    (hY_assigned : ∀ (j : J) (U : Set (β j)), MeasurableSet U →
      MeasurableSet[ℱ] {ω | j ∈ A ω ∧ Y j ω ∈ U})
    {B : Ω → Finset J} (hB_meas : ∀ d : Finset J, MeasurableSet[ℱ] {ω | B ω = d})
    (hB_disj : ∀ ω, Disjoint (B ω : Set J) (A ω))
    (hB_law : ∀ (d : Finset J) (E : Set Ω), MeasurableSet[ℱ] E → E ⊆ {ω | B ω = d} →
      ∀ (C : ∀ j, Set (β j)), (∀ j ∈ d, MeasurableSet (C j)) →
        P (E ∩ {ω | ∀ j ∈ d, Y j ω ∈ C j}) = P E * ∏ j ∈ d, ν j (C j))
    (d S : Finset J) (hS : S ⊆ F \ d) :
    let piece := (E ∩ {ω | B ω = d}) ∩ {ω | ∀ j ∈ F \ d, j ∈ A ω ↔ j ∈ S}
    let R₀ : Set (Ω × ∀ j, β j) := {p | p.1 ∈ E ∧ ∀ j ∈ F, completedArray A Y p j ∈ C j}
    let R₁ : Set (Ω × ∀ j, β j) :=
      {p | p.1 ∈ E ∧ ∀ j ∈ F, completedArray (fun ω ↦ A ω ∪ (B ω : Set J)) Y p j ∈ C j}
    (P.prod (Measure.infinitePi ν)) (R₁ ∩ (piece ×ˢ Set.univ)) =
      (P.prod (Measure.infinitePi ν)) (R₀ ∩ (piece ×ˢ Set.univ)) := by
  classical
  intro piece R₀ R₁
  let E_S : Set Ω := piece ∩ {ω | ∀ j ∈ S, Y j ω ∈ C j}
  have hES_ℱ : MeasurableSet[ℱ] E_S := by
    rw [show E_S = piece ∩ ⋂ j ∈ S, {ω | j ∈ A ω ∧ Y j ω ∈ C j} by
      ext ω; simp only [E_S, piece, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      exact ⟨fun ⟨h1, h4⟩ ↦ ⟨h1, fun j hj ↦ ⟨(h1.2 j (hS hj)).mpr hj, h4 j hj⟩⟩,
        fun ⟨h1, h4⟩ ↦ ⟨h1, fun j hj ↦ (h4 j hj).2⟩⟩]
    exact ((hE_ℱ.inter (hB_meas d)).inter (measurableSet_mem_iff_mem hA_meas (F \ d) S)).inter
      (@Finset.measurableSet_biInter Ω J ℱ _ S fun j hj ↦
        hY_assigned j (C j) (hC j (Finset.sdiff_subset (hS hj))))
  obtain ⟨hR₀_piece, hR₁_piece⟩ := completedArray_piece_eq_prod hS (C := C) (Y := Y) hB_disj
  rw [hR₀_piece, hR₁_piece,
    measure_prod_pi_finset ν (F \ S) (fun j hj ↦ hC j (Finset.sdiff_subset hj)),
    measure_prod_pi_finset ν ((F \ d) \ S)
      (fun j hj ↦ hC j (Finset.sdiff_subset (Finset.sdiff_subset hj)))]
  let C_d : ∀ j, Set (β j) := fun j ↦ if j ∈ F then C j else Set.univ
  have hC_d : ∀ j ∈ d, MeasurableSet (C_d j) := fun j _ ↦ by
    by_cases hjF : j ∈ F
    · simp only [C_d, hjF, ↓reduceIte]; exact hC j hjF
    · simp only [C_d, hjF, ↓reduceIte]; exact MeasurableSet.univ
  have hFd_set : {ω | ∀ j ∈ F ∩ d, Y j ω ∈ C j} = {ω | ∀ j ∈ d, Y j ω ∈ C_d j} := by
    ext ω; simp only [mem_ofPred_eq, Finset.mem_inter]
    refine ⟨fun h j hjd ↦ ?_, fun h j ⟨hjF, hjd⟩ ↦ ?_⟩
    · by_cases hjF : j ∈ F
      · simp only [C_d, hjF, ↓reduceIte]; exact h j ⟨hjF, hjd⟩
      · simp only [C_d, hjF, ↓reduceIte]; exact Set.mem_univ _
    · simpa only [C_d, hjF, ↓reduceIte] using h j hjd
  rw [hFd_set, hB_law d E_S hES_ℱ (fun _ hω ↦ hω.1.1.2) C_d hC_d, mul_assoc]
  congr 1
  have hprod_d : ∏ j ∈ d, ν j (C_d j) = ∏ j ∈ F ∩ d, ν j (C j) := by
    rw [← Finset.prod_filter_mul_prod_filter_not d (fun j ↦ j ∈ F),
      show d.filter (fun j ↦ j ∈ F) = F ∩ d by ext j; simp [and_comm],
      show ∏ j ∈ d.filter (fun j ↦ j ∉ F), ν j (C_d j) = 1 from
        Finset.prod_eq_one fun j hj ↦ by simp [C_d, (Finset.mem_filter.mp hj).2], mul_one]
    exact Finset.prod_congr rfl fun j hj ↦ by simp [C_d, (Finset.mem_inter.mp hj).1]
  have hdisj_parts : Disjoint (F ∩ d) ((F \ d) \ S) := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj2).1).2 (Finset.mem_inter.mp hj1).2
  have hunion_parts : (F ∩ d) ∪ ((F \ d) \ S) = F \ S := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    refine ⟨?_, fun ⟨hjF, hjS⟩ ↦ by by_cases hjd : j ∈ d <;> simp_all⟩
    rintro (⟨hjF, hjd⟩ | ⟨⟨hjF, _⟩, hjS⟩)
    · exact ⟨hjF, fun hjS ↦ (Finset.mem_sdiff.mp (hS hjS)).2 hjd⟩
    · exact ⟨hjF, hjS⟩
  rw [hprod_d, ← Finset.prod_union hdisj_parts, hunion_parts]

private theorem measure_eq_tsum_powerset [Countable J] [DecidableEq J] {mΩ : MeasurableSpace Ω}
    {μP : Measure (Ω × ∀ j, β j)} {E : Set Ω} {F : Finset J} {A : Ω → Set J} {B : Ω → Finset J}
    (hB_meas : ∀ d : Finset J, MeasurableSet {ω | B ω = d})
    (hpiece_meas : ∀ d S : Finset J,
      MeasurableSet ((E ∩ {ω | B ω = d}) ∩ {ω | ∀ j ∈ F \ d, j ∈ A ω ↔ j ∈ S}))
    {R : Set (Ω × ∀ j, β j)} (hR_m : MeasurableSet R) (hR_sub : R ⊆ E ×ˢ Set.univ) :
    μP R = ∑' d : Finset J, ∑ S ∈ (F \ d).powerset,
      μP (R ∩ (((E ∩ {ω | B ω = d}) ∩ {ω | ∀ j ∈ F \ d, j ∈ A ω ↔ j ∈ S}) ×ˢ Set.univ)) := by
  classical
  have hpair_d : Pairwise (fun d₁ d₂ : Finset J ↦
      Disjoint (R ∩ ({ω | B ω = d₁} ×ˢ Set.univ)) (R ∩ ({ω | B ω = d₂} ×ˢ Set.univ))) := by
    intro d₁ d₂ hne; rw [Set.disjoint_left]
    rintro ⟨ω, φ⟩ ⟨_, h1, _⟩ ⟨_, h2, _⟩; exact hne (h1.symm.trans h2)
  nth_rw 1 [show R = ⋃ d : Finset J, R ∩ ({ω | B ω = d} ×ˢ Set.univ) by ext ⟨ω, φ⟩; simp]
  rw [measure_iUnion hpair_d fun d ↦ hR_m.inter ((hB_meas d).prod MeasurableSet.univ)]
  refine tsum_congr fun d ↦ ?_
  have hU_S : R ∩ ({ω | B ω = d} ×ˢ Set.univ) =
      ⋃ S ∈ (F \ d).powerset,
        R ∩ (((E ∩ {ω | B ω = d}) ∩ {ω | ∀ j ∈ F \ d, j ∈ A ω ↔ j ∈ S}) ×ˢ Set.univ) := by
    ext ⟨ω, φ⟩; simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, mem_univ, and_true,
      mem_iUnion, Finset.mem_powerset]
    exact ⟨fun ⟨hRω, hBω⟩ ↦ ⟨(F \ d).filter (fun j ↦ j ∈ A ω), Finset.filter_subset _ _,
      hRω, ⟨(hR_sub hRω).1, hBω⟩, fun j hj ↦ by simp [hj]⟩,
      fun ⟨_, _, hRω, ⟨_, hBω⟩, _⟩ ↦ ⟨hRω, hBω⟩⟩
  have hpair_S : ((F \ d).powerset : Set (Finset J)).PairwiseDisjoint
      (fun S ↦ R ∩ (((E ∩ {ω | B ω = d}) ∩ {ω | ∀ j ∈ F \ d, j ∈ A ω ↔ j ∈ S}) ×ˢ Set.univ)) := by
    intro S₁ hS₁ S₂ hS₂ hne; rw [Function.onFun, Set.disjoint_left]
    rintro ⟨ω, φ⟩ ⟨_, h1, _⟩ ⟨_, h2, _⟩
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_powerset_piece (E ∩ {ω | B ω = d}) A (F \ d) hS₁ hS₂ hne) h1 h2
  rw [hU_S, measure_biUnion_finset hpair_S
    (fun S _ ↦ hR_m.inter ((hpiece_meas d S).prod MeasurableSet.univ))]

/-- **Successor-step preservation of `CompletedProductLaw`**:
if `(A, Y)` satisfies `CompletedProductLaw` relative to `m₀ ≤ ℱ`, and an $\mathcal{F}$-measurable
finite block $B : \Omega \to \mathrm{Finset}\, J$ disjoint from $A$ is assigned output values
$(Y_j)_{j \in B}$ whose conditional law given $\mathcal{F}$ on $\{B = d\}$ is the product
$\bigotimes_{j \in d} \nu_j$, then updating $A'(\omega) = A(\omega) \cup B(\omega)$ preserves
`CompletedProductLaw`. -/
theorem completedProductLaw_step [Countable J] {m₀ ℱ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ}
    (hm₀ : m₀ ≤ ℱ) (hℱ : ℱ ≤ mΩ)
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    {A : Ω → Set J} {Y : ∀ j, Ω → β j} (hY : ∀ j, Measurable (Y j))
    (hA_meas : ∀ j, MeasurableSet[ℱ] {ω | j ∈ A ω})
    (hY_assigned : ∀ (j : J) (U : Set (β j)), MeasurableSet U →
      MeasurableSet[ℱ] {ω | j ∈ A ω ∧ Y j ω ∈ U})
    {B : Ω → Finset J}
    (hB_meas : ∀ d : Finset J, MeasurableSet[ℱ] {ω | B ω = d})
    (hB_disj : ∀ ω, Disjoint (B ω : Set J) (A ω))
    (hB_law : ∀ (d : Finset J) (E : Set Ω), MeasurableSet[ℱ] E → E ⊆ {ω | B ω = d} →
      ∀ (C : ∀ j, Set (β j)), (∀ j ∈ d, MeasurableSet (C j)) →
        P (E ∩ {ω | ∀ j ∈ d, Y j ω ∈ C j}) = P E * ∏ j ∈ d, ν j (C j))
    (hprev : CompletedProductLaw P m₀ ν A Y) :
    CompletedProductLaw P m₀ ν (fun ω ↦ A ω ∪ (B ω : Set J)) Y := by
  classical
  intro E hE F C hC
  let μP : Measure (Ω × ∀ j, β j) := P.prod (Measure.infinitePi ν)
  let R₀ : Set (Ω × ∀ j, β j) := {p | p.1 ∈ E ∧ ∀ j ∈ F, completedArray A Y p j ∈ C j}
  let R₁ : Set (Ω × ∀ j, β j) :=
    {p | p.1 ∈ E ∧ ∀ j ∈ F, completedArray (fun ω ↦ A ω ∪ (B ω : Set J)) Y p j ∈ C j}
  have hE_ℱ : MeasurableSet[ℱ] E := hm₀ E hE
  have hpiece_mΩ : ∀ d S : Finset J,
      MeasurableSet ((E ∩ {ω | B ω = d}) ∩ {ω | ∀ j ∈ F \ d, j ∈ A ω ↔ j ∈ S}) := fun d S ↦
    hℱ _ ((hE_ℱ.inter (hB_meas d)).inter (measurableSet_mem_iff_mem hA_meas (F \ d) S))
  have hA'_mΩ : ∀ j, MeasurableSet {ω | j ∈ A ω ∪ (B ω : Set J)} := fun j ↦ by
    rw [show {ω | j ∈ A ω ∪ (B ω : Set J)} =
        {ω | j ∈ A ω} ∪ ⋃ (d : Finset J) (_ : j ∈ d), {ω | B ω = d} by
      ext ω; simp only [mem_ofPred_eq, mem_union, Finset.mem_coe, mem_iUnion, exists_prop]
      exact ⟨fun h ↦ h.imp id (fun h2 ↦ ⟨B ω, h2, rfl⟩),
        fun h ↦ h.imp id (fun ⟨d, hd, heq⟩ ↦ heq ▸ hd)⟩]
    exact (hℱ _ (hA_meas j)).union
      (MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun _ ↦ hℱ _ (hB_meas d))
  have hR₀_meas : MeasurableSet R₀ :=
    measurableSet_completedArray_rect (hℱ _ hE_ℱ) hC (fun j ↦ hℱ _ (hA_meas j)) hY
  have hR₁_meas : MeasurableSet R₁ := measurableSet_completedArray_rect (hℱ _ hE_ℱ) hC hA'_mΩ hY
  have hR₁_eq : μP R₁ = μP R₀ := by
    rw [measure_eq_tsum_powerset (fun d ↦ hℱ _ (hB_meas d)) hpiece_mΩ hR₁_meas
        (fun p hp ↦ ⟨hp.1, trivial⟩),
      measure_eq_tsum_powerset (fun d ↦ hℱ _ (hB_meas d)) hpiece_mΩ hR₀_meas
        (fun p hp ↦ ⟨hp.1, trivial⟩)]
    exact tsum_congr fun d ↦ Finset.sum_congr rfl fun S hS ↦
      completedProductLaw_step_piece ν hE_ℱ hC hA_meas hY_assigned hB_meas hB_disj hB_law d S
        (Finset.mem_powerset.mp hS)
  exact hR₁_eq.trans (hprev E hE F C hC)

/-- **Countable monotone limit preservation of `CompletedProductLaw`**:
if `A n ↑ A_∞` is an increasing sequence of assigned label sets satisfying `CompletedProductLaw`
at every stage `n`, then `A_∞ = ⋃ n, A n` also satisfies `CompletedProductLaw`. -/
theorem completedProductLaw_iSup {m₀ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] (hm₀ : m₀ ≤ mΩ)
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    {A : ℕ → Ω → Set J} (hA_mono : Monotone A)
    (hA_meas : ∀ n j, MeasurableSet {ω | j ∈ A n ω})
    {Y : ∀ j, Ω → β j} (hY : ∀ j, Measurable (Y j))
    (hprev : ∀ n, CompletedProductLaw P m₀ ν (A n) Y) :
    CompletedProductLaw P m₀ ν (fun ω ↦ ⋃ n, A n ω) Y := by
  intro E hE F C hC
  let μP : Measure (Ω × ∀ j, β j) := P.prod (Measure.infinitePi ν)
  let R : ℕ → Set (Ω × ∀ j, β j) := fun n ↦
    {p | p.1 ∈ E ∧ ∀ j ∈ F, completedArray (A n) Y p j ∈ C j}
  let R_inf : Set (Ω × ∀ j, β j) :=
    {p | p.1 ∈ E ∧ ∀ j ∈ F, completedArray (fun ω ↦ ⋃ n, A n ω) Y p j ∈ C j}
  have hR_meas : ∀ n, MeasurableSet (R n) := fun n ↦
    measurableSet_completedArray_rect (hm₀ E hE) hC (hA_meas n) hY
  have hR_inf_meas : MeasurableSet R_inf :=
    measurableSet_completedArray_rect (hm₀ E hE) hC (fun j ↦ by
      rw [show {ω | j ∈ ⋃ n, A n ω} = ⋃ n, {ω | j ∈ A n ω} by ext; simp]
      exact MeasurableSet.iUnion fun n ↦ hA_meas n j) hY
  have hlim : ∀ p : Ω × ∀ j, β j,
      Tendsto (fun n ↦ (R n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) atTop
        (nhds (R_inf.indicator (fun _ ↦ (1 : ℝ≥0∞)) p)) := fun p ↦ by
    have hev : ∀ᶠ n in atTop, ∀ j ∈ F, (j ∈ A n p.1 ↔ j ∈ ⋃ k, A k p.1) := by
      have hfin : ∀ j ∈ F, ∃ N_j : ℕ, ∀ n ≥ N_j, j ∈ A n p.1 ↔ j ∈ ⋃ k, A k p.1 := fun j _ ↦ by
        by_cases hj : j ∈ ⋃ k, A k p.1
        · rcases Set.mem_iUnion.mp hj with ⟨N, hN⟩
          exact ⟨N, fun n hn ↦ ⟨fun _ ↦ hj, fun _ ↦ hA_mono hn p.1 hN⟩⟩
        · exact ⟨0, fun n _ ↦ ⟨fun h ↦ (hj (Set.mem_iUnion.mpr ⟨n, h⟩)).elim, fun h ↦ (hj h).elim⟩⟩
      choose N hN using hfin
      refine eventually_atTop.mpr ⟨F.attach.sup (fun j ↦ N j.val j.property),
        fun n hn j hj ↦ hN j hj n
        (le_trans (Finset.le_sup (f :=
          fun j : F ↦ N j.val j.property) (Finset.mem_attach F ⟨j, hj⟩)) hn)⟩
    refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
    have hiff : p ∈ R n ↔ p ∈ R_inf := by
      refine and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ ?_
      by_cases hmem : j ∈ ⋃ k, A k p.1
      · rw [completedArray_of_mem (A := fun ω ↦ ⋃ k, A k ω) (Y := Y) (p := p) hmem,
          completedArray_of_mem (A := A n) (Y := Y) (p := p) ((hn j hj).mpr hmem)]
      · rw [completedArray_of_notMem (A := fun ω ↦ ⋃ k, A k ω) (Y := Y) (p := p) hmem,
          completedArray_of_notMem (A := A n) (Y := Y) (p := p) fun h ↦ hmem ((hn j hj).mp h)]
    by_cases hp : p ∈ R_inf <;> simp [hp, hiff]
  have hdom := tendsto_lintegral_of_dominated_convergence (μ := μP)
    (F := fun n ↦ (R n).indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (f := R_inf.indicator (fun _ ↦ (1 : ℝ≥0∞))) (bound := fun _ ↦ (1 : ℝ≥0∞))
    (fun n ↦ measurable_const.indicator (hR_meas n))
    (fun n ↦ Eventually.of_forall fun p ↦ by by_cases hp : p ∈ R n <;> simp [hp])
    (by simp [μP]) (Eventually.of_forall hlim)
  simp_rw [show ∀ n, ∫⁻ p, (R n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂μP = P E * ∏ j ∈ F, ν j (C j)
    from fun n ↦ by
      rw [show (fun p ↦ (R n).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) = (R n).indicator 1 from rfl,
        lintegral_indicator_one (hR_meas n)]
      exact hprev n E hE F C hC] at hdom
  rw [show (fun p ↦ R_inf.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) = R_inf.indicator 1 from rfl,
    lintegral_indicator_one hR_inf_meas] at hdom
  exact tendsto_nhds_unique hdom tendsto_const_nhds

private theorem final_piece_eq {Ω J : Type*} {β : J → Type*} [∀ j, MeasurableSpace (β j)]
    {ℱ_inf mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    {E : Set Ω} (hE_ℱ : MeasurableSet[ℱ_inf] E)
    {F : Finset J} {C : ∀ j, Set (β j)} (hC : ∀ j ∈ F, MeasurableSet (C j))
    {A_inf : Ω → Set J} {Y : ∀ j, Ω → β j}
    (hA_meas : ∀ j, MeasurableSet[ℱ_inf] {ω | j ∈ A_inf ω})
    (hY_assigned : ∀ (j : J) (U : Set (β j)), MeasurableSet U →
      MeasurableSet[ℱ_inf] {ω | j ∈ A_inf ω ∧ Y j ω ∈ U})
    (hunused : UnusedCoordProductLaw P Y ν ℱ_inf A_inf) {S : Finset J} (hS : S ⊆ F) :
    let piece := E ∩ {ω | ∀ j ∈ F, j ∈ A_inf ω ↔ j ∈ S}
    let R_inf : Set (Ω × ∀ j, β j) :=
      {p | p.1 ∈ E ∧ ∀ j ∈ F, completedArray A_inf Y p j ∈ C j}
    P ((E ∩ {ω | ∀ j ∈ F, Y j ω ∈ C j}) ∩ piece) =
      (P.prod (Measure.infinitePi ν)) (R_inf ∩ (piece ×ˢ Set.univ)) := by
  classical
  intro piece R_inf
  let E_S : Set Ω := piece ∩ {ω | ∀ j ∈ S, Y j ω ∈ C j}
  have hES_ℱ : MeasurableSet[ℱ_inf] E_S := by
    rw [show E_S = piece ∩ ⋂ j ∈ S, {ω | j ∈ A_inf ω ∧ Y j ω ∈ C j} by
      ext ω; simp only [E_S, piece, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, fun j hj ↦ ⟨(h2 j (hS hj)).mpr hj, h3 j hj⟩⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, fun j hj ↦ (h3 j hj).2⟩⟩]
    exact (hE_ℱ.inter (measurableSet_mem_iff_mem hA_meas F S)).inter
      (@Finset.measurableSet_biInter Ω J ℱ_inf _ S fun j hj ↦ hY_assigned j (C j) (hC j (hS hj)))
  have hdisj_ES : E_S ⊆ {ω | Disjoint ((F \ S : Finset J) : Set J) (A_inf ω)} := by
    intro ω hω; rw [mem_ofPred_eq, Set.disjoint_left]; intro j hjFS hjA
    exact (Finset.mem_sdiff.mp hjFS).2 ((hω.1.2 j (Finset.mem_sdiff.mp hjFS).1).mp hjA)
  have hL_set : (E ∩ {ω | ∀ j ∈ F, Y j ω ∈ C j}) ∩ piece =
      E_S ∩ {ω | Disjoint ((F \ S : Finset J) : Set J) (A_inf ω)} ∩
        {ω | ∀ j ∈ F \ S, Y j ω ∈ C j} := by
    ext ω; simp only [E_S, piece, mem_inter_iff, mem_ofPred_eq, Finset.mem_sdiff]
    refine ⟨fun ⟨⟨_, hYF⟩, ⟨hEω, hAω⟩⟩ ↦ ?_,
      fun ⟨⟨⟨⟨hEω, hAω⟩, hYS⟩, _⟩, hYFS⟩ ↦ ⟨⟨hEω, fun j hjF ↦ ?_⟩, hEω, hAω⟩⟩
    · have hESω : ω ∈ E_S := ⟨⟨hEω, hAω⟩, fun j hjS ↦ hYF j (hS hjS)⟩
      exact ⟨⟨hESω, hdisj_ES hESω⟩, fun j ⟨hjF, _⟩ ↦ hYF j hjF⟩
    · by_cases hjS : j ∈ S; exacts [hYS j hjS, hYFS j ⟨hjF, hjS⟩]
  have hR_set : R_inf ∩ (piece ×ˢ Set.univ) =
      {p : Ω × ∀ j, β j | p.1 ∈ E_S ∧ ∀ j ∈ F \ S, p.2 j ∈ C j} := by
    ext ⟨ω, φ⟩; simp only [R_inf, E_S, piece, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ,
      and_true, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨_, hF⟩, ⟨hEω, hAω⟩⟩
      refine ⟨⟨⟨hEω, hAω⟩, fun j hjS ↦ ?_⟩, fun j ⟨hjF, hjS⟩ ↦ ?_⟩
      · simpa [(hAω j (hS hjS)).mpr hjS] using hF j (hS hjS)
      · simpa [show j ∉ A_inf ω from fun h ↦ hjS ((hAω j hjF).mp h)] using hF j hjF
    · rintro ⟨⟨⟨hEω, hAω⟩, hYS⟩, hφ⟩
      refine ⟨⟨hEω, fun j hjF ↦ ?_⟩, hEω, hAω⟩
      by_cases hjS : j ∈ S
      · rw [completedArray_of_mem (p := (ω, φ)) ((hAω j hjF).mpr hjS)]; exact hYS j hjS
      · rw [completedArray_of_notMem (p := (ω, φ)) (fun h ↦ hjS ((hAω j hjF).mp h))]
        exact hφ j ⟨hjF, hjS⟩
  rw [hL_set, hR_set, hunused E_S hES_ℱ (F \ S) C (fun j hj ↦ hC j (Finset.sdiff_subset hj)),
    Set.inter_eq_left.mpr hdisj_ES,
    measure_prod_pi_finset ν (F \ S) (fun j hj ↦ hC j (Finset.sdiff_subset hj))]

/-- **Final filler replacement**: suppose the completed array at the final assigned set $A_\infty$
satisfies `CompletedProductLaw` relative to $m_0 \le \mathcal{F}_\infty$, every already-assigned
value $Y_j$ ($j \in A_\infty$) is $\mathcal{F}_\infty$-measurable, and the remaining unassigned
coordinates satisfy `UnusedCoordProductLaw P Y ν ℱ_∞ A_∞`. Then:
1. the pushforward law of the full array $Y : \Omega \to \prod_{j \in J} \beta_j$ is exactly
   `Measure.infinitePi ν`, and
2. $Y$ is independent of the initial $\sigma$-algebra $m_0$. -/
theorem map_and_indep_of_completedProductLaw_final {m₀ ℱ_inf mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (hm₀ : m₀ ≤ ℱ_inf) (hℱ_inf : ℱ_inf ≤ mΩ)
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    {A_inf : Ω → Set J} {Y : ∀ j, Ω → β j} (hY : ∀ j, Measurable (Y j))
    (hA_meas : ∀ j, MeasurableSet[ℱ_inf] {ω | j ∈ A_inf ω})
    (hY_assigned : ∀ (j : J) (U : Set (β j)), MeasurableSet U →
      MeasurableSet[ℱ_inf] {ω | j ∈ A_inf ω ∧ Y j ω ∈ U})
    (hcomp : CompletedProductLaw P m₀ ν A_inf Y)
    (hunused : UnusedCoordProductLaw P Y ν ℱ_inf A_inf) :
    P.map (fun ω j ↦ Y j ω) = Measure.infinitePi ν ∧
      Indep m₀ (MeasurableSpace.comap (fun ω j ↦ Y j ω) MeasurableSpace.pi) P := by
  classical
  refine pi_eq_of_measure_inter_rect (hm₀.trans hℱ_inf) ν hY fun E hE F C hC ↦ ?_
  have hE_ℱ : MeasurableSet[ℱ_inf] E := hm₀ E hE
  let piece : Finset J → Set Ω := fun S ↦ E ∩ {ω | ∀ j ∈ F, j ∈ A_inf ω ↔ j ∈ S}
  have hpiece_ℱ : ∀ S, MeasurableSet[ℱ_inf] (piece S) := fun S ↦
    hE_ℱ.inter (measurableSet_mem_iff_mem hA_meas F S)
  let μP : Measure (Ω × ∀ j, β j) := P.prod (Measure.infinitePi ν)
  let R_inf : Set (Ω × ∀ j, β j) := {p | p.1 ∈ E ∧ ∀ j ∈ F, completedArray A_inf Y p j ∈ C j}
  have hR_inf_meas : MeasurableSet R_inf :=
    measurableSet_completedArray_rect (hℱ_inf _ hE_ℱ) hC (fun j ↦ hℱ_inf _ (hA_meas j)) hY
  have hY_rect_meas : MeasurableSet (E ∩ {ω | ∀ j ∈ F, Y j ω ∈ C j}) :=
    (hℱ_inf _ hE_ℱ).inter (measurableSet_forall_mem hY hC)
  have hpair_piece := pairwiseDisjoint_powerset_piece E A_inf F
  have hpair_R : (F.powerset : Set (Finset J)).PairwiseDisjoint
      (fun S ↦ R_inf ∩ (piece S ×ˢ Set.univ)) := by
    intro S₁ hS₁ S₂ hS₂ hne; rw [Function.onFun, Set.disjoint_left]
    rintro ⟨ω, φ⟩ ⟨_, h1, _⟩ ⟨_, h2, _⟩
    exact Set.disjoint_left.mp (hpair_piece hS₁ hS₂ hne) h1 h2
  calc P (E ∩ {ω | ∀ j ∈ F, Y j ω ∈ C j})
      = ∑ S ∈ F.powerset, P ((E ∩ {ω | ∀ j ∈ F, Y j ω ∈ C j}) ∩ piece S) := by
        nth_rw 1 [show E ∩ {ω | ∀ j ∈ F, Y j ω ∈ C j} =
            ⋃ S ∈ F.powerset, (E ∩ {ω | ∀ j ∈ F, Y j ω ∈ C j}) ∩ piece S by
          ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_powerset, piece]
          exact ⟨fun ⟨hEω, hYω⟩ ↦ ⟨F.filter (fun j ↦ j ∈ A_inf ω), Finset.filter_subset _ _,
            ⟨hEω, hYω⟩, hEω, fun j hj ↦ by simp [hj]⟩, fun ⟨_, _, h, _⟩ ↦ h⟩]
        exact measure_biUnion_finset (hpair_piece.mono fun S ↦ inter_subset_right)
          fun S _ ↦ hY_rect_meas.inter (hℱ_inf _ (hpiece_ℱ S))
    _ = ∑ S ∈ F.powerset, μP (R_inf ∩ (piece S ×ˢ Set.univ)) :=
        Finset.sum_congr rfl fun S hS ↦
          final_piece_eq ν hE_ℱ hC hA_meas hY_assigned hunused (Finset.mem_powerset.mp hS)
    _ = μP R_inf := by
        nth_rw 2 [show R_inf = ⋃ S ∈ F.powerset, R_inf ∩ (piece S ×ˢ Set.univ) by
          ext ⟨ω, φ⟩; simp only [R_inf, mem_ofPred_eq, mem_iUnion, Finset.mem_powerset,
            mem_inter_iff, mem_prod, mem_univ, and_true, piece]
          exact ⟨fun ⟨hEω, hF⟩ ↦ ⟨F.filter (fun j ↦ j ∈ A_inf ω), Finset.filter_subset _ _,
            ⟨hEω, hF⟩, hEω, fun j hj ↦ by simp [hj]⟩, fun ⟨_, _, h, _⟩ ↦ h⟩]
        exact (measure_biUnion_finset hpair_R
          fun S _ ↦ hR_inf_meas.inter ((hℱ_inf _ (hpiece_ℱ S)).prod MeasurableSet.univ)).symm
    _ = P E * ∏ j ∈ F, ν j (C j) := hcomp E hE F C hC

private theorem completedProductLaw_nat_step_limit [Countable J] {m₀ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) (hℱ_le : ∀ n, ℱ n ≤ mΩ) (hℱ_mono : Monotone ℱ)
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    {A : ℕ → Ω → Set J} {B : ℕ → Ω → Finset J}
    (hA_step : ∀ n ω, A (n + 1) ω = A n ω ∪ (B n ω : Set J))
    {Y : ∀ j, Ω → β j} (hY : ∀ j, Measurable (Y j))
    (hA_meas : ∀ n j, MeasurableSet[ℱ n] {ω | j ∈ A n ω})
    (hY_assigned : ∀ n (j : J) (U : Set (β j)), MeasurableSet U →
      MeasurableSet[ℱ n] {ω | j ∈ A n ω ∧ Y j ω ∈ U})
    (hB_meas : ∀ n (d : Finset J), MeasurableSet[ℱ n] {ω | B n ω = d})
    (hB_disj : ∀ n ω, Disjoint (B n ω : Set J) (A n ω))
    (hB_law : ∀ n (d : Finset J) (E : Set Ω), MeasurableSet[ℱ n] E → E ⊆ {ω | B n ω = d} →
      ∀ (C : ∀ j, Set (β j)), (∀ j ∈ d, MeasurableSet (C j)) →
        P (E ∩ {ω | ∀ j ∈ d, Y j ω ∈ C j}) = P E * ∏ j ∈ d, ν j (C j))
    (h0 : CompletedProductLaw P m₀ ν (A 0) Y) :
    (∀ n, CompletedProductLaw P m₀ ν (A n) Y) ∧
      CompletedProductLaw P m₀ ν (fun ω ↦ ⋃ n, A n ω) Y := by
  have hall : ∀ n, CompletedProductLaw P m₀ ν (A n) Y := fun n ↦ by
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hstep := completedProductLaw_step (hm₀.trans (hℱ_mono (Nat.zero_le n))) (hℱ_le n) ν hY
        (hA_meas n) (hY_assigned n) (hB_meas n) (hB_disj n) (hB_law n) ih
      rwa [show (fun ω ↦ A n ω ∪ (B n ω : Set J)) = A (n + 1) from
        funext fun ω ↦ (hA_step n ω).symm] at hstep
  have hA_mono : Monotone A := monotone_nat_of_le_succ fun n ω ↦ by
    rw [hA_step n ω]; exact subset_union_left
  exact ⟨hall, completedProductLaw_iSup (hm₀.trans (hℱ_le 0)) ν hA_mono
    (fun n j ↦ hℱ_le n _ (hA_meas n j)) hY hall⟩

/-- **Single-level ($\mathbb{N}$-step) Adaptive Deferred Decisions for Output Completion**:
given a countable output label set $J$, prescribed laws $(\nu_j)_{j \in J}$, an initial
$\sigma$-algebra $m_0 \le \mathcal{F}_0$, and an $\mathbb{N}$-step adaptive assignment of
disjoint finite blocks $B_n$ of output labels with conditional product law
$\bigotimes_{j \in d} \nu_j$ given $\mathcal{F}_n$, if the remaining unassigned coordinates at
$A_\infty = \bigcup_n A_n$ satisfy `UnusedCoordProductLaw` relative to
$\mathcal{F}_\infty = \bigvee_n \mathcal{F}_n$, then the completed output array $Y$ has exact
product law $\bigotimes_{j \in J} \nu_j$ and is independent of $m_0$. -/
theorem adaptive_deferred_output_nat [Countable J] {m₀ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) (hℱ_le : ∀ n, ℱ n ≤ mΩ) (hℱ_mono : Monotone ℱ)
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    {A : ℕ → Ω → Set J} (hA0 : ∀ ω, A 0 ω = ∅)
    {B : ℕ → Ω → Finset J}
    (hA_step : ∀ n ω, A (n + 1) ω = A n ω ∪ (B n ω : Set J))
    {Y : ∀ j, Ω → β j} (hY : ∀ j, Measurable (Y j))
    (hA_meas : ∀ n j, MeasurableSet[ℱ n] {ω | j ∈ A n ω})
    (hY_assigned : ∀ n (j : J) (U : Set (β j)), MeasurableSet U →
      MeasurableSet[ℱ n] {ω | j ∈ A n ω ∧ Y j ω ∈ U})
    (hB_meas : ∀ n (d : Finset J), MeasurableSet[ℱ n] {ω | B n ω = d})
    (hB_disj : ∀ n ω, Disjoint (B n ω : Set J) (A n ω))
    (hB_law : ∀ n (d : Finset J) (E : Set Ω), MeasurableSet[ℱ n] E → E ⊆ {ω | B n ω = d} →
      ∀ (C : ∀ j, Set (β j)), (∀ j ∈ d, MeasurableSet (C j)) →
        P (E ∩ {ω | ∀ j ∈ d, Y j ω ∈ C j}) = P E * ∏ j ∈ d, ν j (C j))
    (hunused : UnusedCoordProductLaw P Y ν (⨆ n, ℱ n) (fun ω ↦ ⋃ n, A n ω)) :
    P.map (fun ω j ↦ Y j ω) = Measure.infinitePi ν ∧
      Indep m₀ (MeasurableSpace.comap (fun ω j ↦ Y j ω) MeasurableSpace.pi) P := by
  have h0 : CompletedProductLaw P m₀ ν (A 0) Y := by
    rw [show A 0 = fun _ ↦ ∅ from funext hA0]; exact completedProductLaw_empty ν Y
  have hlim := (completedProductLaw_nat_step_limit hm₀ hℱ_le hℱ_mono ν hA_step hY hA_meas
    hY_assigned hB_meas hB_disj hB_law h0).2
  have hA_inf : ∀ j, MeasurableSet[⨆ n, ℱ n] {ω | j ∈ ⋃ n, A n ω} := fun j ↦ by
    rw [show {ω | j ∈ ⋃ n, A n ω} = ⋃ n, {ω | j ∈ A n ω} by ext; simp]
    exact @MeasurableSet.iUnion Ω ℕ (⨆ n, ℱ n) _ _ fun n ↦ (le_iSup ℱ n) _ (hA_meas n j)
  have hY_inf : ∀ (j : J) (U : Set (β j)), MeasurableSet U →
      MeasurableSet[⨆ n, ℱ n] {ω | j ∈ ⋃ n, A n ω ∧ Y j ω ∈ U} := fun j U hU ↦ by
    rw [show {ω | j ∈ ⋃ n, A n ω ∧ Y j ω ∈ U} = ⋃ n, {ω | j ∈ A n ω ∧ Y j ω ∈ U} by ext; simp]
    exact @MeasurableSet.iUnion Ω ℕ (⨆ n, ℱ n) _ _ fun n ↦ (le_iSup ℱ n) _ (hY_assigned n j U hU)
  exact map_and_indep_of_completedProductLaw_final
    (hm₀.trans (le_iSup ℱ 0)) (iSup_le hℱ_le) ν hY hA_inf hY_inf hlim hunused

/-- **Two-level ($\mathbb{N} \times \mathbb{N}$ phases) Adaptive Deferred Decisions for Output
Completion**: for countably many phases $m \in \mathbb{N}$, each consisting of countably many
adaptive finite block assignments $B_{m, n}$ disjoint from $A_{m, n}$ with conditional product
law $\bigotimes_{j \in d} \nu_j$ given $\mathcal{F}_{m, n}$, if the final unassigned coordinates
at $A_\infty = \bigcup_m \bigcup_n A_{m, n}$ satisfy `UnusedCoordProductLaw` relative to
$\mathcal{F}_\infty = \bigvee_m \bigvee_n \mathcal{F}_{m, n}$, then the completed output array
$Y$ has exact product law $\bigotimes_{j \in J} \nu_j$ and is independent of $m_0$. -/
theorem adaptive_deferred_output_phases [Countable J] {m₀ mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hm₀ : m₀ ≤ ℱ 0 0) (hℱ_le : ∀ m n, ℱ m n ≤ mΩ) (hℱ_mono : ∀ m, Monotone (ℱ m))
    (hℱ_phase : ∀ m, ℱ (m + 1) 0 = ⨆ n, ℱ m n)
    (ν : ∀ j, Measure (β j)) [∀ j, IsProbabilityMeasure (ν j)]
    {A : ℕ → ℕ → Ω → Set J} (hA0 : ∀ ω, A 0 0 ω = ∅)
    {B : ℕ → ℕ → Ω → Finset J}
    (hA_step : ∀ m n ω, A m (n + 1) ω = A m n ω ∪ (B m n ω : Set J))
    (hA_phase : ∀ m ω, A (m + 1) 0 ω = ⋃ n, A m n ω)
    {Y : ∀ j, Ω → β j} (hY : ∀ j, Measurable (Y j))
    (hA_meas : ∀ m n j, MeasurableSet[ℱ m n] {ω | j ∈ A m n ω})
    (hY_assigned : ∀ m n (j : J) (U : Set (β j)), MeasurableSet U →
      MeasurableSet[ℱ m n] {ω | j ∈ A m n ω ∧ Y j ω ∈ U})
    (hB_meas : ∀ m n (d : Finset J), MeasurableSet[ℱ m n] {ω | B m n ω = d})
    (hB_disj : ∀ m n ω, Disjoint (B m n ω : Set J) (A m n ω))
    (hB_law : ∀ m n (d : Finset J) (E : Set Ω), MeasurableSet[ℱ m n] E → E ⊆ {ω | B m n ω = d} →
      ∀ (C : ∀ j, Set (β j)), (∀ j ∈ d, MeasurableSet (C j)) →
        P (E ∩ {ω | ∀ j ∈ d, Y j ω ∈ C j}) = P E * ∏ j ∈ d, ν j (C j))
    (hunused : UnusedCoordProductLaw P Y ν (⨆ m, ⨆ n, ℱ m n) (fun ω ↦ ⋃ m, ⋃ n, A m n ω)) :
    P.map (fun ω j ↦ Y j ω) = Measure.infinitePi ν ∧
      Indep m₀ (MeasurableSpace.comap (fun ω j ↦ Y j ω) MeasurableSpace.pi) P := by
  have hm₀_phase : ∀ m, m₀ ≤ ℱ m 0 := fun m ↦ by
    induction m with
    | zero => exact hm₀
    | succ m ih => rw [hℱ_phase m]; exact ih.trans (le_iSup (ℱ m) 0)
  have hphase_comp : ∀ m, CompletedProductLaw P m₀ ν (fun ω ↦ ⋃ n, A m n ω) Y := fun m ↦ by
    induction m with
    | zero =>
      have h0 : CompletedProductLaw P m₀ ν (A 0 0) Y := by
        rw [show A 0 0 = fun _ ↦ ∅ from funext hA0]; exact completedProductLaw_empty ν Y
      exact (completedProductLaw_nat_step_limit (hm₀_phase 0) (hℱ_le 0) (hℱ_mono 0) ν
        (hA_step 0) hY (hA_meas 0) (hY_assigned 0) (hB_meas 0) (hB_disj 0) (hB_law 0) h0).2
    | succ m ih =>
      have h0 : CompletedProductLaw P m₀ ν (A (m + 1) 0) Y := by
        rw [show A (m + 1) 0 = fun ω ↦ ⋃ k, A m k ω from funext (hA_phase m)]; exact ih
      exact (completedProductLaw_nat_step_limit (hm₀_phase (m + 1)) (hℱ_le (m + 1))
        (hℱ_mono (m + 1)) ν (hA_step (m + 1)) hY (hA_meas (m + 1)) (hY_assigned (m + 1))
        (hB_meas (m + 1)) (hB_disj (m + 1)) (hB_law (m + 1)) h0).2
  let S : ℕ → Ω → Set J := fun m ω ↦ ⋃ n, A m n ω
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun m ω ↦
    (hA_phase m ω).symm.subset.trans (subset_iUnion (fun n ↦ A (m + 1) n ω) 0)
  have hS_meas : ∀ m j, MeasurableSet {ω | j ∈ S m ω} := fun m j ↦ by
    rw [show {ω | j ∈ S m ω} = ⋃ n, {ω | j ∈ A m n ω} by ext; simp [S]]
    exact MeasurableSet.iUnion fun n ↦ hℱ_le m n _ (hA_meas m n j)
  have hgrand := completedProductLaw_iSup (hm₀.trans (hℱ_le 0 0)) ν hS_mono hS_meas hY hphase_comp
  have hle_sup : ∀ m n, ℱ m n ≤ ⨆ m, ⨆ n, ℱ m n := fun m n ↦
    (le_iSup (ℱ m) n).trans (le_iSup (fun m ↦ ⨆ n, ℱ m n) m)
  have hiUnion_meas : ∀ (T : ℕ → ℕ → Set Ω), (∀ m n, MeasurableSet[ℱ m n] (T m n)) →
      MeasurableSet[⨆ m, ⨆ n, ℱ m n] (⋃ m, ⋃ n, T m n) := fun T hT ↦
    @MeasurableSet.iUnion Ω ℕ (⨆ m, ⨆ n, ℱ m n) _ _ fun m ↦
      @MeasurableSet.iUnion Ω ℕ (⨆ m, ⨆ n, ℱ m n) _ _ fun n ↦ hle_sup m n _ (hT m n)
  have hA_inf : ∀ j, MeasurableSet[⨆ m, ⨆ n, ℱ m n] {ω | j ∈ ⋃ m, ⋃ n, A m n ω} := fun j ↦ by
    rw [show {ω | j ∈ ⋃ m, ⋃ n, A m n ω} = ⋃ m, ⋃ n, {ω | j ∈ A m n ω} by ext; simp]
    exact hiUnion_meas _ fun m n ↦ hA_meas m n j
  have hY_inf : ∀ (j : J) (U : Set (β j)), MeasurableSet U →
      MeasurableSet[⨆ m, ⨆ n, ℱ m n] {ω | j ∈ ⋃ m, ⋃ n, A m n ω ∧ Y j ω ∈ U} := fun j U hU ↦ by
    rw [show {ω | j ∈ ⋃ m, ⋃ n, A m n ω ∧ Y j ω ∈ U} =
      ⋃ m, ⋃ n, {ω | j ∈ A m n ω ∧ Y j ω ∈ U} by ext; simp]
    exact hiUnion_meas _ fun m n ↦ hY_assigned m n j U hU
  exact map_and_indep_of_completedProductLaw_final
    (hm₀.trans (hle_sup 0 0)) (iSup_le fun m ↦ iSup_le (hℱ_le m)) ν hY hA_inf hY_inf hgrand hunused

end OutputCompletion

/-! ### Part 3: Nontrivial Positive and Negative Sharpness Witnesses -/

section Witnesses

private lemma witness_g_measurable :
    Measurable (fun ω : ℕ → Bool ↦ (ω 0, if ω 0 then ω 1 else ω 2)) :=
  (measurable_pi_apply 0).prodMk
    (Measurable.ite (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) 0 (measurableSet_singleton true))
      (measurable_pi_apply 1) (measurable_pi_apply 2))

private lemma witness_blockSigma_le (Z : ℕ → (ℕ → Bool) → Bool) (hZ : ∀ n, Measurable (Z n)) :
    TauCeti.Probability.blockSigma Z ({0} : Finset ℕ) ≤ MeasurableSpace.pi :=
  TauCeti.Probability.blockSigma_le ({0} : Finset ℕ) fun n _ ↦ hZ n

/-- **Positive non-vacuity witness**: on `Ω = ℕ → Bool` under the fair coin product measure
$\bigotimes_{n \in \mathbb{N}} \mathrm{Ber}(1/2)$, a genuinely adaptive two-step exploration
reveals coordinate $0$ at step $0$ and then adaptively chooses coordinate $1$ if $\omega(0)$ is
`true` or coordinate $2$ if $\omega(0)$ is `false` at step $1$. After step $1$,
`UnusedCoordProductLaw` holds and the uninspected coordinates retain their exact product law. -/
theorem exists_nontrivial_adaptive_deferred_witness :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P)
      (μ : ℕ → Measure Bool) (_ : ∀ n, IsProbabilityMeasure (μ n))
      (ℱ : MeasurableSpace (ℕ → Bool)) (R : (ℕ → Bool) → Set ℕ),
      (∃ ω₁ ω₂, R ω₁ ≠ R ω₂) ∧
      UnusedCoordProductLaw P (fun n ω ↦ ω n) μ ℱ R := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : ℕ → Measure Bool := fun _ ↦ bernoulliMeasure true false half
  let P : Measure (ℕ → Bool) := Measure.infinitePi μ
  let Z : ℕ → (ℕ → Bool) → Bool := fun n ω ↦ ω n
  have hZ : ∀ n, Measurable (Z n) := fun n ↦ measurable_pi_apply n
  have h0 : UnusedCoordProductLaw P Z μ ⊥ (fun _ ↦ ∅) :=
    unusedCoordProductLaw_initial hZ (TauCeti.Probability.iIndepFun_eval_infinitePi μ)
      (Measure.infinitePi_map_eval μ) (indep_bot_left _)
  let ℱ₁ := TauCeti.Probability.blockSigma Z ({0} : Finset ℕ)
  have hℱ₁_le : ℱ₁ ≤ MeasurableSpace.pi := witness_blockSigma_le Z hZ
  have h1 : UnusedCoordProductLaw P Z μ ℱ₁ (fun _ ↦ ({0} : Set ℕ)) := by
    have hstep := @unusedCoordProductLaw_step (ℕ → Bool) ℕ (fun _ ↦ Bool) _ _
      (⊥ : MeasurableSpace (ℕ → Bool)) ℱ₁ MeasurableSpace.pi P _ Z hZ μ bot_le hℱ₁_le
      (fun _ ↦ ∅) (fun F ↦ by
        rw [show {ω : ℕ → Bool | Disjoint (F : Set ℕ) ∅} = Set.univ from by ext; simp]
        exact @MeasurableSet.univ (ℕ → Bool) ⊥)
      h0 (fun _ ↦ ({0} : Finset ℕ)) (fun d ↦ by
        by_cases hd : ({0} : Finset ℕ) = d
        · subst hd; convert @MeasurableSet.univ (ℕ → Bool) ⊥ using 1; ext; simp
        · convert @MeasurableSet.empty (ℕ → Bool) ⊥ using 1; ext; simp [hd])
      (fun _ ↦ by simp) (fun d A' hA' ↦ by
        by_cases hd : ({0} : Finset ℕ) = d
        · subst hd; exact ⟨A', le_sup_right (a := ⊥) (b := ℱ₁) _ hA', rfl⟩
        · exact ⟨∅, @MeasurableSet.empty (ℕ → Bool)
            (⊥ ⊔ TauCeti.Probability.blockSigma Z (d : Set ℕ)), by ext; simp [hd]⟩)
    simpa [Set.empty_union] using hstep
  let D₁ : (ℕ → Bool) → Finset ℕ := fun ω ↦ if ω 0 then {1} else {2}
  let g : (ℕ → Bool) → Bool × Bool := fun ω ↦ (ω 0, if ω 0 then ω 1 else ω 2)
  have h2 : UnusedCoordProductLaw P Z μ (MeasurableSpace.comap g ⊤)
      (fun ω ↦ ({0} : Set ℕ) ∪ (D₁ ω : Set ℕ)) := by
    refine unusedCoordProductLaw_step hZ hℱ₁_le
      (MeasurableSpace.comap_le_iff_le_map.mpr fun s _ ↦
        witness_g_measurable (MeasurableSet.of_discrete (s := s)))
      (fun F ↦ by
        by_cases h0F : (0 : ℕ) ∈ F
        · convert @MeasurableSet.empty (ℕ → Bool) ℱ₁ using 1; ext; simp [h0F]
        · convert @MeasurableSet.univ (ℕ → Bool) ℱ₁ using 1; ext; simp [h0F])
      h1 (fun d ↦ ((measurable_of_countable fun b : Bool ↦
          if b then ({1} : Finset ℕ) else {2}).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (by simp) : Measurable[ℱ₁] (Z 0)))
        (measurableSet_singleton d))
      (fun ω ↦ by cases h : ω 0 <;> simp [D₁, h]) ?_
    rintro d _ ⟨U, _, rfl⟩
    have hbr : ∀ (b : Bool) (k : ℕ), d = {k} →
        (∀ ω, ω 0 = b → D₁ ω = {k} ∧ (if ω 0 then ω 1 else ω 2) = ω k) →
        (∀ ω, ω 0 ≠ b → D₁ ω ≠ {k}) →
        ∃ A'', MeasurableSet[ℱ₁ ⊔ TauCeti.Probability.blockSigma Z (d : Set ℕ)] A'' ∧
          g ⁻¹' U ∩ {ω | D₁ ω = d} = A'' ∩ {ω | D₁ ω = d} := fun b k hdk hmem hnot ↦ by
      refine ⟨Z 0 ⁻¹' {b} ∩ Z k ⁻¹' {c | (b, c) ∈ U},
        (le_sup_left (a := ℱ₁) (b := TauCeti.Probability.blockSigma Z (d : Set ℕ)) _
          (TauCeti.Probability.measurable_blockSigma_of_mem (by simp) trivial)).inter
        (le_sup_right (a := ℱ₁) (b := TauCeti.Probability.blockSigma Z (d : Set ℕ)) _
          (TauCeti.Probability.measurable_blockSigma_of_mem (by simp [hdk]) trivial)), ?_⟩
      ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      by_cases h0ω : ω 0 = b
      · obtain ⟨hDk, hif⟩ := hmem ω h0ω
        dsimp only [g, Z]; rw [hif, h0ω, hdk, hDk]; simp
      · simp [hdk, hnot ω h0ω]
    by_cases hd1 : d = {1}
    · exact hbr true 1 hd1 (fun ω h ↦ by simp [D₁, h]) (fun ω h ↦ by simp_all [D₁])
    · by_cases hd2 : d = {2}
      · exact hbr false 2 hd2 (fun ω h ↦ by simp [D₁, h]) (fun ω h ↦ by simp_all [D₁])
      · refine ⟨∅, @MeasurableSet.empty (ℕ → Bool)
            (ℱ₁ ⊔ TauCeti.Probability.blockSigma Z (d : Set ℕ)), ?_⟩
        ext ω; simp only [mem_inter_iff, mem_empty_iff_false, false_and, iff_false, not_and,
          mem_ofPred_eq, D₁]
        intro _ hD; cases h0ω : ω 0 <;> simp_all
  refine ⟨P, inferInstance, μ, inferInstance, MeasurableSpace.comap g ⊤,
    (fun ω ↦ ({0} : Set ℕ) ∪ (D₁ ω : Set ℕ)), ⟨fun _ ↦ true, fun _ ↦ false, fun heq ↦ ?_⟩, h2⟩
  have h1mem' := (Set.ext_iff.mp heq 1).mp
    (by simp [D₁] : (1 : ℕ) ∈ ({0} : Set ℕ) ∪ (D₁ (fun _ ↦ true) : Set ℕ))
  simp [D₁] at h1mem'

/-- **Negative sharpness witness (peeking breaks the product law)**:
on `Ω = Fin 2 → Bool` with fair independent bits `P = Ber(1/2) ⊗ Ber(1/2)`, if an exploration
peeks at coordinate `0` before deciding whether to mark `0` as revealed (setting `R ω = ∅` when
`ω 0 = true` and `R ω = {0}` when `ω 0 = false`, with `ℱ = ⊤`), then `UnusedCoordProductLaw`
fails at `F = {0}` and `A = Set.univ`. -/
theorem exists_nonadaptive_peeking_counterexample :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (μ : Fin 2 → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (μ i))
      (ℱ : MeasurableSpace (Fin 2 → Bool)) (R : (Fin 2 → Bool) → Set (Fin 2)),
      ¬ UnusedCoordProductLaw P (fun i ω ↦ ω i) μ ℱ R := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Fin 2 → Measure Bool := fun _ ↦ bernoulliMeasure true false half
  let P : Measure (Fin 2 → Bool) := Measure.infinitePi μ
  let R : (Fin 2 → Bool) → Set (Fin 2) := fun ω ↦ if ω 0 then ∅ else {0}
  refine ⟨P, inferInstance, μ, inferInstance, ⊤, R, fun hU ↦ ?_⟩
  have heq := hU Set.univ MeasurableSet.univ ({0} : Finset (Fin 2))
    (fun _ ↦ ({true} : Set Bool)) (fun _ _ ↦ measurableSet_singleton true)
  rw [show {ω : Fin 2 → Bool | Disjoint (({0} : Finset (Fin 2)) : Set (Fin 2)) (R ω)} =
        {ω : Fin 2 → Bool | ω 0 = true} by ext ω; cases h0 : ω 0 <;> simp [R, h0],
      show {ω : Fin 2 → Bool | ∀ i ∈ ({0} : Finset (Fin 2)), ω i ∈ ({true} : Set Bool)} =
        {ω : Fin 2 → Bool | ω 0 = true} by ext ω; simp,
      Set.univ_inter, Set.inter_self, Finset.prod_singleton] at heq
  have hhalf : (unitInterval.toNNReal half : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    have hcoe : (unitInterval.toNNReal half : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; simp [half]
    rw [hcoe]; norm_num [ENNReal.coe_div]
  have hμ0 : μ 0 {true} = (1 / 2 : ℝ≥0∞) := by
    simp [μ, hhalf]
  have hP0 : P {ω : Fin 2 → Bool | ω 0 = true} = (1 / 2 : ℝ≥0∞) := by
    rw [show {ω : Fin 2 → Bool | ω 0 = true} = (fun ω : Fin 2 → Bool ↦ ω 0) ⁻¹' {true} from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
      Measure.infinitePi_map_eval]
    exact hμ0
  rw [hP0, hμ0] at heq
  exact (by intro h; have := congrArg ENNReal.toReal h; norm_num at this :
    (1 / 2 : ℝ≥0∞) ≠ (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) heq

end Witnesses

end ProbabilityTheory
