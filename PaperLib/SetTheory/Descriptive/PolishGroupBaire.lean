module

public import PaperLib.ModelTheory.Infinitary.VaughtTransform
public import PaperLib.SetTheory.Descriptive.SuslinBaire
public import PaperLib.Topology.Baire.TransfiniteBorel

import PaperLib.SetTheory.Descriptive.UniversalProjective
import PaperLib.Topology.Baire.Pettis
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.CantorSet
import TauCeti.SetTheory.Descriptive.PerfectSet

/-!
# Transfinite Boldface Borel Hierarchy, Universal Sets, and Polish Group Baire Continuity

This module packages the transfinite boldface Borel hierarchy
$(\mathbf{\Sigma}^0_\xi, \mathbf{\Pi}^0_\xi, \mathbf{\Delta}^0_\xi)_{1 \le \xi < \omega_1}$ in
`Descriptive`, constructs universal $\mathbf{\Sigma}^0_\xi$ sets in
$(\mathbb{N} \to \mathrm{Bool}) \times X$ for every countable ordinal $1 \le \xi < \omega_1$,
proves strictness of the transfinite Borel hierarchy on every uncountable Polish space, and
provides Nikodym's Suslin Baire-property preservation together with Pettis's theorem and automatic
continuity of Baire-measurable homomorphisms on Polish groups.

## Main declarations

- `Descriptive.IsBorelSigma`, `Descriptive.IsBorelPi`, `Descriptive.IsBorelDelta`: transfinite
  boldface Borel pointclasses for countable ordinals $1 \le \xi < \omega_1$.
- `Descriptive.measurableSet_iff_exists_lt_omega_one_isBorelSigma`: Borel $\sigma$-algebra
  exhaustion by $\bigcup_{1 \le \xi < \omega_1} \mathbf{\Sigma}^0_\xi(X)$.
- `Descriptive.universalBorelSigma`, `Descriptive.isBorelSigma_universalBorelSigma`,
  `Descriptive.exists_section_universalBorelSigma_eq`: Cantor-indexed universal
  $\mathbf{\Sigma}^0_\xi$ sets for second-countable spaces.
- `Descriptive.exists_isBorelPi_not_isBorelSigma_of_polish`,
  `Descriptive.exists_isBorelSigma_not_isBorelPi_of_polish`,
  `Descriptive.exists_isBorelDelta_succ_not_isBorelDelta_of_polish`: strictness of the transfinite
  Borel hierarchy on uncountable Polish spaces.
- `Descriptive.pettis_one_mem_interior_inv_mul_self`,
  `Descriptive.continuous_of_baireMeasurable_monoidHom`,
  `Descriptive.continuous_of_baireMeasurable_addMonoidHom`: Pettis's theorem and automatic
  continuity on Polish groups.
-/

public section

open Filter Set TopologicalSpace
open scoped Cardinal Ordinal Pointwise Topology

namespace Descriptive

/-! ### 1. Transfinite boldface Borel hierarchy -/

section TransfiniteBorel

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The transfinite boldface Borel pointclass $\mathbf{\Sigma}^0_\xi(X)$ for $1 \le \xi < \omega_1$,
defined recursively from open sets via complements from strictly lower levels and countable
unions. -/
@[expose] def IsBorelSigma (ξ : Ordinal.{0}) (A : Set X) : Prop :=
  TopologicalSpace.IsBorelSigma ξ A

/-- The dual transfinite boldface Borel pointclass $\mathbf{\Pi}^0_\xi(X)$, consisting of sets
whose complements belong to $\mathbf{\Sigma}^0_\xi(X)$. -/
@[expose] def IsBorelPi (ξ : Ordinal.{0}) (A : Set X) : Prop :=
  TopologicalSpace.IsBorelPi ξ A

/-- The ambiguous transfinite boldface Borel pointclass
$\mathbf{\Delta}^0_\xi(X) = \mathbf{\Sigma}^0_\xi(X) \cap \mathbf{\Pi}^0_\xi(X)$. -/
@[expose] def IsBorelDelta (ξ : Ordinal.{0}) (A : Set X) : Prop :=
  TopologicalSpace.IsBorelDelta ξ A

lemma isBorelSigma_def (ξ : Ordinal.{0}) (A : Set X) :
    IsBorelSigma ξ A = TopologicalSpace.IsBorelSigma ξ A := rfl

@[simp, grind =]
lemma isBorelSigma_iff {ξ : Ordinal.{0}} {A : Set X} :
    IsBorelSigma ξ A ↔ TopologicalSpace.IsBorelSigma ξ A := Iff.rfl

lemma isBorelPi_def (ξ : Ordinal.{0}) (A : Set X) :
    IsBorelPi ξ A = TopologicalSpace.IsBorelPi ξ A := rfl

@[simp, grind =]
lemma isBorelPi_iff {ξ : Ordinal.{0}} {A : Set X} :
    IsBorelPi ξ A ↔ TopologicalSpace.IsBorelPi ξ A := Iff.rfl

lemma isBorelDelta_def (ξ : Ordinal.{0}) (A : Set X) :
    IsBorelDelta ξ A = TopologicalSpace.IsBorelDelta ξ A := rfl

@[simp, grind =]
lemma isBorelDelta_iff {ξ : Ordinal.{0}} {A : Set X} :
    IsBorelDelta ξ A ↔ TopologicalSpace.IsBorelDelta ξ A := Iff.rfl

lemma isBorelPi_iff_isBorelSigma_compl {ξ : Ordinal.{0}} {A : Set X} :
    IsBorelPi ξ A ↔ IsBorelSigma ξ Aᶜ := Iff.rfl

lemma isBorelDelta_iff_isBorelSigma_and_isBorelPi {ξ : Ordinal.{0}} {A : Set X} :
    IsBorelDelta ξ A ↔ IsBorelSigma ξ A ∧ IsBorelPi ξ A := Iff.rfl

lemma isBorelSigma_one_iff {A : Set X} : IsBorelSigma 1 A ↔ IsOpen A :=
  TopologicalSpace.isBorelSigma_one_iff

lemma isBorelPi_one_iff {A : Set X} : IsBorelPi 1 A ↔ IsClosed A :=
  TopologicalSpace.isBorelPi_one_iff

lemma isBorelDelta_one_iff {A : Set X} : IsBorelDelta 1 A ↔ IsClopen A :=
  TopologicalSpace.isBorelDelta_one_iff

lemma IsBorelSigma.one_le {ξ : Ordinal.{0}} {A : Set X} (hA : IsBorelSigma ξ A) : 1 ≤ ξ :=
  TopologicalSpace.IsBorelSigma.one_le hA

lemma IsBorelPi.one_le {ξ : Ordinal.{0}} {A : Set X} (hA : IsBorelPi ξ A) : 1 ≤ ξ :=
  TopologicalSpace.IsBorelPi.one_le hA

lemma IsBorelDelta.one_le {ξ : Ordinal.{0}} {A : Set X} (hA : IsBorelDelta ξ A) : 1 ≤ ξ :=
  TopologicalSpace.IsBorelDelta.one_le hA

theorem IsBorelSigma.mono {η ξ : Ordinal.{0}} (hηξ : η ≤ ξ) {A : Set X}
    (hA : IsBorelSigma η A) : IsBorelSigma ξ A :=
  TopologicalSpace.IsBorelSigma.mono hηξ hA

theorem IsBorelPi.mono {η ξ : Ordinal.{0}} (hηξ : η ≤ ξ) {A : Set X}
    (hA : IsBorelPi η A) : IsBorelPi ξ A :=
  TopologicalSpace.IsBorelPi.mono hηξ hA

theorem IsBorelDelta.mono {η ξ : Ordinal.{0}} (hηξ : η ≤ ξ) {A : Set X}
    (hA : IsBorelDelta η A) : IsBorelDelta ξ A :=
  TopologicalSpace.IsBorelDelta.mono hηξ hA

theorem IsBorelSigma.isBorelDelta_of_lt {η ξ : Ordinal.{0}} (hη : 1 ≤ η) (hηξ : η < ξ)
    {A : Set X} (hA : IsBorelSigma η A) : IsBorelDelta ξ A :=
  TopologicalSpace.IsBorelSigma.isBorelDelta_of_lt hη hηξ hA

theorem IsBorelPi.isBorelDelta_of_lt {η ξ : Ordinal.{0}} (hη : 1 ≤ η) (hηξ : η < ξ)
    {A : Set X} (hA : IsBorelPi η A) : IsBorelDelta ξ A :=
  TopologicalSpace.IsBorelPi.isBorelDelta_of_lt hη hηξ hA

theorem IsBorelSigma.iUnion {ξ : Ordinal.{0}} {A : ℕ → Set X}
    (hA : ∀ n, IsBorelSigma ξ (A n)) : IsBorelSigma ξ (⋃ n, A n) :=
  TopologicalSpace.IsBorelSigma.iUnion hA

theorem IsBorelSigma.union {ξ : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelSigma ξ A) (hB : IsBorelSigma ξ B) : IsBorelSigma ξ (A ∪ B) :=
  TopologicalSpace.IsBorelSigma.union hA hB

theorem IsBorelPi.iInter {ξ : Ordinal.{0}} {A : ℕ → Set X}
    (hA : ∀ n, IsBorelPi ξ (A n)) : IsBorelPi ξ (⋂ n, A n) :=
  TopologicalSpace.IsBorelPi.iInter hA

theorem IsBorelPi.inter {ξ : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelPi ξ A) (hB : IsBorelPi ξ B) : IsBorelPi ξ (A ∩ B) :=
  TopologicalSpace.IsBorelPi.inter hA hB

theorem IsBorelSigma.inter [PseudoMetrizableSpace X] {ξ : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelSigma ξ A) (hB : IsBorelSigma ξ B) : IsBorelSigma ξ (A ∩ B) :=
  TopologicalSpace.IsBorelSigma.inter hA hB

theorem IsBorelPi.union [PseudoMetrizableSpace X] {ξ : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelPi ξ A) (hB : IsBorelPi ξ B) : IsBorelPi ξ (A ∪ B) :=
  TopologicalSpace.IsBorelPi.union hA hB

theorem IsBorelSigma.preimage {ξ : Ordinal.{0}} {A : Set Y} (hA : IsBorelSigma ξ A)
    {f : X → Y} (hf : Continuous f) : IsBorelSigma ξ (f ⁻¹' A) :=
  TopologicalSpace.IsBorelSigma.preimage hA hf

theorem IsBorelPi.preimage {ξ : Ordinal.{0}} {A : Set Y} (hA : IsBorelPi ξ A)
    {f : X → Y} (hf : Continuous f) : IsBorelPi ξ (f ⁻¹' A) :=
  TopologicalSpace.IsBorelPi.preimage hA hf

theorem IsBorelDelta.preimage {ξ : Ordinal.{0}} {A : Set Y} (hA : IsBorelDelta ξ A)
    {f : X → Y} (hf : Continuous f) : IsBorelDelta ξ (f ⁻¹' A) :=
  TopologicalSpace.IsBorelDelta.preimage hA hf

theorem IsBorelSigma.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X]
    {ξ : Ordinal.{0}} {A : Set X} (hA : IsBorelSigma ξ A) : MeasurableSet A :=
  TopologicalSpace.IsBorelSigma.measurableSet hA

theorem IsBorelPi.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X]
    {ξ : Ordinal.{0}} {A : Set X} (hA : IsBorelPi ξ A) : MeasurableSet A :=
  TopologicalSpace.IsBorelPi.measurableSet hA

theorem IsBorelDelta.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X]
    {ξ : Ordinal.{0}} {A : Set X} (hA : IsBorelDelta ξ A) : MeasurableSet A :=
  TopologicalSpace.IsBorelDelta.measurableSet hA

/-- **Borel exhaustion**: in a `BorelSpace X`, the Borel measurable sets are precisely the sets in
$\bigcup_{1 \le \xi < \omega_1} \mathbf{\Sigma}^0_\xi(X)$. -/
theorem measurableSet_iff_exists_lt_omega_one_isBorelSigma [MeasurableSpace X] [BorelSpace X]
    {A : Set X} :
    MeasurableSet A ↔ ∃ ξ < Ordinal.omega 1, 1 ≤ ξ ∧ IsBorelSigma ξ A := by
  rw [TopologicalSpace.measurableSet_iff_exists_lt_omega_one_isBorelSigma]
  exact ⟨fun ⟨ξ, h1, hω, h⟩ ↦ ⟨ξ, hω, h1, h⟩, fun ⟨ξ, hω, h1, h⟩ ↦ ⟨ξ, h1, hω, h⟩⟩

/-- **Dual Borel exhaustion**: in a `BorelSpace X`, the Borel measurable sets are precisely the
sets in $\bigcup_{1 \le \xi < \omega_1} \mathbf{\Pi}^0_\xi(X)$. -/
theorem measurableSet_iff_exists_lt_omega_one_isBorelPi [MeasurableSpace X] [BorelSpace X]
    {A : Set X} :
    MeasurableSet A ↔ ∃ ξ < Ordinal.omega 1, 1 ≤ ξ ∧ IsBorelPi ξ A := by
  rw [TopologicalSpace.measurableSet_iff_exists_lt_omega_one_isBorelPi]
  exact ⟨fun ⟨ξ, h1, hω, h⟩ ↦ ⟨ξ, hω, h1, h⟩, fun ⟨ξ, hω, h1, h⟩ ↦ ⟨ξ, h1, hω, h⟩⟩

end TransfiniteBorel

/-! ### 2. Universal $\mathbf{\Sigma}^0_\xi$ sets and strict hierarchy on Polish spaces -/

section UniversalBorel

private noncomputable def borelLevelEnum (ξ : Ordinal.{0}) : ℕ → Ordinal.{0} := by
  classical
  exact if h : 1 < ξ ∧ ξ < Ordinal.omega 1 then
    have hne : Nonempty {η : Ordinal.{0} | 1 ≤ η ∧ η < ξ} := ⟨⟨1, le_rfl, h.1⟩⟩
    have hc : Countable {η : Ordinal.{0} | 1 ≤ η ∧ η < ξ} :=
      ((Cardinal.countable_Iio_of_lt_omega_one h.2).mono
        fun (_ : Ordinal.{0}) ↦ And.right).to_subtype
    fun k ↦ (exists_surjective_nat {η : Ordinal.{0} | 1 ≤ η ∧ η < ξ}).choose (Nat.unpair k).1
  else
    fun _ ↦ 1

private lemma borelLevelEnum_mem {ξ : Ordinal.{0}} (h1 : 1 < ξ) (hω : ξ < Ordinal.omega 1)
    (k : ℕ) :
    1 ≤ borelLevelEnum ξ k ∧ borelLevelEnum ξ k < ξ := by
  classical
  have : Nonempty {η : Ordinal.{0} | 1 ≤ η ∧ η < ξ} := ⟨⟨1, le_rfl, h1⟩⟩
  have : Countable {η : Ordinal.{0} | 1 ≤ η ∧ η < ξ} :=
    ((Cardinal.countable_Iio_of_lt_omega_one hω).mono
      fun (_ : Ordinal.{0}) ↦ And.right).to_subtype
  simp only [borelLevelEnum, h1, hω, and_self, ↓reduceDIte]
  exact ((exists_surjective_nat {η : Ordinal.{0} | 1 ≤ η ∧ η < ξ}).choose (Nat.unpair k).1).property

private lemma borelLevelEnum_surj_pair {ξ : Ordinal.{0}} (h1 : 1 < ξ) (hω : ξ < Ordinal.omega 1)
    {β : Ordinal.{0}} (hβ1 : 1 ≤ β) (hβξ : β < ξ) (m : ℕ) :
    ∃ k : ℕ, borelLevelEnum ξ k = β ∧ (Nat.unpair k).2 = m := by
  classical
  have : Nonempty {η : Ordinal.{0} | 1 ≤ η ∧ η < ξ} := ⟨⟨1, le_rfl, h1⟩⟩
  have : Countable {η : Ordinal.{0} | 1 ≤ η ∧ η < ξ} :=
    ((Cardinal.countable_Iio_of_lt_omega_one hω).mono
      fun (_ : Ordinal.{0}) ↦ And.right).to_subtype
  have hspec := (exists_surjective_nat {η : Ordinal.{0} | 1 ≤ η ∧ η < ξ}).choose_spec
  obtain ⟨j, hj⟩ := hspec ⟨β, hβ1, hβξ⟩
  refine ⟨Nat.pair j m, ?_, by simp [Nat.unpair_pair]⟩
  simp only [borelLevelEnum, h1, hω, and_self, ↓reduceDIte, Nat.unpair_pair]
  exact congrArg Subtype.val hj

/-- Canonical $(\mathbb{N} \to \mathrm{Bool})$-universal $\mathbf{\Sigma}^0_\xi$ set in
$(\mathbb{N} \to \mathrm{Bool}) \times X$ for a second-countable space $X$ and a countable
ordinal $1 \le \xi < \omega_1$. -/
noncomputable def universalBorelSigma (ξ : Ordinal.{0}) (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] : Set ((ℕ → Bool) × X) :=
  WellFoundedLT.fix (fun α rec ↦
    if α = 1 then
      {p : (ℕ → Bool) × X | ∃ n : ℕ, p.1 n = true ∧ p.2 ∈ countableBasisEnum X n}
    else if h : 1 < α ∧ α < Ordinal.omega 1 then
      {p : (ℕ → Bool) × X |
        ∃ k : ℕ, (cantorSpaceHomeomorphNatToCantorSpace p.1 k, p.2) ∉
          rec (borelLevelEnum α k) (borelLevelEnum_mem h.1 h.2 k).2}
    else
      ∅) ξ

private lemma universalBorelSigma_one (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    universalBorelSigma 1 X =
      {p : (ℕ → Bool) × X | ∃ n : ℕ, p.1 n = true ∧ p.2 ∈ countableBasisEnum X n} := by
  rw [universalBorelSigma, WellFoundedLT.fix_eq]
  simp

private lemma universalBorelSigma_of_one_lt {ξ : Ordinal.{0}} (h1 : 1 < ξ)
    (hω : ξ < Ordinal.omega 1) (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    universalBorelSigma ξ X =
      {p : (ℕ → Bool) × X |
        ∃ k : ℕ, (cantorSpaceHomeomorphNatToCantorSpace p.1 k, p.2) ∉
          universalBorelSigma (borelLevelEnum ξ k) X} := by
  rw [universalBorelSigma, WellFoundedLT.fix_eq]
  simp only [h1.ne', ↓reduceIte, h1, hω, and_self, ↓reduceDIte]
  rfl

/-- For every countable ordinal $1 \le \xi < \omega_1$, the universal set
`universalBorelSigma ξ X` belongs to
$\mathbf{\Sigma}^0_\xi((\mathbb{N} \to \mathrm{Bool}) \times X)$. -/
theorem isBorelSigma_universalBorelSigma {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {ξ : Ordinal.{0}} (h1 : 1 ≤ ξ) (hω : ξ < Ordinal.omega 1) :
    IsBorelSigma ξ (universalBorelSigma ξ X) := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    rcases h1.eq_or_lt with rfl | hlt
    · rw [universalBorelSigma_one]
      have hopen : IsOpen {p : (ℕ → Bool) × X |
          ∃ n : ℕ, p.1 n = true ∧ p.2 ∈ countableBasisEnum X n} := by
        have heq : {p : (ℕ → Bool) × X |
            ∃ n : ℕ, p.1 n = true ∧ p.2 ∈ countableBasisEnum X n} =
            ⋃ n : ℕ, ((fun p : (ℕ → Bool) × X ↦ p.1 n) ⁻¹' {true}) ∩
              (Prod.snd ⁻¹' countableBasisEnum X n) := by
          ext p; simp
        rw [heq]
        refine isOpen_iUnion fun n ↦ IsOpen.inter ?_ ?_
        · exact (isOpen_discrete {true}).preimage ((continuous_apply n).comp continuous_fst)
        · exact (isOpen_countableBasisEnum n).preimage continuous_snd
      exact isBorelSigma_one_iff.mpr hopen
    · rw [universalBorelSigma_of_one_lt hlt hω]
      have heq : {p : (ℕ → Bool) × X |
          ∃ k : ℕ, (cantorSpaceHomeomorphNatToCantorSpace p.1 k, p.2) ∉
            universalBorelSigma (borelLevelEnum ξ k) X} =
          ⋃ k : ℕ, ((fun p : (ℕ → Bool) × X ↦
            (cantorSpaceHomeomorphNatToCantorSpace p.1 k, p.2)) ⁻¹'
              universalBorelSigma (borelLevelEnum ξ k) X)ᶜ := by
        ext p; simp
      rw [heq]
      refine IsBorelSigma.iUnion fun k ↦ ?_
      obtain ⟨hk1, hkξ⟩ := borelLevelEnum_mem hlt hω k
      have hkω : borelLevelEnum ξ k < Ordinal.omega 1 := hkξ.trans hω
      have hcont : Continuous (fun p : (ℕ → Bool) × X ↦
          (cantorSpaceHomeomorphNatToCantorSpace p.1 k, p.2)) :=
        ((continuous_apply k).comp
          (cantorSpaceHomeomorphNatToCantorSpace.continuous.comp continuous_fst)).prodMk
          continuous_snd
      exact TopologicalSpace.IsBorelSigma.compl_lt hk1 hkξ
        ((ih (borelLevelEnum ξ k) hkξ hk1 hkω).preimage hcont)

/-- **Universality of `universalBorelSigma ξ X`**: for any second-countable pseudometrizable space
$X$ and $1 \le \xi < \omega_1$, every $B \in \mathbf{\Sigma}^0_\xi(X)$ is a vertical section
$\{x \in X \mid (y, x) \in U_\xi\}$ for some $y \in \mathbb{N} \to \mathrm{Bool}$. -/
theorem exists_section_universalBorelSigma_eq {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [PseudoMetrizableSpace X]
    {ξ : Ordinal.{0}} (h1 : 1 ≤ ξ) (hω : ξ < Ordinal.omega 1)
    {B : Set X} (hB : IsBorelSigma ξ B) :
    ∃ y : ℕ → Bool, {x : X | (y, x) ∈ universalBorelSigma ξ X} = B := by
  classical
  induction ξ using WellFoundedLT.induction generalizing B with
  | ind ξ ih =>
    rcases h1.eq_or_lt with rfl | hlt
    · rw [isBorelSigma_one_iff] at hB
      obtain ⟨α, hα⟩ := exists_iUnion_countableBasisEnum_eq_of_isOpen hB
      refine ⟨fun n ↦ decide (∃ i : ℕ, α i = n), ?_⟩
      ext x
      simp only [mem_ofPred_eq, universalBorelSigma_one, decide_eq_true_eq]
      rw [← hα]
      simp only [mem_iUnion]
      exact ⟨fun ⟨n, ⟨i, hi⟩, hx⟩ ↦ ⟨i, hi ▸ hx⟩, fun ⟨i, hx⟩ ↦ ⟨α i, ⟨i, rfl⟩, hx⟩⟩
    · obtain ⟨β, C, hC, rfl⟩ :=
        TopologicalSpace.IsBorelSigma.exists_eq_iUnion_isBorelPi_lt hlt hB
      have hkn : ∀ n : ℕ, ∃ k : ℕ, borelLevelEnum ξ k = β n ∧ (Nat.unpair k).2 = n :=
        fun n ↦ borelLevelEnum_surj_pair hlt hω (hC n).1 (hC n).2.1 n
      choose idx hidx_eq hidx_snd using hkn
      have hidx_inj : Function.Injective idx := by
        intro m n hmn
        have := congrArg (fun k ↦ (Nat.unpair k).2) hmn
        simpa [hidx_snd] using this
      let D : ℕ → Set X := fun k ↦
        if hk : ∃ n : ℕ, idx n = k then C hk.choose else ∅
      have hD_pi : ∀ k : ℕ, IsBorelPi (borelLevelEnum ξ k) (D k) := by
        intro k
        dsimp only [D]
        split_ifs with hk
        · have heq : borelLevelEnum ξ k = β hk.choose :=
            (congrArg (borelLevelEnum ξ) hk.choose_spec.symm).trans (hidx_eq hk.choose)
          rw [heq]
          exact (hC hk.choose).2.2
        · exact TopologicalSpace.IsBorelPi.empty (borelLevelEnum_mem hlt hω k).1
      have hD_union : (⋃ k : ℕ, D k) = ⋃ n : ℕ, C n := by
        ext x
        simp only [mem_iUnion, D]
        constructor
        · rintro ⟨k, hk⟩
          split_ifs at hk with hex
          · exact ⟨hex.choose, hk⟩
          · exact False.elim hk
        · rintro ⟨n, hn⟩
          refine ⟨idx n, ?_⟩
          have hex : ∃ m : ℕ, idx m = idx n := ⟨n, rfl⟩
          simp only [hex, ↓reduceDIte]
          have hchoose : hex.choose = n := hidx_inj hex.choose_spec
          rwa [hchoose]
      have hyk : ∀ k : ℕ, ∃ yk : ℕ → Bool,
          {x : X | (yk, x) ∈ universalBorelSigma (borelLevelEnum ξ k) X} = (D k)ᶜ := by
        intro k
        obtain ⟨hk1, hkξ⟩ := borelLevelEnum_mem hlt hω k
        exact ih (borelLevelEnum ξ k) hkξ hk1 (hkξ.trans hω) (hD_pi k)
      choose yk hyk_spec using hyk
      refine ⟨cantorSpaceHomeomorphNatToCantorSpace.symm yk, ?_⟩
      ext x
      rw [← hD_union]
      simp only [mem_ofPred_eq, universalBorelSigma_of_one_lt hlt hω,
        Homeomorph.apply_symm_apply, mem_iUnion]
      refine exists_congr fun k ↦ ?_
      have hmem : (yk k, x) ∈ universalBorelSigma (borelLevelEnum ξ k) X ↔ x ∈ (D k)ᶜ := by
        change x ∈ {z : X | (yk k, z) ∈ universalBorelSigma (borelLevelEnum ξ k) X} ↔ _
        rw [hyk_spec k]
      rw [hmem, mem_compl_iff, not_not]

/-- Diagonalization on Cantor space `ℕ → Bool`: for every $1 \le \xi < \omega_1$,
$\mathbf{\Pi}^0_\xi(\mathbb{N} \to \mathrm{Bool}) \neq
\mathbf{\Sigma}^0_\xi(\mathbb{N} \to \mathrm{Bool})$. -/
theorem exists_isBorelPi_not_isBorelSigma_cantor {ξ : Ordinal.{0}} (h1 : 1 ≤ ξ)
    (hω : ξ < Ordinal.omega 1) :
    ∃ D : Set (ℕ → Bool), IsBorelPi ξ D ∧ ¬ IsBorelSigma ξ D := by
  let D : Set (ℕ → Bool) := {y : ℕ → Bool | (y, y) ∉ universalBorelSigma ξ (ℕ → Bool)}
  have hdiag : Continuous (fun y : ℕ → Bool ↦ (y, y)) := continuous_id.prodMk continuous_id
  have hD_pi : IsBorelPi ξ D := by
    rw [isBorelPi_iff_isBorelSigma_compl]
    have hcompl : Dᶜ = (fun y : ℕ → Bool ↦ (y, y)) ⁻¹' universalBorelSigma ξ (ℕ → Bool) := by
      ext y; simp [D]
    rw [hcompl]
    exact (isBorelSigma_universalBorelSigma h1 hω).preimage hdiag
  refine ⟨D, hD_pi, fun hD_sig ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := exists_section_universalBorelSigma_eq h1 hω hD_sig
  have hiff : y₀ ∈ D ↔ y₀ ∉ D := by
    calc y₀ ∈ D ↔ (y₀, y₀) ∉ universalBorelSigma ξ (ℕ → Bool) := Iff.rfl
      _ ↔ y₀ ∉ {x : ℕ → Bool | (y₀, x) ∈ universalBorelSigma ξ (ℕ → Bool)} := Iff.rfl
      _ ↔ y₀ ∉ D := by rw [hy₀]
  exact iff_not_self hiff

/-- **Strictness of the transfinite Borel hierarchy on uncountable Polish spaces**: for every
uncountable Polish space $X$ and $1 \le \xi < \omega_1$, there exists
$A \in \mathbf{\Pi}^0_\xi(X) \setminus \mathbf{\Sigma}^0_\xi(X)$. -/
theorem exists_isBorelPi_not_isBorelSigma_of_polish {X : Type*} [TopologicalSpace X]
    [PolishSpace X] (hunc : ¬ (Set.univ : Set X).Countable)
    {ξ : Ordinal.{0}} (h1 : 1 ≤ ξ) (hω : ξ < Ordinal.omega 1) :
    ∃ A : Set X, IsBorelPi ξ A ∧ ¬ IsBorelSigma ξ A := by
  obtain ⟨ι, -, hcont, hinj⟩ :=
    MeasureTheory.AnalyticSet.exists_nat_bool_injection_of_not_countable
      isClosed_univ.analyticSet hunc
  have hclosedEmb : Topology.IsClosedEmbedding ι := hcont.isClosedEmbedding hinj
  obtain ⟨D, hD_pi, hD_not_sig⟩ := exists_isBorelPi_not_isBorelSigma_cantor h1 hω
  obtain ⟨B, hB_pi, hB_pre⟩ := hclosedEmb.isInducing.isBorelPi_iff.mp hD_pi
  refine ⟨ι '' D, ?_, fun hsig ↦ ?_⟩
  · have himg : ι '' D = Set.range ι ∩ B := by
      ext x
      simp only [mem_image, mem_inter_iff, mem_range]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hyx⟩, ?_⟩, fun ⟨⟨y, hyx⟩, hxB⟩ ↦ ⟨y, ?_, hyx⟩⟩
      · rw [← hyx]; change y ∈ ι ⁻¹' B; rwa [← hB_pre]
      · have hyB : y ∈ ι ⁻¹' B := by simpa [hyx] using hxB
        rwa [← hB_pre] at hyB
    rw [himg]
    exact (hclosedEmb.isClosed_range.isBorelPi h1).inter hB_pi
  · have hpre_sig : IsBorelSigma ξ (ι ⁻¹' (ι '' D)) := hsig.preimage hcont
    rw [hinj.preimage_image] at hpre_sig
    exact hD_not_sig hpre_sig

/-- For every uncountable Polish space $X$ and $1 \le \xi < \omega_1$, there exists
$A \in \mathbf{\Sigma}^0_\xi(X) \setminus \mathbf{\Pi}^0_\xi(X)$. -/
theorem exists_isBorelSigma_not_isBorelPi_of_polish {X : Type*} [TopologicalSpace X]
    [PolishSpace X] (hunc : ¬ (Set.univ : Set X).Countable)
    {ξ : Ordinal.{0}} (h1 : 1 ≤ ξ) (hω : ξ < Ordinal.omega 1) :
    ∃ A : Set X, IsBorelSigma ξ A ∧ ¬ IsBorelPi ξ A := by
  obtain ⟨A, hA_pi, hA_not_sig⟩ := exists_isBorelPi_not_isBorelSigma_of_polish hunc h1 hω
  exact ⟨Aᶜ, hA_pi, fun hcompl ↦ hA_not_sig (by simpa [isBorelPi_iff] using hcompl)⟩

/-- Strict separation of $\mathbf{\Delta}^0_\xi(X) \subsetneq \mathbf{\Sigma}^0_\xi(X)
\subsetneq \mathbf{\Delta}^0_{\xi + 1}(X)$ on every uncountable Polish space $X$. -/
theorem exists_isBorelDelta_succ_not_isBorelDelta_of_polish {X : Type*} [TopologicalSpace X]
    [PolishSpace X] (hunc : ¬ (Set.univ : Set X).Countable)
    {ξ : Ordinal.{0}} (h1 : 1 ≤ ξ) (hω : ξ < Ordinal.omega 1) :
    ∃ A : Set X, IsBorelDelta (ξ + 1) A ∧ ¬ IsBorelDelta ξ A := by
  obtain ⟨A, hA_pi, hA_not_sig⟩ := exists_isBorelPi_not_isBorelSigma_of_polish hunc h1 hω
  exact ⟨A, hA_pi.isBorelDelta_of_lt h1 (Order.lt_add_one_iff.mpr le_rfl),
    fun hδ ↦ hA_not_sig hδ.1⟩

end UniversalBorel

/-! ### 3. Nikodym's Suslin theorem, Pettis's theorem, and Polish group automatic continuity -/

section BaireAndPolishGroups

/-- **Nikodym's theorem**: the $\sigma$-algebra of sets with the property of Baire is closed under
the Suslin operation $\mathcal{A}$ (`suslinKernel`). -/
theorem baireMeasurableSet_suslinKernel_of_scheme {X : Type*} [TopologicalSpace X]
    {P : List ℕ → Set X} (hP : ∀ s : List ℕ, BaireMeasurableSet (P s)) :
    BaireMeasurableSet (suslinKernel P) :=
  baireMeasurableSet_suslinKernel hP

/-- **Pettis's theorem**: in a Baire topological group $G$, for every nonmeager subset $A$ with
the property of Baire, $1_G \in \mathrm{interior}(A^{-1} A)$. -/
@[to_additive /-- **Pettis's theorem (additive)**: in a Baire additive topological group $G$, for
every nonmeager subset $A$ with the property of Baire, $0 \in \mathrm{interior}(-A + A)$. -/]
theorem pettis_one_mem_interior_inv_mul_self {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BaireSpace G] {A : Set G}
    (hA : BaireMeasurableSet A) (hAm : ¬ IsMeagre A) :
    (1 : G) ∈ interior (A⁻¹ * A) :=
  hA.one_mem_interior_inv_mul_self hAm

/-- **Pettis's theorem (neighborhood form)**: in a Baire topological group $G$, for every nonmeager
subset $A$ with the property of Baire, $A^{-1} A \in \mathcal{N}(1_G)$. -/
@[to_additive /-- **Pettis's theorem (additive neighborhood form)**: in a Baire additive
topological group $G$, for every nonmeager subset $A$ with the property of Baire,
$-A + A \in \mathcal{N}(0)$. -/]
theorem pettis_inv_mul_self_mem_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BaireSpace G] {A : Set G}
    (hA : BaireMeasurableSet A) (hAm : ¬ IsMeagre A) :
    A⁻¹ * A ∈ 𝓝 (1 : G) :=
  hA.inv_mul_self_mem_nhds_one hAm

/-- **Automatic continuity of Baire-measurable homomorphisms between Polish groups**: every
group homomorphism $f : G \to* H$ between Polish groups whose preimages of open sets have the
property of Baire is continuous. -/
@[to_additive /-- **Automatic continuity of Baire-measurable additive homomorphisms between Polish
additive groups**: every additive group homomorphism $f : G \to+ H$ between Polish additive groups
whose preimages of open sets have the property of Baire is continuous. -/]
theorem continuous_of_baireMeasurable_monoidHom {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [PolishSpace H]
    (f : G →* H) (hf : ∀ U : Set H, IsOpen U → BaireMeasurableSet (f ⁻¹' U)) :
    Continuous f :=
  f.continuous_of_baireMeasurable_preimage hf

/-- **Automatic continuity of Borel-measurable homomorphisms between Polish groups**: every
Borel-measurable group homomorphism between Polish groups is continuous. -/
@[to_additive /-- **Automatic continuity of Borel-measurable additive homomorphisms between Polish
additive groups**: every Borel-measurable additive group homomorphism between Polish additive
groups is continuous. -/]
theorem continuous_of_measurable_monoidHom {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (f : G →* H) (hf : Measurable f) :
    Continuous f :=
  f.continuous_of_measurable hf

end BaireAndPolishGroups

/-! ### 4. Non-degenerate witnesses -/

section Witnesses

/-- Non-degenerate strictness witness on $\mathbb{R}$: for every countable ordinal
$1 \le \xi < \omega_1$, $\mathbf{\Pi}^0_\xi(\mathbb{R}) \neq \mathbf{\Sigma}^0_\xi(\mathbb{R})$. -/
theorem exists_isBorelPi_not_isBorelSigma_real {ξ : Ordinal.{0}} (h1 : 1 ≤ ξ)
    (hω : ξ < Ordinal.omega 1) :
    ∃ A : Set ℝ, IsBorelPi ξ A ∧ ¬ IsBorelSigma ξ A :=
  exists_isBorelPi_not_isBorelSigma_of_polish Cardinal.not_countable_real h1 hω

/-- Positive witness for Pettis's theorem on the Polish additive group $\mathbb{R}$: the set
$A = (0, 1) \cup \{2\}$ is Baire-measurable and nonmeager, and $0 \in \mathrm{interior}(-A + A)$. -/
theorem zero_mem_interior_neg_add_self_pettis_real :
    let A : Set ℝ := Set.Ioo 0 1 ∪ {2}
    BaireMeasurableSet A ∧ ¬ IsMeagre A ∧ (0 : ℝ) ∈ interior (-A + A) := by
  refine ⟨baireMeasurableSet_Ioo_union_singleton, not_isMeagre_Ioo_union_singleton, ?_⟩
  exact pettis_zero_mem_interior_neg_add_self
    baireMeasurableSet_Ioo_union_singleton not_isMeagre_Ioo_union_singleton

end Witnesses

end Descriptive
