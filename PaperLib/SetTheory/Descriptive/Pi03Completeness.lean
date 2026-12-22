module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy

/-!
# Topological Wadge Reducibility and $\boldsymbol{\Pi}^0_3$-Completeness

This module develops general topological Wadge reducibility, boldface $\boldsymbol{\Sigma}^0_n$ /
$\boldsymbol{\Pi}^0_n$-hardness and completeness via continuous preimages from Baire space
$\mathbb{N}^{\mathbb{N}}$, hierarchy non-collapse at positive finite levels and low-level
separation consequences of $\boldsymbol{\Pi}^0_3$-hardness ($G_\delta$, $F_\sigma$, and countable
unions of $G_\delta$ sets), and proves under standard Lean axioms that the canonical `∀∃∀`
Cantor-matrix set `PaperLib.Descriptive.eventuallyFalseMatrix` is $\boldsymbol{\Pi}^0_3$-complete in
`ℕ → ℕ → Bool`.

## Main declarations

- `PaperLib.TopologicalSpace.WadgeReducible`, `PaperLib.TopologicalSpace.wadgeReducible_def`,
  `PaperLib.TopologicalSpace.wadgeReducible_iff`, `PaperLib.TopologicalSpace.WadgeReducible.refl`,
  `PaperLib.TopologicalSpace.WadgeReducible.trans`,
  `PaperLib.TopologicalSpace.WadgeReducible.compl`,
  `PaperLib.TopologicalSpace.wadgeReducible_compl_iff`,
  `PaperLib.TopologicalSpace.wadgeReducible_preimage_subtype_val`: general topological Wadge
  reducibility via continuous preimages.
- `PaperLib.Descriptive.IsBoldfacePi0Hard`, `PaperLib.Descriptive.IsBoldfaceSigma0Hard`,
  `PaperLib.Descriptive.IsBoldfacePi0Complete`, `PaperLib.Descriptive.IsBoldfaceSigma0Complete`,
  with `_def`, `_iff`, `wadgeReducible`, `wadgeReducible_cantor`, complement dualities, Wadge
  pullback transfer, and subspace transfer (`of_preimage_subtype_val`).
- `PaperLib.Descriptive.IsBoldfacePi0Hard.not_isBoldfaceSigma0`,
  `PaperLib.Descriptive.IsBoldfaceSigma0Hard.not_isBoldfacePi0`,
  `PaperLib.Descriptive.IsBoldfacePi0Hard.not_isBoldfaceDelta0`,
  `PaperLib.Descriptive.IsBoldfaceSigma0Hard.not_isBoldfaceDelta0`,
  `PaperLib.Descriptive.IsBoldfacePi0Hard.not_isGδ`,
  `PaperLib.Descriptive.IsBoldfacePi0Hard.not_exists_isClosed_iUnion`,
  `PaperLib.Descriptive.IsBoldfacePi0Hard.not_exists_isGδ_iUnion`: positive-level non-collapse and
  low-level separation consequences of $\boldsymbol{\Pi}^0_3$-hardness.
- `PaperLib.Descriptive.eventuallyFalseMatrix`, `PaperLib.Descriptive.eventuallyFalseMatrix_def`,
  `PaperLib.Descriptive.mem_eventuallyFalseMatrix_iff`,
  `PaperLib.Descriptive.isBoldfacePi0_three_eventuallyFalseMatrix`,
  `PaperLib.Descriptive.isBoldfacePi0Hard_three_eventuallyFalseMatrix`,
  `PaperLib.Descriptive.isBoldfacePi0Complete_three_eventuallyFalseMatrix`: proof under standard
  Lean axioms that `{x : ℕ → ℕ → Bool | ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x m n = false}` is
  $\boldsymbol{\Pi}^0_3$-complete.
- Non-vacuity and dual witnesses (`PaperLib.Descriptive.not_isBoldfacePi0Hard_univ`,
  `PaperLib.Descriptive.not_isBoldfacePi0Hard_empty`,
  `PaperLib.Descriptive.not_isBoldfaceSigma0Hard_univ`,
  `PaperLib.Descriptive.not_isBoldfaceSigma0Hard_empty`,
  `PaperLib.Descriptive.isBoldfaceSigma0Complete_three_compl_eventuallyFalseMatrix`,
  `PaperLib.Descriptive.not_isBoldfacePi0_three_compl_eventuallyFalseMatrix`).

## References

* Riccardo Camerlo, Carla Massaza, *Reducibility by polynomial functions*, arXiv:2301.12771
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.TopologicalSpace

section Wadge

/-- A subset `A : Set X` is topologically Wadge reducible to `B : Set Y` (`WadgeReducible A B`)
if there exists a continuous map `f : X → Y` such that `f ⁻¹' B = A`. -/
@[expose] def WadgeReducible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X)
    (B : Set Y) : Prop :=
  ∃ f : X → Y, Continuous f ∧ f ⁻¹' B = A

/-- Definitional unfolding of `PaperLib.TopologicalSpace.WadgeReducible`. -/
lemma wadgeReducible_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X)
    (B : Set Y) : WadgeReducible A B = ∃ f : X → Y, Continuous f ∧ f ⁻¹' B = A :=
  rfl

/-- Characterization of topological Wadge reducibility. -/
@[grind =]
lemma wadgeReducible_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {B : Set Y} : WadgeReducible A B ↔ ∃ f : X → Y, Continuous f ∧ f ⁻¹' B = A :=
  Iff.rfl

/-- Topological Wadge reducibility is reflexive. -/
lemma WadgeReducible.refl {X : Type*} [TopologicalSpace X] (A : Set X) : WadgeReducible A A :=
  ⟨id, continuous_id, rfl⟩

/-- Topological Wadge reducibility is transitive. -/
theorem WadgeReducible.trans {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z} (hAB : WadgeReducible A B)
    (hBC : WadgeReducible B C) : WadgeReducible A C := by
  rcases hAB with ⟨f, hf, rfl⟩
  rcases hBC with ⟨g, hg, rfl⟩
  exact ⟨g ∘ f, hg.comp hf, Set.preimage_comp⟩

/-- Topological Wadge reducibility is invariant under simultaneous complementation. -/
lemma wadgeReducible_compl_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} : WadgeReducible Aᶜ Bᶜ ↔ WadgeReducible A B := by
  constructor <;> rintro ⟨f, hf, hpre⟩ <;> refine ⟨f, hf, ?_⟩
  · rw [← compl_compl A, ← hpre, Set.preimage_compl, compl_compl]
  · rw [Set.preimage_compl, hpre]

/-- Topological Wadge reducibility is preserved under complementation. -/
lemma WadgeReducible.compl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (hAB : WadgeReducible A B) : WadgeReducible Aᶜ Bᶜ :=
  wadgeReducible_compl_iff.mpr hAB

/-- The pullback `(Subtype.val : S → X) ⁻¹' B` to any subspace `S : Set X` is Wadge reducible to
`B`. -/
theorem wadgeReducible_preimage_subtype_val {X : Type*} [TopologicalSpace X] (S B : Set X) :
    WadgeReducible ((Subtype.val : S → X) ⁻¹' B) B :=
  ⟨Subtype.val, continuous_subtypeVal, rfl⟩

end Wadge

end PaperLib.TopologicalSpace

namespace PaperLib.Descriptive

open PaperLib.TopologicalSpace

section BaireCodingPrivate

/-- Canonical surjection of `ℕ` onto finite words `List ℕ` over `ℕ`. -/
private noncomputable def natWordDecode : ℕ → List ℕ :=
  (exists_surjective_nat (List ℕ)).choose

private lemma natWordDecode_surjective : Function.Surjective natWordDecode :=
  (exists_surjective_nat (List ℕ)).choose_spec

/-- Basic clopen word cylinder `N_w ⊆ (ℕ → ℕ)` determined by a finite word `w : List ℕ`. -/
private def baireWordCylinder (w : List ℕ) : Set (ℕ → ℕ) :=
  {α : ℕ → ℕ | ∀ i : Fin w.length, α i.val = w[i.val]}

private lemma isOpen_baireWordCylinder (w : List ℕ) : IsOpen (baireWordCylinder w) := by
  have heq : baireWordCylinder w =
      ⋂ i : Fin w.length, (fun α : ℕ → ℕ ↦ α i.val) ⁻¹' ({w[i.val]} : Set ℕ) := by
    ext α
    simp [baireWordCylinder]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply i.val)

private lemma exists_baireWordCylinder_subset_of_mem_open {V : Set (ℕ → ℕ)} (hV : IsOpen V)
    {α : ℕ → ℕ} (hα : α ∈ V) :
    ∃ w : List ℕ, α ∈ baireWordCylinder w ∧ baireWordCylinder w ⊆ V := by
  rw [isOpen_pi_iff] at hV
  obtain ⟨I, u, hIu, hsub⟩ := hV α hα
  let N : ℕ := I.sup Nat.succ
  let w : List ℕ := List.ofFn (fun i : Fin N ↦ α i.val)
  refine ⟨w, fun i ↦ by simp [w], fun β hβ ↦ hsub fun i hi ↦ ?_⟩
  have hiN : i < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := Nat.succ) hi)
  have hβi : β i = w[i]'(by simpa [w] using hiN) := hβ ⟨i, by simpa [w] using hiN⟩
  simp only [w, List.getElem_ofFn] at hβi
  rw [hβi]
  exact (hIu i hi).2

/-- Recursive universal $\boldsymbol{\Sigma}^0_n$ set in `(ℕ → ℕ) × (ℕ → ℕ)`. -/
private noncomputable def universalSigma0Baire : ℕ → Set ((ℕ → ℕ) × (ℕ → ℕ))
  | 0 => {p | p.1 0 = 0}
  | 1 => {p | ∃ r : ℕ, p.1 r = 0 ∧ p.2 ∈ baireWordCylinder (natWordDecode r)}
  | n + 2 =>
    {p | ∃ k : ℕ, (fun m ↦ p.1 (Nat.pair k m), p.2) ∉ universalSigma0Baire (n + 1)}

private lemma isBoldfaceSigma0_universalSigma0Baire (n : ℕ) :
    IsBoldfaceSigma0 n (universalSigma0Baire n) := by
  induction n with
  | zero =>
    rw [isBoldfaceSigma0_zero_iff]
    exact (isClopen_discrete ({0} : Set ℕ)).preimage ((continuous_apply 0).comp continuous_fst)
  | succ n ih =>
    cases n with
    | zero =>
      rw [isBoldfaceSigma0_one_iff]
      have heq : universalSigma0Baire 1 =
          ⋃ r : ℕ,
            ((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ p.1 r) ⁻¹' ({0} : Set ℕ)) ∩
              (Prod.snd ⁻¹' baireWordCylinder (natWordDecode r)) := by
        ext p
        simp [universalSigma0Baire]
      rw [heq]
      refine isOpen_iUnion fun r ↦ IsOpen.inter ?_ ?_
      · exact (isOpen_discrete _).preimage ((continuous_apply r).comp continuous_fst)
      · exact (isOpen_baireWordCylinder _).preimage continuous_snd
    | succ n =>
      rw [isBoldfaceSigma0_add_two_iff]
      refine ⟨fun k ↦
          (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ (fun m ↦ p.1 (Nat.pair k m), p.2)) ⁻¹'
            (universalSigma0Baire (n + 1))ᶜ,
        fun k ↦ ?_, ?_⟩
      · rw [← Set.preimage_compl, compl_compl]
        exact ih.preimage
          ((continuous_pi fun m ↦ (continuous_apply (Nat.pair k m)).comp continuous_fst).prodMk
            continuous_snd)
      · ext p
        simp [universalSigma0Baire]

private lemma exists_section_universalSigma0Baire_eq :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {S : Set (ℕ → ℕ)}, IsBoldfaceSigma0 n S →
      ∃ α : ℕ → ℕ, {x : ℕ → ℕ | (α, x) ∈ universalSigma0Baire n} = S
  | 0, hn, _, _ => by omega
  | 1, _, S, hS => by
    rw [isBoldfaceSigma0_one_iff] at hS
    classical
    refine ⟨fun r ↦ if baireWordCylinder (natWordDecode r) ⊆ S then 0 else 1, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, universalSigma0Baire]
    constructor
    · rintro ⟨r, hr, hxr⟩
      by_cases hsub : baireWordCylinder (natWordDecode r) ⊆ S
      · exact hsub hxr
      · simp [hsub] at hr
    · intro hx
      obtain ⟨w, hxw, hwsub⟩ := exists_baireWordCylinder_subset_of_mem_open hS hx
      obtain ⟨r, rfl⟩ := natWordDecode_surjective w
      refine ⟨r, ?_, hxw⟩
      simp [hwsub]
  | n + 2, _, S, hS => by
    rcases isBoldfaceSigma0_add_two_iff.mp hS with ⟨B, hB, rfl⟩
    choose β hβ using fun k ↦
      exists_section_universalSigma0Baire_eq (n := n + 1) (Nat.succ_pos n) (hB k)
    let α : ℕ → ℕ := fun t ↦ β (Nat.unpair t).1 (Nat.unpair t).2
    refine ⟨α, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, universalSigma0Baire, Set.mem_iUnion]
    refine exists_congr fun k ↦ ?_
    have hproj : (fun m ↦ α (Nat.pair k m)) = β k := by
      ext m
      simp [α, Nat.unpair_pair]
    rw [hproj]
    have hsec : (β k, x) ∈ universalSigma0Baire (n + 1) ↔ x ∈ (B k)ᶜ :=
      Set.ext_iff.mp (hβ k) x
    rw [hsec, Set.mem_compl_iff, not_not]

private def cantorToBaire (α : ℕ → Bool) (k : ℕ) : ℕ :=
  if α k then 1 else 0

private def baireToCantor (x : ℕ → ℕ) (k : ℕ) : Bool :=
  decide (x k ≠ 0)

private lemma continuous_cantorToBaire : Continuous cantorToBaire :=
  continuous_pi fun k ↦
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then 1 else 0)).comp
      (continuous_apply k)

private lemma continuous_baireToCantor : Continuous baireToCantor :=
  continuous_pi fun k ↦
    (continuous_of_discreteTopology (f := fun m : ℕ ↦ decide (m ≠ 0))).comp
      (continuous_apply k)

private lemma baireToCantor_cantorToBaire (α : ℕ → Bool) :
    baireToCantor (cantorToBaire α) = α := by
  ext k
  cases h : α k <;> simp [baireToCantor, cantorToBaire, h]

end BaireCodingPrivate

section HardnessAndCompleteness

variable {X : Type*} [TopologicalSpace X]

/-- A subset `s` of a topological space `X` is boldface $\boldsymbol{\Pi}^0_n$-hard
(`IsBoldfacePi0Hard n s`) if every $\boldsymbol{\Pi}^0_n$ subset of Baire space `ℕ → ℕ` is
topologically Wadge reducible to `s`. -/
@[expose] def IsBoldfacePi0Hard (n : ℕ) (s : Set X) : Prop :=
  ∀ A : Set (ℕ → ℕ), IsBoldfacePi0 n A → WadgeReducible A s

/-- A subset `s` of a topological space `X` is boldface $\boldsymbol{\Sigma}^0_n$-hard
(`IsBoldfaceSigma0Hard n s`) if every $\boldsymbol{\Sigma}^0_n$ subset of Baire space `ℕ → ℕ` is
topologically Wadge reducible to `s`. -/
@[expose] def IsBoldfaceSigma0Hard (n : ℕ) (s : Set X) : Prop :=
  ∀ A : Set (ℕ → ℕ), IsBoldfaceSigma0 n A → WadgeReducible A s

/-- A subset `s` of a topological space `X` is boldface $\boldsymbol{\Pi}^0_n$-complete
(`IsBoldfacePi0Complete n s`) if `s ∈ Π⁰_n(X)` and `s` is boldface $\boldsymbol{\Pi}^0_n$-hard. -/
@[expose] def IsBoldfacePi0Complete (n : ℕ) (s : Set X) : Prop :=
  IsBoldfacePi0 n s ∧ IsBoldfacePi0Hard n s

/-- A subset `s` of a topological space `X` is boldface $\boldsymbol{\Sigma}^0_n$-complete
(`IsBoldfaceSigma0Complete n s`) if `s ∈ Σ⁰_n(X)` and `s` is boldface
$\boldsymbol{\Sigma}^0_n$-hard. -/
@[expose] def IsBoldfaceSigma0Complete (n : ℕ) (s : Set X) : Prop :=
  IsBoldfaceSigma0 n s ∧ IsBoldfaceSigma0Hard n s

variable {Y : Type*} [TopologicalSpace Y]

/-- Definitional unfolding of `IsBoldfacePi0Hard`. -/
lemma isBoldfacePi0Hard_def (n : ℕ) (s : Set X) :
    IsBoldfacePi0Hard n s = ∀ A : Set (ℕ → ℕ), IsBoldfacePi0 n A → WadgeReducible A s :=
  rfl

/-- Characterization of boldface $\boldsymbol{\Pi}^0_n$-hardness. -/
@[grind =]
lemma isBoldfacePi0Hard_iff {n : ℕ} {s : Set X} :
    IsBoldfacePi0Hard n s ↔ ∀ A : Set (ℕ → ℕ), IsBoldfacePi0 n A → WadgeReducible A s :=
  Iff.rfl

/-- Definitional unfolding of `IsBoldfaceSigma0Hard`. -/
lemma isBoldfaceSigma0Hard_def (n : ℕ) (s : Set X) :
    IsBoldfaceSigma0Hard n s = ∀ A : Set (ℕ → ℕ), IsBoldfaceSigma0 n A → WadgeReducible A s :=
  rfl

/-- Characterization of boldface $\boldsymbol{\Sigma}^0_n$-hardness. -/
@[grind =]
lemma isBoldfaceSigma0Hard_iff {n : ℕ} {s : Set X} :
    IsBoldfaceSigma0Hard n s ↔ ∀ A : Set (ℕ → ℕ), IsBoldfaceSigma0 n A → WadgeReducible A s :=
  Iff.rfl

/-- Definitional unfolding of `IsBoldfacePi0Complete`. -/
lemma isBoldfacePi0Complete_def (n : ℕ) (s : Set X) :
    IsBoldfacePi0Complete n s = (IsBoldfacePi0 n s ∧ IsBoldfacePi0Hard n s) :=
  rfl

/-- Characterization of boldface $\boldsymbol{\Pi}^0_n$-completeness. -/
@[grind =]
lemma isBoldfacePi0Complete_iff {n : ℕ} {s : Set X} :
    IsBoldfacePi0Complete n s ↔ IsBoldfacePi0 n s ∧ IsBoldfacePi0Hard n s :=
  Iff.rfl

/-- Definitional unfolding of `IsBoldfaceSigma0Complete`. -/
lemma isBoldfaceSigma0Complete_def (n : ℕ) (s : Set X) :
    IsBoldfaceSigma0Complete n s = (IsBoldfaceSigma0 n s ∧ IsBoldfaceSigma0Hard n s) :=
  rfl

/-- Characterization of boldface $\boldsymbol{\Sigma}^0_n$-completeness. -/
@[grind =]
lemma isBoldfaceSigma0Complete_iff {n : ℕ} {s : Set X} :
    IsBoldfaceSigma0Complete n s ↔ IsBoldfaceSigma0 n s ∧ IsBoldfaceSigma0Hard n s :=
  Iff.rfl

/-- Elimination of `IsBoldfacePi0Hard` onto any $\boldsymbol{\Pi}^0_n$ subset of Baire space. -/
lemma IsBoldfacePi0Hard.wadgeReducible {n : ℕ} {s : Set X} (hs : IsBoldfacePi0Hard n s)
    {A : Set (ℕ → ℕ)} (hA : IsBoldfacePi0 n A) : WadgeReducible A s :=
  hs A hA

/-- Elimination of `IsBoldfaceSigma0Hard` onto any $\boldsymbol{\Sigma}^0_n$ subset of Baire
space. -/
lemma IsBoldfaceSigma0Hard.wadgeReducible {n : ℕ} {s : Set X} (hs : IsBoldfaceSigma0Hard n s)
    {A : Set (ℕ → ℕ)} (hA : IsBoldfaceSigma0 n A) : WadgeReducible A s :=
  hs A hA

/-- Every $\boldsymbol{\Pi}^0_n$-hard set reduces every $\boldsymbol{\Pi}^0_n$ subset of Cantor
space `ℕ → Bool`. -/
theorem IsBoldfacePi0Hard.wadgeReducible_cantor {n : ℕ} {s : Set X} (hs : IsBoldfacePi0Hard n s)
    {A : Set (ℕ → Bool)} (hA : IsBoldfacePi0 n A) : WadgeReducible A s := by
  have hpre : cantorToBaire ⁻¹' (baireToCantor ⁻¹' A) = A := by
    ext α
    simp [baireToCantor_cantorToBaire]
  exact WadgeReducible.trans ⟨cantorToBaire, continuous_cantorToBaire, hpre⟩
    (hs _ (hA.preimage continuous_baireToCantor))

/-- Every $\boldsymbol{\Sigma}^0_n$-hard set reduces every $\boldsymbol{\Sigma}^0_n$ subset of
Cantor space `ℕ → Bool`. -/
theorem IsBoldfaceSigma0Hard.wadgeReducible_cantor {n : ℕ} {s : Set X}
    (hs : IsBoldfaceSigma0Hard n s) {A : Set (ℕ → Bool)} (hA : IsBoldfaceSigma0 n A) :
    WadgeReducible A s := by
  have hpre : cantorToBaire ⁻¹' (baireToCantor ⁻¹' A) = A := by
    ext α
    simp [baireToCantor_cantorToBaire]
  exact WadgeReducible.trans ⟨cantorToBaire, continuous_cantorToBaire, hpre⟩
    (hs _ (hA.preimage continuous_baireToCantor))

/-- A complement is $\boldsymbol{\Pi}^0_n$-hard iff the original set is
$\boldsymbol{\Sigma}^0_n$-hard. -/
lemma isBoldfacePi0Hard_compl_iff {n : ℕ} {s : Set X} :
    IsBoldfacePi0Hard n sᶜ ↔ IsBoldfaceSigma0Hard n s := by
  constructor
  · intro hs A hA
    exact wadgeReducible_compl_iff.mp (hs Aᶜ hA.isBoldfacePi0_compl)
  · intro hs A hA
    have hred : WadgeReducible Aᶜ s := hs Aᶜ hA.isBoldfaceSigma0_compl
    rw [← compl_compl s] at hred
    exact wadgeReducible_compl_iff.mp hred

/-- A complement is $\boldsymbol{\Sigma}^0_n$-hard iff the original set is
$\boldsymbol{\Pi}^0_n$-hard. -/
lemma isBoldfaceSigma0Hard_compl_iff {n : ℕ} {s : Set X} :
    IsBoldfaceSigma0Hard n sᶜ ↔ IsBoldfacePi0Hard n s := by
  rw [← isBoldfacePi0Hard_compl_iff, compl_compl]

/-- A complement is $\boldsymbol{\Pi}^0_n$-complete iff the original set is
$\boldsymbol{\Sigma}^0_n$-complete. -/
lemma isBoldfacePi0Complete_compl_iff {n : ℕ} {s : Set X} :
    IsBoldfacePi0Complete n sᶜ ↔ IsBoldfaceSigma0Complete n s := by
  rw [isBoldfacePi0Complete_iff, isBoldfaceSigma0Complete_iff, isBoldfacePi0_compl_iff,
    isBoldfacePi0Hard_compl_iff]

/-- A complement is $\boldsymbol{\Sigma}^0_n$-complete iff the original set is
$\boldsymbol{\Pi}^0_n$-complete. -/
lemma isBoldfaceSigma0Complete_compl_iff {n : ℕ} {s : Set X} :
    IsBoldfaceSigma0Complete n sᶜ ↔ IsBoldfacePi0Complete n s := by
  rw [isBoldfaceSigma0Complete_iff, isBoldfacePi0Complete_iff, isBoldfaceSigma0_compl_iff,
    isBoldfaceSigma0Hard_compl_iff]

/-- Every $\boldsymbol{\Pi}^0_n$-complete set belongs to $\boldsymbol{\Pi}^0_n$. -/
lemma IsBoldfacePi0Complete.isBoldfacePi0 {n : ℕ} {s : Set X} (hs : IsBoldfacePi0Complete n s) :
    IsBoldfacePi0 n s :=
  hs.1

/-- Every $\boldsymbol{\Pi}^0_n$-complete set is $\boldsymbol{\Pi}^0_n$-hard. -/
lemma IsBoldfacePi0Complete.isBoldfacePi0Hard {n : ℕ} {s : Set X}
    (hs : IsBoldfacePi0Complete n s) : IsBoldfacePi0Hard n s :=
  hs.2

/-- Every $\boldsymbol{\Sigma}^0_n$-complete set belongs to $\boldsymbol{\Sigma}^0_n$. -/
lemma IsBoldfaceSigma0Complete.isBoldfaceSigma0 {n : ℕ} {s : Set X}
    (hs : IsBoldfaceSigma0Complete n s) : IsBoldfaceSigma0 n s :=
  hs.1

/-- Every $\boldsymbol{\Sigma}^0_n$-complete set is $\boldsymbol{\Sigma}^0_n$-hard. -/
lemma IsBoldfaceSigma0Complete.isBoldfaceSigma0Hard {n : ℕ} {s : Set X}
    (hs : IsBoldfaceSigma0Complete n s) : IsBoldfaceSigma0Hard n s :=
  hs.2

/-- If `A` is Wadge reducible to `B` and `A` is $\boldsymbol{\Pi}^0_n$-hard, then `B` is
$\boldsymbol{\Pi}^0_n$-hard. -/
theorem IsBoldfacePi0Hard.of_wadgeReducible {n : ℕ} {A : Set X} {B : Set Y}
    (hAB : WadgeReducible A B) (hA : IsBoldfacePi0Hard n A) : IsBoldfacePi0Hard n B :=
  fun C hC ↦ (hA C hC).trans hAB

/-- If `A` is Wadge reducible to `B` and `A` is $\boldsymbol{\Sigma}^0_n$-hard, then `B` is
$\boldsymbol{\Sigma}^0_n$-hard. -/
theorem IsBoldfaceSigma0Hard.of_wadgeReducible {n : ℕ} {A : Set X} {B : Set Y}
    (hAB : WadgeReducible A B) (hA : IsBoldfaceSigma0Hard n A) : IsBoldfaceSigma0Hard n B :=
  fun C hC ↦ (hA C hC).trans hAB

/-- If the restriction `(Subtype.val : S → X) ⁻¹' B` to a subspace `S : Set X` is
$\boldsymbol{\Pi}^0_n$-hard, then `B` is $\boldsymbol{\Pi}^0_n$-hard in `X`. -/
theorem IsBoldfacePi0Hard.of_preimage_subtype_val {n : ℕ} {S B : Set X}
    (hS : IsBoldfacePi0Hard n ((Subtype.val : S → X) ⁻¹' B)) : IsBoldfacePi0Hard n B :=
  hS.of_wadgeReducible (wadgeReducible_preimage_subtype_val S B)

/-- If the restriction `(Subtype.val : S → X) ⁻¹' B` to a subspace `S : Set X` is
$\boldsymbol{\Sigma}^0_n$-hard, then `B` is $\boldsymbol{\Sigma}^0_n$-hard in `X`. -/
theorem IsBoldfaceSigma0Hard.of_preimage_subtype_val {n : ℕ} {S B : Set X}
    (hS : IsBoldfaceSigma0Hard n ((Subtype.val : S → X) ⁻¹' B)) : IsBoldfaceSigma0Hard n B :=
  hS.of_wadgeReducible (wadgeReducible_preimage_subtype_val S B)

/-- For `1 ≤ n`, no boldface $\boldsymbol{\Pi}^0_n$-hard set in any topological space belongs to
$\boldsymbol{\Sigma}^0_n$. -/
theorem IsBoldfacePi0Hard.not_isBoldfaceSigma0 {n : ℕ} (hn : 1 ≤ n) {s : Set X}
    (hs : IsBoldfacePi0Hard n s) : ¬ IsBoldfaceSigma0 n s := by
  intro hSig
  let D : Set (ℕ → ℕ) := (fun x : ℕ → ℕ ↦ (x, x)) ⁻¹' universalSigma0Baire n
  have hD_sig : IsBoldfaceSigma0 n D :=
    (isBoldfaceSigma0_universalSigma0Baire n).preimage (continuous_id.prodMk continuous_id)
  obtain ⟨f, hf_cont, hf_pre⟩ := hs Dᶜ hD_sig.isBoldfacePi0_compl
  have hDc_sig : IsBoldfaceSigma0 n Dᶜ := by
    rw [← hf_pre]
    exact hSig.preimage hf_cont
  obtain ⟨α₀, hα₀⟩ := exists_section_universalSigma0Baire_eq hn hDc_sig
  have hcontra : α₀ ∈ D ↔ α₀ ∈ Dᶜ := Set.ext_iff.mp hα₀ α₀
  have hnD : α₀ ∉ D := fun h ↦ hcontra.mp h h
  exact hnD (hcontra.mpr hnD)

/-- For `1 ≤ n`, no boldface $\boldsymbol{\Sigma}^0_n$-hard set in any topological space belongs to
$\boldsymbol{\Pi}^0_n$. -/
theorem IsBoldfaceSigma0Hard.not_isBoldfacePi0 {n : ℕ} (hn : 1 ≤ n) {s : Set X}
    (hs : IsBoldfaceSigma0Hard n s) : ¬ IsBoldfacePi0 n s := by
  rw [← isBoldfaceSigma0_compl_iff]
  exact (isBoldfacePi0Hard_compl_iff.mpr hs).not_isBoldfaceSigma0 hn

/-- For `1 ≤ n`, no boldface $\boldsymbol{\Pi}^0_n$-hard set in any topological space belongs to
$\boldsymbol{\Delta}^0_n$. -/
theorem IsBoldfacePi0Hard.not_isBoldfaceDelta0 {n : ℕ} (hn : 1 ≤ n) {s : Set X}
    (hs : IsBoldfacePi0Hard n s) : ¬ IsBoldfaceDelta0 n s :=
  fun h ↦ hs.not_isBoldfaceSigma0 hn h.isBoldfaceSigma0

/-- For `1 ≤ n`, no boldface $\boldsymbol{\Sigma}^0_n$-hard set in any topological space belongs to
$\boldsymbol{\Delta}^0_n$. -/
theorem IsBoldfaceSigma0Hard.not_isBoldfaceDelta0 {n : ℕ} (hn : 1 ≤ n) {s : Set X}
    (hs : IsBoldfaceSigma0Hard n s) : ¬ IsBoldfaceDelta0 n s :=
  fun h ↦ hs.not_isBoldfacePi0 hn h.isBoldfacePi0

/-- Any $\boldsymbol{\Pi}^0_3$-hard set in an arbitrary topological space is not $G_\delta$. -/
theorem IsBoldfacePi0Hard.not_isGδ {s : Set X} (hs : IsBoldfacePi0Hard 3 s) : ¬ IsGδ s :=
  fun hG ↦ hs.not_isBoldfaceSigma0 (by decide)
    (isBoldfacePi0_two_iff_isGδ.mpr hG).isBoldfaceSigma0_succ

/-- Any $\boldsymbol{\Pi}^0_3$-hard set in a pseudometrizable space is not $F_\sigma$ (a
countable union of closed sets). -/
theorem IsBoldfacePi0Hard.not_exists_isClosed_iUnion
    [_root_.TopologicalSpace.PseudoMetrizableSpace X] {s : Set X} (hs : IsBoldfacePi0Hard 3 s) :
    ¬ (∃ F : ℕ → Set X, (∀ k : ℕ, IsClosed (F k)) ∧ s = ⋃ k : ℕ, F k) :=
  fun hF ↦ hs.not_isBoldfaceSigma0 (by decide)
    (isBoldfaceSigma0_two_iff_exists_isClosed.mpr hF).succ

/-- Any $\boldsymbol{\Pi}^0_3$-hard set in an arbitrary topological space is not a countable
union of $G_\delta$ sets. -/
theorem IsBoldfacePi0Hard.not_exists_isGδ_iUnion {s : Set X} (hs : IsBoldfacePi0Hard 3 s) :
    ¬ (∃ G : ℕ → Set X, (∀ k : ℕ, IsGδ (G k)) ∧ s = ⋃ k : ℕ, G k) := by
  rintro ⟨G, hG, rfl⟩
  exact hs.not_isBoldfaceSigma0 (by decide)
    ⟨G, fun k ↦ (isBoldfacePi0_two_iff_isGδ.mpr (hG k)), rfl⟩

end HardnessAndCompleteness

section EventuallyFalseMatrix

/-- The canonical `∀∃∀` Cantor-matrix set on `ℕ → ℕ → Bool`: matrices whose rows are all
eventually `false`. -/
@[expose] def eventuallyFalseMatrix : Set (ℕ → ℕ → Bool) :=
  {x : ℕ → ℕ → Bool | ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x m n = false}

/-- Definitional unfolding of `eventuallyFalseMatrix`. -/
lemma eventuallyFalseMatrix_def :
    eventuallyFalseMatrix =
      {x : ℕ → ℕ → Bool | ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x m n = false} :=
  rfl

/-- Membership characterization for `eventuallyFalseMatrix`. -/
@[grind =]
lemma mem_eventuallyFalseMatrix_iff {x : ℕ → ℕ → Bool} :
    x ∈ eventuallyFalseMatrix ↔ ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x m n = false :=
  Iff.rfl

/-- Upper bound witness: `{x : ℕ → ℕ → Bool | ∀ m, ∃ N, ∀ n ≥ N, x m n = false}` belongs to
$\boldsymbol{\Pi}^0_3(\mathbb{N} \to \mathbb{N} \to \mathrm{Bool})$. -/
theorem isBoldfacePi0_three_eventuallyFalseMatrix :
    IsBoldfacePi0 3 eventuallyFalseMatrix := by
  have heq : eventuallyFalseMatrix =
      ⋂ m : ℕ, ⋃ N : ℕ, {x : ℕ → ℕ → Bool | ∀ n : ℕ, N ≤ n → x m n = false} := by
    ext x
    simp [mem_eventuallyFalseMatrix_iff]
  rw [heq]
  refine IsBoldfacePi0.iInter_nat fun m ↦ ?_
  refine IsBoldfacePi0.isBoldfaceSigma0_succ ?_
  rw [isBoldfacePi0_compl_iff, isBoldfaceSigma0_two_iff_exists_isClosed]
  refine ⟨fun N ↦ {x : ℕ → ℕ → Bool | ∀ n : ℕ, N ≤ n → x m n = false}, fun N ↦ ?_, rfl⟩
  have hcl : {x : ℕ → ℕ → Bool | ∀ n : ℕ, N ≤ n → x m n = false} =
      ⋂ n : ℕ, ⋂ (_ : N ≤ n), (fun x : ℕ → ℕ → Bool ↦ x m n) ⁻¹' ({false} : Set Bool) := by
    ext x
    simp
  dsimp only
  rw [hcl]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ ?_
  exact (isClosed_discrete _).preimage ((continuous_apply n).comp (continuous_apply m))

/-- Canonical $\boldsymbol{\Sigma}^0_3$ parametrization on Baire space `ℕ → ℕ` via a
`ℕ → ℕ → ℕ → Bool` indicator of coded basic word cylinders. -/
private def sigma03CodeSet (h : ℕ → ℕ → ℕ → Bool) : Set (ℕ → ℕ) :=
  {α : ℕ → ℕ | ∃ k : ℕ, ∀ m : ℕ, ∃ r : ℕ,
    h k m r = true ∧ α ∈ baireWordCylinder (natWordDecode r)}

private lemma isBoldfaceSigma0_three_iff_exists_sigma03CodeSet (A : Set (ℕ → ℕ)) :
    IsBoldfaceSigma0 3 A ↔ ∃ h : ℕ → ℕ → ℕ → Bool, A = sigma03CodeSet h := by
  constructor
  · intro hA
    rcases hA with ⟨G, hG, rfl⟩
    have hG' : ∀ k : ℕ, ∃ V : ℕ → Set (ℕ → ℕ),
        (∀ m : ℕ, IsOpen (V m)) ∧ G k = ⋂ m : ℕ, V m := fun k ↦ by
      have hk : IsBoldfacePi0 2 (G k) := hG k
      rw [isBoldfacePi0_add_two_iff] at hk
      simpa only [zero_add, isBoldfaceSigma0_one_iff] using hk
    choose V hVopen hGV using hG'
    classical
    let h : ℕ → ℕ → ℕ → Bool := fun k m r ↦
      decide (baireWordCylinder (natWordDecode r) ⊆ V k m)
    refine ⟨h, ?_⟩
    ext α
    simp only [Set.mem_iUnion, sigma03CodeSet, Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ ?_
    rw [hGV k, Set.mem_iInter]
    refine forall_congr' fun m ↦ ?_
    constructor
    · intro hα
      obtain ⟨w, hwmem, hwsub⟩ := exists_baireWordCylinder_subset_of_mem_open (hVopen k m) hα
      obtain ⟨r, rfl⟩ := natWordDecode_surjective w
      refine ⟨r, ?_, hwmem⟩
      simp [h, hwsub]
    · rintro ⟨r, hhr, hαr⟩
      simp only [h, decide_eq_true_eq] at hhr
      exact hhr hαr
  · rintro ⟨h, rfl⟩
    have hdec : sigma03CodeSet h =
        ⋃ k : ℕ, ⋂ m : ℕ, ⋃ r : ℕ,
          if h k m r = true then baireWordCylinder (natWordDecode r) else ∅ := by
      ext α
      simp only [sigma03CodeSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      refine exists_congr fun k ↦ forall_congr' fun m ↦ exists_congr fun r ↦ ?_
      by_cases hkmr : h k m r = true <;> simp [hkmr]
    rw [hdec]
    refine IsBoldfaceSigma0.iUnion_nat fun k ↦ ?_
    refine IsBoldfacePi0.isBoldfaceSigma0_succ ?_
    refine IsBoldfacePi0.iInter_nat fun m ↦ ?_
    refine IsBoldfaceSigma0.isBoldfacePi0_succ ?_
    refine IsBoldfaceSigma0.iUnion_nat fun r ↦ ?_
    by_cases hkmr : h k m r = true
    · simp only [hkmr, ↓reduceIte]
      exact isOpen_baireWordCylinder (natWordDecode r)
    · simp only [hkmr]
      exact IsBoldfaceSigma0.empty

/-- `∀∃∀` target set on 3-index Boolean arrays `ℕ → ℕ → ℕ → Bool`. -/
private def triMatrixAllExistsAll : Set (ℕ → ℕ → ℕ → Bool) :=
  {x : ℕ → ℕ → ℕ → Bool | ∀ k : ℕ, ∃ m : ℕ, ∀ r : ℕ, x k m r = false}

/-- Continuous reduction from `(sigma03CodeSet h)ᶜ` to `triMatrixAllExistsAll`. -/
private noncomputable def codeToTriMatrix (h : ℕ → ℕ → ℕ → Bool) (α : ℕ → ℕ)
    (k m r : ℕ) : Bool := by
  classical
  exact decide (h k m r = true ∧
      ∀ i : Fin (natWordDecode r).length, α i.val = (natWordDecode r)[i.val])

private lemma continuous_codeToTriMatrix (h : ℕ → ℕ → ℕ → Bool) :
    Continuous (codeToTriMatrix h) := by
  classical
  refine continuous_pi fun k ↦ continuous_pi fun m ↦ continuous_pi fun r ↦ ?_
  rw [continuous_def]
  intro s _
  rw [isOpen_iff_forall_mem_open]
  intro α₀ hα₀
  let w : List ℕ := natWordDecode r
  let U : Set (ℕ → ℕ) := baireWordCylinder (List.ofFn fun i : Fin w.length ↦ α₀ i.val)
  refine ⟨U, fun α hα ↦ ?_, isOpen_baireWordCylinder _, fun i ↦ by simp⟩
  have hpref : ∀ i : Fin w.length, α i.val = α₀ i.val := fun i ↦ by
    have hi : i.val < (List.ofFn fun j : Fin w.length ↦ α₀ j.val).length := by simp
    have hmem := hα ⟨i.val, hi⟩
    simpa using hmem
  have heq : codeToTriMatrix h α k m r = codeToTriMatrix h α₀ k m r := by
    simp only [codeToTriMatrix]
    have hpref' :
        (∀ i : Fin w.length, α i.val = w[i.val]) ↔ (∀ i : Fin w.length, α₀ i.val = w[i.val]) :=
      forall_congr' fun i ↦ by rw [hpref i]
    exact decide_eq_decide.mpr (and_congr Iff.rfl hpref')
  rw [Set.mem_preimage, heq]
  exact hα₀

private lemma preimage_codeToTriMatrix (h : ℕ → ℕ → ℕ → Bool) :
    codeToTriMatrix h ⁻¹' triMatrixAllExistsAll = (sigma03CodeSet h)ᶜ := by
  classical
  ext α
  simp only [Set.mem_preimage, triMatrixAllExistsAll, Set.mem_compl_iff, sigma03CodeSet,
    Set.mem_ofPred_eq, not_exists, not_forall, not_and]
  refine forall_congr' fun k ↦ exists_congr fun m ↦ forall_congr' fun r ↦ ?_
  rw [codeToTriMatrix, decide_eq_false_iff_not, not_and]
  rfl

/-- Finite-injury witness search: least `m ≤ bound` such that `x k m r = false` for all
`r ≤ bound`. -/
private def injuryWitness (x : ℕ → ℕ → ℕ → Bool) (k bound : ℕ) : Option ℕ :=
  (List.range (bound + 1)).find? fun m ↦
    (List.range (bound + 1)).all fun r ↦ !x k m r

private lemma injuryWitness_eq_some_iff {x : ℕ → ℕ → ℕ → Bool} {k bound m : ℕ} :
    injuryWitness x k bound = some m ↔
      m ≤ bound ∧ (∀ r ≤ bound, x k m r = false) ∧
        ∀ m' < m, ∃ r ≤ bound, x k m' r = true := by
  rw [injuryWitness, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hpred, i, hi, him, hmin⟩
    simp only [List.length_range] at hi
    simp only [List.getElem_range] at him
    subst him
    simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true'] at hpred
    refine ⟨Nat.lt_succ_iff.mp hi, hpred, fun m' hm' ↦ ?_⟩
    have hfalse := hmin m' hm'
    rw [List.getElem_range] at hfalse
    by_contra hnot
    push Not at hnot
    have htrue : ((List.range (bound + 1)).all fun r ↦ !x k m' r) = true := by
      simpa [List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true'] using
        fun r hr ↦ Bool.eq_false_of_not_eq_true (hnot r hr)
    rw [htrue] at hfalse
    simp at hfalse
  · rintro ⟨hm_le, hfalse, hmin⟩
    refine ⟨?_, m, by simp [Nat.lt_succ_iff.mpr hm_le], List.getElem_range _, fun j hj ↦ ?_⟩
    · simpa [List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true'] using hfalse
    · rw [List.getElem_range]
      obtain ⟨r, hr, hrtrue⟩ := hmin j hj
      by_contra hnot
      have htrue : ((List.range (bound + 1)).all fun r ↦ !x k j r) = true :=
        Bool.eq_true_of_not_eq_false (by simpa using hnot)
      simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true'] at htrue
      have hrfalse := htrue r hr
      rw [hrfalse] at hrtrue
      cases hrtrue

/-- Finite-injury continuous reduction from `triMatrixAllExistsAll` to
`eventuallyFalseMatrix`. -/
private def triMatrixToCantor (x : ℕ → ℕ → ℕ → Bool) (k n : ℕ) : Bool :=
  decide (injuryWitness x k (n + 1) ≠ injuryWitness x k n ∨ (injuryWitness x k n).isNone)

private lemma injuryWitness_congr {x y : ℕ → ℕ → ℕ → Bool} {k bound : ℕ}
    (hxy : ∀ m ≤ bound, ∀ r ≤ bound, x k m r = y k m r) :
    injuryWitness x k bound = injuryWitness y k bound := by
  simp only [injuryWitness]
  refine List.find?_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ bound := Nat.lt_succ_iff.mp (List.mem_range.mp hm)
  have hall : (List.range (bound + 1)).all (fun r ↦ !x k m r) =
      (List.range (bound + 1)).all (fun r ↦ !y k m r) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true']
    refine forall_congr' fun r ↦ imp_congr_right fun hr ↦ ?_
    rw [hxy m hm_le r hr]
  rw [hall]

private lemma continuous_triMatrixToCantor : Continuous triMatrixToCantor := by
  refine continuous_pi fun k ↦ continuous_pi fun n ↦ ?_
  rw [continuous_def]
  intro s _
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  let U : Set (ℕ → ℕ → ℕ → Bool) :=
    ⋂ m ∈ (Finset.range (n + 2) : Set ℕ),
      ⋂ r ∈ (Finset.range (n + 2) : Set ℕ),
        (fun x : ℕ → ℕ → ℕ → Bool ↦ x k m r) ⁻¹' {x₀ k m r}
  have hU_open : IsOpen U :=
    (Finset.finite_toSet _).isOpen_biInter fun m _ ↦
      (Finset.finite_toSet _).isOpen_biInter fun r _ ↦
        (isOpen_discrete {x₀ k m r}).preimage
          (((continuous_apply (A := fun _ : ℕ ↦ Bool) r).comp
            (continuous_apply (A := fun _ : ℕ ↦ ℕ → Bool) m)).comp
            (continuous_apply (A := fun _ : ℕ ↦ ℕ → ℕ → Bool) k))
  have hx₀U : x₀ ∈ U := by
    simp [U]
  refine ⟨U, fun x hx ↦ ?_, hU_open, hx₀U⟩
  have hx' : ∀ m ≤ n + 1, ∀ r ≤ n + 1, x k m r = x₀ k m r := fun m hm r hr ↦ by
    simp only [U, Set.mem_iInter, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff,
      Set.mem_preimage, Set.mem_singleton_iff] at hx
    exact hx m hm r hr
  have hw1 : injuryWitness x k (n + 1) = injuryWitness x₀ k (n + 1) :=
    injuryWitness_congr hx'
  have hw0 : injuryWitness x k n = injuryWitness x₀ k n :=
    injuryWitness_congr fun m hm r hr ↦
      hx' m (hm.trans (Nat.le_succ n)) r (hr.trans (Nat.le_succ n))
  have heq : triMatrixToCantor x k n = triMatrixToCantor x₀ k n := by
    simp [triMatrixToCantor, hw1, hw0]
  rw [Set.mem_preimage, heq]
  exact hx₀

private lemma preimage_triMatrixToCantor :
    triMatrixToCantor ⁻¹' eventuallyFalseMatrix = triMatrixAllExistsAll := by
  ext x
  simp only [Set.mem_preimage, mem_eventuallyFalseMatrix_iff, triMatrixAllExistsAll,
    Set.mem_ofPred_eq]
  refine forall_congr' fun k ↦ ?_
  constructor
  · intro ⟨N, hN⟩
    have hstable : ∀ n ≥ N,
        injuryWitness x k (n + 1) = injuryWitness x k n ∧ (injuryWitness x k n).isSome := by
      intro n hn
      have hfalse := hN n hn
      simp only [triMatrixToCantor, decide_eq_false_iff_not, not_or, not_ne_iff,
        Option.isNone_iff_eq_none] at hfalse
      exact ⟨hfalse.1, Option.isSome_iff_ne_none.mpr hfalse.2⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hstable N le_rfl).2
    refine ⟨m, fun r ↦ ?_⟩
    have hconst : ∀ d : ℕ, injuryWitness x k (N + d) = some m := by
      intro d
      induction d with
      | zero => exact hm
      | succ d ih =>
        rw [← Nat.add_assoc, (hstable (N + d) (Nat.le_add_right N d)).1, ih]
    have hbound : injuryWitness x k (N + r) = some m := hconst r
    exact (injuryWitness_eq_some_iff.mp hbound).2.1 r (Nat.le_add_left r N)
  · rintro ⟨m, hm⟩
    classical
    have hex : ∃ m : ℕ, ∀ r : ℕ, x k m r = false := ⟨m, hm⟩
    let m₀ : ℕ := Nat.find hex
    have hm₀ : ∀ r : ℕ, x k m₀ r = false := Nat.find_spec hex
    have hmin : ∀ m' < m₀, ∃ r : ℕ, x k m' r = true := fun m' hm' ↦ by
      have hnot : ¬ ∀ r : ℕ, x k m' r = false := Nat.find_min hex hm'
      push Not at hnot
      rcases hnot with ⟨r, hr⟩
      exact ⟨r, Bool.eq_true_of_not_eq_false hr⟩
    choose r_wit hr_wit using hmin
    let fsup : ℕ → ℕ := fun m' ↦ if h : m' < m₀ then r_wit m' h else 0
    let M : ℕ := m₀ + (Finset.range m₀).sup fsup
    refine ⟨M, fun n hn ↦ ?_⟩
    have hwit : ∀ t ≥ M, injuryWitness x k t = some m₀ := by
      intro t ht
      rw [injuryWitness_eq_some_iff]
      refine ⟨by omega, fun r _ ↦ hm₀ r, fun m' hm' ↦ ?_⟩
      refine ⟨r_wit m' hm', ?_, hr_wit m' hm'⟩
      have hsup : fsup m' ≤ (Finset.range m₀).sup fsup :=
        Finset.le_sup (Finset.mem_range.mpr hm')
      have hfsup : fsup m' = r_wit m' hm' := dite_eq_left hm'
      rw [← hfsup]
      exact hsup.trans (Nat.le_add_left _ m₀ |>.trans ht)
    have hn1 := hwit (n + 1) (hn.trans (Nat.le_succ n))
    have hn0 := hwit n hn
    simp [triMatrixToCantor, hn1, hn0]

/-- The Cantor-matrix set `eventuallyFalseMatrix` is boldface $\boldsymbol{\Pi}^0_3$-hard in
`ℕ → ℕ → Bool`: every $\boldsymbol{\Pi}^0_3$ subset of Baire space `ℕ → ℕ` is Wadge reducible
to `eventuallyFalseMatrix`. -/
theorem isBoldfacePi0Hard_three_eventuallyFalseMatrix :
    IsBoldfacePi0Hard 3 eventuallyFalseMatrix := by
  intro A hA
  obtain ⟨h, hh⟩ :=
    (isBoldfaceSigma0_three_iff_exists_sigma03CodeSet Aᶜ).mp hA.isBoldfaceSigma0_compl
  have hAeq : (sigma03CodeSet h)ᶜ = A := by
    rw [← hh, compl_compl]
  have h1 : WadgeReducible A triMatrixAllExistsAll :=
    ⟨codeToTriMatrix h, continuous_codeToTriMatrix h, (preimage_codeToTriMatrix h).trans hAeq⟩
  have h2 : WadgeReducible triMatrixAllExistsAll eventuallyFalseMatrix :=
    ⟨triMatrixToCantor, continuous_triMatrixToCantor, preimage_triMatrixToCantor⟩
  exact h1.trans h2

/-- The Cantor-matrix set `eventuallyFalseMatrix` is boldface $\boldsymbol{\Pi}^0_3$-complete in
`ℕ → ℕ → Bool`. -/
theorem isBoldfacePi0Complete_three_eventuallyFalseMatrix :
    IsBoldfacePi0Complete 3 eventuallyFalseMatrix :=
  ⟨isBoldfacePi0_three_eventuallyFalseMatrix, isBoldfacePi0Hard_three_eventuallyFalseMatrix⟩

/-- Non-vacuity negative witness: `Set.univ` is not $\boldsymbol{\Pi}^0_n$-hard on any space. -/
theorem not_isBoldfacePi0Hard_univ {X : Type*} [TopologicalSpace X] (n : ℕ) :
    ¬ IsBoldfacePi0Hard n (Set.univ : Set X) := by
  intro h
  obtain ⟨f, _, hf⟩ := h ∅ IsBoldfacePi0.empty
  have hmem : (fun _ : ℕ ↦ 0) ∈ (∅ : Set (ℕ → ℕ)) := by
    rw [← hf]
    exact Set.mem_univ _
  exact hmem

/-- Non-vacuity negative witness: `∅` is not $\boldsymbol{\Pi}^0_n$-hard on any space. -/
theorem not_isBoldfacePi0Hard_empty {X : Type*} [TopologicalSpace X] (n : ℕ) :
    ¬ IsBoldfacePi0Hard n (∅ : Set X) := by
  intro h
  obtain ⟨f, _, hf⟩ := h Set.univ IsBoldfacePi0.univ
  have hmem : (fun _ : ℕ ↦ 0) ∈ f ⁻¹' (∅ : Set X) := by
    rw [hf]
    exact Set.mem_univ _
  exact hmem

/-- Non-vacuity negative witness: `Set.univ` is not $\boldsymbol{\Sigma}^0_n$-hard on any space. -/
theorem not_isBoldfaceSigma0Hard_univ {X : Type*} [TopologicalSpace X] (n : ℕ) :
    ¬ IsBoldfaceSigma0Hard n (Set.univ : Set X) := by
  intro h
  obtain ⟨f, _, hf⟩ := h ∅ IsBoldfaceSigma0.empty
  have hmem : (fun _ : ℕ ↦ 0) ∈ (∅ : Set (ℕ → ℕ)) := by
    rw [← hf]
    exact Set.mem_univ _
  exact hmem

/-- Non-vacuity negative witness: `∅` is not $\boldsymbol{\Sigma}^0_n$-hard on any space. -/
theorem not_isBoldfaceSigma0Hard_empty {X : Type*} [TopologicalSpace X] (n : ℕ) :
    ¬ IsBoldfaceSigma0Hard n (∅ : Set X) := by
  intro h
  obtain ⟨f, _, hf⟩ := h Set.univ IsBoldfaceSigma0.univ
  have hmem : (fun _ : ℕ ↦ 0) ∈ f ⁻¹' (∅ : Set X) := by
    rw [hf]
    exact Set.mem_univ _
  exact hmem

/-- Dual completeness witness: the complement `eventuallyFalseMatrixᶜ` is
$\boldsymbol{\Sigma}^0_3$-complete in `ℕ → ℕ → Bool`. -/
theorem isBoldfaceSigma0Complete_three_compl_eventuallyFalseMatrix :
    IsBoldfaceSigma0Complete 3 eventuallyFalseMatrixᶜ :=
  isBoldfaceSigma0Complete_compl_iff.mpr isBoldfacePi0Complete_three_eventuallyFalseMatrix

/-- Negative membership witness: `eventuallyFalseMatrixᶜ` does not belong to
$\boldsymbol{\Pi}^0_3$. -/
theorem not_isBoldfacePi0_three_compl_eventuallyFalseMatrix :
    ¬ IsBoldfacePi0 3 eventuallyFalseMatrixᶜ :=
  isBoldfaceSigma0Complete_three_compl_eventuallyFalseMatrix.isBoldfaceSigma0Hard.not_isBoldfacePi0
    (by decide)

end EventuallyFalseMatrix

end PaperLib.Descriptive
