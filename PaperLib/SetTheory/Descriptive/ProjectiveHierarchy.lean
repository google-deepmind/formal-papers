module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Boldface Projective Hierarchy, Baire Homeomorphisms, and $\boldsymbol{\Delta}^1_2$-Measurability

This module develops the boldface projective hierarchy ($\boldsymbol{\Sigma}^1_n$,
$\boldsymbol{\Pi}^1_n$, $\boldsymbol{\Delta}^1_n$) on topological spaces, canonical Baire space
homeomorphisms (`baireProdHomeomorph`, `bairePiHomeomorph`), projective
closure under continuous preimages, countable lattice operations, and Polish quantification,
inclusions from the finite boldface Borel hierarchy (`BorelHierarchy`), and the graph and preimage
closure theorems for $\boldsymbol{\Delta}^1_n$- and $\boldsymbol{\Delta}^1_2$-measurable maps.

## Main declarations

- `Descriptive.IsProjectiveSigma`, `Descriptive.IsProjectivePi`, `Descriptive.IsProjectiveDelta`,
  `Descriptive.isProjectiveSigma_one_iff_analyticSet`: boldface projective pointclasses and Polish
  analytic equivalence.
- `Descriptive.baireProdHomeomorph`, `Descriptive.bairePiHomeomorph`: canonical Baire space
  product and countable-power homeomorphisms.
- `Descriptive.IsProjectiveSigma.preimage`, `Descriptive.IsProjectivePi.preimage`,
  `Descriptive.IsProjectiveDelta.preimage`, `Descriptive.IsProjectiveSigma.iUnion`,
  `Descriptive.IsProjectiveSigma.iInter`, `Descriptive.IsProjectivePi.iUnion`,
  `Descriptive.IsProjectivePi.iInter`, `Descriptive.IsProjectiveDelta.iUnion`,
  `Descriptive.IsProjectiveDelta.iInter`, `Descriptive.IsProjectiveSigma.fst_image`,
  `Descriptive.IsProjectivePi.setOf_forall`, `Descriptive.IsProjectiveSigma.fst_image_of_polish`,
  `Descriptive.IsProjectivePi.setOf_forall_of_polish`: preimage, countable lattice, and quantifier
  closures.
- `Descriptive.projectiveDeltaMeasurableSpace`,
  `Descriptive.sigmaAlgebraGeneratedByProjectiveSigma`, `Descriptive.IsProjectiveDeltaMeasurable`,
  `Descriptive.IsDelta12Measurable`,
  `Descriptive.IsDelta12Measurable.of_generateFrom_isProjectiveSigma_one`,
  `Descriptive.IsDelta12Measurable.isProjectiveDelta_two_graph`,
  `Descriptive.IsProjectiveSigma.preimage_of_isDelta12Measurable`,
  `Descriptive.IsProjectivePi.preimage_of_isDelta12Measurable`,
  `Descriptive.IsProjectiveDelta.preimage_of_isDelta12Measurable`: projective $\sigma$-algebras,
  $\boldsymbol{\Delta}^1_2$-measurable maps, generator criterion, graph theorem, and preimage
  closure.
-/

@[expose] public section

open Function MeasureTheory Set TopologicalSpace

namespace Descriptive

open PaperLib.Descriptive

section ProjectiveDefs

/- `IsProjectiveSigma` quantifies over `{X : Type u}` within a fixed universe `u` because its
recursive step replaces `X : Type u` by `X × (ℕ → ℕ) : Type u`. -/
universe u

/-- The boldface projective pointclass $\boldsymbol{\Sigma}^1_n(X)$ (`Descriptive.IsProjectiveSigma
n A`) on a topological space `X`, defined recursively by projections along Baire space `ℕ → ℕ`. -/
def IsProjectiveSigma : ∀ (_ : ℕ) {X : Type u} [TopologicalSpace X], Set X → Prop
  | 0, X, _, A => ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ A = Prod.fst '' F
  | 1, X, _, A => ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ A = Prod.fst '' F
  | n + 2, X, _, A =>
    ∃ B : Set (X × (ℕ → ℕ)), IsProjectiveSigma (n + 1) Bᶜ ∧ A = Prod.fst '' B

/-- The boldface projective pointclass $\boldsymbol{\Pi}^1_n(X)$ (`Descriptive.IsProjectivePi n A`),
consisting of subsets whose complements belong to $\boldsymbol{\Sigma}^1_n(X)$. -/
def IsProjectivePi (n : ℕ) {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  IsProjectiveSigma n Aᶜ

/-- The ambiguous boldface projective pointclass $\boldsymbol{\Delta}^1_n(X)$
(`Descriptive.IsProjectiveDelta n A`), equal to $\boldsymbol{\Sigma}^1_n(X) \cap
\boldsymbol{\Pi}^1_n(X)$. -/
def IsProjectiveDelta (n : ℕ) {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  IsProjectiveSigma n A ∧ IsProjectivePi n A

variable {X : Type u} [TopologicalSpace X]

lemma isProjectivePi_def (n : ℕ) (A : Set X) : IsProjectivePi n A = IsProjectiveSigma n Aᶜ := rfl

lemma isProjectiveDelta_def (n : ℕ) (A : Set X) :
    IsProjectiveDelta n A = (IsProjectiveSigma n A ∧ IsProjectivePi n A) := rfl

@[simp, grind =] lemma isProjectiveSigma_zero_iff {A : Set X} :
    IsProjectiveSigma 0 A ↔ ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ A = Prod.fst '' F := Iff.rfl

@[simp, grind =] lemma isProjectiveSigma_one_iff {A : Set X} :
    IsProjectiveSigma 1 A ↔ ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ A = Prod.fst '' F := Iff.rfl

/-- Existential quantifier characterization of $\boldsymbol{\Sigma}^1_1(X)$. -/
lemma isProjectiveSigma_one_iff_setOf_exists {A : Set X} :
    IsProjectiveSigma 1 A ↔
      ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ A = {x : X | ∃ α : ℕ → ℕ, (x, α) ∈ F} := by
  simp only [isProjectiveSigma_one_iff]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  simp [Set.ext_iff]

@[grind =] lemma isProjectivePi_iff {n : ℕ} {A : Set X} :
    IsProjectivePi n A ↔ IsProjectiveSigma n Aᶜ := Iff.rfl

@[grind =] lemma isProjectiveDelta_iff {n : ℕ} {A : Set X} :
    IsProjectiveDelta n A ↔ IsProjectiveSigma n A ∧ IsProjectivePi n A := Iff.rfl

lemma IsProjectiveDelta.isProjectiveSigma {n : ℕ} {A : Set X} (hA : IsProjectiveDelta n A) :
    IsProjectiveSigma n A := hA.1

lemma IsProjectiveDelta.isProjectivePi {n : ℕ} {A : Set X} (hA : IsProjectiveDelta n A) :
    IsProjectivePi n A := hA.2

@[simp, grind =] lemma isProjectiveSigma_add_two_iff {n : ℕ} {A : Set X} :
    IsProjectiveSigma (n + 2) A ↔
      ∃ B : Set (X × (ℕ → ℕ)), IsProjectivePi (n + 1) B ∧ A = Prod.fst '' B := Iff.rfl

/-- Recursive projection characterization of $\boldsymbol{\Sigma}^1_{n + 1}(X)$ for `1 ≤ n`. -/
lemma isProjectiveSigma_succ_iff {n : ℕ} (hn : 1 ≤ n) {A : Set X} :
    IsProjectiveSigma (n + 1) A ↔
      ∃ B : Set (X × (ℕ → ℕ)), IsProjectivePi n B ∧ A = Prod.fst '' B := by
  cases n with | zero => omega | succ _ => rfl

/-- Universal quantifier characterization of $\boldsymbol{\Pi}^1_{n + 1}(X)$ for `1 ≤ n`. -/
lemma isProjectivePi_succ_iff {n : ℕ} (hn : 1 ≤ n) {A : Set X} :
    IsProjectivePi (n + 1) A ↔
      ∃ B : Set (X × (ℕ → ℕ)),
        IsProjectiveSigma n B ∧ A = {x : X | ∀ α : ℕ → ℕ, (x, α) ∈ B} := by
  rw [isProjectivePi_iff, isProjectiveSigma_succ_iff hn]
  refine ⟨fun ⟨B, hB, hA⟩ ↦ ⟨Bᶜ, hB, ?_⟩,
    fun ⟨B, hB, hA⟩ ↦ ⟨Bᶜ, by rwa [isProjectivePi_iff, compl_compl], by subst hA; ext x; simp⟩⟩
  rw [← compl_compl A, hA]; ext x; simp

@[simp, grind =] lemma isProjectivePi_compl_iff {n : ℕ} {A : Set X} :
    IsProjectivePi n Aᶜ ↔ IsProjectiveSigma n A := by rw [isProjectivePi_iff, compl_compl]

@[simp, grind =] lemma isProjectiveSigma_compl_iff {n : ℕ} {A : Set X} :
    IsProjectiveSigma n Aᶜ ↔ IsProjectivePi n A := Iff.rfl

lemma isProjectiveSigma_iff_isProjectivePi_compl {n : ℕ} {A : Set X} :
    IsProjectiveSigma n A ↔ IsProjectivePi n Aᶜ := isProjectivePi_compl_iff.symm

lemma IsProjectiveSigma.isProjectivePi_compl {n : ℕ} {A : Set X} (hA : IsProjectiveSigma n A) :
    IsProjectivePi n Aᶜ := isProjectivePi_compl_iff.mpr hA

lemma IsProjectivePi.isProjectiveSigma_compl {n : ℕ} {A : Set X} (hA : IsProjectivePi n A) :
    IsProjectiveSigma n Aᶜ := hA

lemma IsProjectiveDelta.compl {n : ℕ} {A : Set X} (hA : IsProjectiveDelta n A) :
    IsProjectiveDelta n Aᶜ := ⟨hA.2, isProjectivePi_compl_iff.mpr hA.1⟩

@[simp, grind =] lemma isProjectiveDelta_compl_iff {n : ℕ} {A : Set X} :
    IsProjectiveDelta n Aᶜ ↔ IsProjectiveDelta n A :=
  ⟨fun h ↦ compl_compl A ▸ h.compl, IsProjectiveDelta.compl⟩

/-- In a Polish space `X`, every $\boldsymbol{\Sigma}^1_1$ subset is analytic
(`MeasureTheory.AnalyticSet`). -/
theorem IsProjectiveSigma.analyticSet [PolishSpace X] {A : Set X} (hA : IsProjectiveSigma 1 A) :
    AnalyticSet A := by
  rcases hA with ⟨F, hF, rfl⟩
  exact hF.analyticSet.image_of_continuous continuous_fst

/-- In a Hausdorff space `X`, every analytic set (`MeasureTheory.AnalyticSet`) belongs to
$\boldsymbol{\Sigma}^1_1(X)$. -/
theorem _root_.MeasureTheory.AnalyticSet.isProjectiveSigma_one [T2Space X] {A : Set X}
    (hA : AnalyticSet A) : IsProjectiveSigma 1 A := by
  obtain ⟨Y, _, _, f, hf, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hA
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨∅, isClosed_empty, by rw [range_eq_empty, image_empty]⟩
  · obtain ⟨g, hg, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
    refine ⟨{p : X × (ℕ → ℕ) | f (g p.2) = p.1},
      isClosed_eq ((hf.comp hg).comp continuous_snd) continuous_fst, ?_⟩
    ext x
    simp only [mem_range, mem_image, Prod.exists, mem_ofPred_eq]
    exact ⟨fun ⟨y, hy⟩ ↦ by obtain ⟨α, rfl⟩ := hsurj y; exact ⟨x, α, hy, rfl⟩,
      fun ⟨_, α, hα, hEq⟩ ↦ ⟨g α, hEq ▸ hα⟩⟩

/-- **Equivalence of $\boldsymbol{\Sigma}^1_1$ and `MeasureTheory.AnalyticSet` on Polish spaces**:
for a subset `A` of a Polish space `X`, `IsProjectiveSigma 1 A` holds if and only if `AnalyticSet A`
holds. -/
theorem isProjectiveSigma_one_iff_analyticSet [PolishSpace X] {A : Set X} :
    IsProjectiveSigma 1 A ↔ AnalyticSet A :=
  ⟨IsProjectiveSigma.analyticSet, AnalyticSet.isProjectiveSigma_one⟩

end ProjectiveDefs

section BaireHomeomorphisms

/-- Canonical binary product homeomorphism `(ℕ → ℕ) × (ℕ → ℕ) ≃ₜ (ℕ → ℕ)` on Baire space defined
coordinatewise via `Nat.pair` and `Nat.unpair`. -/
def baireProdHomeomorph : (ℕ → ℕ) × (ℕ → ℕ) ≃ₜ (ℕ → ℕ) where
  toFun p n := Nat.pair (p.1 n) (p.2 n)
  invFun γ := (fun n ↦ (Nat.unpair (γ n)).1, fun n ↦ (Nat.unpair (γ n)).2)
  left_inv p := by ext n <;> simp [Nat.unpair_pair]
  right_inv γ := by ext n; exact Nat.pair_unpair (γ n)
  continuous_toFun := by
    refine continuous_pi fun n ↦ ?_
    have hpair : Continuous (fun q : ℕ × ℕ ↦ Nat.pair q.1 q.2) := continuous_of_discreteTopology
    have hcoord : Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ (p.1 n, p.2 n)) :=
      ((continuous_apply n).comp continuous_fst).prodMk ((continuous_apply n).comp continuous_snd)
    exact hpair.comp hcoord
  continuous_invFun := by
    have h₁ : Continuous (fun k : ℕ ↦ (Nat.unpair k).1) := continuous_of_discreteTopology
    have h₂ : Continuous (fun k : ℕ ↦ (Nat.unpair k).2) := continuous_of_discreteTopology
    exact (continuous_pi fun n ↦ h₁.comp (continuous_apply n)).prodMk
      (continuous_pi fun n ↦ h₂.comp (continuous_apply n))

lemma baireProdHomeomorph_def (p : (ℕ → ℕ) × (ℕ → ℕ)) :
    baireProdHomeomorph p = fun n ↦ Nat.pair (p.1 n) (p.2 n) := rfl

@[simp, grind =] lemma baireProdHomeomorph_apply (p : (ℕ → ℕ) × (ℕ → ℕ)) (n : ℕ) :
    baireProdHomeomorph p n = Nat.pair (p.1 n) (p.2 n) := rfl

@[simp, grind =] lemma baireProdHomeomorph_symm_apply_fst (γ : ℕ → ℕ) (n : ℕ) :
    (baireProdHomeomorph.symm γ).1 n = (Nat.unpair (γ n)).1 := rfl

@[simp, grind =] lemma baireProdHomeomorph_symm_apply_snd (γ : ℕ → ℕ) (n : ℕ) :
    (baireProdHomeomorph.symm γ).2 n = (Nat.unpair (γ n)).2 := rfl

/-- Canonical countable power homeomorphism `(ℕ → ℕ → ℕ) ≃ₜ (ℕ → ℕ)` on Baire space via Cantor
pairing on the two index coordinates. -/
def bairePiHomeomorph : (ℕ → ℕ → ℕ) ≃ₜ (ℕ → ℕ) where
  toFun f n := f (Nat.unpair n).1 (Nat.unpair n).2
  invFun γ i j := γ (Nat.pair i j)
  left_inv f := by ext i j; simp [Nat.unpair_pair]
  right_inv γ := by ext n; simp [Nat.pair_unpair]
  continuous_toFun := continuous_pi fun n ↦
    (continuous_apply (Nat.unpair n).2).comp (continuous_apply (Nat.unpair n).1)
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (Nat.pair i j)

lemma bairePiHomeomorph_def (f : ℕ → ℕ → ℕ) :
    bairePiHomeomorph f = fun n ↦ f (Nat.unpair n).1 (Nat.unpair n).2 := rfl

@[simp, grind =] lemma bairePiHomeomorph_apply (f : ℕ → ℕ → ℕ) (n : ℕ) :
    bairePiHomeomorph f n = f (Nat.unpair n).1 (Nat.unpair n).2 := rfl

@[simp, grind =] lemma bairePiHomeomorph_symm_apply (γ : ℕ → ℕ) (i j : ℕ) :
    bairePiHomeomorph.symm γ i j = γ (Nat.pair i j) := rfl

end BaireHomeomorphisms

section PreimageAndLevelInclusions

universe u v

variable {X : Type u} {Y : Type v}

private lemma preimage_fst_image_eq {α : Type*} (f : X → Y) (B : Set (Y × α)) :
    f ⁻¹' (Prod.fst '' B) = Prod.fst '' (Prod.map f id ⁻¹' B) := by ext x; simp [mem_image]

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Closure of $\boldsymbol{\Sigma}^1_n$ under continuous preimages across universes. -/
theorem IsProjectiveSigma.preimage {f : X → Y} (hf : Continuous f) {n : ℕ} {B : Set Y}
    (hB : IsProjectiveSigma n B) : IsProjectiveSigma n (f ⁻¹' B) := by
  induction n generalizing X Y f B with
  | zero =>
    rcases hB with ⟨F, hF, rfl⟩
    exact ⟨Prod.map f id ⁻¹' F, hF.preimage (hf.prodMap continuous_id), preimage_fst_image_eq f F⟩
  | succ m ih =>
    cases m with
    | zero =>
      rcases hB with ⟨F, hF, rfl⟩
      exact ⟨Prod.map f id ⁻¹' F, hF.preimage (hf.prodMap continuous_id), preimage_fst_image_eq f F⟩
    | succ _ =>
      rcases hB with ⟨C, hC, rfl⟩
      refine ⟨Prod.map f id ⁻¹' C, ?_, preimage_fst_image_eq f C⟩
      rw [← preimage_compl]
      exact ih (hf.prodMap continuous_id) hC

/-- Closure of $\boldsymbol{\Pi}^1_n$ under continuous preimages across universes. -/
theorem IsProjectivePi.preimage {f : X → Y} (hf : Continuous f) {n : ℕ} {B : Set Y}
    (hB : IsProjectivePi n B) : IsProjectivePi n (f ⁻¹' B) := by
  rw [isProjectivePi_iff, ← preimage_compl]
  exact IsProjectiveSigma.preimage hf hB

/-- Closure of $\boldsymbol{\Delta}^1_n$ under continuous preimages across universes. -/
theorem IsProjectiveDelta.preimage {f : X → Y} (hf : Continuous f) {n : ℕ} {B : Set Y}
    (hB : IsProjectiveDelta n B) : IsProjectiveDelta n (f ⁻¹' B) :=
  ⟨hB.1.preimage hf, hB.2.preimage hf⟩

@[simp, grind =]
theorem _root_.Homeomorph.isProjectiveSigma_preimage_iff (e : X ≃ₜ Y) {n : ℕ} {B : Set Y} :
    IsProjectiveSigma n (e ⁻¹' B) ↔ IsProjectiveSigma n B :=
  ⟨fun h ↦ by simpa [← preimage_comp, e.self_comp_symm] using h.preimage e.symm.continuous,
    fun h ↦ h.preimage e.continuous⟩

@[simp, grind =]
theorem _root_.Homeomorph.isProjectivePi_preimage_iff (e : X ≃ₜ Y) {n : ℕ} {B : Set Y} :
    IsProjectivePi n (e ⁻¹' B) ↔ IsProjectivePi n B := by
  rw [isProjectivePi_iff, isProjectivePi_iff, ← preimage_compl, e.isProjectiveSigma_preimage_iff]

@[simp, grind =]
theorem _root_.Homeomorph.isProjectiveDelta_preimage_iff (e : X ≃ₜ Y) {n : ℕ} {B : Set Y} :
    IsProjectiveDelta n (e ⁻¹' B) ↔ IsProjectiveDelta n B := by
  rw [isProjectiveDelta_iff, isProjectiveDelta_iff, e.isProjectiveSigma_preimage_iff,
    e.isProjectivePi_preimage_iff]

/-- Unconditional cross-level inclusion $\boldsymbol{\Pi}^1_n(X) \subseteq
\boldsymbol{\Sigma}^1_{n + 1}(X)$ for `1 ≤ n`. -/
theorem IsProjectivePi.isProjectiveSigma_succ {n : ℕ} (hn : 1 ≤ n) {A : Set X}
    (hA : IsProjectivePi n A) : IsProjectiveSigma (n + 1) A := by
  rw [isProjectiveSigma_succ_iff hn]
  exact ⟨Prod.fst ⁻¹' A, hA.preimage continuous_fst, (Prod.fst_surjective.image_preimage A).symm⟩

/-- Unconditional cross-level inclusion $\boldsymbol{\Sigma}^1_n(X) \subseteq
\boldsymbol{\Pi}^1_{n + 1}(X)$ for `1 ≤ n`. -/
theorem IsProjectiveSigma.isProjectivePi_succ {n : ℕ} (hn : 1 ≤ n) {A : Set X}
    (hA : IsProjectiveSigma n A) : IsProjectivePi (n + 1) A :=
  hA.isProjectivePi_compl.isProjectiveSigma_succ hn

/-- Unconditional level inclusion $\boldsymbol{\Delta}^1_n(X) \subseteq
\boldsymbol{\Delta}^1_{n + 1}(X)$ on any topological space `X`. -/
theorem IsProjectiveDelta.mono_succ {n : ℕ} {A : Set X} (hA : IsProjectiveDelta n A) :
    IsProjectiveDelta (n + 1) A := by
  cases n with
  | zero => exact hA
  | succ m =>
    exact ⟨hA.2.isProjectiveSigma_succ (Nat.succ_pos m),
      hA.1.isProjectivePi_succ (Nat.succ_pos m)⟩

/-- Cumulative monotonicity of $\boldsymbol{\Delta}^1_n(X)$ in `n`. -/
theorem IsProjectiveDelta.mono {m n : ℕ} (hmn : m ≤ n) {A : Set X} (hA : IsProjectiveDelta m A) :
    IsProjectiveDelta n A := by
  induction hmn with | refl => exact hA | step _ ih => exact ih.mono_succ

/-- Every closed subset `F ⊆ X` belongs to $\boldsymbol{\Sigma}^1_1(X)$. -/
theorem _root_.IsClosed.isProjectiveSigma_one {F : Set X} (hF : IsClosed F) :
    IsProjectiveSigma 1 F :=
  ⟨F ×ˢ univ, hF.prod isClosed_univ, (fst_image_prod F univ_nonempty).symm⟩

/-- Every open subset `U ⊆ X` belongs to $\boldsymbol{\Pi}^1_1(X)$. -/
theorem _root_.IsOpen.isProjectivePi_one {U : Set X} (hU : IsOpen U) :
    IsProjectivePi 1 U :=
  hU.isClosed_compl.isProjectiveSigma_one

/-- Every clopen subset `A ⊆ X` belongs to $\boldsymbol{\Delta}^1_n(X)$ for all `n : ℕ`. -/
theorem _root_.IsClopen.isProjectiveDelta {A : Set X} (hA : IsClopen A) (n : ℕ) :
    IsProjectiveDelta n A := by
  have h0 : IsProjectiveDelta 0 A :=
    ⟨hA.isClosed.isProjectiveSigma_one, hA.isOpen.isProjectivePi_one⟩
  exact h0.mono (Nat.zero_le n)

@[simp, grind .] lemma IsProjectiveDelta.empty (n : ℕ) : IsProjectiveDelta n (∅ : Set X) :=
  isClopen_empty.isProjectiveDelta n

@[simp, grind .] lemma IsProjectiveDelta.univ (n : ℕ) : IsProjectiveDelta n (univ : Set X) :=
  isClopen_univ.isProjectiveDelta n

@[simp, grind .] lemma IsProjectiveSigma.empty (n : ℕ) : IsProjectiveSigma n (∅ : Set X) :=
  (IsProjectiveDelta.empty n).1

@[simp, grind .] lemma IsProjectiveSigma.univ (n : ℕ) : IsProjectiveSigma n (univ : Set X) :=
  (IsProjectiveDelta.univ n).1

@[simp, grind .] lemma IsProjectivePi.empty (n : ℕ) : IsProjectivePi n (∅ : Set X) :=
  (IsProjectiveDelta.empty n).2

@[simp, grind .] lemma IsProjectivePi.univ (n : ℕ) : IsProjectivePi n (univ : Set X) :=
  (IsProjectiveDelta.univ n).2

/-- Every countable union of closed subsets ($F_\sigma$ set) belongs to
$\boldsymbol{\Sigma}^1_1(X)$ on any topological space `X`. -/
theorem isProjectiveSigma_one_iUnion_of_isClosed (F : ℕ → Set X) (hF : ∀ k, IsClosed (F k)) :
    IsProjectiveSigma 1 (⋃ k, F k) := by
  let C : Set (X × (ℕ → ℕ)) := ⋂ k : ℕ, (univ ×ˢ {α : ℕ → ℕ | α 0 = k}ᶜ) ∪ (F k ×ˢ univ)
  have hC : IsClosed C := isClosed_iInter fun k ↦
    (isClosed_univ.prod ((isOpen_discrete ({k} : Set ℕ)).preimage
      (continuous_apply 0 : Continuous fun α : ℕ → ℕ ↦ α 0)).isClosed_compl).union
      ((hF k).prod isClosed_univ)
  refine ⟨C, hC, ?_⟩
  ext x
  simp only [C, mem_iUnion, mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_iInter,
    mem_union, mem_prod, mem_univ, true_and, and_true, mem_compl_iff, mem_ofPred_eq]
  refine ⟨fun ⟨k, hxk⟩ ↦ ⟨fun _ ↦ k, fun j ↦ ?_⟩, fun ⟨α, hα⟩ ↦ ⟨α 0, ?_⟩⟩
  · obtain rfl | hne := eq_or_ne k j
    · exact Or.inr hxk
    · exact Or.inl hne
  · exact (hα (α 0)).resolve_left (not_not.mpr rfl)

/-- In a perfectly normal space, every open set belongs to $\boldsymbol{\Sigma}^1_1(X)$. -/
theorem _root_.IsOpen.isProjectiveSigma_one [PerfectlyNormalSpace X] {U : Set X} (hU : IsOpen U) :
    IsProjectiveSigma 1 U := by
  obtain ⟨V, hV, hUc⟩ := isGδ_iff_eq_iInter_nat.mp hU.isClosed_compl.isGδ
  have hU_eq : U = ⋃ k, (V k)ᶜ := by rw [← compl_compl U, hUc, compl_iInter]
  rw [hU_eq]
  exact isProjectiveSigma_one_iUnion_of_isClosed (fun k ↦ (V k)ᶜ) fun k ↦ (hV k).isClosed_compl

/-- In a perfectly normal space, every closed set belongs to $\boldsymbol{\Pi}^1_1(X)$. -/
theorem _root_.IsClosed.isProjectivePi_one [PerfectlyNormalSpace X] {F : Set X} (hF : IsClosed F) :
    IsProjectivePi 1 F := hF.isOpen_compl.isProjectiveSigma_one

/-- In a perfectly normal space, every open set belongs to $\boldsymbol{\Delta}^1_1(X)$. -/
theorem _root_.IsOpen.isProjectiveDelta_one [PerfectlyNormalSpace X] {U : Set X} (hU : IsOpen U) :
    IsProjectiveDelta 1 U := ⟨hU.isProjectiveSigma_one, hU.isProjectivePi_one⟩

/-- In a perfectly normal space, every closed set belongs to $\boldsymbol{\Delta}^1_1(X)$. -/
theorem _root_.IsClosed.isProjectiveDelta_one [PerfectlyNormalSpace X] {F : Set X}
    (hF : IsClosed F) : IsProjectiveDelta 1 F := ⟨hF.isProjectiveSigma_one, hF.isProjectivePi_one⟩

/-- In a pseudometrizable space, $\boldsymbol{\Sigma}^1_n(X) \subseteq
\boldsymbol{\Sigma}^1_{n + 1}(X)$ for all `n : ℕ`. -/
theorem IsProjectiveSigma.mono_succ [PseudoMetrizableSpace X] {n : ℕ} {A : Set X}
    (hA : IsProjectiveSigma n A) : IsProjectiveSigma (n + 1) A := by
  induction n generalizing X A with
  | zero => exact hA
  | succ m ih =>
    cases m with
    | zero => rcases hA with ⟨F, hF, rfl⟩; exact ⟨F, hF.isProjectivePi_one, rfl⟩
    | succ _ => rcases hA with ⟨B, hB, rfl⟩; exact ⟨B, ih hB, rfl⟩

/-- In a pseudometrizable space, $\boldsymbol{\Pi}^1_n(X) \subseteq
\boldsymbol{\Pi}^1_{n + 1}(X)$ for all `n : ℕ`. -/
theorem IsProjectivePi.mono_succ [PseudoMetrizableSpace X] {n : ℕ} {A : Set X}
    (hA : IsProjectivePi n A) : IsProjectivePi (n + 1) A :=
  IsProjectiveSigma.mono_succ hA

/-- Cumulative monotonicity of $\boldsymbol{\Sigma}^1_n(X)$ on pseudometrizable spaces. -/
theorem IsProjectiveSigma.mono [PseudoMetrizableSpace X] {m n : ℕ} (hmn : m ≤ n) {A : Set X}
    (hA : IsProjectiveSigma m A) : IsProjectiveSigma n A := by
  induction hmn with | refl => exact hA | step _ ih => exact ih.mono_succ

/-- Cumulative monotonicity of $\boldsymbol{\Pi}^1_n(X)$ on pseudometrizable spaces. -/
theorem IsProjectivePi.mono [PseudoMetrizableSpace X] {m n : ℕ} (hmn : m ≤ n) {A : Set X}
    (hA : IsProjectivePi m A) : IsProjectivePi n A :=
  IsProjectiveSigma.mono hmn hA

/-- In a pseudometrizable space, $\boldsymbol{\Sigma}^1_n(X) \subseteq
\boldsymbol{\Delta}^1_{n + 1}(X)$ for `1 ≤ n`. -/
theorem IsProjectiveSigma.isProjectiveDelta_succ [PseudoMetrizableSpace X] {n : ℕ} (hn : 1 ≤ n)
    {A : Set X} (hA : IsProjectiveSigma n A) : IsProjectiveDelta (n + 1) A :=
  ⟨hA.mono_succ, hA.isProjectivePi_succ hn⟩

/-- In a pseudometrizable space, $\boldsymbol{\Pi}^1_n(X) \subseteq
\boldsymbol{\Delta}^1_{n + 1}(X)$ for `1 ≤ n`. -/
theorem IsProjectivePi.isProjectiveDelta_succ [PseudoMetrizableSpace X] {n : ℕ} (hn : 1 ≤ n)
    {A : Set X} (hA : IsProjectivePi n A) : IsProjectiveDelta (n + 1) A :=
  ⟨hA.isProjectiveSigma_succ hn, hA.mono_succ⟩

end PreimageAndLevelInclusions

section CountableAndQuantifierClosures

universe u

variable {X P : Type u}

private lemma fst_image_fst_image_eq (C : Set ((X × (ℕ → ℕ)) × (ℕ → ℕ))) :
    Prod.fst '' (Prod.fst '' C) =
      Prod.fst ''
        ((fun p : X × (ℕ → ℕ) ↦
          ((p.1, (baireProdHomeomorph.symm p.2).1), (baireProdHomeomorph.symm p.2).2)) ⁻¹' C) := by
  ext x
  simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage]
  exact ⟨fun ⟨α, β, hC⟩ ↦ ⟨baireProdHomeomorph (α, β), by simpa using hC⟩,
    fun ⟨γ, hC⟩ ↦ ⟨(baireProdHomeomorph.symm γ).1, (baireProdHomeomorph.symm γ).2, hC⟩⟩

private lemma iInter_fst_image_eq_fst_image_iInter (F : ℕ → Set (X × (ℕ → ℕ))) :
    (⋂ k : ℕ, Prod.fst '' F k) =
      Prod.fst ''
        (⋂ k : ℕ, (fun p : X × (ℕ → ℕ) ↦ (p.1, bairePiHomeomorph.symm p.2 k)) ⁻¹' F k) := by
  ext x
  simp only [mem_iInter, mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage]
  refine ⟨fun h ↦ ?_, fun ⟨γ, hγ⟩ k ↦ ⟨bairePiHomeomorph.symm γ k, hγ k⟩⟩
  choose f hf using h
  exact ⟨bairePiHomeomorph f, fun k ↦ by simpa using hf k⟩

variable [TopologicalSpace X] [TopologicalSpace P]

/-- Closure of $\boldsymbol{\Sigma}^1_n$ under projection along Baire space `ℕ → ℕ`. -/
theorem IsProjectiveSigma.fst_image {n : ℕ} {B : Set (X × (ℕ → ℕ))}
    (hB : IsProjectiveSigma n B) : IsProjectiveSigma n (Prod.fst '' B) := by
  have hf : Continuous (fun p : X × (ℕ → ℕ) ↦
      ((p.1, (baireProdHomeomorph.symm p.2).1), (baireProdHomeomorph.symm p.2).2)) :=
    (continuous_fst.prodMk
      (continuous_fst.comp (baireProdHomeomorph.symm.continuous.comp continuous_snd))).prodMk
      (continuous_snd.comp (baireProdHomeomorph.symm.continuous.comp continuous_snd))
  cases n with
  | zero => rcases hB with ⟨F, hF, rfl⟩; exact ⟨_, hF.preimage hf, fst_image_fst_image_eq F⟩
  | succ m =>
    cases m with
    | zero => rcases hB with ⟨F, hF, rfl⟩; exact ⟨_, hF.preimage hf, fst_image_fst_image_eq F⟩
    | succ _ =>
      rcases hB with ⟨C, hC, rfl⟩
      exact ⟨_, IsProjectivePi.preimage hf hC, fst_image_fst_image_eq C⟩

/-- Closure of $\boldsymbol{\Pi}^1_n$ under universal quantification over Baire space `ℕ → ℕ`. -/
theorem IsProjectivePi.setOf_forall {n : ℕ} {B : Set (X × (ℕ → ℕ))}
    (hB : IsProjectivePi n B) : IsProjectivePi n {x : X | ∀ α : ℕ → ℕ, (x, α) ∈ B} := by
  rw [isProjectivePi_iff]
  have hcompl : {x : X | ∀ α : ℕ → ℕ, (x, α) ∈ B}ᶜ = Prod.fst '' Bᶜ := by ext x; simp
  rw [hcompl]; exact IsProjectiveSigma.fst_image hB

private lemma isProjectiveSigma_iUnion_or_iInter_nat (n : ℕ) (b : Bool) :
    ∀ {Y : Type u} [TopologicalSpace Y] (A : ℕ → Set Y),
      (∀ k, IsProjectiveSigma n (A k)) →
        IsProjectiveSigma n (Bool.recOn b (⋂ k, A k) (⋃ k, A k)) := by
  induction n generalizing b with
  | zero =>
    cases b
    · intro Y _ A hA
      choose F hF hAF using hA
      refine ⟨⋂ k : ℕ, (fun p : Y × (ℕ → ℕ) ↦ (p.1, bairePiHomeomorph.symm p.2 k)) ⁻¹' F k, ?_, ?_⟩
      · exact isClosed_iInter fun k ↦ (hF k).preimage (continuous_fst.prodMk
          ((continuous_apply k).comp (bairePiHomeomorph.symm.continuous.comp continuous_snd)))
      · rw [iInter_congr hAF, iInter_fst_image_eq_fst_image_iInter]
    · intro Y _ A hA
      choose F hF hAF using hA
      have hproj : IsProjectiveSigma 0 (Prod.fst '' (⋃ k, F k)) :=
        (isProjectiveSigma_one_iUnion_of_isClosed F hF).fst_image
      rwa [image_iUnion, ← iUnion_congr hAF] at hproj
  | succ m ih =>
    cases m with
    | zero => exact ih b
    | succ _ =>
      cases b
      · intro Y _ A hA
        choose B hB hAB using hA
        refine ⟨⋂ j : ℕ, (fun p : Y × (ℕ → ℕ) ↦ (p.1, bairePiHomeomorph.symm p.2 j)) ⁻¹' B j,
          ?_, ?_⟩
        · rw [compl_iInter]
          refine ih true _ fun j ↦ IsProjectiveSigma.preimage (continuous_fst.prodMk
            ((continuous_apply j).comp (bairePiHomeomorph.symm.continuous.comp continuous_snd)))
            (hB j)
        · rw [iInter_congr hAB, iInter_fst_image_eq_fst_image_iInter]
      · intro Y _ A hA
        choose B hB hAB using hA
        refine ⟨⋃ j, B j, ?_, ?_⟩
        · rw [compl_iUnion]; exact ih false (fun j ↦ (B j)ᶜ) hB
        · rw [image_iUnion, iUnion_congr hAB]

theorem IsProjectiveSigma.iUnion_nat {n : ℕ} {A : ℕ → Set X}
    (hA : ∀ k, IsProjectiveSigma n (A k)) : IsProjectiveSigma n (⋃ k, A k) :=
  isProjectiveSigma_iUnion_or_iInter_nat n true A hA

/-- Closure of $\boldsymbol{\Sigma}^1_n(X)$ under countable unions over any `[Countable ι]`. -/
theorem IsProjectiveSigma.iUnion {ι : Sort*} [Countable ι] {n : ℕ} {A : ι → Set X}
    (hA : ∀ i, IsProjectiveSigma n (A i)) : IsProjectiveSigma n (⋃ i, A i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    rw [← hf.iUnion_comp]; exact IsProjectiveSigma.iUnion_nat fun k ↦ hA (f k)

theorem IsProjectiveSigma.union {n : ℕ} {A B : Set X}
    (hA : IsProjectiveSigma n A) (hB : IsProjectiveSigma n B) : IsProjectiveSigma n (A ∪ B) := by
  rw [union_eq_iUnion]; exact IsProjectiveSigma.iUnion (Bool.forall_bool.mpr ⟨hB, hA⟩)

theorem IsProjectiveSigma.iInter_nat {n : ℕ} {A : ℕ → Set X}
    (hA : ∀ k, IsProjectiveSigma n (A k)) : IsProjectiveSigma n (⋂ k, A k) :=
  isProjectiveSigma_iUnion_or_iInter_nat n false A hA

/-- Closure of $\boldsymbol{\Sigma}^1_n(X)$ under countable intersections over `[Countable ι]`. -/
theorem IsProjectiveSigma.iInter {ι : Sort*} [Countable ι] {n : ℕ} {A : ι → Set X}
    (hA : ∀ i, IsProjectiveSigma n (A i)) : IsProjectiveSigma n (⋂ i, A i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    rw [← hf.iInter_comp]; exact IsProjectiveSigma.iInter_nat fun k ↦ hA (f k)

theorem IsProjectiveSigma.inter {n : ℕ} {A B : Set X}
    (hA : IsProjectiveSigma n A) (hB : IsProjectiveSigma n B) : IsProjectiveSigma n (A ∩ B) := by
  rw [inter_eq_iInter]; exact IsProjectiveSigma.iInter (Bool.forall_bool.mpr ⟨hB, hA⟩)

theorem IsProjectivePi.iUnion_nat {n : ℕ} {A : ℕ → Set X}
    (hA : ∀ k, IsProjectivePi n (A k)) : IsProjectivePi n (⋃ k, A k) := by
  rw [isProjectivePi_iff, compl_iUnion]; exact IsProjectiveSigma.iInter_nat hA

/-- Closure of $\boldsymbol{\Pi}^1_n(X)$ under countable unions over `[Countable ι]`. -/
theorem IsProjectivePi.iUnion {ι : Sort*} [Countable ι] {n : ℕ} {A : ι → Set X}
    (hA : ∀ i, IsProjectivePi n (A i)) : IsProjectivePi n (⋃ i, A i) := by
  rw [isProjectivePi_iff, compl_iUnion]; exact IsProjectiveSigma.iInter hA

theorem IsProjectivePi.union {n : ℕ} {A B : Set X}
    (hA : IsProjectivePi n A) (hB : IsProjectivePi n B) : IsProjectivePi n (A ∪ B) := by
  rw [isProjectivePi_iff, compl_union]; exact IsProjectiveSigma.inter hA hB

theorem IsProjectivePi.iInter_nat {n : ℕ} {A : ℕ → Set X}
    (hA : ∀ k, IsProjectivePi n (A k)) : IsProjectivePi n (⋂ k, A k) := by
  rw [isProjectivePi_iff, compl_iInter]; exact IsProjectiveSigma.iUnion_nat hA

/-- Closure of $\boldsymbol{\Pi}^1_n(X)$ under countable intersections over `[Countable ι]`. -/
theorem IsProjectivePi.iInter {ι : Sort*} [Countable ι] {n : ℕ} {A : ι → Set X}
    (hA : ∀ i, IsProjectivePi n (A i)) : IsProjectivePi n (⋂ i, A i) := by
  rw [isProjectivePi_iff, compl_iInter]; exact IsProjectiveSigma.iUnion hA

theorem IsProjectivePi.inter {n : ℕ} {A B : Set X}
    (hA : IsProjectivePi n A) (hB : IsProjectivePi n B) : IsProjectivePi n (A ∩ B) := by
  rw [isProjectivePi_iff, compl_inter]; exact IsProjectiveSigma.union hA hB

theorem IsProjectiveDelta.iUnion_nat {n : ℕ} {A : ℕ → Set X}
    (hA : ∀ k, IsProjectiveDelta n (A k)) : IsProjectiveDelta n (⋃ k, A k) :=
  ⟨IsProjectiveSigma.iUnion_nat fun k ↦ (hA k).1, IsProjectivePi.iUnion_nat fun k ↦ (hA k).2⟩

/-- Closure of $\boldsymbol{\Delta}^1_n(X)$ under countable unions over `[Countable ι]`. -/
theorem IsProjectiveDelta.iUnion {ι : Sort*} [Countable ι] {n : ℕ} {A : ι → Set X}
    (hA : ∀ i, IsProjectiveDelta n (A i)) : IsProjectiveDelta n (⋃ i, A i) :=
  ⟨IsProjectiveSigma.iUnion fun i ↦ (hA i).1, IsProjectivePi.iUnion fun i ↦ (hA i).2⟩

theorem IsProjectiveDelta.union {n : ℕ} {A B : Set X}
    (hA : IsProjectiveDelta n A) (hB : IsProjectiveDelta n B) : IsProjectiveDelta n (A ∪ B) :=
  ⟨hA.1.union hB.1, hA.2.union hB.2⟩

theorem IsProjectiveDelta.iInter_nat {n : ℕ} {A : ℕ → Set X}
    (hA : ∀ k, IsProjectiveDelta n (A k)) : IsProjectiveDelta n (⋂ k, A k) :=
  ⟨IsProjectiveSigma.iInter_nat fun k ↦ (hA k).1, IsProjectivePi.iInter_nat fun k ↦ (hA k).2⟩

/-- Closure of $\boldsymbol{\Delta}^1_n(X)$ under countable intersections over `[Countable ι]`. -/
theorem IsProjectiveDelta.iInter {ι : Sort*} [Countable ι] {n : ℕ} {A : ι → Set X}
    (hA : ∀ i, IsProjectiveDelta n (A i)) : IsProjectiveDelta n (⋂ i, A i) :=
  ⟨IsProjectiveSigma.iInter fun i ↦ (hA i).1, IsProjectivePi.iInter fun i ↦ (hA i).2⟩

theorem IsProjectiveDelta.inter {n : ℕ} {A B : Set X}
    (hA : IsProjectiveDelta n A) (hB : IsProjectiveDelta n B) : IsProjectiveDelta n (A ∩ B) :=
  ⟨hA.1.inter hB.1, hA.2.inter hB.2⟩

/-- Polish existential projection closure for $\boldsymbol{\Sigma}^1_n$: if `P` is a Polish space
and `B` lies in $\boldsymbol{\Sigma}^1_n(X \times P)$, then `Prod.fst '' B` lies in
$\boldsymbol{\Sigma}^1_n(X)$. -/
theorem IsProjectiveSigma.fst_image_of_polish [PolishSpace P] {n : ℕ} {B : Set (X × P)}
    (hB : IsProjectiveSigma n B) : IsProjectiveSigma n (Prod.fst '' B) := by
  rcases isEmpty_or_nonempty P with hP | hP
  · simp [eq_empty_of_isEmpty B]
  · obtain ⟨g, hg_cont, hg_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective P
    have heq : Prod.fst '' B = Prod.fst '' (Prod.map (id : X → X) g ⁻¹' B) := by
      ext x
      simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage,
        Prod.map_apply, id_eq]
      exact ⟨fun ⟨y, hy⟩ ↦ by obtain ⟨α, rfl⟩ := hg_surj y; exact ⟨α, hy⟩,
        fun ⟨α, hα⟩ ↦ ⟨g α, hα⟩⟩
    rw [heq]
    exact (hB.preimage (continuous_id.prodMap hg_cont)).fst_image

/-- Polish existential quantifier closure for $\boldsymbol{\Sigma}^1_n$. -/
theorem IsProjectiveSigma.setOf_exists_of_polish [PolishSpace P] {n : ℕ} {B : Set (X × P)}
    (hB : IsProjectiveSigma n B) : IsProjectiveSigma n {x : X | ∃ y : P, (x, y) ∈ B} := by
  have heq : {x : X | ∃ y : P, (x, y) ∈ B} = Prod.fst '' B := by ext x; simp
  rw [heq]; exact hB.fst_image_of_polish

/-- Polish universal quantifier closure for $\boldsymbol{\Pi}^1_n$. -/
theorem IsProjectivePi.setOf_forall_of_polish [PolishSpace P] {n : ℕ} {B : Set (X × P)}
    (hB : IsProjectivePi n B) : IsProjectivePi n {x : X | ∀ y : P, (x, y) ∈ B} := by
  rw [isProjectivePi_iff]
  have hcompl : {x : X | ∀ y : P, (x, y) ∈ B}ᶜ = Prod.fst '' Bᶜ := by ext x; simp
  rw [hcompl]; exact IsProjectiveSigma.fst_image_of_polish hB

end CountableAndQuantifierClosures

section SigmaAlgebrasAndBorelInclusions

universe u

/-- The $\sigma$-algebra on `X` whose measurable sets are the $\boldsymbol{\Delta}^1_n$ subsets of
`X`. -/
@[instance_reducible]
def projectiveDeltaMeasurableSpace (n : ℕ) (X : Type u) [TopologicalSpace X] :
    MeasurableSpace X where
  MeasurableSet' := IsProjectiveDelta n
  measurableSet_empty := IsProjectiveDelta.empty n
  measurableSet_compl _ hA := hA.compl
  measurableSet_iUnion _ hA := IsProjectiveDelta.iUnion_nat hA

/-- The $\sigma$-algebra on `X` generated by the pointclass $\boldsymbol{\Sigma}^1_n(X)$. -/
@[instance_reducible]
def sigmaAlgebraGeneratedByProjectiveSigma (n : ℕ) (X : Type u) [TopologicalSpace X] :
    MeasurableSpace X :=
  MeasurableSpace.generateFrom {A : Set X | IsProjectiveSigma n A}

lemma sigmaAlgebraGeneratedByProjectiveSigma_def (n : ℕ) (X : Type u) [TopologicalSpace X] :
    sigmaAlgebraGeneratedByProjectiveSigma n X =
      MeasurableSpace.generateFrom {A : Set X | IsProjectiveSigma n A} := rfl

variable {X : Type u} [TopologicalSpace X]

@[simp, grind =_] lemma measurableSet_projectiveDeltaMeasurableSpace_iff {n : ℕ} {A : Set X} :
    @MeasurableSet X (projectiveDeltaMeasurableSpace n X) A ↔ IsProjectiveDelta n A := Iff.rfl

/-- In a perfectly normal space, the Borel $\sigma$-algebra is contained in
`projectiveDeltaMeasurableSpace 1 X`. -/
theorem borel_le_projectiveDeltaMeasurableSpace_one [PerfectlyNormalSpace X] :
    borel X ≤ projectiveDeltaMeasurableSpace 1 X :=
  MeasurableSpace.generateFrom_le fun _ hU ↦ hU.isProjectiveDelta_one

/-- In a perfectly normal space with its Borel $\sigma$-algebra, every Borel subset belongs to
$\boldsymbol{\Delta}^1_1(X)$. -/
theorem _root_.MeasurableSet.isProjectiveDelta_one [PerfectlyNormalSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : MeasurableSet A) :
    IsProjectiveDelta 1 A := by
  rw [BorelSpace.measurable_eq (α := X)] at hA
  exact borel_le_projectiveDeltaMeasurableSpace_one A hA

/-- In a perfectly normal space, every Borel subset belongs to $\boldsymbol{\Delta}^1_n(X)$ for all
`n : ℕ`. -/
theorem _root_.MeasurableSet.isProjectiveDelta [PerfectlyNormalSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    IsProjectiveDelta n A := by
  have h0 : IsProjectiveDelta 0 A := hA.isProjectiveDelta_one
  exact h0.mono (Nat.zero_le n)

/-- In a pseudometrizable space, $\sigma(\boldsymbol{\Sigma}^1_n(X))$ is contained in the
$\boldsymbol{\Delta}^1_{n + 1}(X)$ $\sigma$-algebra for `1 ≤ n`. -/
theorem sigmaAlgebraGeneratedByProjectiveSigma_le_projectiveDeltaMeasurableSpace
    [PseudoMetrizableSpace X] {n : ℕ} (hn : 1 ≤ n) :
    sigmaAlgebraGeneratedByProjectiveSigma n X ≤ projectiveDeltaMeasurableSpace (n + 1) X :=
  MeasurableSpace.generateFrom_le fun _ hA ↦ hA.isProjectiveDelta_succ hn

end SigmaAlgebrasAndBorelInclusions

section ProjectiveDeltaMeasurable

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map `f : X → Y` between topological spaces is **$\boldsymbol{\Delta}^1_n$-measurable**
(`Descriptive.IsProjectiveDeltaMeasurable n f`) if `f ⁻¹' B` belongs to $\boldsymbol{\Delta}^1_n(X)$
for every Borel subset `B ⊆ Y` (`@MeasurableSet Y (borel Y) B`). -/
def IsProjectiveDeltaMeasurable (n : ℕ) (f : X → Y) : Prop :=
  ∀ B : Set Y, @MeasurableSet Y (borel Y) B → IsProjectiveDelta n (f ⁻¹' B)

lemma isProjectiveDeltaMeasurable_def (n : ℕ) (f : X → Y) :
    IsProjectiveDeltaMeasurable n f =
      ∀ B : Set Y, @MeasurableSet Y (borel Y) B → IsProjectiveDelta n (f ⁻¹' B) := rfl

@[simp, grind =] lemma isProjectiveDeltaMeasurable_iff {n : ℕ} {f : X → Y} :
    IsProjectiveDeltaMeasurable n f ↔
      ∀ B : Set Y, @MeasurableSet Y (borel Y) B → IsProjectiveDelta n (f ⁻¹' B) := Iff.rfl

/-- A map `f : X → Y` between topological spaces is **$\boldsymbol{\Delta}^1_2$-measurable**
(`Descriptive.IsDelta12Measurable f`) if `f ⁻¹' B` belongs to $\boldsymbol{\Delta}^1_2(X)$ for every
Borel subset `B ⊆ Y`. -/
def IsDelta12Measurable (f : X → Y) : Prop :=
  IsProjectiveDeltaMeasurable 2 f

lemma isDelta12Measurable_def (f : X → Y) :
    IsDelta12Measurable f = IsProjectiveDeltaMeasurable 2 f := rfl

@[simp, grind =] lemma isDelta12Measurable_iff {f : X → Y} :
    IsDelta12Measurable f ↔
      ∀ B : Set Y, @MeasurableSet Y (borel Y) B → IsProjectiveDelta 2 (f ⁻¹' B) := Iff.rfl

/-- Monotonicity of `IsProjectiveDeltaMeasurable` in the level `n`. -/
lemma IsProjectiveDeltaMeasurable.mono {m n : ℕ} (hmn : m ≤ n) {f : X → Y}
    (hf : IsProjectiveDeltaMeasurable m f) : IsProjectiveDeltaMeasurable n f :=
  fun B hB ↦ (hf B hB).mono hmn

/-- Preimage of a Borel measurable set under a $\boldsymbol{\Delta}^1_n$-measurable map into a
`[BorelSpace Y]`. -/
lemma IsProjectiveDeltaMeasurable.isProjectiveDelta_preimage [MeasurableSpace Y] [BorelSpace Y]
    {n : ℕ} {f : X → Y} (hf : IsProjectiveDeltaMeasurable n f) {B : Set Y} (hB : MeasurableSet B) :
    IsProjectiveDelta n (f ⁻¹' B) := by
  rw [BorelSpace.measurable_eq (α := Y)] at hB; exact hf B hB

/-- Every continuous map into a perfectly normal space is $\boldsymbol{\Delta}^1_n$-measurable. -/
lemma _root_.Continuous.isProjectiveDeltaMeasurable [PerfectlyNormalSpace Y] (n : ℕ) {f : X → Y}
    (hf : Continuous f) : IsProjectiveDeltaMeasurable n f := by
  intro B hB
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  exact (hB.isProjectiveDelta n).preimage hf

/-- Every continuous map into a perfectly normal space is $\boldsymbol{\Delta}^1_2$-measurable. -/
lemma _root_.Continuous.isDelta12Measurable [PerfectlyNormalSpace Y] {f : X → Y}
    (hf : Continuous f) : IsDelta12Measurable f :=
  hf.isProjectiveDeltaMeasurable 2

/-- Generator criterion for $\boldsymbol{\Delta}^1_n$-measurability from a Borel-generating family
`S`. -/
theorem IsProjectiveDeltaMeasurable.of_generateFrom {n : ℕ} {f : X → Y} {S : Set (Set Y)}
    (hgen : borel Y ≤ MeasurableSpace.generateFrom S)
    (hS : ∀ U ∈ S, IsProjectiveDelta n (f ⁻¹' U)) :
    IsProjectiveDeltaMeasurable n f := by
  have hle : borel Y ≤ (projectiveDeltaMeasurableSpace n X).map f :=
    hgen.trans (MeasurableSpace.generateFrom_le hS)
  exact fun B hB ↦ hle B hB

/-- **Generator criterion for $\boldsymbol{\Delta}^1_2$-measurability from $\boldsymbol{\Sigma}^1_1$
preimages**: if `X` is pseudometrizable, `S` generates `borel Y`, and `f ⁻¹' U` is
$\boldsymbol{\Sigma}^1_1(X)$ for every `U ∈ S`, then `f` is $\boldsymbol{\Delta}^1_2$-measurable. -/
theorem IsDelta12Measurable.of_generateFrom_isProjectiveSigma_one [PseudoMetrizableSpace X]
    {f : X → Y} {S : Set (Set Y)} (hgen : borel Y ≤ MeasurableSpace.generateFrom S)
    (hS : ∀ U ∈ S, IsProjectiveSigma 1 (f ⁻¹' U)) :
    IsDelta12Measurable f := by
  have hle : borel Y ≤ (sigmaAlgebraGeneratedByProjectiveSigma 1 X).map f :=
    hgen.trans (MeasurableSpace.generateFrom_le fun U hU ↦
      MeasurableSpace.measurableSet_generateFrom (hS U hU))
  exact fun B hB ↦
    sigmaAlgebraGeneratedByProjectiveSigma_le_projectiveDeltaMeasurableSpace le_rfl (f ⁻¹' B)
      (hle B hB)

end ProjectiveDeltaMeasurable

section GraphAndPreimageClosure

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- General graph theorem: if `Y` is a second-countable perfectly normal `T₀` space and `f : X → Y`
is $\boldsymbol{\Delta}^1_n$-measurable, then `{p : X × Y | f p.1 = p.2}` belongs to
$\boldsymbol{\Delta}^1_n(X \times Y)$. -/
theorem IsProjectiveDeltaMeasurable.isProjectiveDelta_graph
    [SecondCountableTopology Y] [T0Space Y] [PerfectlyNormalSpace Y] {n : ℕ} {f : X → Y}
    (hf : IsProjectiveDeltaMeasurable n f) :
    IsProjectiveDelta n {p : X × Y | f p.1 = p.2} := by
  let B := countableBasis Y
  have _ : Countable B := (countable_countableBasis Y).to_subtype
  have hBbasis : IsTopologicalBasis B := isBasis_countableBasis Y
  have hgraph : {p : X × Y | f p.1 = p.2} =
      ⋂ U : B,
        ((Prod.fst ⁻¹' (f ⁻¹' (U : Set Y))ᶜ) ∪ (Prod.snd ⁻¹' (U : Set Y))) ∩
        ((Prod.fst ⁻¹' (f ⁻¹' (U : Set Y))) ∪ (Prod.snd ⁻¹' (U : Set Y)ᶜ)) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_union, mem_preimage, mem_compl_iff]
    rw [← inseparable_iff_eq, hBbasis.inseparable_iff]
    exact ⟨fun h ⟨U, hU⟩ ↦ by have := h U hU; tauto, fun h U hU ↦ by have := h ⟨U, hU⟩; tauto⟩
  rw [hgraph]
  refine IsProjectiveDelta.iInter fun U ↦ ?_
  have hU_open : IsOpen (U : Set Y) := hBbasis.isOpen U.property
  have hfU : IsProjectiveDelta n (f ⁻¹' (U : Set Y)) :=
    hf (U : Set Y) (MeasurableSpace.measurableSet_generateFrom hU_open)
  have hU_delta : IsProjectiveDelta n (U : Set Y) := by
    have h0 : IsProjectiveDelta 0 (U : Set Y) := hU_open.isProjectiveDelta_one
    exact h0.mono (Nat.zero_le n)
  exact ((hfU.compl.preimage continuous_fst).union (hU_delta.preimage continuous_snd)).inter
    ((hfU.preimage continuous_fst).union (hU_delta.compl.preimage continuous_snd))

/-- **Graph theorem for $\boldsymbol{\Delta}^1_2$-measurable maps into Polish spaces**: if `Y` is a
Polish space and `f : X → Y` is $\boldsymbol{\Delta}^1_2$-measurable, then `{p : X × Y | f p.1 =
p.2}` belongs to $\boldsymbol{\Delta}^1_2(X \times Y)$. -/
theorem IsDelta12Measurable.isProjectiveDelta_two_graph [PolishSpace Y] {f : X → Y}
    (hf : IsDelta12Measurable f) : IsProjectiveDelta 2 {p : X × Y | f p.1 = p.2} :=
  IsProjectiveDeltaMeasurable.isProjectiveDelta_graph hf

/-- Preimage closure of $\boldsymbol{\Sigma}^1_n$ under $\boldsymbol{\Delta}^1_n$-measurable maps
into Polish spaces. -/
theorem IsProjectiveSigma.preimage_of_isProjectiveDeltaMeasurable [PolishSpace Y] {n : ℕ}
    {f : X → Y} (hf : IsProjectiveDeltaMeasurable n f) {A : Set Y} (hA : IsProjectiveSigma n A) :
    IsProjectiveSigma n (f ⁻¹' A) := by
  have hpre : f ⁻¹' A =
      {x : X | ∃ y : Y, (x, y) ∈ {p : X × Y | f p.1 = p.2} ∩ (Prod.snd ⁻¹' A)} := by
    ext x; simp
  rw [hpre]
  exact (hf.isProjectiveDelta_graph.1.inter (hA.preimage continuous_snd)).setOf_exists_of_polish

/-- Preimage closure of $\boldsymbol{\Pi}^1_n$ under $\boldsymbol{\Delta}^1_n$-measurable maps into
Polish spaces. -/
theorem IsProjectivePi.preimage_of_isProjectiveDeltaMeasurable [PolishSpace Y] {n : ℕ}
    {f : X → Y} (hf : IsProjectiveDeltaMeasurable n f) {A : Set Y} (hA : IsProjectivePi n A) :
    IsProjectivePi n (f ⁻¹' A) := by
  rw [isProjectivePi_iff, ← preimage_compl]
  exact IsProjectiveSigma.preimage_of_isProjectiveDeltaMeasurable hf hA

/-- Preimage closure of $\boldsymbol{\Delta}^1_n$ under $\boldsymbol{\Delta}^1_n$-measurable maps
into Polish spaces. -/
theorem IsProjectiveDelta.preimage_of_isProjectiveDeltaMeasurable [PolishSpace Y] {n : ℕ}
    {f : X → Y} (hf : IsProjectiveDeltaMeasurable n f) {A : Set Y} (hA : IsProjectiveDelta n A) :
    IsProjectiveDelta n (f ⁻¹' A) :=
  ⟨hA.1.preimage_of_isProjectiveDeltaMeasurable hf, hA.2.preimage_of_isProjectiveDeltaMeasurable hf⟩

/-- Preimage closure of $\boldsymbol{\Sigma}^1_2$ under $\boldsymbol{\Delta}^1_2$-measurable
maps. -/
theorem IsProjectiveSigma.preimage_of_isDelta12Measurable [PolishSpace Y] {f : X → Y}
    (hf : IsDelta12Measurable f) {A : Set Y} (hA : IsProjectiveSigma 2 A) :
    IsProjectiveSigma 2 (f ⁻¹' A) := hA.preimage_of_isProjectiveDeltaMeasurable hf

/-- Preimage closure of $\boldsymbol{\Pi}^1_2$ under $\boldsymbol{\Delta}^1_2$-measurable maps. -/
theorem IsProjectivePi.preimage_of_isDelta12Measurable [PolishSpace Y] {f : X → Y}
    (hf : IsDelta12Measurable f) {A : Set Y} (hA : IsProjectivePi 2 A) :
    IsProjectivePi 2 (f ⁻¹' A) := hA.preimage_of_isProjectiveDeltaMeasurable hf

/-- Preimage closure of $\boldsymbol{\Delta}^1_2$ under $\boldsymbol{\Delta}^1_2$-measurable
maps. -/
theorem IsProjectiveDelta.preimage_of_isDelta12Measurable [PolishSpace Y] {f : X → Y}
    (hf : IsDelta12Measurable f) {A : Set Y} (hA : IsProjectiveDelta 2 A) :
    IsProjectiveDelta 2 (f ⁻¹' A) := hA.preimage_of_isProjectiveDeltaMeasurable hf

end GraphAndPreimageClosure

section Witnesses

/-- Lower-ray Alexandrov topology on `ℤ` generated by initial rays `{z : ℤ | z ≤ k}`. -/
@[instance_reducible]
def intLowerRayTopology : TopologicalSpace ℤ :=
  TopologicalSpace.generateFrom (range fun k : ℤ ↦ {z : ℤ | z ≤ k})

private lemma specializes_intLowerRayTopology {x y : ℤ} (hxy : x ≤ y) :
    @Specializes ℤ intLowerRayTopology x y := by
  let _ : TopologicalSpace ℤ := intLowerRayTopology
  rw [specializes_iff_forall_open]
  intro U hU hy
  induction hU with
  | basic _ hV => rcases hV with ⟨k, rfl⟩; exact hxy.trans hy
  | univ => trivial
  | inter _ _ _ _ ihV ihW => exact ⟨ihV hy.1, ihW hy.2⟩
  | sUnion S _ ihS =>
    rcases mem_sUnion.mp hy with ⟨V, hVS, hyV⟩
    exact mem_sUnion.mpr ⟨V, hVS, ihS V hVS hyV⟩

private lemma mem_of_specializes_two {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsProjectiveSigma 2 A) {x y : X} (hxy : Specializes x y) (hy : y ∈ A) : x ∈ A := by
  rcases hA with ⟨B, hB, rfl⟩
  rcases (mem_image _ _ _).mp hy with ⟨⟨y', α⟩, hyα, hyEq⟩
  dsimp at hyEq; subst hyEq
  refine ⟨(x, α), ?_, rfl⟩
  by_contra hxB
  rcases hB with ⟨F, hF, hBc⟩
  have hx' : (x, α) ∈ Prod.fst '' F := hBc ▸ hxB
  rcases (mem_image _ _ _).mp hx' with ⟨⟨p₀, β⟩, hxβ, hxEq⟩
  dsimp at hxEq; subst hxEq
  have hy' : (y', α) ∈ Bᶜ := by
    rw [hBc]
    exact ⟨((y', α), β), ((hxy.prod specializes_rfl).prod specializes_rfl).mem_closed hF hxβ, rfl⟩
  exact hy' hyα

/-- Positive `[Nontrivial]` witness: `baireProdHomeomorph` is $\boldsymbol{\Delta}^1_2$-measurable.
-/
lemma isDelta12Measurable_baireProdHomeomorph :
    IsDelta12Measurable (baireProdHomeomorph : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ) :=
  baireProdHomeomorph.continuous.isDelta12Measurable

/-- Positive `[Nontrivial]` witness on Baire space: `{α : ℕ → ℕ | α 0 = 0}` belongs to
$\boldsymbol{\Delta}^1_n$ for all `n : ℕ`. -/
lemma isProjectiveDelta_eval_zero_eq_zero (n : ℕ) :
    IsProjectiveDelta n {α : ℕ → ℕ | α 0 = 0} :=
  ((isClopen_discrete ({0} : Set ℕ)).preimage (continuous_apply 0)).isProjectiveDelta n

/-- Negative `[Nontrivial]` witness on `ℤ` with `intLowerRayTopology`: `{z : ℤ | z ≤ 0}ᶜ` belongs to
$\boldsymbol{\Sigma}^1_1$ but not to $\boldsymbol{\Sigma}^1_2$ (nor $\boldsymbol{\Delta}^1_2$). -/
theorem not_isProjectiveSigma_two_intLowerRayTopology_compl_nonpos :
    ¬ @IsProjectiveSigma 2 ℤ intLowerRayTopology ({z : ℤ | z ≤ 0} : Set ℤ)ᶜ := by
  let _ : TopologicalSpace ℤ := intLowerRayTopology
  intro h
  have h1 : (1 : ℤ) ∈ ({z : ℤ | z ≤ 0} : Set ℤ)ᶜ := by simp
  have h0 : (0 : ℤ) ∈ ({z : ℤ | z ≤ 0} : Set ℤ)ᶜ :=
    mem_of_specializes_two h (specializes_intLowerRayTopology (by decide : (0 : ℤ) ≤ 1)) h1
  simp at h0

/-- Negative `[Nontrivial]` witness for `IsDelta12Measurable` on `ℤ`: `z ↦ z + 1` from
`(ℤ, intLowerRayTopology)` to discrete `ℤ` is not $\boldsymbol{\Delta}^1_2$-measurable. -/
theorem not_isDelta12Measurable_add_one_intLowerRayTopology :
    ¬ @IsDelta12Measurable ℤ ℤ intLowerRayTopology inferInstance (fun z : ℤ ↦ z + 1) := by
  intro h
  have hborel : @MeasurableSet ℤ (borel ℤ) {w : ℤ | 2 ≤ w} :=
    MeasurableSpace.measurableSet_generateFrom (isOpen_discrete {w : ℤ | 2 ≤ w})
  have hpre : (fun z : ℤ ↦ z + 1) ⁻¹' {w : ℤ | 2 ≤ w} = ({z : ℤ | z ≤ 0} : Set ℤ)ᶜ := by
    ext z; simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq]; omega
  have hdelta := h {w : ℤ | 2 ≤ w} hborel
  rw [hpre] at hdelta
  exact not_isProjectiveSigma_two_intLowerRayTopology_compl_nonpos hdelta.1

end Witnesses

end Descriptive

namespace PaperLib.Descriptive

section BorelHierarchyBridge

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Bridge from `PaperLib.SetTheory.Descriptive.BorelHierarchy`: in a perfectly normal space,
every finite-level boldface $\boldsymbol{\Sigma}^0_m$ subset belongs to
$\boldsymbol{\Delta}^1_1(X)$. -/
theorem IsBoldfaceSigma0.isProjectiveDelta_one [PerfectlyNormalSpace X]
    {m : ℕ} {A : Set X} (hA : IsBoldfaceSigma0 m A) : _root_.Descriptive.IsProjectiveDelta 1 A := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact hA.measurableSet.isProjectiveDelta_one

/-- In a perfectly normal space, every finite-level boldface $\boldsymbol{\Pi}^0_m$ subset belongs
to $\boldsymbol{\Delta}^1_1(X)$. -/
theorem IsBoldfacePi0.isProjectiveDelta_one [PerfectlyNormalSpace X]
    {m : ℕ} {A : Set X} (hA : IsBoldfacePi0 m A) : _root_.Descriptive.IsProjectiveDelta 1 A := by
  simpa using (IsBoldfaceSigma0.isProjectiveDelta_one (m := m) hA).compl

/-- In a perfectly normal space, every finite-level boldface $\boldsymbol{\Delta}^0_m$ subset
belongs to $\boldsymbol{\Delta}^1_1(X)$. -/
theorem IsBoldfaceDelta0.isProjectiveDelta_one [PerfectlyNormalSpace X]
    {m : ℕ} {A : Set X} (hA : IsBoldfaceDelta0 m A) : _root_.Descriptive.IsProjectiveDelta 1 A :=
  hA.isBoldfaceSigma0.isProjectiveDelta_one

end BorelHierarchyBridge

end PaperLib.Descriptive
