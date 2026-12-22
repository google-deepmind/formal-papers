module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

/-!
# Adler–Konheim–McAndrew Open-Cover Topological Entropy and Bowen–Dinaburg Equivalence

This module formalizes the Adler–Konheim–McAndrew (1965) open-cover topological entropy of a
self-map $T : X \to X$ on an arbitrary subset $F \subseteq X$, the algebra and submultiplicativity
of minimal finite subcover cardinalities on iterated dynamical covers, Fekete convergence of the
logarithmic subcover growth sequence, equivalence with Bowen–Dinaburg uniform cover entropy on
compact forward-invariant subsets of uniform spaces, and topological semiconjugacy and conjugacy
invariance.

## Main declarations

- `Dynamics.IsSetCover`, `Dynamics.IsOpenCover`, `Dynamics.IsCoverRefinement`,
  `Dynamics.coverJoin`, `Dynamics.coverPreimage`, `Dynamics.dynSetCover`: set covers, open covers,
  refinement $\mathcal{C} \preceq \mathcal{D}$, binary joins, pullbacks, and dynamical covers.
- `Dynamics.subcoverMincard`, `Dynamics.akmLogSubcoverSeq`, `Dynamics.akmCoverEntropy`,
  `Dynamics.akmCoverEntropyInf`, `Dynamics.akmEntropy`, `Dynamics.akmEntropyInf`: minimal finite
  subcover cardinalities, logarithmic subcover sequences, and Adler–Konheim–McAndrew entropies.
- `Dynamics.subcoverMincard_coverPreimage`, `Dynamics.subcoverMincard_coverJoin_le`,
  `Dynamics.subcoverMincard_dynSetCover_add_le`, `Dynamics.subadditive_akmLogSubcoverSeq`,
  `Dynamics.tendsto_akmLogSubcoverSeq_div`, `Dynamics.akmCoverEntropy_eq_sInf`,
  `Dynamics.akmCoverEntropyInf_eq_akmCoverEntropy`, `Dynamics.akmEntropyInf_eq_akmEntropy`:
  pullback identity, submultiplicativity, Fekete convergence, and lower/upper coincidence.
- `Dynamics.exists_entourage_subcoverMincard_le_coverMincard`,
  `Dynamics.akmEntropy_eq_coverEntropy`,
  `Dynamics.akmEntropy_image_le_of_semiconj`, `Dynamics.akmEntropy_image_homeomorph`,
  `Dynamics.coverEntropy_image_homeomorph`, `Dynamics.coverEntropy_univ_homeomorph`:
  Bowen–Dinaburg equivalence and topological semiconjugacy/conjugacy invariance.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Function Set UniformSpace
open scoped Finset SetRel Topology Uniformity

namespace Dynamics

section SetCoversAndJoins

variable {X Y Z : Type*}

/-- Set cover of $F \subseteq X$: $F \subseteq \bigcup_{A \in C} A$. -/
def IsSetCover (F : Set X) (C : Set (Set X)) : Prop := F ⊆ ⋃₀ C

/-- Definitional unfolding of `IsSetCover`. -/
theorem isSetCover_def (F : Set X) (C : Set (Set X)) : IsSetCover F C = (F ⊆ ⋃₀ C) := rfl

/-- Characterization of set covers `IsSetCover F C`. -/
@[simp, grind =] theorem isSetCover_iff {F : Set X} {C : Set (Set X)} :
    IsSetCover F C ↔ F ⊆ ⋃₀ C := Iff.rfl

/-- Every collection of subsets covers the empty set. -/
theorem isSetCover_empty (C : Set (Set X)) : IsSetCover (∅ : Set X) C := empty_subset _

/-- The singleton collection `{Set.univ}` covers every subset `F`. -/
theorem isSetCover_singleton_univ (F : Set X) : IsSetCover F ({Set.univ} : Set (Set X)) := by
  simp [IsSetCover]

/-- Subset antimonotonicity: if `F ⊆ G` and `C` covers `G`, then `C` covers `F`. -/
theorem IsSetCover.mono_left {F G : Set X} {C : Set (Set X)} (hFG : F ⊆ G)
    (hC : IsSetCover G C) : IsSetCover F C := hFG.trans hC

/-- Refinement $\mathcal{C} \preceq \mathcal{D}$: every $A \in C$ is a subset of some $B \in D$. -/
def IsCoverRefinement (C D : Set (Set X)) : Prop := ∀ A ∈ C, ∃ B ∈ D, A ⊆ B

/-- Definitional unfolding of `IsCoverRefinement`. -/
theorem isCoverRefinement_def (C D : Set (Set X)) :
    IsCoverRefinement C D = (∀ A ∈ C, ∃ B ∈ D, A ⊆ B) := rfl

/-- Characterization of cover refinement `IsCoverRefinement C D`. -/
@[simp, grind =] theorem isCoverRefinement_iff {C D : Set (Set X)} :
    IsCoverRefinement C D ↔ ∀ A ∈ C, ∃ B ∈ D, A ⊆ B := Iff.rfl

/-- Cover refinement is reflexive. -/
@[refl] theorem IsCoverRefinement.refl (C : Set (Set X)) : IsCoverRefinement C C :=
  fun A hA ↦ ⟨A, hA, Subset.rfl⟩

/-- Implicit-argument reflexivity of `IsCoverRefinement`. -/
theorem IsCoverRefinement.rfl {C : Set (Set X)} : IsCoverRefinement C C := .refl C

/-- Cover refinement is transitive. -/
@[trans] theorem IsCoverRefinement.trans {C D E : Set (Set X)} (hCD : IsCoverRefinement C D)
    (hDE : IsCoverRefinement D E) : IsCoverRefinement C E := fun A hA ↦ by
  obtain ⟨B, hBD, hAB⟩ := hCD A hA
  obtain ⟨G, hGE, hBG⟩ := hDE B hBD
  exact ⟨G, hGE, hAB.trans hBG⟩

/-- Any subcollection `C ⊆ D` refines `D`. -/
theorem IsCoverRefinement.of_subset {C D : Set (Set X)} (h : C ⊆ D) : IsCoverRefinement C D :=
  fun A hA ↦ ⟨A, h hA, Subset.rfl⟩

/-- If `C` refines `D` and `C` covers `F`, then `D` covers `F`. -/
theorem IsCoverRefinement.isSetCover {F : Set X} {C D : Set (Set X)}
    (hCD : IsCoverRefinement C D) (hC : IsSetCover F C) : IsSetCover F D := fun x hx ↦ by
  obtain ⟨A, hAC, hxA⟩ := mem_sUnion.mp (hC hx)
  obtain ⟨B, hBD, hAB⟩ := hCD A hAC
  exact mem_sUnion.mpr ⟨B, hBD, hAB hxA⟩

/-- Binary join $\mathcal{C} \vee \mathcal{D} = \{A \cap B \mid A \in C,\, B \in D\}$. -/
def coverJoin (C D : Set (Set X)) : Set (Set X) := {E | ∃ A ∈ C, ∃ B ∈ D, E = A ∩ B}

/-- Definitional unfolding of `coverJoin`. -/
theorem coverJoin_def (C D : Set (Set X)) :
    coverJoin C D = {E | ∃ A ∈ C, ∃ B ∈ D, E = A ∩ B} := rfl

/-- Membership characterization for `coverJoin C D`. -/
@[simp, grind =] theorem mem_coverJoin_iff {C D : Set (Set X)} {E : Set X} :
    E ∈ coverJoin C D ↔ ∃ A ∈ C, ∃ B ∈ D, E = A ∩ B := Iff.rfl

/-- The binary join `coverJoin C D` refines its left factor `C`. -/
theorem isCoverRefinement_coverJoin_left (C D : Set (Set X)) :
    IsCoverRefinement (coverJoin C D) C := by
  rintro E ⟨A, hA, _, _, rfl⟩; exact ⟨A, hA, inter_subset_left⟩

/-- The binary join `coverJoin C D` refines its right factor `D`. -/
theorem isCoverRefinement_coverJoin_right (C D : Set (Set X)) :
    IsCoverRefinement (coverJoin C D) D := by
  rintro E ⟨_, _, B, hB, rfl⟩; exact ⟨B, hB, inter_subset_right⟩

/-- If `C` and `D` both cover `F`, then their binary join `coverJoin C D` covers `F`. -/
theorem IsSetCover.coverJoin {F : Set X} {C D : Set (Set X)}
    (hC : IsSetCover F C) (hD : IsSetCover F D) : IsSetCover F (coverJoin C D) := fun x hx ↦ by
  obtain ⟨A, hAC, hxA⟩ := mem_sUnion.mp (hC hx)
  obtain ⟨B, hBD, hxB⟩ := mem_sUnion.mp (hD hx)
  exact mem_sUnion.mpr ⟨A ∩ B, ⟨A, hAC, B, hBD, rfl⟩, hxA, hxB⟩

/-- Preimage cover $f^{-1}(\mathcal{C}) = \{f^{-1}(A) \mid A \in C\}$ along $f : Y \to X$. -/
def coverPreimage (f : Y → X) (C : Set (Set X)) : Set (Set Y) := (fun A ↦ f ⁻¹' A) '' C

/-- Definitional unfolding of `coverPreimage`. -/
theorem coverPreimage_def (f : Y → X) (C : Set (Set X)) :
    coverPreimage f C = (fun A ↦ f ⁻¹' A) '' C := rfl

/-- Membership characterization for `coverPreimage f C`. -/
@[simp, grind =] theorem mem_coverPreimage_iff {f : Y → X} {C : Set (Set X)} {B : Set Y} :
    B ∈ coverPreimage f C ↔ ∃ A ∈ C, f ⁻¹' A = B := Iff.rfl

/-- Pulling back a cover along `id` leaves it unchanged. -/
@[simp] theorem coverPreimage_id (C : Set (Set X)) : coverPreimage id C = C := by
  simp [coverPreimage]

/-- Contravariant functoriality of `coverPreimage` under map composition. -/
theorem coverPreimage_comp (f : Y → X) (g : Z → Y) (C : Set (Set X)) :
    coverPreimage (f ∘ g) C = coverPreimage g (coverPreimage f C) := by
  ext B; simp [coverPreimage]; rfl

/-- Pulling back a set cover of `f '' E` along `f` yields a set cover of `E`. -/
theorem IsSetCover.coverPreimage {f : Y → X} {E : Set Y} {C : Set (Set X)}
    (hC : IsSetCover (f '' E) C) : IsSetCover E (Dynamics.coverPreimage f C) := fun y hy ↦ by
  obtain ⟨A, hAC, hfy⟩ := mem_sUnion.mp (hC (mem_image_of_mem f hy))
  exact mem_sUnion.mpr ⟨f ⁻¹' A, ⟨A, hAC, rfl⟩, hfy⟩

/-- The $n$-step dynamical cover $\mathcal{C}_T^{(n)}$ of $T : X \to X$ and $C$: equal to $\{X\}$
at $0$, and to $\{\bigcap_{k=0}^n T^{-k}(A_k) \mid A_0, \dots, A_n \in C\}$ at $n + 1$. -/
def dynSetCover (T : X → X) (C : Set (Set X)) : ℕ → Set (Set X)
  | 0 => {Set.univ}
  | n + 1 => {E | ∃ A : Fin (n + 1) → Set X, (∀ k, A k ∈ C) ∧
      E = ⋂ k : Fin (n + 1), T^[(k : ℕ)] ⁻¹' A k}

/-- Definitional unfolding of `dynSetCover`. -/
theorem dynSetCover_def (T : X → X) (C : Set (Set X)) (n : ℕ) : dynSetCover T C n = match n with
  | 0 => {Set.univ}
  | m + 1 => {E | ∃ A : Fin (m + 1) → Set X, (∀ k, A k ∈ C) ∧
      E = ⋂ k : Fin (m + 1), T^[(k : ℕ)] ⁻¹' A k} := by cases n <;> rfl

/-- At horizon `0`, `dynSetCover T C 0` is the trivial cover `{Set.univ}`. -/
@[simp, grind =] theorem dynSetCover_zero (T : X → X) (C : Set (Set X)) :
    dynSetCover T C 0 = {Set.univ} := rfl

/-- Unfolding of `Dynamics.dynSetCover` at $n + 1$. -/
theorem dynSetCover_succ (T : X → X) (C : Set (Set X)) (n : ℕ) :
    dynSetCover T C (n + 1) = {E | ∃ A : Fin (n + 1) → Set X, (∀ k, A k ∈ C) ∧
      E = ⋂ k : Fin (n + 1), T^[(k : ℕ)] ⁻¹' A k} := rfl

/-- Membership characterization for `dynSetCover T C (n + 1)`. -/
@[simp, grind =]
theorem mem_dynSetCover_succ_iff {T : X → X} {C : Set (Set X)} {n : ℕ} {E : Set X} :
    E ∈ dynSetCover T C (n + 1) ↔
      ∃ A : Fin (n + 1) → Set X, (∀ k, A k ∈ C) ∧
        E = ⋂ k : Fin (n + 1), T^[(k : ℕ)] ⁻¹' A k := Iff.rfl

/-- At horizon $n = 1$, the dynamical cover $\mathcal{C}_T^{(1)}$ equals $\mathcal{C}$. -/
@[simp] theorem dynSetCover_one (T : X → X) (C : Set (Set X)) : dynSetCover T C 1 = C := by
  ext E; simp only [mem_dynSetCover_succ_iff]
  refine ⟨?_, fun hEC ↦ ⟨fun _ ↦ E, fun _ ↦ hEC, by ext x; simp⟩⟩
  rintro ⟨A, hA, rfl⟩
  have hE : (⋂ k : Fin 1, T^[(k : ℕ)] ⁻¹' A k) = A 0 := by ext x; simp
  exact hE ▸ hA 0

/-- If `T` maps `F` into `F` and `C` covers `F`, then `dynSetCover T C n` covers `F`. -/
theorem IsSetCover.dynSetCover_of_mapsTo {T : X → X} {F : Set X} {C : Set (Set X)}
    (hT : MapsTo T F F) (hC : IsSetCover F C) (n : ℕ) : IsSetCover F (dynSetCover T C n) := by
  cases n with
  | zero => exact isSetCover_singleton_univ F
  | succ n =>
    intro x hxF
    choose A hAC hxA using fun k : Fin (n + 1) ↦ mem_sUnion.mp (hC (hT.iterate k.val hxF))
    refine mem_sUnion.mpr ⟨⋂ k : Fin (n + 1), T^[(k : ℕ)] ⁻¹' A k, ⟨A, hAC, rfl⟩, ?_⟩
    simpa only [mem_iInter, mem_preimage] using hxA

/-- If `C` covers `Set.univ`, then `dynSetCover T C n` covers every subset `F`. -/
theorem IsSetCover.dynSetCover_univ {T : X → X} {C : Set (Set X)}
    (hC : IsSetCover Set.univ C) (F : Set X) (n : ℕ) : IsSetCover F (dynSetCover T C n) :=
  (subset_univ F).trans (hC.dynSetCover_of_mapsTo (mapsTo_univ T _) n)

/-- On nontrivial $X$, there exist a set cover $C$ and a nonempty non-cover $D$ of `Set.univ`. -/
theorem exists_isSetCover_and_not_isSetCover [Nontrivial X] :
    ∃ C D : Set (Set X), IsSetCover Set.univ C ∧ ¬ IsSetCover Set.univ D ∧ D.Nonempty := by
  obtain ⟨x, _, _⟩ := exists_pair_ne X
  refine ⟨{Set.univ}, {{x}ᶜ}, isSetCover_singleton_univ _, fun hD ↦ ?_, singleton_nonempty _⟩
  have hx := hD (mem_univ x); simp at hx

/-- On nontrivial $X$, there exist $C, D, E$ with $C \preceq D$ and $D \not\preceq E$. -/
theorem exists_isCoverRefinement_and_not_isCoverRefinement [Nontrivial X] :
    ∃ C D E : Set (Set X), IsCoverRefinement C D ∧ ¬ IsCoverRefinement D E ∧ E.Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨{{x}}, {Set.univ}, {{y}}, fun A _ ↦ ⟨Set.univ, mem_singleton _, subset_univ A⟩, ?_,
    singleton_nonempty _⟩
  intro h; obtain ⟨B, hB, hsub⟩ := h Set.univ (mem_singleton _)
  rw [mem_singleton_iff.mp hB] at hsub
  exact hxy (mem_singleton_iff.mp (hsub (mem_univ x)))

end SetCoversAndJoins

section OpenCovers

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Open cover of $F \subseteq X$: every $A \in C$ is open and $F \subseteq \bigcup_{A \in C} A$. -/
def IsOpenCover (F : Set X) (C : Set (Set X)) : Prop := (∀ A ∈ C, IsOpen A) ∧ IsSetCover F C

/-- Definitional unfolding of `IsOpenCover`. -/
theorem isOpenCover_def (F : Set X) (C : Set (Set X)) :
    IsOpenCover F C = ((∀ A ∈ C, IsOpen A) ∧ IsSetCover F C) := rfl

/-- Characterization of open covers `IsOpenCover F C`. -/
@[simp, grind =] theorem isOpenCover_iff {F : Set X} {C : Set (Set X)} :
    IsOpenCover F C ↔ (∀ A ∈ C, IsOpen A) ∧ IsSetCover F C := Iff.rfl

/-- Every member of an open cover is open. -/
theorem IsOpenCover.isOpen {F : Set X} {C : Set (Set X)} (hC : IsOpenCover F C)
    {A : Set X} (hA : A ∈ C) : IsOpen A := hC.1 A hA

/-- Every open cover of `F` is a set cover of `F`. -/
theorem IsOpenCover.isSetCover {F : Set X} {C : Set (Set X)} (hC : IsOpenCover F C) :
    IsSetCover F C := hC.2

/-- The singleton `{Set.univ}` is an open cover of every subset `F`. -/
theorem isOpenCover_singleton_univ (F : Set X) :
    IsOpenCover F ({Set.univ} : Set (Set X)) :=
  ⟨fun _ hA ↦ (mem_singleton_iff.mp hA) ▸ isOpen_univ, isSetCover_singleton_univ F⟩

/-- Subset antimonotonicity of `IsOpenCover` in the covered set. -/
theorem IsOpenCover.mono_left {F G : Set X} {C : Set (Set X)} (hFG : F ⊆ G)
    (hC : IsOpenCover G C) : IsOpenCover F C := ⟨hC.1, hC.2.mono_left hFG⟩

/-- Pulling back an open cover of `f '' E` along continuous `f` yields an open cover of `E`. -/
theorem IsOpenCover.coverPreimage {f : Y → X} (hf : Continuous f) {E : Set Y} {C : Set (Set X)}
    (hC : IsOpenCover (f '' E) C) : IsOpenCover E (Dynamics.coverPreimage f C) := by
  refine ⟨?_, hC.2.coverPreimage⟩; rintro _ ⟨A, hAC, rfl⟩; exact (hC.1 A hAC).preimage hf

/-- For continuous `T`, every member of `dynSetCover T C n` formed from open sets `C` is open. -/
theorem isOpen_mem_dynSetCover {T : X → X} (hT : Continuous T) {C : Set (Set X)}
    (hopen : ∀ A ∈ C, IsOpen A) (n : ℕ) {E : Set X} (hE : E ∈ dynSetCover T C n) : IsOpen E := by
  cases n with
  | zero => exact (mem_singleton_iff.mp hE) ▸ isOpen_univ
  | succ n =>
    obtain ⟨A, hAC, rfl⟩ := hE
    exact isOpen_iInter_of_finite fun k ↦ (hopen (A k) (hAC k)).preimage (hT.iterate k.val)

/-- For continuous `T` preserving `F`, `dynSetCover T C n` is an open cover of `F`. -/
theorem IsOpenCover.dynSetCover_of_mapsTo {T : X → X} (hT_cont : Continuous T) {F : Set X}
    (hT_inv : MapsTo T F F) {C : Set (Set X)} (hC : IsOpenCover F C) (n : ℕ) :
    IsOpenCover F (dynSetCover T C n) :=
  ⟨fun _ hE ↦ isOpen_mem_dynSetCover hT_cont hC.1 n hE, hC.2.dynSetCover_of_mapsTo hT_inv n⟩

/-- For continuous `T` and an open cover `C` of `Set.univ`, `dynSetCover T C n` covers `F`. -/
theorem IsOpenCover.dynSetCover_univ {T : X → X} (hT_cont : Continuous T) {C : Set (Set X)}
    (hC : IsOpenCover Set.univ C) (F : Set X) (n : ℕ) : IsOpenCover F (dynSetCover T C n) :=
  ⟨fun _ hE ↦ isOpen_mem_dynSetCover hT_cont hC.1 n hE, hC.2.dynSetCover_univ F n⟩

/-- On nontrivial $T_1$ $X$, there exist an open cover $U$ and a nonempty open non-cover $V$. -/
theorem exists_isOpenCover_and_not_isOpenCover [T1Space X] [Nontrivial X] :
    ∃ U V : Set (Set X),
      IsOpenCover Set.univ U ∧ ¬ IsOpenCover Set.univ V ∧
        (∀ A ∈ V, IsOpen A) ∧ V.Nonempty := by
  obtain ⟨x, _, _⟩ := exists_pair_ne X
  refine ⟨{Set.univ}, {{x}ᶜ}, isOpenCover_singleton_univ _, fun h ↦ ?_, ?_, singleton_nonempty _⟩
  · have hx := h.2 (mem_univ x); simp at hx
  · intro A hA; exact (mem_singleton_iff.mp hA) ▸ isClosed_singleton.isOpen_compl

end OpenCovers

section SubcoverMincardAndAKM

variable {X Y : Type*}

/-- Minimal cardinality $N(F, \mathcal{C}) \in \mathbb{N}_\infty$ of a finite subcover of $F$. -/
noncomputable def subcoverMincard (F : Set X) (C : Set (Set X)) : ℕ∞ :=
  ⨅ (G : Finset (Set X)) (_ : (G : Set (Set X)) ⊆ C) (_ : F ⊆ ⋃ A ∈ G, A), (G.card : ℕ∞)

/-- Definitional unfolding of `subcoverMincard`. -/
theorem subcoverMincard_def (F : Set X) (C : Set (Set X)) :
    subcoverMincard F C =
      ⨅ (G : Finset (Set X)) (_ : (G : Set (Set X)) ⊆ C) (_ : F ⊆ ⋃ A ∈ G, A), (G.card : ℕ∞) := rfl

/-- Upper bound `subcoverMincard F C ≤ G.card` from any finite subcover `G ⊆ C` of `F`. -/
theorem subcoverMincard_le_card {F : Set X} {C : Set (Set X)} {G : Finset (Set X)}
    (hGC : (G : Set (Set X)) ⊆ C) (hFG : F ⊆ ⋃ A ∈ G, A) : subcoverMincard F C ≤ G.card :=
  iInf_le_of_le G (iInf₂_le hGC hFG)

/-- Upper Adler–Konheim–McAndrew cover entropy $\overline{H}_{\mathrm{AKM}}(T, F, C)$. -/
noncomputable def akmCoverEntropy (T : X → X) (F : Set X) (C : Set (Set X)) : EReal :=
  expGrowthSup fun n ↦ subcoverMincard F (dynSetCover T C n)

/-- Definitional unfolding of `akmCoverEntropy`. -/
theorem akmCoverEntropy_def (T : X → X) (F : Set X) (C : Set (Set X)) :
    akmCoverEntropy T F C = expGrowthSup fun n ↦ subcoverMincard F (dynSetCover T C n) := rfl

/-- Lower Adler–Konheim–McAndrew cover entropy $\underline{H}_{\mathrm{AKM}}(T, F, C)$. -/
noncomputable def akmCoverEntropyInf (T : X → X) (F : Set X) (C : Set (Set X)) : EReal :=
  expGrowthInf fun n ↦ subcoverMincard F (dynSetCover T C n)

/-- Definitional unfolding of `akmCoverEntropyInf`. -/
theorem akmCoverEntropyInf_def (T : X → X) (F : Set X) (C : Set (Set X)) :
    akmCoverEntropyInf T F C = expGrowthInf fun n ↦ subcoverMincard F (dynSetCover T C n) := rfl

/-- Upper Adler–Konheim–McAndrew open-cover topological entropy $h_{\mathrm{AKM}}(T, F)$. -/
noncomputable def akmEntropy [TopologicalSpace X] (T : X → X) (F : Set X) : EReal :=
  ⨆ (U : Set (Set X)) (_ : IsOpenCover F U), akmCoverEntropy T F U

/-- Definitional unfolding of `akmEntropy`. -/
theorem akmEntropy_def [TopologicalSpace X] (T : X → X) (F : Set X) :
    akmEntropy T F = ⨆ (U : Set (Set X)) (_ : IsOpenCover F U), akmCoverEntropy T F U := rfl

/-- Lower Adler–Konheim–McAndrew open-cover entropy $\underline{h}_{\mathrm{AKM}}(T, F)$. -/
noncomputable def akmEntropyInf [TopologicalSpace X] (T : X → X) (F : Set X) : EReal :=
  ⨆ (U : Set (Set X)) (_ : IsOpenCover F U), akmCoverEntropyInf T F U

/-- Definitional unfolding of `akmEntropyInf`. -/
theorem akmEntropyInf_def [TopologicalSpace X] (T : X → X) (F : Set X) :
    akmEntropyInf T F = ⨆ (U : Set (Set X)) (_ : IsOpenCover F U), akmCoverEntropyInf T F U := rfl

/-- The real logarithmic subcover sequence $a_n = \log N(F, \mathcal{C}_T^{(n)})$. -/
noncomputable def akmLogSubcoverSeq (T : X → X) (F : Set X) (C : Set (Set X)) (n : ℕ) : ℝ :=
  Real.log ((subcoverMincard F (dynSetCover T C n)).toNat : ℝ)

/-- Definitional unfolding of `akmLogSubcoverSeq`. -/
theorem akmLogSubcoverSeq_def (T : X → X) (F : Set X) (C : Set (Set X)) :
    akmLogSubcoverSeq T F C =
      fun n ↦ Real.log ((subcoverMincard F (dynSetCover T C n)).toNat : ℝ) := rfl

/-- Evaluation of `akmLogSubcoverSeq T F C n`. -/
@[simp, grind =] theorem akmLogSubcoverSeq_apply (T : X → X) (F : Set X) (C : Set (Set X)) (n : ℕ) :
    akmLogSubcoverSeq T F C n =
      Real.log ((subcoverMincard F (dynSetCover T C n)).toNat : ℝ) := rfl

/-! ### Boundary, Monotonicity, and Realizability -/

/-- The minimal subcover cardinality of the empty set is $0$. -/
@[simp] theorem subcoverMincard_empty (C : Set (Set X)) : subcoverMincard (∅ : Set X) C = 0 :=
  nonpos_iff_eq_zero.mp <| subcoverMincard_le_card (G := ∅) (by simp) (empty_subset _)

/-- $N(F, C) < \infty$ iff attained by a finite subcover $G \subseteq C$ of $F$. -/
theorem subcoverMincard_finite_iff (F : Set X) (C : Set (Set X)) :
    subcoverMincard F C < ⊤ ↔
      ∃ G : Finset (Set X), (G : Set (Set X)) ⊆ C ∧ (F ⊆ ⋃ A ∈ G, A) ∧
        (G.card : ℕ∞) = subcoverMincard F C := by
  refine ⟨fun h_fin ↦ ?_, fun ⟨G, _, _, h_eq⟩ ↦ h_eq ▸ WithTop.coe_lt_top G.card⟩
  let P (G : Finset (Set X)) : Prop := (G : Set (Set X)) ⊆ C ∧ F ⊆ ⋃ A ∈ G, A
  have h_eq : subcoverMincard F C = ⨅ s : {G : Finset (Set X) // P G}, (s.val.card : ℕ∞) := by
    simp only [subcoverMincard, P, iInf_subtype, iInf_and]
  have h_nemp : Nonempty {G : Finset (Set X) // P G} := by
    by_contra h_empty; rw [not_nonempty_iff] at h_empty
    rw [h_eq, iInf_of_empty] at h_fin; exact lt_irrefl ⊤ h_fin
  have key := ciInf_mem fun s : {G : Finset (Set X) // P G} ↦ (s.val.card : ℕ∞)
  rw [← h_eq, Set.mem_range, Subtype.exists] at key
  obtain ⟨G, ⟨hGC, hFG⟩, hcard⟩ := key; exact ⟨G, hGC, hFG, hcard⟩

/-- Minimal subcover cardinality vanishes if and only if $F = \emptyset$. -/
@[simp] theorem subcoverMincard_eq_zero_iff {F : Set X} {C : Set (Set X)} :
    subcoverMincard F C = 0 ↔ F = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun hF ↦ hF ▸ subcoverMincard_empty C⟩
  obtain ⟨G, _, hFG, hcard⟩ := (subcoverMincard_finite_iff F C).mp (h0 ▸ ENat.top_pos)
  rw [h0, Nat.cast_eq_zero, Finset.card_eq_zero] at hcard
  subst hcard; simpa using hFG

/-- One has $1 \le N(F, \mathcal{C})$ if and only if $F$ is nonempty. -/
theorem one_le_subcoverMincard_iff {F : Set X} {C : Set (Set X)} :
    1 ≤ subcoverMincard F C ↔ F.Nonempty := by
  rw [Order.one_le_iff_ne_zero, ← ne_empty_iff_nonempty, not_iff_not]
  exact subcoverMincard_eq_zero_iff

/-- For any nonempty subset $F \subseteq X$, $N(F, \{X\}) = 1$. -/
theorem subcoverMincard_singleton_univ {F : Set X} (hF : F.Nonempty) :
    subcoverMincard F ({Set.univ} : Set (Set X)) = 1 :=
  le_antisymm ((subcoverMincard_le_card (G := {Set.univ}) (by simp) (by intro x _; simp)).trans
    (by simp)) (one_le_subcoverMincard_iff.mpr hF)

/-- For any nonempty subset $F \subseteq X$, $N(F, \mathcal{C}_T^{(0)}) = 1$. -/
theorem subcoverMincard_dynSetCover_zero (T : X → X) {F : Set X} (hF : F.Nonempty)
    (C : Set (Set X)) : subcoverMincard F (dynSetCover T C 0) = 1 := by
  rw [dynSetCover_zero, subcoverMincard_singleton_univ hF]

/-- Subset monotonicity: if $F \subseteq G$, then $N(F, \mathcal{C}) \le N(G, \mathcal{C})$. -/
theorem subcoverMincard_mono_subset {F G : Set X} (hFG : F ⊆ G) (C : Set (Set X)) :
    subcoverMincard F C ≤ subcoverMincard G C :=
  le_iInf fun _ ↦ le_iInf fun hKC ↦ le_iInf fun hGK ↦ subcoverMincard_le_card hKC (hFG.trans hGK)

/-- If $\mathcal{C}$ refines $\mathcal{D}$, then $N(F, \mathcal{D}) \le N(F, \mathcal{C})$. -/
theorem IsCoverRefinement.subcoverMincard_le {C D : Set (Set X)}
    (hCD : IsCoverRefinement C D) (F : Set X) : subcoverMincard F D ≤ subcoverMincard F C := by
  classical
  rcases eq_top_or_lt_top (subcoverMincard F C) with htop | hfin
  · exact htop ▸ le_top
  obtain ⟨G, hGC, hFG, hcard⟩ := (subcoverMincard_finite_iff F C).mp hfin
  choose! g hgD hg_sub using fun A (hA : A ∈ G) ↦ hCD A (hGC hA)
  let H : Finset (Set X) := G.image g
  have hHD : (H : Set (Set X)) ⊆ D := fun B hB ↦ by
    rcases Finset.mem_image.mp hB with ⟨A, hAG, rfl⟩; exact hgD A hAG
  have hFH : F ⊆ ⋃ B ∈ H, B := fun x hxF ↦ by
    obtain ⟨A, hAG, hxA⟩ := mem_iUnion₂.mp (hFG hxF)
    exact mem_iUnion₂.mpr ⟨g A, Finset.mem_image_of_mem g hAG, hg_sub A hAG hxA⟩
  exact (subcoverMincard_le_card hHD hFH).trans
    ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans_eq hcard)

/-- If $F$ is compact and $U$ is an open cover of $F$, then $N(F, U) < \infty$. -/
theorem subcoverMincard_lt_top_of_isCompact [TopologicalSpace X] {F : Set X} {U : Set (Set X)}
    (hF : IsCompact F) (hU : IsOpenCover F U) : subcoverMincard F U < ⊤ := by
  have hcov : F ⊆ ⋃ A ∈ U, A := sUnion_eq_biUnion.symm ▸ hU.2
  obtain ⟨b, hbU, hb_fin, hFb⟩ := hF.elim_finite_subcover_image hU.1 hcov
  exact (subcoverMincard_le_card (G := hb_fin.toFinset) (by simpa using hbU)
    (by simpa using hFb)).trans_lt (WithTop.coe_lt_top _)

/-! ### Pullback Identity and Binary Join -/

/-- Exact pullback identity: $N(E, f^{-1}(\mathcal{C})) = N(f(E), \mathcal{C})$. -/
theorem subcoverMincard_coverPreimage (f : Y → X) (E : Set Y) (C : Set (Set X)) :
    subcoverMincard E (coverPreimage f C) = subcoverMincard (f '' E) C := by
  classical
  apply le_antisymm
  · rcases eq_top_or_lt_top (subcoverMincard (f '' E) C) with htop | hfin
    · exact htop ▸ le_top
    obtain ⟨G, hGC, hfEG, hcard⟩ := (subcoverMincard_finite_iff (f '' E) C).mp hfin
    let H : Finset (Set Y) := G.image (fun A ↦ f ⁻¹' A)
    have hH_sub : (H : Set (Set Y)) ⊆ coverPreimage f C := fun B hB ↦ by
      rcases Finset.mem_image.mp hB with ⟨A, hAG, rfl⟩; exact ⟨A, hGC hAG, rfl⟩
    have hEH : E ⊆ ⋃ B ∈ H, B := fun y hyE ↦ by
      obtain ⟨A, hAG, hfy⟩ := mem_iUnion₂.mp (hfEG (mem_image_of_mem f hyE))
      exact mem_iUnion₂.mpr ⟨f ⁻¹' A, Finset.mem_image_of_mem _ hAG, hfy⟩
    exact (subcoverMincard_le_card hH_sub hEH).trans
      ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans_eq hcard)
  · rcases eq_top_or_lt_top (subcoverMincard E (coverPreimage f C)) with htop | hfin
    · exact htop ▸ le_top
    obtain ⟨H, hH_sub, hEH, hcard⟩ := (subcoverMincard_finite_iff E (coverPreimage f C)).mp hfin
    have hmem : ∀ B ∈ H, ∃ A ∈ C, f ⁻¹' A = B := fun B hB ↦ mem_coverPreimage_iff.mp (hH_sub hB)
    choose! g hgC hg_eq using hmem
    let G : Finset (Set X) := H.image g
    have hGC : (G : Set (Set X)) ⊆ C := fun A hA ↦ by
      rcases Finset.mem_image.mp hA with ⟨B, hBH, rfl⟩; exact hgC B hBH
    have hfEG : f '' E ⊆ ⋃ A ∈ G, A := by
      rintro _ ⟨y, hyE, rfl⟩
      obtain ⟨B, hBH, hyB⟩ := mem_iUnion₂.mp (hEH hyE)
      refine mem_iUnion₂.mpr ⟨g B, Finset.mem_image_of_mem g hBH, ?_⟩
      change y ∈ f ⁻¹' g B; rwa [hg_eq B hBH]
    exact (subcoverMincard_le_card hGC hfEG).trans
      ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans_eq hcard)

/-- Binary join submultiplicativity: $N(F, C \vee D) \le N(F, C) \cdot N(F, D)$. -/
theorem subcoverMincard_coverJoin_le (F : Set X) (C D : Set (Set X)) :
    subcoverMincard F (coverJoin C D) ≤ subcoverMincard F C * subcoverMincard F D := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hFnemp
  · simp
  rcases eq_top_or_lt_top (subcoverMincard F C) with hC_top | hC_fin
  · have hD_pos : 1 ≤ subcoverMincard F D := one_le_subcoverMincard_iff.mpr hFnemp
    rw [hC_top, ENat.top_mul (ne_of_gt (zero_lt_one.trans_le hD_pos))]; exact le_top
  rcases eq_top_or_lt_top (subcoverMincard F D) with hD_top | hD_fin
  · have hC_pos : 1 ≤ subcoverMincard F C := one_le_subcoverMincard_iff.mpr hFnemp
    rw [hD_top, ENat.mul_top (ne_of_gt (zero_lt_one.trans_le hC_pos))]; exact le_top
  obtain ⟨GC, hGC_sub, hF_GC, hGC_card⟩ := (subcoverMincard_finite_iff F C).mp hC_fin
  obtain ⟨GD, hGD_sub, hF_GD, hGD_card⟩ := (subcoverMincard_finite_iff F D).mp hD_fin
  let G : Finset (Set X) := (GC ×ˢ GD).image (fun p ↦ p.1 ∩ p.2)
  have hG_sub : (G : Set (Set X)) ⊆ coverJoin C D := fun E hE ↦ by
    rcases Finset.mem_image.mp hE with ⟨⟨A, B⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
    exact ⟨A, hGC_sub hA, B, hGD_sub hB, rfl⟩
  have hFG : F ⊆ ⋃ E ∈ G, E := fun x hxF ↦ by
    obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.mp (hF_GC hxF)
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp (hF_GD hxF)
    exact mem_iUnion₂.mpr ⟨A ∩ B,
      Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩, hxA, hxB⟩
  calc subcoverMincard F (coverJoin C D)
      ≤ (G.card : ℕ∞) := subcoverMincard_le_card hG_sub hFG
    _ ≤ ((GC ×ˢ GD).card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
    _ = subcoverMincard F C * subcoverMincard F D := by
          rw [Finset.card_product, Nat.cast_mul, hGC_card, hGD_card]

/-! ### Dynamical Submultiplicativity and Fekete -/

private lemma isCoverRefinement_dynSetCover_of_le (T : X → X) (C : Set (Set X))
    {m n : ℕ} (hmn : m ≤ n) : IsCoverRefinement (dynSetCover T C n) (dynSetCover T C m) := by
  cases m with
  | zero => exact fun E _ ↦ ⟨Set.univ, mem_singleton _, subset_univ E⟩
  | succ m =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hnd : m + 1 + d = (m + d) + 1 := by omega
    rw [hnd]; rintro E ⟨A, hA, rfl⟩
    let B : Fin (m + 1) → Set X := fun k ↦ A ⟨k.val, by omega⟩
    refine ⟨⋂ k : Fin (m + 1), T^[(k : ℕ)] ⁻¹' B k, ⟨B, fun k ↦ hA _, rfl⟩, fun x hx ↦ ?_⟩
    simp only [mem_iInter, mem_preimage] at hx ⊢
    exact fun k ↦ hx ⟨k.val, by omega⟩

private lemma isCoverRefinement_coverJoin_dynSetCover (T : X → X) (C : Set (Set X))
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsCoverRefinement (coverJoin (dynSetCover T C m) (coverPreimage (T^[m]) (dynSetCover T C n)))
      (dynSetCover T C (m + n)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hsum : (m' + 1) + (n' + 1) = (m' + n' + 1) + 1 := by omega
  rw [hsum]; rintro E ⟨E₁, ⟨A, hA, rfl⟩, E₂, ⟨F₂, ⟨B, hB, rfl⟩, rfl⟩, rfl⟩
  let D : Fin ((m' + n' + 1) + 1) → Set X := fun k ↦
    if hk : (k : ℕ) < m' + 1 then A ⟨k.val, hk⟩ else B ⟨k.val - (m' + 1), by omega⟩
  have hD : ∀ k, D k ∈ C := fun k ↦ by
    dsimp only [D]; split_ifs with hk <;> [exact hA _; exact hB _]
  refine ⟨⋂ k : Fin ((m' + n' + 1) + 1), T^[(k : ℕ)] ⁻¹' D k, ⟨D, hD, rfl⟩, fun x hx ↦ ?_⟩
  simp only [mem_inter_iff, mem_iInter, mem_preimage] at hx ⊢
  intro k; dsimp only [D]; split_ifs with hk
  · exact hx.1 ⟨k.val, hk⟩
  · have hiter : T^[(k : ℕ)] x = T^[k.val - (m' + 1)] (T^[m' + 1] x) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [hiter]; exact hx.2 ⟨k.val - (m' + 1), by omega⟩

/-- The sequence $n \mapsto N(F, \mathcal{C}_T^{(n)})$ is monotone nondecreasing on $\mathbb{N}$. -/
theorem subcoverMincard_dynSetCover_monotone (T : X → X) (F : Set X) (C : Set (Set X)) :
    Monotone fun n ↦ subcoverMincard F (dynSetCover T C n) :=
  fun _ _ hmn ↦ (isCoverRefinement_dynSetCover_of_le T C hmn).subcoverMincard_le F

/-- Dynamical submultiplicativity: $N(F, C_T^{(m+n)}) \le N(F, C_T^{(m)}) N(F, C_T^{(n)})$. -/
theorem subcoverMincard_dynSetCover_add_le {T : X → X} {F : Set X} (hT : MapsTo T F F)
    (C : Set (Set X)) (m n : ℕ) :
    subcoverMincard F (dynSetCover T C (m + n)) ≤
      subcoverMincard F (dynSetCover T C m) * subcoverMincard F (dynSetCover T C n) := by
  rcases F.eq_empty_or_nonempty with rfl | hFnemp
  · simp
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_add, subcoverMincard_dynSetCover_zero T hFnemp C, one_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [add_zero, subcoverMincard_dynSetCover_zero T hFnemp C, mul_one]
  calc subcoverMincard F (dynSetCover T C (m + n))
      ≤ subcoverMincard F
          (coverJoin (dynSetCover T C m) (coverPreimage (T^[m]) (dynSetCover T C n))) :=
        (isCoverRefinement_coverJoin_dynSetCover T C hm hn).subcoverMincard_le F
    _ ≤ subcoverMincard F (dynSetCover T C m) *
          subcoverMincard (T^[m] '' F) (dynSetCover T C n) := by
        rw [← subcoverMincard_coverPreimage]; exact subcoverMincard_coverJoin_le F _ _
    _ ≤ subcoverMincard F (dynSetCover T C m) * subcoverMincard F (dynSetCover T C n) :=
        mul_le_mul_right (subcoverMincard_mono_subset (hT.iterate m).image_subset _) _

/-- Under $T(F) \subseteq F$ and $N(F, C) < \infty$, $N(F, C_T^{(n)}) < \infty$. -/
theorem subcoverMincard_dynSetCover_lt_top {T : X → X} {F : Set X} (hT : MapsTo T F F)
    {C : Set (Set X)} (hC : subcoverMincard F C < ⊤) (n : ℕ) :
    subcoverMincard F (dynSetCover T C n) < ⊤ := by
  rcases F.eq_empty_or_nonempty with rfl | hFnemp
  · simp
  induction n with
  | zero => exact (subcoverMincard_dynSetCover_zero T hFnemp C).trans_lt ENat.one_lt_top
  | succ n ih =>
    refine (subcoverMincard_dynSetCover_add_le hT C n 1).trans_lt ?_
    rw [dynSetCover_one]; exact WithTop.mul_lt_top ih hC

private lemma one_le_toNat_subcoverMincard_dynSetCover {T : X → X} {F : Set X} (hF : F.Nonempty)
    (hT : MapsTo T F F) {C : Set (Set X)} (hC : subcoverMincard F C < ⊤) (n : ℕ) :
    1 ≤ (subcoverMincard F (dynSetCover T C n)).toNat :=
  ENat.toNat_pos (Order.one_le_iff_ne_zero.mp (one_le_subcoverMincard_iff.mpr hF))
    (subcoverMincard_dynSetCover_lt_top hT hC n).ne

/-- Under $F \neq \emptyset$, $T(F) \subseteq F$, and $N(F, C) < \infty$,
$0 \le a_n = \log N(F, C_T^{(n)})$ for every $n \in \mathbb{N}$. -/
theorem akmLogSubcoverSeq_nonneg {T : X → X} {F : Set X} (hF : F.Nonempty)
    (hT : MapsTo T F F) {C : Set (Set X)} (hC : subcoverMincard F C < ⊤) (n : ℕ) :
    0 ≤ akmLogSubcoverSeq T F C n := by
  rw [akmLogSubcoverSeq_apply]
  exact Real.log_nonneg (Nat.one_le_cast.mpr
    (one_le_toNat_subcoverMincard_dynSetCover hF hT hC n))

/-- Subadditivity of `akmLogSubcoverSeq T F C` when $F \neq \emptyset$, $T(F) \subseteq F$, and
$N(F, C) < \infty$. -/
theorem subadditive_akmLogSubcoverSeq {T : X → X} {F : Set X} (hF : F.Nonempty)
    (hT : MapsTo T F F) {C : Set (Set X)} (hC : subcoverMincard F C < ⊤) :
    Subadditive (akmLogSubcoverSeq T F C) := fun m n ↦ by
  have hm_fin := (subcoverMincard_dynSetCover_lt_top hT hC m).ne
  have hn_fin := (subcoverMincard_dynSetCover_lt_top hT hC n).ne
  have hm_pos : (0 : ℝ) < (subcoverMincard F (dynSetCover T C m)).toNat :=
    Nat.cast_pos.mpr (one_le_toNat_subcoverMincard_dynSetCover hF hT hC m)
  have hn_pos : (0 : ℝ) < (subcoverMincard F (dynSetCover T C n)).toNat :=
    Nat.cast_pos.mpr (one_le_toNat_subcoverMincard_dynSetCover hF hT hC n)
  have hmn_pos : (0 : ℝ) < (subcoverMincard F (dynSetCover T C (m + n))).toNat :=
    Nat.cast_pos.mpr (one_le_toNat_subcoverMincard_dynSetCover hF hT hC (m + n))
  have hprod_ne_top :
      subcoverMincard F (dynSetCover T C m) * subcoverMincard F (dynSetCover T C n) ≠ ⊤ :=
    (WithTop.mul_lt_top (lt_top_iff_ne_top.mpr hm_fin) (lt_top_iff_ne_top.mpr hn_fin)).ne
  have h_le_nat :
      (subcoverMincard F (dynSetCover T C (m + n))).toNat ≤
        (subcoverMincard F (dynSetCover T C m)).toNat *
          (subcoverMincard F (dynSetCover T C n)).toNat := by
    have h1 := ENat.toNat_le_toNat (subcoverMincard_dynSetCover_add_le hT C m n) hprod_ne_top
    rwa [ENat.toNat_mul] at h1
  simp only [akmLogSubcoverSeq_apply]
  rw [← Real.log_mul hm_pos.ne' hn_pos.ne']
  exact Real.log_le_log hmn_pos (by exact_mod_cast h_le_nat)

/-- Fekete convergence for open-cover subcover cardinalities: whenever $F \neq \emptyset$,
$T(F) \subseteq F$, and $N(F, \mathcal{C}) < \infty$, the sequence
$n \mapsto \frac{1}{n} \log N(F, \mathcal{C}_T^{(n)})$ converges as $n \to \infty$ to
$\inf_{n \ge 1} \frac{1}{n} \log N(F, \mathcal{C}_T^{(n)})$. -/
theorem tendsto_akmLogSubcoverSeq_div {T : X → X} {F : Set X} (hF : F.Nonempty)
    (hT : MapsTo T F F) {C : Set (Set X)} (hC : subcoverMincard F C < ⊤) :
    Tendsto (fun n : ℕ ↦ akmLogSubcoverSeq T F C n / (n : ℝ)) atTop
      (𝓝 (sInf ((fun n : ℕ ↦ akmLogSubcoverSeq T F C n / (n : ℝ)) '' Ici 1))) := by
  have hbdd : BddBelow (range fun n : ℕ ↦ akmLogSubcoverSeq T F C n / (n : ℝ)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩
    exact div_nonneg (akmLogSubcoverSeq_nonneg hF hT hC n) (Nat.cast_nonneg n)
  have hlim := (subadditive_akmLogSubcoverSeq hF hT hC).tendsto_lim hbdd
  rwa [Subadditive.lim] at hlim

/-- Whenever $F \neq \emptyset$, $T(F) \subseteq F$, and $N(F, \mathcal{C}) < \infty$, the upper
cover entropy $\overline{H}_{\mathrm{AKM}}(T, F, \mathcal{C})$ equals the real infimum
$\inf_{n \ge 1} \frac{1}{n} \log N(F, \mathcal{C}_T^{(n)})$ embedded in $\overline{\mathbb{R}}$. -/
theorem akmCoverEntropy_eq_sInf {T : X → X} {F : Set X} (hF : F.Nonempty)
    (hT : MapsTo T F F) {C : Set (Set X)} (hC : subcoverMincard F C < ⊤) :
    akmCoverEntropy T F C =
      ((sInf ((fun n : ℕ ↦ akmLogSubcoverSeq T F C n / (n : ℝ)) '' Ici 1) : ℝ) : EReal) := by
  have htend : Tendsto
      (fun n : ℕ ↦ ((akmLogSubcoverSeq T F C n / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 ((sInf ((fun n : ℕ ↦ akmLogSubcoverSeq T F C n / (n : ℝ)) '' Ici 1) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (tendsto_akmLogSubcoverSeq_div hF hT hC)
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.log (subcoverMincard F (dynSetCover T C n)).toENNReal / (n : EReal) =
        ((akmLogSubcoverSeq T F C n / (n : ℝ) : ℝ) : EReal) := by
    refine eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
    have hn_fin := (subcoverMincard_dynSetCover_lt_top hT hC n).ne
    let k : ℕ := (subcoverMincard F (dynSetCover T C n)).toNat
    have hk_eq : (k : ℕ∞) = subcoverMincard F (dynSetCover T C n) := ENat.natCast_toNat hn_fin
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (one_le_toNat_subcoverMincard_dynSetCover hF hT hC n)
    have hlog : ENNReal.log (subcoverMincard F (dynSetCover T C n)).toENNReal =
        (akmLogSubcoverSeq T F C n : EReal) := by
      rw [← hk_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.log_ofReal_of_pos hk_pos, akmLogSubcoverSeq_apply]
    rw [hlog, EReal.coe_div]; rfl
  exact (htend.congr' (hev.mono fun _ hn ↦ hn.symm)).limsup_eq

/-- Lower and upper AKM cover entropies coincide when $T(F) \subseteq F$. -/
theorem akmCoverEntropyInf_eq_akmCoverEntropy {T : X → X} {F : Set X} (hT : MapsTo T F F)
    (C : Set (Set X)) : akmCoverEntropyInf T F C = akmCoverEntropy T F C := by
  refine le_antisymm expGrowthInf_le_expGrowthSup ?_
  have hmul_pow : ∀ m q : ℕ,
      subcoverMincard F (dynSetCover T C (m * q)) ≤
        subcoverMincard F (dynSetCover T C m) ^ q := fun m q ↦ by
    induction q with
    | zero =>
      rw [mul_zero, pow_zero]
      exact (subcoverMincard_le_card (G := {Set.univ}) (by simp [dynSetCover])
        (by intro x _; simp)).trans (by simp)
    | succ q ih =>
      calc subcoverMincard F (dynSetCover T C (m * (q + 1)))
          = subcoverMincard F (dynSetCover T C (m * q + m)) := by rw [Nat.mul_succ]
        _ ≤ subcoverMincard F (dynSetCover T C (m * q)) *
              subcoverMincard F (dynSetCover T C m) :=
            subcoverMincard_dynSetCover_add_le hT C (m * q) m
        _ ≤ subcoverMincard F (dynSetCover T C m) ^ (q + 1) := by
            rw [pow_succ]; exact mul_le_mul_left ih _
  have h_le_div : ∀ m : ℕ, m ≠ 0 →
      akmCoverEntropy T F C ≤ ENNReal.log (subcoverMincard F (dynSetCover T C m)) / m := by
    intro m hm
    have cv_mono : Monotone fun k ↦ (subcoverMincard F (dynSetCover T C k)).toENNReal :=
      fun _ _ hkm ↦ ENat.toENNReal_mono (subcoverMincard_dynSetCover_monotone T F C hkm)
    have hcomp := cv_mono.expGrowthSup_comp_mul hm
    rw [mul_comm, ← EReal.div_eq_iff (natCast_ne_bot m) (natCast_ne_top m)
      (Nat.cast_ne_zero.2 hm)] at hcomp
    rw [akmCoverEntropy, ← hcomp]
    apply monotone_div_right_of_nonneg m.cast_nonneg'
    rw [← expGrowthSup_pow]
    refine expGrowthSup_monotone fun q ↦ ?_
    rw [← ENat.toENNReal_pow]; exact ENat.toENNReal_mono (hmul_pow m q)
  refine (le_liminf_of_le) (eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩)
  exact h_le_div m (Nat.one_le_iff_ne_zero.1 hm)

/-- Lower and upper AKM open-cover entropies coincide when $T(F) \subseteq F$. -/
theorem akmEntropyInf_eq_akmEntropy [TopologicalSpace X] {T : X → X} {F : Set X}
    (hT : MapsTo T F F) : akmEntropyInf T F = akmEntropy T F := by
  simp_rw [akmEntropyInf, akmEntropy, akmCoverEntropyInf_eq_akmCoverEntropy hT]

end SubcoverMincardAndAKM

section BowenDinaburgAndSemiconj

/-! ### Bowen–Dinaburg Equivalence and Semiconjugacy -/

/-- Lebesgue-number comparison (without continuity of $T$): for every compact forward-invariant
subset $F$ of a uniform space $X$ and every open cover $\mathcal{V}$ of $F$, there exists an
entourage $U \in \mathcal{U}$ such that $N(F, \mathcal{V}_T^{(n)}) \le N_{\mathrm{cov}}(T, F, U, n)$
for all $n \in \mathbb{N}$. -/
theorem exists_entourage_subcoverMincard_le_coverMincard {X : Type*} [UniformSpace X]
    {T : X → X} {F : Set X} {V : Set (Set X)}
    (hF : IsCompact F) (hT : MapsTo T F F) (hV : IsOpenCover F V) :
    ∃ U ∈ 𝓤 X, ∀ n : ℕ, subcoverMincard F (dynSetCover T V n) ≤ coverMincard T F U n := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hFnemp
  · exact ⟨univ, univ_mem, fun _ ↦ by simp⟩
  obtain ⟨(W : SetRel X X), hW_uni, hW_leb⟩ := lebesgue_number_lemma_sUnion hF hV.1 hV.2
  obtain ⟨(U : SetRel X X), hU_uni, hU_symm, hU_comp⟩ := comp_symm_mem_uniformity_sets hW_uni
  refine ⟨U, hU_uni, fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [coverMincard_zero T hFnemp U, subcoverMincard_dynSetCover_zero T hFnemp V]
  | succ n =>
    rcases eq_top_or_lt_top (coverMincard T F U (n + 1)) with htop | hfin
    · exact htop ▸ le_top
    obtain ⟨s, hs_cov, hs_card⟩ := (coverMincard_finite_iff T F U (n + 1)).mp hfin
    obtain ⟨t, ht_cov, ht_card, ht_inter⟩ := hs_cov.nonempty_inter
    have h_ball_sub : ∀ x ∈ t, ∃ E ∈ dynSetCover T V (n + 1),
        (dynEntourage T U (n + 1)).ball x ⊆ E := fun x hx ↦ by
      obtain ⟨y, hy_ball, hyF⟩ := ht_inter x hx
      choose A hAV hAW using fun k : Fin (n + 1) ↦ hW_leb (T^[(k : ℕ)] y) (hT.iterate k.val hyF)
      refine ⟨⋂ k : Fin (n + 1), T^[(k : ℕ)] ⁻¹' A k, ⟨A, hAV, rfl⟩, fun z hz ↦ ?_⟩
      simp only [mem_iInter, mem_preimage]
      intro k; rw [mem_ball_dynEntourage] at hz hy_ball
      exact hAW k (hU_comp (SetRel.prodMk_mem_comp (hz k.val k.isLt) (SetRel.symm U
        (hy_ball k.val k.isLt))))
    choose! g hg_mem hg_sub using h_ball_sub
    let G : Finset (Set X) := t.image g
    have hG_sub : (G : Set (Set X)) ⊆ dynSetCover T V (n + 1) := fun E hE ↦ by
      rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩; exact hg_mem x hx
    have hG_cov : F ⊆ ⋃ E ∈ G, E := fun z hzF ↦ by
      obtain ⟨x, hx_coe, hzx⟩ := ht_cov hzF
      have hx : x ∈ t := Finset.mem_coe.mp hx_coe
      exact mem_iUnion₂.mpr ⟨g x, Finset.mem_image_of_mem g hx, hg_sub x hx hzx⟩
    calc subcoverMincard F (dynSetCover T V (n + 1))
        ≤ (G.card : ℕ∞) := subcoverMincard_le_card hG_sub hG_cov
      _ ≤ (t.card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
      _ ≤ coverMincard T F U (n + 1) := (WithTop.coe_le_coe.mpr ht_card).trans_eq hs_card

/-- Without continuity of $T$, on any compact forward-invariant subset $F$ of a uniform space,
$h_{\mathrm{AKM}}(T, F) \le h_{\mathrm{top}}(T, F)$. -/
theorem akmEntropy_le_coverEntropy {X : Type*} [UniformSpace X] {T : X → X} {F : Set X}
    (hF : IsCompact F) (hT : MapsTo T F F) : akmEntropy T F ≤ coverEntropy T F := by
  refine iSup₂_le fun V hV ↦ ?_
  obtain ⟨U, hU_uni, hle⟩ := exists_entourage_subcoverMincard_le_coverMincard hF hT hV
  exact (expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono (hle n)).trans
    (coverEntropyEntourage_le_coverEntropy T F hU_uni)

/-- Without continuity of $T$, on any compact forward-invariant subset $F$ of a uniform space,
$\underline{h}_{\mathrm{AKM}}(T, F) \le \underline{h}_{\mathrm{top}}(T, F)$. -/
theorem akmEntropyInf_le_coverEntropyInf {X : Type*} [UniformSpace X] {T : X → X} {F : Set X}
    (hF : IsCompact F) (hT : MapsTo T F F) : akmEntropyInf T F ≤ coverEntropyInf T F := by
  rw [akmEntropyInf_eq_akmEntropy hT, coverEntropyInf_eq_coverEntropy T hT]
  exact akmEntropy_le_coverEntropy hF hT

private lemma exists_openCover_coverMincard_le_subcoverMincard {X : Type*} [UniformSpace X]
    {T : X → X} {F : Set X} {U : SetRel X X} (hU : U ∈ 𝓤 X) :
    ∃ W : Set (Set X), IsOpenCover F W ∧
      ∀ n : ℕ, 1 ≤ n → coverMincard T F U n ≤ subcoverMincard F (dynSetCover T W n) := by
  classical
  obtain ⟨(V : SetRel X X), hV_uni, hV_open, hV_symm, hV_comp⟩ :=
    comp_open_symm_mem_uniformity_sets hU
  let W : Set (Set X) := Set.range (fun z : X ↦ V.ball z)
  have hW_open : IsOpenCover F W := by
    refine ⟨?_, fun x _ ↦ mem_sUnion.mpr ⟨V.ball x, ⟨x, rfl⟩, refl_mem_uniformity hV_uni⟩⟩
    rintro A ⟨z, rfl⟩; exact hV_open.preimage (continuous_id.prodMk continuous_const)
  refine ⟨W, hW_open, fun n hn ↦ ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hFnemp
  · simp
  have hX : Nonempty X := hFnemp.nonempty
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rcases eq_top_or_lt_top (subcoverMincard F (dynSetCover T W (m + 1))) with htop | hfin
  · exact htop ▸ le_top
  obtain ⟨G, hG_sub, hG_cov, hG_card⟩ :=
    (subcoverMincard_finite_iff F (dynSetCover T W (m + 1))).mp hfin
  let G' : Finset (Set X) := {B ∈ G | (F ∩ B).Nonempty}
  have hG'_cov : F ⊆ ⋃ B ∈ G', B := fun y hyF ↦ by
    obtain ⟨B, hBG, hyB⟩ := mem_iUnion₂.mp (hG_cov hyF)
    exact mem_iUnion₂.mpr ⟨B, Finset.mem_filter.mpr ⟨hBG, ⟨y, hyF, hyB⟩⟩, hyB⟩
  have h_pt : ∀ B ∈ G', ∃ x : X, B ⊆ (dynEntourage T U (m + 1)).ball x := fun B hBG' ↦ by
    obtain ⟨hBG, x, _, hxB⟩ := Finset.mem_filter.mp hBG'
    obtain ⟨A, hAW, rfl⟩ := hG_sub hBG
    have hz_ex : ∀ k : Fin (m + 1), ∃ z : X, V.ball z = A k := fun k ↦ mem_range.mp (hAW k)
    choose z hz_eq using hz_ex
    refine ⟨x, fun y hyB ↦ ?_⟩
    rw [mem_ball_dynEntourage]; intro k hk
    simp only [mem_iInter, mem_preimage] at hyB hxB
    have hy_k : T^[k] y ∈ V.ball (z ⟨k, hk⟩) := by rw [hz_eq ⟨k, hk⟩]; exact hyB ⟨k, hk⟩
    have hx_k : T^[k] x ∈ V.ball (z ⟨k, hk⟩) := by rw [hz_eq ⟨k, hk⟩]; exact hxB ⟨k, hk⟩
    exact hV_comp (SetRel.prodMk_mem_comp hy_k (SetRel.symm V hx_k))
  choose! f hf using h_pt
  let s : Finset X := G'.image f
  have hs_cov : IsDynCoverOf T F U (m + 1) s := fun y hyF ↦ by
    obtain ⟨B, hBG', hyB⟩ := mem_iUnion₂.mp (hG'_cov hyF)
    exact ⟨f B, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hBG'), hf B hBG' hyB⟩
  calc coverMincard T F U (m + 1)
      ≤ (s.card : ℕ∞) := hs_cov.coverMincard_le_card
    _ ≤ (G'.card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
    _ ≤ subcoverMincard F (dynSetCover T W (m + 1)) :=
          (WithTop.coe_le_coe.mpr (Finset.card_filter_le _ _)).trans_eq hG_card

/-- On any uniform space $X$, Bowen–Dinaburg uniform cover entropy is bounded above by
Adler–Konheim–McAndrew open-cover entropy: $h_{\mathrm{top}}(T, F) \le h_{\mathrm{AKM}}(T, F)$. -/
theorem coverEntropy_le_akmEntropy {X : Type*} [UniformSpace X] (T : X → X) (F : Set X) :
    coverEntropy T F ≤ akmEntropy T F := by
  refine iSup₂_le fun U hU ↦ ?_
  obtain ⟨W, hW_open, hle⟩ := exists_openCover_coverMincard_le_subcoverMincard (T := T) (F := F) hU
  have hev : (fun n ↦ (coverMincard T F U n).toENNReal) ≤ᶠ[atTop]
      (fun n ↦ (subcoverMincard F (dynSetCover T W n)).toENNReal) :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ ENat.toENNReal_mono (hle n hn)⟩
  exact (expGrowthSup_eventually_monotone hev).trans
    (le_iSup₂ (f := fun (W : Set (Set X)) (_ : IsOpenCover F W) ↦ akmCoverEntropy T F W) W hW_open)

/-- On any uniform space $X$, $\underline{h}_{\mathrm{top}}(T, F) \le
\underline{h}_{\mathrm{AKM}}(T, F)$. -/
theorem coverEntropyInf_le_akmEntropyInf {X : Type*} [UniformSpace X] (T : X → X) (F : Set X) :
    coverEntropyInf T F ≤ akmEntropyInf T F := by
  refine iSup₂_le fun U hU ↦ ?_
  obtain ⟨W, hW_open, hle⟩ := exists_openCover_coverMincard_le_subcoverMincard (T := T) (F := F) hU
  have hev : (fun n ↦ (coverMincard T F U n).toENNReal) ≤ᶠ[atTop]
      (fun n ↦ (subcoverMincard F (dynSetCover T W n)).toENNReal) :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ ENat.toENNReal_mono (hle n hn)⟩
  exact (expGrowthInf_eventually_monotone hev).trans
    (le_iSup₂ (f := fun (W : Set (Set X)) (_ : IsOpenCover F W) ↦ akmCoverEntropyInf T F W) W
      hW_open)

/-- Bowen–Dinaburg equivalence: on any compact forward-invariant subset $F$ of a uniform space $X$,
$h_{\mathrm{AKM}}(T, F) = h_{\mathrm{top}}(T, F)$ (and in particular for continuous $T$). -/
theorem akmEntropy_eq_coverEntropy {X : Type*} [UniformSpace X] {T : X → X} {F : Set X}
    (hF : IsCompact F) (hT : MapsTo T F F) : akmEntropy T F = coverEntropy T F :=
  le_antisymm (akmEntropy_le_coverEntropy hF hT) (coverEntropy_le_akmEntropy T F)

/-- Bowen–Dinaburg equivalence for lower entropies on compact forward-invariant $F$:
$\underline{h}_{\mathrm{AKM}}(T, F) = \underline{h}_{\mathrm{top}}(T, F)$. -/
theorem akmEntropyInf_eq_coverEntropyInf {X : Type*} [UniformSpace X] {T : X → X} {F : Set X}
    (hF : IsCompact F) (hT : MapsTo T F F) : akmEntropyInf T F = coverEntropyInf T F :=
  le_antisymm (akmEntropyInf_le_coverEntropyInf hF hT) (coverEntropyInf_le_akmEntropyInf T F)

private lemma dynSetCover_coverPreimage_of_semiconj {Z Y : Type*} {R : Z → Z} {S : Y → Y}
    {φ : Z → Y} (hconj : Semiconj φ R S) (V : Set (Set Y)) (n : ℕ) :
    dynSetCover R (coverPreimage φ V) (n + 1) = coverPreimage φ (dynSetCover S V (n + 1)) := by
  ext E; simp only [mem_dynSetCover_succ_iff, mem_coverPreimage_iff]
  constructor
  · rintro ⟨A, hAV, rfl⟩
    choose B hBV hB_eq using hAV
    refine ⟨⋂ k : Fin (n + 1), S^[(k : ℕ)] ⁻¹' B k, ⟨B, hBV, rfl⟩, ?_⟩
    ext z; simp only [mem_preimage, mem_iInter]
    exact forall_congr' fun k ↦ by rw [← (hconj.iterate_right k.val).eq z, ← mem_preimage, hB_eq k]
  · rintro ⟨_, ⟨B, hBV, rfl⟩, rfl⟩
    refine ⟨fun k ↦ φ ⁻¹' B k, fun k ↦ ⟨B k, hBV k, rfl⟩, ?_⟩
    ext z; simp only [mem_preimage, mem_iInter]
    exact forall_congr' fun k ↦ by rw [← (hconj.iterate_right k.val).eq z]

/-- Semiconjugacy invariance of minimal subcover cardinalities along pulled-back covers. -/
theorem subcoverMincard_dynSetCover_of_semiconj {Z Y : Type*} {R : Z → Z} {S : Y → Y}
    {φ : Z → Y} (hconj : Semiconj φ R S) (E : Set Z) (V : Set (Set Y)) (n : ℕ) :
    subcoverMincard E (dynSetCover R (coverPreimage φ V) n) =
      subcoverMincard (φ '' E) (dynSetCover S V n) := by
  cases n with
  | zero =>
    rcases E.eq_empty_or_nonempty with rfl | hEnemp
    · simp
    · rw [subcoverMincard_dynSetCover_zero R hEnemp,
        subcoverMincard_dynSetCover_zero S (hEnemp.image φ)]
  | succ n =>
    rw [dynSetCover_coverPreimage_of_semiconj hconj V n, subcoverMincard_coverPreimage]

/-- Semiconjugacy invariance of upper AKM cover entropy along a pulled-back cover. -/
theorem akmCoverEntropy_coverPreimage_of_semiconj {Z Y : Type*} {R : Z → Z} {S : Y → Y}
    {φ : Z → Y} (hconj : Semiconj φ R S) (E : Set Z) (V : Set (Set Y)) :
    akmCoverEntropy R E (coverPreimage φ V) = akmCoverEntropy S (φ '' E) V := by
  simp_rw [akmCoverEntropy, subcoverMincard_dynSetCover_of_semiconj hconj E V]

/-- Semiconjugacy invariance of lower AKM cover entropy along a pulled-back cover. -/
theorem akmCoverEntropyInf_coverPreimage_of_semiconj {Z Y : Type*} {R : Z → Z} {S : Y → Y}
    {φ : Z → Y} (hconj : Semiconj φ R S) (E : Set Z) (V : Set (Set Y)) :
    akmCoverEntropyInf R E (coverPreimage φ V) = akmCoverEntropyInf S (φ '' E) V := by
  simp_rw [akmCoverEntropyInf, subcoverMincard_dynSetCover_of_semiconj hconj E V]

/-- Topological semiconjugacy monotonicity for upper Adler–Konheim–McAndrew open-cover entropy: if
$\varphi : Z \to Y$ is continuous and $\varphi \circ R = S \circ \varphi$, then
$h_{\mathrm{AKM}}(S, \varphi(E)) \le h_{\mathrm{AKM}}(R, E)$ for every subset $E \subseteq Z$. -/
theorem akmEntropy_image_le_of_semiconj {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {R : Z → Z} {S : Y → Y} {φ : Z → Y} (hφ : Continuous φ) (hconj : Semiconj φ R S)
    (E : Set Z) : akmEntropy S (φ '' E) ≤ akmEntropy R E := by
  refine iSup₂_le fun V hV ↦ ?_
  rw [← akmCoverEntropy_coverPreimage_of_semiconj hconj E V]
  exact le_iSup₂ (f := fun (U : Set (Set Z)) (_ : IsOpenCover E U) ↦ akmCoverEntropy R E U)
    (coverPreimage φ V) (hV.coverPreimage hφ)

/-- Topological semiconjugacy monotonicity for lower open-cover entropy: if $\varphi$ is
continuous and $\varphi \circ R = S \circ \varphi$, then
$\underline{h}_{\mathrm{AKM}}(S, \varphi(E)) \le \underline{h}_{\mathrm{AKM}}(R, E)$. -/
theorem akmEntropyInf_image_le_of_semiconj {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {R : Z → Z} {S : Y → Y} {φ : Z → Y} (hφ : Continuous φ) (hconj : Semiconj φ R S)
    (E : Set Z) : akmEntropyInf S (φ '' E) ≤ akmEntropyInf R E := by
  refine iSup₂_le fun V hV ↦ ?_
  rw [← akmCoverEntropyInf_coverPreimage_of_semiconj hconj E V]
  exact le_iSup₂ (f := fun (U : Set (Set Z)) (_ : IsOpenCover E U) ↦ akmCoverEntropyInf R E U)
    (coverPreimage φ V) (hV.coverPreimage hφ)

private lemma semiconj_symm_homeomorph {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {R : Z → Z} {S : Y → Y} (φ : Z ≃ₜ Y) (hconj : Semiconj φ R S) : Semiconj φ.symm S R :=
  fun y ↦ φ.injective <| by rw [φ.apply_symm_apply, hconj.eq (φ.symm y), φ.apply_symm_apply]

/-- Homeomorphic conjugacy invariance for upper open-cover entropy: if $\varphi : Z \simeq_t Y$
conjugates $R$ to $S$, then $h_{\mathrm{AKM}}(S, \varphi(E)) = h_{\mathrm{AKM}}(R, E)$. -/
theorem akmEntropy_image_homeomorph {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {R : Z → Z} {S : Y → Y} (φ : Z ≃ₜ Y) (hconj : Semiconj φ R S) (E : Set Z) :
    akmEntropy S (φ '' E) = akmEntropy R E := by
  refine le_antisymm (akmEntropy_image_le_of_semiconj φ.continuous hconj E) ?_
  have hle := akmEntropy_image_le_of_semiconj φ.symm.continuous
    (semiconj_symm_homeomorph φ hconj) (φ '' E)
  have himg : φ.symm '' (φ '' E) = E := by ext z; simp
  rwa [himg] at hle

/-- Homeomorphic conjugacy invariance for lower open-cover entropy: if $\varphi : Z \simeq_t Y$
conjugates $R$ to $S$, then $\underline{h}_{\mathrm{AKM}}(S, \varphi(E)) =
\underline{h}_{\mathrm{AKM}}(R, E)$. -/
theorem akmEntropyInf_image_homeomorph {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {R : Z → Z} {S : Y → Y} (φ : Z ≃ₜ Y) (hconj : Semiconj φ R S) (E : Set Z) :
    akmEntropyInf S (φ '' E) = akmEntropyInf R E := by
  refine le_antisymm (akmEntropyInf_image_le_of_semiconj φ.continuous hconj E) ?_
  have hle := akmEntropyInf_image_le_of_semiconj φ.symm.continuous
    (semiconj_symm_homeomorph φ hconj) (φ '' E)
  have himg : φ.symm '' (φ '' E) = E := by ext z; simp
  rwa [himg] at hle

/-- Homeomorphic conjugacy invariance of Bowen–Dinaburg uniform cover entropy on compact
$T_1$-invariant subsets: $h_{\mathrm{top}}(T_2, \varphi(K)) = h_{\mathrm{top}}(T_1, K)$. -/
theorem coverEntropy_image_homeomorph {X₁ X₂ : Type*} [UniformSpace X₁] [UniformSpace X₂]
    {T₁ : X₁ → X₁} {T₂ : X₂ → X₂} {K : Set X₁} (φ : X₁ ≃ₜ X₂)
    (hK : IsCompact K) (hinv : MapsTo T₁ K K) (hconj : Semiconj φ T₁ T₂) :
    coverEntropy T₂ (φ '' K) = coverEntropy T₁ K := by
  have hK₂ : IsCompact (φ '' K) := hK.image φ.continuous
  have hinv₂ : MapsTo T₂ (φ '' K) (φ '' K) := by
    rintro _ ⟨x, hx, rfl⟩; rw [← hconj.eq x]; exact mem_image_of_mem φ (hinv hx)
  rw [← akmEntropy_eq_coverEntropy hK₂ hinv₂, ← akmEntropy_eq_coverEntropy hK hinv,
    akmEntropy_image_homeomorph φ hconj K]

/-- Full-space homeomorphic conjugacy invariance of Bowen–Dinaburg uniform cover entropy on compact
uniform spaces: $h_{\mathrm{top}}(T_2, X_2) = h_{\mathrm{top}}(T_1, X_1)$. -/
theorem coverEntropy_univ_homeomorph {X₁ X₂ : Type*} [UniformSpace X₁] [UniformSpace X₂]
    [CompactSpace X₁] {T₁ : X₁ → X₁} {T₂ : X₂ → X₂} (φ : X₁ ≃ₜ X₂)
    (hconj : Semiconj φ T₁ T₂) : coverEntropy T₂ Set.univ = coverEntropy T₁ Set.univ := by
  have h := coverEntropy_image_homeomorph φ isCompact_univ (mapsTo_univ T₁ _) hconj
  rwa [Set.image_univ, φ.surjective.range_eq] at h

end BowenDinaburgAndSemiconj

end Dynamics
