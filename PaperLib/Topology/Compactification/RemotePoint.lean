module

public import PaperLib.Topology.Compactification.Realcompact
public import PaperLib.Topology.Compactification.StoneCechChar
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UrysohnsLemma

/-!
# Remote Points, $R$-Ultrafilters, and Dow's Existence Theorem

This module develops remote points of Stone--Čech remainders on canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms:

1. **Remote points and topological invariance**: `TopologicalSpace.IsRemotePoint` for points
   $p \in \beta X \setminus \eta_X(X)$ avoiding the closures $\overline{\eta_X(N)}$ of all
   nowhere dense subsets $N \subseteq X$, `TopologicalSpace.HasRemotePoint`, and homeomorphism
   invariance `Homeomorph.hasRemotePoint_iff` via `stoneCechCongr`.
2. **Family bases and $R$-ultrafilters**: `TopologicalSpace.HasSetBase`,
   `TopologicalSpace.IsFamilyUltrafilter`, and
   `TopologicalSpace.IsClosedOpenZeroCozeroUltrafilter`, characterizing filters that have bases
   of open, closed, zero, and cozero sets and decide every member of each family.
3. **Bardyla--Šupina characterization**:
   `exists_isRemotePoint_iff_exists_isClosedOpenZeroCozeroUltrafilter`
   and `hasRemotePoint_iff_exists_isClosedOpenZeroCozeroUltrafilter`, showing that for any
   Tychonoff space $X$, $\beta X$ contains a remote point iff $X$ admits a closed-open-zero-cozero
   ultrafilter without cluster points.
4. **Dow / van Douwen existence theorem**:
   `TopologicalSpace.hasRemotePoint_of_separableSpace_of_metrizableSpace`, establishing that every
   non-compact separable metrizable space has a remote point via a locally finite family of
   separated balls and a nested finite-intersection combinatorial family.
5. **Concrete positive and negative witnesses**: `TopologicalSpace.hasRemotePoint_nat`,
   `TopologicalSpace.hasRemotePoint_real`, and `TopologicalSpace.not_hasRemotePoint_of_compactSpace`
   (including `Unit` and `unitInterval`).

## Main declarations

- `TopologicalSpace.IsRemotePoint`, `TopologicalSpace.HasRemotePoint`,
  `Homeomorph.isRemotePoint_stoneCechCongr_iff`, `Homeomorph.hasRemotePoint_iff`: remote points,
  existence predicate, and homeomorphism invariance.
- `TopologicalSpace.HasSetBase`, `TopologicalSpace.IsFamilyUltrafilter`,
  `TopologicalSpace.IsClosedOpenZeroCozeroUltrafilter`: set-base filters and closed-open-zero-cozero
  ultrafilters.
- `TopologicalSpace.exists_isRemotePoint_iff_exists_isClosedOpenZeroCozeroUltrafilter`,
  `TopologicalSpace.hasRemotePoint_iff_exists_isClosedOpenZeroCozeroUltrafilter`: the
  Bardyla--Šupina ultrafilter characterization of remote points.
- `TopologicalSpace.hasRemotePoint_of_separableSpace_of_metrizableSpace`: Dow / van Douwen
  existence theorem for non-compact separable metrizable spaces.
- `TopologicalSpace.hasRemotePoint_nat`, `TopologicalSpace.hasRemotePoint_real`,
  `TopologicalSpace.not_hasRemotePoint_of_compactSpace`, `TopologicalSpace.not_hasRemotePoint_unit`,
  `TopologicalSpace.not_hasRemotePoint_unitInterval`: nontrivial positive and negative witnesses.

## References

* Serhii Bardyla, *Extensions of Hindman's theorem via finite colorings of topological groups*,
  arXiv:2608.31088 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology unitInterval

universe u v

namespace TopologicalSpace

/-! ### 1. Remote points and homeomorphism invariance -/

section RemotePointDefs

/-- A point $p \in \beta X$ is a *remote point* of $X$ if it lies in the Stone--Čech remainder
$\beta X \setminus \eta_X(X)$ and outside $\overline{\eta_X(N)}$ for every nowhere dense subset
$N \subseteq X$. -/
def IsRemotePoint {X : Type u} [TopologicalSpace X] (p : StoneCech X) : Prop :=
  p ∈ compactificationRemainder (stoneCechUnit (α := X)) ∧
    ∀ N : Set X, IsNowhereDense N → p ∉ closure (stoneCechUnit '' N)

/-- A topological space $X$ *has a remote point* if it is Tychonoff ($T_{3\frac{1}{2}}$) and
`StoneCech X` contains at least one remote point of $X$. -/
def HasRemotePoint (X : Type u) [TopologicalSpace X] : Prop :=
  T35Space X ∧ ∃ p : StoneCech X, IsRemotePoint p

variable {X : Type u} [TopologicalSpace X]

/-- Definitional unfolding of `TopologicalSpace.IsRemotePoint`. -/
lemma isRemotePoint_def {p : StoneCech X} :
    IsRemotePoint p =
      (p ∈ compactificationRemainder (stoneCechUnit (α := X)) ∧
        ∀ N : Set X, IsNowhereDense N → p ∉ closure (stoneCechUnit '' N)) := rfl

/-- Membership and nowhere-dense characterization of `TopologicalSpace.IsRemotePoint`. -/
@[simp, grind =]
theorem isRemotePoint_iff {p : StoneCech X} :
    IsRemotePoint p ↔
      p ∈ compactificationRemainder (stoneCechUnit (α := X)) ∧
        ∀ N : Set X, IsNowhereDense N → p ∉ closure (stoneCechUnit '' N) := Iff.rfl

/-- A remote point lies in the Stone--Čech remainder. -/
theorem IsRemotePoint.mem_compactificationRemainder {p : StoneCech X} (hp : IsRemotePoint p) :
    p ∈ compactificationRemainder (stoneCechUnit (α := X)) := hp.1

/-- A remote point does not lie in `Set.range stoneCechUnit`. -/
theorem IsRemotePoint.notMem_range {p : StoneCech X} (hp : IsRemotePoint p) :
    p ∉ Set.range (stoneCechUnit (α := X)) := hp.1

/-- A remote point avoids `closure (stoneCechUnit '' N)` for every nowhere dense set $N$. -/
theorem IsRemotePoint.notMem_closure_image {p : StoneCech X} (hp : IsRemotePoint p)
    {N : Set X} (hN : IsNowhereDense N) :
    p ∉ closure (stoneCechUnit '' N) := hp.2 N hN

/-- Range-complement characterization of `TopologicalSpace.IsRemotePoint`. -/
theorem isRemotePoint_iff_notMem_range {p : StoneCech X} :
    IsRemotePoint p ↔
      p ∉ Set.range (stoneCechUnit (α := X)) ∧
        ∀ N : Set X, IsNowhereDense N → p ∉ closure (stoneCechUnit '' N) := Iff.rfl

private lemma closure_stoneCechUnit_image_closure (s : Set X) :
    closure (stoneCechUnit '' closure s) = closure (stoneCechUnit '' s) :=
  Subset.antisymm
    (closure_minimal (image_closure_subset_closure_image continuous_stoneCechUnit) isClosed_closure)
    (closure_mono (image_mono subset_closure))

/-- A point of `StoneCech X` is remote iff it lies in the remainder and avoids
`closure (stoneCechUnit '' N)` for all closed nowhere dense subsets $N \subseteq X$. -/
theorem isRemotePoint_iff_forall_isClosed {p : StoneCech X} :
    IsRemotePoint p ↔
      p ∈ compactificationRemainder (stoneCechUnit (α := X)) ∧
        ∀ N : Set X, IsClosed N → IsNowhereDense N → p ∉ closure (stoneCechUnit '' N) := by
  refine ⟨fun hp ↦ ⟨hp.1, fun N _ hN ↦ hp.2 N hN⟩, fun ⟨hp1, hp2⟩ ↦ ⟨hp1, fun N hN ↦ ?_⟩⟩
  rw [← closure_stoneCechUnit_image_closure N]
  exact hp2 (closure N) isClosed_closure hN.closure

/-- Definitional unfolding of `TopologicalSpace.HasRemotePoint`. -/
lemma hasRemotePoint_def :
    HasRemotePoint X = (T35Space X ∧ ∃ p : StoneCech X, IsRemotePoint p) := rfl

/-- Characterization of `TopologicalSpace.HasRemotePoint`. -/
@[simp, grind =]
theorem hasRemotePoint_iff :
    HasRemotePoint X ↔ T35Space X ∧ ∃ p : StoneCech X, IsRemotePoint p := Iff.rfl

/-- Every space with a remote point is Tychonoff ($T_{3\frac{1}{2}}$). -/
theorem HasRemotePoint.t35Space (h : HasRemotePoint X) : T35Space X := h.1

/-- Extract a remote point witness from `TopologicalSpace.HasRemotePoint`. -/
theorem HasRemotePoint.exists_isRemotePoint (h : HasRemotePoint X) :
    ∃ p : StoneCech X, IsRemotePoint p := h.2

end RemotePointDefs

end TopologicalSpace

namespace Homeomorph

section RemotePointInvariance

open TopologicalSpace

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

private lemma isRemotePoint_stoneCechCongr_of_isRemotePoint (e : X ≃ₜ Y) {p : StoneCech X}
    (hp : IsRemotePoint p) : IsRemotePoint (stoneCechCongr e p) := by
  refine ⟨?_, fun N hN hmem ↦ ?_⟩
  · rw [mem_compactificationRemainder_iff]
    rintro ⟨y, hy⟩
    have hin_range : stoneCechCongr e p ∈ Set.range (stoneCechUnit (α := Y)) := ⟨y, hy⟩
    rw [← stoneCechCongr_image_range_stoneCechUnit e] at hin_range
    obtain ⟨q, hq, hqe⟩ := hin_range
    exact hp.notMem_range ((stoneCechCongr e).injective hqe ▸ hq)
  · have hN' : IsNowhereDense (e.symm '' N) := e.symm.isInducing.isNowhereDense_image hN
    have himg : stoneCechCongr e '' (stoneCechUnit '' (e.symm '' N)) = stoneCechUnit '' N := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨_, ⟨y, hyN, rfl⟩, rfl⟩, rfl⟩
        exact ⟨y, hyN, by simp⟩
      · rintro ⟨y, hyN, rfl⟩
        exact ⟨stoneCechUnit (e.symm y), ⟨e.symm y, ⟨y, hyN, rfl⟩, rfl⟩, by simp⟩
    have hcl : closure (stoneCechUnit '' N) =
        stoneCechCongr e '' closure (stoneCechUnit '' (e.symm '' N)) := by
      rw [← himg, (stoneCechCongr e).image_closure]
    rw [hcl] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    exact hp.notMem_closure_image hN' ((stoneCechCongr e).injective hqe ▸ hq)

/-- A homeomorphism $e : X \simeq_{\mathrm{t}} Y$ preserves and reflects remote points via
`stoneCechCongr e`. -/
theorem isRemotePoint_stoneCechCongr_iff (e : X ≃ₜ Y) {p : StoneCech X} :
    IsRemotePoint (stoneCechCongr e p) ↔ IsRemotePoint p := by
  refine ⟨fun hp ↦ ?_, isRemotePoint_stoneCechCongr_of_isRemotePoint e⟩
  have hp' := isRemotePoint_stoneCechCongr_of_isRemotePoint e.symm hp
  have hcomp : stoneCechCongr e.symm (stoneCechCongr e p) = p := calc
    stoneCechCongr e.symm (stoneCechCongr e p) =
        ((stoneCechCongr e).trans (stoneCechCongr e.symm)) p := rfl
    _ = stoneCechCongr (e.trans e.symm) p := by rw [stoneCechCongr_trans]
    _ = stoneCechCongr (Homeomorph.refl X) p := by
      have he : e.trans e.symm = Homeomorph.refl X := by ext x; simp
      rw [he]
    _ = p := by rw [stoneCechCongr_refl]; rfl
  exact hcomp ▸ hp'

/-- Having a remote point is a topological invariant under homeomorphisms. -/
theorem hasRemotePoint_iff (e : X ≃ₜ Y) :
    HasRemotePoint X ↔ HasRemotePoint Y := by
  refine ⟨fun ⟨hT35, p, hp⟩ ↦ ?_, fun ⟨hT35, q, hq⟩ ↦ ?_⟩
  · exact ⟨@Topology.IsEmbedding.t35Space _ _ _ _ hT35 e.symm e.symm.isEmbedding,
      stoneCechCongr e p, (e.isRemotePoint_stoneCechCongr_iff).mpr hp⟩
  · refine ⟨@Topology.IsEmbedding.t35Space _ _ _ _ hT35 e e.isEmbedding,
      (stoneCechCongr e).symm q, ?_⟩
    rw [← e.isRemotePoint_stoneCechCongr_iff]
    simpa only [Homeomorph.apply_symm_apply] using hq

end RemotePointInvariance

end Homeomorph

namespace TopologicalSpace

/-! ### 2. Set bases, family ultrafilters, and closed-open-zero-cozero ultrafilters -/

section FamilyUltrafilters

variable {X : Type u}

/-- A filter $F$ on $X$ has a *base* in a family $\mathcal{A} \subseteq \mathcal{P}(X)$ if
every $s \in F$ contains some $b \in \mathcal{A} \cap F$. -/
def HasSetBase {X : Type u} (F : Filter X) (𝒜 : Set (Set X)) : Prop :=
  ∀ s ∈ F, ∃ b ∈ 𝒜, b ∈ F ∧ b ⊆ s

/-- Definitional unfolding of `TopologicalSpace.HasSetBase`. -/
lemma hasSetBase_def (F : Filter X) (𝒜 : Set (Set X)) :
    HasSetBase F 𝒜 = (∀ s ∈ F, ∃ b ∈ 𝒜, b ∈ F ∧ b ⊆ s) := rfl

/-- Characterization of `TopologicalSpace.HasSetBase`. -/
@[simp, grind =]
theorem hasSetBase_iff {F : Filter X} {𝒜 : Set (Set X)} :
    HasSetBase F 𝒜 ↔ ∀ s ∈ F, ∃ b ∈ 𝒜, b ∈ F ∧ b ⊆ s := Iff.rfl

/-- Extract a base element in `𝒜` contained in a filter member `s ∈ F`. -/
theorem HasSetBase.exists_mem_subset {F : Filter X} {𝒜 : Set (Set X)}
    (h : HasSetBase F 𝒜) {s : Set X} (hs : s ∈ F) :
    ∃ b ∈ 𝒜, b ∈ F ∧ b ⊆ s := h s hs

/-- Set bases are monotone in the family $\mathcal{A}$. -/
theorem HasSetBase.mono {F : Filter X} {𝒜 ℬ : Set (Set X)}
    (hAB : 𝒜 ⊆ ℬ) (h : HasSetBase F 𝒜) : HasSetBase F ℬ := fun s hs ↦
  let ⟨b, hbA, hbF, hbs⟩ := h s hs
  ⟨b, hAB hbA, hbF, hbs⟩

/-- A filter $F$ on $X$ is an *$\mathcal{A}$-ultrafilter* if $F$ is proper ($F \ne \bot$),
has a base in $\mathcal{A}$, and decides $A \in F \lor A^c \in F$ for every $A \in \mathcal{A}$. -/
def IsFamilyUltrafilter {X : Type u} (F : Filter X) (𝒜 : Set (Set X)) : Prop :=
  F.NeBot ∧ HasSetBase F 𝒜 ∧ ∀ A ∈ 𝒜, A ∈ F ∨ Aᶜ ∈ F

/-- Definitional unfolding of `TopologicalSpace.IsFamilyUltrafilter`. -/
lemma isFamilyUltrafilter_def (F : Filter X) (𝒜 : Set (Set X)) :
    IsFamilyUltrafilter F 𝒜 =
      (F.NeBot ∧ HasSetBase F 𝒜 ∧ ∀ A ∈ 𝒜, A ∈ F ∨ Aᶜ ∈ F) := rfl

/-- Characterization of `TopologicalSpace.IsFamilyUltrafilter`. -/
@[simp, grind =]
theorem isFamilyUltrafilter_iff {F : Filter X} {𝒜 : Set (Set X)} :
    IsFamilyUltrafilter F 𝒜 ↔ F.NeBot ∧ HasSetBase F 𝒜 ∧ ∀ A ∈ 𝒜, A ∈ F ∨ Aᶜ ∈ F := Iff.rfl

/-- An $\mathcal{A}$-ultrafilter is proper (`F.NeBot`). -/
theorem IsFamilyUltrafilter.neBot {F : Filter X} {𝒜 : Set (Set X)}
    (h : IsFamilyUltrafilter F 𝒜) : F.NeBot := h.1

/-- An $\mathcal{A}$-ultrafilter has a base in $\mathcal{A}$. -/
theorem IsFamilyUltrafilter.hasSetBase {F : Filter X} {𝒜 : Set (Set X)}
    (h : IsFamilyUltrafilter F 𝒜) : HasSetBase F 𝒜 := h.2.1

/-- An $\mathcal{A}$-ultrafilter contains every member of $\mathcal{A}$ or its complement. -/
theorem IsFamilyUltrafilter.mem_or_compl_mem {F : Filter X} {𝒜 : Set (Set X)}
    (h : IsFamilyUltrafilter F 𝒜) {A : Set X} (hA : A ∈ 𝒜) : A ∈ F ∨ Aᶜ ∈ F := h.2.2 A hA

/-- Every open dense subset of $X$ belongs to every open ultrafilter on $X$. -/
theorem IsFamilyUltrafilter.mem_of_dense_isOpen [TopologicalSpace X] {F : Filter X}
    (h : IsFamilyUltrafilter F {U : Set X | IsOpen U}) {U : Set X}
    (hUo : IsOpen U) (hUd : Dense U) : U ∈ F := by
  have := h.neBot
  rcases h.mem_or_compl_mem hUo with hU | hUc
  · exact hU
  · obtain ⟨V, hVo, hVF, hVsub⟩ := h.hasSetBase.exists_mem_subset hUc
    obtain ⟨x, hxV⟩ := F.nonempty_of_mem hVF
    obtain ⟨y, hyV, hyU⟩ := hUd.inter_open_nonempty V hVo ⟨x, hxV⟩
    exact False.elim (hVsub hyV hyU)

/-- A filter $F$ on a topological space $X$ is a *closed-open-zero-cozero ultrafilter*
(an $R$-ultrafilter) if it is an $\mathcal{A}$-ultrafilter simultaneously for open sets,
closed sets, zero sets, and cozero sets. -/
def IsClosedOpenZeroCozeroUltrafilter {X : Type u} [TopologicalSpace X] (F : Filter X) : Prop :=
  IsFamilyUltrafilter F {U : Set X | IsOpen U} ∧
    IsFamilyUltrafilter F {C : Set X | IsClosed C} ∧
      IsFamilyUltrafilter F (zeroSets X) ∧
        IsFamilyUltrafilter F (cozeroSets X)

/-- Definitional unfolding of `TopologicalSpace.IsClosedOpenZeroCozeroUltrafilter`. -/
lemma isClosedOpenZeroCozeroUltrafilter_def [TopologicalSpace X] (F : Filter X) :
    IsClosedOpenZeroCozeroUltrafilter F =
      (IsFamilyUltrafilter F {U : Set X | IsOpen U} ∧
        IsFamilyUltrafilter F {C : Set X | IsClosed C} ∧
          IsFamilyUltrafilter F (zeroSets X) ∧
            IsFamilyUltrafilter F (cozeroSets X)) := rfl

/-- Characterization of `TopologicalSpace.IsClosedOpenZeroCozeroUltrafilter`. -/
@[simp, grind =]
theorem isClosedOpenZeroCozeroUltrafilter_iff [TopologicalSpace X] {F : Filter X} :
    IsClosedOpenZeroCozeroUltrafilter F ↔
      IsFamilyUltrafilter F {U : Set X | IsOpen U} ∧
        IsFamilyUltrafilter F {C : Set X | IsClosed C} ∧
          IsFamilyUltrafilter F (zeroSets X) ∧
            IsFamilyUltrafilter F (cozeroSets X) := Iff.rfl

/-- Extract the open-ultrafilter component of a closed-open-zero-cozero ultrafilter. -/
theorem IsClosedOpenZeroCozeroUltrafilter.open_ultrafilter [TopologicalSpace X] {F : Filter X}
    (h : IsClosedOpenZeroCozeroUltrafilter F) :
    IsFamilyUltrafilter F {U : Set X | IsOpen U} := h.1

/-- Extract the closed-ultrafilter component of a closed-open-zero-cozero ultrafilter. -/
theorem IsClosedOpenZeroCozeroUltrafilter.closed_ultrafilter [TopologicalSpace X] {F : Filter X}
    (h : IsClosedOpenZeroCozeroUltrafilter F) :
    IsFamilyUltrafilter F {C : Set X | IsClosed C} := h.2.1

/-- Extract the zero-set ultrafilter component of a closed-open-zero-cozero ultrafilter. -/
theorem IsClosedOpenZeroCozeroUltrafilter.zero_ultrafilter [TopologicalSpace X] {F : Filter X}
    (h : IsClosedOpenZeroCozeroUltrafilter F) :
    IsFamilyUltrafilter F (zeroSets X) := h.2.2.1

/-- Extract the cozero-set ultrafilter component of a closed-open-zero-cozero ultrafilter. -/
theorem IsClosedOpenZeroCozeroUltrafilter.cozero_ultrafilter [TopologicalSpace X] {F : Filter X}
    (h : IsClosedOpenZeroCozeroUltrafilter F) :
    IsFamilyUltrafilter F (cozeroSets X) := h.2.2.2

/-- A closed-open-zero-cozero ultrafilter is proper (`F.NeBot`). -/
theorem IsClosedOpenZeroCozeroUltrafilter.neBot [TopologicalSpace X] {F : Filter X}
    (h : IsClosedOpenZeroCozeroUltrafilter F) : F.NeBot := h.open_ultrafilter.neBot

/-- Every dense open subset of $X$ belongs to every closed-open-zero-cozero ultrafilter. -/
theorem IsClosedOpenZeroCozeroUltrafilter.mem_of_dense_isOpen [TopologicalSpace X] {F : Filter X}
    (h : IsClosedOpenZeroCozeroUltrafilter F) {U : Set X} (hUo : IsOpen U) (hUd : Dense U) :
    U ∈ F :=
  h.open_ultrafilter.mem_of_dense_isOpen hUo hUd

end FamilyUltrafilters

/-! ### 3. Bardyla--Šupina characterization of remote points -/

section BardylaSupina

variable {X : Type u} [TopologicalSpace X]

private lemma isNowhereDense_frontier_of_isOpen {U : Set X} (hU : IsOpen U) :
    IsNowhereDense (frontier U) := by
  rw [IsClosed.isNowhereDense_iff isClosed_frontier, ← frontier_compl]
  exact interior_frontier hU.isClosed_compl

private lemma IsRemotePoint.comap_mem_or_compl_mem_of_isOpen {p : StoneCech X}
    (hp : IsRemotePoint p) {U : Set X} (hUo : IsOpen U) :
    U ∈ Filter.comap (stoneCechUnit (α := X)) (𝓝 p) ∨
      Uᶜ ∈ Filter.comap (stoneCechUnit (α := X)) (𝓝 p) := by
  classical
  have hnd : IsNowhereDense (frontier U) := isNowhereDense_frontier_of_isOpen hUo
  have hp_not : p ∉ closure (stoneCechUnit '' frontier U) := hp.notMem_closure_image hnd
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  obtain ⟨f, hfc, hfp, hf_fr⟩ := CompletelyRegularSpace.completely_regular p
    (closure (stoneCechUnit '' frontier U)) isClosed_closure hp_not
  let g : C(StoneCech X, unitInterval) :=
    ⟨fun y ↦ unitInterval.symm (f y), unitInterval.continuous_symm.comp hfc⟩
  have hgp : g p = 1 := by simp [g, hfp]
  have hg_fr : ∀ y ∈ closure (stoneCechUnit '' frontier U), g y = 0 := fun y hy ↦ by
    simp [g, hf_fr hy]
  let h : X → unitInterval := fun x ↦
    if x ∈ U then
      ⟨max 0 (2 * (g (stoneCechUnit x) : ℝ) - 1),
        le_max_left _ _,
        max_le zero_le_one (by linarith [(g (stoneCechUnit x)).property.2])⟩
    else 0
  have hcont : Continuous h := by
    let O₁ : Set X := U
    let O₂ : Set X := (closure U)ᶜ ∪
      stoneCechUnit ⁻¹' {y : StoneCech X | (g y : ℝ) < 1 / 2}
    have hO₂o : IsOpen O₂ := isClosed_closure.isOpen_compl.union
      ((isOpen_lt (continuous_subtypeVal.comp g.continuous) continuous_const).preimage
        continuous_stoneCechUnit)
    let φ : X → unitInterval := fun x ↦
      ⟨max 0 (2 * (g (stoneCechUnit x) : ℝ) - 1),
        le_max_left _ _,
        max_le zero_le_one (by linarith [(g (stoneCechUnit x)).property.2])⟩
    have hφc : Continuous φ := Continuous.subtype_mk
      (continuous_const.max
        ((continuous_const.mul (continuous_subtypeVal.comp
          (g.continuous.comp continuous_stoneCechUnit))).sub continuous_const)) _
    have hO₁_eq : ∀ x ∈ O₁, h x = φ x := fun x hx ↦ by
      dsimp only [h]; split_ifs with hxU
      · rfl
      · exact False.elim (hxU hx)
    have hO₂_eq : ∀ x ∈ O₂, h x = 0 := by
      intro x hx
      rcases hx with hx_cl | hx_lt
      · have hxU : x ∉ U := fun hU ↦ hx_cl (subset_closure hU)
        dsimp only [h]; split_ifs; rfl
      · by_cases hxU : x ∈ U
        · have hle : 2 * (g (stoneCechUnit x) : ℝ) - 1 ≤ 0 := by
            change (g (stoneCechUnit x) : ℝ) < 1 / 2 at hx_lt
            linarith
          dsimp only [h]; split_ifs
          simp [max_eq_left hle]
        · dsimp only [h]; split_ifs; rfl
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxU : x ∈ O₁
    · exact (hφc.continuousAt).congr (Filter.eventually_of_mem (hUo.mem_nhds hxU)
        fun y hy ↦ (hO₁_eq y hy).symm)
    · have hxO₂ : x ∈ O₂ := by
        by_cases hx_cl : x ∈ closure U
        · right
          have hx_fr : x ∈ frontier U := ⟨hx_cl, by rwa [hUo.interior_eq]⟩
          have hg0 : g (stoneCechUnit x) = 0 := hg_fr _ (subset_closure ⟨x, hx_fr, rfl⟩)
          change (g (stoneCechUnit x) : ℝ) < 1 / 2
          rw [hg0, Set.Icc.coe_zero]
          norm_num
        · exact Or.inl hx_cl
      exact continuousAt_const.congr (Filter.eventually_of_mem (hO₂o.mem_nhds hxO₂)
        fun y hy ↦ (hO₂_eq y hy).symm)
  let H : StoneCech X → unitInterval := stoneCechExtend hcont
  have hHc : Continuous H := continuous_stoneCechExtend hcont
  let W : Set (StoneCech X) := {y : StoneCech X | (3 / 4 : ℝ) < (g y : ℝ)}
  have hWo : IsOpen W := isOpen_lt continuous_const (continuous_subtypeVal.comp g.continuous)
  have hpW : p ∈ W := by change (3 / 4 : ℝ) < (g p : ℝ); rw [hgp]; norm_num
  let S₁ : Set (StoneCech X) := closure (stoneCechUnit '' (stoneCechUnit ⁻¹' W ∩ U))
  let S₂ : Set (StoneCech X) := closure (stoneCechUnit '' (stoneCechUnit ⁻¹' W ∩ Uᶜ))
  have hW_sub : W ⊆ S₁ ∪ S₂ := by
    have himg : stoneCechUnit '' (stoneCechUnit ⁻¹' W ∩ U) ∪
        stoneCechUnit '' (stoneCechUnit ⁻¹' W ∩ Uᶜ) =
        W ∩ Set.range (stoneCechUnit (α := X)) := by
      rw [← image_union, ← inter_union_distrib_left, union_compl_self, inter_univ,
        image_preimage_eq_inter_range, inter_comm]
    calc
      W ⊆ closure (W ∩ Set.range (stoneCechUnit (α := X))) :=
        denseRange_stoneCechUnit.open_subset_closure_inter hWo
      _ = closure (stoneCechUnit '' (stoneCechUnit ⁻¹' W ∩ U) ∪
            stoneCechUnit '' (stoneCechUnit ⁻¹' W ∩ Uᶜ)) := by rw [himg]
      _ = S₁ ∪ S₂ := closure_union
  have hS₁_ge : ∀ q ∈ S₁, (1 / 2 : ℝ) ≤ (H q : ℝ) := by
    have hsub : S₁ ⊆ {q : StoneCech X | (1 / 2 : ℝ) ≤ (H q : ℝ)} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (continuous_subtypeVal.comp hHc))
      rintro _ ⟨x, ⟨hxW, hxU⟩, rfl⟩
      change (1 / 2 : ℝ) ≤ (H (stoneCechUnit x) : ℝ)
      dsimp only [H]
      rw [stoneCechExtend_stoneCechUnit]
      dsimp only [h]; split_ifs
      have hxW' : (3 / 4 : ℝ) < (g (stoneCechUnit x) : ℝ) := hxW
      exact le_max_of_le_right (by linarith)
    exact fun q hq ↦ hsub hq
  have hS₂_eq : ∀ q ∈ S₂, H q = 0 := by
    have hsub : S₂ ⊆ H ⁻¹' {0} := by
      refine closure_minimal ?_ (isClosed_singleton.preimage hHc)
      rintro _ ⟨x, ⟨_, hxUc⟩, rfl⟩
      dsimp only [H]
      rw [Set.mem_preimage, Set.mem_singleton_iff, stoneCechExtend_stoneCechUnit]
      dsimp only [h]; split_ifs with hxU
      · exact False.elim (hxUc hxU)
      · rfl
    exact fun q hq ↦ hsub hq
  rcases hW_sub hpW with hpS₁ | hpS₂
  · left
    have hp_not_S₂ : p ∉ S₂ := fun hp2 ↦ by
      have hge := hS₁_ge p hpS₁
      have heq : (H p : ℝ) = 0 := congrArg Subtype.val (hS₂_eq p hp2)
      linarith
    refine mem_comap.mpr ⟨W ∩ S₂ᶜ, (hWo.inter isClosed_closure.isOpen_compl).mem_nhds
      ⟨hpW, hp_not_S₂⟩, fun x ⟨hxW, hx_not⟩ ↦ ?_⟩
    by_contra hxUc
    exact hx_not (subset_closure ⟨x, ⟨hxW, hxUc⟩, rfl⟩)
  · right
    have hp_not_S₁ : p ∉ S₁ := fun hp1 ↦ by
      have hge := hS₁_ge p hp1
      have heq : (H p : ℝ) = 0 := congrArg Subtype.val (hS₂_eq p hpS₂)
      linarith
    refine mem_comap.mpr ⟨W ∩ S₁ᶜ, (hWo.inter isClosed_closure.isOpen_compl).mem_nhds
      ⟨hpW, hp_not_S₁⟩, fun x ⟨hxW, hx_not⟩ ↦ ?_⟩
    by_contra hx_not_Uc
    rw [mem_compl_iff, not_not] at hx_not_Uc
    exact hx_not (subset_closure ⟨x, ⟨hxW, hx_not_Uc⟩, rfl⟩)

/-- For any remote point $p$ of $X$, the trace filter `Filter.comap stoneCechUnit (𝓝 p)` is a
closed-open-zero-cozero ultrafilter on $X$ with no cluster points in $X$. -/
theorem IsRemotePoint.isClosedOpenZeroCozeroUltrafilter_comap {p : StoneCech X}
    (hp : IsRemotePoint p) :
    IsClosedOpenZeroCozeroUltrafilter (Filter.comap (stoneCechUnit (α := X)) (𝓝 p)) ∧
      ∀ x : X, ¬ ClusterPt x (Filter.comap (stoneCechUnit (α := X)) (𝓝 p)) := by
  let ι : X → StoneCech X := stoneCechUnit
  let F : Filter X := Filter.comap ι (𝓝 p)
  have hNeBot : F.NeBot := Filter.comap_neBot_iff.mpr fun {V} hV ↦ by
    obtain ⟨W, hWV, hWo, hpW⟩ := mem_nhds_iff.mp hV
    obtain ⟨_, ⟨hqW, x, rfl⟩⟩ := denseRange_stoneCechUnit.inter_open_nonempty W hWo ⟨p, hpW⟩
    exact ⟨x, hWV hqW⟩
  have hopen_base : HasSetBase F {U : Set X | IsOpen U} := fun s hs ↦ by
    obtain ⟨V, hVp, hVs⟩ := mem_comap.mp hs
    obtain ⟨W, hWV, hWo, hpW⟩ := mem_nhds_iff.mp hVp
    exact ⟨ι ⁻¹' W, hWo.preimage continuous_stoneCechUnit,
      preimage_mem_comap (hWo.mem_nhds hpW), (preimage_mono hWV).trans hVs⟩
  have hclosed_base : HasSetBase F {C : Set X | IsClosed C} := fun s hs ↦ by
    obtain ⟨V, hVp, hVs⟩ := mem_comap.mp hs
    obtain ⟨K, ⟨hKp, hKc⟩, hKV⟩ := (closed_nhds_basis p).mem_iff.mp hVp
    exact ⟨ι ⁻¹' K, hKc.preimage continuous_stoneCechUnit,
      preimage_mem_comap hKp, (preimage_mono hKV).trans hVs⟩
  have hzero_base : HasSetBase F (zeroSets X) := fun s hs ↦ by
    obtain ⟨V, hVp, hVs⟩ := mem_comap.mp hs
    obtain ⟨W, hWV, hWo, hpW⟩ := mem_nhds_iff.mp hVp
    have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
    obtain ⟨Z, hZ, hZp, hZW⟩ := exists_zeroSet_mem_nhds_subset_of_isOpen hWo hpW
    exact ⟨ι ⁻¹' Z, preimage_mem_zeroSets_of_continuous continuous_stoneCechUnit hZ,
      preimage_mem_comap hZp, (preimage_mono (hZW.trans hWV)).trans hVs⟩
  have hcozero_base : HasSetBase F (cozeroSets X) := fun s hs ↦ by
    obtain ⟨V, hVp, hVs⟩ := mem_comap.mp hs
    obtain ⟨W, hWV, hWo, hpW⟩ := mem_nhds_iff.mp hVp
    have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
    obtain ⟨C, hC, hpC, hCW⟩ := exists_cozeroSet_mem_subset_of_isOpen hWo hpW
    have hCp : C ∈ 𝓝 p := (isOpen_of_mem_cozeroSets hC).mem_nhds hpC
    exact ⟨ι ⁻¹' C, preimage_mem_cozeroSets_of_continuous continuous_stoneCechUnit hC,
      preimage_mem_comap hCp, (preimage_mono (hCW.trans hWV)).trans hVs⟩
  have hopen_dec : ∀ U : Set X, IsOpen U → U ∈ F ∨ Uᶜ ∈ F := fun _ hUo ↦
    hp.comap_mem_or_compl_mem_of_isOpen hUo
  refine ⟨⟨⟨hNeBot, hopen_base, hopen_dec⟩,
    ⟨hNeBot, hclosed_base, fun C hCc ↦ ?_⟩,
    ⟨hNeBot, hzero_base, fun Z hZ ↦ ?_⟩,
    ⟨hNeBot, hcozero_base, fun C hC ↦ hopen_dec C (isOpen_of_mem_cozeroSets hC)⟩⟩, fun x hcl ↦ ?_⟩
  · simpa only [or_comm, compl_compl] using hopen_dec Cᶜ hCc.isOpen_compl
  · simpa only [or_comm, compl_compl] using hopen_dec Zᶜ (isClosed_of_mem_zeroSets hZ).isOpen_compl
  · have : (𝓝 x ⊓ F).NeBot := hcl
    have hle : Filter.map ι (𝓝 x ⊓ F) ≤ 𝓝 (ι x) ⊓ 𝓝 p :=
      le_inf (Filter.map_mono inf_le_left |>.trans continuous_stoneCechUnit.continuousAt)
        (Filter.map_mono inf_le_right |>.trans tendsto_comap)
    have hne : (𝓝 (ι x) ⊓ 𝓝 p).NeBot := (Filter.map_neBot).mono hle
    exact hp.notMem_range ⟨x, eq_of_nhds_neBot hne⟩

/-- In a Tychonoff space, every closed-open-zero-cozero ultrafilter with no cluster points in $X$
yields a remote point in `StoneCech X`. -/
theorem exists_isRemotePoint_of_isClosedOpenZeroCozeroUltrafilter [T35Space X]
    {F : Filter X} (hF : IsClosedOpenZeroCozeroUltrafilter F)
    (hfree : ∀ x : X, ¬ ClusterPt x F) :
    ∃ p : StoneCech X, IsRemotePoint p := by
  classical
  let ι : X → StoneCech X := stoneCechUnit
  let 𝒞 : Set X → Set (StoneCech X) := fun C ↦
    if C ∈ F ∧ IsClosed C then closure (ι '' C) else Set.univ
  have h𝒞_closed : ∀ C, IsClosed (𝒞 C) := fun C ↦ by
    dsimp only [𝒞]; split_ifs <;> [exact isClosed_closure; exact isClosed_univ]
  have h_nonempty : (Set.univ ∩ ⋂ C : Set X, 𝒞 C).Nonempty := by
    by_contra h_empty
    have hdisj : Disjoint (Set.univ : Set (StoneCech X)) (⋂ C : Set X, 𝒞 C) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h_empty)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed 𝒞 h𝒞_closed hdisj
    have := hF.neBot
    have hinter_mem : (⋂ C ∈ t, if C ∈ F ∧ IsClosed C then C else Set.univ) ∈ F := by
      refine (Filter.biInter_finset_mem t).mpr fun C _ ↦ ?_
      split_ifs with hC
      · exact hC.1
      · exact Filter.univ_mem
    obtain ⟨x, hx⟩ := F.nonempty_of_mem hinter_mem
    refine Set.disjoint_left.mp ht (Set.mem_univ (ι x)) (Set.mem_iInter₂.mpr fun C hCt ↦ ?_)
    have hxC := Set.mem_iInter₂.mp hx C hCt
    dsimp only [𝒞]
    split_ifs at hxC ⊢ with hC
    · exact subset_closure ⟨x, hxC, rfl⟩
    · exact Set.mem_univ _
  obtain ⟨p, -, hp_inter⟩ := h_nonempty
  have hp_mem : ∀ C ∈ F, IsClosed C → p ∈ closure (ι '' C) := fun C hCF hCc ↦ by
    have h1 := Set.mem_iInter.mp hp_inter C
    dsimp only [𝒞] at h1
    split_ifs at h1 with hC
    · exact h1
    · exact False.elim (hC ⟨hCF, hCc⟩)
  refine ⟨p, ?_, fun N hN hpN ↦ ?_⟩
  · rw [mem_compactificationRemainder_iff]
    rintro ⟨x, hx⟩
    have hnot : ¬ ClusterPt x F := hfree x
    rw [ClusterPt, not_neBot, Filter.inf_eq_bot_iff] at hnot
    obtain ⟨U, hUx, s, hsF, hUs⟩ := hnot
    obtain ⟨O, hOU, hOo, hxO⟩ := mem_nhds_iff.mp hUx
    have hsOc : s ⊆ Oᶜ := fun y hys hyO ↦ by
      have hy_inter : y ∈ U ∩ s := ⟨hOU hyO, hys⟩
      rw [hUs] at hy_inter
      exact hy_inter
    have hOcF : Oᶜ ∈ F := Filter.mem_of_superset hsF hsOc
    have hpOc : p ∈ closure (ι '' Oᶜ) := hp_mem Oᶜ hOcF hOo.isClosed_compl
    have hxOc : ι x ∈ closure (ι '' Oᶜ) := by change stoneCechUnit x ∈ _; rw [hx]; exact hpOc
    have hx_cl : x ∈ closure Oᶜ := by
      rw [isInducing_stoneCechUnit.closure_eq_preimage_closure_image]
      exact hxOc
    rw [hOo.isClosed_compl.closure_eq] at hx_cl
    exact hx_cl hxO
  · let U : Set X := (closure N)ᶜ
    have hUo : IsOpen U := isClosed_closure.isOpen_compl
    have hUd : Dense U :=
      (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, hN.closure⟩).2
    have hUF : U ∈ F := hF.mem_of_dense_isOpen hUo hUd
    obtain ⟨W, hW_coz, hWF, hWU⟩ := hF.cozero_ultrafilter.hasSetBase.exists_mem_subset hUF
    obtain ⟨Z, hZ_zero, hZF, hZW⟩ := hF.zero_ultrafilter.hasSetBase.exists_mem_subset hWF
    have hpZ : p ∈ closure (ι '' Z) := hp_mem Z hZF (isClosed_of_mem_zeroSets hZ_zero)
    have hdisj_ZWc : Disjoint Z Wᶜ := Set.disjoint_compl_right_iff_subset.mpr hZW
    have hdisj_cl : Disjoint (closure (ι '' Z)) (closure (ι '' Wᶜ)) :=
      disjoint_closure_stoneCechUnit_of_mem_zeroSets hZ_zero
        (compl_mem_zeroSets_iff.mpr hW_coz) hdisj_ZWc
    have hNWc : N ⊆ Wᶜ := subset_closure.trans (subset_compl_comm.mp hWU)
    exact Set.disjoint_left.mp hdisj_cl hpZ (closure_mono (image_mono hNWc) hpN)

/-- **Bardyla--Šupina Theorem**: in any Tychonoff space $X$, `StoneCech X` contains a remote point
if and only if $X$ admits a closed-open-zero-cozero ultrafilter with no cluster points in $X$. -/
theorem exists_isRemotePoint_iff_exists_isClosedOpenZeroCozeroUltrafilter [T35Space X] :
    (∃ p : StoneCech X, IsRemotePoint p) ↔
      ∃ F : Filter X, IsClosedOpenZeroCozeroUltrafilter F ∧ ∀ x : X, ¬ ClusterPt x F :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨Filter.comap (stoneCechUnit (α := X)) (𝓝 p),
    hp.isClosedOpenZeroCozeroUltrafilter_comap⟩,
   fun ⟨_, hF, hfree⟩ ↦ exists_isRemotePoint_of_isClosedOpenZeroCozeroUltrafilter hF hfree⟩

/-- For any Tychonoff space $X$, `HasRemotePoint X` holds iff $X$ admits a
closed-open-zero-cozero ultrafilter with no cluster points in $X$. -/
theorem hasRemotePoint_iff_exists_isClosedOpenZeroCozeroUltrafilter [T35Space X] :
    HasRemotePoint X ↔
      ∃ F : Filter X, IsClosedOpenZeroCozeroUltrafilter F ∧ ∀ x : X, ¬ ClusterPt x F := by
  rw [hasRemotePoint_iff, exists_isRemotePoint_iff_exists_isClosedOpenZeroCozeroUltrafilter]
  exact and_iff_right inferInstance

/-- Unconditional Bardyla--Šupina equivalence for `HasRemotePoint X`: $X$ has a remote point iff
$X$ is Tychonoff and admits a closed-open-zero-cozero ultrafilter without cluster points. -/
theorem hasRemotePoint_iff_t35Space_and_exists :
    HasRemotePoint X ↔
      T35Space X ∧
        ∃ F : Filter X, IsClosedOpenZeroCozeroUltrafilter F ∧ ∀ x : X, ¬ ClusterPt x F := by
  refine ⟨fun ⟨hT35, hrem⟩ ↦ ⟨hT35, ?_⟩, fun ⟨hT35, hex⟩ ↦ ⟨hT35, ?_⟩⟩
  · exact exists_isRemotePoint_iff_exists_isClosedOpenZeroCozeroUltrafilter.mp hrem
  · exact exists_isRemotePoint_iff_exists_isClosedOpenZeroCozeroUltrafilter.mpr hex

end BardylaSupina

/-! ### 4. Dow / van Douwen existence theorem for non-compact separable metrizable spaces -/

section DowTheorem

private lemma exists_seq_no_tendsto_of_not_compactSpace {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] (hnc : ¬ CompactSpace X) :
    ∃ x : ℕ → X, Function.Injective x ∧
      ∀ (l : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (x ∘ φ) atTop (𝓝 l) := by
  have hnot_seq : ¬ SeqCompactSpace X := fun _ ↦ hnc (LindelofSpace.compactSpace)
  rw [seqCompactSpace_iff, IsSeqCompact] at hnot_seq
  push Not at hnot_seq
  obtain ⟨y, -, hy⟩ := hnot_seq
  have hfin_fiber : ∀ a : X, {k : ℕ | y k = a}.Finite := fun a ↦ by
    by_contra hinf
    have h_gt : ∀ m : ℕ, ∃ k : ℕ, m < k ∧ y k = a := fun m ↦ by
      by_contra hnone
      push Not at hnone
      exact hinf ((Set.finite_Iic m).subset fun k hk ↦ le_of_not_gt fun hlt ↦ hnone k hlt hk)
    let φ : ℕ → ℕ := Nat.rec (h_gt 0).choose fun _ prev ↦ (h_gt prev).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
      (h_gt (φ n)).choose_spec.1
    have hφ_const : (y ∘ φ) = fun _ ↦ a := funext fun n ↦ by
      cases n with
      | zero => exact (h_gt 0).choose_spec.2
      | succ n => exact (h_gt (φ n)).choose_spec.2
    refine hy a (Set.mem_univ a) φ hφ_mono ?_
    rw [hφ_const]
    exact tendsto_const_nhds
  have hstep : ∀ (n : ℕ) (prev : Fin n → ℕ),
      ∃ k : ℕ, (∀ i : Fin n, prev i < k) ∧ (∀ i : Fin n, y k ≠ y (prev i)) := by
    intro n prev
    let S : Set ℕ := ⋃ i : Fin n, {k : ℕ | y k = y (prev i)}
    have hSfin : S.Finite := Set.finite_iUnion fun i ↦ hfin_fiber (y (prev i))
    let m₁ : ℕ := Finset.univ.sup prev + 1
    have hm₁ : ∀ i : Fin n, prev i < m₁ := fun i ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := prev) (Finset.mem_univ i))
    have h_exists : ∃ k : ℕ, m₁ ≤ k ∧ k ∉ S := by
      by_contra hnone
      push Not at hnone
      exact (Set.Ici_infinite m₁).not_finite (hSfin.subset fun k hk ↦ hnone k hk)
    obtain ⟨k, hk1, hk2⟩ := h_exists
    refine ⟨k, fun i ↦ lt_of_lt_of_le (hm₁ i) hk1, fun i hyeq ↦ hk2 ?_⟩
    exact Set.mem_iUnion.mpr ⟨i, hyeq⟩
  let prefixSeq : ∀ n : ℕ, Fin n → ℕ :=
    Nat.rec Fin.elim0 fun n prev ↦ Fin.snoc prev (hstep n prev).choose
  let build : ℕ → ℕ := fun n ↦ prefixSeq (n + 1) (Fin.last n)
  have hprefix_eq : ∀ (n m : ℕ) (hm : m < n), prefixSeq n ⟨m, hm⟩ = build m := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ n ih =>
      intro m hm
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
      · have hcast : (⟨m, hm⟩ : Fin (n + 1)) = (⟨m, hlt⟩ : Fin n).castSucc := rfl
        rw [hcast]
        dsimp only [prefixSeq]
        rw [Fin.snoc_castSucc]
        exact ih m hlt
      · rfl
  have hbuild_spec : ∀ n : ℕ,
      (∀ (m : ℕ), m < n → build m < build n) ∧
        (∀ (m : ℕ), m < n → y (build n) ≠ y (build m)) := fun n ↦ by
    have hfind := (hstep n (prefixSeq n)).choose_spec
    have hlast : build n = (hstep n (prefixSeq n)).choose := by
      dsimp only [build, prefixSeq]
      exact Fin.snoc_last _ _
    rw [hlast]
    exact ⟨fun m hm ↦ hprefix_eq n m hm ▸ hfind.1 ⟨m, hm⟩,
      fun m hm ↦ hprefix_eq n m hm ▸ hfind.2 ⟨m, hm⟩⟩
  have hmono : StrictMono build := strictMono_nat_of_lt_succ fun n ↦
    (hbuild_spec (n + 1)).1 n (Nat.lt_succ_self n)
  refine ⟨y ∘ build, fun a b hab ↦ ?_,
    fun l φ hφ ht ↦ hy l (Set.mem_univ l) (build ∘ φ) (hmono.comp hφ) ht⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact False.elim ((hbuild_spec b).2 a hlt hab.symm)
  · rfl
  · exact False.elim ((hbuild_spec a).2 b hgt hab)

private lemma exists_disjoint_ball_family_of_not_tendsto {X : Type u} [MetricSpace X]
    {x : ℕ → X} (hinj : Function.Injective x)
    (hnot : ∀ (l : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (x ∘ φ) atTop (𝓝 l)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ (∀ n, r n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ m n, m ≠ n → 3 * r n ≤ dist (x n) (x m)) ∧
      (∀ m n, m ≠ n →
        Disjoint (closure (Metric.ball (x m) (r m / 2)))
          (closure (Metric.ball (x n) (r n / 2)))) ∧
      LocallyFinite (fun n ↦ closure (Metric.ball (x n) (r n / 2))) := by
  have hsep : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, m ≠ n → δ ≤ dist (x n) (x m) := by
    intro n
    let skip : ℕ → ℕ := fun k ↦ if k < n then k else k + 1
    have hskip_mono : StrictMono skip := fun a b hab ↦ by
      dsimp only [skip]; split_ifs <;> omega
    let z : ℕ → X := x ∘ skip
    have hz_not : ∀ (l : X) (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (z ∘ φ) atTop (𝓝 l) :=
      fun l φ hφ ht ↦ hnot l (skip ∘ φ) (hskip_mono.comp hφ) ht
    have hclosed : IsClosed (Set.range z) := isClosed_range_of_not_tendsto hz_not
    have hx_not : x n ∉ Set.range z := by
      rintro ⟨k, hk⟩
      have hkeq : skip k = n := hinj hk
      dsimp only [skip] at hkeq
      split_ifs at hkeq <;> omega
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (x n) hx_not
    refine ⟨δ, hδ_pos, fun m hm ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hm_in_ball : x m ∈ Metric.ball (x n) δ := by rwa [Metric.mem_ball, dist_comm]
    have hm_in_range : x m ∈ Set.range z := by
      rcases lt_or_gt_of_ne hm with hmn | hnm
      · exact ⟨m, by simp [z, skip, hmn]⟩
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hnm
        refine ⟨n + k, ?_⟩
        simp only [z, Function.comp_apply, skip]
        split_ifs with hlt2
        · omega
        · rw [show n + k + 1 = m by omega]
    exact (hδ_ball hm_in_ball) hm_in_range
  choose δ hδ_pos hδ_le using hsep
  let r : ℕ → ℝ := fun n ↦ min (1 / ((n : ℝ) + 1)) (δ n / 3)
  let V : ℕ → Set X := fun n ↦ Metric.ball (x n) (r n / 2)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ lt_min (by positivity) (by linarith [hδ_pos n])
  have hr_bound : ∀ n, r n ≤ 1 / ((n : ℝ) + 1) := fun n ↦ min_le_left _ _
  have hr_sep : ∀ m n, m ≠ n → 3 * r n ≤ dist (x n) (x m) := fun m n hmn ↦ by
    have h3 : 3 * r n ≤ δ n := by linarith [min_le_right (1 / ((n : ℝ) + 1)) (δ n / 3)]
    exact h3.trans (hδ_le n m hmn)
  have hdisj : ∀ m n, m ≠ n → Disjoint (closure (V m)) (closure (V n)) := by
    intro m n hmn
    rw [Set.disjoint_iff]
    intro z ⟨hzm, hzn⟩
    have hm_le : dist z (x m) ≤ r m / 2 :=
      Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hzm)
    have hn_le : dist z (x n) ≤ r n / 2 :=
      Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hzn)
    have hdist_tri : dist (x n) (x m) ≤ r n / 2 + r m / 2 := calc
      dist (x n) (x m) ≤ dist (x n) z + dist z (x m) := dist_triangle _ _ _
      _ = dist z (x n) + dist z (x m) := by rw [dist_comm (x n) z]
      _ ≤ r n / 2 + r m / 2 := add_le_add hn_le hm_le
    have h1 : 3 * r n ≤ dist (x n) (x m) := hr_sep m n hmn
    have h2 : 3 * r m ≤ dist (x n) (x m) := by rw [dist_comm]; exact hr_sep n m hmn.symm
    have hpos : 0 < dist (x n) (x m) := dist_pos.mpr (hinj.ne hmn.symm)
    linarith
  have hlf : LocallyFinite (fun n ↦ closure (V n)) := by
    intro y
    by_contra hnot_lf
    push Not at hnot_lf
    have hinf_k : ∀ k : ℕ,
        {n : ℕ | (closure (V n) ∩ Metric.ball y (1 / ((k : ℝ) + 1))).Nonempty}.Infinite := by
      intro k
      exact hnot_lf (Metric.ball y (1 / ((k : ℝ) + 1))) (Metric.ball_mem_nhds y (by positivity))
    have hstep_seq : ∀ (k : ℕ) (m : ℕ), ∃ n : ℕ, m < n ∧
        (closure (V n) ∩ Metric.ball y (1 / ((k : ℝ) + 1))).Nonempty := fun k m ↦ by
      by_contra hnone
      push Not at hnone
      have hsub : {n : ℕ | (closure (V n) ∩ Metric.ball y (1 / ((k : ℝ) + 1))).Nonempty} ⊆
          Set.Iic m := fun n hn ↦ le_of_not_gt fun hlt ↦
        (Set.not_nonempty_iff_eq_empty.mpr (hnone n hlt)) hn
      exact (hinf_k k) ((Set.finite_Iic m).subset hsub)
    let seq : ℕ → ℕ := Nat.rec (hstep_seq 0 0).choose fun k prev ↦
      (hstep_seq (k + 1) prev).choose
    have hseq_gt : ∀ k : ℕ, seq k < seq (k + 1) := fun k ↦
      (hstep_seq (k + 1) (seq k)).choose_spec.1
    have hseq_ne : ∀ k : ℕ,
        (closure (V (seq k)) ∩ Metric.ball y (1 / ((k : ℝ) + 1))).Nonempty := fun k ↦ by
      cases k with
      | zero => exact (hstep_seq 0 0).choose_spec.2
      | succ k => exact (hstep_seq (k + 1) (seq k)).choose_spec.2
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ hseq_gt
    choose z hzV hzy using hseq_ne
    refine hnot y seq hseq_mono ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hzV_le : dist (x (seq k)) (z k) ≤ r (seq k) / 2 := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall (hzV k))
    have hr_le : r (seq k) ≤ 1 / ((k : ℝ) + 1) := by
      refine (hr_bound (seq k)).trans (one_div_le_one_div_of_le (by positivity) ?_)
      gcongr; exact hseq_mono.id_le k
    have hzy_lt : dist (z k) y < 1 / ((k : ℝ) + 1) := Metric.mem_ball.mp (hzy k)
    have hk_pos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    have hk_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    calc
      dist (x (seq k)) y ≤ dist (x (seq k)) (z k) + dist (z k) y := dist_triangle _ _ _
      _ < r (seq k) / 2 + 1 / ((k : ℝ) + 1) := add_lt_add_of_le_of_lt hzV_le hzy_lt
      _ ≤ (1 / ((k : ℝ) + 1)) / 2 + 1 / ((k : ℝ) + 1) := by linarith
      _ ≤ (1 / ((K : ℝ) + 1)) + (1 / ((K : ℝ) + 1)) := by linarith
      _ < ε / 2 + ε / 2 := add_lt_add hK hK
      _ = ε := add_halves ε
  exact ⟨r, hr_pos, hr_bound, hr_sep, hdisj, hlf⟩

private lemma exists_basis_inside_ball {X : Type u} [MetricSpace X] [SecondCountableTopology X]
    {x : ℕ → X} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    ∃ B : ℕ → ℕ → Set X,
      (∀ n k, IsOpen (B n k)) ∧
      (∀ n k, (B n k).Nonempty) ∧
      (∀ n k, closure (B n k) ⊆ Metric.ball (x n) (r n / 2)) ∧
      (∀ n (O : Set X), IsOpen O → O.Nonempty → O ⊆ Metric.ball (x n) (r n / 2) →
        ∃ k, closure (B n k) ⊆ O) := by
  let V : ℕ → Set X := fun n ↦ Metric.ball (x n) (r n / 2)
  have hsub_ex : ∀ n (O : Set X), IsOpen O → O.Nonempty → O ⊆ V n →
      ∃ U ∈ countableBasis X, closure U ⊆ O := by
    intro n O hOo ⟨z, hzO⟩ hOV
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hOo z hzO
    obtain ⟨U, hUb, hzU, hU_ball⟩ :=
      (isBasis_countableBasis X).mem_nhds_iff.mp
        (Metric.ball_mem_nhds z (by positivity : 0 < ε / 2))
    refine ⟨U, hUb, ?_⟩
    calc
      closure U ⊆ closure (Metric.ball z (ε / 2)) := closure_mono hU_ball
      _ ⊆ Metric.closedBall z (ε / 2) := Metric.closure_ball_subset_closedBall
      _ ⊆ Metric.ball z ε := Metric.closedBall_subset_ball (by linarith)
      _ ⊆ O := hε_ball
  let ℬ : ℕ → Set (Set X) := fun n ↦ {U ∈ countableBasis X | closure U ⊆ V n}
  have hℬ_count : ∀ n, (ℬ n).Countable := fun n ↦
    (countable_countableBasis X).mono (fun _ h ↦ h.1)
  have hℬ_ne : ∀ n, (ℬ n).Nonempty := fun n ↦ by
    have hVo : IsOpen (V n) := Metric.isOpen_ball
    have hVne : (V n).Nonempty := ⟨x n, Metric.mem_ball_self (by linarith [hr n])⟩
    obtain ⟨U, hUb, hUV⟩ := hsub_ex n (V n) hVo hVne Subset.rfl
    exact ⟨U, hUb, hUV⟩
  choose B hB using fun n ↦ (hℬ_count n).exists_eq_range (hℬ_ne n)
  have hB_mem : ∀ n k, B n k ∈ ℬ n := fun n k ↦ by rw [hB n]; exact Set.mem_range_self k
  refine ⟨B, fun n k ↦ isOpen_of_mem_countableBasis (hB_mem n k).1,
    fun n k ↦ nonempty_of_mem_countableBasis (hB_mem n k).1,
    fun n k ↦ (hB_mem n k).2,
    fun n O hOo hOne hOV ↦ ?_⟩
  obtain ⟨U, hUb, hUO⟩ := hsub_ex n O hOo hOne hOV
  have hU_in : U ∈ Set.range (B n) := by rw [← hB n]; exact ⟨hUb, hUO.trans hOV⟩
  obtain ⟨k, rfl⟩ := hU_in
  exact ⟨k, hUO⟩

private noncomputable def dowPick {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (N : Set X) (n : ℕ) (T : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, closure (B n k) ⊆ (⋂ m ∈ T, B n m) \ closure N then h.choose else 0

private lemma dowPick_spec {X : Type u} [TopologicalSpace X] {B : ℕ → ℕ → Set X}
    {N : Set X} {n : ℕ} {T : Finset ℕ}
    (hex : ∃ k : ℕ, closure (B n k) ⊆ (⋂ m ∈ T, B n m) \ closure N) :
    closure (B n (dowPick B N n T)) ⊆ (⋂ m ∈ T, B n m) \ closure N := by
  classical
  dsimp only [dowPick]
  split_ifs
  exact hex.choose_spec

private noncomputable def dowBase {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (V : ℕ → Set X) (N : Set X) (n : ℕ) : Finset ℕ × ℕ := by
  classical
  exact if h : ∃ k : ℕ, closure (B n k) ⊆ V n \ closure N then
    ({h.choose}, h.choose + 1)
  else (∅, 0)

private noncomputable def dowValid {X : Type u} (B : ℕ → ℕ → Set X)
    (n M : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range M).powerset.filter (fun T ↦ T.Nonempty ∧ (⋂ m ∈ T, B n m).Nonempty)

private lemma mem_dowValid_iff {X : Type u} {B : ℕ → ℕ → Set X}
    {n M : ℕ} {T : Finset ℕ} :
    T ∈ dowValid B n M ↔
      T ∈ (Finset.range M).powerset ∧ T.Nonempty ∧ (⋂ m ∈ T, B n m).Nonempty := by
  classical
  exact Finset.mem_filter

private noncomputable def dowLevel {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (V : ℕ → Set X) (N : Set X) (n : ℕ) : ℕ → Finset ℕ × ℕ
  | 0 => dowBase B V N n
  | r + 1 =>
    let prev := dowLevel B V N n r
    let S' := prev.1 ∪ (dowValid B n prev.2).image (dowPick B N n)
    (S', max prev.2 (S'.sup id + 1))

private noncomputable def dowSet {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (V : ℕ → Set X) (N : Set X) (n r : ℕ) : Finset ℕ :=
  (dowLevel B V N n r).1

private noncomputable def dowBound {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (V : ℕ → Set X) (N : Set X) (n r : ℕ) : ℕ :=
  (dowLevel B V N n r).2

private lemma dowSet_zero_eq_singleton {X : Type u} [TopologicalSpace X] {B : ℕ → ℕ → Set X}
    {V : ℕ → Set X} {N : Set X} {n : ℕ}
    (hex : ∃ k : ℕ, closure (B n k) ⊆ V n \ closure N) :
    ∃ k₀ : ℕ, dowSet B V N n 0 = {k₀} ∧ closure (B n k₀) ⊆ V n \ closure N := by
  classical
  dsimp only [dowSet, dowLevel, dowBase]
  split_ifs
  exact ⟨_, rfl, hex.choose_spec⟩

private lemma dowSet_succ {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (V : ℕ → Set X) (N : Set X) (n r : ℕ) :
    dowSet B V N n (r + 1) =
      dowSet B V N n r ∪ (dowValid B n (dowBound B V N n r)).image (dowPick B N n) := rfl

private lemma dowBound_succ {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (V : ℕ → Set X) (N : Set X) (n r : ℕ) :
    dowBound B V N n (r + 1) =
      max (dowBound B V N n r) ((dowSet B V N n (r + 1)).sup id + 1) := rfl

private lemma dowSet_mono_succ {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (V : ℕ → Set X) (N : Set X) (n r : ℕ) :
    dowSet B V N n r ⊆ dowSet B V N n (r + 1) := by
  rw [dowSet_succ]
  exact Finset.subset_union_left

private lemma lt_dowBound_of_mem_dowSet {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (V : ℕ → Set X) (N : Set X) (n : ℕ) :
    ∀ (r : ℕ) {k : ℕ}, k ∈ dowSet B V N n r → k < dowBound B V N n r
  | 0, k, hk => by
    classical
    dsimp only [dowSet, dowBound, dowLevel, dowBase] at hk ⊢
    split_ifs at hk ⊢ with h
    · rw [Finset.mem_singleton] at hk; omega
    · simp at hk
  | r + 1, k, hk => by
    rw [dowBound_succ]
    have hle : k ≤ (dowSet B V N n (r + 1)).sup id := Finset.le_sup (f := id) hk
    exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)

private lemma nonempty_open_sdiff_closure_of_isNowhereDense {X : Type u} [TopologicalSpace X]
    {O N : Set X} (hOo : IsOpen O) (hOne : O.Nonempty) (hN : IsNowhereDense N) :
    (O \ closure N).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
  have hsub : O ⊆ interior (closure N) := interior_maximal h_empty hOo
  rw [hN] at hsub
  obtain ⟨x, hx⟩ := hOne
  exact hsub hx

private lemma dowLevel_disjoint_and_subset {X : Type u} [TopologicalSpace X]
    {B : ℕ → ℕ → Set X} {V : ℕ → Set X}
    (hBo : ∀ n k, IsOpen (B n k))
    (hBV : ∀ n k, closure (B n k) ⊆ V n)
    (hB_dense : ∀ n (O : Set X), IsOpen O → O.Nonempty → O ⊆ V n → ∃ k, closure (B n k) ⊆ O)
    (hVo : ∀ n, IsOpen (V n)) (hVne : ∀ n, (V n).Nonempty)
    {N : Set X} (hN : IsNowhereDense N) (n : ℕ) :
    ∀ (r : ℕ) {k : ℕ}, k ∈ dowSet B V N n r →
      closure (B n k) ⊆ V n ∧ Disjoint (closure (B n k)) (closure N)
  | 0, k, hk => by
    have hne : (V n \ closure N).Nonempty :=
      nonempty_open_sdiff_closure_of_isNowhereDense (hVo n) (hVne n) hN
    have hex : ∃ m : ℕ, closure (B n m) ⊆ V n \ closure N :=
      hB_dense n (V n \ closure N) ((hVo n).inter isClosed_closure.isOpen_compl) hne
        Set.sdiff_subset
    obtain ⟨k₀, hk₀_eq, hk₀_spec⟩ := dowSet_zero_eq_singleton hex
    rw [hk₀_eq, Finset.mem_singleton] at hk
    subst hk
    exact ⟨hk₀_spec.trans Set.sdiff_subset,
      Set.disjoint_left.mpr fun _ hy hyN ↦ (hk₀_spec hy).2 hyN⟩
  | r + 1, k, hk => by
    rw [dowSet_succ] at hk
    rcases Finset.mem_union.mp hk with hk_prev | hk_new
    · exact dowLevel_disjoint_and_subset hBo hBV hB_dense hVo hVne hN n r hk_prev
    · obtain ⟨T, hT_mem, rfl⟩ := Finset.mem_image.mp hk_new
      rw [mem_dowValid_iff] at hT_mem
      obtain ⟨_, hT_ne, hT_inter_ne⟩ := hT_mem
      let O : Set X := ⋂ m ∈ T, B n m
      have hOo : IsOpen O := isOpen_biInter_finset fun m _ ↦ hBo n m
      obtain ⟨m₀, hm₀⟩ := hT_ne
      have hOV : O ⊆ V n :=
        (Set.biInter_subset_of_mem hm₀).trans (subset_closure.trans (hBV n m₀))
      have hOne : (O \ closure N).Nonempty :=
        nonempty_open_sdiff_closure_of_isNowhereDense hOo hT_inter_ne hN
      have hex : ∃ m : ℕ, closure (B n m) ⊆ O \ closure N :=
        hB_dense n (O \ closure N) (hOo.inter isClosed_closure.isOpen_compl) hOne
          (Set.sdiff_subset.trans hOV)
      have hpick := dowPick_spec hex
      exact ⟨hpick.trans (Set.sdiff_subset.trans hOV),
        Set.disjoint_left.mpr fun _ hy hyN ↦ (hpick hy).2 hyN⟩

private lemma dow_inter_nonempty {X : Type u} [TopologicalSpace X]
    {B : ℕ → ℕ → Set X} {V : ℕ → Set X}
    (hBo : ∀ n k, IsOpen (B n k))
    (hBne : ∀ n k, (B n k).Nonempty)
    (hBV : ∀ n k, closure (B n k) ⊆ V n)
    (hB_dense : ∀ n (O : Set X), IsOpen O → O.Nonempty → O ⊆ V n → ∃ k, closure (B n k) ⊆ O)
    (hVo : ∀ n, IsOpen (V n)) (hVne : ∀ n, (V n).Nonempty)
    (n : ℕ) :
    ∀ (r : ℕ) (N : Fin (r + 1) → Set X), (∀ j, IsNowhereDense (N j)) →
      ∃ k : Fin (r + 1) → ℕ,
        (∀ j, k j ∈ dowSet B V (N j) n r) ∧ (⋂ j : Fin (r + 1), B n (k j)).Nonempty
  | 0, N, hN => by
    have hne : (V n \ closure (N 0)).Nonempty :=
      nonempty_open_sdiff_closure_of_isNowhereDense (hVo n) (hVne n) (hN 0)
    have hex : ∃ m : ℕ, closure (B n m) ⊆ V n \ closure (N 0) :=
      hB_dense n (V n \ closure (N 0)) ((hVo n).inter isClosed_closure.isOpen_compl) hne
        Set.sdiff_subset
    obtain ⟨k₀, hk₀_eq, _⟩ := dowSet_zero_eq_singleton hex
    refine ⟨fun _ ↦ k₀, fun j ↦ ?_, ?_⟩
    · rw [Fin.eq_zero j, hk₀_eq]
      exact Finset.mem_singleton_self _
    · obtain ⟨y, hy⟩ := hBne n k₀
      exact ⟨y, Set.mem_iInter.mpr fun _ ↦ hy⟩
  | r + 1, N, hN => by
    obtain ⟨jMax, _, hjMax⟩ := Finset.univ.exists_max_image
      (fun j : Fin (r + 2) ↦ dowBound B V (N j) n r) Finset.univ_nonempty
    let N' : Fin (r + 1) → Set X := fun i ↦ N (jMax.succAbove i)
    obtain ⟨k', hk'_mem, hk'_ne⟩ := dow_inter_nonempty hBo hBne hBV hB_dense hVo hVne n r N'
      fun i ↦ hN (jMax.succAbove i)
    let T : Finset ℕ := Finset.univ.image k'
    have hT_sub : T ⊆ Finset.range (dowBound B V (N jMax) n r) := by
      intro m hm
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_range]
      exact lt_of_lt_of_le (lt_dowBound_of_mem_dowSet B V (N' i) n r (hk'_mem i))
        (hjMax (jMax.succAbove i) (Finset.mem_univ _))
    have hT_ne : T.Nonempty := ⟨k' 0, Finset.mem_image_of_mem k' (Finset.mem_univ 0)⟩
    have hT_inter_eq : (⋂ m ∈ T, B n m) = ⋂ i : Fin (r + 1), B n (k' i) := by
      ext y
      simp only [Set.mem_iInter, Finset.mem_image, Finset.mem_univ, true_and, T]
      exact ⟨fun h i ↦ h (k' i) ⟨i, rfl⟩, fun h m ⟨i, hi⟩ ↦ hi ▸ h i⟩
    have hO_ne : (⋂ m ∈ T, B n m).Nonempty := hT_inter_eq ▸ hk'_ne
    have hO_open : IsOpen (⋂ m ∈ T, B n m) := isOpen_biInter_finset fun m _ ↦ hBo n m
    have ⟨m₀, hm₀⟩ := hT_ne
    have hO_sub_V : (⋂ m ∈ T, B n m) ⊆ V n :=
      (Set.biInter_subset_of_mem hm₀).trans (subset_closure.trans (hBV n m₀))
    have hex : ∃ m : ℕ, closure (B n m) ⊆ (⋂ m ∈ T, B n m) \ closure (N jMax) :=
      hB_dense n ((⋂ m ∈ T, B n m) \ closure (N jMax))
        (hO_open.inter isClosed_closure.isOpen_compl)
        (nonempty_open_sdiff_closure_of_isNowhereDense hO_open hO_ne (hN jMax))
        (Set.sdiff_subset.trans hO_sub_V)
    let kStar : ℕ := dowPick B (N jMax) n T
    have hkStar_mem : kStar ∈ dowSet B V (N jMax) n (r + 1) := by
      rw [dowSet_succ]
      refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
      rw [mem_dowValid_iff]
      exact ⟨Finset.mem_powerset.mpr hT_sub, hT_ne, hO_ne⟩
    have hkStar_sub : B n kStar ⊆ ⋂ i : Fin (r + 1), B n (k' i) :=
      subset_closure.trans ((dowPick_spec hex).trans (Set.sdiff_subset.trans hT_inter_eq.subset))
    let k : Fin (r + 2) → ℕ := jMax.insertNth kStar k'
    refine ⟨k, (Fin.forall_iff_succAbove jMax).mpr ⟨?_, fun i ↦ ?_⟩, ?_⟩
    · simpa [k] using hkStar_mem
    · simp only [k, Fin.insertNth_apply_succAbove]
      exact dowSet_mono_succ B V (N (jMax.succAbove i)) n r (hk'_mem i)
    · obtain ⟨y, hy⟩ := hBne n kStar
      refine ⟨y, Set.mem_iInter.mpr ((Fin.forall_iff_succAbove jMax).mpr ⟨?_, fun i ↦ ?_⟩)⟩
      · simpa [k] using hy
      · simp only [k, Fin.insertNth_apply_succAbove]
        exact Set.mem_iInter.mp (hkStar_sub hy) i

private noncomputable def dowPiece {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (V : ℕ → Set X) (N : Set X) (n : ℕ) : Set X :=
  ⋃ k ∈ dowSet B V N n n, closure (B n k)

private noncomputable def dowClosed {X : Type u} [TopologicalSpace X] (B : ℕ → ℕ → Set X)
    (V : ℕ → Set X) (N : Set X) (m : ℕ) : Set X :=
  ⋃ n ≥ m, dowPiece B V N n

private lemma hasRemotePoint_of_separableSpace_of_metricSpace {X : Type u} [MetricSpace X]
    [SeparableSpace X] (hnc : ¬ CompactSpace X) : HasRemotePoint X := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨x, hinj, hx_not⟩ := exists_seq_no_tendsto_of_not_compactSpace hnc
  obtain ⟨r, hr_pos, _, _, _, hlf⟩ :=
    exists_disjoint_ball_family_of_not_tendsto hinj hx_not
  let V : ℕ → Set X := fun n ↦ Metric.ball (x n) (r n / 2)
  have hVo : ∀ n, IsOpen (V n) := fun _ ↦ Metric.isOpen_ball
  have hVne : ∀ n, (V n).Nonempty := fun n ↦ ⟨x n, Metric.mem_ball_self (by linarith [hr_pos n])⟩
  obtain ⟨B, hBo, hBne, hBV, hB_dense⟩ := exists_basis_inside_ball (x := x) hr_pos
  have hPiece_closed : ∀ N n, IsClosed (dowPiece B V N n) := fun N n ↦
    isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  have hPiece_sub_V : ∀ {N} (hN : IsNowhereDense N) n, dowPiece B V N n ⊆ V n := fun hN n y hy ↦ by
    obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp hy
    exact (dowLevel_disjoint_and_subset hBo hBV hB_dense hVo hVne hN n n hk).1 hyk
  have hPiece_disj : ∀ {N} (hN : IsNowhereDense N) n,
      Disjoint (dowPiece B V N n) (closure N) := fun hN n ↦
    Set.disjoint_iUnion₂_left.mpr fun k hk ↦
      (dowLevel_disjoint_and_subset hBo hBV hB_dense hVo hVne hN n n hk).2
  have hClosed_isClosed : ∀ {N} (hN : IsNowhereDense N) m, IsClosed (dowClosed B V N m) := by
    intro N hN m
    have heq : dowClosed B V N m = ⋃ n : ℕ, (if m ≤ n then dowPiece B V N n else ∅) := by
      ext y; simp [dowClosed]
    rw [heq]
    have hlf_piece : LocallyFinite (fun n : ℕ ↦ if m ≤ n then dowPiece B V N n else ∅) :=
      hlf.subset fun n ↦ by
        split_ifs
        · exact (hPiece_sub_V hN n).trans subset_closure
        · exact Set.empty_subset _
    refine hlf_piece.isClosed_iUnion fun n ↦ ?_
    split_ifs
    · exact hPiece_closed N n
    · exact isClosed_empty
  have hClosed_disj : ∀ {N} (hN : IsNowhereDense N) m,
      Disjoint (dowClosed B V N m) (closure N) := fun hN m ↦
    Set.disjoint_iUnion₂_left.mpr fun n _ ↦ hPiece_disj hN n
  have hClosed_iInter_empty : ∀ {N} (hN : IsNowhereDense N),
      (⋂ m : ℕ, dowClosed B V N m) = ∅ := by
    intro N hN
    ext y
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hfin : {n : ℕ | y ∈ closure (V n)}.Finite := hlf.point_finite y
    obtain ⟨M, hM⟩ := hfin.bddAbove
    obtain ⟨n, hn, hyn⟩ := Set.mem_iUnion₂.mp (hy (M + 1))
    have hle : n ≤ M := hM (subset_closure (hPiece_sub_V hN n hyn))
    omega
  have hFIP : ∀ (t : Finset ({N : Set X // IsNowhereDense N} × ℕ)),
      (⋂ a ∈ t, dowClosed B V a.1.val a.2).Nonempty := by
    intro t
    by_cases ht : t = ∅
    · subst ht; exact ⟨x 0, by simp⟩
    · let m₀ : ℕ := t.sup Prod.snd
      let L := t.toList
      let n : ℕ := max m₀ L.length
      let N' : Fin (n + 1) → Set X := fun j ↦
        if h : j.val < L.length then L[j.val].1.val else ∅
      have hN' : ∀ j, IsNowhereDense (N' j) := fun j ↦ by
        dsimp only [N']; split_ifs with h
        · exact L[j.val].1.property
        · exact isNowhereDense_empty
      obtain ⟨k, hk_mem, hk_ne⟩ :=
        dow_inter_nonempty hBo hBne hBV hB_dense hVo hVne n n N' hN'
      obtain ⟨y, hy⟩ := hk_ne
      refine ⟨y, Set.mem_iInter₂.mpr fun a ha ↦ ?_⟩
      obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
      let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le (hi_lt.le.trans (le_max_right _ _))⟩
      have hjN : N' j = a.1.val := by
        dsimp only [N', j]
        split_ifs with hlt
        · exact congrArg (fun p ↦ p.1.val) hi_eq
        · exact False.elim (hlt hi_lt)
      have hy_piece : y ∈ dowPiece B V a.1.val n := by
        refine Set.mem_iUnion₂.mpr ⟨k j, ?_, subset_closure (Set.mem_iInter.mp hy j)⟩
        simpa [hjN] using hk_mem j
      exact Set.mem_iUnion₂.mpr ⟨n, (Finset.le_sup (f := Prod.snd) ha).trans (le_max_left _ _),
        hy_piece⟩
  let K : ({N : Set X // IsNowhereDense N} × ℕ) → Set (StoneCech X) := fun a ↦
    closure (stoneCechUnit '' dowClosed B V a.1.val a.2)
  have hK_inter : (Set.univ ∩ ⋂ a, K a).Nonempty := by
    by_contra h_empty
    have hdisj : Disjoint (Set.univ : Set (StoneCech X)) (⋂ a, K a) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h_empty)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed K (fun _ ↦ isClosed_closure) hdisj
    obtain ⟨y, hy⟩ := hFIP t
    refine Set.disjoint_left.mp ht (Set.mem_univ (stoneCechUnit y))
      (Set.mem_iInter₂.mpr fun a ha ↦ ?_)
    exact subset_closure ⟨y, Set.mem_iInter₂.mp hy a ha, rfl⟩
  obtain ⟨p, -, hp_inter⟩ := hK_inter
  have : T4Space X := inferInstance
  have : T35Space X := inferInstance
  refine ⟨this, p, ?_, fun N hN hpN ↦ ?_⟩
  · rw [mem_compactificationRemainder_iff]
    rintro ⟨z, hz⟩
    have hz_not : z ∉ ⋂ m : ℕ, dowClosed B V ∅ m := by
      rw [hClosed_iInter_empty isNowhereDense_empty]; exact Set.notMem_empty z
    rw [Set.mem_iInter] at hz_not
    push Not at hz_not
    obtain ⟨m, hm⟩ := hz_not
    have hp_cl : stoneCechUnit z ∈ closure (stoneCechUnit '' dowClosed B V ∅ m) :=
      hz ▸ Set.mem_iInter.mp hp_inter (⟨∅, isNowhereDense_empty⟩, m)
    have hz_cl : z ∈ closure (dowClosed B V ∅ m) := by
      rw [isInducing_stoneCechUnit.closure_eq_preimage_closure_image]; exact hp_cl
    rw [(hClosed_isClosed isNowhereDense_empty m).closure_eq] at hz_cl
    exact hm hz_cl
  · have hp_mem : p ∈ closure (stoneCechUnit '' dowClosed B V N 0) :=
      Set.mem_iInter.mp hp_inter (⟨N, hN⟩, 0)
    have hdisj_cl := disjoint_closure_stoneCechUnit_image_of_disjoint
      (hClosed_isClosed hN 0) isClosed_closure (hClosed_disj hN 0)
    exact Set.disjoint_left.mp hdisj_cl hp_mem
      (closure_mono (image_mono subset_closure) hpN)

/-- **Dow / van Douwen existence theorem**: every non-compact separable metrizable topological
space admits a remote point in its Stone--Čech remainder. -/
theorem hasRemotePoint_of_separableSpace_of_metrizableSpace {X : Type u} [TopologicalSpace X]
    [SeparableSpace X] [TopologicalSpace.MetrizableSpace X] (hnc : ¬ CompactSpace X) :
    HasRemotePoint X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact hasRemotePoint_of_separableSpace_of_metricSpace hnc

end DowTheorem

/-! ### 5. Concrete positive and negative witnesses -/

section Witnesses

/-- **Positive witness**: the discrete natural numbers $\mathbb{N}$ admit a remote point. -/
theorem hasRemotePoint_nat : HasRemotePoint ℕ :=
  hasRemotePoint_of_separableSpace_of_metrizableSpace
    (not_compactSpace_iff.mpr inferInstance)

/-- **Positive witness**: the real line $\mathbb{R}$ admits a remote point. -/
theorem hasRemotePoint_real : HasRemotePoint ℝ :=
  hasRemotePoint_of_separableSpace_of_metrizableSpace
    (not_compactSpace_iff.mpr inferInstance)

/-- **Negative witness**: no compact topological space admits a remote point. -/
theorem not_hasRemotePoint_of_compactSpace {X : Type u} [TopologicalSpace X] [CompactSpace X] :
    ¬ HasRemotePoint X := by
  rintro ⟨hT35, p, hp, _⟩
  have hempty : compactificationRemainder (stoneCechUnit (α := X)) = ∅ :=
    isHausdorffCompactification_stoneCechUnit.remainder_eq_empty_of_compactSpace
  rw [hempty] at hp
  exact hp

/-- `Unit` has no remote point. -/
theorem not_hasRemotePoint_unit : ¬ HasRemotePoint Unit :=
  not_hasRemotePoint_of_compactSpace

/-- The closed unit interval `[0, 1]` has no remote point. -/
theorem not_hasRemotePoint_unitInterval : ¬ HasRemotePoint unitInterval :=
  not_hasRemotePoint_of_compactSpace

end Witnesses

end TopologicalSpace
