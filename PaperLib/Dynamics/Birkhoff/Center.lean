module

public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Order.UpperLowerSetTopology

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Transfinite Nonwandering Hierarchy and Birkhoff's Center Theorem

This module develops George D. Birkhoff's transfinite nonwandering hierarchy, regional Baire
recurrence, countable ordinal stabilization, and Birkhoff's center theorem for self-maps
$f : X \to X$ on topological spaces, together with compact metric and finite Alexandrov upper-set
depth separation witnesses.

## Main declarations

- `Dynamics.restrictedNonwanderingSet`, `Dynamics.transfiniteNonwanderingSet`,
  `Dynamics.transfiniteNonwanderingCore`, `Dynamics.birkhoffCenter`: restricted nonwandering set,
  transfinite nonwandering hierarchy, transfinite core, and Birkhoff center.
- `IsClosed.restrictedNonwanderingSet`, `Dynamics.antitone_transfiniteNonwanderingSet`,
  `Dynamics.isClosed_transfiniteNonwanderingSet`, `Dynamics.mapsTo_transfiniteNonwanderingSet`,
  `Dynamics.birkhoffCenter_subset_transfiniteNonwanderingCore`: closedness, antitonicity, forward
  invariance, and containment of Birkhoff's center.
- `Dynamics.recurrentSet_mem_residual`,
  `Dynamics.nonwanderingSet_eq_univ_iff_birkhoffCenter_eq_univ`: Baire residual recurrence.
- `Dynamics.exists_countable_stabilization_transfiniteNonwanderingSet`,
  `Dynamics.transfiniteNonwanderingCore_eq_birkhoffCenter_of_isClosed_baire`,
  `Dynamics.transfiniteNonwanderingCore_eq_birkhoffCenter_of_polishSpace`,
  `Dynamics.transfiniteNonwanderingCore_eq_birkhoffCenter_of_compactSpace`: countable stabilization
  and Birkhoff's center theorem.
- `Dynamics.dyadicCompactSet`, `Dynamics.dyadicHalvingMap`, `Dynamics.upperFinPred`,
  `Dynamics.transfiniteNonwanderingSet_upperFinPred`: separation witnesses.
-/

@[expose] public section

namespace Dynamics

open Set Function Filter TopologicalSpace Cardinal Ordinal Topology
open scoped Topology

universe u

section Definitions

variable {X : Type u} [TopologicalSpace X]

/-- The restricted nonwandering set $\Omega(f|_S)$ of a self-map $f : X \to X$ on a subset
$S \subseteq X$, consisting of all $x \in S$ such that every ambient neighborhood
$U \in \mathcal{N}(x)$ admits $n \ge 1$ with $(U \cap S) \cap f^{-[n]}(U \cap S)$ nonempty. -/
def restrictedNonwanderingSet (f : X → X) (S : Set X) : Set X :=
  {x ∈ S | ∀ U ∈ 𝓝 x, ∃ n ≥ 1, ((U ∩ S) ∩ f^[n] ⁻¹' (U ∩ S)).Nonempty}

/-- Definitional unfolding of `Dynamics.restrictedNonwanderingSet`. -/
lemma restrictedNonwanderingSet_def (f : X → X) (S : Set X) :
    restrictedNonwanderingSet f S =
      {x ∈ S | ∀ U ∈ 𝓝 x, ∃ n ≥ 1, ((U ∩ S) ∩ f^[n] ⁻¹' (U ∩ S)).Nonempty} := rfl

/-- Membership characterization for `Dynamics.restrictedNonwanderingSet`. -/
@[simp, grind =] lemma mem_restrictedNonwanderingSet_iff {f : X → X} {S : Set X} {x : X} :
    x ∈ restrictedNonwanderingSet f S ↔
      x ∈ S ∧ ∀ U ∈ 𝓝 x, ∃ n ≥ 1, ((U ∩ S) ∩ f^[n] ⁻¹' (U ∩ S)).Nonempty := Iff.rfl

/-- The transfinite nonwandering hierarchy $(\Omega_\alpha(f))_\alpha$ indexed by ordinals in the
universe of $X$, defined by transfinite recursion with $\Omega_0(f) = X$,
$\Omega_{\alpha + 1}(f) = \Omega(f|_{\Omega_\alpha(f)})$, and
$\Omega_\lambda(f) = \bigcap_{\beta < \lambda} \Omega_\beta(f)$ at limit ordinals $\lambda$. -/
noncomputable def transfiniteNonwanderingSet (f : X → X) (α : Ordinal.{u}) : Set X :=
  Ordinal.limitRecOn α Set.univ (fun _ S ↦ restrictedNonwanderingSet f S)
    (fun o _ ih ↦ ⋂ β : Set.Iio o, ih β.val β.property)

/-- Definitional unfolding of `Dynamics.transfiniteNonwanderingSet` via `Ordinal.limitRecOn`. -/
lemma transfiniteNonwanderingSet_def (f : X → X) (α : Ordinal.{u}) :
    transfiniteNonwanderingSet f α =
      Ordinal.limitRecOn (motive := fun _ ↦ Set X) α Set.univ
        (fun _ S ↦ restrictedNonwanderingSet f S)
        (fun o _ ih ↦ ⋂ β : Set.Iio o, ih β.val β.property) := rfl

/-- Stage zero of `Dynamics.transfiniteNonwanderingSet` is `Set.univ`. -/
@[simp] theorem transfiniteNonwanderingSet_zero (f : X → X) :
    transfiniteNonwanderingSet f 0 = Set.univ := Ordinal.limitRecOn_zero ..

/-- Successor stage $\alpha + 1$ of `Dynamics.transfiniteNonwanderingSet`. -/
@[simp] theorem transfiniteNonwanderingSet_add_one (f : X → X) (α : Ordinal.{u}) :
    transfiniteNonwanderingSet f (α + 1) =
      restrictedNonwanderingSet f (transfiniteNonwanderingSet f α) := Ordinal.limitRecOn_add_one ..

/-- `Order.succ` characterization of successor stages of `Dynamics.transfiniteNonwanderingSet`. -/
theorem transfiniteNonwanderingSet_succ (f : X → X) (α : Ordinal.{u}) :
    transfiniteNonwanderingSet f (Order.succ α) =
      restrictedNonwanderingSet f (transfiniteNonwanderingSet f α) := Ordinal.limitRecOn_add_one ..

/-- Limit-ordinal stage characterization of `Dynamics.transfiniteNonwanderingSet`: for a successor
limit ordinal $\alpha$, $\Omega_\alpha(f) = \bigcap_{\beta < \alpha} \Omega_\beta(f)$. -/
theorem transfiniteNonwanderingSet_limit (f : X → X) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) :
    transfiniteNonwanderingSet f α = ⋂ β < α, transfiniteNonwanderingSet f β := by
  have h := Ordinal.limitRecOn_limit (motive := fun _ ↦ Set X) α Set.univ
    (fun _ S ↦ restrictedNonwanderingSet f S) (fun o _ ih ↦ ⋂ β : Set.Iio o, ih β.val β.property) hα
  exact h.trans (biInter_eq_iInter (Set.Iio α) (fun β _ ↦ transfiniteNonwanderingSet f β)).symm

/-- The transfinite nonwandering core $\Omega_\infty(f) = \bigcap_\alpha \Omega_\alpha(f)$ taken
over all ordinals in the universe of $X$. -/
noncomputable def transfiniteNonwanderingCore (f : X → X) : Set X :=
  ⋂ α : Ordinal.{u}, transfiniteNonwanderingSet f α

/-- Definitional unfolding of `Dynamics.transfiniteNonwanderingCore`. -/
lemma transfiniteNonwanderingCore_def (f : X → X) :
    transfiniteNonwanderingCore f = ⋂ α : Ordinal.{u}, transfiniteNonwanderingSet f α := rfl

/-- Membership characterization for `Dynamics.transfiniteNonwanderingCore`. -/
@[simp, grind =] lemma mem_transfiniteNonwanderingCore_iff {f : X → X} {x : X} :
    x ∈ transfiniteNonwanderingCore f ↔ ∀ α : Ordinal.{u}, x ∈ transfiniteNonwanderingSet f α :=
  mem_iInter

/-- Birkhoff's center $C(f) = \overline{\mathrm{Rec}(f)}$ of a self-map $f : X \to X$, defined as
the topological closure of `Dynamics.recurrentSet` $f$. -/
def birkhoffCenter (f : X → X) : Set X := closure (recurrentSet f)

/-- Definitional unfolding of `Dynamics.birkhoffCenter`. -/
lemma birkhoffCenter_def (f : X → X) : birkhoffCenter f = closure (recurrentSet f) := rfl

/-- Every recurrent point of $f$ belongs to `Dynamics.birkhoffCenter` $f$. -/
theorem recurrentSet_subset_birkhoffCenter (f : X → X) : recurrentSet f ⊆ birkhoffCenter f :=
  subset_closure

/-- Birkhoff's center $C(f)$ is closed in $X$ for any self-map $f : X \to X$. -/
theorem isClosed_birkhoffCenter (f : X → X) : IsClosed (birkhoffCenter f) := isClosed_closure

end Definitions

section StructuralProperties

private lemma restrict_iterate_val {X : Type*} {f : X → X} {S : Set X} (hS : MapsTo f S S)
    (n : ℕ) (y : S) : ((hS.restrict f S S)^[n] y : X) = f^[n] y := by
  induction n generalizing y with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', MapsTo.val_restrict_apply, ih]

variable {X : Type u} [TopologicalSpace X]

/-- Restricting the nonwandering locus to `Set.univ` recovers `Dynamics.nonwanderingSet` $f$. -/
@[simp] theorem restrictedNonwanderingSet_univ (f : X → X) :
    restrictedNonwanderingSet f Set.univ = nonwanderingSet f := by
  ext x; simp [mem_restrictedNonwanderingSet_iff, mem_nonwanderingSet_iff, isNonwanderingPt_iff]

/-- The restricted nonwandering set on the empty subset is empty. -/
@[simp] theorem restrictedNonwanderingSet_empty (f : X → X) :
    restrictedNonwanderingSet f ∅ = ∅ := by ext x; simp

/-- The restricted nonwandering set $\Omega(f|_S)$ is contained in $S$. -/
theorem restrictedNonwanderingSet_subset (f : X → X) (S : Set X) :
    restrictedNonwanderingSet f S ⊆ S := fun _ hx ↦ hx.1

/-- Monotonicity of `Dynamics.restrictedNonwanderingSet`: if $S \subseteq T$, then
$\Omega(f|_S) \subseteq \Omega(f|_T)$. -/
theorem restrictedNonwanderingSet_mono {f : X → X} {S T : Set X} (hST : S ⊆ T) :
    restrictedNonwanderingSet f S ⊆ restrictedNonwanderingSet f T := by
  rintro x ⟨hxS, hx⟩
  refine ⟨hST hxS, fun U hU ↦ ?_⟩
  rcases hx U hU with ⟨n, hn, y, ⟨hyU, hyS⟩, hfyU, hfyS⟩
  exact ⟨n, hn, y, ⟨hyU, hST hyS⟩, hfyU, hST hfyS⟩

/-- Stage one of `Dynamics.transfiniteNonwanderingSet` equals `Dynamics.nonwanderingSet`. -/
@[simp] theorem transfiniteNonwanderingSet_one (f : X → X) :
    transfiniteNonwanderingSet f 1 = nonwanderingSet f := by
  rw [← zero_add 1, transfiniteNonwanderingSet_add_one, transfiniteNonwanderingSet_zero,
    restrictedNonwanderingSet_univ]

/-- Subspace restriction bridge: when $S \subseteq X$ is forward invariant under $f$
(`Set.MapsTo f S S`), a point $x \in S$ belongs to `Dynamics.restrictedNonwanderingSet` $f$ $S$ in
$X$ if and only if $x$ belongs to `Dynamics.nonwanderingSet` of `hS.restrict f S S`. -/
theorem mem_restrictedNonwanderingSet_iff_mem_nonwanderingSet_restrict {f : X → X} {S : Set X}
    (hS : MapsTo f S S) (x : S) :
    (x : X) ∈ restrictedNonwanderingSet f S ↔ x ∈ nonwanderingSet (hS.restrict f S S) := by
  rw [mem_restrictedNonwanderingSet_iff, and_iff_right x.property, mem_nonwanderingSet_iff,
    isNonwanderingPt_iff]
  simp_rw [nhds_induced, Filter.mem_comap]
  refine ⟨fun h V ⟨U, hU, hUV⟩ ↦ ?_, fun h U hU ↦ ?_⟩
  · rcases h U hU with ⟨n, hn, y, ⟨hyU, hyS⟩, hfyU, _⟩
    refine ⟨n, hn, ⟨y, hyS⟩, hUV hyU, hUV ?_⟩
    change ((hS.restrict f S S)^[n] ⟨y, hyS⟩ : X) ∈ U
    rwa [restrict_iterate_val hS n ⟨y, hyS⟩]
  · rcases h (Subtype.val ⁻¹' U) ⟨U, hU, Subset.rfl⟩ with ⟨n, hn, y, hyU, hfyU⟩
    refine ⟨n, hn, y.val, ⟨hyU, y.property⟩, ?_, hS.iterate n y.property⟩
    change ((hS.restrict f S S)^[n] y : X) ∈ U at hfyU
    rwa [restrict_iterate_val hS n y] at hfyU

/-- Set-level subspace restriction identity: for `hS : Set.MapsTo f S S`, the preimage of
`Dynamics.restrictedNonwanderingSet` $f$ $S$ under `Subtype.val` equals `Dynamics.nonwanderingSet`
of `hS.restrict f S S`. -/
theorem preimage_val_restrictedNonwanderingSet {f : X → X} {S : Set X} (hS : MapsTo f S S) :
    (Subtype.val : S → X) ⁻¹' restrictedNonwanderingSet f S =
      nonwanderingSet (hS.restrict f S S) :=
  Set.ext (mem_restrictedNonwanderingSet_iff_mem_nonwanderingSet_restrict hS)

/-- If $S \subseteq X$ is closed in $X$, then `Dynamics.restrictedNonwanderingSet` $f$ $S$ is closed
in $X$ for any self-map $f : X \to X$ (without requiring continuity of $f$). -/
theorem _root_.IsClosed.restrictedNonwanderingSet {f : X → X} {S : Set X} (hS : IsClosed S) :
    IsClosed (Dynamics.restrictedNonwanderingSet f S) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxS : x ∈ S
  · rw [mem_compl_iff, mem_restrictedNonwanderingSet_iff, not_and] at hx
    have hx' := hx hxS
    push Not at hx'
    rcases hx' with ⟨U, hU, hUempty⟩
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
    refine ⟨V, fun y hyV hyNW ↦ ?_, hVo, hxV⟩
    rcases hyNW.2 V (hVo.mem_nhds hyV) with ⟨n, hn, z, ⟨hzV, hzS⟩, hfzV, hfzS⟩
    have hzU : z ∈ (U ∩ S) ∩ f^[n] ⁻¹' (U ∩ S) := ⟨⟨hVU hzV, hzS⟩, hVU hfzV, hfzS⟩
    rw [hUempty n hn] at hzU; exact hzU
  · exact ⟨Sᶜ, fun _ hyS' hyNW ↦ hyS' (restrictedNonwanderingSet_subset f S hyNW),
      hS.isOpen_compl, hxS⟩

/-- If $f : X \to X$ is continuous and $S \subseteq X$ is forward invariant under $f$, then
`Dynamics.restrictedNonwanderingSet` $f$ $S$ is forward invariant under $f$. -/
theorem mapsTo_restrictedNonwanderingSet {f : X → X} {S : Set X} (hf : Continuous f)
    (hS : MapsTo f S S) :
    MapsTo f (restrictedNonwanderingSet f S) (restrictedNonwanderingSet f S) := fun x hx ↦
  (mem_restrictedNonwanderingSet_iff_mem_nonwanderingSet_restrict hS ⟨f x, hS hx.1⟩).mpr
    (mapsTo_nonwanderingSet (hf.restrict hS)
      ((mem_restrictedNonwanderingSet_iff_mem_nonwanderingSet_restrict hS ⟨x, hx.1⟩).mp hx))

/-- The transfinite nonwandering hierarchy is antitone in the ordinal index:
$\beta \le \alpha \implies \Omega_\alpha(f) \subseteq \Omega_\beta(f)$. -/
theorem antitone_transfiniteNonwanderingSet (f : X → X) :
    Antitone (transfiniteNonwanderingSet f) := by
  intro β α hβα
  induction α using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp hβα]
  | add_one _ ih =>
    rcases Order.le_succ_iff_eq_or_le.mp hβα with rfl | hβγ
    · exact Subset.rfl
    · rw [transfiniteNonwanderingSet_add_one]
      exact (restrictedNonwanderingSet_subset f _).trans (ih hβγ)
  | limit _ hγ _ =>
    rcases hβα.eq_or_lt with rfl | hβγ
    · exact Subset.rfl
    · rw [transfiniteNonwanderingSet_limit f hγ]; exact iInter₂_subset β hβγ

/-- Every stage $\Omega_\alpha(f)$ of the transfinite nonwandering hierarchy is closed in $X$ (for
any self-map $f : X \to X$, without requiring continuity). -/
theorem isClosed_transfiniteNonwanderingSet (f : X → X) (α : Ordinal.{u}) :
    IsClosed (transfiniteNonwanderingSet f α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [transfiniteNonwanderingSet_zero]; exact isClosed_univ
  | add_one _ ih => rw [transfiniteNonwanderingSet_add_one]; exact ih.restrictedNonwanderingSet
  | limit _ hγ ih =>
    rw [transfiniteNonwanderingSet_limit f hγ]
    exact isClosed_iInter fun β ↦ isClosed_iInter fun hβ ↦ ih β hβ

/-- The transfinite nonwandering core $\Omega_\infty(f)$ is closed in $X$. -/
theorem isClosed_transfiniteNonwanderingCore (f : X → X) :
    IsClosed (transfiniteNonwanderingCore f) :=
  isClosed_iInter (isClosed_transfiniteNonwanderingSet f)

/-- Under a continuous map $f : X \to X$, every stage $\Omega_\alpha(f)$ of the transfinite
nonwandering hierarchy is forward invariant under $f$. -/
theorem mapsTo_transfiniteNonwanderingSet {f : X → X} (hf : Continuous f) (α : Ordinal.{u}) :
    MapsTo f (transfiniteNonwanderingSet f α) (transfiniteNonwanderingSet f α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [transfiniteNonwanderingSet_zero]; exact mapsTo_univ f Set.univ
  | add_one _ ih =>
    rw [transfiniteNonwanderingSet_add_one]; exact mapsTo_restrictedNonwanderingSet hf ih
  | limit _ hγ ih =>
    rw [transfiniteNonwanderingSet_limit f hγ]
    intro x hx; rw [mem_iInter₂] at hx ⊢
    exact fun β hβ ↦ ih β hβ (hx β hβ)

/-- Under a continuous map $f : X \to X$, the transfinite nonwandering core $\Omega_\infty(f)$ is
forward invariant under $f$. -/
theorem mapsTo_transfiniteNonwanderingCore {f : X → X} (hf : Continuous f) :
    MapsTo f (transfiniteNonwanderingCore f) (transfiniteNonwanderingCore f) := by
  intro x hx; rw [mem_transfiniteNonwanderingCore_iff] at hx ⊢
  exact fun α ↦ mapsTo_transfiniteNonwanderingSet hf α (hx α)

/-- For a continuous map $f : X \to X$, every recurrent point belongs to every stage
$\Omega_\alpha(f)$ of the transfinite nonwandering hierarchy. -/
theorem recurrentSet_subset_transfiniteNonwanderingSet {f : X → X} (hf : Continuous f)
    (α : Ordinal.{u}) : recurrentSet f ⊆ transfiniteNonwanderingSet f α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [transfiniteNonwanderingSet_zero]; exact subset_univ _
  | add_one _ ih =>
    rw [transfiniteNonwanderingSet_add_one]; intro x hx
    refine ⟨ih hx, fun U hU ↦ ?_⟩
    rcases isRecurrentPt_iff_forall_nhds.mp hx U hU 1 with ⟨n, hn, hfnU⟩
    exact ⟨n, hn, x, ⟨mem_of_mem_nhds hU, ih hx⟩, hfnU, ih ((mapsTo_recurrentSet hf).iterate n hx)⟩
  | limit _ hγ ih => rw [transfiniteNonwanderingSet_limit f hγ]; exact subset_iInter₂ ih

/-- For a continuous map $f : X \to X$, Birkhoff's center $C(f) = \overline{\mathrm{Rec}(f)}$ is
contained in every stage $\Omega_\alpha(f)$ of the transfinite nonwandering hierarchy. -/
theorem birkhoffCenter_subset_transfiniteNonwanderingSet {f : X → X} (hf : Continuous f)
    (α : Ordinal.{u}) : birkhoffCenter f ⊆ transfiniteNonwanderingSet f α :=
  closure_minimal (recurrentSet_subset_transfiniteNonwanderingSet hf α)
    (isClosed_transfiniteNonwanderingSet f α)

/-- For a continuous map $f : X \to X$, `Dynamics.recurrentSet` $f$ is contained in
`Dynamics.transfiniteNonwanderingCore` $f$. -/
theorem recurrentSet_subset_transfiniteNonwanderingCore {f : X → X} (hf : Continuous f) :
    recurrentSet f ⊆ transfiniteNonwanderingCore f :=
  subset_iInter (recurrentSet_subset_transfiniteNonwanderingSet hf)

/-- For a continuous map $f : X \to X$, Birkhoff's center $C(f)$ is contained in the transfinite
nonwandering core $\Omega_\infty(f)$. -/
theorem birkhoffCenter_subset_transfiniteNonwanderingCore {f : X → X} (hf : Continuous f) :
    birkhoffCenter f ⊆ transfiniteNonwanderingCore f :=
  subset_iInter (birkhoffCenter_subset_transfiniteNonwanderingSet hf)

end StructuralProperties

section BaireRegionalRecurrence

private lemma exists_ge_inter_preimage_nonempty {Y : Type*} [TopologicalSpace Y] {g : Y → Y}
    (hg : Continuous g) (hΩ : nonwanderingSet g = Set.univ) {W : Set Y} (hWo : IsOpen W)
    (hWne : W.Nonempty) (k : ℕ) : ∃ n ≥ k, (W ∩ g^[n] ⁻¹' W).Nonempty := by
  induction k with
  | zero => rcases hWne with ⟨y, hy⟩; exact ⟨0, le_rfl, y, hy, hy⟩
  | succ _ ih =>
    rcases ih with ⟨n, _, z, hzW, hgzW⟩
    have hW'o : IsOpen (W ∩ g^[n] ⁻¹' W) := hWo.inter (hWo.preimage (hg.iterate n))
    have hzΩ : z ∈ nonwanderingSet g := hΩ ▸ mem_univ z
    rcases isNonwanderingPt_iff.mp hzΩ (W ∩ g^[n] ⁻¹' W) (hW'o.mem_nhds ⟨hzW, hgzW⟩) with
      ⟨m, _, w, ⟨hwW, _⟩, _, hgnmw⟩
    refine ⟨n + m, by omega, w, hwW, ?_⟩
    change g^[n + m] w ∈ W; rwa [Function.iterate_add_apply]

/-- **Baire Residual Recurrence Criterion** (residuality): on a second-countable regular Baire
topological space $Y$, if $g : Y \to Y$ is continuous and every point of $Y$ is nonwandering
($\Omega(g) = Y$), then `Dynamics.recurrentSet` $g$ is a residual subset of $Y$. -/
theorem recurrentSet_mem_residual {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [RegularSpace Y] [BaireSpace Y] {g : Y → Y} (hg : Continuous g)
    (hΩ : nonwanderingSet g = Set.univ) : recurrentSet g ∈ residual Y := by
  let B := countableBasis Y
  have hBbasis : IsTopologicalBasis B := isBasis_countableBasis Y
  let G : B → ℕ → Set Y := fun b N ↦ (closure (b : Set Y))ᶜ ∪ ⋃ n ≥ N, g^[n] ⁻¹' (b : Set Y)
  have hGo : ∀ (b : B) (N : ℕ), IsOpen (G b N) := fun b _ ↦
    isClosed_closure.isOpen_compl.union (isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦
      (isOpen_of_mem_countableBasis b.property).preimage (hg.iterate n))
  have hGd : ∀ (b : B) (N : ℕ), Dense (G b N) := by
    intro b N; rw [dense_iff_inter_open]; intro V hVo hVne
    by_cases hVb : (V ∩ (closure (b : Set Y))ᶜ).Nonempty
    · exact hVb.mono (inter_subset_inter_right V subset_union_left)
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty,
        disjoint_compl_right_iff_subset] at hVb
      rcases hVne with ⟨v, hvV⟩
      have hWne : (V ∩ (b : Set Y)).Nonempty := mem_closure_iff.mp (hVb hvV) V hVo hvV
      have hWo : IsOpen (V ∩ (b : Set Y)) := hVo.inter (isOpen_of_mem_countableBasis b.property)
      rcases exists_ge_inter_preimage_nonempty hg hΩ hWo hWne N with
        ⟨n, hnN, w, ⟨hwV, _⟩, _, hgwb⟩
      exact ⟨w, hwV, Or.inr (mem_iUnion₂.mpr ⟨n, hnN, hgwb⟩)⟩
  have _ : Countable B := (countable_countableBasis Y).to_subtype
  have hR_Gδ : IsGδ (⋂ (b : B) (N : ℕ), G b N) :=
    IsGδ.iInter fun b ↦ IsGδ.iInter fun N ↦ (hGo b N).isGδ
  have hR_dense : Dense (⋂ (b : B) (N : ℕ), G b N) := by
    have heq : (⋂ (b : B) (N : ℕ), G b N) = ⋂ p : B × ℕ, G p.1 p.2 := by ext y; simp [Prod.forall]
    rw [heq]
    exact dense_iInter_of_isOpen (fun p : B × ℕ ↦ hGo p.1 p.2) (fun p : B × ℕ ↦ hGd p.1 p.2)
  refine Filter.mem_of_superset (residual_of_dense_Gδ hR_Gδ hR_dense) fun y hy ↦ ?_
  rw [mem_recurrentSet_iff, isRecurrentPt_iff_isOpen]; intro O hOo hyO N
  rcases exists_mem_nhds_isClosed_subset (hOo.mem_nhds hyO) with ⟨W, hWnhds, hWcl, hWO⟩
  rcases hBbasis.mem_nhds_iff.mp hWnhds with ⟨b, hbB, hyb, hbW⟩
  have hbO : closure b ⊆ O := (closure_minimal hbW hWcl).trans hWO
  have hyG : y ∈ G ⟨b, hbB⟩ N := by simp only [mem_iInter] at hy; exact hy ⟨b, hbB⟩ N
  rcases hyG with hy_not_cl | hy_union
  · exact False.elim (hy_not_cl (subset_closure hyb))
  · rcases mem_iUnion₂.mp hy_union with ⟨n, hnN, hgnb⟩
    exact ⟨n, hnN, hbO (subset_closure hgnb)⟩

/-- **Baire Residual Recurrence Criterion** (density): on a second-countable regular Baire
topological space $Y$, if $g : Y \to Y$ is continuous and $\Omega(g) = Y$, then
`Dynamics.recurrentSet` $g$ is dense in $Y$. -/
theorem dense_recurrentSet_of_nonwanderingSet_eq_univ {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [RegularSpace Y] [BaireSpace Y] {g : Y → Y} (hg : Continuous g)
    (hΩ : nonwanderingSet g = Set.univ) : Dense (recurrentSet g) :=
  dense_of_mem_residual (recurrentSet_mem_residual hg hΩ)

/-- On a second-countable regular Baire space $Y$, if $g : Y \to Y$ is continuous and
$\Omega(g) = Y$, then `Dynamics.birkhoffCenter` $g$ equals `Set.univ`. -/
theorem birkhoffCenter_eq_univ_of_nonwanderingSet_eq_univ {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [RegularSpace Y] [BaireSpace Y] {g : Y → Y} (hg : Continuous g)
    (hΩ : nonwanderingSet g = Set.univ) : birkhoffCenter g = Set.univ :=
  (dense_recurrentSet_of_nonwanderingSet_eq_univ hg hΩ).closure_eq

/-- **Baire Regional Recurrence Equivalence** (`Dynamics.birkhoffCenter` form): on a
second-countable regular Baire space $Y$, a continuous self-map $g : Y \to Y$ satisfies
$\Omega(g) = Y$ if and only if $C(g) = Y$. -/
theorem nonwanderingSet_eq_univ_iff_birkhoffCenter_eq_univ {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [RegularSpace Y] [BaireSpace Y] {g : Y → Y} (hg : Continuous g) :
    nonwanderingSet g = Set.univ ↔ birkhoffCenter g = Set.univ :=
  ⟨birkhoffCenter_eq_univ_of_nonwanderingSet_eq_univ hg, fun hC ↦
    eq_univ_of_univ_subset (hC ▸ closure_recurrentSet_subset_nonwanderingSet g)⟩

/-- **Baire Regional Recurrence Equivalence** (closure form): on a second-countable regular Baire
space $Y$, a continuous self-map $g : Y \to Y$ satisfies $\Omega(g) = Y$ if and only if
$\overline{\mathrm{Rec}(g)} = Y$. -/
theorem nonwanderingSet_eq_univ_iff_closure_recurrentSet_eq_univ {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [RegularSpace Y] [BaireSpace Y] {g : Y → Y} (hg : Continuous g) :
    nonwanderingSet g = Set.univ ↔ closure (recurrentSet g) = Set.univ :=
  nonwanderingSet_eq_univ_iff_birkhoffCenter_eq_univ hg

end BaireRegionalRecurrence

section StabilizationAndCenterTheorem

variable {X : Type u} [TopologicalSpace X]

private lemma transfiniteNonwanderingSet_eq_of_succ_eq {f : X → X} {γ : Ordinal.{u}}
    (hγ : transfiniteNonwanderingSet f (γ + 1) = transfiniteNonwanderingSet f γ)
    {δ : Ordinal.{u}} (hγδ : γ ≤ δ) :
    transfiniteNonwanderingSet f δ = transfiniteNonwanderingSet f γ := by
  induction δ using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp hγδ]
  | add_one β ih =>
    rcases Order.le_succ_iff_eq_or_le.mp hγδ with rfl | hγβ
    · rfl
    · rw [transfiniteNonwanderingSet_add_one, ih hγβ, ← transfiniteNonwanderingSet_add_one, hγ]
  | limit _ hβ ih =>
    rcases hγδ.eq_or_lt with rfl | _
    · rfl
    · refine Subset.antisymm (antitone_transfiniteNonwanderingSet f hγδ) ?_
      rw [transfiniteNonwanderingSet_limit f hβ]
      exact subset_iInter₂ fun α hα ↦ by
        rcases le_or_gt γ α with hγα | hαγ
        · exact (ih α hα hγα).symm.subset
        · exact antitone_transfiniteNonwanderingSet f hαγ.le

private lemma transfiniteNonwanderingCore_eq_of_succ_eq {f : X → X} {γ : Ordinal.{u}}
    (hγ : transfiniteNonwanderingSet f (γ + 1) = transfiniteNonwanderingSet f γ) :
    transfiniteNonwanderingSet f γ = transfiniteNonwanderingCore f := by
  refine Subset.antisymm (subset_iInter fun δ ↦ ?_) (iInter_subset _ γ)
  rcases le_total γ δ with hγδ | hδγ
  · exact (transfiniteNonwanderingSet_eq_of_succ_eq hγ hγδ).symm.subset
  · exact antitone_transfiniteNonwanderingSet f hδγ

/-- **Countable Stabilization of the Transfinite Nonwandering Hierarchy**: on any second-countable
topological space $X$ and for any self-map $f : X \to X$ (without requiring continuity of $f$),
there exists a countable ordinal $\gamma$ ($\mathrm{card}(\gamma) \le \aleph_0$) such that
$\Omega_{\gamma + 1}(f) = \Omega_\gamma(f) = \Omega_\infty(f)$. -/
theorem exists_countable_stabilization_transfiniteNonwanderingSet [SecondCountableTopology X]
    (f : X → X) :
    ∃ γ : Ordinal.{u}, γ.card ≤ ℵ₀ ∧
      transfiniteNonwanderingSet f (Order.succ γ) = transfiniteNonwanderingSet f γ ∧
      transfiniteNonwanderingSet f γ = transfiniteNonwanderingCore f := by
  by_contra! h
  let B := countableBasis X
  have hBbasis : IsTopologicalBasis B := isBasis_countableBasis X
  have _ : Countable B := (countable_countableBasis X).to_subtype
  let omega1 : Ordinal.{u} := (Order.succ (ℵ₀ : Cardinal.{u})).ord
  have hdrop : ∀ α : Set.Iio omega1, ∃ b : B,
      ((b : Set X) ∩ transfiniteNonwanderingSet f α.val).Nonempty ∧
      Disjoint (b : Set X) (transfiniteNonwanderingSet f (α.val + 1)) := by
    intro α
    have hcard : α.val.card ≤ ℵ₀ := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp α.property)
    have hne : transfiniteNonwanderingSet f (α.val + 1) ≠ transfiniteNonwanderingSet f α.val :=
      fun heq ↦ h α.val hcard heq (transfiniteNonwanderingCore_eq_of_succ_eq heq)
    have hsub : transfiniteNonwanderingSet f (α.val + 1) ⊆ transfiniteNonwanderingSet f α.val :=
      antitone_transfiniteNonwanderingSet f (Order.le_succ α.val)
    rcases Set.exists_of_ssubset (ssubset_of_subset_of_ne hsub hne) with ⟨x, hxα, hxα1⟩
    have hopen : IsOpen (transfiniteNonwanderingSet f (α.val + 1))ᶜ :=
      (isClosed_transfiniteNonwanderingSet f (α.val + 1)).isOpen_compl
    rcases hBbasis.mem_nhds_iff.mp (hopen.mem_nhds hxα1) with ⟨b, hbB, hxb, hbsub⟩
    exact ⟨⟨b, hbB⟩, ⟨x, hxb, hxα⟩, Set.disjoint_left.mpr fun _ hyb hyP ↦ hbsub hyb hyP⟩
  choose φ hφ using hdrop
  have hφ_inj : Function.Injective φ := by
    intro α β hαβ
    rcases lt_trichotomy α β with hlt | heq | hgt
    · exfalso
      have hsub : transfiniteNonwanderingSet f β.val ⊆ transfiniteNonwanderingSet f (α.val + 1) :=
        antitone_transfiniteNonwanderingSet f (Order.succ_le_of_lt hlt)
      rcases (hφ β).1 with ⟨x, hxb, hxβ⟩
      have hxb' : x ∈ (φ α : Set X) := by rwa [hαβ]
      exact Set.disjoint_left.mp (hφ α).2 hxb' (hsub hxβ)
    · exact heq
    · exfalso
      have hsub : transfiniteNonwanderingSet f α.val ⊆ transfiniteNonwanderingSet f (β.val + 1) :=
        antitone_transfiniteNonwanderingSet f (Order.succ_le_of_lt hgt)
      rcases (hφ α).1 with ⟨x, hxa, hxα⟩
      have hxa' : x ∈ (φ β : Set X) := by rwa [← hαβ]
      exact Set.disjoint_left.mp (hφ β).2 hxa' (hsub hxα)
  have hcount_Iio : Countable (Set.Iio omega1) := Function.Injective.countable hφ_inj
  have hcard_Iio : Cardinal.mk.{u + 1} (Set.Iio omega1) ≤ Cardinal.aleph0.{u + 1} :=
    Cardinal.mk_le_aleph0_iff.mpr hcount_Iio
  have hcard_eq : Cardinal.mk.{u + 1} (Set.Iio omega1) =
      Cardinal.lift.{u + 1} (Order.succ (ℵ₀ : Cardinal.{u})) := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  rw [hcard_eq, Cardinal.lift_le_aleph0] at hcard_Iio
  exact not_lt_of_ge hcard_Iio (Order.lt_succ (ℵ₀ : Cardinal.{u}))

/-- On any second-countable topological space $X$ and for any self-map $f : X \to X$, the
transfinite nonwandering core $\Omega_\infty(f)$ is a fixed point of the restricted nonwandering
operator: $\Omega(f|_{\Omega_\infty(f)}) = \Omega_\infty(f)$. -/
theorem restrictedNonwanderingSet_transfiniteNonwanderingCore [SecondCountableTopology X]
    (f : X → X) :
    restrictedNonwanderingSet f (transfiniteNonwanderingCore f) =
      transfiniteNonwanderingCore f := by
  rcases exists_countable_stabilization_transfiniteNonwanderingSet f with ⟨γ, _, hsucc, hcore⟩
  rw [← hcore, ← transfiniteNonwanderingSet_succ, hsucc]

private lemma image_val_recurrentSet_restrict_subset {f : X → X} {S : Set X} (hS : MapsTo f S S) :
    (Subtype.val : S → X) '' recurrentSet (hS.restrict f S S) ⊆ recurrentSet f := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_recurrentSet_iff, isRecurrentPt_iff_forall_nhds] at hx ⊢
  intro U hU M
  have hUS : Subtype.val ⁻¹' U ∈ 𝓝 x := by
    rw [nhds_induced]; exact Filter.preimage_mem_comap hU
  rcases hx (Subtype.val ⁻¹' U) hUS M with ⟨n, hnM, hfn⟩
  refine ⟨n, hnM, ?_⟩
  change ((hS.restrict f S S)^[n] x : X) ∈ U at hfn
  rwa [restrict_iterate_val hS n x] at hfn

/-- **Birkhoff's Center Theorem** (general closed-hereditary Baire form): if $X$ is a
second-countable regular topological space in which every closed subspace is a Baire space, then for
every continuous self-map $f : X \to X$ the transfinite nonwandering core coincides with Birkhoff's
center: $\Omega_\infty(f) = C(f)$. -/
theorem transfiniteNonwanderingCore_eq_birkhoffCenter_of_isClosed_baire
    [SecondCountableTopology X] [RegularSpace X]
    (hBaire : ∀ K : Set X, IsClosed K → BaireSpace K) {f : X → X} (hf : Continuous f) :
    transfiniteNonwanderingCore f = birkhoffCenter f := by
  refine Subset.antisymm ?_ (birkhoffCenter_subset_transfiniteNonwanderingCore hf)
  let K := transfiniteNonwanderingCore f
  have hKinv : MapsTo f K K := mapsTo_transfiniteNonwanderingCore hf
  let _ : BaireSpace K := hBaire K (isClosed_transfiniteNonwanderingCore f)
  let g : K → K := hKinv.restrict f K K
  have hΩg : nonwanderingSet g = Set.univ := by
    rw [← preimage_val_restrictedNonwanderingSet hKinv,
      restrictedNonwanderingSet_transfiniteNonwanderingCore]
    ext x; simp [K]
  have hdense : Dense (recurrentSet g) :=
    dense_recurrentSet_of_nonwanderingSet_eq_univ (hf.restrict hKinv) hΩg
  intro x hxK
  have himg : x ∈ closure ((Subtype.val : K → X) '' recurrentSet g) :=
    image_closure_subset_closure_image continuous_subtypeVal ⟨⟨x, hxK⟩, hdense ⟨x, hxK⟩, rfl⟩
  exact closure_mono (image_val_recurrentSet_restrict_subset hKinv) himg

/-- Under the hypotheses of Birkhoff's center theorem, Birkhoff's center is a fixed point of the
restricted nonwandering operator: $\Omega(f|_{C(f)}) = C(f)$. -/
theorem restrictedNonwanderingSet_birkhoffCenter_of_isClosed_baire
    [SecondCountableTopology X] [RegularSpace X]
    (hBaire : ∀ K : Set X, IsClosed K → BaireSpace K) {f : X → X} (hf : Continuous f) :
    restrictedNonwanderingSet f (birkhoffCenter f) = birkhoffCenter f := by
  rw [← transfiniteNonwanderingCore_eq_birkhoffCenter_of_isClosed_baire hBaire hf,
    restrictedNonwanderingSet_transfiniteNonwanderingCore]

/-- Under the hypotheses of Birkhoff's center theorem, there exists a countable ordinal $\gamma$
such that $\Omega_\gamma(f) = C(f)$. -/
theorem exists_countable_transfiniteNonwanderingSet_eq_birkhoffCenter_of_isClosed_baire
    [SecondCountableTopology X] [RegularSpace X]
    (hBaire : ∀ K : Set X, IsClosed K → BaireSpace K) {f : X → X} (hf : Continuous f) :
    ∃ γ : Ordinal.{u}, γ.card ≤ ℵ₀ ∧ transfiniteNonwanderingSet f γ = birkhoffCenter f := by
  rcases exists_countable_stabilization_transfiniteNonwanderingSet f with ⟨γ, hcard, _, hcore⟩
  exact ⟨γ, hcard, hcore.trans
    (transfiniteNonwanderingCore_eq_birkhoffCenter_of_isClosed_baire hBaire hf)⟩

/-- **Birkhoff's Center Theorem** on Polish spaces: for any continuous self-map $f : X \to X$ of a
Polish space $X$, $\Omega_\infty(f) = C(f)$. -/
theorem transfiniteNonwanderingCore_eq_birkhoffCenter_of_polishSpace [PolishSpace X] {f : X → X}
    (hf : Continuous f) : transfiniteNonwanderingCore f = birkhoffCenter f := by
  refine transfiniteNonwanderingCore_eq_birkhoffCenter_of_isClosed_baire (fun K hK ↦ ?_) hf
  let _ : PolishSpace K := hK.polishSpace
  infer_instance

/-- On a Polish space $X$, Birkhoff's center of any continuous self-map $f : X \to X$ satisfies
$\Omega(f|_{C(f)}) = C(f)$. -/
theorem restrictedNonwanderingSet_birkhoffCenter_of_polishSpace [PolishSpace X] {f : X → X}
    (hf : Continuous f) : restrictedNonwanderingSet f (birkhoffCenter f) = birkhoffCenter f := by
  rw [← transfiniteNonwanderingCore_eq_birkhoffCenter_of_polishSpace hf,
    restrictedNonwanderingSet_transfiniteNonwanderingCore]

/-- On a Polish space $X$, for any continuous self-map $f : X \to X$ there exists a countable
ordinal $\gamma$ ($\mathrm{card}(\gamma) \le \aleph_0$) such that $\Omega_\gamma(f) = C(f)$. -/
theorem exists_countable_transfiniteNonwanderingSet_eq_birkhoffCenter_of_polishSpace
    [PolishSpace X] {f : X → X} (hf : Continuous f) :
    ∃ γ : Ordinal.{u}, γ.card ≤ ℵ₀ ∧ transfiniteNonwanderingSet f γ = birkhoffCenter f := by
  rcases exists_countable_stabilization_transfiniteNonwanderingSet f with ⟨γ, hcard, _, hcore⟩
  exact ⟨γ, hcard, hcore.trans (transfiniteNonwanderingCore_eq_birkhoffCenter_of_polishSpace hf)⟩

/-- **Birkhoff's Center Theorem** on second-countable compact Hausdorff spaces: for any continuous
self-map $f : X \to X$ of a second-countable compact Hausdorff space $X$,
$\Omega_\infty(f) = C(f)$. -/
theorem transfiniteNonwanderingCore_eq_birkhoffCenter_of_compactSpace [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] {f : X → X} (hf : Continuous f) :
    transfiniteNonwanderingCore f = birkhoffCenter f := by
  refine transfiniteNonwanderingCore_eq_birkhoffCenter_of_isClosed_baire (fun K hK ↦ ?_) hf
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  infer_instance

/-- On a second-countable compact Hausdorff space $X$, Birkhoff's center of any continuous self-map
$f : X \to X$ satisfies $\Omega(f|_{C(f)}) = C(f)$. -/
theorem restrictedNonwanderingSet_birkhoffCenter_of_compactSpace [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] {f : X → X} (hf : Continuous f) :
    restrictedNonwanderingSet f (birkhoffCenter f) = birkhoffCenter f := by
  rw [← transfiniteNonwanderingCore_eq_birkhoffCenter_of_compactSpace hf,
    restrictedNonwanderingSet_transfiniteNonwanderingCore]

/-- On a second-countable compact Hausdorff space $X$, for any continuous self-map $f : X \to X$
there exists a countable ordinal $\gamma$ ($\mathrm{card}(\gamma) \le \aleph_0$) such that
$\Omega_\gamma(f) = C(f)$. -/
theorem exists_countable_transfiniteNonwanderingSet_eq_birkhoffCenter_of_compactSpace
    [SecondCountableTopology X] [CompactSpace X] [T2Space X] {f : X → X} (hf : Continuous f) :
    ∃ γ : Ordinal.{u}, γ.card ≤ ℵ₀ ∧ transfiniteNonwanderingSet f γ = birkhoffCenter f := by
  rcases exists_countable_stabilization_transfiniteNonwanderingSet f with ⟨γ, hcard, _, hcore⟩
  exact ⟨γ, hcard, hcore.trans (transfiniteNonwanderingCore_eq_birkhoffCenter_of_compactSpace hf)⟩

end StabilizationAndCenterTheorem

section SeparationWitnesses

/-- The dyadic compact subset $K = \{0\} \cup \{2^{-n} \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$
serving as a compact metric separation witness with $\Omega_1(h) \subsetneq \Omega_0(h)$. -/
noncomputable def dyadicCompactSet : Set ℝ := {0} ∪ Set.range fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹

/-- Definitional unfolding of `Dynamics.dyadicCompactSet`. -/
lemma dyadicCompactSet_def : dyadicCompactSet = {0} ∪ Set.range fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ := rfl

/-- Zero belongs to `Dynamics.dyadicCompactSet`. -/
@[simp] lemma zero_mem_dyadicCompactSet : (0 : ℝ) ∈ dyadicCompactSet := Or.inl rfl

/-- Every negative power of two $2^{-n}$ belongs to `Dynamics.dyadicCompactSet`. -/
@[simp] lemma two_pow_inv_mem_dyadicCompactSet (n : ℕ) : ((2 : ℝ) ^ n)⁻¹ ∈ dyadicCompactSet :=
  Or.inr ⟨n, rfl⟩

/-- The dyadic set $K = \{0\} \cup \{2^{-n} \mid n \in \mathbb{N}\}$ is compact in $\mathbb{R}$. -/
theorem isCompact_dyadicCompactSet : IsCompact dyadicCompactSet := by
  have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)
  rw [dyadicCompactSet_def, singleton_union]; exact htend.isCompact_insert_range

/-- `Dynamics.dyadicCompactSet` is compact under the Euclidean subspace topology. -/
scoped instance instCompactSpaceDyadicCompactSet : CompactSpace dyadicCompactSet :=
  isCompact_iff_compactSpace.mp isCompact_dyadicCompactSet

/-- `Dynamics.dyadicCompactSet` is nontrivial ($0 \neq 1$). -/
scoped instance instNontrivialDyadicCompactSet : Nontrivial dyadicCompactSet :=
  ⟨⟨0, zero_mem_dyadicCompactSet⟩, ⟨1, by simpa using two_pow_inv_mem_dyadicCompactSet 0⟩,
    fun h ↦ by have hval := congr_arg Subtype.val h; norm_num at hval⟩

/-- The dyadic halving self-map $h : K \to K$ sending $x \mapsto x / 2$, so $h(0) = 0$ and
$h(2^{-n}) = 2^{-(n + 1)}$. -/
noncomputable def dyadicHalvingMap (x : dyadicCompactSet) : dyadicCompactSet :=
  ⟨x.val / 2, by
    rcases x.property with h0 | ⟨n, hn⟩
    · rw [mem_singleton_iff.mp h0, zero_div (2 : ℝ)]; exact zero_mem_dyadicCompactSet
    · rw [← hn]
      have heq : ((2 : ℝ) ^ n)⁻¹ / 2 = ((2 : ℝ) ^ (n + 1))⁻¹ := by
        rw [pow_succ, mul_inv, div_eq_mul_inv]
      rw [heq]; exact two_pow_inv_mem_dyadicCompactSet (n + 1)⟩

/-- Definitional unfolding of `Dynamics.dyadicHalvingMap` on underlying real values. -/
lemma dyadicHalvingMap_def (x : dyadicCompactSet) : (dyadicHalvingMap x).val = x.val / 2 := rfl

/-- Underlying real value of `Dynamics.dyadicHalvingMap`. -/
@[simp, grind =] lemma coe_dyadicHalvingMap (x : dyadicCompactSet) :
    (dyadicHalvingMap x : ℝ) = (x : ℝ) / 2 := rfl

/-- The dyadic halving map $h : K \to K$ is continuous. -/
theorem continuous_dyadicHalvingMap : Continuous dyadicHalvingMap :=
  (continuous_subtypeVal.div_const 2).subtype_mk _

private lemma iterate_dyadicHalvingMap_val (k : ℕ) (x : dyadicCompactSet) :
    (dyadicHalvingMap^[k] x : ℝ) = (x : ℝ) / (2 : ℝ) ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply', coe_dyadicHalvingMap, ih, div_div, ← pow_succ]

private lemma isRecurrentPt_zero_dyadicHalvingMap :
    IsRecurrentPt dyadicHalvingMap ⟨0, zero_mem_dyadicCompactSet⟩ := by
  have hfix : Function.IsPeriodicPt dyadicHalvingMap 1 ⟨0, zero_mem_dyadicCompactSet⟩ := by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one]; ext; simp
  exact (isUniformlyRecurrentPt_of_isPeriodicPt zero_lt_one hfix).isRecurrentPt

/-- The nonwandering set of `Dynamics.dyadicHalvingMap` is the singleton $\{0\}$. -/
theorem nonwanderingSet_dyadicHalvingMap :
    nonwanderingSet dyadicHalvingMap = {⟨0, zero_mem_dyadicCompactSet⟩} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (by rintro _ rfl; exact
    isRecurrentPt_zero_dyadicHalvingMap.isNonwanderingPt)
  rcases x.property with h0 | ⟨n, hn⟩
  · ext; exact h0
  · exfalso
    let a : ℝ := ((2 : ℝ) ^ (n + 1))⁻¹
    let b : ℝ := ((2 : ℝ) ^ n)⁻¹ * (3 / 2)
    let U : Set dyadicCompactSet := Subtype.val ⁻¹' Set.Ioo a b
    have hUo : IsOpen U := isOpen_Ioo.preimage continuous_subtypeVal
    have h2n_inv : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
    have ha_eq : a = ((2 : ℝ) ^ n)⁻¹ / 2 := by dsimp [a]; rw [pow_succ, mul_inv, div_eq_mul_inv]
    have hxU : x ∈ U := by
      change a < x.val ∧
          x.val < b; dsimp at hn; rw [← hn, ha_eq]; dsimp [b]; constructor <;> linarith
    have hU_eq : ∀ y ∈ U, y = x := by
      intro y ⟨hya, hyb⟩; ext; dsimp at hn; rw [← hn]
      rcases y.property with hy0 | ⟨m, hm⟩
      · exfalso; rw [mem_singleton_iff.mp hy0, ha_eq] at hya; linarith
      · dsimp at hm; rw [← hm] at hya hyb ⊢
        rcases lt_trichotomy m n with hmn | rfl | hnm
        · exfalso
          have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ (m + 1))⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn)
          rw [pow_succ, mul_inv, ← div_eq_mul_inv] at hinv; dsimp [b] at hyb; linarith
        · rfl
        · exfalso
          have hinv : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnm)
          dsimp [a] at hya; linarith
    rcases isNonwanderingPt_iff_isOpen.mp hx U hUo hxU with ⟨k, hk, y, hyU, hfkyU⟩
    have hfkx : dyadicHalvingMap^[k] x = x := hU_eq y hyU ▸ hU_eq _ hfkyU
    have hval := congr_arg Subtype.val hfkx
    rw [iterate_dyadicHalvingMap_val] at hval; dsimp at hn; rw [← hn] at hval
    have hlt : ((2 : ℝ) ^ n)⁻¹ / (2 : ℝ) ^ k < ((2 : ℝ) ^ n)⁻¹ :=
      div_lt_self h2n_inv (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega))
    linarith

/-- Stage $\Omega_1(h)$ of `Dynamics.dyadicHalvingMap` equals $\{0\}$. -/
theorem transfiniteNonwanderingSet_one_dyadicHalvingMap :
    transfiniteNonwanderingSet dyadicHalvingMap 1 = {⟨0, zero_mem_dyadicCompactSet⟩} := by
  rw [transfiniteNonwanderingSet_one, nonwanderingSet_dyadicHalvingMap]

/-- Birkhoff's center $C(h)$ of `Dynamics.dyadicHalvingMap` equals $\{0\}$. -/
theorem birkhoffCenter_dyadicHalvingMap :
    birkhoffCenter dyadicHalvingMap = {⟨0, zero_mem_dyadicCompactSet⟩} := by
  refine Subset.antisymm ?_ (by rintro _ rfl; exact
    recurrentSet_subset_birkhoffCenter _ isRecurrentPt_zero_dyadicHalvingMap)
  rw [← transfiniteNonwanderingSet_one_dyadicHalvingMap]
  exact birkhoffCenter_subset_transfiniteNonwanderingSet continuous_dyadicHalvingMap 1

/-- For `Dynamics.dyadicHalvingMap`, Birkhoff's center already equals $\Omega_1(h)$. -/
theorem birkhoffCenter_eq_transfiniteNonwanderingSet_one_dyadicHalvingMap :
    birkhoffCenter dyadicHalvingMap = transfiniteNonwanderingSet dyadicHalvingMap 1 := by
  rw [birkhoffCenter_dyadicHalvingMap, transfiniteNonwanderingSet_one_dyadicHalvingMap]

/-- For `Dynamics.dyadicHalvingMap`, $\Omega_1(h) \subsetneq \Omega_0(h) = \mathrm{univ}$. -/
theorem transfiniteNonwanderingSet_one_ssubset_univ_dyadicHalvingMap :
    transfiniteNonwanderingSet dyadicHalvingMap 1 ⊂ Set.univ := by
  rw [ssubset_iff_subset_ne]
  refine ⟨subset_univ _, fun h ↦ ?_⟩
  have h1 : (⟨1, by simpa using two_pow_inv_mem_dyadicCompactSet 0⟩ : dyadicCompactSet) ∈
      transfiniteNonwanderingSet dyadicHalvingMap 1 := h ▸ mem_univ _
  rw [transfiniteNonwanderingSet_one_dyadicHalvingMap, mem_singleton_iff] at h1
  have hval := congr_arg Subtype.val h1; norm_num at hval

/-- The truncated predecessor map $f_m : X_m \to X_m$ on the finite Alexandrov upper-set space
$X_m = \mathrm{WithUpperSet}\,(\mathrm{Fin}\,(m + 1))$, defined by $f_m(0) = 0$ and
$f_m(j + 1) = j$. -/
def upperFinPred (m : ℕ) (x : WithUpperSet (Fin (m + 1))) : WithUpperSet (Fin (m + 1)) :=
  WithUpperSet.toUpperSet ⟨(WithUpperSet.ofUpperSet x).val - 1, by omega⟩

/-- Definitional unfolding of `Dynamics.upperFinPred`. -/
lemma upperFinPred_def (m : ℕ) (x : WithUpperSet (Fin (m + 1))) :
    upperFinPred m x = WithUpperSet.toUpperSet ⟨(WithUpperSet.ofUpperSet x).val - 1, by omega⟩ :=
  rfl

/-- Underlying `Fin` value of `Dynamics.upperFinPred`. -/
@[simp, grind =] lemma val_ofUpperSet_upperFinPred (m : ℕ) (x : WithUpperSet (Fin (m + 1))) :
    (WithUpperSet.ofUpperSet (upperFinPred m x)).val = (WithUpperSet.ofUpperSet x).val - 1 := rfl

/-- For $m \ge 1$, the Alexandrov upper-set space `WithUpperSet (Fin (m + 1))` is nontrivial. -/
theorem nontrivial_withUpperSet_fin {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (WithUpperSet (Fin (m + 1))) :=
  ⟨WithUpperSet.toUpperSet ⟨0, by omega⟩, WithUpperSet.toUpperSet ⟨1, by omega⟩, fun h ↦ by
    have hval := congr_arg (fun z ↦ (WithUpperSet.ofUpperSet z).val) h; simp at hval⟩

/-- Typeclass instance witnessing nontriviality of `WithUpperSet (Fin (m + 2))`. -/
scoped instance instNontrivialWithUpperSetFinSucc (m : ℕ) :
    Nontrivial (WithUpperSet (Fin (m + 2))) :=
  nontrivial_withUpperSet_fin (Nat.succ_le_succ (Nat.zero_le m))

/-- The truncated predecessor map $f_m$ on `WithUpperSet (Fin (m + 1))` is continuous. -/
theorem continuous_upperFinPred (m : ℕ) : Continuous (upperFinPred m) := by
  rw [← IsUpperSet.monotone_iff_continuous]
  intro a b hab
  rw [← WithUpperSet.ofUpperSet_le_iff, Fin.le_iff_val_le_val] at hab ⊢
  simp only [val_ofUpperSet_upperFinPred]; omega

private lemma iterate_upperFinPred_val (m n : ℕ) (x : WithUpperSet (Fin (m + 1))) :
    (WithUpperSet.ofUpperSet ((upperFinPred m)^[n] x)).val =
      (WithUpperSet.ofUpperSet x).val - n := by
  induction n generalizing x with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply', val_ofUpperSet_upperFinPred, ih]; omega

/-- The recurrent locus of `Dynamics.upperFinPred` $m$ is the singleton $\{0\}$. -/
theorem recurrentSet_upperFinPred (m : ℕ) :
    recurrentSet (upperFinPred m) = {WithUpperSet.toUpperSet (0 : Fin (m + 1))} := by
  ext x; simp only [mem_recurrentSet_iff, mem_singleton_iff]
  constructor
  · intro hx; by_contra hx0
    have hpos : 1 ≤ (WithUpperSet.ofUpperSet x).val := by
      by_contra hle; apply hx0; apply WithUpperSet.ofUpperSet.injective; apply Fin.ext
      simp only [WithUpperSet.ofUpperSet_toUpperSet, Fin.val_zero]; omega
    have hnhds : Set.Ici x ∈ 𝓝 x := by
      rw [IsUpperSet.nhds_eq_principal_Ici]; exact Filter.mem_principal_self _
    rcases isRecurrentPt_iff_forall_nhds.mp hx (Set.Ici x) hnhds
        (WithUpperSet.ofUpperSet x).val with ⟨n, hn, hfn⟩
    have hle : (WithUpperSet.ofUpperSet x).val ≤
        (WithUpperSet.ofUpperSet ((upperFinPred m)^[n] x)).val :=
      Fin.le_iff_val_le_val.mp (WithUpperSet.ofUpperSet_le_iff.mpr hfn)
    rw [iterate_upperFinPred_val] at hle; omega
  · rintro rfl
    have hfix : Function.IsPeriodicPt (upperFinPred m) 1
        (WithUpperSet.toUpperSet (0 : Fin (m + 1))) := by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one]
      apply WithUpperSet.ofUpperSet.injective; apply Fin.ext; simp
    exact (isUniformlyRecurrentPt_of_isPeriodicPt zero_lt_one hfix).isRecurrentPt

/-- Birkhoff's center $C(f_m)$ of `Dynamics.upperFinPred` $m$ is the singleton $\{0\}$. -/
theorem birkhoffCenter_upperFinPred (m : ℕ) :
    birkhoffCenter (upperFinPred m) = {WithUpperSet.toUpperSet (0 : Fin (m + 1))} := by
  rw [birkhoffCenter_def, recurrentSet_upperFinPred, IsUpperSet.closure_singleton]
  ext x; simp only [mem_Iic, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hle : (WithUpperSet.ofUpperSet x).val ≤ 0 := by
    simpa [Fin.le_iff_val_le_val] using WithUpperSet.ofUpperSet_le_iff.mpr hx
  apply WithUpperSet.ofUpperSet.injective; apply Fin.ext
  simp only [WithUpperSet.ofUpperSet_toUpperSet, Fin.val_zero]; omega

/-- Exact depth-$m$ transfinite nonwandering filtration for `Dynamics.upperFinPred` $m$: for every
$0 \le r \le m$, $\Omega_r(f_m) = \{x \in X_m \mid x \le m - r\}$. -/
theorem transfiniteNonwanderingSet_upperFinPred (m : ℕ) {r : ℕ} (hr : r ≤ m) :
    transfiniteNonwanderingSet (upperFinPred m) (r : Ordinal) =
      {x : WithUpperSet (Fin (m + 1)) | (WithUpperSet.ofUpperSet x).val ≤ m - r} := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, transfiniteNonwanderingSet_zero, Nat.sub_zero]
    ext x; simp only [mem_univ, mem_ofPred_eq, true_iff]
    exact Nat.le_of_lt_succ (WithUpperSet.ofUpperSet x).isLt
  | succ r ih =>
    rw [Nat.cast_add_one, transfiniteNonwanderingSet_add_one, ih (by omega)]
    ext x; simp only [mem_restrictedNonwanderingSet_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hxS, hnw⟩; by_contra hgt
      have hnhds : Set.Ici x ∈ 𝓝 x := by
        rw [IsUpperSet.nhds_eq_principal_Ici]; exact Filter.mem_principal_self _
      rcases hnw (Set.Ici x) hnhds with ⟨n, hn, y, ⟨hyx, hyS⟩, hfnx, _⟩
      have hy_ge : (WithUpperSet.ofUpperSet x).val ≤ (WithUpperSet.ofUpperSet y).val :=
        Fin.le_iff_val_le_val.mp (WithUpperSet.ofUpperSet_le_iff.mpr hyx)
      have hfn_ge : (WithUpperSet.ofUpperSet x).val ≤
          (WithUpperSet.ofUpperSet ((upperFinPred m)^[n] y)).val :=
        Fin.le_iff_val_le_val.mp (WithUpperSet.ofUpperSet_le_iff.mpr hfnx)
      rw [iterate_upperFinPred_val] at hfn_ge
      change (WithUpperSet.ofUpperSet y).val ≤ m - r at hyS; omega
    · intro hle
      have hxS : (WithUpperSet.ofUpperSet x).val ≤ m - r := by omega
      refine ⟨hxS, fun U hU ↦ ?_⟩
      rw [IsUpperSet.nhds_eq_principal_Ici, Filter.mem_principal] at hU
      let y : WithUpperSet (Fin (m + 1)) :=
        WithUpperSet.toUpperSet ⟨(WithUpperSet.ofUpperSet x).val + 1, by omega⟩
      have hxI : x ∈ Set.Ici x := Set.mem_Ici.mpr le_rfl
      have hyI : y ∈ Set.Ici x := by
        rw [Set.mem_Ici, ← WithUpperSet.ofUpperSet_le_iff, Fin.le_iff_val_le_val]; simp [y]
      have hyS : (WithUpperSet.ofUpperSet y).val ≤ m - r := by
        simp only [y, WithUpperSet.ofUpperSet_toUpperSet]; omega
      have hfy : (upperFinPred m)^[1] y = x := by
        apply WithUpperSet.ofUpperSet.injective; apply Fin.ext; simp [y]
      refine ⟨1, le_rfl, y, ⟨hU hyI, hyS⟩, ?_⟩
      rw [mem_preimage, hfy]; exact ⟨hU hxI, hxS⟩

/-- At $m = 2$, Birkhoff's center of `Dynamics.upperFinPred` $2$ equals stage $\Omega_2(f_2)$. -/
theorem birkhoffCenter_eq_transfiniteNonwanderingSet_two_upperFinPred_two :
    birkhoffCenter (upperFinPred 2) = transfiniteNonwanderingSet (upperFinPred 2) 2 := by
  have h2 := transfiniteNonwanderingSet_upperFinPred 2 (r := 2) le_rfl
  rw [Nat.cast_ofNat] at h2; rw [birkhoffCenter_upperFinPred, h2]
  ext x; simp only [mem_singleton_iff, mem_ofPred_eq, Nat.sub_self]
  refine ⟨fun h ↦ by subst h; simp, fun hle ↦ ?_⟩
  apply WithUpperSet.ofUpperSet.injective; apply Fin.ext
  simp only [WithUpperSet.ofUpperSet_toUpperSet, Fin.val_zero]; omega

/-- Strict three-stage separation chain at $m = 2$:
$C(f_2) = \Omega_2(f_2) \subsetneq \Omega_1(f_2) \subsetneq \Omega_0(f_2) = X_2$. -/
theorem birkhoffCenter_ssubset_chain_upperFinPred_two :
    birkhoffCenter (upperFinPred 2) = transfiniteNonwanderingSet (upperFinPred 2) 2 ∧
      transfiniteNonwanderingSet (upperFinPred 2) 2 ⊂
        transfiniteNonwanderingSet (upperFinPred 2) 1 ∧
      transfiniteNonwanderingSet (upperFinPred 2) 1 ⊂
        transfiniteNonwanderingSet (upperFinPred 2) 0 := by
  refine ⟨birkhoffCenter_eq_transfiniteNonwanderingSet_two_upperFinPred_two, ?_, ?_⟩
  · have h2 := transfiniteNonwanderingSet_upperFinPred 2 (r := 2) le_rfl
    have h1 := transfiniteNonwanderingSet_upperFinPred 2 (r := 1) (by omega)
    rw [Nat.cast_ofNat] at h2; rw [Nat.cast_one] at h1; rw [ssubset_iff_subset_ne]
    refine ⟨antitone_transfiniteNonwanderingSet (upperFinPred 2) (by norm_num), fun heq ↦ ?_⟩
    have hmem : WithUpperSet.toUpperSet (1 : Fin 3) ∈
        transfiniteNonwanderingSet (upperFinPred 2) 1 := by rw [h1]; simp
    rw [← heq, h2] at hmem; simp at hmem
  · have h1 := transfiniteNonwanderingSet_upperFinPred 2 (r := 1) (by omega)
    rw [Nat.cast_one] at h1; rw [ssubset_iff_subset_ne]
    refine ⟨antitone_transfiniteNonwanderingSet (upperFinPred 2) (by norm_num), fun heq ↦ ?_⟩
    have hmem : WithUpperSet.toUpperSet (2 : Fin 3) ∈
        transfiniteNonwanderingSet (upperFinPred 2) 0 := by
      rw [transfiniteNonwanderingSet_zero]; exact mem_univ _
    rw [← heq, h1] at hmem; simp at hmem

/-- Positive `[Nontrivial]` non-vacuity witness for membership in `Dynamics.birkhoffCenter` and
`Dynamics.transfiniteNonwanderingCore` on a compact metric space (`Dynamics.dyadicCompactSet`). -/
theorem exists_nontrivial_mem_birkhoffCenter :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (_ : CompactSpace X) (f : X → X)
      (x : X), Continuous f ∧ x ∈ birkhoffCenter f ∧ x ∈ transfiniteNonwanderingCore f := by
  have h0 : (⟨0, zero_mem_dyadicCompactSet⟩ : dyadicCompactSet) ∈
      birkhoffCenter dyadicHalvingMap := by rw [birkhoffCenter_dyadicHalvingMap]; rfl
  exact ⟨dyadicCompactSet, inferInstance, inferInstance, inferInstance, dyadicHalvingMap, _,
    continuous_dyadicHalvingMap, h0,
    birkhoffCenter_subset_transfiniteNonwanderingCore continuous_dyadicHalvingMap h0⟩

/-- Negative `[Nontrivial]` non-tautology witness showing that points of a nontrivial compact
metric space can lie outside $\Omega_1(f)$ (and hence outside `Dynamics.transfiniteNonwanderingCore`
and `Dynamics.birkhoffCenter`), and that $\Omega_1(f)$ can strictly contain
`Dynamics.transfiniteNonwanderingCore` on a finite Alexandrov space. -/
theorem exists_nontrivial_not_mem_birkhoffCenter :
    (∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (_ : CompactSpace X) (f : X → X)
      (x : X), Continuous f ∧ x ∉ transfiniteNonwanderingSet f 1 ∧ x ∉ birkhoffCenter f) ∧
    (∃ (Y : Type) (_ : Nontrivial Y) (_ : TopologicalSpace Y) (g : Y → Y) (y : Y),
      Continuous g ∧ y ∈ nonwanderingSet g ∧ y ∉ birkhoffCenter g) := by
  refine ⟨⟨dyadicCompactSet, inferInstance, inferInstance, inferInstance, dyadicHalvingMap,
    ⟨1, by simpa using two_pow_inv_mem_dyadicCompactSet 0⟩, continuous_dyadicHalvingMap, ?_, ?_⟩,
    ⟨WithUpperSet (Fin 3), inferInstance, inferInstance, upperFinPred 2,
      WithUpperSet.toUpperSet (1 : Fin 3), continuous_upperFinPred 2, ?_, ?_⟩⟩
  · rw [transfiniteNonwanderingSet_one_dyadicHalvingMap, mem_singleton_iff]
    intro h; have hval := congr_arg Subtype.val h; norm_num at hval
  · rw [birkhoffCenter_dyadicHalvingMap, mem_singleton_iff]
    intro h; have hval := congr_arg Subtype.val h; norm_num at hval
  · rw [← transfiniteNonwanderingSet_one]
    have h1 := transfiniteNonwanderingSet_upperFinPred 2 (r := 1) (by omega)
    rw [Nat.cast_one] at h1; rw [h1]; simp
  · rw [birkhoffCenter_upperFinPred, mem_singleton_iff]
    intro h; have hval := congr_arg (fun z ↦ (WithUpperSet.ofUpperSet z).val) h; simp at hval

end SeparationWitnesses

end Dynamics
