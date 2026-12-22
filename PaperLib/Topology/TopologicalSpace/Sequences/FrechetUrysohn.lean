module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Sequences

/-!
# Pointwise, Strongly, and Strictly Fréchet–Urysohn Spaces and Strong $\alpha_4$-Spaces

This module extends `Mathlib.Topology.Sequences` with pointwise and global sequential
convergence properties between first-countability and the Fréchet–Urysohn property, together with
the strong $\alpha_4$ property and the sequential fan separation witness $S_\omega$.

## Main definitions

- `PaperLib.FrechetUrysohnAt`: pointwise Fréchet–Urysohn property at a point $x \in X$.
- `PaperLib.StronglyFrechetUrysohnAt`, `PaperLib.StronglyFrechetUrysohnSpace`: pointwise and global
  strongly Fréchet–Urysohn (countably bi-sequential) properties.
- `PaperLib.StrictlyFrechetUrysohnAt`, `PaperLib.StrictlyFrechetUrysohnSpace`: pointwise and global
  strictly Fréchet–Urysohn properties.
- `PaperLib.StrongAlpha4At`, `PaperLib.StrongAlpha4Space`: pointwise and global strong $\alpha_4$
  sheaf-amalgamation properties.
- `PaperLib.SeqFan`: the sequential fan $S_\omega$ on $(\mathbb{N} \times \mathbb{N}) \oplus
  \mathrm{Unit}$ with its topology `PaperLib.instTopologicalSpaceSeqFan`, fan points
  `PaperLib.SeqFan.pt`, apex `PaperLib.SeqFan.apex`, and basic neighborhoods
  `PaperLib.SeqFan.basicNbhd`.

## Main results

- **Permanence**: `PaperLib.Topology.IsInducing.*`, `PaperLib.Homeomorph.*_iff`, and
  `PaperLib.Subtype.inst*` for strictly/strongly Fréchet–Urysohn and strong $\alpha_4$-spaces.
- **Implication chain**: `PaperLib.FirstCountableTopology.strictlyFrechetUrysohnSpace`,
  `PaperLib.StrictlyFrechetUrysohnSpace.toStronglyFrechetUrysohnSpace`,
  `PaperLib.StronglyFrechetUrysohnSpace.toFrechetUrysohnSpace`,
  `PaperLib.StronglyFrechetUrysohnSpace.toStrongAlpha4Space`, and the equivalence
  `PaperLib.stronglyFrechetUrysohnSpace_iff_frechetUrysohnSpace_and_strongAlpha4Space`.
- **Witnesses**: positive witnesses on $\mathbb{R}$ (`PaperLib.strictlyFrechetUrysohnSpace_real`,
  `PaperLib.stronglyFrechetUrysohnSpace_real`, `PaperLib.strongAlpha4Space_real`), and separation
  via `PaperLib.SeqFan` (`PaperLib.instT2SpaceSeqFan`, `PaperLib.instFrechetUrysohnSpaceSeqFan`,
  `PaperLib.SeqFan.not_strongAlpha4At_apex`, `PaperLib.not_strongAlpha4Space_seqFan`,
  `PaperLib.not_stronglyFrechetUrysohnSpace_seqFan`,
  `PaperLib.not_strictlyFrechetUrysohnSpace_seqFan`, `PaperLib.not_firstCountableTopology_seqFan`,
  `PaperLib.exists_t2Space_frechetUrysohnSpace_not_strongAlpha4Space`).

## References

- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 3-88538-006-4.
- A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*,
  Atlantis Press, Paris, 2008, DOI `10.2991/978-94-91216-35-0`.
- F. Siwiec, *Sequence-covering and countably bi-quotient mappings*,
  General Topology and its Applications **1** (1971), no. 2, 143–154,
  DOI `10.1016/0016-660x(71)90120-6`.
- P. Nyikos, *Metrizability and the Fréchet–Urysohn property in topological groups*,
  Proc. Amer. Math. Soc. **83** (1981), 793–801,
  DOI `10.1090/s0002-9939-1981-0630057-2`.
- P. Nyikos, *Subsets of $\omega^\omega$ and the Fréchet–Urysohn and $\alpha_i$-properties*,
  Topology and its Applications **48** (1992), 91–116,
  DOI `10.1016/0166-8641(92)90021-q`.
* Meng Bao, Xiaoyuan Zhang, Xiaoquan Xu, *Topological gyrogroups with Frechet-Urysohn property
  and omega^{omega}-base*, arXiv:2104.11875 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Filter Function Set Topology

section TopologicalSpace

/-! ### Definitions and characterizations -/

section Definitions

/-- A topological space $X$ is **Fréchet–Urysohn at $x \in X$** if every subset $A \subseteq X$
with $x \in \overline{A}$ contains a sequence converging to $x$. -/
def FrechetUrysohnAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ∀ A : Set X, x ∈ closure A → ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x)

/-- Definitional unfolding of `FrechetUrysohnAt`. -/
theorem frechetUrysohnAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    FrechetUrysohnAt X x =
      (∀ A : Set X, x ∈ closure A → ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x)) := by
  rfl

/-- Characterization of `FrechetUrysohnAt`. -/
@[grind =]
theorem frechetUrysohnAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    FrechetUrysohnAt X x ↔
      ∀ A : Set X, x ∈ closure A → ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- A space is Fréchet–Urysohn at $x$ iff every set containing $x$ in its closure contains $x$ in
its sequential closure. -/
theorem frechetUrysohnAt_iff_forall_mem_seqClosure {X : Type*} [TopologicalSpace X] {x : X} :
    FrechetUrysohnAt X x ↔ ∀ A : Set X, x ∈ closure A → x ∈ seqClosure A :=
  Iff.rfl

/-- A topological space is a `FrechetUrysohnSpace` iff it is Fréchet–Urysohn at every point. -/
theorem frechetUrysohnSpace_iff_forall_frechetUrysohnAt {X : Type*} [TopologicalSpace X] :
    FrechetUrysohnSpace X ↔ ∀ x : X, FrechetUrysohnAt X x :=
  ⟨fun h _ A hx ↦ h.closure_subset_seqClosure A hx, fun h ↦ ⟨fun A x hx ↦ h x A hx⟩⟩

/-- In a `FrechetUrysohnSpace`, every point satisfies `FrechetUrysohnAt`. -/
theorem FrechetUrysohnSpace.frechetUrysohnAt {X : Type*} [TopologicalSpace X]
    [FrechetUrysohnSpace X] (x : X) : FrechetUrysohnAt X x :=
  frechetUrysohnSpace_iff_forall_frechetUrysohnAt.mp inferInstance x

/-- A topological space $X$ is **strongly Fréchet–Urysohn at $x \in X$** (countably
bi-sequential at $x$) if for every antitone sequence $(A_n)_{n \in \mathbb{N}}$ of subsets with
$x \in \bigcap_{n \in \mathbb{N}} \overline{A_n}$, there exists $u_n \in A_n$ converging to $x$. -/
def StronglyFrechetUrysohnAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ∀ A : ℕ → Set X, Antitone A → (∀ n, x ∈ closure (A n)) →
    ∃ u : ℕ → X, (∀ n, u n ∈ A n) ∧ Tendsto u atTop (𝓝 x)

/-- Definitional unfolding of `StronglyFrechetUrysohnAt`. -/
theorem stronglyFrechetUrysohnAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    StronglyFrechetUrysohnAt X x =
      (∀ A : ℕ → Set X, Antitone A → (∀ n, x ∈ closure (A n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ A n) ∧ Tendsto u atTop (𝓝 x)) := by
  rfl

/-- Characterization of `StronglyFrechetUrysohnAt`. -/
@[grind =]
theorem stronglyFrechetUrysohnAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    StronglyFrechetUrysohnAt X x ↔
      ∀ A : ℕ → Set X, Antitone A → (∀ n, x ∈ closure (A n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ A n) ∧ Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- A topological space $X$ is **strongly Fréchet–Urysohn** if it is strongly Fréchet–Urysohn at
every point. -/
class StronglyFrechetUrysohnSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point of $X$ satisfies `StronglyFrechetUrysohnAt`. -/
  stronglyFrechetUrysohnAt : ∀ x : X, StronglyFrechetUrysohnAt X x

/-- A space is `StronglyFrechetUrysohnSpace` iff it is strongly Fréchet–Urysohn at every point. -/
theorem stronglyFrechetUrysohnSpace_iff_forall_stronglyFrechetUrysohnAt
    {X : Type*} [TopologicalSpace X] :
    StronglyFrechetUrysohnSpace X ↔ ∀ x : X, StronglyFrechetUrysohnAt X x :=
  ⟨fun h ↦ h.stronglyFrechetUrysohnAt, fun h ↦ ⟨h⟩⟩

/-- Characterization of `StronglyFrechetUrysohnSpace`. -/
@[grind =]
theorem stronglyFrechetUrysohnSpace_iff {X : Type*} [TopologicalSpace X] :
    StronglyFrechetUrysohnSpace X ↔
      ∀ (x : X) (A : ℕ → Set X), Antitone A → (∀ n, x ∈ closure (A n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ A n) ∧ Tendsto u atTop (𝓝 x) :=
  ⟨fun h ↦ h.stronglyFrechetUrysohnAt, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ is **strictly Fréchet–Urysohn at $x \in X$** if for every sequence
$(A_n)_{n \in \mathbb{N}}$ of subsets with $x \in \bigcap_{n \in \mathbb{N}} \overline{A_n}$,
there exists $u_n \in A_n$ converging to $x$. -/
def StrictlyFrechetUrysohnAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ∀ A : ℕ → Set X, (∀ n, x ∈ closure (A n)) →
    ∃ u : ℕ → X, (∀ n, u n ∈ A n) ∧ Tendsto u atTop (𝓝 x)

/-- Definitional unfolding of `StrictlyFrechetUrysohnAt`. -/
theorem strictlyFrechetUrysohnAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    StrictlyFrechetUrysohnAt X x =
      (∀ A : ℕ → Set X, (∀ n, x ∈ closure (A n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ A n) ∧ Tendsto u atTop (𝓝 x)) := by
  rfl

/-- Characterization of `StrictlyFrechetUrysohnAt`. -/
@[grind =]
theorem strictlyFrechetUrysohnAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    StrictlyFrechetUrysohnAt X x ↔
      ∀ A : ℕ → Set X, (∀ n, x ∈ closure (A n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ A n) ∧ Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- A topological space $X$ is **strictly Fréchet–Urysohn** if it is strictly Fréchet–Urysohn at
every point. -/
class StrictlyFrechetUrysohnSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every point of $X$ satisfies `StrictlyFrechetUrysohnAt`. -/
  strictlyFrechetUrysohnAt : ∀ x : X, StrictlyFrechetUrysohnAt X x

/-- A space is `StrictlyFrechetUrysohnSpace` iff it is strictly Fréchet–Urysohn at every point. -/
theorem strictlyFrechetUrysohnSpace_iff_forall_strictlyFrechetUrysohnAt
    {X : Type*} [TopologicalSpace X] :
    StrictlyFrechetUrysohnSpace X ↔ ∀ x : X, StrictlyFrechetUrysohnAt X x :=
  ⟨fun h ↦ h.strictlyFrechetUrysohnAt, fun h ↦ ⟨h⟩⟩

/-- Characterization of `StrictlyFrechetUrysohnSpace`. -/
@[grind =]
theorem strictlyFrechetUrysohnSpace_iff {X : Type*} [TopologicalSpace X] :
    StrictlyFrechetUrysohnSpace X ↔
      ∀ (x : X) (A : ℕ → Set X), (∀ n, x ∈ closure (A n)) →
        ∃ u : ℕ → X, (∀ n, u n ∈ A n) ∧ Tendsto u atTop (𝓝 x) :=
  ⟨fun h ↦ h.strictlyFrechetUrysohnAt, fun h ↦ ⟨h⟩⟩

/-- A topological space $X$ satisfies the **strong $\alpha_4$ property at $a \in X$** if whenever
each row $q \mapsto x_{p, q}$ of a double sequence $x : \mathbb{N} \to \mathbb{N} \to X$
converges to $a$, there exist strictly increasing sequences $l, m : \mathbb{N} \to \mathbb{N}$
such that $k \mapsto x_{l(k), m(k)}$ converges to $a$. -/
def StrongAlpha4At (X : Type*) [TopologicalSpace X] (a : X) : Prop :=
  ∀ x : ℕ → ℕ → X, (∀ p, Tendsto (x p) atTop (𝓝 a)) →
    ∃ l m : ℕ → ℕ, StrictMono l ∧ StrictMono m ∧
      Tendsto (fun k ↦ x (l k) (m k)) atTop (𝓝 a)

/-- Definitional unfolding of `StrongAlpha4At`. -/
theorem strongAlpha4At_def (X : Type*) [TopologicalSpace X] (a : X) :
    StrongAlpha4At X a =
      (∀ x : ℕ → ℕ → X, (∀ p, Tendsto (x p) atTop (𝓝 a)) →
        ∃ l m : ℕ → ℕ, StrictMono l ∧ StrictMono m ∧
          Tendsto (fun k ↦ x (l k) (m k)) atTop (𝓝 a)) := by
  rfl

/-- Characterization of `StrongAlpha4At`. -/
@[grind =]
theorem strongAlpha4At_iff {X : Type*} [TopologicalSpace X] {a : X} :
    StrongAlpha4At X a ↔
      ∀ x : ℕ → ℕ → X, (∀ p, Tendsto (x p) atTop (𝓝 a)) →
        ∃ l m : ℕ → ℕ, StrictMono l ∧ StrictMono m ∧
          Tendsto (fun k ↦ x (l k) (m k)) atTop (𝓝 a) :=
  Iff.rfl

/-- A topological space $X$ is a **strong $\alpha_4$-space** if it satisfies `StrongAlpha4At` at
every point. -/
class StrongAlpha4Space (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every sequence of sequences converging to a common limit admits a strictly increasing
  diagonal subsequence converging to that limit. -/
  exists_strictMono_tendsto :
    ∀ (x : ℕ → ℕ → X) (a : X), (∀ p, Tendsto (x p) atTop (𝓝 a)) →
      ∃ l m : ℕ → ℕ, StrictMono l ∧ StrictMono m ∧
        Tendsto (fun k ↦ x (l k) (m k)) atTop (𝓝 a)

/-- Every point of a `StrongAlpha4Space` satisfies `StrongAlpha4At`. -/
theorem StrongAlpha4Space.strongAlpha4At {X : Type*} [TopologicalSpace X]
    [StrongAlpha4Space X] (a : X) : StrongAlpha4At X a :=
  fun x hx ↦ StrongAlpha4Space.exists_strictMono_tendsto x a hx

/-- A space is `StrongAlpha4Space` iff it satisfies `StrongAlpha4At` at every point. -/
theorem strongAlpha4Space_iff_forall_strongAlpha4At {X : Type*} [TopologicalSpace X] :
    StrongAlpha4Space X ↔ ∀ a : X, StrongAlpha4At X a :=
  ⟨fun h a ↦ h.strongAlpha4At a, fun h ↦ ⟨fun x a hx ↦ h a x hx⟩⟩

/-- Characterization of `StrongAlpha4Space`. -/
@[grind =]
theorem strongAlpha4Space_iff {X : Type*} [TopologicalSpace X] :
    StrongAlpha4Space X ↔
      ∀ (x : ℕ → ℕ → X) (a : X), (∀ p, Tendsto (x p) atTop (𝓝 a)) →
        ∃ l m : ℕ → ℕ, StrictMono l ∧ StrictMono m ∧
          Tendsto (fun k ↦ x (l k) (m k)) atTop (𝓝 a) :=
  ⟨fun h ↦ h.exists_strictMono_tendsto, fun h ↦ ⟨h⟩⟩

end Definitions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Inducing maps, homeomorphisms, and subtypes -/

section Permanence

/-- `Topology.IsInducing` pulls back `FrechetUrysohnAt`. -/
theorem Topology.IsInducing.frechetUrysohnAt {f : X → Y} (hf : _root_.Topology.IsInducing f)
    {x : X} (hx : FrechetUrysohnAt Y (f x)) : FrechetUrysohnAt X x := by
  intro A hxA
  obtain ⟨v, hv_mem, hv_lim⟩ :=
    hx (f '' A) (image_closure_subset_closure_image hf.continuous ⟨x, hxA, rfl⟩)
  choose u hu_mem huv using hv_mem
  refine ⟨u, hu_mem, hf.tendsto_nhds_iff.mpr ?_⟩
  simpa only [Function.comp_def, huv] using hv_lim

/-- `Topology.IsInducing` pulls back `StronglyFrechetUrysohnAt`. -/
theorem Topology.IsInducing.stronglyFrechetUrysohnAt {f : X → Y}
    (hf : _root_.Topology.IsInducing f) {x : X} (hx : StronglyFrechetUrysohnAt Y (f x)) :
    StronglyFrechetUrysohnAt X x := by
  intro A hA_anti hxA
  obtain ⟨v, hv_mem, hv_lim⟩ := hx (fun n ↦ f '' A n) (fun _ _ hmn ↦ image_mono (hA_anti hmn))
    (fun n ↦ image_closure_subset_closure_image hf.continuous ⟨x, hxA n, rfl⟩)
  choose u hu_mem huv using hv_mem
  refine ⟨u, hu_mem, hf.tendsto_nhds_iff.mpr ?_⟩
  simpa only [Function.comp_def, huv] using hv_lim

/-- `Topology.IsInducing` pulls back `StronglyFrechetUrysohnSpace`. -/
theorem Topology.IsInducing.stronglyFrechetUrysohnSpace [StronglyFrechetUrysohnSpace Y]
    {f : X → Y} (hf : _root_.Topology.IsInducing f) : StronglyFrechetUrysohnSpace X :=
  ⟨fun x ↦ PaperLib.Topology.IsInducing.stronglyFrechetUrysohnAt hf
    (StronglyFrechetUrysohnSpace.stronglyFrechetUrysohnAt (f x))⟩

/-- `Topology.IsInducing` pulls back `StrictlyFrechetUrysohnAt`. -/
theorem Topology.IsInducing.strictlyFrechetUrysohnAt {f : X → Y}
    (hf : _root_.Topology.IsInducing f) {x : X} (hx : StrictlyFrechetUrysohnAt Y (f x)) :
    StrictlyFrechetUrysohnAt X x := by
  intro A hxA
  obtain ⟨v, hv_mem, hv_lim⟩ :=
    hx (fun n ↦ f '' A n) (fun n ↦ image_closure_subset_closure_image hf.continuous ⟨x, hxA n, rfl⟩)
  choose u hu_mem huv using hv_mem
  refine ⟨u, hu_mem, hf.tendsto_nhds_iff.mpr ?_⟩
  simpa only [Function.comp_def, huv] using hv_lim

/-- `Topology.IsInducing` pulls back `StrictlyFrechetUrysohnSpace`. -/
theorem Topology.IsInducing.strictlyFrechetUrysohnSpace [StrictlyFrechetUrysohnSpace Y]
    {f : X → Y} (hf : _root_.Topology.IsInducing f) : StrictlyFrechetUrysohnSpace X :=
  ⟨fun x ↦ PaperLib.Topology.IsInducing.strictlyFrechetUrysohnAt hf
    (StrictlyFrechetUrysohnSpace.strictlyFrechetUrysohnAt (f x))⟩

/-- `Topology.IsInducing` pulls back `StrongAlpha4At`. -/
theorem Topology.IsInducing.strongAlpha4At {f : X → Y} (hf : _root_.Topology.IsInducing f)
    {a : X} (ha : StrongAlpha4At Y (f a)) : StrongAlpha4At X a := by
  intro x hx
  obtain ⟨l, m, hl, hm, hlim⟩ :=
    ha (fun p q ↦ f (x p q)) fun p ↦ (hf.continuous.tendsto a).comp (hx p)
  exact ⟨l, m, hl, hm, hf.tendsto_nhds_iff.mpr hlim⟩

/-- `Topology.IsInducing` pulls back `StrongAlpha4Space`. -/
theorem Topology.IsInducing.strongAlpha4Space [StrongAlpha4Space Y] {f : X → Y}
    (hf : _root_.Topology.IsInducing f) : StrongAlpha4Space X :=
  ⟨fun _ a hx ↦ PaperLib.Topology.IsInducing.strongAlpha4At hf
    (StrongAlpha4Space.strongAlpha4At (f a)) _ hx⟩

/-- Homeomorphisms preserve `FrechetUrysohnAt`. -/
theorem Homeomorph.frechetUrysohnAt_iff (e : X ≃ₜ Y) (x : X) :
    FrechetUrysohnAt X x ↔ FrechetUrysohnAt Y (e x) :=
  ⟨fun hx ↦ by
      simpa only [e.symm_apply_apply] using
        PaperLib.Topology.IsInducing.frechetUrysohnAt e.symm.isInducing (x := e x)
          (by simpa only [e.symm_apply_apply] using hx),
    fun hy ↦ PaperLib.Topology.IsInducing.frechetUrysohnAt e.isInducing hy⟩

/-- Homeomorphisms preserve `FrechetUrysohnSpace`. -/
theorem Homeomorph.frechetUrysohnSpace_iff (e : X ≃ₜ Y) :
    FrechetUrysohnSpace X ↔ FrechetUrysohnSpace Y :=
  ⟨fun _ ↦ e.symm.isInducing.frechetUrysohnSpace, fun _ ↦ e.isInducing.frechetUrysohnSpace⟩

/-- Homeomorphisms preserve `StronglyFrechetUrysohnAt`. -/
theorem Homeomorph.stronglyFrechetUrysohnAt_iff (e : X ≃ₜ Y) (x : X) :
    StronglyFrechetUrysohnAt X x ↔ StronglyFrechetUrysohnAt Y (e x) :=
  ⟨fun hx ↦ PaperLib.Topology.IsInducing.stronglyFrechetUrysohnAt e.symm.isInducing (x := e x)
      (by simpa only [e.symm_apply_apply] using hx),
    fun hy ↦ PaperLib.Topology.IsInducing.stronglyFrechetUrysohnAt e.isInducing hy⟩

/-- Homeomorphisms preserve `StronglyFrechetUrysohnSpace`. -/
theorem Homeomorph.stronglyFrechetUrysohnSpace_iff (e : X ≃ₜ Y) :
    StronglyFrechetUrysohnSpace X ↔ StronglyFrechetUrysohnSpace Y :=
  ⟨fun _ ↦ PaperLib.Topology.IsInducing.stronglyFrechetUrysohnSpace e.symm.isInducing,
    fun _ ↦ PaperLib.Topology.IsInducing.stronglyFrechetUrysohnSpace e.isInducing⟩

/-- Homeomorphisms preserve `StrictlyFrechetUrysohnAt`. -/
theorem Homeomorph.strictlyFrechetUrysohnAt_iff (e : X ≃ₜ Y) (x : X) :
    StrictlyFrechetUrysohnAt X x ↔ StrictlyFrechetUrysohnAt Y (e x) :=
  ⟨fun hx ↦ PaperLib.Topology.IsInducing.strictlyFrechetUrysohnAt e.symm.isInducing (x := e x)
      (by simpa only [e.symm_apply_apply] using hx),
    fun hy ↦ PaperLib.Topology.IsInducing.strictlyFrechetUrysohnAt e.isInducing hy⟩

/-- Homeomorphisms preserve `StrictlyFrechetUrysohnSpace`. -/
theorem Homeomorph.strictlyFrechetUrysohnSpace_iff (e : X ≃ₜ Y) :
    StrictlyFrechetUrysohnSpace X ↔ StrictlyFrechetUrysohnSpace Y :=
  ⟨fun _ ↦ PaperLib.Topology.IsInducing.strictlyFrechetUrysohnSpace e.symm.isInducing,
    fun _ ↦ PaperLib.Topology.IsInducing.strictlyFrechetUrysohnSpace e.isInducing⟩

/-- Homeomorphisms preserve `StrongAlpha4At`. -/
theorem Homeomorph.strongAlpha4At_iff (e : X ≃ₜ Y) (a : X) :
    StrongAlpha4At X a ↔ StrongAlpha4At Y (e a) :=
  ⟨fun ha ↦ PaperLib.Topology.IsInducing.strongAlpha4At e.symm.isInducing (a := e a)
      (by simpa only [e.symm_apply_apply] using ha),
    fun hb ↦ PaperLib.Topology.IsInducing.strongAlpha4At e.isInducing hb⟩

/-- Homeomorphisms preserve `StrongAlpha4Space`. -/
theorem Homeomorph.strongAlpha4Space_iff (e : X ≃ₜ Y) :
    StrongAlpha4Space X ↔ StrongAlpha4Space Y :=
  ⟨fun _ ↦ PaperLib.Topology.IsInducing.strongAlpha4Space e.symm.isInducing,
    fun _ ↦ PaperLib.Topology.IsInducing.strongAlpha4Space e.isInducing⟩

/-- Homeomorphisms preserve `SequentialSpace`. -/
theorem Homeomorph.sequentialSpace_iff (e : X ≃ₜ Y) :
    SequentialSpace X ↔ SequentialSpace Y :=
  ⟨fun _ ↦ e.isQuotientMap.sequentialSpace, fun _ ↦ e.symm.isQuotientMap.sequentialSpace⟩

/-- Subtype of a strictly Fréchet–Urysohn space is strictly Fréchet–Urysohn. -/
instance Subtype.instStrictlyFrechetUrysohnSpace [StrictlyFrechetUrysohnSpace X]
    {p : X → Prop} : StrictlyFrechetUrysohnSpace (Subtype p) :=
  PaperLib.Topology.IsInducing.strictlyFrechetUrysohnSpace _root_.Topology.IsInducing.subtypeVal

/-- Subtype of a strongly Fréchet–Urysohn space is strongly Fréchet–Urysohn. -/
instance Subtype.instStronglyFrechetUrysohnSpace [StronglyFrechetUrysohnSpace X]
    {p : X → Prop} : StronglyFrechetUrysohnSpace (Subtype p) :=
  PaperLib.Topology.IsInducing.stronglyFrechetUrysohnSpace _root_.Topology.IsInducing.subtypeVal

/-- Subtype of a strong $\alpha_4$-space is a strong $\alpha_4$-space. -/
instance Subtype.instStrongAlpha4Space [StrongAlpha4Space X] {p : X → Prop} :
    StrongAlpha4Space (Subtype p) :=
  PaperLib.Topology.IsInducing.strongAlpha4Space _root_.Topology.IsInducing.subtypeVal

end Permanence

/-! ### Implication chain -/

section Implications

/-- If `𝓝 x` is countably generated, then $X$ is strictly Fréchet–Urysohn at $x$. -/
theorem strictlyFrechetUrysohnAt_of_isCountablyGenerated {x : X}
    [IsCountablyGenerated (𝓝 x)] : StrictlyFrechetUrysohnAt X x := by
  intro A hx
  obtain ⟨U, hU_anti, hU_mem⟩ := (𝓝 x).exists_antitone_seq
  have hne : ∀ n, (U n ∩ A n).Nonempty := fun n ↦
    mem_closure_iff_nhds.mp (hx n) (U n) (hU_mem.mpr ⟨n, Subset.rfl⟩)
  choose u huU huA using hne
  refine ⟨u, huA, tendsto_atTop'.mpr fun s hs ↦ ?_⟩
  obtain ⟨N, hNs⟩ := hU_mem.mp hs
  exact ⟨N, fun n hn ↦ hNs (hU_anti hn (huU n))⟩

/-- Every first-countable space is strictly Fréchet–Urysohn. -/
instance (priority := 100) FirstCountableTopology.strictlyFrechetUrysohnSpace
    [FirstCountableTopology X] : StrictlyFrechetUrysohnSpace X :=
  ⟨fun _ ↦ strictlyFrechetUrysohnAt_of_isCountablyGenerated⟩

/-- Strictly Fréchet–Urysohn at $x$ implies strongly Fréchet–Urysohn at $x$. -/
theorem StrictlyFrechetUrysohnAt.stronglyFrechetUrysohnAt {x : X}
    (hx : StrictlyFrechetUrysohnAt X x) : StronglyFrechetUrysohnAt X x :=
  fun A _ hA ↦ hx A hA

/-- Every strictly Fréchet–Urysohn space is strongly Fréchet–Urysohn. -/
instance (priority := 100) StrictlyFrechetUrysohnSpace.toStronglyFrechetUrysohnSpace
    [StrictlyFrechetUrysohnSpace X] : StronglyFrechetUrysohnSpace X :=
  ⟨fun x ↦ (StrictlyFrechetUrysohnSpace.strictlyFrechetUrysohnAt x).stronglyFrechetUrysohnAt⟩

/-- Strongly Fréchet–Urysohn at $x$ implies Fréchet–Urysohn at $x$. -/
theorem StronglyFrechetUrysohnAt.frechetUrysohnAt {x : X}
    (hx : StronglyFrechetUrysohnAt X x) : FrechetUrysohnAt X x :=
  fun A hA ↦ hx (fun _ ↦ A) antitone_const (fun _ ↦ hA)

/-- Strictly Fréchet–Urysohn at $x$ implies Fréchet–Urysohn at $x$. -/
theorem StrictlyFrechetUrysohnAt.frechetUrysohnAt {x : X}
    (hx : StrictlyFrechetUrysohnAt X x) : FrechetUrysohnAt X x :=
  hx.stronglyFrechetUrysohnAt.frechetUrysohnAt

/-- Every strongly Fréchet–Urysohn space is a `FrechetUrysohnSpace`. -/
scoped instance (priority := 100) StronglyFrechetUrysohnSpace.toFrechetUrysohnSpace
    [StronglyFrechetUrysohnSpace X] : FrechetUrysohnSpace X :=
  frechetUrysohnSpace_iff_forall_frechetUrysohnAt.mpr fun x ↦
    (StronglyFrechetUrysohnSpace.stronglyFrechetUrysohnAt x).frechetUrysohnAt

/-- Strongly Fréchet–Urysohn at $a$ implies `StrongAlpha4At` at $a$. -/
theorem StronglyFrechetUrysohnAt.strongAlpha4At {a : X}
    (ha : StronglyFrechetUrysohnAt X a) : StrongAlpha4At X a := by
  intro x hx
  let A : ℕ → Set X := fun n ↦ {y : X | ∃ p q : ℕ, n ≤ p ∧ n ≤ q ∧ x p q = y}
  have hA_anti : Antitone A := fun m n hmn y ⟨p, q, hp, hq, hxy⟩ ↦
    ⟨p, q, hmn.trans hp, hmn.trans hq, hxy⟩
  have hA_cl : ∀ n, a ∈ closure (A n) := fun n ↦ mem_closure_iff_nhds.mpr fun U hU ↦ by
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hx n hU)
    exact ⟨x n (max n Q), hQ (max n Q) (le_max_right n Q), n, max n Q, le_rfl,
      le_max_left n Q, rfl⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := ha A hA_anti hA_cl
  choose p q hp hq hxpq using hu_mem
  let φ : ℕ → ℕ := Nat.rec 0 fun _ k ↦ max (k + 1) (max (p k + 1) (q k + 1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ j)) (le_max_left _ _)
  have hl : StrictMono (p ∘ φ) := strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_self (p (φ j)))
      ((le_trans (le_max_left _ _) (le_max_right _ _)).trans (hp (φ (j + 1))))
  have hm : StrictMono (q ∘ φ) := strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_self (q (φ j)))
      ((le_trans (le_max_right _ _) (le_max_right _ _)).trans (hq (φ (j + 1))))
  refine ⟨p ∘ φ, q ∘ φ, hl, hm, ?_⟩
  have hEq : (fun k ↦ x ((p ∘ φ) k) ((q ∘ φ) k)) = u ∘ φ := funext fun k ↦ hxpq (φ k)
  rw [hEq]
  exact hu_lim.comp hφ.tendsto_atTop

/-- Strictly Fréchet–Urysohn at $a$ implies `StrongAlpha4At` at $a$. -/
theorem StrictlyFrechetUrysohnAt.strongAlpha4At {a : X}
    (ha : StrictlyFrechetUrysohnAt X a) : StrongAlpha4At X a :=
  ha.stronglyFrechetUrysohnAt.strongAlpha4At

/-- Every strongly Fréchet–Urysohn space is a `StrongAlpha4Space`. -/
instance (priority := 100) StronglyFrechetUrysohnSpace.toStrongAlpha4Space
    [StronglyFrechetUrysohnSpace X] : StrongAlpha4Space X :=
  ⟨fun _ a hx ↦ (StronglyFrechetUrysohnSpace.stronglyFrechetUrysohnAt a).strongAlpha4At _ hx⟩

/-- A point satisfying both `FrechetUrysohnAt` and `StrongAlpha4At` satisfies
`StronglyFrechetUrysohnAt`. -/
theorem stronglyFrechetUrysohnAt_of_frechetUrysohnAt_strongAlpha4At {a : X}
    (hfu : FrechetUrysohnAt X a) (ha4 : StrongAlpha4At X a) : StronglyFrechetUrysohnAt X a := by
  intro A hA_anti haA
  choose x hx_mem hx_lim using fun p ↦ hfu (A p) (haA p)
  obtain ⟨l, m, hl, _, hlim⟩ := ha4 x hx_lim
  exact ⟨fun k ↦ x (l k) (m k), fun k ↦ hA_anti (hl.id_le k) (hx_mem (l k) (m k)), hlim⟩

/-- A space is `StronglyFrechetUrysohnSpace` iff it is both a `FrechetUrysohnSpace` and a
`StrongAlpha4Space`. -/
theorem stronglyFrechetUrysohnSpace_iff_frechetUrysohnSpace_and_strongAlpha4Space :
    StronglyFrechetUrysohnSpace X ↔ FrechetUrysohnSpace X ∧ StrongAlpha4Space X :=
  ⟨fun _ ↦ ⟨StronglyFrechetUrysohnSpace.toFrechetUrysohnSpace, inferInstance⟩, fun ⟨_, _⟩ ↦
    ⟨fun a ↦ stronglyFrechetUrysohnAt_of_frechetUrysohnAt_strongAlpha4At
      (FrechetUrysohnSpace.frechetUrysohnAt a) (StrongAlpha4Space.strongAlpha4At a)⟩⟩

end Implications

/-! ### Positive witnesses on `ℝ` -/

section RealWitnesses

/-- The real line $\mathbb{R}$ is strictly Fréchet–Urysohn. -/
theorem strictlyFrechetUrysohnSpace_real : StrictlyFrechetUrysohnSpace ℝ :=
  inferInstance

/-- The real line $\mathbb{R}$ is strongly Fréchet–Urysohn. -/
theorem stronglyFrechetUrysohnSpace_real : StronglyFrechetUrysohnSpace ℝ :=
  inferInstance

/-- The real line $\mathbb{R}$ is a strong $\alpha_4$-space. -/
theorem strongAlpha4Space_real : StrongAlpha4Space ℝ :=
  inferInstance

end RealWitnesses

/-! ### Sequential fan separation witness -/

section SequentialFan

/-- The sequential fan $S_\omega$ on $(\mathbb{N} \times \mathbb{N}) \oplus \mathrm{Unit}$: each
point `(p, q) : ℕ × ℕ` is isolated, while basic neighborhoods of `Sum.inr ()` have the form
`{Sum.inr ()} ∪ {Sum.inl (p, q) | f p ≤ q}` for `f : ℕ → ℕ`. -/
@[expose] def SeqFan : Type := (ℕ × ℕ) ⊕ Unit

namespace SeqFan

/-- Isolated fan point `(p, q)` in `SeqFan`. -/
def pt (p q : ℕ) : SeqFan := Sum.inl (p, q)

/-- The non-isolated apex `Sum.inr ()` of `SeqFan`. -/
def apex : SeqFan := Sum.inr ()

/-- Definitional unfolding of `SeqFan.pt`. -/
theorem pt_def (p q : ℕ) : pt p q = Sum.inl (p, q) := by rfl

/-- Definitional unfolding of `SeqFan.apex`. -/
theorem apex_def : apex = Sum.inr () := by rfl

@[simp, grind =]
theorem pt_inj {p₁ q₁ p₂ q₂ : ℕ} : pt p₁ q₁ = pt p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ :=
  Sum.inl_injective.eq_iff.trans Prod.ext_iff

@[simp]
theorem pt_ne_apex (p q : ℕ) : pt p q ≠ apex := Sum.inl_ne_inr

@[simp]
theorem apex_ne_pt (p q : ℕ) : apex ≠ pt p q := Sum.inr_ne_inl

/-- `SeqFan.pt` is injective on `ℕ × ℕ`. -/
theorem pt_injective : Injective (fun z : ℕ × ℕ ↦ pt z.1 z.2) :=
  fun _ _ h ↦ Prod.ext (pt_inj.mp h).1 (pt_inj.mp h).2

/-- Every point of `SeqFan` is either `pt p q` or `apex`. -/
theorem eq_pt_or_apex (x : SeqFan) : (∃ p q : ℕ, x = pt p q) ∨ x = apex := by
  change (∃ p q : ℕ, x = Sum.inl (p, q)) ∨ x = Sum.inr ()
  rcases x with ⟨p, q⟩ | ⟨⟩
  · exact Or.inl ⟨p, q, rfl⟩
  · exact Or.inr rfl

/-- Basic neighborhood `{Sum.inr ()} ∪ {Sum.inl (p, q) | f p ≤ q}` of `SeqFan.apex`. -/
def basicNbhd (f : ℕ → ℕ) : Set SeqFan :=
  {apex} ∪ {x : SeqFan | ∃ p q, f p ≤ q ∧ x = pt p q}

/-- Definitional unfolding of `SeqFan.basicNbhd`. -/
theorem basicNbhd_def (f : ℕ → ℕ) :
    basicNbhd f = {apex} ∪ {x : SeqFan | ∃ p q, f p ≤ q ∧ x = pt p q} := by
  rfl

@[simp]
theorem apex_mem_basicNbhd (f : ℕ → ℕ) : apex ∈ basicNbhd f :=
  Or.inl rfl

@[simp, grind =]
theorem mem_basicNbhd_pt {f : ℕ → ℕ} {p q : ℕ} : pt p q ∈ basicNbhd f ↔ f p ≤ q := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨p, q, h, rfl⟩⟩
  rcases h with hEq | ⟨p', q', hp'q', hEq⟩
  · exact False.elim (pt_ne_apex p q hEq)
  · obtain ⟨rfl, rfl⟩ := pt_inj.mp hEq
    exact hp'q'

/-- Characterization of membership in `SeqFan.basicNbhd`. -/
theorem mem_basicNbhd_iff {f : ℕ → ℕ} {x : SeqFan} :
    x ∈ basicNbhd f ↔ x = apex ∨ ∃ p q, f p ≤ q ∧ x = pt p q :=
  Iff.rfl

end SeqFan

/-- The sequential fan topology on `SeqFan`: every `SeqFan.pt p q` is isolated, and a set
containing `SeqFan.apex` is open iff it contains `SeqFan.basicNbhd f` for some `f : ℕ → ℕ`. -/
instance instTopologicalSpaceSeqFan : TopologicalSpace SeqFan where
  IsOpen U := SeqFan.apex ∈ U → ∃ f : ℕ → ℕ, ∀ p q, f p ≤ q → SeqFan.pt p q ∈ U
  isOpen_univ _ := ⟨fun _ ↦ 0, fun _ _ _ ↦ trivial⟩
  isOpen_inter U V hU hV hUV := by
    obtain ⟨f, hf⟩ := hU hUV.1
    obtain ⟨g, hg⟩ := hV hUV.2
    exact ⟨fun p ↦ max (f p) (g p), fun p q hpq ↦
      ⟨hf p q ((le_max_left _ _).trans hpq), hg p q ((le_max_right _ _).trans hpq)⟩⟩
  isOpen_sUnion S hS hmem := by
    obtain ⟨U, hUS, hU⟩ := Set.mem_sUnion.mp hmem
    obtain ⟨f, hf⟩ := hS U hUS hU
    exact ⟨f, fun p q hpq ↦ Set.mem_sUnion.mpr ⟨U, hUS, hf p q hpq⟩⟩

/-- `SeqFan` is nontrivial. -/
instance instNontrivialSeqFan : Nontrivial SeqFan :=
  ⟨⟨SeqFan.apex, SeqFan.pt 0 0, SeqFan.apex_ne_pt 0 0⟩⟩

/-- `SeqFan` is infinite. -/
instance instInfiniteSeqFan : Infinite SeqFan :=
  Infinite.of_injective (fun n ↦ SeqFan.pt n 0) fun _ _ h ↦ (SeqFan.pt_inj.mp h).1

/-- `SeqFan` is countable. -/
instance instCountableSeqFan : Countable SeqFan :=
  inferInstanceAs (Countable ((ℕ × ℕ) ⊕ Unit))

namespace SeqFan

/-- Openness characterization in `SeqFan`. -/
theorem isOpen_iff {U : Set SeqFan} :
    IsOpen U ↔ (apex ∈ U → ∃ f : ℕ → ℕ, ∀ p q, f p ≤ q → pt p q ∈ U) :=
  Iff.rfl

/-- Openness characterization in `SeqFan` in terms of `basicNbhd`. -/
theorem isOpen_iff_basicNbhd {U : Set SeqFan} :
    IsOpen U ↔ (apex ∈ U → ∃ f : ℕ → ℕ, basicNbhd f ⊆ U) := by
  rw [isOpen_iff]
  refine ⟨fun h ha ↦ ?_, fun h ha ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h ha
    refine ⟨f, fun x hx ↦ ?_⟩
    rcases mem_basicNbhd_iff.mp hx with rfl | ⟨p, q, hpq, rfl⟩
    · exact ha
    · exact hf p q hpq
  · obtain ⟨f, hf⟩ := h ha
    exact ⟨f, fun p q hpq ↦ hf (mem_basicNbhd_pt.mpr hpq)⟩

/-- Any subset of `SeqFan` not containing `apex` is open. -/
theorem isOpen_of_apex_notMem {U : Set SeqFan} (h : apex ∉ U) : IsOpen U :=
  isOpen_iff.mpr fun ha ↦ False.elim (h ha)

/-- Any subset of `SeqFan` containing `apex` is closed. -/
theorem isClosed_of_apex_mem {F : Set SeqFan} (h : apex ∈ F) : IsClosed F :=
  isOpen_compl_iff.mp (isOpen_of_apex_notMem fun hc ↦ hc h)

/-- Every isolated singleton `{SeqFan.pt p q}` is clopen in `SeqFan`. -/
theorem isClopen_singleton_pt (p q : ℕ) : IsClopen ({pt p q} : Set SeqFan) :=
  ⟨isOpen_compl_iff.mp (isOpen_iff.mpr fun _ ↦
      ⟨fun _ ↦ q + 1, fun _ _ hq hEq ↦
        Nat.not_succ_le_self q ((pt_inj.mp (mem_singleton_iff.mp hEq)).2 ▸ hq)⟩),
    isOpen_of_apex_notMem fun h ↦ apex_ne_pt p q (mem_singleton_iff.mp h)⟩

/-- Every `SeqFan.basicNbhd f` is open in `SeqFan`. -/
theorem isOpen_basicNbhd (f : ℕ → ℕ) : IsOpen (basicNbhd f) :=
  isOpen_iff_basicNbhd.mpr fun _ ↦ ⟨f, Subset.rfl⟩

/-- Every `SeqFan.basicNbhd f` is closed in `SeqFan`. -/
theorem isClosed_basicNbhd (f : ℕ → ℕ) : IsClosed (basicNbhd f) :=
  isClosed_of_apex_mem (apex_mem_basicNbhd f)

/-- Every `SeqFan.basicNbhd f` is clopen in `SeqFan`. -/
theorem isClopen_basicNbhd (f : ℕ → ℕ) : IsClopen (basicNbhd f) :=
  ⟨isClosed_basicNbhd f, isOpen_basicNbhd f⟩

/-- Neighborhood characterization at `SeqFan.apex`. -/
theorem mem_nhds_apex_iff {U : Set SeqFan} :
    U ∈ 𝓝 apex ↔ ∃ f : ℕ → ℕ, basicNbhd f ⊆ U := by
  refine ⟨fun hU ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · obtain ⟨V, hVU, hVo, haV⟩ := mem_nhds_iff.mp hU
    obtain ⟨f, hfV⟩ := isOpen_iff_basicNbhd.mp hVo haV
    exact ⟨f, hfV.trans hVU⟩
  · exact mem_nhds_iff.mpr ⟨basicNbhd f, hf, isOpen_basicNbhd f, apex_mem_basicNbhd f⟩

/-- The family `{SeqFan.basicNbhd f | f : ℕ → ℕ}` is a neighborhood basis at `SeqFan.apex`. -/
theorem hasBasis_nhds_apex :
    (𝓝 apex).HasBasis (fun _ : ℕ → ℕ ↦ True) basicNbhd :=
  Filter.hasBasis_iff.mpr fun U ↦ by simp [mem_nhds_apex_iff]

/-- Each ray `q ↦ SeqFan.pt p q` converges to `SeqFan.apex`. -/
theorem tendsto_pt_atTop_apex (p : ℕ) :
    Tendsto (fun q ↦ pt p q) atTop (𝓝 apex) := by
  intro U hU
  obtain ⟨f, hf⟩ := mem_nhds_apex_iff.mp hU
  exact mem_atTop_sets.mpr ⟨f p, fun q hq ↦ hf (mem_basicNbhd_pt.mpr hq)⟩

end SeqFan

/-- The sequential fan `SeqFan` is Hausdorff. -/
instance instT2SpaceSeqFan : T2Space SeqFan := ⟨fun x y hxy ↦ by
  rcases SeqFan.eq_pt_or_apex x with ⟨p₁, q₁, rfl⟩ | rfl <;>
    rcases SeqFan.eq_pt_or_apex y with ⟨p₂, q₂, rfl⟩ | rfl
  · exact ⟨{SeqFan.pt p₁ q₁}, {SeqFan.pt p₂ q₂},
      (SeqFan.isClopen_singleton_pt p₁ q₁).isOpen,
      (SeqFan.isClopen_singleton_pt p₂ q₂).isOpen, rfl, rfl, Set.disjoint_singleton.mpr hxy⟩
  · refine ⟨{SeqFan.pt p₁ q₁}, SeqFan.basicNbhd (fun _ ↦ q₁ + 1),
      (SeqFan.isClopen_singleton_pt p₁ q₁).isOpen, SeqFan.isOpen_basicNbhd _, rfl,
      SeqFan.apex_mem_basicNbhd _, Set.disjoint_singleton_left.mpr ?_⟩
    rw [SeqFan.mem_basicNbhd_pt]
    omega
  · refine ⟨SeqFan.basicNbhd (fun _ ↦ q₂ + 1), {SeqFan.pt p₂ q₂},
      SeqFan.isOpen_basicNbhd _, (SeqFan.isClopen_singleton_pt p₂ q₂).isOpen,
      SeqFan.apex_mem_basicNbhd _, rfl, Set.disjoint_singleton_right.mpr ?_⟩
    rw [SeqFan.mem_basicNbhd_pt]
    omega
  · exact False.elim (hxy rfl)⟩

/-- The sequential fan `SeqFan` is a Fréchet–Urysohn space. -/
instance instFrechetUrysohnSpaceSeqFan : FrechetUrysohnSpace SeqFan :=
  frechetUrysohnSpace_iff_forall_frechetUrysohnAt.mpr fun x s hx ↦ by
    rcases SeqFan.eq_pt_or_apex x with ⟨p, q, rfl⟩ | rfl
    · obtain ⟨y, hyU, hys⟩ := mem_closure_iff_nhds.mp hx {SeqFan.pt p q}
        ((SeqFan.isClopen_singleton_pt p q).isOpen.mem_nhds rfl)
      rw [mem_singleton_iff.mp hyU] at hys
      exact ⟨fun _ ↦ SeqFan.pt p q, fun _ ↦ hys, tendsto_const_nhds⟩
    · by_cases ha : SeqFan.apex ∈ s
      · exact ⟨fun _ ↦ SeqFan.apex, fun _ ↦ ha, tendsto_const_nhds⟩
      · have hex : ∃ p : ℕ, ∀ N : ℕ, ∃ q ≥ N, SeqFan.pt p q ∈ s := by
          by_contra hall
          push Not at hall
          choose f hf using hall
          obtain ⟨y, hyB, hys⟩ := mem_closure_iff_nhds.mp hx (SeqFan.basicNbhd f)
            ((SeqFan.isOpen_basicNbhd f).mem_nhds (SeqFan.apex_mem_basicNbhd f))
          rcases SeqFan.mem_basicNbhd_iff.mp hyB with rfl | ⟨p, q, hpq, rfl⟩
          · exact ha hys
          · exact hf p q hpq hys
        obtain ⟨p, hp⟩ := hex
        choose q hqn hqs using hp
        refine ⟨fun n ↦ SeqFan.pt p (q n), hqs, fun U hU ↦ ?_⟩
        obtain ⟨f, hf⟩ := SeqFan.mem_nhds_apex_iff.mp hU
        exact mem_atTop_sets.mpr ⟨f p, fun n hn ↦
          hf (SeqFan.mem_basicNbhd_pt.mpr (hn.trans (hqn n)))⟩

/-- `SeqFan` fails `StrongAlpha4At` at `SeqFan.apex`. -/
theorem SeqFan.not_strongAlpha4At_apex : ¬ StrongAlpha4At SeqFan SeqFan.apex := fun h ↦ by
  obtain ⟨l, m, hl, _, hlim⟩ := h SeqFan.pt SeqFan.tendsto_pt_atTop_apex
  let f : ℕ → ℕ := fun p ↦ (Finset.range (p + 1)).sup (fun k ↦ m k + 1)
  have hf_lt : ∀ k, m k < f (l k) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (m k))
      (Finset.le_sup (f := fun j ↦ m j + 1) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl.id_le k))))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim (SeqFan.mem_nhds_apex_iff.mpr ⟨f, Subset.rfl⟩))
  have hle : f (l K) ≤ m K := SeqFan.mem_basicNbhd_pt.mp (hK K le_rfl)
  exact Nat.not_lt.mpr hle (hf_lt K)

/-- `SeqFan` is not a strong $\alpha_4$-space. -/
theorem not_strongAlpha4Space_seqFan : ¬ StrongAlpha4Space SeqFan :=
  fun h ↦ SeqFan.not_strongAlpha4At_apex (h.strongAlpha4At SeqFan.apex)

/-- `SeqFan` is not a strongly Fréchet–Urysohn space. -/
theorem not_stronglyFrechetUrysohnSpace_seqFan : ¬ StronglyFrechetUrysohnSpace SeqFan :=
  fun _ ↦ not_strongAlpha4Space_seqFan inferInstance

/-- `SeqFan` is not a strictly Fréchet–Urysohn space. -/
theorem not_strictlyFrechetUrysohnSpace_seqFan : ¬ StrictlyFrechetUrysohnSpace SeqFan :=
  fun _ ↦ not_stronglyFrechetUrysohnSpace_seqFan inferInstance

/-- `SeqFan` is not first-countable. -/
theorem not_firstCountableTopology_seqFan : ¬ FirstCountableTopology SeqFan :=
  fun _ ↦ not_strictlyFrechetUrysohnSpace_seqFan inferInstance

/-- Combined separation witness: `SeqFan` is Hausdorff and Fréchet–Urysohn (hence sequential),
yet fails `StrongAlpha4Space`, `StronglyFrechetUrysohnSpace`, and `StrictlyFrechetUrysohnSpace`. -/
theorem exists_t2Space_frechetUrysohnSpace_not_strongAlpha4Space :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ FrechetUrysohnSpace X ∧ SequentialSpace X ∧
        ¬ StrongAlpha4Space X ∧ ¬ StronglyFrechetUrysohnSpace X ∧ ¬ StrictlyFrechetUrysohnSpace X :=
  ⟨SeqFan, inferInstance, inferInstance, inferInstance, inferInstance,
    not_strongAlpha4Space_seqFan, not_stronglyFrechetUrysohnSpace_seqFan,
    not_strictlyFrechetUrysohnSpace_seqFan⟩

end SequentialFan

end TopologicalSpace

end PaperLib
