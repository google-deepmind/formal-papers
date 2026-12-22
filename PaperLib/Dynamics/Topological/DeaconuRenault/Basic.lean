module

public import PaperLib.Topology.CompactOpen.JacksonSubbasis
public import Mathlib.Topology.IsLocalHomeomorph

import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Topology.IsLocalHomeomorph.CompactLifting
import TauCeti.Topology.IsLocalHomeomorph.Lifting
import TauCeti.Topology.IsLocalHomeomorph.PuncturedNhds

/-!
# Deaconu–Renault Systems: Iterated Domains, Conjugacy, Factor Maps, and Restrictions

This module develops the foundational topological-dynamical theory of Deaconu–Renault systems
(local homeomorphisms on open subsets of a topological space): the structure
`PaperLib.Dynamics.DeaconuRenaultMap` with its open image `im`, global constructors, and congruence
laws; iterated domains `iterDom` and partial preimages `iterPreimage` (openness, local
homeomorphism on iterates, closedness persistence, additivity, and Boolean/lattice identities);
topological conjugacy `PaperLib.Dynamics.IsConjugacy` with a three-way `List.TFAE`
characterization and iterate equivariance; compact-covering factor maps
`PaperLib.Dynamics.IsFactorMap` with domain/iterate equivariance and conjugacy criteria; open
invariant subsets `IsInvariant` and induced restrictions `restrict`; and concrete non-degenerate
positive and negative witnesses on `[0, 1)` and `ℝ`.

## Main declarations

* `PaperLib.Dynamics.DeaconuRenaultMap`, `PaperLib.Dynamics.DeaconuRenaultMap.im`,
  `PaperLib.Dynamics.DeaconuRenaultMap.isOpen_im`,
  `PaperLib.Dynamics.DeaconuRenaultMap.ofIsLocalHomeomorph`,
  `PaperLib.Dynamics.DeaconuRenaultMap.ofHomeomorph`: partial local homeomorphisms and
  constructors.
* `PaperLib.Dynamics.DeaconuRenaultMap.iterDom`,
  `PaperLib.Dynamics.DeaconuRenaultMap.iterPreimage`,
  `PaperLib.Dynamics.DeaconuRenaultMap.iterDom_antitone`,
  `PaperLib.Dynamics.DeaconuRenaultMap.iterDom_add`,
  `PaperLib.Dynamics.DeaconuRenaultMap.isOpen_iterDom`,
  `PaperLib.Dynamics.DeaconuRenaultMap.isLocalHomeomorphOn_iter`,
  `PaperLib.Dynamics.DeaconuRenaultMap.isOpen_iter_image`,
  `PaperLib.Dynamics.DeaconuRenaultMap.iterPreimage_add`,
  `PaperLib.Dynamics.DeaconuRenaultMap.isOpen_iterPreimage`,
  `PaperLib.Dynamics.DeaconuRenaultMap.isClosed_iterPreimage_of_isClosed_dom`,
  `PaperLib.Dynamics.DeaconuRenaultMap.isClosed_iterDom_of_isClosed_dom`: iterated domain and
  partial preimage API.
* `PaperLib.Dynamics.IsConjugacy`, `PaperLib.Dynamics.isConjugacy_tfae`,
  `PaperLib.Dynamics.isConjugacy_iff_image_dom_eq`,
  `PaperLib.Dynamics.isConjugacy_iff_preimage_singleton`,
  `PaperLib.Dynamics.IsConjugacy.image_iterDom`, `PaperLib.Dynamics.IsConjugacy.eqOn_iter`,
  `PaperLib.Dynamics.IsConjugacy.image_iterPreimage`: conjugacy characterizations and iterate
  equivariance.
* `PaperLib.Dynamics.IsFactorMap`, `PaperLib.Dynamics.IsFactorMap.id`,
  `PaperLib.Dynamics.IsFactorMap.comp`, `PaperLib.Dynamics.IsConjugacy.isFactorMap`,
  `PaperLib.Dynamics.IsFactorMap.image_dom_eq`, `PaperLib.Dynamics.IsFactorMap.preimage_dom_eq`,
  `PaperLib.Dynamics.IsFactorMap.isConjugacy_of_homeomorph`,
  `PaperLib.Dynamics.IsFactorMap.isConjugacy_of_injective_continuous_inv`,
  `PaperLib.Dynamics.IsFactorMap.preimage_iterDom_eq`,
  `PaperLib.Dynamics.IsFactorMap.image_iterDom_eq`, `PaperLib.Dynamics.IsFactorMap.apply_iter`:
  factor-map calculus and iterate equivariance.
* `PaperLib.Dynamics.DeaconuRenaultMap.IsInvariant`,
  `PaperLib.Dynamics.DeaconuRenaultMap.restrict`,
  `PaperLib.Dynamics.DeaconuRenaultMap.restrict_iterDom`,
  `PaperLib.Dynamics.DeaconuRenaultMap.restrict_iter_coe`: restriction to open invariant subsets.
* `PaperLib.Dynamics.halfDoublingMap`, `PaperLib.Dynamics.halfDoublingMap_iterDom`,
  `PaperLib.Dynamics.halfDoublingMap_iter_val`, `PaperLib.Dynamics.realDoublingMap`,
  `PaperLib.Dynamics.isConjugacy_realDoublingMap_neg`,
  `PaperLib.Dynamics.not_isFactorMap_discreteToReal`: concrete positive and negative witnesses.

## References

* V. Deaconu, *Groupoids Associated with Endomorphisms*, Trans. Amer. Math. Soc. **347** (1995),
  1779–1786, DOI: `10.1090/s0002-9947-1995-1233967-5`.
* R. Exel and J. Renault, *Semigroups of local homeomorphisms and interaction groups*,
  Ergodic Theory Dynam. Systems **27** (2007), 1737–1771, DOI: `10.1017/s0143385707000193`.
* J. Renault, *A Groupoid Approach to C*-Algebras*, Lecture Notes in Mathematics, vol. 793,
  Springer, 1980, DOI: `10.1007/bfb0091072`.
* Daniel Gonçalves, Danilo Royer, Felipe Augusto Tasca, *Entropy of local homeomorphisms with
  applications to infinite alphabet shift spaces*, arXiv:2301.09238 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace Topology

namespace PaperLib.Dynamics

/-! ### 1. Deaconu–Renault Systems, Iterated Domains, and Partial Preimages -/

/-- A *Deaconu–Renault system* on a topological space `X`: a local homeomorphism `toFun : X → X`
defined on an open domain `dom ⊆ X`. -/
@[ext]
structure DeaconuRenaultMap (X : Type*) [TopologicalSpace X] where
  /-- The open domain of definition of the local homeomorphism. -/
  dom : Set X
  /-- The underlying self-map of `X`, regarded on `dom`. -/
  toFun : X → X
  /-- The domain `dom` is open in `X`. -/
  isOpen_dom : IsOpen dom
  /-- The map `toFun` is a local homeomorphism at every point of `dom`. -/
  isLocalHomeomorphOn : IsLocalHomeomorphOn toFun dom

namespace DeaconuRenaultMap

section Basic

variable {X : Type*} [TopologicalSpace X] (S : DeaconuRenaultMap X)

/-- The image `S.toFun '' S.dom` of a Deaconu–Renault system. -/
@[expose] def im : Set X := S.toFun '' S.dom

theorem im_def : S.im = S.toFun '' S.dom := rfl

@[simp, grind =]
theorem mem_im {y : X} : y ∈ S.im ↔ ∃ x ∈ S.dom, S.toFun x = y := Iff.rfl

/-- The image of a Deaconu–Renault system is open. -/
theorem isOpen_im : IsOpen S.im := S.isLocalHomeomorphOn.isOpen_image S.isOpen_dom

/-- The `n`-th iterated domain `S.iterDom n` on which the `n`-fold iterate `S.toFun^[n]` is
defined: `iterDom 0 = univ` and `iterDom (n + 1) = dom ∩ toFun ⁻¹' iterDom n`. -/
@[expose] def iterDom (S : DeaconuRenaultMap X) : ℕ → Set X
  | 0 => Set.univ
  | n + 1 => S.dom ∩ S.toFun ⁻¹' iterDom S n

theorem iterDom_def :
    S.iterDom = fun n ↦ Nat.rec Set.univ (fun _ ih ↦ S.dom ∩ S.toFun ⁻¹' ih) n := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => change S.dom ∩ S.toFun ⁻¹' S.iterDom n = _; rw [ih]

@[simp, grind =]
theorem iterDom_zero : S.iterDom 0 = Set.univ := rfl

@[simp, grind =]
theorem iterDom_succ (n : ℕ) : S.iterDom (n + 1) = S.dom ∩ S.toFun ⁻¹' S.iterDom n := rfl

@[grind =]
theorem iterDom_one : S.iterDom 1 = S.dom := by simp [iterDom_succ, iterDom_zero]

@[grind =]
theorem mem_iterDom_succ {n : ℕ} {x : X} :
    x ∈ S.iterDom (n + 1) ↔ x ∈ S.dom ∧ S.toFun x ∈ S.iterDom n := Iff.rfl

/-- Iterated domains form an antitone chain `S.iterDom (n + 1) ⊆ S.iterDom n`. -/
theorem iterDom_antitone : Antitone S.iterDom := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero => exact subset_univ _
  | succ n ih => exact inter_subset_inter_right S.dom (preimage_mono ih)

theorem iterDom_mono_le {m n : ℕ} (h : m ≤ n) : S.iterDom n ⊆ S.iterDom m :=
  S.iterDom_antitone h

/-- Additivity of iterated domains: `iterDom (m + n) = iterDom n ∩ (toFun^[n]) ⁻¹' iterDom m`. -/
theorem iterDom_add (m n : ℕ) :
    S.iterDom (m + n) = S.iterDom n ∩ (S.toFun^[n]) ⁻¹' S.iterDom m := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    simp only [Nat.add_succ, mem_iterDom_succ, mem_inter_iff, mem_preimage, iterate_succ_apply]
    rw [ih]
    simp only [mem_inter_iff, mem_preimage]
    tauto

/-- Every iterated domain `S.iterDom n` is open in `X`. -/
theorem isOpen_iterDom (n : ℕ) : IsOpen (S.iterDom n) := by
  induction n with
  | zero => exact isOpen_univ
  | succ n ih => exact S.isLocalHomeomorphOn.continuousOn.isOpen_inter_preimage S.isOpen_dom ih

/-- The `n`-th iterate `S.toFun^[n]` maps `S.iterDom (m + n)` into `S.iterDom m`. -/
theorem mapsTo_iter_iterDom (m n : ℕ) :
    Set.MapsTo (S.toFun^[n]) (S.iterDom (m + n)) (S.iterDom m) :=
  fun _ hx ↦ ((S.iterDom_add m n) ▸ hx).2

/-- The `n`-th iterate `S.toFun^[n]` is a local homeomorphism on `S.iterDom n`. -/
theorem isLocalHomeomorphOn_iter (n : ℕ) :
    IsLocalHomeomorphOn (S.toFun^[n]) (S.iterDom n) := by
  induction n with
  | zero => simpa using (Homeomorph.refl X).isLocalHomeomorph.isLocalHomeomorphOn
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp (S.isLocalHomeomorphOn.mono inter_subset_left) fun _ hx ↦ hx.2

/-- The `n`-th iterate `S.toFun^[n]` is continuous on `S.iterDom n`. -/
theorem continuousOn_iter (n : ℕ) : ContinuousOn (S.toFun^[n]) (S.iterDom n) :=
  (S.isLocalHomeomorphOn_iter n).continuousOn

/-- The image `(S.toFun^[n]) '' S.iterDom n` of the `n`-th iterated domain is open. -/
theorem isOpen_iter_image (n : ℕ) : IsOpen ((S.toFun^[n]) '' S.iterDom n) :=
  (S.isLocalHomeomorphOn_iter n).isOpen_image (S.isOpen_iterDom n)

/-- Partial preimage of a set `A ⊆ X` under the `n`-th iterate:
`S.iterPreimage n A = S.iterDom n ∩ (S.toFun^[n]) ⁻¹' A`. -/
@[expose] def iterPreimage (n : ℕ) (A : Set X) : Set X := S.iterDom n ∩ (S.toFun^[n]) ⁻¹' A

theorem iterPreimage_def (n : ℕ) (A : Set X) :
    S.iterPreimage n A = S.iterDom n ∩ (S.toFun^[n]) ⁻¹' A := rfl

@[simp, grind =]
theorem mem_iterPreimage {n : ℕ} {A : Set X} {x : X} :
    x ∈ S.iterPreimage n A ↔ x ∈ S.iterDom n ∧ S.toFun^[n] x ∈ A := Iff.rfl

@[simp, grind =]
theorem iterPreimage_zero (A : Set X) : S.iterPreimage 0 A = A := by ext x; simp

theorem iterPreimage_one (A : Set X) : S.iterPreimage 1 A = S.dom ∩ S.toFun ⁻¹' A := by ext x; simp

theorem iterPreimage_succ (n : ℕ) (A : Set X) :
    S.iterPreimage (n + 1) A = S.dom ∩ S.toFun ⁻¹' S.iterPreimage n A := by
  ext x; simp [iterate_succ_apply, and_assoc]

/-- Functoriality of partial preimages under addition of iterate exponents. -/
theorem iterPreimage_add (m n : ℕ) (A : Set X) :
    S.iterPreimage (m + n) A = S.iterPreimage n (S.iterPreimage m A) := by
  ext x
  simp only [mem_iterPreimage, S.iterDom_add m n, mem_inter_iff, mem_preimage,
    Function.iterate_add_apply]
  tauto

/-- Commutative form of partial-preimage composition. -/
theorem iterPreimage_add_comm (m n : ℕ) (A : Set X) :
    S.iterPreimage (m + n) A = S.iterPreimage m (S.iterPreimage n A) := by
  rw [Nat.add_comm, S.iterPreimage_add n m A]

@[simp, grind =]
theorem iterPreimage_univ (n : ℕ) : S.iterPreimage n Set.univ = S.iterDom n := by ext x; simp

@[simp, grind =]
theorem iterPreimage_empty (n : ℕ) : S.iterPreimage n ∅ = ∅ := by ext x; simp

theorem iterPreimage_mono (n : ℕ) {A B : Set X} (h : A ⊆ B) :
    S.iterPreimage n A ⊆ S.iterPreimage n B :=
  fun _ hx ↦ ⟨hx.1, h hx.2⟩

theorem iterPreimage_subset_iterDom (n : ℕ) (A : Set X) :
    S.iterPreimage n A ⊆ S.iterDom n :=
  inter_subset_left

theorem iterPreimage_inter (n : ℕ) (A B : Set X) :
    S.iterPreimage n (A ∩ B) = S.iterPreimage n A ∩ S.iterPreimage n B := by
  ext x; simp only [mem_iterPreimage, mem_inter_iff]; tauto

theorem iterPreimage_union (n : ℕ) (A B : Set X) :
    S.iterPreimage n (A ∪ B) = S.iterPreimage n A ∪ S.iterPreimage n B := by
  ext x; simp only [mem_iterPreimage, mem_union]; tauto

theorem iterPreimage_iInter {ι : Type*} [Nonempty ι] (n : ℕ) (A : ι → Set X) :
    S.iterPreimage n (⋂ i, A i) = ⋂ i, S.iterPreimage n (A i) := by
  ext x
  simp only [mem_iterPreimage, mem_iInter]
  exact ⟨fun hx i ↦ ⟨hx.1, hx.2 i⟩, fun hx ↦ ⟨(hx (Classical.arbitrary ι)).1, fun i ↦ (hx i).2⟩⟩

theorem iterPreimage_iUnion {ι : Type*} (n : ℕ) (A : ι → Set X) :
    S.iterPreimage n (⋃ i, A i) = ⋃ i, S.iterPreimage n (A i) := by
  ext x; simp only [mem_iterPreimage, mem_iUnion]
  exact ⟨fun ⟨hx, i, hi⟩ ↦ ⟨i, hx, hi⟩, fun ⟨i, hx, hi⟩ ↦ ⟨hx, i, hi⟩⟩

theorem iterPreimage_sUnion (n : ℕ) (𝒜 : Set (Set X)) :
    S.iterPreimage n (⋃₀ 𝒜) = ⋃ A ∈ 𝒜, S.iterPreimage n A := by
  ext x; simp only [mem_iterPreimage, mem_sUnion, mem_iUnion₂]
  exact ⟨fun ⟨hx, A, hA, hxA⟩ ↦ ⟨A, hA, hx, hxA⟩, fun ⟨A, hA, hx, hxA⟩ ↦ ⟨hx, A, hA, hxA⟩⟩

/-- Partial preimages of open sets are open. -/
theorem isOpen_iterPreimage {n : ℕ} {A : Set X} (hA : IsOpen A) :
    IsOpen (S.iterPreimage n A) :=
  (S.continuousOn_iter n).isOpen_inter_preimage (S.isOpen_iterDom n) hA

/-- If `S.dom` is closed (hence clopen), then every iterated domain `S.iterDom n` is closed. -/
theorem isClosed_iterDom_of_isClosed_dom (hdom : IsClosed S.dom) (n : ℕ) :
    IsClosed (S.iterDom n) := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih => exact S.isLocalHomeomorphOn.continuousOn.preimage_isClosed_of_isClosed hdom ih

/-- If `S.dom` is closed, then partial preimages of closed sets are closed. -/
theorem isClosed_iterPreimage_of_isClosed_dom {n : ℕ} {A : Set X}
    (hdom : IsClosed S.dom) (hA : IsClosed A) :
    IsClosed (S.iterPreimage n A) :=
  (S.continuousOn_iter n).preimage_isClosed_of_isClosed
    (S.isClosed_iterDom_of_isClosed_dom hdom n) hA

end Basic

section Congruence

variable {X : Type*} [TopologicalSpace X] {S₁ S₂ : DeaconuRenaultMap X}

/-- Two Deaconu–Renault systems with the same domain and agreeing on it have identical iterated
domains. -/
theorem iterDom_congr (hdom : S₁.dom = S₂.dom) (heq : Set.EqOn S₁.toFun S₂.toFun S₁.dom) (n : ℕ) :
    S₁.iterDom n = S₂.iterDom n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    simp only [mem_iterDom_succ, ih]
    constructor
    · rintro ⟨hx, hfx⟩
      exact ⟨hdom ▸ hx, heq hx ▸ hfx⟩
    · rintro ⟨hx, hfx⟩
      have hx₁ : x ∈ S₁.dom := hdom.symm ▸ hx
      exact ⟨hx₁, (heq hx₁).symm ▸ hfx⟩

/-- Two Deaconu–Renault systems agreeing on `S₁.dom` have identical `n`-th iterates on
`S₁.iterDom n`. -/
theorem eqOn_iter_congr (heq : Set.EqOn S₁.toFun S₂.toFun S₁.dom) (n : ℕ) :
    Set.EqOn (S₁.toFun^[n]) (S₂.toFun^[n]) (S₁.iterDom n) := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply]
    rw [heq hx.1]
    exact ih (heq hx.1 ▸ hx.2)

/-- Two Deaconu–Renault systems with the same domain and agreeing on it have identical partial
preimages. -/
theorem iterPreimage_congr (hdom : S₁.dom = S₂.dom) (heq : Set.EqOn S₁.toFun S₂.toFun S₁.dom)
    (n : ℕ) (A : Set X) :
    S₁.iterPreimage n A = S₂.iterPreimage n A := by
  ext x
  simp only [mem_iterPreimage]
  constructor
  · rintro ⟨hx, hfx⟩
    exact ⟨iterDom_congr hdom heq n ▸ hx, eqOn_iter_congr heq n hx ▸ hfx⟩
  · rintro ⟨hx, hfx⟩
    have hx₁ : x ∈ S₁.iterDom n := (iterDom_congr hdom heq n).symm ▸ hx
    exact ⟨hx₁, (eqOn_iter_congr heq n hx₁).symm ▸ hfx⟩

end Congruence

section Constructors

variable {X : Type*} [TopologicalSpace X]

/-- Construct a Deaconu–Renault system with full domain `Set.univ` from a global local
homeomorphism `f : X → X`. -/
@[expose] def ofIsLocalHomeomorph {f : X → X} (hf : IsLocalHomeomorph f) :
    DeaconuRenaultMap X where
  dom := Set.univ
  toFun := f
  isOpen_dom := isOpen_univ
  isLocalHomeomorphOn := hf.isLocalHomeomorphOn

theorem ofIsLocalHomeomorph_def {f : X → X} (hf : IsLocalHomeomorph f) :
    ofIsLocalHomeomorph hf = ⟨Set.univ, f, isOpen_univ, hf.isLocalHomeomorphOn⟩ := rfl

@[simp, grind =]
theorem ofIsLocalHomeomorph_dom {f : X → X} (hf : IsLocalHomeomorph f) :
    (ofIsLocalHomeomorph hf).dom = Set.univ := rfl

@[simp, grind =]
theorem ofIsLocalHomeomorph_toFun {f : X → X} (hf : IsLocalHomeomorph f) :
    (ofIsLocalHomeomorph hf).toFun = f := rfl

@[simp, grind =]
theorem ofIsLocalHomeomorph_iterDom {f : X → X} (hf : IsLocalHomeomorph f) (n : ℕ) :
    (ofIsLocalHomeomorph hf).iterDom n = Set.univ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterDom_succ, ih]

/-- Construct a Deaconu–Renault system with full domain `Set.univ` from a self-homeomorphism
`e : X ≃ₜ X`. -/
@[expose] def ofHomeomorph (e : X ≃ₜ X) : DeaconuRenaultMap X :=
  ofIsLocalHomeomorph e.isLocalHomeomorph

theorem ofHomeomorph_def (e : X ≃ₜ X) :
    ofHomeomorph e = ofIsLocalHomeomorph e.isLocalHomeomorph := rfl

@[simp, grind =]
theorem ofHomeomorph_dom (e : X ≃ₜ X) : (ofHomeomorph e).dom = Set.univ := rfl

@[simp, grind =]
theorem ofHomeomorph_toFun (e : X ≃ₜ X) : (ofHomeomorph e).toFun = e := rfl

@[simp, grind =]
theorem ofHomeomorph_iterDom (e : X ≃ₜ X) (n : ℕ) :
    (ofHomeomorph e).iterDom n = Set.univ := ofIsLocalHomeomorph_iterDom e.isLocalHomeomorph n

end Constructors

end DeaconuRenaultMap

/-! ### 2. Topological Conjugacy -/

section Conjugacy

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A homeomorphism `φ : X ≃ₜ Y` is a *conjugacy* between Deaconu–Renault systems `S` on `X`
and `T` on `Y` if both `φ` and `φ.symm` preserve domains and intertwine the dynamics on their
respective domains. -/
@[expose] def IsConjugacy (S : DeaconuRenaultMap X) (T : DeaconuRenaultMap Y) (φ : X ≃ₜ Y) : Prop :=
  (∀ x ∈ S.dom, φ x ∈ T.dom ∧ T.toFun (φ x) = φ (S.toFun x)) ∧
    (∀ y ∈ T.dom, φ.symm y ∈ S.dom ∧ S.toFun (φ.symm y) = φ.symm (T.toFun y))

theorem isConjugacy_def (S : DeaconuRenaultMap X) (T : DeaconuRenaultMap Y) (φ : X ≃ₜ Y) :
    IsConjugacy S T φ =
      ((∀ x ∈ S.dom, φ x ∈ T.dom ∧ T.toFun (φ x) = φ (S.toFun x)) ∧
        (∀ y ∈ T.dom, φ.symm y ∈ S.dom ∧ S.toFun (φ.symm y) = φ.symm (T.toFun y))) :=
  rfl

@[grind =]
theorem isConjugacy_iff {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y} :
    IsConjugacy S T φ ↔
      (∀ x ∈ S.dom, φ x ∈ T.dom ∧ T.toFun (φ x) = φ (S.toFun x)) ∧
        (∀ y ∈ T.dom, φ.symm y ∈ S.dom ∧ S.toFun (φ.symm y) = φ.symm (T.toFun y)) :=
  Iff.rfl

/-- The identity homeomorphism is a conjugacy of any Deaconu–Renault system with itself. -/
theorem IsConjugacy.refl (S : DeaconuRenaultMap X) : IsConjugacy S S (Homeomorph.refl X) :=
  ⟨fun _ hx ↦ ⟨hx, rfl⟩, fun _ hy ↦ ⟨hy, rfl⟩⟩

/-- The inverse of a conjugacy is a conjugacy in the reverse direction. -/
theorem IsConjugacy.symm {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y}
    (h : IsConjugacy S T φ) : IsConjugacy T S φ.symm :=
  ⟨h.2, h.1⟩

/-- The composition of two conjugacies is a conjugacy. -/
theorem IsConjugacy.trans {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y}
    {U : DeaconuRenaultMap Z} {φ : X ≃ₜ Y} {ψ : Y ≃ₜ Z}
    (hφ : IsConjugacy S T φ) (hψ : IsConjugacy T U ψ) :
    IsConjugacy S U (φ.trans ψ) := by
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨hφx, hφeq⟩ := hφ.1 x hx
    obtain ⟨hψy, hψeq⟩ := hψ.1 (φ x) hφx
    exact ⟨hψy, by simp only [Homeomorph.trans_apply, hψeq, hφeq]⟩
  · obtain ⟨hψz, hψeq⟩ := hψ.2 z hz
    obtain ⟨hφy, hφeq⟩ := hφ.2 (ψ.symm z) hψz
    exact ⟨hφy, by simp only [Homeomorph.symm_trans_apply, hφeq, hψeq]⟩

private lemma isConjugacy_image_iterPreimage_one {S : DeaconuRenaultMap X}
    {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y} (h : IsConjugacy S T φ) (x : X) :
    φ '' S.iterPreimage 1 {x} = T.iterPreimage 1 {φ x} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    simp only [DeaconuRenaultMap.mem_iterPreimage, DeaconuRenaultMap.iterDom_one,
      Function.iterate_one, mem_singleton_iff] at hz ⊢
    exact ⟨(h.1 z hz.1).1, by rw [(h.1 z hz.1).2, hz.2]⟩
  · intro y hy
    simp only [DeaconuRenaultMap.mem_iterPreimage, DeaconuRenaultMap.iterDom_one,
      Function.iterate_one, mem_singleton_iff] at hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    simp only [DeaconuRenaultMap.mem_iterPreimage, DeaconuRenaultMap.iterDom_one,
      Function.iterate_one, mem_singleton_iff]
    exact ⟨(h.2 y hy.1).1, by rw [(h.2 y hy.1).2, hy.2, φ.symm_apply_apply]⟩

private lemma isConjugacy_fwd_of_image_iterPreimage_one {S : DeaconuRenaultMap X}
    {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y}
    (h : ∀ x : X, φ '' S.iterPreimage 1 {x} = T.iterPreimage 1 {φ x}) :
    ∀ x ∈ S.dom, φ x ∈ T.dom ∧ T.toFun (φ x) = φ (S.toFun x) := by
  intro x hx
  have hmem : φ x ∈ T.iterPreimage 1 {φ (S.toFun x)} := by
    rw [← h (S.toFun x)]
    exact ⟨x, by simp [hx], rfl⟩
  simpa using hmem

/-- Three-way characterization of topological conjugacy for Deaconu–Renault systems:
1. `IsConjugacy S T φ`;
2. `φ '' S.dom = T.dom` and `Set.EqOn (φ ∘ S.toFun) (T.toFun ∘ φ) S.dom`;
3. `φ` and `φ.symm` preserve singleton partial preimages `iterPreimage 1 {·}`. -/
theorem isConjugacy_tfae (S : DeaconuRenaultMap X) (T : DeaconuRenaultMap Y) (φ : X ≃ₜ Y) :
    List.TFAE
      [IsConjugacy S T φ,
        φ '' S.dom = T.dom ∧ Set.EqOn (φ ∘ S.toFun) (T.toFun ∘ φ) S.dom,
        (∀ x : X, φ '' S.iterPreimage 1 {x} = T.iterPreimage 1 {φ x}) ∧
          (∀ y : Y, φ.symm '' T.iterPreimage 1 {y} = S.iterPreimage 1 {φ.symm y})] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact (h.1 x hx).1)
        (fun y hy ↦ ⟨φ.symm y, (h.2 y hy).1, φ.apply_symm_apply y⟩),
      fun x hx ↦ (h.1 x hx).2.symm⟩
  tfae_have 2 → 1 := fun ⟨hdom, heq⟩ ↦ by
    refine ⟨fun x hx ↦ ⟨hdom ▸ ⟨x, hx, rfl⟩, (heq hx).symm⟩, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ : y ∈ φ '' S.dom := hdom.symm ▸ hy
    have hfx : φ (S.toFun x) = T.toFun (φ x) := heq hx
    exact ⟨by simpa using hx, by rw [φ.symm_apply_apply, ← hfx, φ.symm_apply_apply]⟩
  tfae_have 1 → 3 := fun h ↦
    ⟨isConjugacy_image_iterPreimage_one h, isConjugacy_image_iterPreimage_one h.symm⟩
  tfae_have 3 → 1 := fun ⟨hfwd, hrev⟩ ↦
    ⟨isConjugacy_fwd_of_image_iterPreimage_one hfwd,
      isConjugacy_fwd_of_image_iterPreimage_one hrev⟩
  tfae_finish

/-- Characterization of conjugacy via domain image equality and forward equivariance. -/
theorem isConjugacy_iff_image_dom_eq {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y}
    {φ : X ≃ₜ Y} :
    IsConjugacy S T φ ↔ φ '' S.dom = T.dom ∧ Set.EqOn (φ ∘ S.toFun) (T.toFun ∘ φ) S.dom :=
  (isConjugacy_tfae S T φ).out 1 2

/-- Characterization of conjugacy via equivariance on singleton partial preimages. -/
theorem isConjugacy_iff_preimage_singleton {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y}
    {φ : X ≃ₜ Y} :
    IsConjugacy S T φ ↔
      (∀ x : X, φ '' S.iterPreimage 1 {x} = T.iterPreimage 1 {φ x}) ∧
        (∀ y : Y, φ.symm '' T.iterPreimage 1 {y} = S.iterPreimage 1 {φ.symm y}) :=
  (isConjugacy_tfae S T φ).out 1 3

namespace IsConjugacy

variable {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y}

/-- A conjugacy maps every iterated domain `S.iterDom n` onto `T.iterDom n`. -/
theorem image_iterDom (h : IsConjugacy S T φ) (n : ℕ) : φ '' S.iterDom n = T.iterDom n := by
  induction n with
  | zero => simp [DeaconuRenaultMap.iterDom_zero, Set.image_univ, φ.range_coe]
  | succ n ih =>
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [DeaconuRenaultMap.mem_iterDom_succ] at hx ⊢
      exact ⟨(h.1 x hx.1).1, by rw [(h.1 x hx.1).2, ← ih]; exact ⟨S.toFun x, hx.2, rfl⟩⟩
    · intro hy
      rw [DeaconuRenaultMap.mem_iterDom_succ] at hy
      obtain ⟨z, hz, hφz⟩ : T.toFun y ∈ φ '' S.iterDom n := ih.symm ▸ hy.2
      refine ⟨φ.symm y, ⟨(h.2 y hy.1).1, ?_⟩, φ.apply_symm_apply y⟩
      rw [mem_preimage, (h.2 y hy.1).2]
      simpa [← hφz] using hz

/-- The preimage of `T.iterDom n` under a conjugacy `φ` equals `S.iterDom n`. -/
theorem preimage_iterDom (h : IsConjugacy S T φ) (n : ℕ) : φ ⁻¹' T.iterDom n = S.iterDom n := by
  rw [← h.image_iterDom n, preimage_image_eq _ φ.injective]

/-- Membership in iterated domains is preserved and reflected by a conjugacy. -/
theorem mem_iterDom_iff (h : IsConjugacy S T φ) (n : ℕ) {x : X} :
    φ x ∈ T.iterDom n ↔ x ∈ S.iterDom n := by
  rw [← mem_preimage, h.preimage_iterDom n]

/-- A conjugacy intertwines `S.toFun^[n]` and `T.toFun^[n]` on `S.iterDom n`. -/
theorem eqOn_iter (h : IsConjugacy S T φ) (n : ℕ) :
    Set.EqOn (T.toFun^[n] ∘ φ) (φ ∘ S.toFun^[n]) (S.iterDom n) := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    rw [DeaconuRenaultMap.mem_iterDom_succ] at hx
    simp only [Function.comp_apply, Function.iterate_succ_apply, (h.1 x hx.1).2]
    exact ih hx.2

/-- The inverse of a conjugacy intertwines `S.toFun^[n]` and `T.toFun^[n]` on `T.iterDom n`. -/
theorem eqOn_symm_iter (h : IsConjugacy S T φ) (n : ℕ) :
    Set.EqOn (S.toFun^[n] ∘ φ.symm) (φ.symm ∘ T.toFun^[n]) (T.iterDom n) :=
  h.symm.eqOn_iter n

/-- A conjugacy maps partial preimages `S.iterPreimage n A` onto `T.iterPreimage n (φ '' A)`. -/
theorem image_iterPreimage (h : IsConjugacy S T φ) (n : ℕ) (A : Set X) :
    φ '' S.iterPreimage n A = T.iterPreimage n (φ '' A) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [DeaconuRenaultMap.mem_iterPreimage] at hx ⊢
    refine ⟨(h.mem_iterDom_iff n).mpr hx.1, ?_⟩
    rw [show T.toFun^[n] (φ x) = φ (S.toFun^[n] x) from h.eqOn_iter n hx.1]
    exact ⟨S.toFun^[n] x, hx.2, rfl⟩
  · intro hy
    rw [DeaconuRenaultMap.mem_iterPreimage] at hy
    obtain ⟨z, hzA, hφz⟩ := hy.2
    refine ⟨φ.symm y, ⟨(h.mem_iterDom_iff n).mp (by simpa using hy.1), ?_⟩, φ.apply_symm_apply y⟩
    have heq : S.toFun^[n] (φ.symm y) = φ.symm (T.toFun^[n] y) := h.eqOn_symm_iter n hy.1
    simpa [heq, ← hφz] using hzA

end IsConjugacy

end Conjugacy

/-! ### 3. Factor Maps -/

section FactorMaps

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `φ : X → Y` is a *factor map* from a Deaconu–Renault system `S` on `X` to `T` on `Y`
if `φ` is continuous, compact-covering, surjective, intertwines the dynamics on `S.dom`, and
satisfies `φ '' S.dom ⊆ T.dom` and `φ ⁻¹' T.dom ⊆ S.dom`. -/
@[expose] def IsFactorMap (S : DeaconuRenaultMap X) (T : DeaconuRenaultMap Y) (φ : X → Y) : Prop :=
  Continuous φ ∧ PaperLib.Topology.IsCompactCoveringMap φ ∧ Function.Surjective φ ∧
    φ '' S.dom ⊆ T.dom ∧ (∀ x ∈ S.dom, T.toFun (φ x) = φ (S.toFun x)) ∧
      φ ⁻¹' T.dom ⊆ S.dom

theorem isFactorMap_def (S : DeaconuRenaultMap X) (T : DeaconuRenaultMap Y) (φ : X → Y) :
    IsFactorMap S T φ =
      (Continuous φ ∧ PaperLib.Topology.IsCompactCoveringMap φ ∧ Function.Surjective φ ∧
        φ '' S.dom ⊆ T.dom ∧ (∀ x ∈ S.dom, T.toFun (φ x) = φ (S.toFun x)) ∧
          φ ⁻¹' T.dom ⊆ S.dom) :=
  rfl

@[grind =]
theorem isFactorMap_iff {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y} :
    IsFactorMap S T φ ↔
      Continuous φ ∧ PaperLib.Topology.IsCompactCoveringMap φ ∧ Function.Surjective φ ∧
        φ '' S.dom ⊆ T.dom ∧ (∀ x ∈ S.dom, T.toFun (φ x) = φ (S.toFun x)) ∧
          φ ⁻¹' T.dom ⊆ S.dom :=
  Iff.rfl

namespace IsFactorMap

/-- Construct a factor map from continuity, the compact-covering property (which implies
surjectivity), domain compatibility, and equivariance. -/
theorem mk_of_compactCovering {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (hcont : Continuous φ) (hcc : PaperLib.Topology.IsCompactCoveringMap φ)
    (himg : φ '' S.dom ⊆ T.dom) (heq : ∀ x ∈ S.dom, T.toFun (φ x) = φ (S.toFun x))
    (hpre : φ ⁻¹' T.dom ⊆ S.dom) :
    IsFactorMap S T φ :=
  ⟨hcont, hcc, hcc.surjective, himg, heq, hpre⟩

/-- The identity map is a factor map from any Deaconu–Renault system to itself. -/
theorem id (S : DeaconuRenaultMap X) : IsFactorMap S S _root_.id :=
  ⟨continuous_id, PaperLib.Topology.IsCompactCoveringMap.id, Function.surjective_id,
    by rw [image_id], fun _ _ ↦ rfl, Subset.rfl⟩

/-- Factor maps are closed under composition. -/
theorem comp {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {U : DeaconuRenaultMap Z}
    {ψ : Y → Z} {φ : X → Y} (hψ : IsFactorMap T U ψ) (hφ : IsFactorMap S T φ) :
    IsFactorMap S U (ψ ∘ φ) := by
  refine ⟨hψ.1.comp hφ.1, hψ.2.1.comp hφ.2.1, hψ.2.2.1.comp hφ.2.2.1, ?_, ?_, ?_⟩
  · rw [image_comp]
    exact (image_mono hφ.2.2.2.1).trans hψ.2.2.2.1
  · intro x hx
    have hφx : φ x ∈ T.dom := hφ.2.2.2.1 ⟨x, hx, rfl⟩
    simp only [Function.comp_apply]
    rw [hψ.2.2.2.2.1 (φ x) hφx, hφ.2.2.2.2.1 x hx]
  · intro x hx
    exact hφ.2.2.2.2.2 (hψ.2.2.2.2.2 hx)

/-- The preimage of `T.dom` under a factor map `φ` equals `S.dom`. -/
theorem preimage_dom_eq {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (h : IsFactorMap S T φ) : φ ⁻¹' T.dom = S.dom :=
  Subset.antisymm h.2.2.2.2.2 fun x hx ↦ h.2.2.2.1 ⟨x, hx, rfl⟩

/-- The image of `S.dom` under a factor map `φ` equals `T.dom`. -/
theorem image_dom_eq {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (h : IsFactorMap S T φ) : φ '' S.dom = T.dom := by
  rw [← h.preimage_dom_eq, image_preimage_eq T.dom h.2.2.1]

/-- A homeomorphism that is a factor map is a conjugacy. -/
theorem isConjugacy_of_homeomorph {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y}
    {φ : X ≃ₜ Y} (h : IsFactorMap S T φ) : IsConjugacy S T φ :=
  isConjugacy_iff_image_dom_eq.mpr ⟨h.image_dom_eq, fun x hx ↦ (h.2.2.2.2.1 x hx).symm⟩

/-- An injective factor map with continuous inverse yields a homeomorphism that is a conjugacy. -/
theorem isConjugacy_of_injective_continuous_inv {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y}
    {φ : X → Y} (h : IsFactorMap S T φ) (hinj : Function.Injective φ)
    (hinv : Continuous (Equiv.ofBijective φ ⟨hinj, h.2.2.1⟩).symm) :
    IsConjugacy S T
      { toEquiv := Equiv.ofBijective φ ⟨hinj, h.2.2.1⟩
        continuous_toFun := h.1
        continuous_invFun := hinv } :=
  isConjugacy_of_homeomorph h

/-- For every `i : ℕ`, a factor map satisfies `φ ⁻¹' T.iterDom i ⊆ S.iterDom i`. -/
theorem preimage_iterDom_subset {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (h : IsFactorMap S T φ) (i : ℕ) : φ ⁻¹' T.iterDom i ⊆ S.iterDom i := by
  induction i with
  | zero => intro _ _; exact mem_univ _
  | succ i ih =>
    intro x hx
    rw [mem_preimage, DeaconuRenaultMap.mem_iterDom_succ] at hx
    have hxdom : x ∈ S.dom := h.2.2.2.2.2 hx.1
    refine ⟨hxdom, ih ?_⟩
    rw [mem_preimage, ← h.2.2.2.2.1 x hxdom]
    exact hx.2

/-- For every `i : ℕ`, the preimage of `T.iterDom i` under a factor map equals `S.iterDom i`. -/
theorem preimage_iterDom_eq {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (h : IsFactorMap S T φ) (i : ℕ) : φ ⁻¹' T.iterDom i = S.iterDom i := by
  refine Subset.antisymm (h.preimage_iterDom_subset i) ?_
  induction i with
  | zero => intro _ _; exact mem_univ _
  | succ i ih =>
    intro x hx
    rw [DeaconuRenaultMap.mem_iterDom_succ] at hx
    rw [mem_preimage, DeaconuRenaultMap.mem_iterDom_succ, h.2.2.2.2.1 x hx.1]
    exact ⟨h.2.2.2.1 ⟨x, hx.1, rfl⟩, ih hx.2⟩

/-- For every `i : ℕ`, the image of `S.iterDom i` under a factor map equals `T.iterDom i`. -/
theorem image_iterDom_eq {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (h : IsFactorMap S T φ) (i : ℕ) : φ '' S.iterDom i = T.iterDom i := by
  rw [← h.preimage_iterDom_eq i, image_preimage_eq (T.iterDom i) h.2.2.1]

/-- A factor map intertwines `S.toFun^[i]` and `T.toFun^[i]` at every point of `S.iterDom i`. -/
theorem apply_iter {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X → Y}
    (h : IsFactorMap S T φ) (i : ℕ) {x : X} (hx : x ∈ S.iterDom i) :
    T.toFun^[i] (φ x) = φ (S.toFun^[i] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [DeaconuRenaultMap.mem_iterDom_succ] at hx
    simp only [Function.iterate_succ_apply, h.2.2.2.2.1 x hx.1]
    exact ih hx.2

end IsFactorMap

/-- Every topological conjugacy of Deaconu–Renault systems is a factor map. -/
theorem IsConjugacy.isFactorMap {S : DeaconuRenaultMap X} {T : DeaconuRenaultMap Y} {φ : X ≃ₜ Y}
    (h : IsConjugacy S T φ) : IsFactorMap S T φ :=
  IsFactorMap.mk_of_compactCovering φ.continuous (PaperLib.Homeomorph.isCompactCoveringMap φ)
    (by rintro _ ⟨x, hx, rfl⟩; exact (h.1 x hx).1)
    (fun x hx ↦ (h.1 x hx).2)
    (fun x hx ↦ by simpa using (h.2 (φ x) hx).1)

end FactorMaps

/-! ### 4. Open Invariant Subsets and Restriction Systems -/

namespace DeaconuRenaultMap

section Restriction

variable {X : Type*} [TopologicalSpace X]

/-- A subset `Y ⊆ X` is *invariant* (positively invariant on `S.dom`) under a Deaconu–Renault
system `S` if `S.toFun '' (S.dom ∩ Y) ⊆ Y`. -/
@[expose] def IsInvariant (S : DeaconuRenaultMap X) (Y : Set X) : Prop :=
  S.toFun '' (S.dom ∩ Y) ⊆ Y

theorem isInvariant_def (S : DeaconuRenaultMap X) (Y : Set X) :
    S.IsInvariant Y = (S.toFun '' (S.dom ∩ Y) ⊆ Y) := rfl

@[grind =]
theorem isInvariant_iff {S : DeaconuRenaultMap X} {Y : Set X} :
    S.IsInvariant Y ↔ ∀ x ∈ S.dom, x ∈ Y → S.toFun x ∈ Y :=
  ⟨fun h x hxdom hxY ↦ h ⟨x, ⟨hxdom, hxY⟩, rfl⟩,
    fun h ↦ by rintro _ ⟨x, ⟨hxdom, hxY⟩, rfl⟩; exact h x hxdom hxY⟩

/-- If `Y` is invariant under `S`, then every iterate `S.toFun^[n]` maps `S.iterDom n ∩ Y` into
`Y`. -/
theorem IsInvariant.iter_mem {S : DeaconuRenaultMap X} {Y : Set X} (hY : S.IsInvariant Y) :
    ∀ {n : ℕ} {x : X}, x ∈ S.iterDom n → x ∈ Y → S.toFun^[n] x ∈ Y
  | 0, _, _, hxY => hxY
  | n + 1, x, hx, hxY => by
    rw [mem_iterDom_succ] at hx
    rw [Function.iterate_succ_apply]
    exact hY.iter_mem hx.2 (isInvariant_iff.mp hY x hx.1 hxY)

/-- Restriction of a Deaconu–Renault system `S` to an open invariant subset `Y ⊆ X`. On points
`y : Y` with `(y : X) ∈ S.dom`, the restricted map sends `y` to `⟨S.toFun y.1, ...⟩`; outside
`S.dom`, it defaults to `y`. -/
@[expose] noncomputable def restrict (S : DeaconuRenaultMap X) {Y : Set X} (hY_open : IsOpen Y)
    (hY_inv : S.IsInvariant Y) : DeaconuRenaultMap Y where
  dom := ((↑) : Y → X) ⁻¹' S.dom
  toFun := by
    classical
    exact fun y ↦ if h :
        (y : X) ∈ S.dom then ⟨S.toFun y.val, isInvariant_iff.mp hY_inv y.val h y.property⟩
      else y
  isOpen_dom := S.isOpen_dom.preimage continuous_subtypeVal
  isLocalHomeomorphOn := by
    classical
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro y hy
    obtain ⟨e, hye, heq⟩ := S.isLocalHomeomorphOn y.val hy
    let V : Set Y := ((↑) : Y → X) ⁻¹' (e.source ∩ S.dom)
    have hV_open : IsOpen V :=
      (e.open_source.inter S.isOpen_dom).preimage continuous_subtypeVal
    have hyV : y ∈ V := ⟨hye, hy⟩
    refine ⟨V, hV_open.mem_nhds hyV, ?_⟩
    have hcomm : ((↑) : Y → X) ∘ V.domRestrict
        (fun z : Y ↦ if h : (z : X) ∈ S.dom
          then ⟨S.toFun z.val, isInvariant_iff.mp hY_inv z.val h z.property⟩ else z) =
        e.source.domRestrict e ∘ fun z : V ↦ ⟨z.val.val, z.property.1⟩ := by
      ext ⟨z, hz⟩
      simp [hz.2, heq]
    have hinc_open : IsOpenEmbedding (fun z : V ↦ (⟨z.val.val, z.property.1⟩ : e.source)) := by
      refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp ?_, ?_⟩
      · exact hY_open.isOpenEmbedding_subtypeVal.isEmbedding.comp
          (hV_open.isOpenEmbedding_subtypeVal.isEmbedding)
      · have hrange : Set.range (fun z : V ↦ (⟨z.val.val, z.property.1⟩ : e.source)) =
            ((↑) : e.source → X) ⁻¹' (Y ∩ S.dom) := by
          ext ⟨x, hxe⟩
          simp only [mem_range, Subtype.mk.injEq, mem_preimage, mem_inter_iff, V]
          constructor
          · rintro ⟨⟨⟨z, hzY⟩, _, hzdom⟩, rfl⟩
            exact ⟨hzY, hzdom⟩
          · rintro ⟨hxY, hxdom⟩
            exact ⟨⟨⟨x, hxY⟩, hxe, hxdom⟩, rfl⟩
        rw [hrange]
        exact (hY_open.inter S.isOpen_dom).preimage continuous_subtypeVal
    have hcomp_open : IsOpenEmbedding
        (((↑) : Y → X) ∘ V.domRestrict
          (fun z : Y ↦ if h : (z : X) ∈ S.dom
            then ⟨S.toFun z.val, isInvariant_iff.mp hY_inv z.val h z.property⟩ else z)) := by
      rw [hcomm]
      exact e.isOpenEmbedding_restrict.comp hinc_open
    exact ⟨hY_open.isOpenEmbedding_subtypeVal.isEmbedding.of_comp_iff.mp hcomp_open.isEmbedding, by
      have hrange : Set.range (V.domRestrict
          (fun z : Y ↦ if h : (z : X) ∈ S.dom
            then ⟨S.toFun z.val, isInvariant_iff.mp hY_inv z.val h z.property⟩ else z)) =
          ((↑) : Y → X) ⁻¹' Set.range (((↑) : Y → X) ∘ V.domRestrict
            (fun z : Y ↦ if h : (z : X) ∈ S.dom
              then ⟨S.toFun z.val, isInvariant_iff.mp hY_inv z.val h z.property⟩ else z)) := by
        ext z
        simp only [mem_range, mem_preimage, Function.comp_apply, Subtype.val_inj]
      rw [hrange]
      exact hcomp_open.isOpen_range.preimage continuous_subtypeVal⟩

theorem restrict_dom (S : DeaconuRenaultMap X) {Y : Set X} (hY_open : IsOpen Y)
    (hY_inv : S.IsInvariant Y) :
    (S.restrict hY_open hY_inv).dom = ((↑) : Y → X) ⁻¹' S.dom := rfl

@[simp, grind =]
theorem mem_restrict_dom (S : DeaconuRenaultMap X) {Y : Set X} (hY_open : IsOpen Y)
    (hY_inv : S.IsInvariant Y) {y : Y} :
    y ∈ (S.restrict hY_open hY_inv).dom ↔ (y : X) ∈ S.dom := Iff.rfl

@[simp, grind =]
theorem restrict_toFun_of_mem (S : DeaconuRenaultMap X) {Y : Set X} (hY_open : IsOpen Y)
    (hY_inv : S.IsInvariant Y) {y : Y} (hy : (y : X) ∈ S.dom) :
    ((S.restrict hY_open hY_inv).toFun y : X) = S.toFun y.val := by
  unfold restrict; simp [hy]

/-- The `n`-th iterated domain of `S.restrict hY_open hY_inv` is the preimage of `S.iterDom n`
under the subtype inclusion `Y → X`. -/
theorem restrict_iterDom (S : DeaconuRenaultMap X) {Y : Set X} (hY_open : IsOpen Y)
    (hY_inv : S.IsInvariant Y) (n : ℕ) :
    (S.restrict hY_open hY_inv).iterDom n = ((↑) : Y → X) ⁻¹' S.iterDom n := by
  induction n with
  | zero => ext y; simp
  | succ n ih =>
    ext y
    simp only [mem_iterDom_succ, mem_restrict_dom, mem_preimage, ih]
    exact ⟨fun ⟨hy, hfy⟩ ↦ ⟨hy, by rwa [← restrict_toFun_of_mem S hY_open hY_inv hy]⟩,
      fun ⟨hy, hfy⟩ ↦ ⟨hy, by rwa [restrict_toFun_of_mem S hY_open hY_inv hy]⟩⟩

@[simp, grind =]
theorem restrict_mem_iterDom_iff (S : DeaconuRenaultMap X) {Y : Set X} (hY_open : IsOpen Y)
    (hY_inv : S.IsInvariant Y) {n : ℕ} {y : Y} :
    y ∈ (S.restrict hY_open hY_inv).iterDom n ↔ (y : X) ∈ S.iterDom n := by
  rw [restrict_iterDom, mem_preimage]

/-- On every iterated domain of the restriction, iterating `(S.restrict hY_open hY_inv).toFun`
agrees with iterating `S.toFun` in `X`. -/
theorem restrict_iter_coe (S : DeaconuRenaultMap X) {Y : Set X} (hY_open : IsOpen Y)
    (hY_inv : S.IsInvariant Y) :
    ∀ (n : ℕ) {y : Y}, y ∈ (S.restrict hY_open hY_inv).iterDom n →
      (((S.restrict hY_open hY_inv).toFun^[n] y : Y) : X) = S.toFun^[n] y.val
  | 0, _, _ => rfl
  | n + 1, y, hy => by
    rw [mem_iterDom_succ] at hy
    simp only [Function.iterate_succ_apply]
    rw [restrict_iter_coe S hY_open hY_inv n hy.2, restrict_toFun_of_mem S hY_open hY_inv hy.1]

end Restriction

end DeaconuRenaultMap

/-! ### 5. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Concrete non-degenerate Deaconu–Renault system on `[0, 1)` with proper open domain
`{x | x < 1 / 2}` and local homeomorphism `x ↦ 2 * x`. -/
noncomputable def halfDoublingMap : DeaconuRenaultMap (Set.Ico (0 : ℝ) 1) where
  dom := {x : Set.Ico (0 : ℝ) 1 | (x : ℝ) < 1 / 2}
  toFun x :=
    @dite _ ((x : ℝ) < 1 / 2) (Classical.propDecidable _)
      (fun h ↦ ⟨2 * x.val, by constructor <;> linarith [x.property.1]⟩) (fun _ ↦ x)
  isOpen_dom := isOpen_Iio.preimage continuous_subtypeVal
  isLocalHomeomorphOn := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro x hx
    let U : Set (Set.Ico (0 : ℝ) 1) := {y | (y : ℝ) < 1 / 2}
    refine ⟨U, (isOpen_Iio.preimage continuous_subtypeVal).mem_nhds hx, ?_⟩
    let φ : U ≃ₜ Set.Ico (0 : ℝ) 1 :=
      { toFun := fun y ↦ ⟨2 * y.val.val, by
          have hy : (y.val : ℝ) < 1 / 2 := y.property; constructor <;> linarith [y.val.property.1]⟩
        invFun := fun z ↦ ⟨⟨z.val / 2, by constructor <;> linarith [z.property.1, z.property.2]⟩,
          by change z.val / 2 < 1 / 2; linarith [z.property.2]⟩
        left_inv := fun y ↦ by ext; dsimp; ring
        right_inv := fun z ↦ by ext; dsimp; ring
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact continuous_const.mul (continuous_subtypeVal.comp continuous_subtypeVal)
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
          exact continuous_subtypeVal.div_const 2 }
    have hfun : U.domRestrict
        (fun x : Set.Ico (0 : ℝ) 1 ↦
          @dite _ ((x : ℝ) < 1 / 2) (Classical.propDecidable _)
            (fun h ↦ ⟨2 * x.val, by constructor <;> linarith [x.property.1]⟩) (fun _ ↦ x)) = φ := by
      ext y
      have hy : (y.val : ℝ) < 1 / 2 := y.property
      simp only [Set.domRestrict_apply, dite_eq_left_of_eq_true (eq_true hy)]; rfl
    rw [hfun]
    exact φ.isOpenEmbedding

theorem halfDoublingMap_dom :
    halfDoublingMap.dom = {x : Set.Ico (0 : ℝ) 1 | (x : ℝ) < 1 / 2} := by
  unfold halfDoublingMap; rfl

@[simp, grind =]
theorem mem_halfDoublingMap_dom {x : Set.Ico (0 : ℝ) 1} :
    x ∈ halfDoublingMap.dom ↔ (x : ℝ) < 1 / 2 := by
  rw [halfDoublingMap_dom]; rfl

@[grind =]
theorem halfDoublingMap_toFun_val {x : Set.Ico (0 : ℝ) 1} (hx : (x : ℝ) < 1 / 2) :
    ((halfDoublingMap.toFun x : Set.Ico (0 : ℝ) 1) : ℝ) = 2 * x.val := by
  unfold halfDoublingMap
  simp only [dite_eq_left_of_eq_true (eq_true hx)]

/-- The `n`-th iterated domain of `halfDoublingMap` is `{x ∈ [0, 1) | x < 1 / 2 ^ n}`. -/
theorem halfDoublingMap_iterDom (n : ℕ) :
    halfDoublingMap.iterDom n = {x : Set.Ico (0 : ℝ) 1 | (x : ℝ) < 1 / 2 ^ n} := by
  induction n with
  | zero => ext x; simp [x.property.2]
  | succ n ih =>
    ext x
    rw [DeaconuRenaultMap.mem_iterDom_succ, mem_halfDoublingMap_dom, ih]
    simp only [mem_ofPred_eq]
    have hmul : (2 : ℝ) * (1 / 2 ^ (n + 1)) = 1 / 2 ^ n := by rw [pow_succ]; field_simp
    constructor
    · rintro ⟨hx, hfx⟩
      rw [halfDoublingMap_toFun_val hx] at hfx
      linarith
    · intro hx
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hx_half : (x : ℝ) < 1 / 2 :=
        hx.trans_le <| by
          rw [pow_succ]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      refine ⟨hx_half, ?_⟩
      rw [halfDoublingMap_toFun_val hx_half]
      linarith

/-- On `halfDoublingMap.iterDom n`, the `n`-th iterate multiplies the real coordinate by `2 ^ n`. -/
theorem halfDoublingMap_iter_val :
    ∀ (n : ℕ) {x : Set.Ico (0 : ℝ) 1}, x ∈ halfDoublingMap.iterDom n →
      ((halfDoublingMap.toFun^[n] x : Set.Ico (0 : ℝ) 1) : ℝ) = 2 ^ n * x.val
  | 0, x, _ => by simp
  | n + 1, x, hx => by
    rw [DeaconuRenaultMap.mem_iterDom_succ] at hx
    simp only [Function.iterate_succ_apply]
    rw [halfDoublingMap_iter_val n hx.2,
      halfDoublingMap_toFun_val (mem_halfDoublingMap_dom.mp hx.1)]
    ring

/-- The doubling homeomorphism `x ↦ 2 * x` on `ℝ`, packaged as a global Deaconu–Renault system. -/
@[expose] noncomputable def realDoublingMap : DeaconuRenaultMap ℝ :=
  DeaconuRenaultMap.ofHomeomorph
    { toFun := fun x : ℝ ↦ 2 * x
      invFun := fun x : ℝ ↦ x / 2
      left_inv := fun x ↦ by ring
      right_inv := fun x ↦ by ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_id.div_const 2 }

theorem realDoublingMap_dom : realDoublingMap.dom = Set.univ := rfl

@[simp, grind =]
theorem realDoublingMap_toFun (x : ℝ) : realDoublingMap.toFun x = 2 * x := rfl

/-- Negation `Homeomorph.neg ℝ` is a topological self-conjugacy of `realDoublingMap`. -/
theorem isConjugacy_realDoublingMap_neg :
    IsConjugacy realDoublingMap realDoublingMap (Homeomorph.neg ℝ) := by
  refine ⟨fun x _ ↦ ⟨mem_univ _, ?_⟩, fun y _ ↦ ⟨mem_univ _, ?_⟩⟩ <;>
    simp [realDoublingMap_toFun, mul_neg]

/-- The doubling system on discrete `ℝ` (`⊥`), sharing the underlying formula `x ↦ 2 * x`. -/
@[expose] noncomputable def discreteRealDoublingMap : @DeaconuRenaultMap ℝ ⊥ :=
  let : TopologicalSpace ℝ := ⊥
  DeaconuRenaultMap.ofHomeomorph
    { toFun := fun x : ℝ ↦ 2 * x
      invFun := fun x : ℝ ↦ x / 2
      left_inv := fun x ↦ by ring
      right_inv := fun x ↦ by ring
      continuous_toFun := continuous_bot
      continuous_invFun := continuous_bot }

theorem discreteRealDoublingMap_dom :
    @DeaconuRenaultMap.dom ℝ ⊥ discreteRealDoublingMap = Set.univ := rfl

@[simp, grind =]
theorem discreteRealDoublingMap_toFun (x : ℝ) :
    @DeaconuRenaultMap.toFun ℝ ⊥ discreteRealDoublingMap x = 2 * x := rfl

/-- Negative witness for factor maps: `PaperLib.ContinuousMap.discreteToReal` is a continuous
equivariant bijection from discrete `ℝ` to Euclidean `ℝ`, yet it is NOT a factor map because it
fails the compact-covering property. -/
theorem not_isFactorMap_discreteToReal :
    ¬ @IsFactorMap ℝ ℝ ⊥ _ discreteRealDoublingMap realDoublingMap
        (@DFunLike.coe (@ContinuousMap ℝ ℝ ⊥ _) ℝ (fun _ ↦ ℝ)
          (@ContinuousMap.instFunLike ℝ ℝ ⊥ _) PaperLib.ContinuousMap.discreteToReal) :=
  fun h ↦ PaperLib.Topology.not_isCompactCoveringMap_discreteToReal h.2.1

end Witnesses

end PaperLib.Dynamics
