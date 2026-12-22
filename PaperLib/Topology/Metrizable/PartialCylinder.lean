module

public import PaperLib.Topology.Metrizable.ClosedGluing
public import PaperLib.Topology.Metrizable.Join
public import PaperLib.Topology.Metrizable.MappingCylinder
public import Mathlib.Topology.Homotopy.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Partial Metrizable Mapping Cylinders: Topology, Gluing, and Subspace Functoriality

This module develops the **partial metrizable mapping cylinder**
`TopologicalSpace.PartialMetrizableCylinder` $MC_M(f)$ of a continuous map $f : C(L, N)$ defined
on an arbitrary subset $L \subseteq M$, realized as a canonical subspace of the metrizable join
$M \star N$ under standard Lean axioms: closedness in $M \star N$ when $L$ is closed and
unconditional subspace metrizability, structural inclusions (`mkTop`, `mkBase`, `mkCyl`, `mkPair`,
`inclCylinder`), continuous height and sequential convergence criteria, the restriction homotopy
`mkTopRestrictHomotopy`, full-domain and closed-gluing homeomorphisms (`univHomeomorph`,
`closedGluingHomeomorph`), subspace restriction embeddings (`restrictSubspace`, `subspaceMap`),
and concrete sharpness and gluing witnesses.

## Main declarations

- `TopologicalSpace.partialMetrizableCylinderSet`, `TopologicalSpace.PartialMetrizableCylinder`:
  canonical subset of `MetrizableJoin M N` and partial metrizable mapping cylinder type.
- `TopologicalSpace.isClosed_partialMetrizableCylinderSet`,
  `TopologicalSpace.PartialMetrizableCylinder.instMetrizableSpace`: closedness and metrizability.
- `TopologicalSpace.PartialMetrizableCylinder.mkTop`, `mkBase`, `mkCyl`, `mkPair`, `height`,
  `inclCylinder`, `tendsto_mkTop_iff_seq`, `tendsto_mkBase_iff_seq`, `tendsto_mkCyl_iff_seq`:
  structural inclusions, continuous height, cylinder embedding, and sequential convergence.
- `TopologicalSpace.PartialMetrizableCylinder.univHomeomorph`, `closedGluingHomeomorph`,
  `restrictSubspace`, `subspaceMap`, `isEmbedding_subspaceMap`, `isClosedEmbedding_subspaceMap`:
  full-domain and closed-gluing homeomorphisms and subspace restriction embeddings.

## References

* Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*,
  arXiv:2311.11624 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter Function Set Topology unitInterval
universe u v

namespace TopologicalSpace

/-! ### 1. Carrier and Subspace Construction in `MetrizableJoin M N` -/

section Carrier
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- Canonical subset of `MetrizableJoin M N` realizing the partial metrizable mapping cylinder of
`f : C(L, N)` for `L : Set M`: left endpoints `left m` ($m \in M$), right endpoints `right n`
($n \in N$), and interior join segments `mid l.1 s (f l)` ($l \in L$, $s \in (-1, 1)$). -/
def partialMetrizableCylinderSet (L : Set M) (f : C(L, N)) : Set (MetrizableJoin M N) :=
  { p : MetrizableJoin M N |
    (∃ m : M, p = MetrizableJoin.left m) ∨ (∃ n : N, p = MetrizableJoin.right n) ∨
    ∃ (l : L) (s : Set.Ioo (-1 : ℝ) 1), p = MetrizableJoin.mid l.val s (f l) }

theorem partialMetrizableCylinderSet_def (L : Set M) (f : C(L, N)) :
    partialMetrizableCylinderSet L f = { p : MetrizableJoin M N |
      (∃ m : M, p = MetrizableJoin.left m) ∨ (∃ n : N, p = MetrizableJoin.right n) ∨
      ∃ (l : L) (s : Set.Ioo (-1 : ℝ) 1), p = MetrizableJoin.mid l.val s (f l) } := by rfl

@[simp, grind =] theorem mem_partialMetrizableCylinderSet_iff {L : Set M} {f : C(L, N)}
    {p : MetrizableJoin M N} : p ∈ partialMetrizableCylinderSet L f ↔
      (∃ m : M, p = MetrizableJoin.left m) ∨ (∃ n : N, p = MetrizableJoin.right n) ∨
      ∃ (l : L) (s : Set.Ioo (-1 : ℝ) 1), p = MetrizableJoin.mid l.val s (f l) := by rfl

private lemma partialMetrizableCylinderSet_eq_union (L : Set M) (f : C(L, N)) :
    partialMetrizableCylinderSet L f =
      Set.range (MetrizableJoin.left : M → MetrizableJoin M N) ∪
        MetrizableJoin.map (Subtype.val : L → M) id '' metrizableCylinderSet f := by
  ext p; simp only [mem_partialMetrizableCylinderSet_iff, mem_union, mem_range, mem_image,
    mem_metrizableCylinderSet_iff]; constructor
  · rintro (⟨m, rfl⟩ | ⟨n, rfl⟩ | ⟨l, s, rfl⟩)
    · exact Or.inl ⟨m, rfl⟩
    · exact Or.inr ⟨MetrizableJoin.right n, Or.inl ⟨n, rfl⟩, MetrizableJoin.map_right _ _ n⟩
    · exact Or.inr ⟨MetrizableJoin.mid l s (f l), Or.inr (Or.inr ⟨l, s, rfl⟩),
        MetrizableJoin.map_mid _ _ l s (f l)⟩
  · rintro (⟨m, rfl⟩ | ⟨q, ⟨n, rfl⟩ | ⟨l, rfl⟩ | ⟨l, s, rfl⟩, rfl⟩)
    · exact Or.inl ⟨m, rfl⟩
    · rw [MetrizableJoin.map_right]; exact Or.inr (Or.inl ⟨n, rfl⟩)
    · rw [MetrizableJoin.map_left]; exact Or.inl ⟨l.val, rfl⟩
    · rw [MetrizableJoin.map_mid]; exact Or.inr (Or.inr ⟨l, s, rfl⟩)

/-- When `L` is closed in `M`, `partialMetrizableCylinderSet L f` is closed in
`MetrizableJoin M N` for metrizable `M` and `N`. -/
theorem isClosed_partialMetrizableCylinderSet [MetrizableSpace M] [MetrizableSpace N]
    {L : Set M} (hL : IsClosed L) (f : C(L, N)) :
    IsClosed (partialMetrizableCylinderSet L f) := by
  rw [partialMetrizableCylinderSet_eq_union]
  exact MetrizableJoin.isClosed_range_left.union
    ((MetrizableJoin.isClosedEmbedding_map hL.isClosedEmbedding_subtypeVal
      IsClosedEmbedding.id).isClosedMap _ (isClosed_metrizableCylinderSet f))

/-- The **partial metrizable mapping cylinder** $MC_M(f)$ of `f : C(L, N)` over `L : Set M`. -/
def PartialMetrizableCylinder (L : Set M) (f : C(L, N)) : Type max u v :=
  ↥(partialMetrizableCylinderSet L f)

namespace PartialMetrizableCylinder
/-- Subspace topology on `PartialMetrizableCylinder L f` inherited from `MetrizableJoin M N`. -/
@[no_expose] instance instTopologicalSpace {L : Set M} {f : C(L, N)} :
    TopologicalSpace (PartialMetrizableCylinder L f) :=
  inferInstanceAs (TopologicalSpace ↥(partialMetrizableCylinderSet L f))

/-- Metrizability of `PartialMetrizableCylinder L f` whenever `M` and `N` are metrizable. -/
instance instMetrizableSpace [MetrizableSpace M] [MetrizableSpace N] {L : Set M} {f : C(L, N)} :
    MetrizableSpace (PartialMetrizableCylinder L f) :=
  inferInstanceAs (MetrizableSpace ↥(partialMetrizableCylinderSet L f))

/-- Canonical ambient inclusion of `PartialMetrizableCylinder L f` into `MetrizableJoin M N`. -/
def toJoin {L : Set M} {f : C(L, N)} (x : PartialMetrizableCylinder L f) :
    MetrizableJoin M N := x.val

theorem toJoin_mem {L : Set M} {f : C(L, N)} (x : PartialMetrizableCylinder L f) :
    x.toJoin ∈ partialMetrizableCylinderSet L f := by exact x.property

@[ext] theorem ext {L : Set M} {f : C(L, N)} {x y : PartialMetrizableCylinder L f}
    (h : x.toJoin = y.toJoin) : x = y := by exact Subtype.ext h

theorem toJoin_injective {L : Set M} {f : C(L, N)} :
    Injective (toJoin (L := L) (f := f)) := by exact Subtype.val_injective

theorem isEmbedding_toJoin {L : Set M} {f : C(L, N)} :
    IsEmbedding (toJoin (L := L) (f := f)) := by exact IsEmbedding.subtypeVal

theorem isClosedEmbedding_toJoin [MetrizableSpace M] [MetrizableSpace N] {L : Set M}
    (hL : IsClosed L) {f : C(L, N)} : IsClosedEmbedding (toJoin (L := L) (f := f)) := by
  exact (isClosed_partialMetrizableCylinderSet hL f).isClosedEmbedding_subtypeVal

/-! ### 2. Constructors, Induction, Height, Convergence, and Embeddings -/

/-- Top-face inclusion $M \hookrightarrow MC_M(f)$ sending $m$ to $[m]_M$ at height $1$. -/
def mkTop {L : Set M} {f : C(L, N)} (m : M) : PartialMetrizableCylinder L f :=
  ⟨MetrizableJoin.left m, mem_partialMetrizableCylinderSet_iff.mpr (Or.inl ⟨m, rfl⟩)⟩

/-- Base inclusion $N \hookrightarrow MC_M(f)$ sending $n$ to $[n]_N$ at height $0$. -/
def mkBase {L : Set M} {f : C(L, N)} (n : N) : PartialMetrizableCylinder L f :=
  ⟨MetrizableJoin.right n, mem_partialMetrizableCylinderSet_iff.mpr (Or.inr (Or.inl ⟨n, rfl⟩))⟩

/-- Half-open cylinder map $L \times (0, 1] \to MC_M(f)$, sending $(l, 1)$ to `mkTop l.1` and
$(l, s)$ ($s < 1$) to `mid l.1 (2s - 1) (f l)`. -/
def mkCyl {L : Set M} {f : C(L, N)} (l : L) (s : Set.Ioc (0 : ℝ) 1) :
    PartialMetrizableCylinder L f :=
  ⟨if h : s.val = 1 then MetrizableJoin.left l.val
    else MetrizableJoin.mid l.val ⟨2 * s.val - 1, ⟨by linarith [(mem_Ioc.mp s.property).1],
      by linarith [lt_of_le_of_ne (mem_Ioc.mp s.property).2 h]⟩⟩ (f l),
    by split_ifs with h
       · exact mem_partialMetrizableCylinderSet_iff.mpr (Or.inl ⟨l.val, rfl⟩)
       · exact mem_partialMetrizableCylinderSet_iff.mpr (Or.inr (Or.inr ⟨l, _, rfl⟩))⟩

/-- Full cylinder-pair map $L \times [0, 1] \to MC_M(f)$ sending $(l, 0)$ to `mkBase (f l)` and
$(l, s)$ ($s > 0$) to `mkCyl l s`. -/
def mkPair {L : Set M} {f : C(L, N)} (l : L) (s : unitInterval) :
    PartialMetrizableCylinder L f :=
  if h : (s : ℝ) = 0 then mkBase (L := L) (f := f) (f l)
  else mkCyl (L := L) (f := f) l ⟨s.val, lt_of_le_of_ne s.property.1 (Ne.symm h), s.property.2⟩

@[simp, grind =] theorem toJoin_mkTop {L : Set M} {f : C(L, N)} (m : M) :
    (mkTop (L := L) (f := f) m).toJoin = MetrizableJoin.left m := by rfl

@[simp, grind =] theorem toJoin_mkBase {L : Set M} {f : C(L, N)} (n : N) :
    (mkBase (L := L) (f := f) n).toJoin = MetrizableJoin.right n := by rfl

theorem toJoin_mkCyl_of_lt {L : Set M} {f : C(L, N)} {l : L} {s : Set.Ioc (0 : ℝ) 1}
    (hs : s.val < 1) : (mkCyl (L := L) (f := f) l s).toJoin = MetrizableJoin.mid l.val
      ⟨2 * s.val - 1, ⟨by linarith [(mem_Ioc.mp s.property).1], by linarith⟩⟩ (f l) := by
  dsimp only [mkCyl, toJoin]; split_ifs with h <;> [exact False.elim (hs.ne h); rfl]

theorem mkCyl_of_eq_one {L : Set M} {f : C(L, N)} (l : L) {s : Set.Ioc (0 : ℝ) 1}
    (hs : s.val = 1) : mkCyl (L := L) (f := f) l s = mkTop l.val := by
  exact ext (dite_eq_left_iff.mpr fun h ↦ False.elim (h hs))

theorem mkCyl_one {L : Set M} {f : C(L, N)} (l : L) :
    mkCyl (L := L) (f := f) l ⟨1, zero_lt_one, le_rfl⟩ = mkTop l.val := mkCyl_of_eq_one l rfl

@[simp] theorem mkPair_zero {L : Set M} {f : C(L, N)} (l : L) :
    mkPair (L := L) (f := f) l 0 = mkBase (f l) := by
  exact dite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

theorem mkPair_of_pos {L : Set M} {f : C(L, N)} (l : L) {s : unitInterval} (hs : 0 < (s : ℝ)) :
    mkPair (L := L) (f := f) l s = mkCyl l ⟨s.val, hs, s.property.2⟩ := by
  dsimp only [mkPair]; split_ifs with h <;> [exact False.elim (hs.ne' h); rfl]

@[simp] theorem mkPair_one {L : Set M} {f : C(L, N)} (l : L) :
    mkPair (L := L) (f := f) l 1 = mkTop l.val := (mkPair_of_pos l zero_lt_one).trans (mkCyl_one l)

@[simp] theorem mkTop_inj {L : Set M} {f : C(L, N)} {m₁ m₂ : M} :
    mkTop (L := L) (f := f) m₁ = mkTop m₂ ↔ m₁ = m₂ :=
  ⟨fun h ↦ MetrizableJoin.left_inj.mp (congrArg toJoin h), congrArg mkTop⟩

@[simp] theorem mkBase_inj {L : Set M} {f : C(L, N)} {n₁ n₂ : N} :
    mkBase (L := L) (f := f) n₁ = mkBase n₂ ↔ n₁ = n₂ :=
  ⟨fun h ↦ MetrizableJoin.right_inj.mp (congrArg toJoin h), congrArg mkBase⟩

@[simp] theorem mkTop_ne_mkBase {L : Set M} {f : C(L, N)} (m : M) (n : N) :
    mkTop (L := L) (f := f) m ≠ mkBase n :=
  fun h ↦ MetrizableJoin.left_ne_right m n (congrArg toJoin h)

@[simp] theorem mkCyl_ne_mkBase {L : Set M} {f : C(L, N)} (l : L) (s : Set.Ioc (0 : ℝ) 1)
    (n : N) : mkCyl (L := L) (f := f) l s ≠ mkBase n := by
  intro h; have h' := congrArg toJoin h
  by_cases hs : s.val = 1
  · rw [congrArg toJoin (mkCyl_of_eq_one l hs), toJoin_mkTop, toJoin_mkBase] at h'
    exact MetrizableJoin.left_ne_right l.val n h'
  · rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs), toJoin_mkBase] at h'
    exact MetrizableJoin.right_ne_mid n l.val _ (f l) h'.symm

@[simp] theorem mkCyl_eq_mkTop_iff {L : Set M} {f : C(L, N)} {l : L} {m : M}
    {s : Set.Ioc (0 : ℝ) 1} : mkCyl (L := L) (f := f) l s = mkTop m ↔ l.val = m ∧ s.val = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hs⟩ ↦ hm ▸ mkCyl_of_eq_one l hs⟩
  by_cases hs : s.val = 1
  · rw [mkCyl_of_eq_one l hs, mkTop_inj] at h; exact ⟨h, hs⟩
  · have h' := congrArg toJoin h
    rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs), toJoin_mkTop] at h'
    exact False.elim (MetrizableJoin.left_ne_mid m l.val _ (f l) h'.symm)

@[simp] theorem mkCyl_inj {L : Set M} {f : C(L, N)} {l₁ l₂ : L} {s₁ s₂ : Set.Ioc (0 : ℝ) 1} :
    mkCyl (L := L) (f := f) l₁ s₁ = mkCyl l₂ s₂ ↔ l₁ = l₂ ∧ s₁ = s₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hl, hs⟩ ↦ by rw [hl, hs]⟩
  by_cases h1 : s₁.val = 1
  · rw [mkCyl_of_eq_one l₁ h1, eq_comm, mkCyl_eq_mkTop_iff] at h
    exact ⟨Subtype.ext h.1.symm, Subtype.ext (h1.trans h.2.symm)⟩
  · by_cases h2 : s₂.val = 1
    · rw [mkCyl_of_eq_one l₂ h2, mkCyl_eq_mkTop_iff] at h; exact False.elim (h1 h.2)
    · have hj := congrArg toJoin h
      rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s₁.property).2 h1),
        toJoin_mkCyl_of_lt (lt_of_le_of_ne
            (mem_Ioc.mp s₂.property).2 h2), MetrizableJoin.mid_inj] at hj
      have hs : s₁.val = s₂.val := by have := congrArg Subtype.val hj.2.1; dsimp at this; linarith
      exact ⟨Subtype.ext hj.1, Subtype.ext hs⟩

/-- Disjoint three-branch induction principle on `PartialMetrizableCylinder L f`: every point is
uniquely either `mkTop m` ($m \in M$), `mkCyl l s` ($l \in L$, $s \in (0, 1)$), or `mkBase n`
($n \in N$). -/
@[elab_as_elim] theorem ind {L : Set M} {f : C(L, N)}
    {motive : PartialMetrizableCylinder L f → Prop}
    (top : ∀ m : M, motive (mkTop (L := L) (f := f) m))
    (cyl : ∀ (l : L) (s : Set.Ioc (0 : ℝ) 1), s.val < 1 → motive (mkCyl (L := L) (f := f) l s))
    (base : ∀ n : N, motive (mkBase (L := L) (f := f) n))
    (x : PartialMetrizableCylinder L f) : motive x := by
  rcases mem_partialMetrizableCylinderSet_iff.mp x.toJoin_mem with
    ⟨m, hm⟩ | ⟨n, hn⟩ | ⟨l, s, hs⟩
  · convert top m using 1; exact ext hm
  · convert base n using 1; exact ext hn
  · have hs_mem : (s.val + 1) / 2 ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by linarith [(mem_Ioo.mp s.property).1], by linarith [(mem_Ioo.mp s.property).2]⟩
    have hlt : ((⟨(s.val + 1) / 2, hs_mem⟩ : Set.Ioc (0 : ℝ) 1) : ℝ) < 1 := by
      dsimp; linarith [(mem_Ioo.mp s.property).2]
    convert cyl l ⟨(s.val + 1) / 2, hs_mem⟩ hlt using 1
    refine ext (hs.trans ?_); rw [toJoin_mkCyl_of_lt hlt]; congr 1; ext; dsimp; ring

@[simp] theorem leftProj_mkCyl {L : Set M} {f : C(L, N)} (m₀ : M) (l : L)
    (s : Set.Ioc (0 : ℝ) 1) : (mkCyl (L := L) (f := f) l s).toJoin.leftProj m₀ = l.val := by
  by_cases hs : s.val = 1
  · rw [mkCyl_of_eq_one l hs, toJoin_mkTop, MetrizableJoin.leftProj_left]
  · rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne
      (mem_Ioc.mp s.property).2 hs), MetrizableJoin.leftProj_mid]

theorem rightProj_mkCyl_of_lt {L : Set M} {f : C(L, N)} (n₀ : N) {l : L}
    {s : Set.Ioc (0 : ℝ) 1} (hs : s.val < 1) :
    (mkCyl (L := L) (f := f) l s).toJoin.rightProj n₀ = f l := by
  rw [toJoin_mkCyl_of_lt hs, MetrizableJoin.rightProj_mid]

/-- Height coordinate in `[0, 1]` of a point in `PartialMetrizableCylinder L f`. -/
def height {L : Set M} {f : C(L, N)} (x : PartialMetrizableCylinder L f) : unitInterval :=
  ⟨(x.toJoin.coord + 1) / 2, Set.mem_Icc.mpr
    ⟨by linarith [x.toJoin.neg_one_le_coord], by linarith [x.toJoin.coord_le_one]⟩⟩

theorem coe_height {L : Set M} {f : C(L, N)} (x : PartialMetrizableCylinder L f) :
    (x.height : ℝ) = (x.toJoin.coord + 1) / 2 := by rfl

private lemma toJoin_coord_eq {L : Set M} {f : C(L, N)} (x : PartialMetrizableCylinder L f) :
    x.toJoin.coord = 2 * (x.height : ℝ) - 1 := by rw [coe_height]; ring

@[simp] theorem height_mkTop {L : Set M} {f : C(L, N)} (m : M) :
    (mkTop (L := L) (f := f) m).height = 1 := by ext; simp [coe_height]

@[simp] theorem height_mkBase {L : Set M} {f : C(L, N)} (n : N) :
    (mkBase (L := L) (f := f) n).height = 0 := by ext; simp [coe_height]

@[simp] theorem height_mkCyl {L : Set M} {f : C(L, N)} (l : L) (s : Set.Ioc (0 : ℝ) 1) :
    ((mkCyl (L := L) (f := f) l s).height : ℝ) = s.val := by
  by_cases hs : s.val = 1
  · rw [mkCyl_of_eq_one l hs, height_mkTop, Icc.coe_one, hs]
  · rw [coe_height, toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs),
      MetrizableJoin.coord_mid]; ring

@[simp] theorem height_mkPair {L : Set M} {f : C(L, N)} (l : L) (s : unitInterval) :
    (mkPair (L := L) (f := f) l s).height = s := by
  by_cases hs : (s : ℝ) = 0
  · have hs0 : s = 0 := Subtype.ext hs; subst hs0; simp
  · rw [mkPair_of_pos l (lt_of_le_of_ne s.property.1 (Ne.symm hs))]; ext; exact height_mkCyl l _

theorem height_eq_zero_iff {L : Set M} {f : C(L, N)} (x : PartialMetrizableCylinder L f) :
    x.height = 0 ↔ x ∈ Set.range (mkBase (L := L) (f := f)) := by
  induction x using ind with
  | top m => exact ⟨fun h ↦ False.elim (one_ne_zero ((height_mkTop m).symm.trans h)),
      fun ⟨n, hn⟩ ↦ False.elim (mkTop_ne_mkBase m n hn.symm)⟩
  | cyl l s _ =>
    refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ False.elim (mkCyl_ne_mkBase l s n hn.symm)⟩
    exact False.elim ((mem_Ioc.mp s.property).1.ne'
        (by simpa [height_mkCyl] using congrArg Subtype.val h))
  | base n => simp

theorem height_eq_one_iff {L : Set M} {f : C(L, N)} (x : PartialMetrizableCylinder L f) :
    x.height = 1 ↔ x ∈ Set.range (mkTop (L := L) (f := f)) := by
  induction x using ind with
  | top m => simp
  | cyl l s hs =>
    refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ by rw [← hm, height_mkTop]⟩
    exact False.elim (hs.ne (by simpa [height_mkCyl] using congrArg Subtype.val h))
  | base n => exact ⟨fun h ↦ False.elim (zero_ne_one ((height_mkBase n).symm.trans h)),
      fun ⟨m, hm⟩ ↦ False.elim (mkTop_ne_mkBase m n hm)⟩

private lemma tendsto_iff_toJoin {L : Set M} {f : C(L, N)}
    {u : ℕ → PartialMetrizableCylinder L f} {x : PartialMetrizableCylinder L f} :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k ↦ (u k).toJoin) atTop (𝓝 x.toJoin) :=
  isEmbedding_toJoin.tendsto_nhds_iff

section Metrizable
variable [MetrizableSpace M] [MetrizableSpace N]
/-- Continuity of the height coordinate `PartialMetrizableCylinder L f → unitInterval`. -/
theorem continuous_height {L : Set M} {f : C(L, N)} :
    Continuous (height (L := L) (f := f)) := by
  refine SeqContinuous.continuous fun u x hux ↦ ?_
  have hjoin := tendsto_iff_toJoin.mp hux
  have hcoord : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 x.toJoin.coord) := by
    rcases hp : x.toJoin with m | ⟨m, s, n⟩ | n <;> rw [hp] at hjoin
    · simpa [MetrizableJoin.coord_left] using (MetrizableJoin.tendsto_left_iff_seq.mp hjoin).1
    · simpa [MetrizableJoin.coord_mid] using (MetrizableJoin.tendsto_mid_iff_seq.mp hjoin).1
    · simpa [MetrizableJoin.coord_right] using (MetrizableJoin.tendsto_right_iff_seq.mp hjoin).1
  rw [tendsto_subtype_rng]; exact (hcoord.add tendsto_const_nhds).div_const 2

/-- Sequence-convergence characterization at a top-face point `mkTop m`. -/
theorem tendsto_mkTop_iff_seq {L : Set M} {f : C(L, N)}
    {u : ℕ → PartialMetrizableCylinder L f} {m : M} :
    Tendsto u atTop (𝓝 (mkTop (L := L) (f := f) m)) ↔
      Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ (u k).toJoin.leftProj m) atTop (𝓝 m) := by
  rw [tendsto_iff_toJoin, toJoin_mkTop, MetrizableJoin.tendsto_left_iff_seq]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by simpa [coe_height] using (h1.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2,
      h2⟩
  · have hmul : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 (2 * (1 : ℝ) - 1)) :=
      ((tendsto_const_nhds.mul h1).sub tendsto_const_nhds).congr
        fun k ↦ (toJoin_coord_eq (u k)).symm
    exact ⟨by norm_num at hmul; exact hmul, h2⟩

/-- Sequence-convergence characterization at a base point `mkBase n`. -/
theorem tendsto_mkBase_iff_seq {L : Set M} {f : C(L, N)}
    {u : ℕ → PartialMetrizableCylinder L f} {n : N} :
    Tendsto u atTop (𝓝 (mkBase (L := L) (f := f) n)) ↔
      Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (u k).toJoin.rightProj n) atTop (𝓝 n) := by
  rw [tendsto_iff_toJoin, toJoin_mkBase, MetrizableJoin.tendsto_right_iff_seq]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by simpa [coe_height] using (h1.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2,
      h2⟩
  · have hmul : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 (2 * (0 : ℝ) - 1)) :=
      ((tendsto_const_nhds.mul h1).sub tendsto_const_nhds).congr
        fun k ↦ (toJoin_coord_eq (u k)).symm
    exact ⟨by norm_num at hmul; exact hmul, h2⟩

/-- Sequence-convergence characterization at an interior cylinder point `mkCyl l s` ($s < 1$),
valid for arbitrary `L : Set M`. -/
theorem tendsto_mkCyl_iff_seq {L : Set M} {f : C(L, N)}
    {u : ℕ → PartialMetrizableCylinder L f} {l : L} {s : Set.Ioc (0 : ℝ) 1} (hs : s.val < 1) :
    Tendsto u atTop (𝓝 (mkCyl (L := L) (f := f) l s)) ↔
      Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 s.val) ∧
      Tendsto (fun k ↦ (u k).toJoin.leftProj l.val) atTop (𝓝 l.val) := by
  classical
  rw [tendsto_iff_toJoin, toJoin_mkCyl_of_lt hs, MetrizableJoin.tendsto_mid_iff_seq]
  constructor
  · rintro ⟨h1, h2, -⟩
    have hht : Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 ((2 * s.val - 1 + 1) / 2)) :=
      (h1.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
    exact ⟨by convert hht using 2; ring, h2⟩
  · rintro ⟨h1, h2⟩
    have hcoord : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 (2 * s.val - 1)) :=
      ((tendsto_const_nhds.mul h1).sub tendsto_const_nhds).congr
        fun k ↦ (toJoin_coord_eq (u k)).symm
    have hIoo : ∀ᶠ k in atTop, ((u k).height : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      h1.eventually (isOpen_Ioo.mem_nhds ⟨(mem_Ioc.mp s.property).1, hs⟩)
    let seqL : ℕ → L := fun k ↦
      if hk : (u k).toJoin.leftProj l.val ∈ L then ⟨(u k).toJoin.leftProj l.val, hk⟩ else l
    have hmemL : ∀ᶠ k in atTop, (u k).toJoin.leftProj l.val ∈ L := by
      filter_upwards [hIoo] with k hk
      induction uk : u k using ind with
      | top m => exfalso; rw [uk, height_mkTop, Icc.coe_one] at hk; exact hk.2.ne rfl
      | cyl lk sk _ => rw [leftProj_mkCyl]; exact lk.property
      | base n => exfalso; rw [uk, height_mkBase, Icc.coe_zero] at hk; exact hk.1.ne' rfl
    have hseqL : Tendsto seqL atTop (𝓝 l) := by
      rw [tendsto_subtype_rng]
      refine h2.congr' (hmemL.mono fun k hk ↦ ?_); dsimp only [seqL]; split_ifs; rfl
    refine ⟨hcoord, h2, (f.continuous.continuousAt.tendsto.comp hseqL).congr' ?_⟩
    filter_upwards [hIoo] with k hk; dsimp only [Function.comp_apply]
    induction uk : u k using ind with
    | top m => exfalso; rw [uk, height_mkTop, Icc.coe_one] at hk; exact hk.2.ne rfl
    | cyl lk sk hsk =>
      rw [rightProj_mkCyl_of_lt (f l) hsk]; congr 1; apply Subtype.ext; dsimp only [seqL]
      split_ifs with h
      · dsimp only; rw [uk, leftProj_mkCyl]
      · exfalso; rw [uk, leftProj_mkCyl] at h; exact h lk.property
    | base n => exfalso; rw [uk, height_mkBase, Icc.coe_zero] at hk; exact hk.1.ne' rfl

/-- Closed embedding of the top face `M` into `PartialMetrizableCylinder L f` via `mkTop`. -/
theorem isClosedEmbedding_mkTop {L : Set M} {f : C(L, N)} :
    IsClosedEmbedding (mkTop (L := L) (f := f)) := by
  refine ⟨isEmbedding_toJoin.of_comp_iff.mp MetrizableJoin.isClosedEmbedding_left.isEmbedding, ?_⟩
  have hrange : Set.range (mkTop (L := L) (f := f)) =
      toJoin ⁻¹' Set.range MetrizableJoin.left := by
    ext x; simp only [mem_range, mem_preimage]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm ▸ rfl⟩, fun ⟨m, hm⟩ ↦ ⟨m, toJoin_injective hm⟩⟩
  rw [hrange]; exact MetrizableJoin.isClosed_range_left.preimage isEmbedding_toJoin.continuous

/-- Closed embedding of the base `N` into `PartialMetrizableCylinder L f` via `mkBase`. -/
theorem isClosedEmbedding_mkBase {L : Set M} {f : C(L, N)} :
    IsClosedEmbedding (mkBase (L := L) (f := f)) := by
  refine ⟨isEmbedding_toJoin.of_comp_iff.mp MetrizableJoin.isClosedEmbedding_right.isEmbedding, ?_⟩
  have hrange : Set.range (mkBase (L := L) (f := f)) =
      toJoin ⁻¹' Set.range MetrizableJoin.right := by
    ext x; simp only [mem_range, mem_preimage]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn ▸ rfl⟩, fun ⟨n, hn⟩ ↦ ⟨n, toJoin_injective hn⟩⟩
  rw [hrange]; exact MetrizableJoin.isClosed_range_right.preimage isEmbedding_toJoin.continuous

theorem continuous_mkTop {L : Set M} {f : C(L, N)} :
    Continuous (mkTop (L := L) (f := f)) := isClosedEmbedding_mkTop.continuous

theorem continuous_mkBase {L : Set M} {f : C(L, N)} :
    Continuous (mkBase (L := L) (f := f)) := isClosedEmbedding_mkBase.continuous

omit [MetrizableSpace M] [MetrizableSpace N] in
private lemma inclCylinder_mem (L : Set M) (f : C(L, N)) (x : MetrizableCylinder f) :
    MetrizableJoin.map (Subtype.val : L → M) id x.toJoin ∈ partialMetrizableCylinderSet L f := by
  rw [partialMetrizableCylinderSet_eq_union]; exact Or.inr ⟨x.toJoin, x.toJoin_mem, rfl⟩

/-- Canonical continuous inclusion `MetrizableCylinder f → PartialMetrizableCylinder L f`
induced on ambient joins by `MetrizableJoin.map Subtype.val id`. -/
def inclCylinder (L : Set M) (f : C(L, N)) :
    C(MetrizableCylinder f, PartialMetrizableCylinder L f) :=
  ⟨fun x ↦ ⟨MetrizableJoin.map (Subtype.val : L → M) id x.toJoin, inclCylinder_mem L f x⟩,
    ((MetrizableJoin.continuous_map continuous_subtypeVal continuous_id).comp
      MetrizableCylinder.isEmbedding_toJoin.continuous).subtype_mk _⟩

@[simp] theorem toJoin_inclCylinder (L : Set M) (f : C(L, N)) (x : MetrizableCylinder f) :
    (inclCylinder L f x).toJoin = MetrizableJoin.map (Subtype.val : L → M) id x.toJoin := by rfl

@[simp] theorem inclCylinder_mkTop {L : Set M} {f : C(L, N)} (l : L) :
    inclCylinder L f (MetrizableCylinder.mkTop l) = mkTop l.val := by
  apply ext; rw [toJoin_inclCylinder, MetrizableCylinder.toJoin_mkTop,
    MetrizableJoin.map_left, toJoin_mkTop]

@[simp] theorem inclCylinder_mkBase {L : Set M} {f : C(L, N)} (n : N) :
    inclCylinder L f (MetrizableCylinder.mkBase n) = mkBase n := by
  apply ext; rw [toJoin_inclCylinder, MetrizableCylinder.toJoin_mkBase,
    MetrizableJoin.map_right, id_eq, toJoin_mkBase]

@[simp] theorem inclCylinder_mkCyl {L : Set M} {f : C(L, N)} (l : L) (s : Set.Ioc (0 : ℝ) 1) :
    inclCylinder L f (MetrizableCylinder.mkCyl l s) = mkCyl l s := by
  by_cases hs : s.val = 1
  · rw [MetrizableCylinder.mkCyl_of_eq_one l hs, mkCyl_of_eq_one l hs, inclCylinder_mkTop]
  · have hlt : s.val < 1 := lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs
    apply ext; rw [toJoin_inclCylinder, MetrizableCylinder.toJoin_mkCyl_of_lt hlt,
      MetrizableJoin.map_mid, toJoin_mkCyl_of_lt hlt, id_eq]

@[simp] theorem inclCylinder_mkPair {L : Set M} {f : C(L, N)} (l : L) (s : unitInterval) :
    inclCylinder L f (MetrizableCylinder.mkPair l s) = mkPair l s := by
  by_cases hs : (s : ℝ) = 0
  · have hs0 : s = 0 := Subtype.ext hs; subst hs0; simp
  · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
    rw [MetrizableCylinder.mkPair_of_pos l hspos, mkPair_of_pos l hspos, inclCylinder_mkCyl]

@[simp] theorem height_inclCylinder {L : Set M} {f : C(L, N)} (x : MetrizableCylinder f) :
    (inclCylinder L f x).height = x.height := by
  ext; rw [coe_height, toJoin_inclCylinder,
    MetrizableJoin.coord_map (Subtype.val : L → M) (id : N → N), MetrizableCylinder.coe_height]

/-- Continuity of the full pair map `mkPair : L × unitInterval → PartialMetrizableCylinder L f`. -/
theorem continuous_mkPair {L : Set M} {f : C(L, N)} :
    Continuous (fun p : L × unitInterval ↦ mkPair (L := L) (f := f) p.1 p.2) := by
  have hcomp : (fun p : L × unitInterval ↦ mkPair (L := L) (f := f) p.1 p.2) =
      inclCylinder L f ∘ fun p : L × unitInterval ↦ MetrizableCylinder.mkPair (f := f) p.1 p.2 :=
    funext fun p ↦ (inclCylinder_mkPair (L := L) (f := f) p.1 p.2).symm
  rw [hcomp]
  exact (inclCylinder L f).continuous.comp (MetrizableCylinder.continuous_mkPair (f := f))

/-- For any subset `L : Set M`, `inclCylinder L f` is a topological embedding. -/
theorem isEmbedding_inclCylinder (L : Set M) (f : C(L, N)) :
    IsEmbedding (inclCylinder L f) := by
  have hcomp : toJoin ∘ inclCylinder L f =
      MetrizableJoin.map (Subtype.val : L → M) id ∘ MetrizableCylinder.toJoin := rfl
  refine isEmbedding_toJoin.of_comp_iff.mp ?_; rw [hcomp]
  exact (MetrizableJoin.isEmbedding_map IsEmbedding.subtypeVal IsEmbedding.id).comp
    MetrizableCylinder.isEmbedding_toJoin

/-- When `L` is closed in `M`, `inclCylinder L f` is a closed topological embedding. -/
theorem isClosedEmbedding_inclCylinder {L : Set M} (hL : IsClosed L) (f : C(L, N)) :
    IsClosedEmbedding (inclCylinder L f) := by
  refine ⟨isEmbedding_inclCylinder L f, ?_⟩
  have hclosed : IsClosed (Set.range (MetrizableJoin.map (Subtype.val : L → M) id ∘
      MetrizableCylinder.toJoin (f := f))) :=
    ((MetrizableJoin.isClosedEmbedding_map hL.isClosedEmbedding_subtypeVal
      IsClosedEmbedding.id).comp MetrizableCylinder.isClosedEmbedding_toJoin).isClosed_range
  have hrange : Set.range (inclCylinder L f) =
      toJoin ⁻¹' Set.range (MetrizableJoin.map (Subtype.val : L → M) id ∘
        MetrizableCylinder.toJoin (f := f)) := by
    ext y; simp only [mem_range, mem_preimage, comp_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ (toJoin_inclCylinder L f x).symm⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, toJoin_injective ((toJoin_inclCylinder L f x).trans hx)⟩⟩
  rw [hrange]; exact hclosed.preimage isEmbedding_toJoin.continuous

/-- The top face `Set.range mkTop` and `Set.range (inclCylinder L f)` cover all of
`PartialMetrizableCylinder L f`. -/
theorem range_mkTop_union_range_inclCylinder (L : Set M) (f : C(L, N)) :
    Set.range (mkTop (L := L) (f := f)) ∪ Set.range (inclCylinder L f) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  induction x using ind with
  | top m => exact Or.inl ⟨m, rfl⟩
  | cyl l s _ => exact Or.inr ⟨MetrizableCylinder.mkCyl l s, inclCylinder_mkCyl l s⟩
  | base n => exact Or.inr ⟨MetrizableCylinder.mkBase n, inclCylinder_mkBase n⟩

/-- The intersection of `Set.range mkTop` and `Set.range (inclCylinder L f)` is `mkTop '' L`. -/
theorem range_mkTop_inter_range_inclCylinder (L : Set M) (f : C(L, N)) :
    Set.range (mkTop (L := L) (f := f)) ∩ Set.range (inclCylinder L f) =
      mkTop (L := L) (f := f) '' L := by
  ext y; constructor
  · rintro ⟨⟨m, rfl⟩, ⟨z, hz⟩⟩
    induction z using MetrizableCylinder.ind with
    | cyl l s =>
      rw [inclCylinder_mkCyl] at hz; obtain ⟨rfl, -⟩ := mkCyl_eq_mkTop_iff.mp hz
      exact ⟨l.val, l.property, rfl⟩
    | base n => rw [inclCylinder_mkBase] at hz; exact False.elim (mkTop_ne_mkBase m n hz.symm)
  · rintro ⟨m, hmL, rfl⟩
    exact ⟨⟨m, rfl⟩, ⟨MetrizableCylinder.mkTop ⟨m, hmL⟩, inclCylinder_mkTop ⟨m, hmL⟩⟩⟩

/-- Canonical homotopy in `PartialMetrizableCylinder L f` from the restricted top-face inclusion
`l ↦ mkTop l.1` on `L` to `mkBase ∘ f`, sending `(t, l)` to `mkPair l (σ t)`. -/
def mkTopRestrictHomotopy (L : Set M) (f : C(L, N)) :
    ContinuousMap.Homotopy
      ⟨fun l : L ↦ mkTop (L := L) (f := f) l.val, continuous_mkTop.comp continuous_subtypeVal⟩
      ((⟨mkBase (L := L) (f := f), continuous_mkBase⟩ :
        C(N, PartialMetrizableCylinder L f)).comp f) where
  toFun p := mkPair (L := L) (f := f) p.2 (σ p.1)
  continuous_toFun :=
    continuous_mkPair.comp (continuous_snd.prodMk (continuous_symm.comp continuous_fst))
  map_zero_left l := by dsimp only; rw [symm_zero, mkPair_one]; rfl
  map_one_left l := by dsimp only; rw [symm_one, mkPair_zero]; rfl

@[simp] theorem mkTopRestrictHomotopy_apply (L : Set M) (f : C(L, N)) (p : unitInterval × L) :
    mkTopRestrictHomotopy L f p = mkPair (L := L) (f := f) p.2 (σ p.1) := by rfl

/-- On `L`, the restricted top-face inclusion `l ↦ mkTop l.1` is homotopic to `mkBase ∘ f`. -/
theorem mkTopRestrict_homotopic_mkBase_comp (L : Set M) (f : C(L, N)) :
    (ContinuousMap.mk (fun l : L ↦ mkTop (L := L) (f := f) l.val)
      (continuous_mkTop.comp continuous_subtypeVal)).Homotopic
      ((ContinuousMap.mk (mkBase (L := L) (f := f)) continuous_mkBase).comp f) :=
  ⟨mkTopRestrictHomotopy L f⟩
end Metrizable
end PartialMetrizableCylinder
end Carrier

/-! ### 3. Full-Domain and Closed-Gluing Homeomorphisms -/

/-- Over `Set.univ : Set M`, `partialMetrizableCylinderSet` coincides with
`metrizableCylinderSet f` as subsets of `MetrizableJoin M N`. -/
theorem partialMetrizableCylinderSet_univ {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (f : C(M, N)) :
    partialMetrizableCylinderSet (Set.univ : Set M)
        (f.comp (Homeomorph.Set.univ M).toContinuousMap) =
      metrizableCylinderSet f := by
  ext p; simp only [mem_partialMetrizableCylinderSet_iff, mem_metrizableCylinderSet_iff]
  constructor
  · rintro (⟨m, rfl⟩ | ⟨n, rfl⟩ | ⟨l, s, rfl⟩)
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr (Or.inr ⟨l.val, s, rfl⟩)
  · rintro (⟨n, rfl⟩ | ⟨m, rfl⟩ | ⟨m, s, rfl⟩)
    · exact Or.inr (Or.inl ⟨n, rfl⟩)
    · exact Or.inl ⟨m, rfl⟩
    · exact Or.inr (Or.inr ⟨⟨m, mem_univ m⟩, s, rfl⟩)

namespace PartialMetrizableCylinder
section GluingAndUniv
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- Canonical homeomorphism identifying the partial mapping cylinder over `Set.univ : Set M`
with `MetrizableCylinder f`. -/
def univHomeomorph (f : C(M, N)) :
    PartialMetrizableCylinder (Set.univ : Set M)
        (f.comp (Homeomorph.Set.univ M).toContinuousMap) ≃ₜ
      MetrizableCylinder f where
  toFun x := ⟨x.toJoin, (partialMetrizableCylinderSet_univ f) ▸ x.toJoin_mem⟩
  invFun y := ⟨y.toJoin, (partialMetrizableCylinderSet_univ f).symm ▸ y.toJoin_mem⟩
  left_inv x := ext (MetrizableCylinder.toJoin_def _)
  right_inv y := Subtype.ext (MetrizableCylinder.toJoin_def y)
  continuous_toFun := MetrizableCylinder.isEmbedding_toJoin.continuous_iff.mpr <| by
    have h : (MetrizableCylinder.toJoin (f := f) ∘ fun x :
          PartialMetrizableCylinder (Set.univ : Set M)
            (f.comp (Homeomorph.Set.univ M).toContinuousMap) ↦
          (⟨x.toJoin, (partialMetrizableCylinderSet_univ f) ▸ x.toJoin_mem⟩ :
            MetrizableCylinder f)) = toJoin := funext fun _ ↦ MetrizableCylinder.toJoin_def _
    rw [h]; exact isEmbedding_toJoin.continuous
  continuous_invFun :=
    isEmbedding_toJoin.continuous_iff.mpr MetrizableCylinder.isEmbedding_toJoin.continuous

@[simp] theorem toJoin_univHomeomorph (f : C(M, N))
    (x : PartialMetrizableCylinder (Set.univ : Set M)
      (f.comp (Homeomorph.Set.univ M).toContinuousMap)) :
    (univHomeomorph f x).toJoin = x.toJoin := by
  exact MetrizableCylinder.toJoin_def (univHomeomorph f x)

@[simp] theorem univHomeomorph_mkTop (f : C(M, N)) (m : M) :
    univHomeomorph f (mkTop m) = MetrizableCylinder.mkTop m := by
  apply MetrizableCylinder.ext
  rw [toJoin_univHomeomorph, toJoin_mkTop, MetrizableCylinder.toJoin_mkTop]

@[simp] theorem univHomeomorph_mkBase (f : C(M, N)) (n : N) :
    univHomeomorph f (mkBase n) = MetrizableCylinder.mkBase n := by
  apply MetrizableCylinder.ext
  rw [toJoin_univHomeomorph, toJoin_mkBase, MetrizableCylinder.toJoin_mkBase]

@[simp] theorem univHomeomorph_mkCyl (f : C(M, N)) (l : ↥(Set.univ : Set M))
    (s : Set.Ioc (0 : ℝ) 1) :
    univHomeomorph f (mkCyl l s) = MetrizableCylinder.mkCyl l.val s := by
  by_cases hs : s.val = 1
  · rw [mkCyl_of_eq_one l hs, MetrizableCylinder.mkCyl_of_eq_one l.val hs, univHomeomorph_mkTop]
  · have hlt : s.val < 1 := lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs
    apply MetrizableCylinder.ext
    rw [toJoin_univHomeomorph, toJoin_mkCyl_of_lt hlt, MetrizableCylinder.toJoin_mkCyl_of_lt hlt]
    rfl

@[simp] theorem univHomeomorph_mkPair (f : C(M, N)) (l : ↥(Set.univ : Set M))
    (s : unitInterval) :
    univHomeomorph f (mkPair l s) = MetrizableCylinder.mkPair l.val s := by
  by_cases hs : (s : ℝ) = 0
  · have hs0 : s = 0 := Subtype.ext hs; subst hs0; simp
  · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
    rw [mkPair_of_pos l hspos, MetrizableCylinder.mkPair_of_pos l.val hspos, univHomeomorph_mkCyl]

section ClosedGluingHomeomorph
variable [MetrizableSpace M] [MetrizableSpace N]
private def fromClosedGluing (L : Set M) (f : C(L, N)) :
    C(ClosedGluing (Subtype.val : L → M) (MetrizableCylinder.mkTop (f := f)),
      PartialMetrizableCylinder L f) :=
  ClosedGluing.lift ⟨mkTop (L := L) (f := f), continuous_mkTop⟩ (inclCylinder L f)
    fun l ↦ (inclCylinder_mkTop l).symm

private lemma fromClosedGluing_bijective (L : Set M) (f : C(L, N)) :
    Bijective (fromClosedGluing L f) := by
  have hinl_inr {m : M} {z : MetrizableCylinder f} (h : mkTop m = inclCylinder L f z) :
      (ClosedGluing.inl m :
        ClosedGluing (Subtype.val : L → M) (MetrizableCylinder.mkTop (f := f))) =
        ClosedGluing.inr z := by
    induction z using MetrizableCylinder.ind with
    | cyl l s =>
      rw [inclCylinder_mkCyl] at h; obtain ⟨rfl, hs1⟩ := mkCyl_eq_mkTop_iff.mp h.symm
      rw [MetrizableCylinder.mkCyl_of_eq_one l hs1]; exact ClosedGluing.inl_apply_eq_inr_apply l
    | base n => rw [inclCylinder_mkBase] at h; exact False.elim (mkTop_ne_mkBase m n h)
  refine ⟨fun q₁ q₂ h ↦ ?_, fun y ↦ ?_⟩
  · induction q₁ using ClosedGluing.ind with
    | h₁ m₁ =>
      induction q₂ using ClosedGluing.ind with
      | h₁ m₂ => exact congrArg ClosedGluing.inl (mkTop_inj.mp h)
      | h₂ z₂ => exact hinl_inr h
    | h₂ z₁ =>
      induction q₂ using ClosedGluing.ind with
      | h₁ m₂ => exact (hinl_inr h.symm).symm
      | h₂ z₂ => exact congrArg ClosedGluing.inr ((isEmbedding_inclCylinder L f).injective h)
  · rcases eq_univ_iff_forall.mp (range_mkTop_union_range_inclCylinder L f) y with
      ⟨m, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨ClosedGluing.inl m, rfl⟩
    · exact ⟨ClosedGluing.inr z, rfl⟩

private lemma isClosedMap_fromClosedGluing {L : Set M} (hL : IsClosed L) (f : C(L, N)) :
    IsClosedMap (fromClosedGluing L f) := by
  intro A hA
  have himg : fromClosedGluing L f '' A =
      mkTop (L := L) (f := f) '' (ClosedGluing.inl ⁻¹' A) ∪
        inclCylinder L f '' (ClosedGluing.inr ⁻¹' A) := by
    ext y; simp only [mem_image, mem_union, mem_preimage]; constructor
    · rintro ⟨q, hqA, rfl⟩
      induction q using ClosedGluing.ind with
      | h₁ m => exact Or.inl ⟨m, hqA, rfl⟩
      | h₂ z => exact Or.inr ⟨z, hqA, rfl⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨ClosedGluing.inl m, hm, rfl⟩
      · exact ⟨ClosedGluing.inr z, hz, rfl⟩
  rw [himg]
  exact (isClosedEmbedding_mkTop.isClosedMap _ (hA.preimage ClosedGluing.continuous_inl)).union
    ((isClosedEmbedding_inclCylinder hL f).isClosedMap _
      (hA.preimage ClosedGluing.continuous_inr))

/-- Closed-gluing homeomorphism $M \cup_L M_f \simeq_{\mathrm{top}} MC_M(f)$ when `M` and `N` are
metrizable and `L` is closed in `M`, sending `ClosedGluing.inl m` to `mkTop m` and
`ClosedGluing.inr z` to `inclCylinder L f z`. -/
def closedGluingHomeomorph {L : Set M} (hL : IsClosed L) (f : C(L, N)) :
    ClosedGluing (Subtype.val : L → M) (MetrizableCylinder.mkTop (f := f)) ≃ₜ
      PartialMetrizableCylinder L f :=
  let e := Equiv.ofBijective (fromClosedGluing L f) (fromClosedGluing_bijective L f)
  { e with
    continuous_toFun := (fromClosedGluing L f).continuous
    continuous_invFun := continuous_iff_isClosed.mpr fun A hA ↦ by
      have hpre : e.symm ⁻¹' A = fromClosedGluing L f '' A := by
        ext y; simp only [mem_preimage, mem_image]
        exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
          fun ⟨q, hqA, hqy⟩ ↦ hqy ▸ (e.symm_apply_apply q).symm ▸ hqA⟩
      exact hpre ▸ isClosedMap_fromClosedGluing hL f A hA }

@[simp] theorem closedGluingHomeomorph_inl {L : Set M} (hL : IsClosed L) (f : C(L, N)) (m : M) :
    closedGluingHomeomorph hL f (ClosedGluing.inl m) = mkTop m := by rfl

@[simp] theorem closedGluingHomeomorph_inr {L : Set M} (hL : IsClosed L) (f : C(L, N))
    (z : MetrizableCylinder f) :
    closedGluingHomeomorph hL f (ClosedGluing.inr z) = inclCylinder L f z := by rfl

@[simp] theorem closedGluingHomeomorph_symm_mkTop {L : Set M} (hL : IsClosed L) (f : C(L, N))
    (m : M) : (closedGluingHomeomorph hL f).symm (mkTop m) = ClosedGluing.inl m :=
  (closedGluingHomeomorph hL f).injective (by simp)

@[simp] theorem closedGluingHomeomorph_symm_inclCylinder {L : Set M} (hL : IsClosed L)
    (f : C(L, N)) (z : MetrizableCylinder f) :
    (closedGluingHomeomorph hL f).symm (inclCylinder L f z) = ClosedGluing.inr z :=
  (closedGluingHomeomorph hL f).injective (by simp)

@[simp] theorem closedGluingHomeomorph_symm_mkBase {L : Set M} (hL : IsClosed L) (f : C(L, N))
    (n : N) :
    (closedGluingHomeomorph hL f).symm (mkBase n) =
      ClosedGluing.inr (MetrizableCylinder.mkBase n) := by
  rw [← inclCylinder_mkBase, closedGluingHomeomorph_symm_inclCylinder]

@[simp] theorem closedGluingHomeomorph_symm_mkCyl {L : Set M} (hL : IsClosed L) (f : C(L, N))
    (l : L) (s : Set.Ioc (0 : ℝ) 1) :
    (closedGluingHomeomorph hL f).symm (mkCyl l s) =
      ClosedGluing.inr (MetrizableCylinder.mkCyl l s) := by
  rw [← inclCylinder_mkCyl, closedGluingHomeomorph_symm_inclCylinder]
end ClosedGluingHomeomorph
end GluingAndUniv

/-! ### 4. Subspace Restriction Map and Embeddings -/

section SubspaceRestriction
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
/-- Restriction of `f : C(L, N)` to `Subtype.val ⁻¹' L : Set ↥X` and `↥Y` when
`∀ l : L, l.1 ∈ X → f l ∈ Y`. -/
def restrictSubspace (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y) :
    C(↥(Subtype.val ⁻¹' L : Set ↥X), ↥Y) where
  toFun x := ⟨f ⟨x.val.val, x.property⟩, hfXY ⟨x.val.val, x.property⟩ x.val.property⟩
  continuous_toFun :=
    (f.continuous.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
      fun x ↦ x.property)).subtype_mk _

@[simp] theorem coe_restrictSubspace_apply (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y) (x : ↥(Subtype.val ⁻¹' L : Set ↥X)) :
    (restrictSubspace X Y L f hfXY x : N) = f ⟨x.val.val, x.property⟩ := by rfl

private lemma subspaceMap_mem (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y)
    (w : PartialMetrizableCylinder (Subtype.val ⁻¹' L : Set ↥X) (restrictSubspace X Y L f hfXY)) :
    MetrizableJoin.map (Subtype.val : ↥X → M) (Subtype.val : ↥Y → N) w.toJoin ∈
      partialMetrizableCylinderSet L f := by
  rcases mem_partialMetrizableCylinderSet_iff.mp w.toJoin_mem with
    ⟨x, hx⟩ | ⟨y, hy⟩ | ⟨l, s, hs⟩
  · rw [hx, MetrizableJoin.map_left]
    exact mem_partialMetrizableCylinderSet_iff.mpr (Or.inl ⟨x.val, rfl⟩)
  · rw [hy, MetrizableJoin.map_right]
    exact mem_partialMetrizableCylinderSet_iff.mpr (Or.inr (Or.inl ⟨y.val, rfl⟩))
  · rw [hs, MetrizableJoin.map_mid]
    exact mem_partialMetrizableCylinderSet_iff.mpr (Or.inr
        (Or.inr ⟨⟨l.val.val, l.property⟩, s, rfl⟩))

variable [MetrizableSpace M] [MetrizableSpace N]

/-- Canonical subspace restriction map on partial metrizable mapping cylinders induced on ambient
joins by `MetrizableJoin.map (Subtype.val : ↥X → M) (Subtype.val : ↥Y → N)`. -/
def subspaceMap (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y) :
    C(PartialMetrizableCylinder (Subtype.val ⁻¹' L : Set ↥X) (restrictSubspace X Y L f hfXY),
      PartialMetrizableCylinder L f) :=
  ⟨fun w ↦ ⟨MetrizableJoin.map (Subtype.val : ↥X → M) (Subtype.val : ↥Y → N) w.toJoin,
      subspaceMap_mem X Y L f hfXY w⟩,
    ((MetrizableJoin.continuous_map continuous_subtypeVal continuous_subtypeVal).comp
      isEmbedding_toJoin.continuous).subtype_mk _⟩

@[simp] theorem toJoin_subspaceMap (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y)
    (w : PartialMetrizableCylinder (Subtype.val ⁻¹' L : Set ↥X) (restrictSubspace X Y L f hfXY)) :
    (subspaceMap X Y L f hfXY w).toJoin =
      MetrizableJoin.map (Subtype.val : ↥X → M) (Subtype.val : ↥Y → N) w.toJoin := by rfl

@[simp] theorem subspaceMap_mkTop (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y) (x : ↥X) :
    subspaceMap X Y L f hfXY (mkTop x) = mkTop x.val := by
  apply ext; rw [toJoin_subspaceMap, toJoin_mkTop, MetrizableJoin.map_left, toJoin_mkTop]

@[simp] theorem subspaceMap_mkBase (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y) (y : ↥Y) :
    subspaceMap X Y L f hfXY (mkBase y) = mkBase y.val := by
  apply ext; rw [toJoin_subspaceMap, toJoin_mkBase, MetrizableJoin.map_right, toJoin_mkBase]

@[simp] theorem subspaceMap_mkCyl (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y) (l : ↥(Subtype.val ⁻¹' L : Set ↥X))
    (s : Set.Ioc (0 : ℝ) 1) :
    subspaceMap X Y L f hfXY (mkCyl l s) = mkCyl ⟨l.val.val, l.property⟩ s := by
  by_cases hs : s.val = 1
  · rw [mkCyl_of_eq_one l hs, mkCyl_of_eq_one ⟨l.val.val, l.property⟩ hs, subspaceMap_mkTop]
  · have hlt : s.val < 1 := lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs
    apply ext; rw [toJoin_subspaceMap, toJoin_mkCyl_of_lt hlt, MetrizableJoin.map_mid,
      toJoin_mkCyl_of_lt hlt]; rfl

@[simp] theorem subspaceMap_mkPair (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y) (l : ↥(Subtype.val ⁻¹' L : Set ↥X))
    (s : unitInterval) :
    subspaceMap X Y L f hfXY (mkPair l s) = mkPair ⟨l.val.val, l.property⟩ s := by
  by_cases hs : (s : ℝ) = 0
  · have hs0 : s = 0 := Subtype.ext hs; subst hs0; simp
  · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
    rw [mkPair_of_pos l hspos, mkPair_of_pos ⟨l.val.val, l.property⟩ hspos, subspaceMap_mkCyl]

/-- For any subsets `X ⊆ M`, `Y ⊆ N`, and `L ⊆ M` with `hfXY`, `subspaceMap` is a topological
embedding. -/
theorem isEmbedding_subspaceMap (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y) :
    IsEmbedding (subspaceMap X Y L f hfXY) := by
  have hcomp : toJoin ∘ subspaceMap X Y L f hfXY =
      MetrizableJoin.map (Subtype.val : ↥X → M) (Subtype.val : ↥Y → N) ∘ toJoin := rfl
  refine isEmbedding_toJoin.of_comp_iff.mp ?_
  rw [hcomp]
  exact (MetrizableJoin.isEmbedding_map IsEmbedding.subtypeVal IsEmbedding.subtypeVal).comp
    isEmbedding_toJoin

/-- Explicit characterization of `Set.range (subspaceMap X Y L f hfXY)` in
`PartialMetrizableCylinder L f`. -/
theorem mem_range_subspaceMap_iff (X : Set M) (Y : Set N) (L : Set M) (f : C(L, N))
    (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y) (z : PartialMetrizableCylinder L f) :
    z ∈ Set.range (subspaceMap X Y L f hfXY) ↔
      (∃ x ∈ X, z = mkTop x) ∨ (∃ y ∈ Y, z = mkBase y) ∨
      ∃ (l : L) (s : Set.Ioc (0 : ℝ) 1), l.val ∈ X ∧ z = mkCyl l s := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using ind with
    | top x => exact Or.inl ⟨x.val, x.property, subspaceMap_mkTop X Y L f hfXY x⟩
    | cyl l s _ =>
      exact Or.inr (Or.inr ⟨⟨l.val.val, l.property⟩, s, l.val.property, subspaceMap_mkCyl X Y L f
          hfXY l s⟩)
    | base y => exact Or.inr (Or.inl ⟨y.val, y.property, subspaceMap_mkBase X Y L f hfXY y⟩)
  · rintro (⟨x, hxX, rfl⟩ | ⟨y, hyY, rfl⟩ | ⟨l, s, hlX, rfl⟩)
    · exact ⟨mkTop ⟨x, hxX⟩, subspaceMap_mkTop X Y L f hfXY ⟨x, hxX⟩⟩
    · exact ⟨mkBase ⟨y, hyY⟩, subspaceMap_mkBase X Y L f hfXY ⟨y, hyY⟩⟩
    · exact ⟨mkCyl ⟨⟨l.val, hlX⟩, l.property⟩ s, subspaceMap_mkCyl X Y L f hfXY ⟨⟨l.val, hlX⟩,
        l.property⟩ s⟩

/-- When `X` is closed in `M` and `Y` is closed in `N`, `subspaceMap X Y L f hfXY` is a closed
topological embedding for arbitrary `L : Set M`. -/
theorem isClosedEmbedding_subspaceMap {X : Set M} {Y : Set N} (hX : IsClosed X) (hY : IsClosed Y)
    (L : Set M) (f : C(L, N)) (hfXY : ∀ l : L, l.val ∈ X → f l ∈ Y) :
    IsClosedEmbedding (subspaceMap X Y L f hfXY) := by
  refine ⟨isEmbedding_subspaceMap X Y L f hfXY, ?_⟩
  have hrange : Set.range (subspaceMap X Y L f hfXY) =
      toJoin ⁻¹' Set.range (MetrizableJoin.map (Subtype.val : ↥X → M) (Subtype.val : ↥Y → N)) := by
    ext z; simp only [mem_range, mem_preimage]; refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.toJoin, hw ▸ rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    rcases q with x | ⟨x, t, y⟩ | y
    · rw [MetrizableJoin.map_left] at hq
      exact ⟨mkTop x, (subspaceMap_mkTop X Y L f hfXY x).trans (ext
          ((toJoin_mkTop x.val).trans hq))⟩
    · rw [MetrizableJoin.map_mid] at hq
      induction z using ind with
      | top m => exact False.elim (MetrizableJoin.left_ne_mid m x.val t y.val hq.symm)
      | cyl l s hs =>
        rw [toJoin_mkCyl_of_lt hs, MetrizableJoin.mid_inj] at hq
        exact ⟨mkCyl ⟨⟨l.val, hq.1 ▸ x.property⟩, l.property⟩ s, subspaceMap_mkCyl X Y L f hfXY _ s⟩
      | base n => exact False.elim (MetrizableJoin.right_ne_mid n x.val t y.val hq.symm)
    · rw [MetrizableJoin.map_right] at hq
      exact ⟨mkBase y,
        (subspaceMap_mkBase X Y L f hfXY y).trans (ext ((toJoin_mkBase y.val).trans hq))⟩
  rw [hrange]
  exact (MetrizableJoin.isClosedEmbedding_map hX.isClosedEmbedding_subtypeVal
    hY.isClosedEmbedding_subtypeVal).isClosed_range.preimage isEmbedding_toJoin.continuous

end SubspaceRestriction
end PartialMetrizableCylinder

/-! ### 5. Sharpness and Positive Witnesses -/

section Witnesses

private def iooInvSeq (k : ℕ) : ↥(Set.Ioo (0 : ℝ) 1) :=
  ⟨1 / ((k : ℝ) + 2), by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩⟩

private lemma tendsto_iooInvSeq :
    Tendsto (fun k : ℕ ↦ (iooInvSeq k : ℝ)) atTop (𝓝 (0 : ℝ)) := by
  have h : (fun k : ℕ ↦ (iooInvSeq k : ℝ)) = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    ext k; dsimp [iooInvSeq]; push_cast; ring
  rw [h]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

/-- Sharpness of `IsClosed L` in `isClosed_partialMetrizableCylinderSet`: over the non-closed
open interval `Set.Ioo (0 : ℝ) 1`, `partialMetrizableCylinderSet` is not closed in
`MetrizableJoin ℝ ℝ`. -/
theorem not_isClosed_partialMetrizableCylinderSet_Ioo :
    ¬ IsClosed (partialMetrizableCylinderSet (Set.Ioo (0 : ℝ) 1)
        (ContinuousMap.const _ (0 : ℝ))) := by
  intro hclosed
  let f : C(↥(Set.Ioo (0 : ℝ) 1), ℝ) := ContinuousMap.const _ 0
  let s₀ : Set.Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let u : ℕ → MetrizableJoin ℝ ℝ :=
      fun k ↦ MetrizableJoin.mid (iooInvSeq k).val s₀ (f (iooInvSeq k))
  have hu : ∀ k, u k ∈ partialMetrizableCylinderSet (Set.Ioo (0 : ℝ) 1) f := fun k ↦
    mem_partialMetrizableCylinderSet_iff.mpr (Or.inr (Or.inr ⟨iooInvSeq k, s₀, rfl⟩))
  have hlim : Tendsto u atTop (𝓝 (MetrizableJoin.mid (0 : ℝ) s₀ (0 : ℝ))) := by
    refine MetrizableJoin.tendsto_mid_iff_seq.mpr ⟨?_, ?_, ?_⟩
    · simp only [u, s₀, MetrizableJoin.coord_mid]; exact tendsto_const_nhds
    · simpa [u, MetrizableJoin.leftProj_mid] using tendsto_iooInvSeq
    · simp only [u, f, ContinuousMap.const_apply, MetrizableJoin.rightProj_mid]
      exact tendsto_const_nhds
  rcases mem_partialMetrizableCylinderSet_iff.mp
      (hclosed.mem_of_tendsto hlim (Eventually.of_forall hu)) with ⟨m, hm⟩ | ⟨n, hn⟩ | ⟨l, s, hl⟩
  · exact MetrizableJoin.left_ne_mid m 0 s₀ 0 hm.symm
  · exact MetrizableJoin.right_ne_mid n 0 s₀ 0 hn.symm
  · exact (mem_Ioo.mp l.property).1.ne (MetrizableJoin.mid_inj.mp hl).1

/-- Sharpness of `IsClosed L` in `isClosedEmbedding_inclCylinder`: over `Set.Ioo (0 : ℝ) 1`,
`inclCylinder` is a topological embedding that is not a closed embedding. -/
theorem not_isClosedEmbedding_inclCylinder_Ioo :
    ¬ IsClosedEmbedding (PartialMetrizableCylinder.inclCylinder (Set.Ioo (0 : ℝ) 1)
        (ContinuousMap.const _ (0 : ℝ))) := by
  intro hce
  let L : Set ℝ := Set.Ioo (0 : ℝ) 1
  let f : C(L, ℝ) := ContinuousMap.const L 0
  let u : ℕ → PartialMetrizableCylinder L f := fun k ↦
    PartialMetrizableCylinder.inclCylinder L f (MetrizableCylinder.mkTop (iooInvSeq k))
  have hlim : Tendsto u atTop (𝓝 (PartialMetrizableCylinder.mkTop (L := L) (f := f) 0)) := by
    refine PartialMetrizableCylinder.tendsto_mkTop_iff_seq.mpr ⟨?_, ?_⟩
    · simp only [u, PartialMetrizableCylinder.inclCylinder_mkTop,
        PartialMetrizableCylinder.height_mkTop, Icc.coe_one]
      exact tendsto_const_nhds
    · simpa [u] using tendsto_iooInvSeq
  have hmem : PartialMetrizableCylinder.mkTop (L := L) (f := f) 0 ∈
      Set.range (PartialMetrizableCylinder.mkTop (L := L) (f := f)) ∩
        Set.range (PartialMetrizableCylinder.inclCylinder L f) :=
    ⟨⟨0, rfl⟩, hce.isClosed_range.mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ mem_range_self _)⟩
  rw [PartialMetrizableCylinder.range_mkTop_inter_range_inclCylinder] at hmem
  rcases hmem with ⟨m, hmL, hm0⟩
  exact (mem_Ioo.mp hmL).1.ne' (PartialMetrizableCylinder.mkTop_inj.mp hm0)

/-- Closedness of `partialMetrizableCylinderSet` for the closed singleton `{(0 : ℝ)}` in `ℝ`. -/
theorem isClosed_partialMetrizableCylinderSet_singleton_zero :
    IsClosed (partialMetrizableCylinderSet ({(0 : ℝ)} : Set ℝ)
      ⟨Subtype.val, continuous_subtypeVal⟩) :=
  isClosed_partialMetrizableCylinderSet isClosed_singleton _

/-- Metrizability of the partial mapping cylinder over `{(0 : ℝ)}` in `ℝ`. -/
theorem metrizableSpace_partialCylinder_singleton_zero :
    MetrizableSpace (PartialMetrizableCylinder ({(0 : ℝ)} : Set ℝ)
      ⟨Subtype.val, continuous_subtypeVal⟩) := inferInstance

/-- Concrete closed-gluing homeomorphism witness for the closed singleton `{(0 : ℝ)}` in `ℝ`. -/
@[expose] def singletonZeroPartialCylinderGluingHomeomorph :
    ClosedGluing (Subtype.val : ↥({(0 : ℝ)} : Set ℝ) → ℝ)
        (MetrizableCylinder.mkTop
          (f := (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥({(0 : ℝ)} : Set ℝ), ℝ)))) ≃ₜ
      PartialMetrizableCylinder ({(0 : ℝ)} : Set ℝ) ⟨Subtype.val, continuous_subtypeVal⟩ :=
  PartialMetrizableCylinder.closedGluingHomeomorph isClosed_singleton _

end Witnesses
end TopologicalSpace
