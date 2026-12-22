module

public import PaperLib.Topology.Metrizable.Join
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Homotopy.MappingCylinder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Metrizable Mapping Cylinders: Topology, Embeddings, and Functoriality

This module develops Melikhov's metrizable mapping cylinder `TopologicalSpace.MetrizableCylinder`
for a continuous map `f : C(M, N)` as a canonical subspace of the metrizable join $M \star N$,
under standard Lean axioms: closedness in $M \star N$ and metrizability, structural inclusions
(`mkTop`, `mkBase`, `mkCyl`, `mkPair`, `cylOpen`, `cylInterior`), continuous height and base
projection, sequence-convergence criteria, closed and open embeddings, compact agreement with
`TauCeti.MappingCylinder f`, functoriality preserving embeddings and closed embeddings, the
canonical homotopy `mkTopHomotopy f`, and compact and noncompact witnesses.

## Main declarations

- `TopologicalSpace.metrizableCylinderSet`, `TopologicalSpace.MetrizableCylinder`:
  canonical subset of `MetrizableJoin M N` and metrizable mapping cylinder type.
- `TopologicalSpace.isClosed_metrizableCylinderSet`,
  `TopologicalSpace.MetrizableCylinder.instMetrizableSpace`: closedness and metrizability.
- `TopologicalSpace.MetrizableCylinder.mkTop`, `TopologicalSpace.MetrizableCylinder.mkBase`,
  `TopologicalSpace.MetrizableCylinder.mkCyl`, `TopologicalSpace.MetrizableCylinder.mkPair`,
  `TopologicalSpace.MetrizableCylinder.height`, `TopologicalSpace.MetrizableCylinder.proj`:
  structural inclusions, height coordinate, and base projection.
- `TopologicalSpace.MetrizableCylinder.tendsto_mkTop_iff_seq`,
  `TopologicalSpace.MetrizableCylinder.tendsto_mkBase_iff_seq`,
  `TopologicalSpace.MetrizableCylinder.tendsto_mkCyl_iff_seq`: sequence-convergence criteria.
- `TopologicalSpace.MetrizableCylinder.isClosedEmbedding_mkTop`,
  `TopologicalSpace.MetrizableCylinder.isClosedEmbedding_mkBase`,
  `TopologicalSpace.MetrizableCylinder.isOpenEmbedding_cylOpen`,
  `TopologicalSpace.MetrizableCylinder.isOpenEmbedding_cylInterior`: canonical embeddings.
- `TopologicalSpace.MetrizableCylinder.fromTauCeti`,
  `TopologicalSpace.MetrizableCylinder.toTauCetiHomeomorph`,
  `TopologicalSpace.MetrizableCylinder.map`, `TopologicalSpace.MetrizableCylinder.mkTopHomotopy`,
  `TopologicalSpace.MetrizableCylinder.mkTop_homotopic_mkBase_comp`: comparison, functoriality,
  and top-to-base homotopy.

## References

* Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*,
  arXiv:2311.11624 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter Function Set Topology unitInterval
universe u v u' v'

namespace TopologicalSpace

/-! ### 1. Metrizable Mapping Cylinder Carrier, Convergence, and Embeddings -/

section CylinderCarrier
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- Canonical subset of `MetrizableJoin M N` realizing the metrizable mapping cylinder of
`f : C(M, N)`: the union of `Set.range MetrizableJoin.right` with the image of
`M × Set.Ioc (0 : ℝ) 1` identifying `(m, 1)` with `left m` and `(m, s)` ($s \in (0, 1)$) with
`mid m (2s - 1) (f m)`. -/
def metrizableCylinderSet (f : C(M, N)) : Set (MetrizableJoin M N) :=
  Set.range (MetrizableJoin.right : N → MetrizableJoin M N) ∪
    (fun p : M × Set.Ioc (0 : ℝ) 1 ↦
      if h : p.2.val = 1 then MetrizableJoin.left p.1
      else MetrizableJoin.mid p.1
        ⟨2 * p.2.val - 1, ⟨by linarith [(mem_Ioc.mp p.2.property).1],
          by linarith [lt_of_le_of_ne (mem_Ioc.mp p.2.property).2 h]⟩⟩ (f p.1)) '' Set.univ

/-- Definitional unfolding of `metrizableCylinderSet`. -/
theorem metrizableCylinderSet_def (f : C(M, N)) :
    metrizableCylinderSet f =
      Set.range (MetrizableJoin.right : N → MetrizableJoin M N) ∪
        (fun p : M × Set.Ioc (0 : ℝ) 1 ↦
          if h : p.2.val = 1 then MetrizableJoin.left p.1
          else MetrizableJoin.mid p.1
            ⟨2 * p.2.val - 1, ⟨by linarith [(mem_Ioc.mp p.2.property).1],
              by linarith [lt_of_le_of_ne (mem_Ioc.mp p.2.property).2 h]⟩⟩
                  (f p.1)) '' Set.univ := by rfl

/-- Membership characterization in `metrizableCylinderSet f`. -/
@[simp] theorem mem_metrizableCylinderSet_iff {f : C(M, N)} {p : MetrizableJoin M N} :
    p ∈ metrizableCylinderSet f ↔
      (∃ n, p = MetrizableJoin.right n) ∨ (∃ m, p = MetrizableJoin.left m) ∨
      ∃ (m : M) (s : Set.Ioo (-1 : ℝ) 1), p = MetrizableJoin.mid m s (f m) := by
  constructor
  · rintro (⟨n, rfl⟩ | ⟨⟨m, s⟩, -, rfl⟩)
    · exact Or.inl ⟨n, rfl⟩
    · by_cases hs : s.val = 1
      · exact Or.inr (Or.inl ⟨m, dite_eq_left hs⟩)
      · exact Or.inr (Or.inr ⟨m, _, dite_eq_right hs⟩)
  · rintro (⟨n, rfl⟩ | ⟨m, rfl⟩ | ⟨m, s, rfl⟩)
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨(m, ⟨1, zero_lt_one, le_rfl⟩), mem_univ _, dite_eq_left rfl⟩
    · have hs_mem : (s.val + 1) / 2 ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨by linarith [(mem_Ioo.mp s.property).1], by linarith [(mem_Ioo.mp s.property).2]⟩
      have hs_ne : ((⟨(s.val + 1) / 2, hs_mem⟩ : Set.Ioc (0 : ℝ) 1) : ℝ) ≠ 1 := by
        dsimp; linarith [(mem_Ioo.mp s.property).2]
      refine Or.inr ⟨(m, ⟨(s.val + 1) / 2, hs_mem⟩), mem_univ _, ?_⟩
      dsimp only; rw [dite_eq_right hs_ne]; congr 1; ext; dsimp; ring

/-- The subset `metrizableCylinderSet f` is closed in `MetrizableJoin M N` for metrizable `M`
and `N`. -/
theorem isClosed_metrizableCylinderSet [MetrizableSpace M] [MetrizableSpace N] (f : C(M, N)) :
    IsClosed (metrizableCylinderSet f) := by
  refine IsSeqClosed.isClosed fun u p hu hup ↦ ?_
  rcases p with m | ⟨m, s, n⟩ | n
  · exact mem_metrizableCylinderSet_iff.mpr (Or.inr (Or.inl ⟨m, rfl⟩))
  · have hseq := MetrizableJoin.tendsto_mid_iff_seq.mp hup
    have hIoo : ∀ᶠ k in atTop, (u k).coord ∈ Set.Ioo (-1 : ℝ) 1 :=
      hseq.1 (isOpen_Ioo.mem_nhds s.property)
    have hfn : ∀ᶠ k in atTop, f ((u k).leftProj m) = (u k).rightProj n := by
      filter_upwards [hIoo] with k hk
      rcases mem_metrizableCylinderSet_iff.mp (hu k) with ⟨n', hn'⟩ | ⟨m', hm'⟩ | ⟨m', s', hs'⟩
      · exfalso; rw [hn', MetrizableJoin.coord_right] at hk; linarith [(mem_Ioo.mp hk).1]
      · exfalso; rw [hm', MetrizableJoin.coord_left] at hk; linarith [(mem_Ioo.mp hk).2]
      · rw [hs', MetrizableJoin.leftProj_mid, MetrizableJoin.rightProj_mid]
    have hfn_eq : f m = n := tendsto_nhds_unique
      (f.continuous.continuousAt.tendsto.comp hseq.2.1)
      (hseq.2.2.congr' (hfn.mono fun _ h ↦ h.symm))
    subst hfn_eq; exact mem_metrizableCylinderSet_iff.mpr (Or.inr (Or.inr ⟨m, s, rfl⟩))
  · exact mem_metrizableCylinderSet_iff.mpr (Or.inl ⟨n, rfl⟩)

/-- Melikhov's **metrizable mapping cylinder** of `f : C(M, N)`, realized as the canonical
subspace `metrizableCylinderSet f` of `MetrizableJoin M N`. -/
@[expose] def MetrizableCylinder (f : C(M, N)) : Type max u v :=
  { p : MetrizableJoin M N // p ∈ metrizableCylinderSet f }

namespace MetrizableCylinder

/-- Subspace topology on `MetrizableCylinder f` inherited from `MetrizableJoin M N`. -/
@[no_expose] instance instTopologicalSpace {f : C(M, N)} :
    TopologicalSpace (MetrizableCylinder f) :=
  inferInstanceAs (TopologicalSpace { p : MetrizableJoin M N // p ∈ metrizableCylinderSet f })

/-- Metrizability of `MetrizableCylinder f` when `M` and `N` are metrizable. -/
instance instMetrizableSpace [MetrizableSpace M] [MetrizableSpace N] {f : C(M, N)} :
    MetrizableSpace (MetrizableCylinder f) :=
  inferInstanceAs (MetrizableSpace { p : MetrizableJoin M N // p ∈ metrizableCylinderSet f })

/-- Canonical inclusion of `MetrizableCylinder f` into the ambient join `MetrizableJoin M N`. -/
def toJoin {f : C(M, N)} (x : MetrizableCylinder f) : MetrizableJoin M N := x.val

/-- Definitional unfolding of `toJoin` as the subtype coercion. -/
theorem toJoin_def {f : C(M, N)} (x : MetrizableCylinder f) : x.toJoin = x.val := by rfl

/-- Every point of `MetrizableCylinder f` maps into `metrizableCylinderSet f`. -/
theorem toJoin_mem {f : C(M, N)} (x : MetrizableCylinder f) :
    x.toJoin ∈ metrizableCylinderSet f := by exact x.property

/-- Extensionality for points of `MetrizableCylinder f` via `toJoin`. -/
@[ext] theorem ext {f : C(M, N)} {x y : MetrizableCylinder f} (h : x.toJoin = y.toJoin) :
    x = y := by exact Subtype.ext h

/-- Injectivity of `toJoin`. -/
theorem toJoin_injective {f : C(M, N)} : Injective (toJoin (f := f)) := by
  exact Subtype.val_injective

/-- `toJoin` is a topological embedding. -/
theorem isEmbedding_toJoin {f : C(M, N)} : IsEmbedding (toJoin (f := f)) := by
  exact IsEmbedding.subtypeVal

/-- `toJoin` is a closed topological embedding when `M` and `N` are metrizable. -/
theorem isClosedEmbedding_toJoin [MetrizableSpace M] [MetrizableSpace N] {f : C(M, N)} :
    IsClosedEmbedding (toJoin (f := f)) :=
  (isClosed_metrizableCylinderSet f).isClosedEmbedding_subtypeVal

/-- Top-face inclusion $M \hookrightarrow M_f$ sending $m$ to $[m]_M$ at height $1$. -/
def mkTop {f : C(M, N)} (m : M) : MetrizableCylinder f :=
  ⟨MetrizableJoin.left m, mem_metrizableCylinderSet_iff.mpr (Or.inr (Or.inl ⟨m, rfl⟩))⟩

/-- Base inclusion $N \hookrightarrow M_f$ sending $n$ to $[n]_N$ at height $0$. -/
def mkBase {f : C(M, N)} (n : N) : MetrizableCylinder f :=
  ⟨MetrizableJoin.right n, mem_metrizableCylinderSet_iff.mpr (Or.inl ⟨n, rfl⟩)⟩

/-- Half-open cylinder map $M \times (0, 1] \to M_f$. -/
def mkCyl {f : C(M, N)} (m : M) (s : Set.Ioc (0 : ℝ) 1) : MetrizableCylinder f :=
  ⟨if h : s.val = 1 then MetrizableJoin.left m
    else MetrizableJoin.mid m
      ⟨2 * s.val - 1, ⟨by linarith [(mem_Ioc.mp s.property).1],
        by linarith [lt_of_le_of_ne (mem_Ioc.mp s.property).2 h]⟩⟩ (f m),
    Or.inr ⟨(m, s), mem_univ _, rfl⟩⟩

/-- Full cylinder-pair map $M \times [0, 1] \to M_f$ sending $(m, 0)$ to `mkBase (f m)` and
$(m, s)$ ($s > 0$) to `mkCyl m s`. -/
def mkPair {f : C(M, N)} (m : M) (s : unitInterval) : MetrizableCylinder f :=
  if h : (s : ℝ) = 0 then mkBase (f := f) (f m)
  else mkCyl (f := f) m ⟨s.val, lt_of_le_of_ne s.property.1 (Ne.symm h), s.property.2⟩

@[simp] theorem toJoin_mkTop {f : C(M, N)} (m : M) :
    (mkTop (f := f) m).toJoin = MetrizableJoin.left m := by rfl

@[simp] theorem toJoin_mkBase {f : C(M, N)} (n : N) :
    (mkBase (f := f) n).toJoin = MetrizableJoin.right n := by rfl

/-- Join representation of an interior cylinder point `mkCyl m s` for `s < 1`. -/
theorem toJoin_mkCyl_of_lt {f : C(M, N)} {m : M} {s : Set.Ioc (0 : ℝ) 1} (hs : s.val < 1) :
    (mkCyl (f := f) m s).toJoin =
      MetrizableJoin.mid m ⟨2 * s.val -
          1, ⟨by linarith [(mem_Ioc.mp s.property).1], by linarith⟩⟩ (f m) :=
  dite_eq_right hs.ne

@[simp] theorem mkCyl_one {f : C(M, N)} (m : M) :
    mkCyl (f := f) m ⟨1, zero_lt_one, le_rfl⟩ = mkTop m := ext (dite_eq_left rfl)

/-- At height `s = 1`, `mkCyl m s` agrees with `mkTop m`. -/
theorem mkCyl_of_eq_one {f : C(M, N)} (m : M) {s : Set.Ioc (0 : ℝ) 1} (hs : s.val = 1) :
    mkCyl (f := f) m s = mkTop m := ext (dite_eq_left hs)

@[simp] theorem mkPair_zero {f : C(M, N)} (m : M) :
    mkPair (f := f) m 0 = mkBase (f m) := dite_eq_left rfl

/-- For positive height `0 < s`, `mkPair m s` agrees with `mkCyl m s`. -/
theorem mkPair_of_pos {f : C(M, N)} (m : M) {s : unitInterval} (hs : 0 < (s : ℝ)) :
    mkPair (f := f) m s = mkCyl m ⟨s.val, hs, s.property.2⟩ := dite_eq_right hs.ne'

@[simp] theorem mkPair_one {f : C(M, N)} (m : M) :
    mkPair (f := f) m 1 = mkTop m := (mkPair_of_pos m zero_lt_one).trans (mkCyl_one m)

@[simp] theorem mkTop_inj {f : C(M, N)} {m₁ m₂ : M} :
    mkTop (f := f) m₁ = mkTop m₂ ↔ m₁ = m₂ :=
  ⟨fun h ↦ MetrizableJoin.left_inj.mp (congrArg toJoin h), congrArg mkTop⟩

@[simp] theorem mkBase_inj {f : C(M, N)} {n₁ n₂ : N} :
    mkBase (f := f) n₁ = mkBase n₂ ↔ n₁ = n₂ :=
  ⟨fun h ↦ MetrizableJoin.right_inj.mp (congrArg toJoin h), congrArg mkBase⟩

@[simp] theorem mkTop_ne_mkBase {f : C(M, N)} (m : M) (n : N) :
    mkTop (f := f) m ≠ mkBase n :=
  fun h ↦ MetrizableJoin.left_ne_right m n (congrArg toJoin h)

@[simp] theorem mkCyl_ne_mkBase {f : C(M, N)} (m : M) (s : Set.Ioc (0 : ℝ) 1) (n : N) :
    mkCyl (f := f) m s ≠ mkBase n := by
  intro h
  have h' := congrArg toJoin h
  by_cases hs : s.val = 1
  · rw [congrArg toJoin (mkCyl_of_eq_one m hs), toJoin_mkTop, toJoin_mkBase] at h'
    exact MetrizableJoin.left_ne_right m n h'
  · rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs), toJoin_mkBase] at h'
    exact MetrizableJoin.right_ne_mid n m _ (f m) h'.symm

@[simp] theorem mkCyl_eq_mkTop_iff {f : C(M, N)} {m₁ m₂ : M} {s : Set.Ioc (0 : ℝ) 1} :
    mkCyl (f := f) m₁ s = mkTop m₂ ↔ m₁ = m₂ ∧ s.val = 1 := by
  constructor
  · intro h
    by_cases hs : s.val = 1
    · rw [mkCyl_of_eq_one m₁ hs, mkTop_inj] at h; exact ⟨h, hs⟩
    · have h' := congrArg toJoin h
      rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs), toJoin_mkTop] at h'
      exact False.elim (MetrizableJoin.left_ne_mid m₂ m₁ _ (f m₁) h'.symm)
  · rintro ⟨rfl, hs⟩; exact mkCyl_of_eq_one m₁ hs

@[simp] theorem mkCyl_inj {f : C(M, N)} {m₁ m₂ : M} {s₁ s₂ : Set.Ioc (0 : ℝ) 1} :
    mkCyl (f := f) m₁ s₁ = mkCyl m₂ s₂ ↔ m₁ = m₂ ∧ s₁ = s₂ := by
  constructor
  · intro h
    by_cases h1 : s₁.val = 1
    · rw [mkCyl_of_eq_one m₁ h1, eq_comm, mkCyl_eq_mkTop_iff] at h
      exact ⟨h.1.symm, Subtype.ext (h1.trans h.2.symm)⟩
    · by_cases h2 : s₂.val = 1
      · rw [mkCyl_of_eq_one m₂ h2, mkCyl_eq_mkTop_iff] at h; exact False.elim (h1 h.2)
      · have hj := congrArg toJoin h
        rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s₁.property).2 h1),
          toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s₂.property).2 h2),
          MetrizableJoin.mid_inj] at hj
        have hs : s₁.val = s₂.val := by
          have := congrArg Subtype.val hj.2.1; dsimp at this; linarith
        exact ⟨hj.1, Subtype.ext hs⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Induction principle on `MetrizableCylinder f`: every point is either `mkCyl m s`
($s \in (0, 1]$) or `mkBase n`. -/
@[elab_as_elim]
theorem ind {f : C(M, N)} {motive : MetrizableCylinder f → Prop}
    (cyl : ∀ (m : M) (s : Set.Ioc (0 : ℝ) 1), motive (mkCyl (f := f) m s))
    (base : ∀ n : N, motive (mkBase (f := f) n)) (x : MetrizableCylinder f) : motive x := by
  rcases mem_metrizableCylinderSet_iff.mp x.toJoin_mem with ⟨n, hn⟩ | ⟨m, hm⟩ | ⟨m, s, hs⟩
  · convert base n using 1; exact ext hn
  · convert cyl m ⟨1, zero_lt_one, le_rfl⟩ using 1
    exact (ext (hm.trans (toJoin_mkTop (f := f) m).symm)).trans (mkCyl_one m).symm
  · have hs_mem : (s.val + 1) / 2 ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨by linarith [(mem_Ioo.mp s.property).1], by linarith [(mem_Ioo.mp s.property).2]⟩
    have hlt : ((⟨(s.val + 1) / 2, hs_mem⟩ : Set.Ioc (0 : ℝ) 1) : ℝ) < 1 := by
      dsimp; linarith [(mem_Ioo.mp s.property).2]
    convert cyl m ⟨(s.val + 1) / 2, hs_mem⟩ using 1
    refine ext (hs.trans ?_)
    rw [toJoin_mkCyl_of_lt hlt]; congr 1; ext; dsimp; ring

/-- Left-factor projection of a cylinder point `mkCyl m s` in the ambient join. -/
@[simp] theorem leftProj_mkCyl {f : C(M, N)} (m₀ m : M) (s : Set.Ioc (0 : ℝ) 1) :
    (mkCyl (f := f) m s).toJoin.leftProj m₀ = m := by
  by_cases hs : s.val = 1
  · rw [mkCyl_of_eq_one m hs, toJoin_mkTop, MetrizableJoin.leftProj_left]
  · rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne
      (mem_Ioc.mp s.property).2 hs), MetrizableJoin.leftProj_mid]

/-- Every point outside `Set.range mkBase` is of the form `mkCyl m s`. -/
theorem exists_mkCyl_of_notMem_range_mkBase {f : C(M, N)} {x : MetrizableCylinder f}
    (hx : x ∉ Set.range (mkBase (f := f))) : ∃ m s, x = mkCyl m s := by
  induction x using ind with
  | cyl m s => exact ⟨m, s, rfl⟩
  | base n => exact False.elim (hx ⟨n, rfl⟩)

/-- Height coordinate in `[0, 1]` of a point in `MetrizableCylinder f`. -/
def height {f : C(M, N)} (x : MetrizableCylinder f) : unitInterval :=
  ⟨(x.toJoin.coord + 1) / 2,
    Set.mem_Icc.mpr ⟨by linarith [x.toJoin.neg_one_le_coord],
      by linarith [x.toJoin.coord_le_one]⟩⟩

/-- Real coercion of `height` in terms of `MetrizableJoin.coord`. -/
theorem coe_height {f : C(M, N)} (x : MetrizableCylinder f) :
    (x.height : ℝ) = (x.toJoin.coord + 1) / 2 := by rfl

private lemma toJoin_coord_eq {f : C(M, N)} (x : MetrizableCylinder f) :
    x.toJoin.coord = 2 * (x.height : ℝ) - 1 := by rw [coe_height]; ring

@[simp] theorem height_mkTop {f : C(M, N)} (m : M) : (mkTop (f := f) m).height = 1 := by
  ext; simp [coe_height]

@[simp] theorem height_mkBase {f : C(M, N)} (n : N) : (mkBase (f := f) n).height = 0 := by
  ext; simp [coe_height]

@[simp] theorem height_mkCyl {f : C(M, N)} (m : M) (s : Set.Ioc (0 : ℝ) 1) :
    ((mkCyl (f := f) m s).height : ℝ) = s.val := by
  by_cases hs : s.val = 1
  · rw [mkCyl_of_eq_one m hs, height_mkTop, Icc.coe_one, hs]
  · rw [coe_height, toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs),
      MetrizableJoin.coord_mid]; ring

@[simp] theorem height_mkPair {f : C(M, N)} (m : M) (s : unitInterval) :
    (mkPair (f := f) m s).height = s := by
  by_cases hs : (s : ℝ) = 0
  · have hs0 : s = 0 := Subtype.ext hs; subst hs0; simp
  · rw [mkPair_of_pos m (lt_of_le_of_ne s.property.1 (Ne.symm hs))]; ext; exact height_mkCyl m _

/-- A point has height `0` if and only if it lies in `Set.range mkBase`. -/
theorem height_eq_zero_iff {f : C(M, N)} (x : MetrizableCylinder f) :
    x.height = 0 ↔ x ∈ Set.range (mkBase (f := f)) := by
  induction x using ind with
  | cyl m s =>
    refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ False.elim (mkCyl_ne_mkBase m s n hn.symm)⟩
    have hs0 : s.val = 0 := by simpa [height_mkCyl] using congrArg Subtype.val h
    exact False.elim ((mem_Ioc.mp s.property).1.ne' hs0)
  | base n => simp

/-- A point has height `1` if and only if it lies in `Set.range mkTop`. -/
theorem height_eq_one_iff {f : C(M, N)} (x : MetrizableCylinder f) :
    x.height = 1 ↔ x ∈ Set.range (mkTop (f := f)) := by
  induction x using ind with
  | cyl m s =>
    refine ⟨fun h ↦ ?_, fun ⟨m', hm⟩ ↦ by rw [← hm, height_mkTop]⟩
    have hs1 : s.val = 1 := by simpa [height_mkCyl] using congrArg Subtype.val h
    exact ⟨m, (mkCyl_of_eq_one m hs1).symm⟩
  | base n => simp

/-- Half-open cylinder inclusion $M \times (0, 1] \to M_f$. -/
def cylOpen (f : C(M, N)) (p : M × Set.Ioc (0 : ℝ) 1) : MetrizableCylinder f :=
  mkCyl (f := f) p.1 p.2

@[simp] theorem cylOpen_apply {f : C(M, N)} (p : M × Set.Ioc (0 : ℝ) 1) :
    cylOpen f p = mkCyl (f := f) p.1 p.2 := by rfl

/-- Range of `cylOpen f` is the complement of `Set.range (mkBase (f := f))`. -/
theorem range_cylOpen (f : C(M, N)) :
    Set.range (cylOpen f) = (Set.range (mkBase (f := f)))ᶜ := by
  ext x; induction x using ind with
  | cyl m s =>
    rw [mem_compl_iff, mem_range, mem_range, not_exists]
    exact ⟨fun _ n hn ↦ mkCyl_ne_mkBase m s n hn.symm, fun _ ↦ ⟨(m, s), rfl⟩⟩
  | base n =>
    rw [mem_compl_iff, mem_range, mem_range, not_exists]
    exact ⟨fun ⟨⟨m, s⟩, h⟩ ↦ False.elim (mkCyl_ne_mkBase m s n h), fun h ↦ False.elim (h n rfl)⟩

/-- Interior cylinder inclusion $M \times (0, 1) \to M_f$. -/
def cylInterior (f : C(M, N)) (p : M × Set.Ioo (0 : ℝ) 1) : MetrizableCylinder f :=
  mkCyl (f := f) p.1 ⟨p.2.val, (mem_Ioo.mp p.2.property).1, (mem_Ioo.mp p.2.property).2.le⟩

@[simp] theorem cylInterior_apply {f : C(M, N)} (p : M × Set.Ioo (0 : ℝ) 1) :
    cylInterior f p =
      mkCyl (f := f) p.1 ⟨p.2.val, (mem_Ioo.mp p.2.property).1,
          (mem_Ioo.mp p.2.property).2.le⟩ := by rfl

private def projFun (f : C(M, N)) (x : MetrizableCylinder f) : N :=
  match x.toJoin with
  | MetrizableJoin.left m => f m
  | MetrizableJoin.mid _ _ n => n
  | MetrizableJoin.right n => n

@[simp] private lemma projFun_mkTop {f : C(M, N)} (m : M) : projFun f (mkTop m) = f m := rfl

@[simp] private lemma projFun_mkBase {f : C(M, N)} (n : N) : projFun f (mkBase n) = n := rfl

@[simp] private lemma projFun_mkCyl {f : C(M, N)} (m : M) (s : Set.Ioc (0 : ℝ) 1) :
    projFun f (mkCyl m s) = f m := by
  by_cases hs : s.val = 1
  · rw [mkCyl_of_eq_one m hs, projFun_mkTop]
  · dsimp [projFun]; rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs)]

@[simp] private lemma projFun_mkPair {f : C(M, N)} (m : M) (s : unitInterval) :
    projFun f (mkPair m s) = f m := by
  by_cases hs : (s : ℝ) = 0
  · have hs0 : s = 0 := Subtype.ext hs; rw [hs0, mkPair_zero, projFun_mkBase]
  · rw [mkPair_of_pos m (lt_of_le_of_ne s.property.1 (Ne.symm hs)), projFun_mkCyl]

private lemma projFun_eq_rightProj {f : C(M, N)} (n₀ : N) {x : MetrizableCylinder f}
    (hx : (x.height : ℝ) < 1) : projFun f x = x.toJoin.rightProj n₀ := by
  induction x using ind with
  | cyl m s =>
    rw [height_mkCyl] at hx
    rw [projFun_mkCyl, toJoin_mkCyl_of_lt hx, MetrizableJoin.rightProj_mid]
  | base n => rw [projFun_mkBase, toJoin_mkBase, MetrizableJoin.rightProj_right]

section SequenceAndProjection

variable [MetrizableSpace M] [MetrizableSpace N]

omit [MetrizableSpace M] [MetrizableSpace N] in
private lemma tendsto_iff_toJoin {f : C(M, N)} {u : ℕ → MetrizableCylinder f}
    {x : MetrizableCylinder f} :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun k ↦ (u k).toJoin) atTop (𝓝 x.toJoin) :=
  isEmbedding_toJoin.tendsto_nhds_iff

/-- Continuous projection `proj f : C(MetrizableCylinder f, N)` collapsing the cylinder onto the
base along `f`. -/
def proj (f : C(M, N)) : C(MetrizableCylinder f, N) where
  toFun := projFun f
  continuous_toFun := by
    refine SeqContinuous.continuous fun u x hux ↦ ?_
    have hjoin := tendsto_iff_toJoin.mp hux
    induction x using ind with
    | cyl m s =>
      by_cases hs : s.val = 1
      · rw [mkCyl_of_eq_one m hs] at hjoin ⊢
        rw [toJoin_mkTop, MetrizableJoin.tendsto_left_iff_seq] at hjoin
        have hpos : ∀ᶠ k in atTop, (0 : ℝ) < (u k).toJoin.coord :=
          hjoin.1 (Ioi_mem_nhds zero_lt_one)
        refine (f.continuous.continuousAt.tendsto.comp hjoin.2).congr'
          (hpos.mono fun k hk ↦ ?_)
        dsimp only [Function.comp_apply]
        induction uk : u k using ind with
        | cyl mk sk => rw [leftProj_mkCyl, projFun_mkCyl]
        | base nk => exfalso; rw [uk, toJoin_mkBase, MetrizableJoin.coord_right] at hk; linarith
      · have hlt : s.val < 1 := lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs
        rw [toJoin_mkCyl_of_lt hlt, MetrizableJoin.tendsto_mid_iff_seq] at hjoin
        rw [projFun_mkCyl]
        have hlt1 : ∀ᶠ k in atTop, ((u k).height : ℝ) < 1 := by
          filter_upwards [hjoin.1 (Iio_mem_nhds (by linarith : 2 * s.val - 1 < 1))] with k hk
          have hk' : (u k).toJoin.coord < 1 := hk; rw [coe_height]; linarith
        exact hjoin.2.2.congr' (hlt1.mono fun k hk ↦ (projFun_eq_rightProj (f m) hk).symm)
    | base n =>
      rw [toJoin_mkBase, MetrizableJoin.tendsto_right_iff_seq] at hjoin; rw [projFun_mkBase]
      have hlt1 : ∀ᶠ k in atTop, ((u k).height : ℝ) < 1 := by
        filter_upwards [hjoin.1 (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with k hk
        have hk' : (u k).toJoin.coord < 1 := hk; rw [coe_height]; linarith
      exact hjoin.2.congr' (hlt1.mono fun k hk ↦ (projFun_eq_rightProj n hk).symm)

@[simp] theorem proj_mkTop {f : C(M, N)} (m : M) : proj f (mkTop m) = f m := by rfl

@[simp] theorem proj_mkBase {f : C(M, N)} (n : N) : proj f (mkBase n) = n := by rfl

@[simp] theorem proj_mkCyl {f : C(M, N)} (m : M) (s : Set.Ioc (0 : ℝ) 1) :
    proj f (mkCyl m s) = f m := by exact projFun_mkCyl m s

@[simp] theorem proj_mkPair {f : C(M, N)} (m : M) (s : unitInterval) :
    proj f (mkPair m s) = f m := by exact projFun_mkPair m s

/-- Continuity of the height coordinate `MetrizableCylinder f → unitInterval`. -/
theorem continuous_height {f : C(M, N)} : Continuous (height (f := f)) := by
  refine SeqContinuous.continuous fun u x hux ↦ ?_
  have hjoin := tendsto_iff_toJoin.mp hux
  have hcoord : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 x.toJoin.coord) := by
    rcases hp : x.toJoin with m | ⟨m, s, n⟩ | n
    · rw [hp] at hjoin
      simpa [MetrizableJoin.coord_left] using (MetrizableJoin.tendsto_left_iff_seq.mp hjoin).1
    · rw [hp] at hjoin
      simpa [MetrizableJoin.coord_mid] using (MetrizableJoin.tendsto_mid_iff_seq.mp hjoin).1
    · rw [hp] at hjoin
      simpa [MetrizableJoin.coord_right] using (MetrizableJoin.tendsto_right_iff_seq.mp hjoin).1
  rw [tendsto_subtype_rng]; exact (hcoord.add tendsto_const_nhds).div_const 2

/-- Sequence-convergence characterization at a top-face point `mkTop m`. -/
theorem tendsto_mkTop_iff_seq {f : C(M, N)} {u : ℕ → MetrizableCylinder f} {m : M} :
    Tendsto u atTop (𝓝 (mkTop (f := f) m)) ↔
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
theorem tendsto_mkBase_iff_seq {f : C(M, N)} {u : ℕ → MetrizableCylinder f} {n : N} :
    Tendsto u atTop (𝓝 (mkBase (f := f) n)) ↔
      Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ proj f (u k)) atTop (𝓝 n) := by
  constructor
  · intro h
    have hht := (continuous_subtypeVal.comp continuous_height).continuousAt.tendsto.comp h
    simp only [Function.comp_apply, height_mkBase, Icc.coe_zero] at hht
    exact ⟨hht, (proj f).continuous.continuousAt.tendsto.comp h⟩
  · rintro ⟨hh, hp⟩
    rw [tendsto_iff_toJoin, toJoin_mkBase, MetrizableJoin.tendsto_right_iff_seq]
    have hcoord : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 (2 * (0 : ℝ) - 1)) :=
      ((tendsto_const_nhds.mul hh).sub tendsto_const_nhds).congr
        fun k ↦ (toJoin_coord_eq (u k)).symm
    norm_num at hcoord
    exact ⟨hcoord, hp.congr' ((hh.eventually (Iio_mem_nhds zero_lt_one)).mono fun k hk ↦
      projFun_eq_rightProj n hk)⟩

/-- Sequence-convergence characterization at an interior point `mkCyl m s` ($s \in (0, 1)$). -/
theorem tendsto_mkCyl_iff_seq {f : C(M, N)} {u : ℕ → MetrizableCylinder f} {m : M}
    {s : Set.Ioc (0 : ℝ) 1} (hs : s.val < 1) :
    Tendsto u atTop (𝓝 (mkCyl (f := f) m s)) ↔
      Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 s.val) ∧
      Tendsto (fun k ↦ (u k).toJoin.leftProj m) atTop (𝓝 m) := by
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
    refine ⟨hcoord, h2, (f.continuous.continuousAt.tendsto.comp h2).congr'
      ((h1.eventually (isOpen_Ioo.mem_nhds ⟨(mem_Ioc.mp s.property).1, hs⟩)).mono fun k hk ↦ ?_)⟩
    dsimp only [Function.comp_apply]
    induction uk : u k using ind with
    | cyl mk sk =>
      rw [uk, height_mkCyl] at hk
      rw [toJoin_mkCyl_of_lt hk.2, MetrizableJoin.leftProj_mid, MetrizableJoin.rightProj_mid]
    | base nk => exfalso; rw [uk, height_mkBase, Icc.coe_zero] at hk; exact hk.1.ne' rfl

/-- Closed embedding of the top face `M` into `MetrizableCylinder f` via `mkTop`. -/
theorem isClosedEmbedding_mkTop {f : C(M, N)} : IsClosedEmbedding (mkTop (f := f)) := by
  have hemb : IsEmbedding (mkTop (f := f)) :=
    isEmbedding_toJoin.of_comp_iff.mp MetrizableJoin.isClosedEmbedding_left.isEmbedding
  refine ⟨hemb, ?_⟩
  have hrange : Set.range (mkTop (f := f)) = toJoin ⁻¹' Set.range MetrizableJoin.left := by
    ext x; simp only [mem_range, mem_preimage]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm ▸ rfl⟩, fun ⟨m, hm⟩ ↦ ⟨m, toJoin_injective hm⟩⟩
  rw [hrange]; exact MetrizableJoin.isClosed_range_left.preimage isEmbedding_toJoin.continuous

/-- Closed embedding of the base `N` into `MetrizableCylinder f` via `mkBase`. -/
theorem isClosedEmbedding_mkBase {f : C(M, N)} : IsClosedEmbedding (mkBase (f := f)) := by
  have hemb : IsEmbedding (mkBase (f := f)) :=
    isEmbedding_toJoin.of_comp_iff.mp MetrizableJoin.isClosedEmbedding_right.isEmbedding
  refine ⟨hemb, ?_⟩
  have hrange : Set.range (mkBase (f := f)) = toJoin ⁻¹' Set.range MetrizableJoin.right := by
    ext x; simp only [mem_range, mem_preimage]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn ▸ rfl⟩, fun ⟨n, hn⟩ ↦ ⟨n, toJoin_injective hn⟩⟩
  rw [hrange]; exact MetrizableJoin.isClosed_range_right.preimage isEmbedding_toJoin.continuous

private lemma continuous_cylOpen (f : C(M, N)) : Continuous (cylOpen f) := by
  refine SeqContinuous.continuous fun u ⟨m, s⟩ hu ↦ ?_
  have hm := continuous_fst.continuousAt.tendsto.comp hu
  have hs := (continuous_subtypeVal.comp continuous_snd).continuousAt.tendsto.comp hu
  have hheight : Tendsto (fun k ↦ ((cylOpen f (u k)).height : ℝ)) atTop (𝓝 s.val) :=
    hs.congr fun k ↦ by simp [cylOpen_apply, height_mkCyl]
  have hleft : Tendsto (fun k ↦ (cylOpen f (u k)).toJoin.leftProj m) atTop (𝓝 m) :=
    hm.congr fun k ↦ (leftProj_mkCyl m (u k).1 (u k).2).symm
  by_cases hs1 : s.val = 1
  · rw [cylOpen_apply, mkCyl_of_eq_one m hs1]
    exact tendsto_mkTop_iff_seq.mpr ⟨by simpa [hs1] using hheight, hleft⟩
  · exact (tendsto_mkCyl_iff_seq (lt_of_le_of_ne
      (mem_Ioc.mp s.property).2 hs1)).mpr ⟨hheight, hleft⟩

/-- `cylOpen f : M × Set.Ioc (0 : ℝ) 1 → MetrizableCylinder f` is an open topological embedding
whose range is the complement of `Set.range (mkBase (f := f))`. -/
theorem isOpenEmbedding_cylOpen (f : C(M, N)) : IsOpenEmbedding (cylOpen f) := by
  have hinj : Injective (cylOpen f) := fun ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ h ↦ by
    obtain ⟨rfl, rfl⟩ := mkCyl_inj.mp h; rfl
  let e : (M × Set.Ioc (0 : ℝ) 1) ≃ Set.range (cylOpen f) :=
    Equiv.ofBijective (Set.codRestrict (cylOpen f) _ mem_range_self)
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h),
        fun y ↦ by obtain ⟨p, hp⟩ := y.property; exact ⟨p, Subtype.ext hp⟩⟩
  have hinv_cont : Continuous e.symm := by
    refine SeqContinuous.continuous fun u y hu ↦ ?_
    obtain ⟨⟨m, s⟩, hy⟩ := y.property
    have hy' : y = ⟨cylOpen f (m, s), mem_range_self (m, s)⟩ := Subtype.ext hy.symm
    rw [hy'] at hu ⊢
    have he : e.symm ⟨cylOpen f (m, s), mem_range_self (m, s)⟩ = (m, s) :=
      (Equiv.symm_apply_eq e).mpr rfl
    change Tendsto (fun k ↦ e.symm (u k)) atTop
      (𝓝 (e.symm ⟨cylOpen f (m, s), mem_range_self (m, s)⟩))
    rw [he]
    have hu_val : Tendsto (fun k ↦ (u k : MetrizableCylinder f)) atTop (𝓝 (cylOpen f (m, s))) :=
      continuous_subtypeVal.continuousAt.tendsto.comp hu
    have hseq : Tendsto (fun k ↦ ((u k : MetrizableCylinder f).height : ℝ)) atTop (𝓝 s.val) ∧
        Tendsto (fun k ↦ (u k : MetrizableCylinder f).toJoin.leftProj m) atTop (𝓝 m) := by
      by_cases hs1 : s.val = 1
      · rw [cylOpen_apply, mkCyl_of_eq_one m hs1] at hu_val
        simpa [hs1] using tendsto_mkTop_iff_seq.mp hu_val
      · exact (tendsto_mkCyl_iff_seq (lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs1)).mp hu_val
    have hval (k : ℕ) : cylOpen f (e.symm (u k)) = (u k : MetrizableCylinder f) :=
      congrArg Subtype.val (e.apply_symm_apply (u k))
    rw [nhds_prod_eq, tendsto_prod_iff']
    refine ⟨hseq.2.congr fun k ↦ ?_, tendsto_subtype_rng.mpr (hseq.1.congr fun k ↦ ?_)⟩
    · rw [← hval k, cylOpen_apply, leftProj_mkCyl]
    · rw [← hval k, cylOpen_apply, height_mkCyl]
  let hhomeo : (M × Set.Ioc (0 : ℝ) 1) ≃ₜ Set.range (cylOpen f) :=
    { toFun := Set.codRestrict (cylOpen f) _ mem_range_self
      invFun := e.symm, left_inv := e.symm_apply_apply, right_inv := e.apply_symm_apply
      continuous_toFun := (continuous_cylOpen f).subtype_mk _, continuous_invFun := hinv_cont }
  have hopen_range : IsOpen (Set.range (cylOpen f)) := by
    rw [range_cylOpen]; exact isClosedEmbedding_mkBase.isClosed_range.isOpen_compl
  exact hopen_range.isOpenEmbedding_subtypeVal.comp hhomeo.isOpenEmbedding

/-- `cylInterior f : M × Set.Ioo (0 : ℝ) 1 → MetrizableCylinder f` is an open topological
embedding. -/
theorem isOpenEmbedding_cylInterior (f : C(M, N)) : IsOpenEmbedding (cylInterior f) := by
  let inclIoo : Set.Ioo (0 : ℝ) 1 → Set.Ioc (0 : ℝ) 1 :=
    fun s ↦ ⟨s.val, (mem_Ioo.mp s.property).1, (mem_Ioo.mp s.property).2.le⟩
  have hopen_incl : IsOpenEmbedding inclIoo := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_subtypeVal.subtype_mk _)
      (fun a b h ↦ Subtype.ext (by simpa [inclIoo] using congrArg Subtype.val h)) fun U hU ↦ ?_
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
    have himg : inclIoo '' U = Subtype.val ⁻¹' V ∩ {s : Set.Ioc (0 : ℝ) 1 | s.val < 1} := by
      ext s; simp only [mem_image, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      refine ⟨fun ⟨a, haU, ha⟩ ↦ ?_, fun ⟨hsV, hs1⟩ ↦ ?_⟩
      · have haV : (a : ℝ) ∈ V := mem_preimage.mp (hVU.symm ▸ haU)
        have hsa : s.val = a.val := (congrArg Subtype.val ha).symm
        exact ⟨hsa ▸ haV, hsa ▸ (mem_Ioo.mp a.property).2⟩
      · exact ⟨⟨s.val, mem_Ioo.mpr ⟨(mem_Ioc.mp s.property).1, hs1⟩⟩,
          hVU ▸ mem_preimage.mpr hsV, Subtype.ext rfl⟩
    rw [himg]
    exact (hV.preimage continuous_subtypeVal).inter (isOpen_Iio.preimage continuous_subtypeVal)
  exact (isOpenEmbedding_cylOpen f).comp (IsOpenEmbedding.id.prodMap hopen_incl)

/-- Continuity of `mkTop`. -/
theorem continuous_mkTop {f : C(M, N)} : Continuous (mkTop (f := f)) :=
  isClosedEmbedding_mkTop.continuous

/-- Continuity of `mkBase`. -/
theorem continuous_mkBase {f : C(M, N)} : Continuous (mkBase (f := f)) :=
  isClosedEmbedding_mkBase.continuous

/-- Continuity of the full pair map `mkPair : M × unitInterval → MetrizableCylinder f`. -/
theorem continuous_mkPair {f : C(M, N)} :
    Continuous (fun p : M × unitInterval ↦ mkPair (f := f) p.1 p.2) := by
  refine SeqContinuous.continuous fun u ⟨m, s⟩ hu ↦ ?_
  have hm := continuous_fst.continuousAt.tendsto.comp hu
  have hs := (continuous_subtypeVal.comp continuous_snd).continuousAt.tendsto.comp hu
  simp only [Function.comp_apply] at hm hs
  by_cases hs0 : (s : ℝ) = 0
  · have hs0' : s = 0 := Subtype.ext hs0
    rw [hs0', mkPair_zero]; rw [hs0] at hs
    refine tendsto_mkBase_iff_seq.mpr ⟨hs.congr fun k ↦ by simp [height_mkPair], ?_⟩
    exact (f.continuous.continuousAt.tendsto.comp hm).congr fun k ↦ (proj_mkPair _ _).symm
  · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs0)
    have hpos : ∀ᶠ k in atTop, 0 < ((u k).2 : ℝ) := hs (Ioi_mem_nhds hspos)
    let seq : ℕ → M × Set.Ioc (0 : ℝ) 1 := fun k ↦
      if hk : 0 < ((u k).2 : ℝ) then ((u k).1, ⟨(u k).2.val, mem_Ioc.mpr ⟨hk, (u k).2.property.2⟩⟩)
      else (m, ⟨s.val, mem_Ioc.mpr ⟨hspos, s.property.2⟩⟩)
    have hseq_lim : Tendsto seq atTop (𝓝 (m, ⟨s.val, mem_Ioc.mpr ⟨hspos, s.property.2⟩⟩)) := by
      rw [nhds_prod_eq, tendsto_prod_iff']
      refine ⟨hm.congr' (hpos.mono fun k hk ↦ by dsimp [seq]; rw [dite_eq_left hk]),
        tendsto_subtype_rng.mpr (hs.congr' (hpos.mono fun k hk ↦ by
          dsimp [seq]; rw [dite_eq_left hk]))⟩
    rw [mkPair_of_pos m hspos]
    refine ((isOpenEmbedding_cylOpen f).continuous.continuousAt.tendsto.comp hseq_lim).congr'
      (hpos.mono fun k hk ↦ ?_)
    dsimp [seq]; rw [dite_eq_left hk, cylOpen_apply, mkPair_of_pos _ hk]

/-- Canonical continuous bijection `TauCeti.MappingCylinder f → MetrizableCylinder f` sending
`(t, m)` to `mkPair m (σ t)` and `n` to `mkBase n`. -/
def fromTauCeti (f : C(M, N)) : C(TauCeti.MappingCylinder f, MetrizableCylinder f) :=
  TauCeti.MappingCylinder.lift
    ⟨fun p : unitInterval × M ↦ mkPair (f := f) p.2 (σ p.1),
      continuous_mkPair.comp (continuous_snd.prodMk (continuous_symm.comp continuous_fst))⟩
    ⟨mkBase (f := f), continuous_mkBase⟩ fun m ↦ by simp

@[simp] theorem fromTauCeti_mkCyl (f : C(M, N)) (t : unitInterval) (m : M) :
    fromTauCeti f (TauCeti.MappingCylinder.mkCyl f (t, m)) = mkPair m (σ t) := by
  exact TauCeti.MappingCylinder.lift_mkCyl _ (t, m)

@[simp] theorem fromTauCeti_mkBase (f : C(M, N)) (n : N) :
    fromTauCeti f (TauCeti.MappingCylinder.mkBase f n) = mkBase n := by
  exact TauCeti.MappingCylinder.lift_mkBase _ n

/-- `fromTauCeti f` maps `TauCeti.MappingCylinder.incl f m` to `mkTop m`. -/
theorem fromTauCeti_incl (f : C(M, N)) (m : M) :
    fromTauCeti f (TauCeti.MappingCylinder.incl f m) = mkTop m := by
  rw [TauCeti.MappingCylinder.incl_apply, fromTauCeti_mkCyl, symm_zero, mkPair_one]

/-- The canonical comparison map `fromTauCeti f` is always bijective. -/
theorem fromTauCeti_bijective (f : C(M, N)) : Bijective (fromTauCeti f) := by
  let inv : MetrizableCylinder f → TauCeti.MappingCylinder f := fun x ↦
    match x.toJoin with
    | MetrizableJoin.left m => TauCeti.MappingCylinder.incl f m
    | MetrizableJoin.mid m s _ => TauCeti.MappingCylinder.mkCyl f
        (σ ⟨(s.val + 1) / 2, Set.mem_Icc.mpr ⟨by linarith [(mem_Ioo.mp s.property).1],
          by linarith [(mem_Ioo.mp s.property).2]⟩⟩, m)
    | MetrizableJoin.right n => TauCeti.MappingCylinder.mkBase f n
  have hinv_mkCyl (m : M) (s : Set.Ioc (0 : ℝ) 1) :
      inv (mkCyl (f := f) m s) = TauCeti.MappingCylinder.mkCyl f
        (σ ⟨s.val, Set.mem_Icc.mpr ⟨(mem_Ioc.mp s.property).1.le,
            (mem_Ioc.mp s.property).2⟩⟩, m) := by
    by_cases hs : s.val = 1
    · rw [mkCyl_of_eq_one m hs]; dsimp only [inv]; rw [toJoin_mkTop]; dsimp only
      rw [TauCeti.MappingCylinder.incl_apply]
      exact congrArg (TauCeti.MappingCylinder.mkCyl f) (Prod.ext (Subtype.ext (by simp [hs])) rfl)
    · dsimp only [inv]; rw [toJoin_mkCyl_of_lt (lt_of_le_of_ne
        (mem_Ioc.mp s.property).2 hs)]; dsimp only
      exact congrArg (TauCeti.MappingCylinder.mkCyl f)
        (Prod.ext (Subtype.ext (by simp only [coe_symm_eq]; ring)) rfl)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun z ↦ ?_, fun x ↦ ?_⟩
  · induction z using TauCeti.MappingCylinder.ind with
    | cyl q =>
      rcases q with ⟨t, m⟩; rw [fromTauCeti_mkCyl]
      by_cases ht : (t : ℝ) = 1
      · have ht1 : t = 1 := Subtype.ext ht; subst ht1; rw [symm_one, mkPair_zero]
        exact (TauCeti.MappingCylinder.mkCyl_one m).symm
      · rw [mkPair_of_pos m
          (by rw [coe_symm_eq]; linarith [lt_of_le_of_ne t.property.2 ht]), hinv_mkCyl]
        exact congrArg (TauCeti.MappingCylinder.mkCyl f)
          (Prod.ext (Subtype.ext (by simp [coe_symm_eq])) rfl)
    | base n => rw [fromTauCeti_mkBase]; dsimp only [inv]; rw [toJoin_mkBase]
  · induction x using ind with
    | cyl m s => rw [hinv_mkCyl, fromTauCeti_mkCyl, symm_symm, mkPair_of_pos m
        (mem_Ioc.mp s.property).1]
    | base n => dsimp only [inv]; rw [toJoin_mkBase]; dsimp only; rw [fromTauCeti_mkBase]

/-- For compact metrizable `M` and `N`, `MetrizableCylinder f` is homeomorphic to
`TauCeti.MappingCylinder f`. -/
def toTauCetiHomeomorph [CompactSpace M] [CompactSpace N] (f : C(M, N)) :
    MetrizableCylinder f ≃ₜ TauCeti.MappingCylinder f :=
  (@Continuous.homeoOfEquivCompactToT2 (TauCeti.MappingCylinder f) (MetrizableCylinder f) _ _
    ⟨by
      have hcomp : IsCompact (Set.range (Sum.elim (⇑(TauCeti.MappingCylinder.mkCyl f))
          (⇑(TauCeti.MappingCylinder.mkBase f)))) := by
        simpa [Set.image_univ] using isCompact_univ.image
          ((TauCeti.MappingCylinder.mkCyl f).continuous.sumElim
            (TauCeti.MappingCylinder.mkBase f).continuous)
      rwa [TauCeti.MappingCylinder.isQuotientMap_sumElim_mkCyl_mkBase.surjective.range_eq]
        at hcomp⟩
    inferInstance (Equiv.ofBijective (fromTauCeti f) (fromTauCeti_bijective f))
    (fromTauCeti f).continuous).symm

@[simp] theorem toTauCetiHomeomorph_symm_apply [CompactSpace M] [CompactSpace N] (f : C(M, N))
    (z : TauCeti.MappingCylinder f) : (toTauCetiHomeomorph f).symm z = fromTauCeti f z := by rfl

@[simp] theorem toTauCetiHomeomorph_mkTop [CompactSpace M] [CompactSpace N] (f : C(M, N))
    (m : M) : toTauCetiHomeomorph f (mkTop m) = TauCeti.MappingCylinder.incl f m := by
  apply (toTauCetiHomeomorph f).symm.injective
  rw [Homeomorph.symm_apply_apply, toTauCetiHomeomorph_symm_apply, fromTauCeti_incl]

@[simp] theorem toTauCetiHomeomorph_mkBase [CompactSpace M] [CompactSpace N] (f : C(M, N))
    (n : N) : toTauCetiHomeomorph f (mkBase n) = TauCeti.MappingCylinder.mkBase f n := by
  apply (toTauCetiHomeomorph f).symm.injective
  rw [Homeomorph.symm_apply_apply, toTauCetiHomeomorph_symm_apply, fromTauCeti_mkBase]

@[simp] theorem toTauCetiHomeomorph_mkPair [CompactSpace M] [CompactSpace N] (f : C(M, N))
    (m : M) (s : unitInterval) :
    toTauCetiHomeomorph f (mkPair m s) = TauCeti.MappingCylinder.mkCyl f (σ s, m) := by
  apply (toTauCetiHomeomorph f).symm.injective
  rw [Homeomorph.symm_apply_apply, toTauCetiHomeomorph_symm_apply, fromTauCeti_mkCyl, symm_symm]

section Functoriality

variable {M' : Type u'} {N' : Type v'} [TopologicalSpace M'] [TopologicalSpace N']
  [MetrizableSpace M'] [MetrizableSpace N']

omit [MetrizableSpace M] [MetrizableSpace N] [MetrizableSpace M'] [MetrizableSpace N'] in
private lemma map_mem {f : C(M, N)} {g : C(M', N')} (φ : C(M, M')) (ψ : C(N, N'))
    (hsq : ψ.comp f = g.comp φ) (x : MetrizableCylinder f) :
    MetrizableJoin.map φ ψ x.toJoin ∈ metrizableCylinderSet g := by
  rcases mem_metrizableCylinderSet_iff.mp x.toJoin_mem with ⟨n, hn⟩ | ⟨m, hm⟩ | ⟨m, s, hs⟩
  · rw [hn, MetrizableJoin.map_right]; exact mem_metrizableCylinderSet_iff.mpr (Or.inl ⟨ψ n, rfl⟩)
  · rw [hm, MetrizableJoin.map_left]
    exact mem_metrizableCylinderSet_iff.mpr (Or.inr (Or.inl ⟨φ m, rfl⟩))
  · have hsq_m : ψ (f m) = g (φ m) := DFunLike.congr_fun hsq m
    rw [hs, MetrizableJoin.map_mid, hsq_m]
    exact mem_metrizableCylinderSet_iff.mpr (Or.inr (Or.inr ⟨φ m, s, rfl⟩))

/-- Functorial map `MetrizableCylinder f → MetrizableCylinder g` induced by a commuting square
`ψ.comp f = g.comp φ`. -/
def map {f : C(M, N)} {g : C(M', N')} (φ : C(M, M')) (ψ : C(N, N'))
    (hsq : ψ.comp f = g.comp φ) : C(MetrizableCylinder f, MetrizableCylinder g) :=
  ⟨fun x ↦ ⟨MetrizableJoin.map φ ψ x.toJoin, map_mem φ ψ hsq x⟩,
    ((MetrizableJoin.continuous_map φ.continuous ψ.continuous).comp
      isEmbedding_toJoin.continuous).subtype_mk _⟩

@[simp] theorem toJoin_map {f : C(M, N)} {g : C(M', N')} (φ : C(M, M')) (ψ : C(N, N'))
    (hsq : ψ.comp f = g.comp φ) (x : MetrizableCylinder f) :
    (MetrizableCylinder.map φ ψ hsq x).toJoin = MetrizableJoin.map φ ψ x.toJoin := by rfl

@[simp] theorem map_mkTop {f : C(M, N)} {g : C(M', N')} (φ : C(M, M')) (ψ : C(N, N'))
    (hsq : ψ.comp f = g.comp φ) (m : M) :
    MetrizableCylinder.map φ ψ hsq (mkTop m) = mkTop (φ m) := ext (MetrizableJoin.map_left φ ψ m)

@[simp] theorem map_mkBase {f : C(M, N)} {g : C(M', N')} (φ : C(M, M')) (ψ : C(N, N'))
    (hsq : ψ.comp f = g.comp φ) (n : N) :
    MetrizableCylinder.map φ ψ hsq (mkBase n) = mkBase (ψ n) :=
  ext (MetrizableJoin.map_right φ ψ n)

@[simp] theorem map_mkCyl {f : C(M, N)} {g : C(M', N')} (φ : C(M, M')) (ψ : C(N, N'))
    (hsq : ψ.comp f = g.comp φ) (m : M) (s : Set.Ioc (0 : ℝ) 1) :
    MetrizableCylinder.map φ ψ hsq (mkCyl m s) = mkCyl (φ m) s := by
  by_cases hs : s.val = 1
  · rw [mkCyl_of_eq_one m hs, mkCyl_of_eq_one (φ m) hs, map_mkTop]
  · have hlt : s.val < 1 := lt_of_le_of_ne (mem_Ioc.mp s.property).2 hs
    have hsq_m : ψ (f m) = g (φ m) := DFunLike.congr_fun hsq m
    refine ext ?_
    rw [toJoin_map, toJoin_mkCyl_of_lt hlt, MetrizableJoin.map_mid, toJoin_mkCyl_of_lt hlt, hsq_m]

/-- Functoriality `MetrizableCylinder.map` preserves topological embeddings. -/
theorem isEmbedding_map {f : C(M, N)} {g : C(M', N')} {φ : C(M, M')} {ψ : C(N, N')}
    (hsq : ψ.comp f = g.comp φ) (hφ : IsEmbedding φ) (hψ : IsEmbedding ψ) :
    IsEmbedding (MetrizableCylinder.map φ ψ hsq) := by
  have hcomp : toJoin ∘ MetrizableCylinder.map φ ψ hsq = MetrizableJoin.map φ ψ ∘ toJoin := rfl
  refine isEmbedding_toJoin.of_comp_iff.mp ?_
  rw [hcomp]; exact (MetrizableJoin.isEmbedding_map hφ hψ).comp isEmbedding_toJoin

/-- Functoriality `MetrizableCylinder.map` preserves closed topological embeddings. -/
theorem isClosedEmbedding_map {f : C(M, N)} {g : C(M', N')} {φ : C(M, M')} {ψ : C(N, N')}
    (hsq : ψ.comp f = g.comp φ) (hφ : IsClosedEmbedding φ) (hψ : IsClosedEmbedding ψ) :
    IsClosedEmbedding (MetrizableCylinder.map φ ψ hsq) := by
  refine ⟨isEmbedding_map hsq hφ.isEmbedding hψ.isEmbedding, ?_⟩
  have hclosed : IsClosed (Set.range (MetrizableJoin.map φ ψ ∘ toJoin (f := f))) :=
    ((MetrizableJoin.isClosedEmbedding_map hφ hψ).comp isClosedEmbedding_toJoin).isClosed_range
  have hrange : Set.range (MetrizableCylinder.map φ ψ hsq) =
      toJoin ⁻¹' Set.range (MetrizableJoin.map φ ψ ∘ toJoin (f := f)) := by
    ext y; simp only [mem_range, mem_preimage, comp_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx ▸ (toJoin_map φ ψ hsq x).symm⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, toJoin_injective ((toJoin_map φ ψ hsq x).trans hx)⟩⟩
  rw [hrange]; exact hclosed.preimage isEmbedding_toJoin.continuous

end Functoriality

/-- Canonical homotopy from the top-face inclusion `mkTop` to `mkBase ∘ f` in
`MetrizableCylinder f`, sending `(t, m)` to `mkPair m (σ t)`. -/
def mkTopHomotopy (f : C(M, N)) :
    ContinuousMap.Homotopy ⟨mkTop (f := f), continuous_mkTop⟩
      ((⟨mkBase (f := f), continuous_mkBase⟩ : C(N, MetrizableCylinder f)).comp f) where
  toFun p := mkPair (f := f) p.2 (σ p.1)
  continuous_toFun :=
    continuous_mkPair.comp (continuous_snd.prodMk (continuous_symm.comp continuous_fst))
  map_zero_left m := by dsimp only; rw [symm_zero, mkPair_one]; rfl
  map_one_left m := by dsimp only; rw [symm_one, mkPair_zero]; rfl

/-- Evaluation of `mkTopHomotopy` at `(t, m) : unitInterval × M`. -/
@[simp] theorem mkTopHomotopy_apply (f : C(M, N)) (p : unitInterval × M) :
    mkTopHomotopy f p = mkPair (f := f) p.2 (σ p.1) := by rfl

/-- In `MetrizableCylinder f`, the top-face inclusion `mkTop` is homotopic to `mkBase ∘ f`. -/
theorem mkTop_homotopic_mkBase_comp (f : C(M, N)) :
    (ContinuousMap.mk (mkTop (f := f)) continuous_mkTop).Homotopic
      ((ContinuousMap.mk (mkBase (f := f)) continuous_mkBase).comp f) := ⟨mkTopHomotopy f⟩

end SequenceAndProjection
end MetrizableCylinder
end CylinderCarrier

/-! ### 2. Positive Witnesses -/

section Witnesses

/-- Concrete compact metrizable mapping cylinder witness on `unitInterval`. -/
def unitIntervalCylinderWitness : MetrizableCylinder (ContinuousMap.id unitInterval) :=
  MetrizableCylinder.mkTop 0

/-- Metrizability of `MetrizableCylinder (ContinuousMap.id unitInterval)`. -/
theorem metrizableSpace_cylinder_unitInterval :
    MetrizableSpace (MetrizableCylinder (ContinuousMap.id unitInterval)) := inferInstance

/-- Compact homeomorphism witness on `unitInterval`. -/
def unitIntervalToTauCetiHomeomorph :
    MetrizableCylinder (ContinuousMap.id unitInterval) ≃ₜ
      TauCeti.MappingCylinder (ContinuousMap.id unitInterval) :=
  MetrizableCylinder.toTauCetiHomeomorph (ContinuousMap.id unitInterval)

/-- Concrete noncompact metrizable map `ℝ → ℝ` (`x ↦ 2 * x`). -/
def realDoubleMap : C(ℝ, ℝ) := ⟨fun x ↦ 2 * x, by fun_prop⟩

/-- Metrizability of the noncompact mapping cylinder `MetrizableCylinder realDoubleMap`. -/
theorem metrizableSpace_cylinder_real : MetrizableSpace (MetrizableCylinder realDoubleMap) :=
  inferInstance

end Witnesses
end TopologicalSpace
