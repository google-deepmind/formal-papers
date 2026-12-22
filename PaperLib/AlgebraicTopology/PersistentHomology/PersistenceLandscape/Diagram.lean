module

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Multiset.Sort

import Mathlib.Analysis.MeanInequalities
import TauCeti.Data.Fintype.Fiber

/-!
# Persistence Diagrams, Padded Bijections, Bottleneck and Wasserstein Distances

Finite planar persistence diagrams (`p.1 < p.2`), canonical sorted families and embeddings into
`AlgebraicTopology.PlanarDiagramSpace`, diagonal-padded bijections (`PaddedBijection`), bottleneck
and $p$-Wasserstein distances, perfect matchings, `MetricSpace PersistenceDiagram`
(`dist := wassersteinDist 2`), and empty-diagram formulas.

## Main declarations
- `PaperLib.AlgebraicTopology.PersistenceDiagram` (`singleton`, `ofList`, `ofMultiset`, `ofFamily`,
  `ofBirthElderPairing`, `card`, `Nonempty`, `toFamily`, `exists_equiv_toFamily_comp`,
  `toPlanarDiagramSpace`, `toPlanarDiagramSpace_injective`).
- `PaperLib.AlgebraicTopology.PaddedBijection` (`leftPoint`, `rightPoint`, `bottleneckCost`,
  `wassersteinCost`, `trivialMatching`, `ofPEquiv`).
- `PaperLib.AlgebraicTopology.bottleneckMatchingCost`, `PaperLib.AlgebraicTopology.bottleneckDist`,
`PaperLib.AlgebraicTopology.wassersteinMatchingCost`, `PaperLib.AlgebraicTopology.wassersteinDist`,
`PaperLib.AlgebraicTopology.IsPerfectBottleneckMatching`,
`PaperLib.AlgebraicTopology.IsPerfectWassersteinMatching`,
`PaperLib.AlgebraicTopology.bottleneckDist_eq_sInf_padded`,
`PaperLib.AlgebraicTopology.wassersteinDist_eq_sInf_padded`,
`PaperLib.AlgebraicTopology.isDiagBottleneckMatched_iff_bottleneckDist_le`.
- Metric laws, `PaperLib.AlgebraicTopology.instMetricSpace`,
  `PaperLib.AlgebraicTopology.PersistenceDiagram.instNontrivial`, and empty-diagram formulas.

## References

* Azmeer Nordin, Mohd Salmi Md Noorani, Nurulkamal Masseran, Mohd Sabri Ismail, Nur Firyal
  Roslan, *On the cosine similarity and orthogonality between persistence diagrams*,
  arXiv:2504.04361 (2025) (CC BY 4.0). -/

public section

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology

/-! ### Finite planar persistence diagrams and canonical sorted families -/

/-- Finite planar persistence diagram of strictly off-diagonal points `(b, d)` with `b < d`. -/
@[ext]
structure PersistenceDiagram : Type where
  /-- Multiset of persistence points `(b, d)`. -/
  points : Multiset (ℝ × ℝ)
  /-- Every point `(b, d)` lies strictly above the diagonal (`b < d`). -/
  lt_of_mem : ∀ p ∈ points, p.1 < p.2

namespace PersistenceDiagram

instance instMembership : Membership (ℝ × ℝ) PersistenceDiagram := ⟨fun D p ↦ p ∈ D.points⟩
@[grind =] theorem mem_iff {D : PersistenceDiagram} {p : ℝ × ℝ} :
    p ∈ D ↔ p ∈ D.points := Iff.rfl
/-- Every point `(b, d)` in `D` satisfies `b < d`. -/
theorem fst_lt_snd_of_mem {D : PersistenceDiagram} {p : ℝ × ℝ} (hp : p ∈ D) : p.1 < p.2 :=
  D.lt_of_mem p hp
/-- Every point in `D` is a birth-death pair (`p.1 ≤ p.2`). -/
theorem isBirthDeathPair_of_mem {D : PersistenceDiagram} {p : ℝ × ℝ} (hp : p ∈ D) :
    IsBirthDeathPair p := (D.fst_lt_snd_of_mem hp).le

instance instEmptyCollection : EmptyCollection PersistenceDiagram :=
  ⟨⟨0, fun _ hp ↦ absurd hp (Multiset.notMem_zero _)⟩⟩
instance instInhabited : Inhabited PersistenceDiagram := ⟨∅⟩
@[simp, grind =] theorem empty_points : (∅ : PersistenceDiagram).points = 0 := rfl
@[simp] theorem notMem_empty (p : ℝ × ℝ) : p ∉ (∅ : PersistenceDiagram) := Multiset.notMem_zero p

/-- Single-point persistence diagram containing `p` with multiplicity `1`. -/
@[expose] def singleton (p : ℝ × ℝ) (hp : p.1 < p.2) : PersistenceDiagram :=
  ⟨{p}, fun _ hq ↦ (Multiset.mem_singleton.mp hq) ▸ hp⟩
theorem singleton_def (p : ℝ × ℝ) (hp : p.1 < p.2) :
    singleton p hp = ⟨{p}, fun _ hq ↦ (Multiset.mem_singleton.mp hq) ▸ hp⟩ := rfl
@[simp, grind =] theorem singleton_points (p : ℝ × ℝ) (hp : p.1 < p.2) :
    (singleton p hp).points = {p} := rfl
@[simp, grind =] theorem mem_singleton {p q : ℝ × ℝ} (hp : p.1 < p.2) :
    q ∈ singleton p hp ↔ q = p := Multiset.mem_singleton
/-- Persistence diagram from a list of strictly off-diagonal points. -/
@[expose] def ofList (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, p.1 < p.2) : PersistenceDiagram :=
  ⟨Multiset.ofList l, fun p hp ↦ hl p (Multiset.mem_coe.mp hp)⟩
theorem ofList_def (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, p.1 < p.2) :
    ofList l hl = ⟨Multiset.ofList l, fun p hp ↦ hl p (Multiset.mem_coe.mp hp)⟩ := rfl
@[simp, grind =] theorem ofList_points (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, p.1 < p.2) :
    (ofList l hl).points = Multiset.ofList l := rfl
@[simp, grind =] theorem mem_ofList {l : List (ℝ × ℝ)} (hl : ∀ p ∈ l, p.1 < p.2) {p : ℝ × ℝ} :
    p ∈ ofList l hl ↔ p ∈ l := Multiset.mem_coe
/-- Persistence diagram from a multiset of strictly off-diagonal points. -/
@[expose]
def ofMultiset (s : Multiset (ℝ × ℝ)) (hs : ∀ p ∈ s, p.1 < p.2) : PersistenceDiagram := ⟨s, hs⟩
theorem ofMultiset_def (s : Multiset (ℝ × ℝ)) (hs : ∀ p ∈ s, p.1 < p.2) :
    ofMultiset s hs = ⟨s, hs⟩ := rfl
@[simp, grind =] theorem ofMultiset_points (s : Multiset (ℝ × ℝ)) (hs : ∀ p ∈ s, p.1 < p.2) :
    (ofMultiset s hs).points = s := rfl
@[simp, grind =] theorem mem_ofMultiset {s : Multiset (ℝ × ℝ)} (hs : ∀ p ∈ s, p.1 < p.2)
    {p : ℝ × ℝ} : p ∈ ofMultiset s hs ↔ p ∈ s := Iff.rfl
/-- Persistence diagram from a finite family `f : ι → ℝ × ℝ` with `(f i).1 < (f i).2`. -/
@[expose] def ofFamily {ι : Type*} [Fintype ι] (f : ι → ℝ × ℝ) (hf : ∀ i, (f i).1 < (f i).2) :
    PersistenceDiagram :=
  ⟨Finset.univ.val.map f, fun _ hp ↦ by rcases Multiset.mem_map.mp hp with ⟨i, _, rfl⟩; exact hf i⟩
theorem ofFamily_def {ι : Type*} [Fintype ι] (f : ι → ℝ × ℝ) (hf : ∀ i, (f i).1 < (f i).2) :
    ofFamily f hf = ⟨Finset.univ.val.map f, (ofFamily f hf).lt_of_mem⟩ := rfl
@[simp, grind =] theorem ofFamily_points {ι : Type*} [Fintype ι] (f : ι → ℝ × ℝ)
    (hf : ∀ i, (f i).1 < (f i).2) : (ofFamily f hf).points = Finset.univ.val.map f := rfl
@[simp, grind =] theorem mem_ofFamily {ι : Type*} [Fintype ι] (f : ι → ℝ × ℝ)
    (hf : ∀ i, (f i).1 < (f i).2) {p : ℝ × ℝ} : p ∈ ofFamily f hf ↔ ∃ i, f i = p := by
  simp [mem_iff]
/-- Persistence diagram extracted from `Submodule.BirthElderPairing` retaining `p.1 < p.2`. -/
@[expose]
noncomputable def ofBirthElderPairing {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {m : ℕ} (P : Submodule.BirthElderPairing R M m) : PersistenceDiagram := by
  classical
  exact { points := (Finset.univ.val.map P.pointFamily).filter fun p : ℝ × ℝ ↦ p.1 < p.2
          lt_of_mem := fun _ hp ↦ (Multiset.mem_filter.mp hp).2 }
theorem ofBirthElderPairing_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {m : ℕ}
    (P : Submodule.BirthElderPairing R M m) [DecidablePred fun p : ℝ × ℝ ↦ p.1 < p.2] :
    (ofBirthElderPairing P).points =
      (Finset.univ.val.map P.pointFamily).filter fun p : ℝ × ℝ ↦ p.1 < p.2 :=
  congrArg (fun inst : DecidablePred (fun p : ℝ × ℝ ↦ p.1 < p.2) ↦
    @Multiset.filter (ℝ × ℝ) (fun p ↦ p.1 < p.2) inst (Finset.univ.val.map P.pointFamily))
    (Subsingleton.elim _ _)
/-- `(ofBirthElderPairing P).points` coincides with `offDiagMultiset P.pointFamily`. -/
theorem ofBirthElderPairing_points_eq_offDiagMultiset {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {m : ℕ} (P : Submodule.BirthElderPairing R M m) :
    (ofBirthElderPairing P).points = offDiagMultiset P.pointFamily := by
  classical
  rw [ofBirthElderPairing_def, offDiagMultiset_def]
  refine Multiset.filter_congr fun _ hp ↦ ?_; rcases Multiset.mem_map.mp hp with ⟨s, _, rfl⟩
  exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (P.pointFamily_fst_le_snd s) hne⟩
@[simp, grind =] theorem mem_ofBirthElderPairing {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {m : ℕ} (P : Submodule.BirthElderPairing R M m) {p : ℝ × ℝ} :
    p ∈ ofBirthElderPairing P ↔ (∃ s, P.pointFamily s = p) ∧ p.1 < p.2 := by
  classical
  rw [mem_iff, ofBirthElderPairing_def]; simp
/-- Number of points (with multiplicity) in `D`. -/
@[expose] def card (D : PersistenceDiagram) : ℕ := D.points.card
theorem card_def (D : PersistenceDiagram) : D.card = D.points.card := rfl
@[simp, grind =] theorem card_empty : (∅ : PersistenceDiagram).card = 0 := rfl
@[simp, grind =] theorem card_singleton (p : ℝ × ℝ) (hp : p.1 < p.2) :
    (singleton p hp).card = 1 := Multiset.card_singleton p
@[simp, grind =] theorem card_ofFamily {ι : Type*} [Fintype ι] (f : ι → ℝ × ℝ)
    (hf : ∀ i, (f i).1 < (f i).2) : (ofFamily f hf).card = Fintype.card ι := by simp [card_def]
@[simp, grind =] theorem card_ofList (l : List (ℝ × ℝ)) (hl : ∀ p ∈ l, p.1 < p.2) :
    (ofList l hl).card = l.length := by simp [card_def]
/-- Predicate asserting that `D` contains at least one point. -/
@[expose] def Nonempty (D : PersistenceDiagram) : Prop := D.points ≠ 0
theorem nonempty_def (D : PersistenceDiagram) : D.Nonempty ↔ D.points ≠ 0 := Iff.rfl
/-- `D.Nonempty` iff `D ≠ ∅`. -/
theorem nonempty_iff_ne_empty (D : PersistenceDiagram) : D.Nonempty ↔ D ≠ ∅ := by
  rw [nonempty_def, ne_eq, ne_eq, PersistenceDiagram.ext_iff, empty_points]
/-- `D.Nonempty` iff `∃ p, p ∈ D`. -/
theorem nonempty_iff_exists_mem (D : PersistenceDiagram) : D.Nonempty ↔ ∃ p, p ∈ D := by
  rw [nonempty_def, ne_eq, Multiset.eq_zero_iff_forall_notMem]; push Not; rfl
/-- `0 < D.card` iff `D.Nonempty`. -/
theorem card_pos_iff_nonempty (D : PersistenceDiagram) : 0 < D.card ↔ D.Nonempty := by
  rw [card_def, nonempty_def, Multiset.card_pos_iff_exists_mem, ← Multiset.ne_zero_iff_exists_mem]
@[simp, grind =] theorem card_eq_zero_iff {D : PersistenceDiagram} : D.card = 0 ↔ D = ∅ := by
  rw [card_def, Multiset.card_eq_zero, PersistenceDiagram.ext_iff, empty_points]
@[simp] theorem not_nonempty_empty : ¬ (∅ : PersistenceDiagram).Nonempty := by simp [nonempty_def]
/-- Every singleton persistence diagram is nonempty. -/
theorem singleton_nonempty (p : ℝ × ℝ) (hp : p.1 < p.2) : (singleton p hp).Nonempty :=
  (nonempty_iff_exists_mem _).mpr ⟨p, (mem_singleton hp).mpr rfl⟩
/-- `PersistenceDiagram` is nontrivial, witnessed by `∅` and `singleton (0, 1)`. -/
@[expose] instance instNontrivial : Nontrivial PersistenceDiagram :=
  ⟨∅, singleton (0, 1) (by norm_num), fun h ↦
    notMem_empty ((0 : ℝ), (1 : ℝ)) (h ▸ (mem_singleton (by norm_num)).mpr rfl)⟩
/-- Lexicographic order on `ℝ × ℝ` used for canonical sorting of persistence diagrams. -/
@[expose] def diagLex (a b : ℝ × ℝ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
@[grind =] theorem diagLex_iff (a b : ℝ × ℝ) :
    diagLex a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := Iff.rfl
@[expose] instance instIsTransDiagLex : IsTrans (ℝ × ℝ) diagLex := ⟨fun _ _ _ hab hbc ↦ by
  rcases hab with h₁ | ⟨h₁, h₂⟩ <;> rcases hbc with h₃ | ⟨h₃, h₄⟩
  exacts [Or.inl (h₁.trans h₃), Or.inl (h₃ ▸ h₁), Or.inl (h₁ ▸ h₃),
    Or.inr ⟨h₁.trans h₃, h₂.trans h₄⟩]⟩
@[expose] instance instAntisymmDiagLex : Std.Antisymm diagLex := ⟨fun _ _ hab hba ↦ by
  rcases hab with h₁ | ⟨h₁, h₂⟩ <;> rcases hba with h₃ | ⟨h₃, h₄⟩
  exacts [absurd (h₁.trans h₃) (lt_irrefl _), absurd (h₃.symm ▸ h₁) (lt_irrefl _),
    absurd (h₁.symm ▸ h₃) (lt_irrefl _), Prod.ext h₁ (le_antisymm h₂ h₄)]⟩
@[expose] instance instTotalDiagLex : Std.Total diagLex := ⟨fun a b ↦ by
  rcases lt_trichotomy a.1 b.1 with h₁ | h₁ | h₁
  · exact Or.inl (Or.inl h₁)
  · rcases le_total a.2 b.2 with h₂ | h₂
    exacts [Or.inl (Or.inr ⟨h₁, h₂⟩), Or.inr (Or.inr ⟨h₁.symm, h₂⟩)]
  · exact Or.inr (Or.inl h₁)⟩
/-- Canonical lexicographically sorted family `Fin D.card → ℝ × ℝ` enumerating `D`. -/
@[expose] noncomputable def toFamily (D : PersistenceDiagram) : Fin D.card → ℝ × ℝ := by
  classical
  exact fun i ↦ (D.points.sort diagLex)[i.val]'(by rw [Multiset.length_sort]; exact i.isLt)
theorem toFamily_def (D : PersistenceDiagram) (i : Fin D.card) [DecidableRel diagLex] :
    D.toFamily i = (D.points.sort diagLex)[i.val]'(by rw [Multiset.length_sort]; exact i.isLt) := by
  classical
  refine congrArg (fun inst : DecidableRel diagLex ↦
    (@Multiset.sort (ℝ × ℝ) D.points diagLex inst _ _ _)[i.val]'(by
      rw [Multiset.length_sort]; exact i.isLt))
    (Subsingleton.elim _ _)
/-- Every point emitted by `D.toFamily` belongs to `D`. -/
theorem toFamily_mem (D : PersistenceDiagram) (i : Fin D.card) : D.toFamily i ∈ D := by
  classical
  rw [toFamily_def, mem_iff, ← Multiset.mem_sort diagLex]; exact List.getElem_mem _
/-- Every point emitted by `D.toFamily` lies strictly above the diagonal. -/
theorem toFamily_fst_lt_snd (D : PersistenceDiagram) (i : Fin D.card) :
    (D.toFamily i).1 < (D.toFamily i).2 := D.fst_lt_snd_of_mem (D.toFamily_mem i)
/-- Mapping `D.toFamily` over `Finset.univ.val` recovers `D.points`. -/
@[grind =] theorem multiset_map_toFamily (D : PersistenceDiagram) :
    Finset.univ.val.map D.toFamily = D.points := by
  classical
  have hlist : List.ofFn D.toFamily = D.points.sort diagLex := List.ext_getElem
    (by rw [List.length_ofFn, Multiset.length_sort, card_def])
    fun k _ _ ↦ by rw [List.getElem_ofFn, toFamily_def]
  rw [Fin.univ_val_map, hlist, Multiset.sort_eq]
/-- Every point `p ∈ D` is attained by `D.toFamily`. -/
theorem exists_mem_toFamily_eq {D : PersistenceDiagram} {p : ℝ × ℝ} (hp : p ∈ D) :
    ∃ i : Fin D.card, D.toFamily i = p := by
  rw [mem_iff, ← D.multiset_map_toFamily] at hp
  rcases Multiset.mem_map.mp hp with ⟨i, _, hi⟩; exact ⟨i, hi⟩
/-- Any finite family `f : ι → ℝ × ℝ` with `Finset.univ.val.map f = D.points` is a permutation
reindexing of `D.toFamily`. -/
theorem exists_equiv_toFamily_comp {ι : Type*} [Fintype ι] {D : PersistenceDiagram}
    {f : ι → ℝ × ℝ} (hf : Finset.univ.val.map f = D.points) :
    ∃ e : ι ≃ Fin D.card, D.toFamily ∘ e = f := by
  classical
  exact Function.exists_equiv_of_occCount_eq fun p ↦ by
    rw [Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ, hf,
      D.multiset_map_toFamily]
/-- Canonical embedding of `PersistenceDiagram` into `AlgebraicTopology.PlanarDiagramSpace`. -/
@[expose] noncomputable def toPlanarDiagramSpace (D : PersistenceDiagram) : PlanarDiagramSpace :=
  PlanarDiagramSpace.ofFamily D.toFamily
theorem toPlanarDiagramSpace_def (D : PersistenceDiagram) :
    D.toPlanarDiagramSpace = PlanarDiagramSpace.ofFamily D.toFamily := rfl
private lemma offDiagMultiset_toFamily (D : PersistenceDiagram) :
    offDiagMultiset D.toFamily = D.points := by
  classical
  rw [offDiagMultiset_def, D.multiset_map_toFamily, Multiset.filter_eq_self]
  exact fun p hp ↦ (D.lt_of_mem p hp).ne
/-- `PersistenceDiagram.toPlanarDiagramSpace` is injective. -/
theorem toPlanarDiagramSpace_injective : Function.Injective toPlanarDiagramSpace := by
  intro D₁ D₂ h; have hoff := congrArg PlanarDiagramSpace.offDiagMultiset h
  simp only [toPlanarDiagramSpace_def, PlanarDiagramSpace.offDiagMultiset_ofFamily,
    offDiagMultiset_toFamily] at hoff; exact PersistenceDiagram.ext hoff
/-- Under `toPlanarDiagramSpace`, `ofBirthElderPairing P` maps to
`PlanarDiagramSpace.ofFamily P.pointFamily`. -/
theorem toPlanarDiagramSpace_ofBirthElderPairing {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {m : ℕ} (P : Submodule.BirthElderPairing R M m) :
    (ofBirthElderPairing P).toPlanarDiagramSpace = PlanarDiagramSpace.ofFamily P.pointFamily := by
  apply PlanarDiagramSpace.offDiagMultiset_injective
  simp only [toPlanarDiagramSpace_def, PlanarDiagramSpace.offDiagMultiset_ofFamily,
    offDiagMultiset_toFamily, ofBirthElderPairing_points_eq_offDiagMultiset]
end PersistenceDiagram
/-! ### Diagonal-padded bijections and matching costs -/
/-- A diagonal-padded bijection between `D₁` and `D₂`, augmenting `D₁.toFamily` and
`D₂.toFamily` with finite multisets of points in `Set.diagonal ℝ`. -/
@[ext]
structure PaddedBijection (D₁ D₂ : PersistenceDiagram) : Type where
  /-- Number of diagonal padding points appended to `D₁`. -/
  leftPadCount : ℕ
  /-- Number of diagonal padding points appended to `D₂`. -/
  rightPadCount : ℕ
  /-- Diagonal padding points appended to `D₁`. -/
  leftPad : Fin leftPadCount → ℝ × ℝ
  /-- Diagonal padding points appended to `D₂`. -/
  rightPad : Fin rightPadCount → ℝ × ℝ
  /-- Every left padding point lies on `Set.diagonal ℝ`. -/
  leftPad_mem_diagonal : ∀ i, leftPad i ∈ Set.diagonal ℝ
  /-- Every right padding point lies on `Set.diagonal ℝ`. -/
  rightPad_mem_diagonal : ∀ j, rightPad j ∈ Set.diagonal ℝ
  /-- Bijection between the padded point index sets. -/
  equiv : Fin D₁.card ⊕ Fin leftPadCount ≃ Fin D₂.card ⊕ Fin rightPadCount
namespace PaddedBijection
section Basic
variable {D₁ D₂ : PersistenceDiagram}
/-- Padded left point family `Fin D₁.card ⊕ Fin γ.leftPadCount → ℝ × ℝ` of `γ`. -/
@[expose] noncomputable def leftPoint (γ : PaddedBijection D₁ D₂) :
    Fin D₁.card ⊕ Fin γ.leftPadCount → ℝ × ℝ := Sum.elim D₁.toFamily γ.leftPad
theorem leftPoint_def (γ : PaddedBijection D₁ D₂) :
    γ.leftPoint = Sum.elim D₁.toFamily γ.leftPad := rfl
@[simp, grind =] theorem leftPoint_inl (γ : PaddedBijection D₁ D₂) (i : Fin D₁.card) :
    γ.leftPoint (Sum.inl i) = D₁.toFamily i := rfl
@[simp, grind =] theorem leftPoint_inr (γ : PaddedBijection D₁ D₂) (l : Fin γ.leftPadCount) :
    γ.leftPoint (Sum.inr l) = γ.leftPad l := rfl
/-- Padded right point family `Fin D₂.card ⊕ Fin γ.rightPadCount → ℝ × ℝ` of `γ`. -/
@[expose] noncomputable def rightPoint (γ : PaddedBijection D₁ D₂) :
    Fin D₂.card ⊕ Fin γ.rightPadCount → ℝ × ℝ := Sum.elim D₂.toFamily γ.rightPad
theorem rightPoint_def (γ : PaddedBijection D₁ D₂) :
    γ.rightPoint = Sum.elim D₂.toFamily γ.rightPad := rfl
@[simp, grind =] theorem rightPoint_inl (γ : PaddedBijection D₁ D₂) (j : Fin D₂.card) :
    γ.rightPoint (Sum.inl j) = D₂.toFamily j := rfl
@[simp, grind =] theorem rightPoint_inr (γ : PaddedBijection D₁ D₂) (r : Fin γ.rightPadCount) :
    γ.rightPoint (Sum.inr r) = γ.rightPad r := rfl
/-- Bottleneck cost $\sup_x \| \mathrm{left}(x) - \mathrm{right}(\gamma(x)) \|_\infty$ of `γ`. -/
@[expose] noncomputable def bottleneckCost (γ : PaddedBijection D₁ D₂) : ℝ :=
  if h : (Finset.univ : Finset (Fin D₁.card ⊕ Fin γ.leftPadCount)).Nonempty then
    Finset.univ.sup' h fun x ↦ dist (γ.leftPoint x) (γ.rightPoint (γ.equiv x)) else 0
theorem bottleneckCost_def (γ : PaddedBijection D₁ D₂) : γ.bottleneckCost =
    if h : (Finset.univ : Finset (Fin D₁.card ⊕ Fin γ.leftPadCount)).Nonempty then
      Finset.univ.sup' h fun x ↦ dist (γ.leftPoint x) (γ.rightPoint (γ.equiv x)) else 0 := rfl
@[simp, grind =] theorem bottleneckCost_of_isEmpty (γ : PaddedBijection D₁ D₂)
    [IsEmpty (Fin D₁.card ⊕ Fin γ.leftPadCount)] : γ.bottleneckCost = 0 := by
  simp [bottleneckCost_def]
@[simp, grind =] theorem bottleneckCost_of_nonempty (γ : PaddedBijection D₁ D₂)
    [Nonempty (Fin D₁.card ⊕ Fin γ.leftPadCount)] : γ.bottleneckCost = Finset.univ.sup'
      Finset.univ_nonempty fun x ↦ dist (γ.leftPoint x) (γ.rightPoint (γ.equiv x)) := by
  simp [bottleneckCost_def, Finset.univ_nonempty]
/-- Every matched pair in `γ` has planar $L^\infty$ distance at most `γ.bottleneckCost`. -/
theorem dist_le_bottleneckCost (γ : PaddedBijection D₁ D₂) (x : Fin D₁.card ⊕ Fin γ.leftPadCount) :
    dist (γ.leftPoint x) (γ.rightPoint (γ.equiv x)) ≤ γ.bottleneckCost := by
  rw [@bottleneckCost_of_nonempty D₁ D₂ γ ⟨x⟩]
  exact Finset.le_sup' (fun y ↦ dist (γ.leftPoint y) (γ.rightPoint (γ.equiv y))) (Finset.mem_univ x)
/-- Nonnegativity of `PaddedBijection.bottleneckCost`. -/
theorem bottleneckCost_nonneg (γ : PaddedBijection D₁ D₂) : 0 ≤ γ.bottleneckCost := by
  by_cases hne : Nonempty (Fin D₁.card ⊕ Fin γ.leftPadCount)
  · obtain ⟨x₀⟩ := hne; exact dist_nonneg.trans (γ.dist_le_bottleneckCost x₀)
  · have : IsEmpty (Fin D₁.card ⊕ Fin γ.leftPadCount) := not_nonempty_iff.mp hne; simp
/-- Upper bound criterion for `γ.bottleneckCost ≤ δ` when `0 ≤ δ`. -/
theorem bottleneckCost_le {γ : PaddedBijection D₁ D₂} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, dist (γ.leftPoint x) (γ.rightPoint (γ.equiv x)) ≤ δ) : γ.bottleneckCost ≤ δ := by
  by_cases hne : Nonempty (Fin D₁.card ⊕ Fin γ.leftPadCount)
  · rw [bottleneckCost_of_nonempty, Finset.sup'_le_iff]; exact fun x _ ↦ h x
  · have : IsEmpty (Fin D₁.card ⊕ Fin γ.leftPadCount) := not_nonempty_iff.mp hne; simpa using hδ
@[grind =] theorem bottleneckCost_le_iff (γ : PaddedBijection D₁ D₂) (δ : ℝ) :
    γ.bottleneckCost ≤ δ ↔ 0 ≤ δ ∧ ∀ x, dist (γ.leftPoint x) (γ.rightPoint (γ.equiv x)) ≤ δ :=
  ⟨fun h ↦ ⟨γ.bottleneckCost_nonneg.trans h, fun x ↦ (γ.dist_le_bottleneckCost x).trans h⟩,
   fun ⟨hδ, h⟩ ↦ bottleneckCost_le hδ h⟩
/-- $p$-Wasserstein cost $(\sum_x \|\mathrm{left}(x) - \mathrm{right}(\gamma(x))\|_\infty^p)^{1/p}$
of `γ`. -/
@[expose] noncomputable def wassersteinCost (p : ℝ) (γ : PaddedBijection D₁ D₂) : ℝ :=
  (∑ x : Fin D₁.card ⊕ Fin γ.leftPadCount,
    dist (γ.leftPoint x) (γ.rightPoint (γ.equiv x)) ^ p) ^ (1 / p)
theorem wassersteinCost_def (p : ℝ) (γ : PaddedBijection D₁ D₂) : γ.wassersteinCost p =
    (∑ x : Fin D₁.card ⊕ Fin γ.leftPadCount,
      dist (γ.leftPoint x) (γ.rightPoint (γ.equiv x)) ^ p) ^ (1 / p) := rfl
/-- Nonnegativity of `PaddedBijection.wassersteinCost`. -/
theorem wassersteinCost_nonneg (p : ℝ) (γ : PaddedBijection D₁ D₂) : 0 ≤ γ.wassersteinCost p :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) (1 / p)
/-- Exact $p$-th power of `γ.wassersteinCost p` when `0 < p`. -/
theorem wassersteinCost_rpow {p : ℝ} (hp : 0 < p) (γ : PaddedBijection D₁ D₂) :
    γ.wassersteinCost p ^ p = ∑ x : Fin D₁.card ⊕ Fin γ.leftPadCount,
      dist (γ.leftPoint x) (γ.rightPoint (γ.equiv x)) ^ p := by
  rw [wassersteinCost_def, one_div]
  exact Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) hp.ne'
@[simp, grind =] theorem wassersteinCost_of_isEmpty {p : ℝ} (hp : 0 < p) (γ : PaddedBijection D₁ D₂)
    [IsEmpty (Fin D₁.card ⊕ Fin γ.leftPadCount)] : γ.wassersteinCost p = 0 := by
  rw [wassersteinCost_def, Fintype.sum_empty]; exact Real.zero_rpow (one_div_ne_zero hp.ne')
end Basic
section Algebra
/-- Trivial diagonal matching `PaddedBijection D₁ D₂` pairing `inl i` with `inr i` (`diagonalProj`)
and `inr j` (`diagonalProj`) with `inl j` via `Equiv.sumComm`. -/
@[expose]
noncomputable def trivialMatching (D₁ D₂ : PersistenceDiagram) : PaddedBijection D₁ D₂ where
  leftPadCount := D₂.card; rightPadCount := D₁.card
  leftPad j := diagonalProj (D₂.toFamily j); rightPad i := diagonalProj (D₁.toFamily i)
  leftPad_mem_diagonal _ := diagonalProj_mem_diagonal _
  rightPad_mem_diagonal _ := diagonalProj_mem_diagonal _
  equiv := Equiv.sumComm (Fin D₁.card) (Fin D₂.card)
theorem trivialMatching_def (D₁ D₂ : PersistenceDiagram) :
    trivialMatching D₁ D₂ =
      { leftPadCount := D₂.card, rightPadCount := D₁.card
        leftPad := fun j ↦ diagonalProj (D₂.toFamily j),
        rightPad := fun i ↦ diagonalProj (D₁.toFamily i),
        leftPad_mem_diagonal := fun _ ↦ diagonalProj_mem_diagonal _,
        rightPad_mem_diagonal := fun _ ↦ diagonalProj_mem_diagonal _,
        equiv := Equiv.sumComm (Fin D₁.card) (Fin D₂.card) } := rfl
@[simp, grind =] theorem trivialMatching_leftPadCount (D₁ D₂ : PersistenceDiagram) :
    (trivialMatching D₁ D₂).leftPadCount = D₂.card := rfl
@[simp, grind =] theorem trivialMatching_rightPadCount (D₁ D₂ : PersistenceDiagram) :
    (trivialMatching D₁ D₂).rightPadCount = D₁.card := rfl
@[simp, grind =] theorem trivialMatching_leftPad (D₁ D₂ : PersistenceDiagram) (j : Fin D₂.card) :
    (trivialMatching D₁ D₂).leftPad j = diagonalProj (D₂.toFamily j) := rfl
@[simp, grind =] theorem trivialMatching_rightPad (D₁ D₂ : PersistenceDiagram) (i : Fin D₁.card) :
    (trivialMatching D₁ D₂).rightPad i = diagonalProj (D₁.toFamily i) := rfl
@[simp, grind =] theorem trivialMatching_equiv (D₁ D₂ : PersistenceDiagram) :
    (trivialMatching D₁ D₂).equiv = Equiv.sumComm (Fin D₁.card) (Fin D₂.card) := rfl
/-- Upper-bound characterization of `(trivialMatching D₁ D₂).bottleneckCost`. -/
theorem trivialMatching_bottleneckCost_le_iff (D₁ D₂ : PersistenceDiagram) (δ : ℝ) :
    (trivialMatching D₁ D₂).bottleneckCost ≤ δ ↔ 0 ≤ δ ∧
      (∀ i : Fin D₁.card, dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ≤ δ) ∧
      (∀ j : Fin D₂.card, dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ≤ δ) := by
  rw [bottleneckCost_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun j ↦ ?_⟩, fun ⟨h₁, h₂⟩ x ↦ ?_⟩
  · have h' := h (Sum.inr j); change dist (diagonalProj (D₂.toFamily j)) (D₂.toFamily j) ≤ δ at h'
    rwa [dist_comm] at h'
  · rcases x with i | j; · exact h₁ i
    · change dist (diagonalProj (D₂.toFamily j)) (D₂.toFamily j) ≤ δ; rw [dist_comm]; exact h₂ j

/-- Explicit bottleneck cost of `PaddedBijection.trivialMatching D₁ D₂`. -/
theorem trivialMatching_bottleneckCost (D₁ D₂ : PersistenceDiagram) :
    (trivialMatching D₁ D₂).bottleneckCost =
      max
        (if h₁ : (Finset.univ : Finset (Fin D₁.card)).Nonempty then
          Finset.univ.sup' h₁ fun i ↦ dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) else 0)
        (if h₂ : (Finset.univ : Finset (Fin D₂.card)).Nonempty then
          Finset.univ.sup' h₂ fun j ↦ dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j))
        else 0) := by
  apply le_antisymm
  · rw [trivialMatching_bottleneckCost_le_iff]; refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases h₁ : (Finset.univ : Finset (Fin D₁.card)).Nonempty
      · rw [dite_eq_left h₁]; exact le_max_of_le_left
          ((dist_nonneg : 0 ≤ dist (D₁.toFamily h₁.choose) (diagonalProj _)).trans
            (Finset.le_sup' (fun i ↦ dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)))
              h₁.choose_spec))
      · rw [dite_eq_right h₁]; exact le_max_left (0 : ℝ) _
    · rw [dite_eq_left ⟨i, Finset.mem_univ i⟩]
      exact (Finset.le_sup' (fun i' ↦ dist (D₁.toFamily i') (diagonalProj (D₁.toFamily i')))
        (Finset.mem_univ i)).trans (le_max_left _ _)
    · have hne : (Finset.univ : Finset (Fin D₂.card)).Nonempty := ⟨j, Finset.mem_univ j⟩
      rw [dite_eq_left hne]
      exact (Finset.le_sup' (fun j' ↦ dist (D₂.toFamily j') (diagonalProj (D₂.toFamily j')))
        (Finset.mem_univ j)).trans (le_max_right _ _)
  · rw [max_le_iff]; refine ⟨?_, ?_⟩
    · split_ifs
      · exact (Finset.sup'_le_iff _ _).mpr fun i _ ↦
          ((trivialMatching_bottleneckCost_le_iff D₁ D₂ _).mp le_rfl).2.1 i
      · exact (trivialMatching D₁ D₂).bottleneckCost_nonneg
    · split_ifs
      · exact (Finset.sup'_le_iff _ _).mpr fun j _ ↦
          ((trivialMatching_bottleneckCost_le_iff D₁ D₂ _).mp le_rfl).2.2 j
      · exact (trivialMatching D₁ D₂).bottleneckCost_nonneg
/-- Exact $p$-th power of `(trivialMatching D₁ D₂).wassersteinCost p` for `0 < p`. -/
theorem trivialMatching_wassersteinCost_rpow {p : ℝ} (hp : 0 < p) (D₁ D₂ : PersistenceDiagram) :
    (trivialMatching D₁ D₂).wassersteinCost p ^ p =
      (∑ i : Fin D₁.card, dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ^ p) +
        (∑ j : Fin D₂.card, dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p) := by
  rw [wassersteinCost_rpow hp, Fintype.sum_sum_type]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    change dist (diagonalProj (D₂.toFamily j)) (D₂.toFamily j) ^ p = _; rw [dist_comm]
/-- Construct a diagonal-padded bijection from `m : Fin D₁.card ≃. Fin D₂.card` by padding
only unmatched points with their diagonal midpoint projections. -/
@[expose] noncomputable def ofPEquiv (D₁ D₂ : PersistenceDiagram) (m : Fin D₁.card ≃. Fin D₂.card) :
    PaddedBijection D₁ D₂ := by
  classical
  let e₁ := Fintype.equivFin {i : Fin D₁.card // ¬ (m i).isSome}
  let e₂ := Fintype.equivFin {j : Fin D₂.card // ¬ (m.symm j).isSome}
  exact
    { leftPadCount := Fintype.card {j : Fin D₂.card // ¬ (m.symm j).isSome}
      rightPadCount := Fintype.card {i : Fin D₁.card // ¬ (m i).isSome}
      leftPad := fun k ↦ diagonalProj (D₂.toFamily (e₂.symm k).val)
      rightPad := fun k ↦ diagonalProj (D₁.toFamily (e₁.symm k).val)
      leftPad_mem_diagonal := fun _ ↦ diagonalProj_mem_diagonal _
      rightPad_mem_diagonal := fun _ ↦ diagonalProj_mem_diagonal _
      equiv :=
        { toFun := fun
            | Sum.inl i => if hi : (m i).isSome then Sum.inl (Option.get (m i) hi)
              else Sum.inr (e₁ ⟨i, hi⟩)
            | Sum.inr k => Sum.inl (e₂.symm k).val
          invFun := fun
            | Sum.inl j => if hj : (m.symm j).isSome then Sum.inl (Option.get (m.symm j) hj)
              else Sum.inr (e₂ ⟨j, hj⟩)
            | Sum.inr k => Sum.inl (e₁.symm k).val
          left_inv := fun
            | Sum.inl i => by
              by_cases hi : (m i).isSome
              · have hs : m.symm (Option.get (m i) hi) = some i :=
                  (m.eq_some_iff).mpr (Option.some_get hi).symm
                have hjs : (m.symm (Option.get (m i) hi)).isSome := by
                  rw [hs]; exact Option.isSome_some
                dsimp only; rw [dite_eq_left hi]; dsimp only; rw [dite_eq_left hjs]
                congr 1; exact Option.some.inj ((Option.some_get _).trans hs)
              · dsimp only; rw [dite_eq_right hi]; dsimp only
                congr 1; exact congrArg Subtype.val (e₁.symm_apply_apply ⟨i, hi⟩)
            | Sum.inr k => by
              dsimp only; rw [dite_eq_right
                  (e₂.symm k).property]; congr 1; exact e₂.apply_symm_apply k
          right_inv := fun
            | Sum.inl j => by
              by_cases hj : (m.symm j).isSome
              · have hf : m (Option.get (m.symm j) hj) = some j :=
                  (m.eq_some_iff).mp (Option.some_get hj).symm
                have his : (m (Option.get (m.symm j) hj)).isSome := by
                  rw [hf]; exact Option.isSome_some
                dsimp only; rw [dite_eq_left hj]; dsimp only; rw [dite_eq_left his]
                congr 1; exact Option.some.inj ((Option.some_get _).trans hf)
              · dsimp only; rw [dite_eq_right hj]; dsimp only
                congr 1; exact congrArg Subtype.val (e₂.symm_apply_apply ⟨j, hj⟩)
            | Sum.inr k => by
              dsimp only; rw [dite_eq_right
                  (e₁.symm k).property]; congr 1; exact e₁.apply_symm_apply k } }

private lemma ofPEquiv_pair_inl_some (D₁ D₂ : PersistenceDiagram) (m : Fin D₁.card ≃. Fin D₂.card)
    {i : Fin D₁.card} {j : Fin D₂.card} (h : m i = some j) :
    (ofPEquiv D₁ D₂ m).rightPoint ((ofPEquiv D₁ D₂ m).equiv (Sum.inl i)) = D₂.toFamily j := by
  classical
  dsimp only [ofPEquiv, rightPoint_def]
  have hi : (m i).isSome := by rw [h]; exact Option.isSome_some
  change Sum.elim D₂.toFamily _
    (if hi' : (m i).isSome then Sum.inl (Option.get (m i) hi') else _) = D₂.toFamily j
  rw [dite_eq_left hi, Sum.elim_inl]
  exact congrArg D₂.toFamily (Option.some.inj ((Option.some_get hi).trans h))
private lemma ofPEquiv_pair_inl_none (D₁ D₂ : PersistenceDiagram) (m : Fin D₁.card ≃. Fin D₂.card)
    {i : Fin D₁.card} (h : m i = none) :
    (ofPEquiv D₁ D₂ m).rightPoint ((ofPEquiv D₁ D₂ m).equiv (Sum.inl i)) =
      diagonalProj (D₁.toFamily i) := by
  classical
  dsimp only [ofPEquiv, rightPoint_def]
  have hi : ¬ (m i).isSome := by rw [h]; simp
  let e₁ := Fintype.equivFin {i' : Fin D₁.card // ¬ (m i').isSome}
  change Sum.elim D₂.toFamily (fun k ↦ diagonalProj (D₁.toFamily (e₁.symm k).val))
    (if hi' : (m i).isSome then _ else Sum.inr (e₁ ⟨i, hi'⟩)) = diagonalProj (D₁.toFamily i)
  rw [dite_eq_right hi, Sum.elim_inr, Equiv.symm_apply_apply]
private lemma ofPEquiv_inr_spec (D₁ D₂ : PersistenceDiagram) (m : Fin D₁.card ≃. Fin D₂.card) :
    ∃ e : Fin (ofPEquiv D₁ D₂ m).leftPadCount ≃ {j : Fin D₂.card // m.symm j = none},
      ∀ k, (ofPEquiv D₁ D₂ m).leftPad k = diagonalProj (D₂.toFamily (e k).val) ∧
        (ofPEquiv D₁ D₂ m).equiv (Sum.inr k) = Sum.inl (e k).val := by
  classical
  dsimp only [ofPEquiv]
  refine ⟨(Fintype.equivFin _).symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ Option.not_isSome_iff_eq_none), fun _ ↦ ⟨rfl, rfl⟩⟩
end Algebra
end PaddedBijection
/-! ### Partial-equivalence bottleneck and Wasserstein distances -/
section BottleneckAndWasserstein
/-- Bottleneck matching cost of a partial equivalence `m : Fin D₁.card ≃. Fin D₂.card`. -/
@[expose] noncomputable def bottleneckMatchingCost (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) : ℝ :=
  max
    (if h₁ : (Finset.univ : Finset (Fin D₁.card)).Nonempty then
      Finset.univ.sup' h₁ fun i ↦ match m i with
        | some j => dist (D₁.toFamily i) (D₂.toFamily j)
        | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) else 0)
    (if h₂ : (Finset.univ : Finset (Fin D₂.card)).Nonempty then
      Finset.univ.sup' h₂ fun j ↦ match m.symm j with
        | some i => dist (D₁.toFamily i) (D₂.toFamily j)
        | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) else 0)
theorem bottleneckMatchingCost_def (D₁ D₂ : PersistenceDiagram) (m : Fin D₁.card ≃. Fin D₂.card) :
    bottleneckMatchingCost D₁ D₂ m = max
      (if h₁ : (Finset.univ : Finset (Fin D₁.card)).Nonempty then
        Finset.univ.sup' h₁ fun i ↦ match m i with
          | some j => dist (D₁.toFamily i) (D₂.toFamily j)
          | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) else 0)
      (if h₂ : (Finset.univ : Finset (Fin D₂.card)).Nonempty then
        Finset.univ.sup' h₂ fun j ↦ match m.symm j with
          | some i => dist (D₁.toFamily i) (D₂.toFamily j)
          | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) else 0) := rfl
private lemma leftCost_le_bottleneckMatchingCost (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) (i : Fin D₁.card) :
    (match m i with
      | some j => dist (D₁.toFamily i) (D₂.toFamily j)
      | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i))) ≤
      bottleneckMatchingCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset (Fin D₁.card)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [bottleneckMatchingCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (fun i' ↦ match m i' with
    | some j => dist (D₁.toFamily i') (D₂.toFamily j)
    | none => dist (D₁.toFamily i') (diagonalProj (D₁.toFamily i')))
    (Finset.mem_univ i)).trans (le_max_left _ _)
private lemma rightCost_le_bottleneckMatchingCost (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) (j : Fin D₂.card) :
    (match m.symm j with
      | some i => dist (D₁.toFamily i) (D₂.toFamily j)
      | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j))) ≤
      bottleneckMatchingCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset (Fin D₂.card)).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [bottleneckMatchingCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (fun j' ↦ match m.symm j' with
    | some i => dist (D₁.toFamily i) (D₂.toFamily j')
    | none => dist (D₂.toFamily j') (diagonalProj (D₂.toFamily j')))
    (Finset.mem_univ j)).trans (le_max_right _ _)
/-- Nonnegativity of `bottleneckMatchingCost`. -/
theorem bottleneckMatchingCost_nonneg (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) : 0 ≤ bottleneckMatchingCost D₁ D₂ m := by
  by_cases h₁ : (Finset.univ : Finset (Fin D₁.card)).Nonempty
  · have h0 : 0 ≤ match m h₁.choose with
        | some j => dist (D₁.toFamily h₁.choose) (D₂.toFamily j)
        | none => dist (D₁.toFamily h₁.choose) (diagonalProj (D₁.toFamily h₁.choose)) := by
      rcases m h₁.choose with _ | _ <;> exact dist_nonneg
    exact h0.trans (leftCost_le_bottleneckMatchingCost D₁ D₂ m h₁.choose)
  · rw [bottleneckMatchingCost_def, dite_eq_right h₁]; exact le_max_left _ _
@[grind =] theorem bottleneckMatchingCost_le_iff (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) (δ : ℝ) :
    bottleneckMatchingCost D₁ D₂ m ≤ δ ↔ 0 ≤ δ ∧
      (∀ i j, m i = some j → dist (D₁.toFamily i) (D₂.toFamily j) ≤ δ) ∧
      (∀ i, m i = none → dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ≤ δ) ∧
      (∀ j, m.symm j = none → dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ≤ δ) := by
  constructor
  · intro h; refine ⟨(bottleneckMatchingCost_nonneg D₁ D₂ m).trans h, fun i j hij ↦ ?_,
      fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hL := (leftCost_le_bottleneckMatchingCost D₁ D₂ m i).trans h; rwa [hij] at hL
    · have hL := (leftCost_le_bottleneckMatchingCost D₁ D₂ m i).trans h; rwa [hi] at hL
    · have hR := (rightCost_le_bottleneckMatchingCost D₁ D₂ m j).trans h; rwa [hj] at hR
  · rintro ⟨hδ, hpair, hleft, hright⟩; rw [bottleneckMatchingCost_def, max_le_iff]; refine ⟨?_, ?_⟩
    · split_ifs
      · exact (Finset.sup'_le_iff _ _).mpr fun i _ ↦ by
          rcases hi : m i with _ | j <;> [exact hleft i hi; exact hpair i j hi]
      · exact hδ
    · split_ifs
      · exact (Finset.sup'_le_iff _ _).mpr fun j _ ↦ by
          rcases hj : m.symm j with _ | i <;>
            [exact hright j hj; exact hpair i j ((m.eq_some_iff).mp hj)]
      · exact hδ
/-- Symmetry of `bottleneckMatchingCost` under `PEquiv.symm`. -/
theorem bottleneckMatchingCost_symm (D₁ D₂ : PersistenceDiagram) (m : Fin D₁.card ≃. Fin D₂.card) :
    bottleneckMatchingCost D₂ D₁ m.symm = bottleneckMatchingCost D₁ D₂ m := by
  apply le_antisymm <;> rw [bottleneckMatchingCost_le_iff]
  · have h := (bottleneckMatchingCost_le_iff D₁ D₂ m _).mp le_rfl
    exact ⟨h.1, fun j i hji ↦ dist_comm (D₂.toFamily j) (D₁.toFamily i) ▸
      h.2.1 i j ((m.eq_some_iff).mp hji), h.2.2.2, by simpa using h.2.2.1⟩
  · have h := (bottleneckMatchingCost_le_iff D₂ D₁ m.symm _).mp le_rfl
    exact ⟨h.1, fun i j hij ↦ dist_comm (D₁.toFamily i) (D₂.toFamily j) ▸
      h.2.1 j i ((m.eq_some_iff).mpr hij), by simpa using h.2.2.2, h.2.2.1⟩
/-- Bottleneck distance $W_\infty(D_1, D_2)$. -/
@[expose] noncomputable def bottleneckDist (D₁ D₂ : PersistenceDiagram) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (bottleneckMatchingCost D₁ D₂)
theorem bottleneckDist_def (D₁ D₂ : PersistenceDiagram) :
    bottleneckDist D₁ D₂ = Finset.univ.inf' Finset.univ_nonempty (bottleneckMatchingCost D₁ D₂) :=
  rfl
/-- Attainment of `bottleneckDist` by an optimal partial equivalence. -/
theorem exists_pequiv_bottleneckMatchingCost_eq (D₁ D₂ : PersistenceDiagram) :
    ∃ m : Fin D₁.card ≃. Fin D₂.card, bottleneckMatchingCost D₁ D₂ m = bottleneckDist D₁ D₂ :=
  let ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (bottleneckMatchingCost D₁ D₂)
  ⟨m, hm.symm⟩
/-- Every partial equivalence has bottleneck matching cost at least `bottleneckDist D₁ D₂`. -/
theorem bottleneckDist_le_bottleneckMatchingCost (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) : bottleneckDist D₁ D₂ ≤ bottleneckMatchingCost D₁ D₂ m :=
  Finset.inf'_le (bottleneckMatchingCost D₁ D₂) (Finset.mem_univ m)
theorem bottleneckDist_le_iff (D₁ D₂ : PersistenceDiagram) (δ : ℝ) : bottleneckDist D₁ D₂ ≤ δ ↔
    ∃ m : Fin D₁.card ≃. Fin D₂.card, bottleneckMatchingCost D₁ D₂ m ≤ δ := by
  rw [bottleneckDist_def, Finset.inf'_le_iff]
  exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_univ m, hm⟩⟩
theorem le_bottleneckDist_iff (D₁ D₂ : PersistenceDiagram) (δ : ℝ) : δ ≤ bottleneckDist D₁ D₂ ↔
    ∀ m : Fin D₁.card ≃. Fin D₂.card, δ ≤ bottleneckMatchingCost D₁ D₂ m := by
  rw [bottleneckDist_def, Finset.le_inf'_iff]
  exact ⟨fun h m ↦ h m (Finset.mem_univ m), fun h m _ ↦ h m⟩
/-- $p$-Wasserstein matching cost of a partial equivalence `m : Fin D₁.card ≃. Fin D₂.card`. -/
@[expose] noncomputable def wassersteinMatchingCost (p : ℝ) (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) : ℝ :=
  ((∑ i : Fin D₁.card, match m i with
      | some j => dist (D₁.toFamily i) (D₂.toFamily j) ^ p
      | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ^ p) +
    (∑ j : Fin D₂.card, match m.symm j with
      | some _ => 0
      | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p)) ^ (1 / p)
theorem wassersteinMatchingCost_def (p : ℝ) (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) : wassersteinMatchingCost p D₁ D₂ m =
      ((∑ i : Fin D₁.card, match m i with
          | some j => dist (D₁.toFamily i) (D₂.toFamily j) ^ p
          | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ^ p) +
        (∑ j : Fin D₂.card, match m.symm j with
          | some _ => 0
          | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p)) ^ (1 / p) := rfl
private lemma wassersteinMatchingCost_inner_nonneg (p : ℝ) (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) : 0 ≤ (∑ i : Fin D₁.card, match m i with
        | some j => dist (D₁.toFamily i) (D₂.toFamily j) ^ p
        | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ^ p) +
      (∑ j : Fin D₂.card, match m.symm j with
        | some _ => 0 | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p) :=
  add_nonneg
    (Finset.sum_nonneg fun i _ ↦ by rcases m i with _ | _ <;> exact Real.rpow_nonneg dist_nonneg p)
    (Finset.sum_nonneg fun j _ ↦ by
      rcases m.symm j with _ | _ <;> [exact Real.rpow_nonneg dist_nonneg p; exact le_rfl])
/-- Nonnegativity of `wassersteinMatchingCost`. -/
theorem wassersteinMatchingCost_nonneg (p : ℝ) (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) : 0 ≤ wassersteinMatchingCost p D₁ D₂ m :=
  Real.rpow_nonneg (wassersteinMatchingCost_inner_nonneg p D₁ D₂ m) (1 / p)
/-- Exact $p$-th power of `wassersteinMatchingCost` when `0 < p`. -/
theorem wassersteinMatchingCost_rpow {p : ℝ} (hp : 0 < p) (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) : wassersteinMatchingCost p D₁ D₂ m ^ p =
      (∑ i : Fin D₁.card, match m i with
          | some j => dist (D₁.toFamily i) (D₂.toFamily j) ^ p
          | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ^ p) +
        (∑ j : Fin D₂.card, match m.symm j with
          | some _ => 0
          | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p) := by
  rw [wassersteinMatchingCost_def, one_div]
  exact Real.rpow_inv_rpow (wassersteinMatchingCost_inner_nonneg p D₁ D₂ m) hp.ne'

private lemma sum_pequiv_some_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (m : ι₁ ≃. ι₂) (p : ι₁ → Prop) (q : ι₂ → Prop) [DecidablePred p] [DecidablePred q]
    (hp_some : ∀ i, p i → (m i).isSome) (hq_some : ∀ j, q j → (m.symm j).isSome)
    (hpq : ∀ i j, m i = some j → (p i ↔ q j))
    (F : ι₁ → ι₂ → ℝ) (G : ι₂ → ι₁ → ℝ) (hFG : ∀ i j, m i = some j → F i j = G j i) :
    (∑ i ∈ Finset.univ.filter p, Option.elim (m i) 0 (F i)) =
      ∑ j ∈ Finset.univ.filter q, Option.elim (m.symm j) 0 (G j) := by
  refine Finset.sum_bij'
    (fun i hi ↦ Option.get (m i) (hp_some i (Finset.mem_filter.mp hi).2))
    (fun j hj ↦ Option.get (m.symm j) (hq_some j (Finset.mem_filter.mp hj).2))
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hpq i _ (Option.some_get _).symm).mp (Finset.mem_filter.mp hi).2⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hpq _ j ((m.eq_some_iff).mp (Option.some_get _).symm)).mpr (Finset.mem_filter.mp hj).2⟩)
    (fun i hi ↦ Option.some.inj ((Option.some_get _).trans
      ((m.eq_some_iff).mpr (Option.some_get (hp_some i (Finset.mem_filter.mp hi).2)).symm)))
    (fun j hj ↦ Option.some.inj ((Option.some_get _).trans
      ((m.eq_some_iff).mp (Option.some_get (hq_some j (Finset.mem_filter.mp hj).2)).symm)))
    (fun i hi ↦ by
      set j := Option.get (m i) (hp_some i (Finset.mem_filter.mp hi).2)
      have hmi : m i = some j := (Option.some_get _).symm
      rw [hmi, (m.eq_some_iff).mpr hmi]; exact hFG i j hmi)

/-- Symmetry of `wassersteinMatchingCost` under `PEquiv.symm`. -/
theorem wassersteinMatchingCost_symm (p : ℝ) (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) :
    wassersteinMatchingCost p D₂ D₁ m.symm = wassersteinMatchingCost p D₁ D₂ m := by
  rw [wassersteinMatchingCost_def, wassersteinMatchingCost_def]; congr 1
  have hL : (∑ i : Fin D₂.card, match m.symm i with
        | some j => dist (D₂.toFamily i) (D₁.toFamily j) ^ p
        | none => dist (D₂.toFamily i) (diagonalProj (D₂.toFamily i)) ^ p) =
      (∑ j : Fin D₂.card, Option.elim (m.symm j) 0
          fun i ↦ dist (D₂.toFamily j) (D₁.toFamily i) ^ p) +
        ∑ j : Fin D₂.card, match m.symm j with
          | some _ => 0 | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rcases m.symm j with _ | _ <;> simp
  have hR : (∑ i : Fin D₁.card, match m i with
        | some j => dist (D₁.toFamily i) (D₂.toFamily j) ^ p
        | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ^ p) =
      (∑ i : Fin D₁.card, Option.elim (m i) 0
          fun j ↦ dist (D₁.toFamily i) (D₂.toFamily j) ^ p) +
        ∑ j : Fin D₁.card, match m.symm.symm j with
          | some _ => 0 | none => dist (D₁.toFamily j) (diagonalProj (D₁.toFamily j)) ^ p := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [PEquiv.symm_symm]; rcases m i with _ | _ <;> simp
  have hmatch :
      (∑ i : Fin D₁.card, Option.elim (m i) 0 fun j ↦ dist (D₁.toFamily i) (D₂.toFamily j) ^ p) =
        ∑ j : Fin D₂.card,
          Option.elim (m.symm j) 0 fun i ↦ dist (D₂.toFamily j) (D₁.toFamily i) ^ p := by
    rw [← Finset.sum_filter_of_ne (p := fun i ↦ (m i).isSome) (fun i _ h ↦ by
        rcases hs : m i with _ | _ <;> [exact absurd rfl (by rw [hs] at h; exact h); simp]),
      ← Finset.sum_filter_of_ne (p := fun j ↦ (m.symm j).isSome) (fun j _ h ↦ by
        rcases hs : m.symm j with _ | _ <;> [exact absurd rfl (by rw [hs] at h; exact h); simp])]
    exact sum_pequiv_some_eq m (fun i ↦ (m i).isSome) (fun j ↦ (m.symm j).isSome)
      (fun _ h ↦ h) (fun _ h ↦ h) (fun i j hij ↦ by simp [hij, (m.eq_some_iff).mpr hij])
      (fun i j ↦ dist (D₁.toFamily i) (D₂.toFamily j) ^ p)
      (fun j i ↦ dist (D₂.toFamily j) (D₁.toFamily i) ^ p) fun i j _ ↦ by rw [dist_comm]
  rw [hL, hR, hmatch]; ring
/-- $p$-Wasserstein distance $W_p(D_1, D_2)$. -/
@[expose] noncomputable def wassersteinDist (p : ℝ) (D₁ D₂ : PersistenceDiagram) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (wassersteinMatchingCost p D₁ D₂)
theorem wassersteinDist_def (p : ℝ) (D₁ D₂ : PersistenceDiagram) :
    wassersteinDist p D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty (wassersteinMatchingCost p D₁ D₂) := rfl
/-- Attainment of `wassersteinDist` by an optimal partial equivalence. -/
theorem exists_pequiv_wassersteinMatchingCost_eq (p : ℝ) (D₁ D₂ : PersistenceDiagram) :
    ∃ m : Fin D₁.card ≃. Fin D₂.card,
      wassersteinMatchingCost p D₁ D₂ m = wassersteinDist p D₁ D₂ :=
  let ⟨m, _, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (wassersteinMatchingCost p D₁ D₂)
  ⟨m, hm.symm⟩
/-- Every partial equivalence has $p$-Wasserstein matching cost at least `wassersteinDist`. -/
theorem wassersteinDist_le_wassersteinMatchingCost (p : ℝ) (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) :
    wassersteinDist p D₁ D₂ ≤ wassersteinMatchingCost p D₁ D₂ m :=
  Finset.inf'_le (wassersteinMatchingCost p D₁ D₂) (Finset.mem_univ m)
theorem wassersteinDist_le_iff (p : ℝ) (D₁ D₂ : PersistenceDiagram) (δ : ℝ) :
    wassersteinDist p D₁ D₂ ≤ δ ↔ ∃ m : Fin D₁.card ≃. Fin D₂.card,
      wassersteinMatchingCost p D₁ D₂ m ≤ δ := by
  rw [wassersteinDist_def, Finset.inf'_le_iff]
  exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_univ m, hm⟩⟩
theorem le_wassersteinDist_iff (p : ℝ) (D₁ D₂ : PersistenceDiagram) (δ : ℝ) :
    δ ≤ wassersteinDist p D₁ D₂ ↔ ∀ m : Fin D₁.card ≃. Fin D₂.card,
      δ ≤ wassersteinMatchingCost p D₁ D₂ m := by
  rw [wassersteinDist_def, Finset.le_inf'_iff]
  exact ⟨fun h m ↦ h m (Finset.mem_univ m), fun h m _ ↦ h m⟩
/-- Predicate asserting that `γ : PaddedBijection D₁ D₂` is a perfect bottleneck matching. -/
@[expose]
def IsPerfectBottleneckMatching {D₁ D₂ : PersistenceDiagram} (γ : PaddedBijection D₁ D₂) : Prop :=
  γ.bottleneckCost = bottleneckDist D₁ D₂
@[simp, grind =] theorem isPerfectBottleneckMatching_iff {D₁ D₂ : PersistenceDiagram}
    (γ : PaddedBijection D₁ D₂) :
    IsPerfectBottleneckMatching γ ↔ γ.bottleneckCost = bottleneckDist D₁ D₂ := Iff.rfl
/-- Predicate asserting that `γ : PaddedBijection D₁ D₂` is a perfect $p$-Wasserstein matching.
-/
@[expose] def IsPerfectWassersteinMatching (p : ℝ) {D₁ D₂ : PersistenceDiagram}
    (γ : PaddedBijection D₁ D₂) : Prop := γ.wassersteinCost p = wassersteinDist p D₁ D₂
@[simp, grind =] theorem isPerfectWassersteinMatching_iff (p : ℝ) {D₁ D₂ : PersistenceDiagram}
    (γ : PaddedBijection D₁ D₂) :
    IsPerfectWassersteinMatching p γ ↔ γ.wassersteinCost p = wassersteinDist p D₁ D₂ := Iff.rfl
namespace PaddedBijection

/-- `PaddedBijection.ofPEquiv` preserves bottleneck matching cost. -/
theorem ofPEquiv_bottleneckCost (D₁ D₂ : PersistenceDiagram) (m : Fin D₁.card ≃. Fin D₂.card) :
    (ofPEquiv D₁ D₂ m).bottleneckCost = bottleneckMatchingCost D₁ D₂ m := by
  obtain ⟨e, he⟩ := ofPEquiv_inr_spec D₁ D₂ m; apply le_antisymm
  · refine bottleneckCost_le (bottleneckMatchingCost_nonneg D₁ D₂ m) fun x ↦ ?_; rcases x with i | k
    · rcases hi : m i with _ | j
      · rw [leftPoint_inl, ofPEquiv_pair_inl_none D₁ D₂ m hi]
        have hL := leftCost_le_bottleneckMatchingCost D₁ D₂ m i; rwa [hi] at hL
      · rw [leftPoint_inl, ofPEquiv_pair_inl_some D₁ D₂ m hi]
        have hL := leftCost_le_bottleneckMatchingCost D₁ D₂ m i; rwa [hi] at hL
    · rw [leftPoint_inr, (he k).1, (he k).2, rightPoint_inl, dist_comm]
      have hR := rightCost_le_bottleneckMatchingCost D₁ D₂ m (e k).val; rwa [(e k).property] at hR
  · rw [bottleneckMatchingCost_le_iff]
    refine ⟨(ofPEquiv D₁ D₂ m).bottleneckCost_nonneg, fun i j hij ↦ ?_, fun i hi ↦ ?_,
      fun j hj ↦ ?_⟩
    · have h := (ofPEquiv D₁ D₂ m).dist_le_bottleneckCost (Sum.inl i)
      rwa [leftPoint_inl, ofPEquiv_pair_inl_some D₁ D₂ m hij] at h
    · have h := (ofPEquiv D₁ D₂ m).dist_le_bottleneckCost (Sum.inl i)
      rwa [leftPoint_inl, ofPEquiv_pair_inl_none D₁ D₂ m hi] at h
    · have h := (ofPEquiv D₁ D₂ m).dist_le_bottleneckCost (Sum.inr (e.symm ⟨j, hj⟩))
      rw [leftPoint_inr, (he _).1, (he _).2, rightPoint_inl, Equiv.apply_symm_apply, dist_comm]
        at h; exact h
/-- `PaddedBijection.ofPEquiv` preserves $p$-Wasserstein matching cost. -/
theorem ofPEquiv_wassersteinCost (p : ℝ) (D₁ D₂ : PersistenceDiagram)
    (m : Fin D₁.card ≃. Fin D₂.card) :
    (ofPEquiv D₁ D₂ m).wassersteinCost p = wassersteinMatchingCost p D₁ D₂ m := by
  classical
  obtain ⟨e, he⟩ := ofPEquiv_inr_spec D₁ D₂ m
  rw [wassersteinCost_def, wassersteinMatchingCost_def, Fintype.sum_sum_type]; congr 1; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases hi : m i with _ | j
    · rw [leftPoint_inl, ofPEquiv_pair_inl_none D₁ D₂ m hi]
    · rw [leftPoint_inl, ofPEquiv_pair_inl_some D₁ D₂ m hi]
  · have hL : (∑ k : Fin (ofPEquiv D₁ D₂ m).leftPadCount, dist ((ofPEquiv D₁ D₂ m).leftPoint
        (Sum.inr k)) ((ofPEquiv D₁ D₂ m).rightPoint ((ofPEquiv D₁ D₂ m).equiv (Sum.inr k))) ^ p) =
        ∑ j ∈ Finset.univ.filter fun j ↦ m.symm j = none,
          dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p :=
      (Fintype.sum_equiv e _ _ fun k ↦ by
        rw [leftPoint_inr, (he k).1, (he k).2, rightPoint_inl, dist_comm]).trans
        (Finset.sum_subtype (Finset.univ.filter fun j ↦ m.symm j = none)
          (p := fun j ↦ m.symm j = none)
          (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))
          (fun j ↦ dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p)).symm
    rw [hL]; symm
    rw [← Finset.sum_filter_of_ne (p := fun j ↦ m.symm j = none) fun j _ h ↦ by
      rcases hs : m.symm j with _ | _ <;> [rfl; exact absurd rfl (by rw [hs] at h; exact h)]]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
end PaddedBijection
/-! ### Equivalence between partial-equivalence distances and `PaddedBijection` infima -/
private def restrictPEquiv {D₁ D₂ : PersistenceDiagram} (γ : PaddedBijection D₁ D₂) :
    Fin D₁.card ≃. Fin D₂.card where
  toFun i := match γ.equiv (Sum.inl i) with | Sum.inl j => some j | Sum.inr _ => none
  invFun j := match γ.equiv.symm (Sum.inl j) with | Sum.inl i => some i | Sum.inr _ => none
  inv i j := by
    constructor
    · intro h; rcases hs : γ.equiv.symm (Sum.inl j) with i' | _
      · rw [hs] at h; cases Option.some.inj h; rw [← (γ.equiv.symm_apply_eq).mp hs]
      · rw [hs] at h; cases h
    · intro h; rcases hs : γ.equiv (Sum.inl i) with j' | _
      · rw [hs] at h; cases Option.some.inj h; rw [← (γ.equiv.eq_symm_apply).mpr hs]
      · rw [hs] at h; cases h
/-- `bottleneckDist D₁ D₂` is at most `γ.bottleneckCost` for every `γ : PaddedBijection D₁ D₂`. -/
theorem bottleneckDist_le_paddedBottleneckCost {D₁ D₂ : PersistenceDiagram}
    (γ : PaddedBijection D₁ D₂) : bottleneckDist D₁ D₂ ≤ γ.bottleneckCost := by
  let m := restrictPEquiv γ; refine (bottleneckDist_le_bottleneckMatchingCost D₁ D₂ m).trans ?_
  rw [bottleneckMatchingCost_le_iff]
  refine ⟨γ.bottleneckCost_nonneg, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have heq : γ.equiv (Sum.inl i) = Sum.inl j := by
      change (match γ.equiv (Sum.inl i) with | Sum.inl j' => some j' | Sum.inr _ => none) =
        some j at hij
      rcases hs : γ.equiv (Sum.inl i) with j' | _
      · rw [hs] at hij; cases Option.some.inj hij; rfl
      · rw [hs] at hij; cases hij
    have h := γ.dist_le_bottleneckCost (Sum.inl i)
    rwa [γ.leftPoint_inl, heq, γ.rightPoint_inl] at h
  · have hr : ∃ r, γ.equiv (Sum.inl i) = Sum.inr r := by
      change (match γ.equiv (Sum.inl i) with | Sum.inl _ => _ | Sum.inr _ => none) = none at hi
      rcases hs : γ.equiv (Sum.inl i) with _ | r
      · rw [hs] at hi; cases hi
      · exact ⟨r, rfl⟩
    rcases hr with ⟨r, hr⟩; have h := γ.dist_le_bottleneckCost (Sum.inl i)
    rw [γ.leftPoint_inl, hr, γ.rightPoint_inr] at h
    exact (dist_diagonalProj_le_of_mem_diagonal (D₁.toFamily i) (γ.rightPad_mem_diagonal r)).trans h
  · have hl : ∃ l, γ.equiv.symm (Sum.inl j) = Sum.inr l := by
      change (match γ.equiv.symm (Sum.inl j) with | Sum.inl _ => _ | Sum.inr _ => none) = none
        at hj
      rcases hs : γ.equiv.symm (Sum.inl j) with _ | l
      · rw [hs] at hj; cases hj
      · exact ⟨l, rfl⟩
    rcases hl with ⟨l, hl⟩; have h := γ.dist_le_bottleneckCost (Sum.inr l)
    rw [γ.leftPoint_inr, ((γ.equiv.symm_apply_eq).mp hl).symm, γ.rightPoint_inl, dist_comm] at h
    exact (dist_diagonalProj_le_of_mem_diagonal (D₂.toFamily j) (γ.leftPad_mem_diagonal l)).trans h
/-- Existence of a perfect bottleneck matching in `PaddedBijection D₁ D₂`. -/
theorem exists_isPerfectBottleneckMatching (D₁ D₂ : PersistenceDiagram) :
    ∃ γ : PaddedBijection D₁ D₂, IsPerfectBottleneckMatching γ :=
  let ⟨m, hm⟩ := exists_pequiv_bottleneckMatchingCost_eq D₁ D₂
  ⟨PaddedBijection.ofPEquiv D₁ D₂ m, (PaddedBijection.ofPEquiv_bottleneckCost D₁ D₂ m).trans hm⟩
/-- `bottleneckDist D₁ D₂` equals the infimum of `γ.bottleneckCost` over all `PaddedBijection`s. -/
theorem bottleneckDist_eq_sInf_padded (D₁ D₂ : PersistenceDiagram) :
    bottleneckDist D₁ D₂ = sInf (Set.range fun γ : PaddedBijection D₁ D₂ ↦ γ.bottleneckCost) := by
  obtain ⟨γ₀, hγ₀⟩ := exists_isPerfectBottleneckMatching D₁ D₂
  refine le_antisymm (le_csInf ⟨γ₀.bottleneckCost, γ₀, rfl⟩
    (by rintro _ ⟨γ, rfl⟩; exact bottleneckDist_le_paddedBottleneckCost γ)) ?_
  rw [← hγ₀]; exact csInf_le ⟨bottleneckDist D₁ D₂,
    by rintro _ ⟨γ, rfl⟩; exact bottleneckDist_le_paddedBottleneckCost γ⟩ ⟨γ₀, rfl⟩
/-- For `0 < p`, `wassersteinDist p D₁ D₂` is at most `γ.wassersteinCost p` for every
`γ : PaddedBijection D₁ D₂`. -/
theorem wassersteinDist_le_paddedWassersteinCost {p : ℝ} (hp : 0 < p)
    {D₁ D₂ : PersistenceDiagram} (γ : PaddedBijection D₁ D₂) :
    wassersteinDist p D₁ D₂ ≤ γ.wassersteinCost p := by
  let m := restrictPEquiv γ; refine (wassersteinDist_le_wassersteinMatchingCost p D₁ D₂ m).trans ?_
  rw [PaddedBijection.wassersteinCost_def, wassersteinMatchingCost_def]
  refine Real.rpow_le_rpow (wassersteinMatchingCost_inner_nonneg p D₁ D₂ m) ?_
    (one_div_nonneg.mpr hp.le)
  have hL : (∑ i : Fin D₁.card, match m i with
        | some j => dist (D₁.toFamily i) (D₂.toFamily j) ^ p
        | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ^ p) ≤
      ∑ i : Fin D₁.card,
        dist (γ.leftPoint (Sum.inl i)) (γ.rightPoint (γ.equiv (Sum.inl i))) ^ p := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hm : m i = match γ.equiv (Sum.inl i) with
        | Sum.inl j => some j | Sum.inr _ => none := rfl
    rw [hm]; rcases γ.equiv (Sum.inl i) with j | r
    · rw [γ.leftPoint_inl, γ.rightPoint_inl]
    · rw [γ.leftPoint_inl, γ.rightPoint_inr]
      exact Real.rpow_le_rpow dist_nonneg
        (dist_diagonalProj_le_of_mem_diagonal (D₁.toFamily i) (γ.rightPad_mem_diagonal r)) hp.le
  let F : Fin D₂.card ⊕ Fin γ.rightPadCount → ℝ := Sum.elim
    (fun j ↦ match m.symm j with
      | some _ => 0 | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p) (fun _ ↦ 0)
  have hR_eq : (∑ j : Fin D₂.card, match m.symm j with
        | some _ => 0 | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p) =
      ∑ x : Fin D₁.card ⊕ Fin γ.leftPadCount, F (γ.equiv x) := by
    rw [Fintype.sum_equiv γ.equiv _ F (fun _ ↦ rfl), Fintype.sum_sum_type]; simp [F]
  have hR : (∑ j : Fin D₂.card, match m.symm j with
        | some _ => 0 | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p) ≤
      ∑ l : Fin γ.leftPadCount,
        dist (γ.leftPoint (Sum.inr l)) (γ.rightPoint (γ.equiv (Sum.inr l))) ^ p := by
    rw [hR_eq, Fintype.sum_sum_type]
    have h0 : ∑ i : Fin D₁.card, F (γ.equiv (Sum.inl i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hs : γ.equiv (Sum.inl i) with j | _
      · have hsymm : m.symm j = some i := by
          change (match γ.equiv.symm (Sum.inl j) with
            | Sum.inl i' => some i' | Sum.inr _ => none) = some i
          rw [← (γ.equiv.eq_symm_apply).mpr hs]
        simp [F, hsymm]
      · simp [F]
    rw [h0, zero_add]; refine Finset.sum_le_sum fun l _ ↦ ?_
    rcases hs : γ.equiv (Sum.inr l) with j | _
    · have hnone : m.symm j = none := by
        change (match γ.equiv.symm (Sum.inl j) with
          | Sum.inl i' => some i' | Sum.inr _ => none) = none
        rw [(γ.equiv.symm_apply_eq).mpr hs.symm]
      simp only [F, Sum.elim_inl, hnone, γ.leftPoint_inr, γ.rightPoint_inl]
      rw [dist_comm (γ.leftPad l) (D₂.toFamily j)]
      exact Real.rpow_le_rpow dist_nonneg
        (dist_diagonalProj_le_of_mem_diagonal (D₂.toFamily j) (γ.leftPad_mem_diagonal l)) hp.le
    · simp only [F, Sum.elim_inr]; exact Real.rpow_nonneg dist_nonneg p
  rw [Fintype.sum_sum_type]; exact add_le_add hL hR
/-- There exists a perfect $p$-Wasserstein matching in `PaddedBijection D₁ D₂`. -/
theorem exists_isPerfectWassersteinMatching (p : ℝ) (D₁ D₂ : PersistenceDiagram) :
    ∃ γ : PaddedBijection D₁ D₂, IsPerfectWassersteinMatching p γ := by
  obtain ⟨m, hm⟩ := exists_pequiv_wassersteinMatchingCost_eq p D₁ D₂
  exact ⟨PaddedBijection.ofPEquiv D₁ D₂ m,
    (PaddedBijection.ofPEquiv_wassersteinCost p D₁ D₂ m).trans hm⟩
/-- For `0 < p`, `wassersteinDist p D₁ D₂` equals the infimum of `γ.wassersteinCost p` over all
`PaddedBijection`s. -/
theorem wassersteinDist_eq_sInf_padded {p : ℝ} (hp : 0 < p) (D₁ D₂ : PersistenceDiagram) :
    wassersteinDist p D₁ D₂ =
      sInf (Set.range fun γ : PaddedBijection D₁ D₂ ↦ γ.wassersteinCost p) := by
  obtain ⟨γ₀, hγ₀⟩ := exists_isPerfectWassersteinMatching p D₁ D₂
  refine le_antisymm
    (le_csInf ⟨γ₀.wassersteinCost p, γ₀, rfl⟩
      (by rintro _ ⟨γ, rfl⟩; exact wassersteinDist_le_paddedWassersteinCost hp γ)) ?_
  rw [← hγ₀]
  exact csInf_le ⟨wassersteinDist p D₁ D₂,
    by rintro _ ⟨γ, rfl⟩; exact wassersteinDist_le_paddedWassersteinCost hp γ⟩ ⟨γ₀, rfl⟩
/-- Equivalence between `IsDiagBottleneckMatched D₁.toFamily D₂.toFamily δ` and
`bottleneckDist D₁ D₂ ≤ δ`. -/
theorem isDiagBottleneckMatched_iff_bottleneckDist_le (D₁ D₂ : PersistenceDiagram) (δ : ℝ) :
    IsDiagBottleneckMatched D₁.toFamily D₂.toFamily δ ↔ bottleneckDist D₁ D₂ ≤ δ := by
  rw [isDiagBottleneckMatched_iff, bottleneckDist_le_iff]
  exact ⟨fun ⟨hδ, m, h⟩ ↦ ⟨m, (bottleneckMatchingCost_le_iff D₁ D₂ m δ).mpr ⟨hδ, h⟩⟩,
    fun ⟨m, hm⟩ ↦ let h := (bottleneckMatchingCost_le_iff D₁ D₂ m δ).mp hm; ⟨h.1, m, h.2⟩⟩
end BottleneckAndWasserstein

/-! ### Metric laws, `MetricSpace` instance, empty-diagram formulas, and witnesses -/
section MetricLaws
private lemma eq_of_pequiv_of_bounds {D₁ D₂ : PersistenceDiagram}
    (m : Fin D₁.card ≃. Fin D₂.card)
    (hpair : ∀ i j, m i = some j → D₁.toFamily i = D₂.toFamily j)
    (hleft : ∀ i, m i ≠ none) (hright : ∀ j, m.symm j ≠ none) : D₁ = D₂ := by
  have hisSome : ∀ i, (m i).isSome := fun i ↦ Option.ne_none_iff_isSome.mp (hleft i)
  have hsymmisSome : ∀ j, (m.symm j).isSome := fun j ↦ Option.ne_none_iff_isSome.mp (hright j)
  let e : Fin D₁.card ≃ Fin D₂.card :=
    { toFun := fun i ↦ Option.get (m i) (hisSome i)
      invFun := fun j ↦ Option.get (m.symm j) (hsymmisSome j)
      left_inv := fun i ↦ Option.some.inj
        ((Option.some_get (hsymmisSome _)).trans ((m.eq_some_iff).mpr (Option.some_get _).symm))
      right_inv := fun j ↦ Option.some.inj
        ((Option.some_get (hisSome _)).trans ((m.eq_some_iff).mp (Option.some_get _).symm)) }
  have hcomp : D₂.toFamily ∘ e = D₁.toFamily :=
    funext fun i ↦ (hpair i (e i) (Option.some_get (hisSome i)).symm).symm
  apply PersistenceDiagram.ext
  rw [← D₁.multiset_map_toFamily, ← D₂.multiset_map_toFamily, ← hcomp, ← Multiset.map_map,
    Multiset.map_univ_val_equiv]

private lemma toFamily_dist_diagonalProj_ne_zero (D : PersistenceDiagram) (i : Fin D.card) :
    dist (D.toFamily i) (diagonalProj (D.toFamily i)) ≠ 0 := by
  intro hdist
  rw [dist_diagonalProj, div_eq_zero_iff, abs_eq_zero, sub_eq_zero] at hdist
  rcases hdist with hsub | h2
  · exact (D.toFamily_fst_lt_snd i).ne hsub.symm
  · norm_num at h2

/-- Nonnegativity of `bottleneckDist`. -/
theorem bottleneckDist_nonneg (D₁ D₂ : PersistenceDiagram) : 0 ≤ bottleneckDist D₁ D₂ :=
  (le_bottleneckDist_iff D₁ D₂ 0).mpr (bottleneckMatchingCost_nonneg D₁ D₂)

@[simp, grind =] theorem bottleneckDist_self (D : PersistenceDiagram) : bottleneckDist D D = 0 :=
  le_antisymm ((bottleneckDist_le_bottleneckMatchingCost D D (PEquiv.refl _)).trans_eq
    (le_antisymm ((bottleneckMatchingCost_le_iff D D (PEquiv.refl _) 0).mpr
      ⟨le_rfl, by rintro i _ ⟨rfl⟩; simp, by simp, by simp⟩)
      (bottleneckMatchingCost_nonneg D D _)))
    (bottleneckDist_nonneg D D)

/-- Symmetry of `bottleneckDist`. -/
theorem bottleneckDist_comm (D₁ D₂ : PersistenceDiagram) :
    bottleneckDist D₁ D₂ = bottleneckDist D₂ D₁ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_bottleneckMatchingCost_eq D₂ D₁
    rw [← hm, ← bottleneckMatchingCost_symm D₂ D₁ m]
    exact bottleneckDist_le_bottleneckMatchingCost D₁ D₂ m.symm
  · obtain ⟨m, hm⟩ := exists_pequiv_bottleneckMatchingCost_eq D₁ D₂
    rw [← hm, ← bottleneckMatchingCost_symm D₁ D₂ m]
    exact bottleneckDist_le_bottleneckMatchingCost D₂ D₁ m.symm

/-- Triangle inequality for `bottleneckDist`. -/
theorem bottleneckDist_triangle (D₁ D₂ D₃ : PersistenceDiagram) :
    bottleneckDist D₁ D₃ ≤ bottleneckDist D₁ D₂ + bottleneckDist D₂ D₃ := by
  obtain ⟨m₁₂, hm₁₂⟩ := exists_pequiv_bottleneckMatchingCost_eq D₁ D₂
  obtain ⟨m₂₃, hm₂₃⟩ := exists_pequiv_bottleneckMatchingCost_eq D₂ D₃
  rw [← hm₁₂, ← hm₂₃]
  refine (bottleneckDist_le_bottleneckMatchingCost D₁ D₃ (m₁₂.trans m₂₃)).trans ?_
  rw [bottleneckMatchingCost_le_iff]
  have h12 := (bottleneckMatchingCost_le_iff D₁ D₂ m₁₂ _).mp le_rfl
  have h23 := (bottleneckMatchingCost_le_iff D₂ D₃ m₂₃ _).mp le_rfl
  refine ⟨add_nonneg h12.1 h23.1, fun i k hik ↦ ?_, fun i hi ↦ ?_, fun k hk ↦ ?_⟩
  · rcases (PEquiv.trans_eq_some m₁₂ m₂₃ i k).mp hik with ⟨j, hij, hjk⟩
    exact (dist_triangle (D₁.toFamily i) (D₂.toFamily j) (D₃.toFamily k)).trans
      (add_le_add (h12.2.1 i j hij) (h23.2.1 j k hjk))
  · rcases h₁₂ : m₁₂ i with _ | j
    · exact (h12.2.2.1 i h₁₂).trans (le_add_of_nonneg_right h23.1)
    · have hjnone : m₂₃ j = none := by
        rcases h₂₃ : m₂₃ j with _ | k
        · rfl
        · exact absurd ((PEquiv.trans_eq_some m₁₂ m₂₃ i k).mpr ⟨j, h₁₂, h₂₃⟩) (by simp [hi])
      exact ((dist_diagonalProj_le_of_mem_diagonal (D₁.toFamily i)
        (diagonalProj_mem_diagonal (D₂.toFamily j))).trans (dist_triangle (D₁.toFamily i)
        (D₂.toFamily j) (diagonalProj (D₂.toFamily j)))).trans
        (add_le_add (h12.2.1 i j h₁₂) (h23.2.2.1 j hjnone))
  · rw [PEquiv.symm_trans_rev] at hk; rcases h₂₃ : m₂₃.symm k with _ | j
    · exact (h23.2.2.2 k h₂₃).trans (le_add_of_nonneg_left h12.1)
    · have hjnone : m₁₂.symm j = none := by
        rcases h₁₂ : m₁₂.symm j with _ | i
        · rfl
        · exact absurd ((PEquiv.trans_eq_some m₂₃.symm m₁₂.symm k i).mpr ⟨j, h₂₃, h₁₂⟩)
            (by simp [hk])
      have hkj : dist (D₃.toFamily k) (D₂.toFamily j) ≤ bottleneckMatchingCost D₂ D₃ m₂₃ :=
        dist_comm (D₃.toFamily k) (D₂.toFamily j) ▸ h23.2.1 j k ((m₂₃.eq_some_iff).mp h₂₃)
      exact ((dist_diagonalProj_le_of_mem_diagonal (D₃.toFamily k)
        (diagonalProj_mem_diagonal (D₂.toFamily j))).trans (dist_triangle (D₃.toFamily k)
        (D₂.toFamily j) (diagonalProj (D₂.toFamily j)))).trans
        ((add_le_add hkj (h12.2.2.2 j hjnone)).trans_eq (add_comm _ _))
@[simp, grind =] theorem bottleneckDist_eq_zero_iff {D₁ D₂ : PersistenceDiagram} :
    bottleneckDist D₁ D₂ = 0 ↔ D₁ = D₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ bottleneckDist_self D₁⟩
  obtain ⟨m, hm⟩ := exists_pequiv_bottleneckMatchingCost_eq D₁ D₂; rw [h0] at hm
  rcases (bottleneckMatchingCost_le_iff D₁ D₂ m 0).mp hm.le with ⟨_, hpair, hleft, hright⟩
  exact eq_of_pequiv_of_bounds m
    (fun i j hij ↦ dist_eq_zero.mp (le_antisymm (hpair i j hij) dist_nonneg))
    (fun i hi ↦ toFamily_dist_diagonalProj_ne_zero D₁ i (le_antisymm (hleft i hi) dist_nonneg))
    (fun j hj ↦ toFamily_dist_diagonalProj_ne_zero D₂ j (le_antisymm (hright j hj) dist_nonneg))
/-- Nonnegativity of `wassersteinDist`. -/
theorem wassersteinDist_nonneg (p : ℝ) (D₁ D₂ : PersistenceDiagram) :
    0 ≤ wassersteinDist p D₁ D₂ :=
  (le_wassersteinDist_iff p D₁ D₂ 0).mpr (wassersteinMatchingCost_nonneg p D₁ D₂)
@[simp, grind =] theorem wassersteinDist_self {p : ℝ} (hp : 0 < p) (D : PersistenceDiagram) :
    wassersteinDist p D D = 0 := by
  refine le_antisymm ((wassersteinDist_le_wassersteinMatchingCost p D D (PEquiv.refl _)).trans_eq
    ?_) (wassersteinDist_nonneg p D D)
  have h1 : (∑ i : Fin D.card, match PEquiv.refl (Fin D.card) i with
      | some j => dist (D.toFamily i) (D.toFamily j) ^ p
      | none => dist (D.toFamily i) (diagonalProj (D.toFamily i)) ^ p) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Real.zero_rpow hp.ne']
  have h2 : (∑ j : Fin D.card, match (PEquiv.refl (Fin D.card)).symm j with
      | some _ => 0 | none => dist (D.toFamily j) (diagonalProj (D.toFamily j)) ^ p) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [wassersteinMatchingCost_def, h1, h2, add_zero]; exact Real.zero_rpow (one_div_ne_zero hp.ne')
/-- Symmetry of `wassersteinDist`. -/
theorem wassersteinDist_comm (p : ℝ) (D₁ D₂ : PersistenceDiagram) :
    wassersteinDist p D₁ D₂ = wassersteinDist p D₂ D₁ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_wassersteinMatchingCost_eq p D₂ D₁
    rw [← hm, ← wassersteinMatchingCost_symm p D₂ D₁ m]
    exact wassersteinDist_le_wassersteinMatchingCost p D₁ D₂ m.symm
  · obtain ⟨m, hm⟩ := exists_pequiv_wassersteinMatchingCost_eq p D₁ D₂
    rw [← hm, ← wassersteinMatchingCost_symm p D₁ D₂ m]
    exact wassersteinDist_le_wassersteinMatchingCost p D₂ D₁ m.symm
private lemma sum_match_add_none_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (m : ι₁ ≃. ι₂) (G : ι₂ → ℝ) : (∑ i : ι₁, Option.elim (m i) 0 G) +
      (∑ j : ι₂, Option.elim (m.symm j) (G j) (fun _ ↦ 0)) = ∑ j : ι₂, G j := by
  have h1 : (∑ i : ι₁, Option.elim (m i) 0 G) =
      ∑ j ∈ Finset.univ.filter fun j ↦ (m.symm j).isSome, G j := by
    rw [← Finset.sum_filter_of_ne (p := fun i ↦ (m i).isSome) (fun i _ hne ↦ by
      rcases hmi : m i with _ | _ <;> [exact absurd rfl (by rw [hmi] at hne; exact hne); simp])]
    exact (sum_pequiv_some_eq m (fun i ↦ (m i).isSome) (fun j ↦ (m.symm j).isSome)
      (fun _ h ↦ h) (fun _ h ↦ h) (fun i j hij ↦ by simp [hij, (m.eq_some_iff).mpr hij])
      (fun _ j ↦ G j) (fun j _ ↦ G j) (fun _ _ _ ↦ rfl)).trans
      (Finset.sum_congr rfl fun j hj ↦ by
        rw [(Option.some_get (Finset.mem_filter.mp hj).2).symm]; rfl)
  have h2 : (∑ j : ι₂, Option.elim (m.symm j) (G j) (fun _ ↦ 0)) =
      ∑ j ∈ Finset.univ.filter fun j ↦ ¬ (m.symm j).isSome, G j := by
    rw [← Finset.sum_filter_of_ne (p := fun j ↦ ¬ (m.symm j).isSome) (fun j _ hne ↦ by
      rcases hmj : m.symm j with _ | _ <;>
        [simp; exact absurd rfl (by rw [hmj] at hne; exact hne)])]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hj).2]; rfl
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
private lemma sum_trans_none_eq {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] [Fintype ι₃]
    (m₁₂ : ι₁ ≃. ι₂) (m₂₃ : ι₂ ≃. ι₃) (H : ι₃ → ℝ) :
    (∑ j : ι₂, Option.elim (m₁₂.symm j) (Option.elim (m₂₃ j) 0 H) (fun _ ↦ 0)) +
      (∑ k : ι₃, Option.elim (m₂₃.symm k) (H k) (fun _ ↦ 0)) =
      ∑ k : ι₃, Option.elim ((m₁₂.trans m₂₃).symm k) (H k) (fun _ ↦ 0) := by
  have h1 : (∑ j : ι₂, Option.elim (m₁₂.symm j) (Option.elim (m₂₃ j) 0 H) (fun _ ↦ 0)) =
      ∑ k ∈ (Finset.univ.filter fun k ↦ (m₁₂.trans m₂₃).symm k = none).filter
          (fun k ↦ (m₂₃.symm k).isSome), H k := by
    have h1a : (∑ j : ι₂, Option.elim (m₁₂.symm j) (Option.elim (m₂₃ j) 0 H) (fun _ ↦ 0)) =
        ∑ j ∈ Finset.univ.filter fun j ↦ m₁₂.symm j = none ∧ (m₂₃ j).isSome,
          Option.elim (m₂₃ j) 0 H := by
      rw [← Finset.sum_filter_of_ne (p := fun j ↦ m₁₂.symm j = none ∧ (m₂₃ j).isSome)
        (fun j _ hne ↦ by
          rcases h1j : m₁₂.symm j with _ | _
          · rcases h2j : m₂₃ j with _ | _
            · exact absurd rfl (by rw [h1j, h2j] at hne; exact hne)
            · exact ⟨rfl, rfl⟩
          · exact absurd rfl (by rw [h1j] at hne; exact hne))]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2.1]; rfl
    have h1b := sum_pequiv_some_eq m₂₃ (fun j ↦ m₁₂.symm j = none ∧ (m₂₃ j).isSome)
      (fun k ↦ (m₁₂.trans m₂₃).symm k = none ∧ (m₂₃.symm k).isSome) (fun _ hj ↦ hj.2)
      (fun _ hk ↦ hk.2) (fun j k hjk ↦ by
        have hsymm : m₂₃.symm k = some j := (m₂₃.eq_some_iff).mpr hjk
        have htr : (m₁₂.trans m₂₃).symm k = m₁₂.symm j := by
          rw [PEquiv.symm_trans_rev]; change ((m₂₃.symm k).bind m₁₂.symm) = m₁₂.symm j
          rw [hsymm]; rfl
        simp [htr, hjk, hsymm]) (fun _ k ↦ H k) (fun k _ ↦ H k) (fun _ _ _ ↦ rfl)
    refine h1a.trans (h1b.trans ?_); rw [Finset.filter_filter]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [(Option.some_get (Finset.mem_filter.mp hk).2.2).symm]; rfl
  have h2 : (∑ k : ι₃, Option.elim (m₂₃.symm k) (H k) (fun _ ↦ 0)) =
      ∑ k ∈ (Finset.univ.filter fun k ↦ (m₁₂.trans m₂₃).symm k = none).filter
          (fun k ↦ ¬ (m₂₃.symm k).isSome), H k := by
    rw [← Finset.sum_filter_of_ne (p := fun k ↦ ¬ (m₂₃.symm k).isSome) (fun k _ hne ↦ by
      rcases hmk : m₂₃.symm k with _ | _ <;>
        [simp; exact absurd rfl (by rw [hmk] at hne; exact hne)]), Finset.filter_filter]
    have hfilt : (Finset.univ.filter fun k ↦ ¬ (m₂₃.symm k).isSome) =
        Finset.univ.filter fun k ↦ (m₁₂.trans m₂₃).symm k = none ∧ ¬ (m₂₃.symm k).isSome := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hnone ↦ ⟨?_, hnone⟩, And.right⟩; rw [PEquiv.symm_trans_rev]
      exact (PEquiv.trans_eq_none m₂₃.symm m₁₂.symm k).mpr fun _ _ ↦
        Or.inl (by simp [Option.not_isSome_iff_eq_none.mp hnone])
    rw [← hfilt]; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hk).2]; rfl
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]; symm
  rw [← Finset.sum_filter_of_ne (p := fun k ↦ (m₁₂.trans m₂₃).symm k = none) (fun k _ hne ↦ by
    rcases htk : (m₁₂.trans m₂₃).symm k with _ | _ <;>
      [rfl; exact absurd rfl (by rw [htk] at hne; exact hne)])]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]; rfl
/-- Triangle inequality for `wassersteinDist p` when `1 ≤ p`, proved via
`Real.Lp_add_le_of_nonneg` on `Fin D₁.card ⊕ Fin D₂.card ⊕ Fin D₃.card`. -/
theorem wassersteinDist_triangle {p : ℝ} (hp : 1 ≤ p) (D₁ D₂ D₃ : PersistenceDiagram) :
    wassersteinDist p D₁ D₃ ≤ wassersteinDist p D₁ D₂ + wassersteinDist p D₂ D₃ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨m₁₂, hm₁₂⟩ := exists_pequiv_wassersteinMatchingCost_eq p D₁ D₂
  obtain ⟨m₂₃, hm₂₃⟩ := exists_pequiv_wassersteinMatchingCost_eq p D₂ D₃
  rw [← hm₁₂, ← hm₂₃]
  refine (wassersteinDist_le_wassersteinMatchingCost p D₁ D₃ (m₁₂.trans m₂₃)).trans ?_
  let f : Fin D₁.card ⊕ Fin D₂.card ⊕ Fin D₃.card → ℝ := Sum.elim
    (fun i ↦ Option.elim (m₁₂ i) (dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)))
      fun j ↦ dist (D₁.toFamily i) (D₂.toFamily j))
    (Sum.elim (fun j ↦ Option.elim (m₁₂.symm j)
      (dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j))) fun _ ↦ 0) (fun _ ↦ 0))
  let g : Fin D₁.card ⊕ Fin D₂.card ⊕ Fin D₃.card → ℝ := Sum.elim
    (fun i ↦ Option.elim (m₁₂ i) 0 fun j ↦ Option.elim (m₂₃ j)
      (dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)))
      fun k ↦ dist (D₂.toFamily j) (D₃.toFamily k))
    (Sum.elim (fun j ↦ Option.elim (m₁₂.symm j) (Option.elim (m₂₃ j)
        (dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)))
        fun k ↦ dist (D₂.toFamily j) (D₃.toFamily k)) fun _ ↦ 0)
      (fun k ↦ Option.elim (m₂₃.symm k)
        (dist (D₃.toFamily k) (diagonalProj (D₃.toFamily k))) fun _ ↦ 0))
  let h : Fin D₁.card ⊕ Fin D₂.card ⊕ Fin D₃.card → ℝ := Sum.elim
    (fun i ↦ Option.elim ((m₁₂.trans m₂₃) i)
      (dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)))
      fun k ↦ dist (D₁.toFamily i) (D₃.toFamily k))
    (Sum.elim (fun j ↦ Option.elim (m₁₂.symm j) (Option.elim (m₂₃ j) 0
        fun k ↦ dist (D₃.toFamily k) (diagonalProj (D₃.toFamily k))) fun _ ↦ 0)
      (fun k ↦ Option.elim (m₂₃.symm k)
        (dist (D₃.toFamily k) (diagonalProj (D₃.toFamily k))) fun _ ↦ 0))
  have hf0 : ∀ x, 0 ≤ f x := by
    rintro (i | j | _k)
    · dsimp only [f, Sum.elim_inl]; rcases m₁₂ i with _ | _ <;> exact dist_nonneg
    · dsimp only [f, Sum.elim_inr, Sum.elim_inl]
      rcases m₁₂.symm j with _ | _ <;> [exact dist_nonneg; exact le_rfl]
    · exact le_rfl
  have hg0 : ∀ x, 0 ≤ g x := by
    rintro (i | j | k)
    · dsimp only [g, Sum.elim_inl]; rcases m₁₂ i with _ | j
      · exact le_rfl
      · dsimp only [Option.elim]; rcases m₂₃ j with _ | _ <;> exact dist_nonneg
    · dsimp only [g, Sum.elim_inr, Sum.elim_inl]; rcases m₁₂.symm j with _ | _
      · dsimp only [Option.elim]; rcases m₂₃ j with _ | _ <;> exact dist_nonneg
      · exact le_rfl
    · dsimp only [g, Sum.elim_inr]
      rcases m₂₃.symm k with _ | _ <;> [exact dist_nonneg; exact le_rfl]
  have hh0 : ∀ x, 0 ≤ h x := by
    rintro (i | j | k)
    · dsimp only [h, Sum.elim_inl]; rcases (m₁₂.trans m₂₃) i with _ | _ <;> exact dist_nonneg
    · dsimp only [h, Sum.elim_inr, Sum.elim_inl]; rcases m₁₂.symm j with _ | _
      · dsimp only [Option.elim]; rcases m₂₃ j with _ | _ <;> [exact le_rfl; exact dist_nonneg]
      · exact le_rfl
    · dsimp only [h, Sum.elim_inr]
      rcases m₂₃.symm k with _ | _ <;> [exact dist_nonneg; exact le_rfl]
  have hle : ∀ x, h x ≤ f x + g x := by
    rintro (i | j | k)
    · dsimp only [f, g, h, Sum.elim_inl]; rcases h1 : m₁₂ i with _ | j
      · have ht : (m₁₂.trans m₂₃) i = none :=
          (PEquiv.trans_eq_none m₁₂ m₂₃ i).mpr fun _ _ ↦ Or.inl (by simp [h1])
        rw [ht]; dsimp only [Option.elim]; exact (add_zero _).ge
      · dsimp only [Option.elim]; rcases h2 : m₂₃ j with _ | k
        · have ht : (m₁₂.trans m₂₃) i = none :=
            (PEquiv.trans_eq_none m₁₂ m₂₃ i).mpr fun b _ ↦ by
              by_cases hb : b = j; · exact Or.inr (by rw [hb, h2]; simp)
              · exact Or.inl (by simp [h1, Ne.symm hb])
          rw [ht]; dsimp only [Option.elim]
          exact (dist_diagonalProj_le_of_mem_diagonal _
            (diagonalProj_mem_diagonal (D₂.toFamily j))).trans (dist_triangle _ (D₂.toFamily j) _)
        · rw [(PEquiv.trans_eq_some m₁₂ m₂₃ i k).mpr ⟨j, h1, h2⟩]; dsimp only [Option.elim]
          exact dist_triangle _ (D₂.toFamily j) _
    · dsimp only [f, g, h, Sum.elim_inr, Sum.elim_inl]; rcases m₁₂.symm j with _ | _
      · dsimp only [Option.elim]; rcases m₂₃ j with _ | k
        · exact add_nonneg dist_nonneg dist_nonneg
        · dsimp only [Option.elim]
          have htri := (dist_diagonalProj_le_of_mem_diagonal (D₃.toFamily k)
            (diagonalProj_mem_diagonal (D₂.toFamily j))).trans
            (dist_triangle (D₃.toFamily k) (D₂.toFamily j) (diagonalProj (D₂.toFamily j)))
          rw [dist_comm (D₃.toFamily k) (D₂.toFamily j), add_comm] at htri; exact htri
      · simp
    · dsimp only [f, g, h, Sum.elim_inr]; rcases m₂₃.symm k with _ | _ <;> simp
  have hf_sum : (∑ x, f x ^ p) ^ (1 / p) = wassersteinMatchingCost p D₁ D₂ m₁₂ := by
    rw [wassersteinMatchingCost_def]; congr 1; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h3 : ∑ k : Fin D₃.card, f (Sum.inr (Sum.inr k)) ^ p = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Real.zero_rpow hp_pos.ne'
    rw [Finset.sum_congr rfl (fun i _ ↦ show f (Sum.inl i) ^ p = match m₁₂ i with
        | some j => dist (D₁.toFamily i) (D₂.toFamily j) ^ p
        | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ^ p from by
      dsimp only [f, Sum.elim_inl]; rcases m₁₂ i <;> rfl),
      Finset.sum_congr rfl (fun j _ ↦ show f (Sum.inr (Sum.inl j)) ^ p = match m₁₂.symm j with
        | some _ => 0 | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p from by
      dsimp only [f, Sum.elim_inr, Sum.elim_inl]
      rcases m₁₂.symm j <;> simp [Real.zero_rpow hp_pos.ne']), h3, add_zero]
  have hg_sum : (∑ x, g x ^ p) ^ (1 / p) = wassersteinMatchingCost p D₂ D₃ m₂₃ := by
    rw [wassersteinMatchingCost_def]; congr 1
    let G : Fin D₂.card → ℝ := fun j ↦ Option.elim (m₂₃ j)
      (dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p)
      fun k ↦ dist (D₂.toFamily j) (D₃.toFamily k) ^ p
    have h1 : (∑ i : Fin D₁.card, g (Sum.inl i) ^ p) =
        ∑ i : Fin D₁.card, Option.elim (m₁₂ i) 0 G := Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [g, G, Sum.elim_inl]; rcases m₁₂ i with _ | j
      · exact Real.zero_rpow hp_pos.ne'
      · dsimp only [Option.elim]; rcases m₂₃ j <;> rfl
    have h2 : (∑ j : Fin D₂.card, g (Sum.inr (Sum.inl j)) ^ p) =
        ∑ j : Fin D₂.card, Option.elim (m₁₂.symm j) (G j) (fun _ ↦ 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [g, G, Sum.elim_inr, Sum.elim_inl]; rcases m₁₂.symm j with _ | _
        · dsimp only [Option.elim]; rcases m₂₃ j <;> rfl
        · exact Real.zero_rpow hp_pos.ne'
    have h3 : (∑ k : Fin D₃.card, g (Sum.inr (Sum.inr k)) ^ p) =
        ∑ k : Fin D₃.card, match m₂₃.symm k with
          | some _ => 0 | none => dist (D₃.toFamily k) (diagonalProj (D₃.toFamily k)) ^ p :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [g, Sum.elim_inr]; rcases m₂₃.symm k <;> simp [Real.zero_rpow hp_pos.ne']
    have h1G : (∑ j : Fin D₂.card, G j) = ∑ j : Fin D₂.card, match m₂₃ j with
        | some k => dist (D₂.toFamily j) (D₃.toFamily k) ^ p
        | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [G]; rcases m₂₃ j <;> rfl
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc, h1, h2, h3,
      sum_match_add_none_eq m₁₂ G, h1G]
  have hh_sum : wassersteinMatchingCost p D₁ D₃ (m₁₂.trans m₂₃) = (∑ x, h x ^ p) ^ (1 / p) := by
    rw [wassersteinMatchingCost_def]; congr 1
    let H : Fin D₃.card → ℝ := fun k ↦ dist (D₃.toFamily k) (diagonalProj (D₃.toFamily k)) ^ p
    have h1 : (∑ i : Fin D₁.card, h (Sum.inl i) ^ p) =
        ∑ i : Fin D₁.card, match (m₁₂.trans m₂₃) i with
          | some k => dist (D₁.toFamily i) (D₃.toFamily k) ^ p
          | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ^ p :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [h, Sum.elim_inl]; rcases (m₁₂.trans m₂₃) i <;> rfl
    have h2 : (∑ j : Fin D₂.card, h (Sum.inr (Sum.inl j)) ^ p) =
        ∑ j : Fin D₂.card, Option.elim (m₁₂.symm j) (Option.elim (m₂₃ j) 0 H) (fun _ ↦ 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [h, H, Sum.elim_inr, Sum.elim_inl]; rcases m₁₂.symm j with _ | _
        · dsimp only [Option.elim]; rcases m₂₃ j <;> [exact Real.zero_rpow hp_pos.ne'; rfl]
        · exact Real.zero_rpow hp_pos.ne'
    have h3 : (∑ k : Fin D₃.card, h (Sum.inr (Sum.inr k)) ^ p) =
        ∑ k : Fin D₃.card, Option.elim (m₂₃.symm k) (H k) (fun _ ↦ 0) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [h, H, Sum.elim_inr]
        rcases m₂₃.symm k <;> [rfl; exact Real.zero_rpow hp_pos.ne']
    have h2H : (∑ k : Fin D₃.card, match (m₁₂.trans m₂₃).symm k with
          | some _ => 0 | none => dist (D₃.toFamily k) (diagonalProj (D₃.toFamily k)) ^ p) =
        ∑ k : Fin D₃.card, Option.elim ((m₁₂.trans m₂₃).symm k) (H k) (fun _ ↦ 0) :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [H]; rcases (m₁₂.trans m₂₃).symm k <;> rfl
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3, sum_trans_none_eq m₁₂ m₂₃ H, h2H]
  calc wassersteinMatchingCost p D₁ D₃ (m₁₂.trans m₂₃)
      = (∑ x, h x ^ p) ^ (1 / p) := hh_sum
    _ ≤ (∑ x, (f x + g x) ^ p) ^ (1 / p) := Real.rpow_le_rpow
        (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hh0 x) p)
        (Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (hh0 x) (hle x) hp_pos.le)
        (one_div_nonneg.mpr hp_pos.le)
    _ ≤ (∑ x, f x ^ p) ^ (1 / p) + (∑ x, g x ^ p) ^ (1 / p) :=
        Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := f) (g := g) hp
          (fun x _ ↦ hf0 x) (fun x _ ↦ hg0 x)
    _ = wassersteinMatchingCost p D₁ D₂ m₁₂ + wassersteinMatchingCost p D₂ D₃ m₂₃ := by
        rw [hf_sum, hg_sum]
@[simp, grind =] theorem wassersteinDist_eq_zero_iff {p : ℝ} (hp : 0 < p)
    {D₁ D₂ : PersistenceDiagram} : wassersteinDist p D₁ D₂ = 0 ↔ D₁ = D₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ wassersteinDist_self hp D₁⟩
  obtain ⟨m, hm⟩ := exists_pequiv_wassersteinMatchingCost_eq p D₁ D₂
  have hpow : (∑ i : Fin D₁.card, match m i with
        | some j => dist (D₁.toFamily i) (D₂.toFamily j) ^ p
        | none => dist (D₁.toFamily i) (diagonalProj (D₁.toFamily i)) ^ p) +
      (∑ j : Fin D₂.card, match m.symm j with
        | some _ => 0
        | none => dist (D₂.toFamily j) (diagonalProj (D₂.toFamily j)) ^ p) = 0 := by
    rw [← wassersteinMatchingCost_rpow hp, hm, h0]; exact Real.zero_rpow hp.ne'
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ by
      rcases m i with _ | _ <;> exact Real.rpow_nonneg dist_nonneg p) (Finset.sum_nonneg fun j _ ↦
      by rcases m.symm j with _ | _ <;> [exact Real.rpow_nonneg dist_nonneg p; exact le_rfl])]
    at hpow
  have hs₁ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
    rcases m i with _ | _ <;> exact Real.rpow_nonneg dist_nonneg p).mp hpow.1
  have hs₂ := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    rcases m.symm j with _ | _ <;> [exact Real.rpow_nonneg dist_nonneg p; exact le_rfl]).mp hpow.2
  refine eq_of_pequiv_of_bounds m (fun i j hij ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · have ht := hs₁ i (Finset.mem_univ i); rw [hij] at ht
    exact dist_eq_zero.mp ((Real.rpow_eq_zero dist_nonneg hp.ne').mp ht)
  · have ht := hs₁ i (Finset.mem_univ i); rw [hi] at ht
    exact toFamily_dist_diagonalProj_ne_zero D₁ i ((Real.rpow_eq_zero dist_nonneg hp.ne').mp ht)
  · have ht := hs₂ j (Finset.mem_univ j); rw [hj] at ht
    exact toFamily_dist_diagonalProj_ne_zero D₂ j ((Real.rpow_eq_zero dist_nonneg hp.ne').mp ht)
/-- Metric space structure on `PersistenceDiagram` induced by `wassersteinDist 2`. -/
noncomputable instance instMetricSpace : MetricSpace PersistenceDiagram where
  dist := wassersteinDist 2; dist_self := wassersteinDist_self (by norm_num)
  dist_comm := wassersteinDist_comm 2; dist_triangle := wassersteinDist_triangle (by norm_num)
  eq_of_dist_eq_zero h := (wassersteinDist_eq_zero_iff (by norm_num)).mp h
@[simp] theorem dist_eq_wassersteinDist_two (D₁ D₂ : PersistenceDiagram) :
    dist D₁ D₂ = wassersteinDist 2 D₁ D₂ := rfl
end MetricLaws
section EmptyFormulas
private lemma pequiv_empty_right_apply_none {D : PersistenceDiagram}
    (m : Fin D.card ≃. Fin (∅ : PersistenceDiagram).card) (i : Fin D.card) : m i = none := by
  rcases m i with _ | j <;> [rfl; exact Fin.elim0 j]
/-- Exact formula for `bottleneckDist D ∅`. -/
theorem bottleneckDist_empty_right (D : PersistenceDiagram) :
    bottleneckDist D ∅ =
      if h : (Finset.univ : Finset (Fin D.card)).Nonempty then
        Finset.univ.sup' h fun i ↦ ((D.toFamily i).2 - (D.toFamily i).1) / 2 else 0 := by
  obtain ⟨m, hm⟩ := exists_pequiv_bottleneckMatchingCost_eq D ∅; rw [← hm]; apply le_antisymm
  · rw [bottleneckMatchingCost_le_iff]
    have h0 : 0 ≤ if h : (Finset.univ : Finset (Fin D.card)).Nonempty then
        Finset.univ.sup' h fun i ↦ ((D.toFamily i).2 - (D.toFamily i).1) / 2 else 0 := by
      split_ifs with h
      · exact (div_nonneg (sub_nonneg.mpr (D.toFamily_fst_lt_snd h.choose).le) zero_le_two).trans
          (Finset.le_sup' (fun i ↦ ((D.toFamily i).2 - (D.toFamily i).1) / 2) h.choose_spec)
      · exact le_rfl
    refine ⟨h0, fun _ j _ ↦ Fin.elim0 j, fun i _ ↦ ?_, fun j _ ↦ Fin.elim0 j⟩
    have hne : (Finset.univ : Finset (Fin D.card)).Nonempty := ⟨i, Finset.mem_univ i⟩
    rw [dite_eq_left hne, (D.isBirthDeathPair_of_mem (D.toFamily_mem i)).dist_diagonalProj_eq]
    exact Finset.le_sup' (fun k ↦ ((D.toFamily k).2 - (D.toFamily k).1) / 2) (Finset.mem_univ i)
  · by_cases hne : (Finset.univ : Finset (Fin D.card)).Nonempty
    · rw [dite_eq_left hne]; refine (Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_
      have hL := leftCost_le_bottleneckMatchingCost D ∅ m i
      rw [pequiv_empty_right_apply_none m i,
        (D.isBirthDeathPair_of_mem (D.toFamily_mem i)).dist_diagonalProj_eq] at hL; exact hL
    · rw [dite_eq_right hne]; exact bottleneckMatchingCost_nonneg D ∅ m
/-- Exact formula for `bottleneckDist ∅ D`. -/
theorem bottleneckDist_empty_left (D : PersistenceDiagram) :
    bottleneckDist ∅ D =
      if h : (Finset.univ : Finset (Fin D.card)).Nonempty then
        Finset.univ.sup' h fun i ↦ ((D.toFamily i).2 - (D.toFamily i).1) / 2 else 0 := by
  rw [bottleneckDist_comm, bottleneckDist_empty_right]
/-- Exact formula for `bottleneckDist D ∅` when `D` is nonempty. -/
theorem bottleneckDist_empty_right_of_nonempty {D : PersistenceDiagram} (hD : D.Nonempty) :
    bottleneckDist D ∅ =
      Finset.univ.sup' ⟨⟨0, (D.card_pos_iff_nonempty).mpr hD⟩, Finset.mem_univ _⟩
        fun i ↦ ((D.toFamily i).2 - (D.toFamily i).1) / 2 := by
  have hne : (Finset.univ : Finset (Fin D.card)).Nonempty :=
    ⟨⟨0, (D.card_pos_iff_nonempty).mpr hD⟩, Finset.mem_univ _⟩
  rw [bottleneckDist_empty_right, dite_eq_left hne]
/-- Every point `p ∈ D` satisfies `(p.2 - p.1) / 2 ≤ bottleneckDist D ∅`. -/
theorem le_bottleneckDist_empty_right_of_mem {D : PersistenceDiagram} {p : ℝ × ℝ} (hp : p ∈ D) :
    (p.2 - p.1) / 2 ≤ bottleneckDist D ∅ := by
  obtain ⟨i, rfl⟩ := D.exists_mem_toFamily_eq hp
  rw [bottleneckDist_empty_right, dite_eq_left ⟨i, Finset.mem_univ i⟩]
  exact Finset.le_sup' (fun k ↦ ((D.toFamily k).2 - (D.toFamily k).1) / 2) (Finset.mem_univ i)
/-- Upper-bound characterization of `bottleneckDist D ∅ ≤ δ` when `0 ≤ δ`. -/
theorem bottleneckDist_empty_right_le_iff {D : PersistenceDiagram} {δ : ℝ} (hδ : 0 ≤ δ) :
    bottleneckDist D ∅ ≤ δ ↔ ∀ p ∈ D, (p.2 - p.1) / 2 ≤ δ := by
  refine ⟨fun h p hp ↦ (le_bottleneckDist_empty_right_of_mem hp).trans h, fun h ↦ ?_⟩
  rw [bottleneckDist_empty_right]; split_ifs
  · exact (Finset.sup'_le_iff _ _).mpr fun i _ ↦ h (D.toFamily i) (D.toFamily_mem i)
  · exact hδ
/-- For nonempty `D`, some `p ∈ D` attains `(p.2 - p.1) / 2 = bottleneckDist D ∅`. -/
theorem exists_mem_eq_bottleneckDist_empty_right {D : PersistenceDiagram} (hD : D.Nonempty) :
    ∃ p ∈ D, (p.2 - p.1) / 2 = bottleneckDist D ∅ := by
  have hne : (Finset.univ : Finset (Fin D.card)).Nonempty :=
    ⟨⟨0, (D.card_pos_iff_nonempty).mpr hD⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup' hne fun i ↦ ((D.toFamily i).2 - (D.toFamily i).1) / 2
  exact ⟨D.toFamily i, D.toFamily_mem i, by rw [bottleneckDist_empty_right, dite_eq_left hne, hi]⟩
/-- Exact formula for `wassersteinDist p D ∅`. -/
theorem wassersteinDist_empty_right (p : ℝ) (D : PersistenceDiagram) :
    wassersteinDist p D ∅ =
      (∑ i : Fin D.card, dist (D.toFamily i) (diagonalProj (D.toFamily i)) ^ p) ^ (1 / p) := by
  obtain ⟨m, hm⟩ := exists_pequiv_wassersteinMatchingCost_eq p D ∅
  rw [← hm, wassersteinMatchingCost_def]
  have hsum₂ : (∑ j : Fin (∅ : PersistenceDiagram).card, match m.symm j with
      | some _ => 0 | none => dist ((∅ : PersistenceDiagram).toFamily j)
        (diagonalProj ((∅ : PersistenceDiagram).toFamily j)) ^ p) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
  rw [hsum₂, add_zero]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pequiv_empty_right_apply_none m i]
/-- Exact formula for `wassersteinDist p ∅ D`. -/
theorem wassersteinDist_empty_left (p : ℝ) (D : PersistenceDiagram) : wassersteinDist p ∅ D =
    (∑ i : Fin D.card, dist (D.toFamily i) (diagonalProj (D.toFamily i)) ^ p) ^ (1 / p) := by
  rw [wassersteinDist_comm, wassersteinDist_empty_right]
/-- Exact $p$-th power formula for `wassersteinDist p D ∅` when `0 < p`. -/
theorem wassersteinDist_empty_right_rpow {p : ℝ} (hp : 0 < p) (D : PersistenceDiagram) :
    wassersteinDist p D ∅ ^ p =
      ∑ i : Fin D.card, dist (D.toFamily i) (diagonalProj (D.toFamily i)) ^ p := by
  rw [wassersteinDist_empty_right, one_div]
  exact Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) hp.ne'
/-- Multiset sum formula for `wassersteinDist p D ∅ ^ p` when `0 < p`. -/
theorem wassersteinDist_empty_right_rpow_eq_multiset_sum {p : ℝ} (hp : 0 < p)
    (D : PersistenceDiagram) : wassersteinDist p D ∅ ^ p =
      (D.points.map fun q ↦ dist q (diagonalProj q) ^ p).sum := by
  rw [wassersteinDist_empty_right_rpow hp]
  change (Finset.univ.val.map ((fun q ↦ dist q (diagonalProj q) ^ p) ∘ D.toFamily)).sum = _
  rw [← Multiset.map_map, D.multiset_map_toFamily]
end EmptyFormulas
/-! ### Benchmark witnesses and non-vacuity checks -/
section Benchmarks
/-- Concrete benchmark: `singleton (0, 4)` has bottleneck distance `2` to `∅`. -/
private theorem bottleneckDist_singleton_zero_four_empty :
    bottleneckDist (PersistenceDiagram.singleton (0, 4) (by norm_num)) ∅ = 2 := by
  let D := PersistenceDiagram.singleton ((0 : ℝ), 4) (by norm_num)
  have hne : (Finset.univ : Finset (Fin D.card)).Nonempty := ⟨⟨0, by simp [D]⟩, Finset.mem_univ _⟩
  have hmem : ∀ i : Fin D.card, D.toFamily i = (0, 4) := fun i ↦
    Multiset.mem_singleton.mp (D.toFamily_mem i)
  rw [bottleneckDist_empty_right, dite_eq_left hne]
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ by rw [hmem i]; norm_num) ?_
  have hle := Finset.le_sup' (fun i : Fin D.card ↦ ((D.toFamily i).2 - (D.toFamily i).1) / 2)
    hne.choose_spec; rw [hmem hne.choose] at hle; linarith
/-- Concrete separation benchmark: `D₁ = {(0, 4)}` and `D₂ = {(1, 5)}` satisfy
`bottleneckDist D₁ D₂ ≤ 1` while `trivialMatching` has cost `2`. -/
private theorem not_isPerfectBottleneckMatching_trivialMatching_witness :
    let D₁ := PersistenceDiagram.singleton (0, 4) (by norm_num)
    let D₂ := PersistenceDiagram.singleton (1, 5) (by norm_num)
    bottleneckDist D₁ D₂ ≤ 1 ∧ (PaddedBijection.trivialMatching D₁ D₂).bottleneckCost = 2 ∧
      ¬ IsPerfectBottleneckMatching (PaddedBijection.trivialMatching D₁ D₂) := by
  intro D₁ D₂
  have hmem₁ : ∀ i : Fin D₁.card, D₁.toFamily i = (0, 4) := fun i ↦
    Multiset.mem_singleton.mp (D₁.toFamily_mem i)
  have hmem₂ : ∀ j : Fin D₂.card, D₂.toFamily j = (1, 5) := fun j ↦
    Multiset.mem_singleton.mp (D₂.toFamily_mem j)
  have h1 : bottleneckDist D₁ D₂ ≤ 1 := by
    let e : Fin D₁.card ≃ Fin D₂.card := Fintype.equivOfCardEq (by simp [D₁, D₂])
    refine (bottleneckDist_le_bottleneckMatchingCost D₁ D₂ e.toPEquiv).trans ?_
    rw [bottleneckMatchingCost_le_iff]
    refine ⟨by norm_num, fun i j _ ↦ ?_, by simp, fun j hj ↦ by
      rw [← Equiv.toPEquiv_symm] at hj; simp at hj⟩
    rw [hmem₁ i, hmem₂ j, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
  have h2 : (PaddedBijection.trivialMatching D₁ D₂).bottleneckCost = 2 := by
    have hsup (D : PersistenceDiagram) (q : ℝ × ℝ) (hq : ∀ i, D.toFamily i = q)
        (hd : dist q (diagonalProj q) = 2) (hne : (Finset.univ : Finset (Fin D.card)).Nonempty) :
        Finset.univ.sup' hne (fun i ↦ dist (D.toFamily i) (diagonalProj (D.toFamily i))) = 2 := by
      refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ by rw [hq i, hd]) ?_
      have hle := Finset.le_sup' (fun i ↦ dist (D.toFamily i) (diagonalProj (D.toFamily i)))
        hne.choose_spec; rw [hq hne.choose, hd] at hle; exact hle
    have hne₁ : (Finset.univ : Finset (Fin D₁.card)).Nonempty :=
      ⟨⟨0, by simp [D₁]⟩, Finset.mem_univ _⟩
    have hne₂ : (Finset.univ : Finset (Fin D₂.card)).Nonempty :=
      ⟨⟨0, by simp [D₂]⟩, Finset.mem_univ _⟩
    rw [PaddedBijection.trivialMatching_bottleneckCost, dite_eq_left hne₁, dite_eq_left hne₂,
      hsup D₁ (0, 4) hmem₁ (by rw [dist_diagonalProj]; norm_num) hne₁,
      hsup D₂ (1, 5) hmem₂ (by rw [dist_diagonalProj]; norm_num) hne₂, max_self]
  exact ⟨h1, h2, fun hperf ↦ by rw [isPerfectBottleneckMatching_iff, h2] at hperf; linarith⟩
/-- Non-vacuity witness connecting `ElderRule.lean` to `PersistenceDiagram`:
`PersistenceDiagram.ofBirthElderPairing Submodule.ratPlaneBirthElderPairing` is nonempty and
contains `(2, 3)` and `(4, 5)`. -/
private theorem ofBirthElderPairing_ratPlane_witness :
    let D := PersistenceDiagram.ofBirthElderPairing Submodule.ratPlaneBirthElderPairing
    D.Nonempty ∧ ((2 : ℝ), 3) ∈ D ∧ ((4 : ℝ), 5) ∈ D := by
  intro D
  let s₀ : Submodule.ratPlaneBirthElderPairing.filtration.StepSlot := ⟨0, ⟨0, by simp⟩⟩
  let s₁ : Submodule.ratPlaneBirthElderPairing.filtration.StepSlot := ⟨1, ⟨0, by simp⟩⟩
  have hp0 : Submodule.ratPlaneBirthElderPairing.pointFamily s₀ = (2, 3) := by
    change (Submodule.ratPlaneStepThreshold 0, (![3, 5] : Fin 2 → ℝ) 0) = (2, 3)
    rw [Submodule.ratPlaneStepThreshold_def]; rfl
  have hp1 : Submodule.ratPlaneBirthElderPairing.pointFamily s₁ = (4, 5) := by
    change (Submodule.ratPlaneStepThreshold 1, (![3, 5] : Fin 2 → ℝ) 1) = (4, 5)
    rw [Submodule.ratPlaneStepThreshold_def]; rfl
  have hm0 : ((2 : ℝ), 3) ∈ D := (PersistenceDiagram.mem_ofBirthElderPairing _).mpr
    ⟨⟨s₀, hp0⟩, by norm_num⟩
  have hm1 : ((4 : ℝ), 5) ∈ D := (PersistenceDiagram.mem_ofBirthElderPairing _).mpr
    ⟨⟨s₁, hp1⟩, by norm_num⟩
  exact ⟨(D.nonempty_iff_exists_mem).mpr ⟨(2, 3), hm0⟩, hm0, hm1⟩
end Benchmarks
end PaperLib.AlgebraicTopology
