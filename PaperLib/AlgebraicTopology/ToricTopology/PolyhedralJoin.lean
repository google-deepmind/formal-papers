module

public import PaperLib.Topology.CWComplex.IndexedJoin
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

import Mathlib.Topology.CWComplex.Classical.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Topological and Simplicial Polyhedral Joins

Develops topological polyhedral joins (`IndexedTopJoin.polyhedralFace`,
`IndexedTopJoin.polyhedralJoin`, `IndexedTopJoin.polyhedralJoinEmpty`), their lattice laws,
closedness, binary join decomposition, finite CW subcomplex structures, the nested sigma-splitting
homeomorphism (`IndexedTopJoin.sigmaHomeomorph`), simplicial polyhedral joins
(`PreAbstractSimplicialComplex.polyhedralJoin`, `AbstractSimplicialComplex.polyhedralJoin`),
and the geometric realization theorem
(`AbstractSimplicialComplex.realizationHomeomorphPolyhedralJoin`).

## Main declarations

- `IndexedTopJoin.sigmaHomeomorph`, `IndexedTopJoin.sigmaHomeomorph_mem_subjoin_iff`,
  `IndexedTopJoin.mem_support_sigmaHomeomorph_iff`, `IndexedTopJoin.coordOption_sigmaHomeomorph`,
  `IndexedTopJoin.sigmaHomeomorph_inl_inl`.
- `IndexedTopJoin.polyhedralFace`, `IndexedTopJoin.outsideSupport`,
  `IndexedTopJoin.polyhedralJoin`, `IndexedTopJoin.polyhedralJoinEmpty`,
  `IndexedTopJoin.polyhedralJoinEmptyJoinHomeomorph`,
  `IndexedTopJoin.polyhedralJoinSubcomplex`, `IndexedTopJoin.polyhedralJoinEmptySubcomplex`.
- `PreAbstractSimplicialComplex.polyhedralJoin`, `AbstractSimplicialComplex.polyhedralJoin`,
  `AbstractSimplicialComplex.realizationHomeomorphPolyhedralJoinEmpty`,
  `AbstractSimplicialComplex.polyhedralJoinEmptyPolyhedralJoinHomeomorph`,
  `AbstractSimplicialComplex.realizationHomeomorphPolyhedralJoin`,
  `AbstractSimplicialComplex.realizationHomeomorphPolyhedralJoinEmptyOfBot`.

## References

* Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the Independence Complex of a
  Forest*, arXiv:2303.11984 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Set Topology
open Convexity (StdSimplex)
open CWComplex (Subcomplex)
open scoped ContinuousMap

universe u v w w'

namespace IndexedTopJoin

/-! ### 1. Sigma-Splitting Homeomorphism for `IndexedTopJoin` -/

section SigmaSplit

/-- Membership in `subjoin` transported along `IndexedTopJoin.equivHomeomorph`. -/
@[simp, grind =] theorem equivHomeomorph_mem_subjoin_iff {ι : Type w} {κ : Type v}
    {Y : κ → Type u} [∀ k, TopologicalSpace (Y k)] (e : ι ≃ κ) (A : ∀ k, Set (Y k))
    (z : IndexedTopJoin (fun i ↦ Y (e i))) :
    equivHomeomorph e z ∈ subjoin A ↔ z ∈ subjoin (fun i ↦ A (e i)) := by
  simp only [mem_subjoin_iff_coordOption]
  refine ⟨fun h i x hx ↦ h (e i) x (by simp [hx]), fun h k x hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective k
  exact h i x (by simpa using hx)

/-- Membership in `subjoin` over a `[Unique ι]` index type. -/
@[simp, grind =] theorem uniqueHomeomorph_mem_subjoin_iff {ι : Type w} [Unique ι]
    {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] (A : ∀ i, Set (Y i))
    (z : IndexedTopJoin Y) :
    z ∈ subjoin A ↔ uniqueHomeomorph z ∈ A default := by
  conv_lhs => rw [← (uniqueHomeomorph (X := Y)).symm_apply_apply z, uniqueHomeomorph_symm_apply]
  exact inl_mem_subjoin_iff

private lemma tjCongr_mem_subjoin {A B A' B' : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B'] (e₁ : A ≃ₜ A') (e₂ : B ≃ₜ B')
    (S : Set A') (T : Set B') (w : TopJoin A B) :
    TopJoin.congrHomeomorph e₁ e₂ w ∈ TopJoin.subjoin S T ↔
      w ∈ TopJoin.subjoin (e₁ ⁻¹' S) (e₂ ⁻¹' T) := by
  induction w using TopJoin.ind with
  | hinl x => simp [TopJoin.congrHomeomorph_inl]
  | hinr y => simp [TopJoin.congrHomeomorph_inr]
  | hseg t x y =>
    by_cases h0 : t = 0
    · subst h0; simp [TopJoin.congrHomeomorph_inl]
    by_cases h1 : t = 1
    · subst h1; simp [TopJoin.congrHomeomorph_inr]
    simp [TopJoin.congrHomeomorph_seg, TopJoin.seg_mem_subjoin_iff_of_pos_of_lt_one
      (lt_of_le_of_ne t.property.1 (Subtype.coe_ne_coe.2 h0).symm)
      (lt_of_le_of_ne t.property.2 (Subtype.coe_ne_coe.2 h1))]

private abbrev finSuccEquivPUnit (n : ℕ) : Fin n ⊕ PUnit.{1} ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun k := Fin.lastCases (Sum.inr PUnit.unit) Sum.inl k
  left_inv := fun | .inl i => by simp | .inr ⟨⟩ => by simp
  right_inv k := by induction k using Fin.lastCases <;> simp

private def finSuccSplitHomeomorph {n : ℕ} {X : Fin (n + 1) → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)] :
    TopJoin (IndexedTopJoin (fun i : Fin n ↦ X i.castSucc)) (X (Fin.last n)) ≃ₜ
      IndexedTopJoin X :=
  let eR : IndexedTopJoin (fun _ : PUnit.{1} ↦ X (Fin.last n)) ≃ₜ X (Fin.last n) :=
    uniqueHomeomorph
  (TopJoin.congrHomeomorph (Homeomorph.refl _) eR.symm).trans
    ((topJoinSumHomeomorph (X := fun s ↦ X (finSuccEquivPUnit n s))).trans
      (equivHomeomorph (finSuccEquivPUnit n)))

private lemma finSuccSplitHomeomorph_mem_subjoin_iff {n : ℕ} {X : Fin (n + 1) → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    (A : ∀ i, Set (X i))
    (w : TopJoin (IndexedTopJoin (fun i : Fin n ↦ X i.castSucc)) (X (Fin.last n))) :
    finSuccSplitHomeomorph w ∈ subjoin A ↔
      w ∈ TopJoin.subjoin (subjoin (fun i : Fin n ↦ A i.castSucc)) (A (Fin.last n)) := by
  refine (equivHomeomorph_mem_subjoin_iff (finSuccEquivPUnit n) A _).trans ?_
  refine (topJoinSumHomeomorph_mem_subjoin_iff
    (X := fun s ↦ X (finSuccEquivPUnit n s))
    (fun s ↦ A (finSuccEquivPUnit n s)) _).trans ?_
  refine (tjCongr_mem_subjoin (Homeomorph.refl _)
    (uniqueHomeomorph (ι := PUnit.{1}) (X := fun _ ↦ X (Fin.last n))).symm _ _ w).trans ?_
  refine iff_of_eq (congrArg (w ∈ TopJoin.subjoin _ ·) (Set.ext fun y ↦ ?_))
  change (uniqueHomeomorph (ι := PUnit.{1}) (X := fun _ ↦ X (Fin.last n))).symm y ∈
    subjoin (fun _ : PUnit.{1} ↦ A (Fin.last n)) ↔ _
  rw [uniqueHomeomorph_symm_apply]
  exact inl_mem_subjoin_iff

private def homeomorphOfIsEmpty {A : Type u} {B : Type v} [TopologicalSpace A]
    [TopologicalSpace B] [IsEmpty A] [IsEmpty B] : A ≃ₜ B where
  toEquiv := Equiv.equivOfIsEmpty A B
  continuous_toFun := continuous_iff_isClosed.2 fun _ _ ↦ by
    rw [Set.eq_empty_of_isEmpty (_ ⁻¹' _)]; exact isClosed_empty
  continuous_invFun := continuous_iff_isClosed.2 fun _ _ ↦ by
    rw [Set.eq_empty_of_isEmpty (_ ⁻¹' _)]; exact isClosed_empty

private abbrev sigmaFinSuccEquiv {n : ℕ} (V : Fin (n + 1) → Type w') :
    (Σ i : Fin n, V i.castSucc) ⊕ V (Fin.last n) ≃ Σ i : Fin (n + 1), V i where
  toFun
    | .inl p => ⟨p.1.castSucc, p.2⟩
    | .inr v => ⟨Fin.last n, v⟩
  invFun p := Fin.lastCases (fun v ↦ Sum.inr v) (fun i v ↦ Sum.inl ⟨i, v⟩) p.1 p.2
  left_inv := fun
    | .inl ⟨i, v⟩ => by simp
    | .inr v => by simp
  right_inv p := by
    rcases p with ⟨k, v⟩
    induction k using Fin.lastCases <;> simp

private def finSigmaHomeomorph : (n : ℕ) → (V : Fin n → Type w') →
    (X : (Σ i : Fin n, V i) → Type u) → [∀ i, Finite (V i)] →
    [∀ p, TopologicalSpace (X p)] → [∀ p, CompactSpace (X p)] → [∀ p, T2Space (X p)] →
    IndexedTopJoin (fun i : Fin n ↦ IndexedTopJoin (fun v : V i ↦ X ⟨i, v⟩)) ≃ₜ
      IndexedTopJoin X
  | 0, _, _, _, _, _, _ => homeomorphOfIsEmpty
  | n + 1, V, X, _, _, _, _ =>
    let ih := finSigmaHomeomorph n (fun i ↦ V i.castSucc) (fun p ↦ X ⟨p.1.castSucc, p.2⟩)
    have _ : ∀ i, CompactSpace (IndexedTopJoin (fun v : V i ↦ X ⟨i, v⟩)) := fun _ ↦ compactSpace
    (finSuccSplitHomeomorph.symm.trans
      (TopJoin.congrHomeomorph ih (Homeomorph.refl _))).trans
      ((topJoinSumHomeomorph (X := fun s ↦ X (sigmaFinSuccEquiv V s))).trans
        (equivHomeomorph (sigmaFinSuccEquiv V)))

private lemma finSigmaHomeomorph_mem_subjoin_iff : ∀ (n : ℕ) (V : Fin n → Type w')
    (X : (Σ i : Fin n, V i) → Type u) [∀ i, Finite (V i)]
    [∀ p, TopologicalSpace (X p)] [∀ p, CompactSpace (X p)] [∀ p, T2Space (X p)]
    (A : ∀ p, Set (X p))
    (z : IndexedTopJoin (fun i : Fin n ↦ IndexedTopJoin (fun v : V i ↦ X ⟨i, v⟩))),
    finSigmaHomeomorph n V X z ∈ subjoin A ↔
      z ∈ subjoin (fun i ↦ subjoin (fun v ↦ A ⟨i, v⟩))
  | 0, _, _, _, _, _, _, _, z => isEmptyElim z
  | n + 1, V, X, _, _, _, _, A, z => by
    have _ : ∀ i, CompactSpace (IndexedTopJoin (fun v : V i ↦ X ⟨i, v⟩)) := fun _ ↦ compactSpace
    let ih := finSigmaHomeomorph n (fun i ↦ V i.castSucc) (fun p ↦ X ⟨p.1.castSucc, p.2⟩)
    refine (equivHomeomorph_mem_subjoin_iff (sigmaFinSuccEquiv V) A _).trans ?_
    refine (topJoinSumHomeomorph_mem_subjoin_iff
      (X := fun s ↦ X (sigmaFinSuccEquiv V s))
      (fun s ↦ A (sigmaFinSuccEquiv V s)) _).trans ?_
    refine (tjCongr_mem_subjoin ih (Homeomorph.refl _) _ _
      (finSuccSplitHomeomorph.symm z)).trans ?_
    change finSuccSplitHomeomorph.symm z ∈ TopJoin.subjoin
      (ih ⁻¹' subjoin (fun p : Σ i : Fin n, V i.castSucc ↦ A ⟨p.1.castSucc, p.2⟩))
      (subjoin (fun v : V (Fin.last n) ↦ A ⟨Fin.last n, v⟩)) ↔ _
    have hL : ih ⁻¹' subjoin (fun p : Σ i : Fin n, V i.castSucc ↦ A ⟨p.1.castSucc, p.2⟩) =
        subjoin (fun i : Fin n ↦ subjoin (fun v : V i.castSucc ↦ A ⟨i.castSucc, v⟩)) :=
      Set.ext fun w ↦ finSigmaHomeomorph_mem_subjoin_iff n (fun i : Fin n ↦ V i.castSucc)
        (fun p ↦ X ⟨p.1.castSucc, p.2⟩) (fun p ↦ A ⟨p.1.castSucc, p.2⟩) w
    rw [hL]
    refine (finSuccSplitHomeomorph_mem_subjoin_iff
      (X := fun i : Fin (n + 1) ↦ IndexedTopJoin (fun v : V i ↦ X ⟨i, v⟩))
      (fun i ↦ subjoin (fun v ↦ A ⟨i, v⟩)) (finSuccSplitHomeomorph.symm z)).symm.trans ?_
    rw [finSuccSplitHomeomorph.apply_symm_apply]

private noncomputable def idxEquiv (ι : Type w) [Finite ι] :
    Σ n : ℕ, Fin n ≃ ι :=
  let _ := Fintype.ofFinite ι
  ⟨Fintype.card ι, (Fintype.equivFin ι).symm⟩

section SigmaMain

variable {ι : Type w} {V : ι → Type w'} {X : (Σ i, V i) → Type u}
  [Finite ι] [∀ i, Finite (V i)] [∀ p, TopologicalSpace (X p)]
  [∀ p, CompactSpace (X p)] [∀ p, T2Space (X p)]

private abbrev sigmaEquivLeft {κ : Type v} {ι : Type w} (e : κ ≃ ι) (V : ι → Type w') :
    (Σ k : κ, V (e k)) ≃ Σ i : ι, V i where
  toFun p := ⟨e p.1, p.2⟩
  invFun q := ⟨e.symm q.1, cast (congrArg V (e.apply_symm_apply q.1).symm) q.2⟩
  left_inv p := Sigma.ext (e.symm_apply_apply p.1) (cast_heq _ p.2)
  right_inv q := Sigma.ext (e.apply_symm_apply q.1) (cast_heq _ q.2)

/-- Canonical nested-join splitting homeomorphism
`(*_{i} *_{v : V i} X ⟨i, v⟩) ≃ₜ *_{p : Σ i, V i} X p`. -/
def sigmaHomeomorph :
    IndexedTopJoin (fun i : ι ↦ IndexedTopJoin (fun v : V i ↦ X ⟨i, v⟩)) ≃ₜ
      IndexedTopJoin X :=
  let ne := idxEquiv ι
  let e := sigmaEquivLeft ne.2 V
  ((equivHomeomorph ne.2).symm.trans
    (finSigmaHomeomorph ne.1 (fun k ↦ V (ne.2 k)) (fun p ↦ X (e p)))).trans
      (equivHomeomorph e)

/-- Membership in `subjoin` transported along `IndexedTopJoin.sigmaHomeomorph`. -/
theorem sigmaHomeomorph_mem_subjoin_iff (A : ∀ p : Σ i, V i, Set (X p))
    (z : IndexedTopJoin (fun i : ι ↦ IndexedTopJoin (fun v : V i ↦ X ⟨i, v⟩))) :
    sigmaHomeomorph z ∈ subjoin A ↔ z ∈ subjoin (fun i ↦ subjoin (fun v ↦ A ⟨i, v⟩)) := by
  let ne := idxEquiv ι
  let e := sigmaEquivLeft ne.2 V
  refine (equivHomeomorph_mem_subjoin_iff e A _).trans ?_
  refine (finSigmaHomeomorph_mem_subjoin_iff ne.1 (fun k ↦ V (ne.2 k))
    (fun p ↦ X (e p)) (fun p ↦ A (e p)) ((equivHomeomorph ne.2).symm z)).trans ?_
  change (equivHomeomorph ne.2).symm z ∈
    subjoin (fun i ↦ subjoin (fun v ↦ A ⟨ne.2 i, v⟩)) ↔ _
  rw [← equivHomeomorph_mem_subjoin_iff ne.2
    (fun i ↦ subjoin (fun v ↦ A ⟨i, v⟩)) ((equivHomeomorph ne.2).symm z),
    (equivHomeomorph ne.2).apply_symm_apply]

/-- Support characterization for `IndexedTopJoin.sigmaHomeomorph`: a pair `⟨i, v⟩` lies in the
support of `sigmaHomeomorph z` iff `i` lies in `z.support` and `v` lies in the support of the
`i`-coordinate of `z`. -/
theorem mem_support_sigmaHomeomorph_iff
    (z : IndexedTopJoin (fun i : ι ↦ IndexedTopJoin (fun v : V i ↦ X ⟨i, v⟩)))
    (p : Σ i, V i) :
    p ∈ (sigmaHomeomorph z).support ↔
      ∃ h : weight p.1 z ≠ 0, p.2 ∈ (coord z p.1 h).support := by
  classical
  let A : ∀ q : Σ i, V i, Set (X q) := Function.update (fun _ ↦ Set.univ) p ∅
  have h1 : sigmaHomeomorph z ∈ subjoin A ↔ p ∉ (sigmaHomeomorph z).support := by
    rw [mem_subjoin_iff, mem_support_iff]
    refine ⟨fun h hw ↦ ?_, fun h q hq ↦ ?_⟩
    · have := h p hw; simp [A] at this
    · by_cases hqp : q = p
      · subst hqp; exact (h hq).elim
      · simp [A, hqp]
  have h2 : z ∈ subjoin (fun i ↦ subjoin (fun v ↦ A ⟨i, v⟩)) ↔
      ¬ ∃ h : weight p.1 z ≠ 0, p.2 ∈ (coord z p.1 h).support := by
    rw [mem_subjoin_iff]
    push Not
    refine ⟨fun h hw hsupp ↦ ?_, fun h i hi ↦ ?_⟩
    · have := mem_subjoin_iff.1 (h p.1 hw) p.2 (mem_support_iff.1 hsupp)
      simp [A] at this
    · rw [mem_subjoin_iff]
      intro v hv
      by_cases hq : (⟨i, v⟩ : Σ j, V j) = p
      · have hi1 : i = p.1 := congrArg Sigma.fst hq
        subst hi1
        have hv1 : v = p.2 := eq_of_heq (Sigma.ext_iff.1 hq).2
        subst hv1
        exact (h hi (mem_support_iff.2 hv)).elim
      · simp [A, hq]
  have heq := sigmaHomeomorph_mem_subjoin_iff (V := V) (X := X) A z
  rw [h1, h2] at heq
  exact not_iff_not.1 heq

/-- Optional coordinate formula for `IndexedTopJoin.sigmaHomeomorph`. -/
@[simp, grind =] theorem coordOption_sigmaHomeomorph
    (z : IndexedTopJoin (fun i : ι ↦ IndexedTopJoin (fun v : V i ↦ X ⟨i, v⟩)))
    (p : Σ i, V i) :
    coordOption (sigmaHomeomorph z) p = (coordOption z p.1).bind (fun y ↦ coordOption y p.2) := by
  classical
  cases h : coordOption (sigmaHomeomorph z) p with
  | none =>
    have hw : weight p (sigmaHomeomorph z) = 0 := coordOption_eq_none_iff.1 h
    have hn : ¬ ∃ h1 : weight p.1 z ≠ 0, p.2 ∈ (coord z p.1 h1).support :=
      (mem_support_sigmaHomeomorph_iff z p).not.1 (by simp [mem_support_iff, hw])
    cases h1 : coordOption z p.1 with
    | none => rfl
    | some y =>
      have hw1 : weight p.1 z ≠ 0 := isSome_coordOption_iff.1 (by simp [h1])
      have hy : y = coord z p.1 hw1 :=
        Option.some.inj (h1.symm.trans (coordOption_eq_some_coord hw1))
      subst hy
      have hnp2 : p.2 ∉ (coord z p.1 hw1).support := fun hs ↦ hn ⟨hw1, hs⟩
      rw [mem_support_iff, not_not] at hnp2
      exact (coordOption_eq_none_iff.2 hnp2).symm
  | some x =>
    have hw : weight p (sigmaHomeomorph z) ≠ 0 := isSome_coordOption_iff.1 (by simp [h])
    obtain ⟨hw1, hsupp2⟩ := (mem_support_sigmaHomeomorph_iff z p).1 (mem_support_iff.2 hw)
    have hw2 : weight p.2 (coord z p.1 hw1) ≠ 0 := mem_support_iff.1 hsupp2
    let A : ∀ q : Σ i, V i, Set (X q) := Function.update (fun _ ↦ Set.univ) p {x}
    have hzA : sigmaHomeomorph z ∈ subjoin A := mem_subjoin_iff_coordOption.2 fun q y hy ↦ by
      by_cases hqp : q = p
      · subst hqp; rw [h, Option.some.injEq] at hy; simp [A, hy]
      · simp [A, hqp]
    have hzB := (sigmaHomeomorph_mem_subjoin_iff (V := V) (X := X) A z).1 hzA
    have hyA := mem_subjoin_iff.1 (mem_subjoin_iff.1 hzB p.1 hw1) p.2 hw2
    have hyx : coord (coord z p.1 hw1) p.2 hw2 = x := by simpa [A] using hyA
    rw [coordOption_eq_some_coord hw1, Option.bind_some, coordOption_eq_some_coord hw2, hyx]

/-- Endpoints `inl i (inl v x)` map under `sigmaHomeomorph` to `inl ⟨i, v⟩ x`. -/
@[simp, grind =] theorem sigmaHomeomorph_inl_inl (i : ι) (v : V i) (x : X ⟨i, v⟩) :
    sigmaHomeomorph (inl i (inl v x)) =
      (inl ⟨i, v⟩ x : IndexedTopJoin X) := by
  classical
  have _ : Fintype (Σ j, V j) := Fintype.ofFinite _
  have hc : ∀ q : Σ j, V j,
      coordOption (sigmaHomeomorph (inl i (inl v x))) q =
        coordOption (inl (X := X) ⟨i, v⟩ x) q := fun q ↦ by
    rw [coordOption_sigmaHomeomorph]
    by_cases hqi : q.1 = i
    · rcases q with ⟨j, w⟩; dsimp at hqi; subst hqi
      rw [coordOption_inl_self, Option.bind_some]
      by_cases hwv : w = v
      · subst hwv; simp
      · rw [coordOption_inl_of_ne hwv, coordOption_inl_of_ne (fun h ↦ hwv (by cases h; rfl))]
    · rw [coordOption_inl_of_ne hqi, Option.bind_none,
        coordOption_inl_of_ne (fun h ↦ hqi (congrArg Sigma.fst h))]
  have hw0 : ∀ q : Σ j, V j, q ≠ ⟨i, v⟩ →
      weight q (sigmaHomeomorph (inl i (inl v x))) = 0 := fun q hq ↦
    coordOption_eq_none_iff.1 ((hc q).trans (coordOption_inl_of_ne hq x))
  refine ext_weight_coordOption (fun q ↦ ?_) hc
  by_cases hq : q = ⟨i, v⟩
  · subst hq
    have hs1 := sum_weight (sigmaHomeomorph (inl i (inl v x)))
    have hs2 := sum_weight (inl (X := X) ⟨i, v⟩ x)
    rw [Finset.sum_eq_single ⟨i, v⟩ (fun b _ hb ↦ by simp [hw0 b hb]) (by simp)] at hs1
    rw [Finset.sum_eq_single ⟨i, v⟩ (fun b _ hb ↦ by simp [weight_inl_of_ne hb]) (by simp)] at hs2
    exact Subtype.ext (hs1.trans hs2.symm)
  · rw [hw0 q hq, weight_inl_of_ne hq]

end SigmaMain

end SigmaSplit

/-! ### 2. Topological Polyhedral Join and Finite CW Subcomplexes -/

section PolyhedralJoinDef

variable {ι : Type w} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]

/-- The face subjoin `(A, X)^σ = *_{i : ι} B_i` where `B_i = univ` for `i ∈ σ` and
`B_i = A_i` for `i ∉ σ`. -/
def polyhedralFace (A : ∀ i, Set (X i)) (σ : Set ι) : Set (IndexedTopJoin X) :=
  subjoin fun i ↦ @ite _ (i ∈ σ) (Classical.propDecidable _) univ (A i)

theorem polyhedralFace_def (A : ∀ i, Set (X i)) (σ : Set ι) :
    polyhedralFace A σ =
      subjoin fun i ↦ @ite _ (i ∈ σ) (Classical.propDecidable _) univ (A i) := by rfl

/-- Membership characterization for `IndexedTopJoin.polyhedralFace`. -/
theorem mem_polyhedralFace_iff {A : ∀ i, Set (X i)} {σ : Set ι} {z : IndexedTopJoin X} :
    z ∈ polyhedralFace A σ ↔ ∀ (i : ι) (h : weight i z ≠ 0), i ∈ σ ∨ coord z i h ∈ A i := by
  rw [polyhedralFace_def, mem_subjoin_iff]
  refine forall₂_congr fun i _ ↦ ?_
  by_cases hi : i ∈ σ <;> simp [hi]

/-- Inclusion of `IndexedTopJoin.inl` into `polyhedralFace`. -/
@[simp, grind =] theorem inl_mem_polyhedralFace_iff {A : ∀ i, Set (X i)} {σ : Set ι} {i : ι}
    {x : X i} : inl i x ∈ polyhedralFace A σ ↔ i ∈ σ ∨ x ∈ A i := by
  rw [polyhedralFace_def, inl_mem_subjoin_iff]; by_cases hi : i ∈ σ <;> simp [hi]

@[simp, grind =] theorem polyhedralFace_empty_set (A : ∀ i, Set (X i)) :
    polyhedralFace A ∅ = subjoin A := by
  simp [polyhedralFace_def]

@[simp, grind =] theorem polyhedralFace_univ (A : ∀ i, Set (X i)) :
    polyhedralFace A univ = univ := by
  simp [polyhedralFace_def]

theorem polyhedralFace_mono {A B : ∀ i, Set (X i)} {σ τ : Set ι}
    (hAB : ∀ i, A i ⊆ B i) (hστ : σ ⊆ τ) :
    polyhedralFace A σ ⊆ polyhedralFace B τ := fun _ hz ↦
  mem_polyhedralFace_iff.2 fun i hi ↦
    (mem_polyhedralFace_iff.1 hz i hi).imp (fun h ↦ hστ h) (fun h ↦ hAB i h)

/-- The finite set of indices where `z` has nonzero weight and coordinate outside `A i`. -/
def outsideSupport (A : ∀ i, Set (X i)) (z : IndexedTopJoin X) : Finset ι :=
  let _ := Classical.propDecidable
  z.support.filter fun i ↦ ∃ h : weight i z ≠ 0, coord z i h ∉ A i

/-- Membership characterization for `IndexedTopJoin.outsideSupport`. -/
@[simp, grind =] theorem mem_outsideSupport_iff {A : ∀ i, Set (X i)} {z : IndexedTopJoin X}
    {i : ι} :
    i ∈ outsideSupport A z ↔ ∃ h : weight i z ≠ 0, coord z i h ∉ A i := by
  classical
  simp only [outsideSupport, Finset.mem_filter, mem_support_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

theorem outsideSupport_subset_support (A : ∀ i, Set (X i)) (z : IndexedTopJoin X) :
    outsideSupport A z ⊆ z.support := fun _ h ↦
  mem_support_iff.2 (mem_outsideSupport_iff.1 h).1

@[simp, grind =] theorem outsideSupport_empty (z : IndexedTopJoin X) :
    outsideSupport (fun _ ↦ (∅ : Set (X _))) z = z.support := by
  ext i; simp

@[simp, grind =] theorem outsideSupport_univ (z : IndexedTopJoin X) :
    outsideSupport (fun _ ↦ (univ : Set (X _))) z = ∅ := by
  ext i; simp

theorem outsideSupport_mono {A B : ∀ i, Set (X i)} (hAB : ∀ i, A i ⊆ B i)
    (z : IndexedTopJoin X) : outsideSupport B z ⊆ outsideSupport A z := fun _ h ↦
  let ⟨hw, hn⟩ := mem_outsideSupport_iff.1 h
  mem_outsideSupport_iff.2 ⟨hw, fun ha ↦ hn (hAB _ ha)⟩

/-- Characterization of `polyhedralFace A σ` in terms of `outsideSupport`. -/
theorem mem_polyhedralFace_iff_outsideSupport_subset {A : ∀ i, Set (X i)} {σ : Set ι}
    {z : IndexedTopJoin X} :
    z ∈ polyhedralFace A σ ↔ (outsideSupport A z : Set ι) ⊆ σ := by
  rw [mem_polyhedralFace_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨hw, hn⟩ := mem_outsideSupport_iff.1 (Finset.mem_coe.1 hi)
    exact (h i hw).resolve_right hn
  · by_cases ha : coord z i hi ∈ A i
    · exact Or.inr ha
    · exact Or.inl (h (Finset.mem_coe.2 (mem_outsideSupport_iff.2 ⟨hi, ha⟩)))

/-- The **topological polyhedral join** `Z(M; (X, A)) = *^M (X, A)` associated to a
pre-abstract simplicial complex `M` on `ι` and a family of pairs `(X_i, A_i)`. -/
def polyhedralJoin (M : PreAbstractSimplicialComplex ι) (A : ∀ i, Set (X i)) :
    Set (IndexedTopJoin X) :=
  {z : IndexedTopJoin X | outsideSupport A z = ∅ ∨ outsideSupport A z ∈ M}

@[simp, grind =] theorem mem_polyhedralJoin_iff {M : PreAbstractSimplicialComplex ι}
    {A : ∀ i, Set (X i)} {z : IndexedTopJoin X} :
    z ∈ polyhedralJoin M A ↔ outsideSupport A z = ∅ ∨ outsideSupport A z ∈ M := Iff.rfl

/-- Explicit union decomposition of `IndexedTopJoin.polyhedralJoin`. -/
theorem polyhedralJoin_eq_iUnion (M : PreAbstractSimplicialComplex ι) (A : ∀ i, Set (X i)) :
    polyhedralJoin M A = polyhedralFace A ∅ ∪ ⋃ σ ∈ M, polyhedralFace A (σ : Set ι) := by
  ext z
  simp only [mem_polyhedralJoin_iff, mem_union, mem_iUnion,
    mem_polyhedralFace_iff_outsideSupport_subset, Set.subset_empty_iff, Finset.coe_eq_empty,
    Finset.coe_subset, exists_prop]
  refine ⟨fun h ↦ h.imp_right fun hM ↦ ⟨outsideSupport A z, hM, Subset.rfl⟩, fun h ↦ ?_⟩
  rcases h with h0 | ⟨σ, hσM, hsub⟩
  · exact Or.inl h0
  · by_cases he : outsideSupport A z = ∅
    · exact Or.inl he
    · exact Or.inr ((M.isRelLowerSet_faces hσM).2 hsub (Finset.ne_empty_iff_nonempty.1 he))

/-- When `M ≠ ⊥`, the empty-face summand is redundant in `polyhedralJoin_eq_iUnion`. -/
theorem polyhedralJoin_eq_iUnion_of_ne_bot {M : PreAbstractSimplicialComplex ι} (hM : M ≠ ⊥)
    (A : ∀ i, Set (X i)) :
    polyhedralJoin M A = ⋃ σ ∈ M, polyhedralFace A (σ : Set ι) := by
  rw [polyhedralJoin_eq_iUnion, union_eq_right]
  have hne : M.faces.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hM (SetLike.ext fun τ ↦ ⟨fun hτ ↦ False.elim (by
      change τ ∈ M.faces at hτ; rw [h] at hτ; exact hτ),
      fun hτ ↦ False.elim (Set.notMem_empty τ hτ)⟩)
  obtain ⟨τ, hτ⟩ := hne
  exact (polyhedralFace_mono (fun _ ↦ Subset.rfl) (empty_subset (τ : Set ι))).trans
    (subset_biUnion_of_mem (u := fun s : Finset ι ↦ polyhedralFace A (s : Set ι)) hτ)

@[simp, grind =] theorem polyhedralJoin_bot (A : ∀ i, Set (X i)) :
    polyhedralJoin (⊥ : PreAbstractSimplicialComplex ι) A = polyhedralFace A ∅ := by
  ext z
  simp only [mem_polyhedralJoin_iff, mem_polyhedralFace_iff_outsideSupport_subset,
    Set.subset_empty_iff, Finset.coe_eq_empty]
  have hbot : outsideSupport A z ∉ (⊥ : PreAbstractSimplicialComplex ι) := Set.notMem_empty _
  tauto

theorem polyhedralJoin_mono_complex {M₁ M₂ : PreAbstractSimplicialComplex ι} (hM : M₁ ≤ M₂)
    (A : ∀ i, Set (X i)) : polyhedralJoin M₁ A ⊆ polyhedralJoin M₂ A :=
  fun _ hz ↦ hz.imp_right fun h ↦ hM h

theorem polyhedralJoin_mono_pair (M : PreAbstractSimplicialComplex ι) {A B : ∀ i, Set (X i)}
    (hAB : ∀ i, A i ⊆ B i) : polyhedralJoin M A ⊆ polyhedralJoin M B := fun z hz ↦ by
  have hsub := outsideSupport_mono hAB z
  rcases hz with h0 | hmem
  · exact Or.inl (Finset.subset_empty.1 (hsub.trans (Finset.subset_empty.2 h0)))
  · by_cases he : outsideSupport B z = ∅
    · exact Or.inl he
    · exact Or.inr ((M.isRelLowerSet_faces hmem).2 hsub (Finset.ne_empty_iff_nonempty.1 he))

@[simp, grind =] theorem polyhedralJoin_sup (M₁ M₂ : PreAbstractSimplicialComplex ι)
    (A : ∀ i, Set (X i)) :
    polyhedralJoin (M₁ ⊔ M₂) A = polyhedralJoin M₁ A ∪ polyhedralJoin M₂ A := by
  ext z
  simp only [mem_polyhedralJoin_iff, mem_union]
  change _ ∨ (outsideSupport A z ∈ M₁ ∨ outsideSupport A z ∈ M₂) ↔ _
  tauto

@[simp, grind =] theorem polyhedralJoin_inf (M₁ M₂ : PreAbstractSimplicialComplex ι)
    (A : ∀ i, Set (X i)) :
    polyhedralJoin (M₁ ⊓ M₂) A = polyhedralJoin M₁ A ∩ polyhedralJoin M₂ A := by
  ext z
  simp only [mem_polyhedralJoin_iff, mem_inter_iff]
  change _ ∨ (outsideSupport A z ∈ M₁ ∧ outsideSupport A z ∈ M₂) ↔ _
  tauto

end PolyhedralJoinDef

section PolyhedralJoinEmptyDef

variable {ι : Type w} {X : ι → Type u}

/-- The **empty-pair topological polyhedral join** `Z(M; X) = *^M (X, ∅)`, consisting of
points of `IndexedTopJoin X` whose support is a face of `M`. -/
def polyhedralJoinEmpty (M : PreAbstractSimplicialComplex ι) (X : ι → Type u) :
    Set (IndexedTopJoin X) :=
  {z : IndexedTopJoin X | z.support ∈ M}

@[simp, grind =] theorem mem_polyhedralJoinEmpty_iff {M : PreAbstractSimplicialComplex ι}
    {z : IndexedTopJoin X} : z ∈ polyhedralJoinEmpty M X ↔ z.support ∈ M := Iff.rfl

@[simp, grind =] theorem polyhedralJoin_empty_eq_polyhedralJoinEmpty
    [∀ i, TopologicalSpace (X i)] (M : PreAbstractSimplicialComplex ι) :
    polyhedralJoin M (fun _ ↦ (∅ : Set (X _))) = polyhedralJoinEmpty M X := by
  ext z
  simp only [mem_polyhedralJoin_iff, outsideSupport_empty, mem_polyhedralJoinEmpty_iff,
    or_iff_right_iff_imp]
  intro h0
  exact absurd h0 (Finset.ne_empty_iff_nonempty.2 z.support_nonempty)

@[simp, grind =] theorem polyhedralJoinEmpty_bot :
    polyhedralJoinEmpty (⊥ : PreAbstractSimplicialComplex ι) X = ∅ := by
  ext z
  simp only [mem_polyhedralJoinEmpty_iff, mem_empty_iff_false, iff_false]
  exact Set.notMem_empty z.support

@[simp, grind =] theorem polyhedralJoinEmpty_top [∀ i, TopologicalSpace (X i)] :
    polyhedralJoinEmpty (⊤ : PreAbstractSimplicialComplex ι) X = univ := by
  ext z
  simp only [mem_polyhedralJoinEmpty_iff, mem_univ, iff_true]
  exact z.support_nonempty

@[simp, grind =] theorem polyhedralJoinEmpty_simplex [∀ i, TopologicalSpace (X i)]
    (s : Finset ι) :
    polyhedralJoinEmpty (PreAbstractSimplicialComplex.simplex s) X =
      polyhedralFace (fun _ ↦ (∅ : Set (X _))) (s : Set ι) := by
  ext z
  rw [mem_polyhedralJoinEmpty_iff, PreAbstractSimplicialComplex.mem_simplex,
    mem_polyhedralFace_iff_outsideSupport_subset, outsideSupport_empty, Finset.coe_subset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨z.support_nonempty, h⟩⟩

theorem polyhedralJoinEmpty_mono {M₁ M₂ : PreAbstractSimplicialComplex ι} (hM : M₁ ≤ M₂) :
    polyhedralJoinEmpty M₁ X ⊆ polyhedralJoinEmpty M₂ X := fun _ hz ↦ hM hz

@[simp, grind =] theorem polyhedralJoinEmpty_sup (M₁ M₂ : PreAbstractSimplicialComplex ι) :
    polyhedralJoinEmpty (M₁ ⊔ M₂) X = polyhedralJoinEmpty M₁ X ∪ polyhedralJoinEmpty M₂ X := by
  ext z; rfl

@[simp, grind =] theorem polyhedralJoinEmpty_inf (M₁ M₂ : PreAbstractSimplicialComplex ι) :
    polyhedralJoinEmpty (M₁ ⊓ M₂) X = polyhedralJoinEmpty M₁ X ∩ polyhedralJoinEmpty M₂ X := by
  ext z; rfl

theorem congrHomeomorph_mem_polyhedralJoin_iff [∀ i, TopologicalSpace (X i)] {Y : ι → Type v}
    [∀ i, TopologicalSpace (Y i)] (e : ∀ i, X i ≃ₜ Y i)
    (M : PreAbstractSimplicialComplex ι) (B : ∀ i, Set (Y i)) (z : IndexedTopJoin X) :
    congrHomeomorph e z ∈ polyhedralJoin M B ↔ z ∈ polyhedralJoin M (fun i ↦ e i ⁻¹' B i) := by
  have hsupp : outsideSupport B (congrHomeomorph e z) =
      outsideSupport (fun i ↦ e i ⁻¹' B i) z := by
    ext i
    simp [mem_outsideSupport_iff, congrHomeomorph_apply]
  simp [mem_polyhedralJoin_iff, hsupp]

theorem congrHomeomorph_mem_polyhedralJoinEmpty_iff [∀ i, TopologicalSpace (X i)]
    {Y : ι → Type v} [∀ i, TopologicalSpace (Y i)] (e : ∀ i, X i ≃ₜ Y i)
    (M : PreAbstractSimplicialComplex ι) (z : IndexedTopJoin X) :
    congrHomeomorph e z ∈ polyhedralJoinEmpty M Y ↔ z ∈ polyhedralJoinEmpty M X := by
  have hsupp : (congrHomeomorph e z).support = z.support := by
    ext i; simp [mem_support_iff, congrHomeomorph_apply]
  simp [mem_polyhedralJoinEmpty_iff, hsupp]

end PolyhedralJoinEmptyDef

section Closedness

variable {ι : Type w} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]

/-- `polyhedralFace A σ` is closed whenever every `A i` is closed (no finiteness or `T2Space`
needed). -/
theorem isClosed_polyhedralFace {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i)) (σ : Set ι) :
    IsClosed (polyhedralFace A σ) := by
  classical
  rw [polyhedralFace_def]
  exact isClosed_subjoin fun i ↦ by by_cases hi : i ∈ σ <;> simp [hi, isClosed_univ, hA i]

/-- Over a finite index type, `polyhedralJoin M A` is closed whenever every `A i` is closed. -/
theorem isClosed_polyhedralJoin_of_finite [Finite ι] (M : PreAbstractSimplicialComplex ι)
    {A : ∀ i, Set (X i)} (hA : ∀ i, IsClosed (A i)) :
    IsClosed (polyhedralJoin M A) := by
  rw [polyhedralJoin_eq_iUnion]
  refine (isClosed_polyhedralFace hA ∅).union ?_
  have hfin : M.faces.Finite := Set.toFinite _
  exact hfin.isClosed_biUnion fun σ _ ↦ isClosed_polyhedralFace hA (σ : Set ι)

/-- Over a finite index type and Hausdorff factors, `polyhedralJoin M A` is closed whenever every
`A i` is compact. -/
theorem isClosed_polyhedralJoin_of_compact [Finite ι] [∀ i, T2Space (X i)]
    (M : PreAbstractSimplicialComplex ι) (A : ∀ i, Set (X i)) [∀ i, CompactSpace (A i)] :
    IsClosed (polyhedralJoin M A) :=
  isClosed_polyhedralJoin_of_finite M fun _ ↦
    (isCompact_iff_compactSpace.2 inferInstance).isClosed

/-- If `M.faces` is finite, `polyhedralJoinEmpty M X` is closed (no `[Finite ι]` or `T2Space`
needed). -/
theorem isClosed_polyhedralJoinEmpty_of_finite {M : PreAbstractSimplicialComplex ι}
    (hfin : M.faces.Finite) : IsClosed (polyhedralJoinEmpty M X) := by
  rw [← polyhedralJoin_empty_eq_polyhedralJoinEmpty, polyhedralJoin_eq_iUnion]
  refine (isClosed_polyhedralFace (fun _ ↦ isClosed_empty) ∅).union ?_
  exact hfin.isClosed_biUnion fun σ _ ↦ isClosed_polyhedralFace (fun _ ↦ isClosed_empty) _

/-- Over a finite index type, `polyhedralJoinEmpty M X` is closed in `IndexedTopJoin X`. -/
theorem isClosed_polyhedralJoinEmpty [Finite ι] (M : PreAbstractSimplicialComplex ι) :
    IsClosed (polyhedralJoinEmpty M X) :=
  isClosed_polyhedralJoinEmpty_of_finite (Set.toFinite _)

end Closedness

section JoinDecomp

variable {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u} [∀ k, TopologicalSpace (X k)]
  [Finite ι₁] [Finite ι₂] [∀ k, CompactSpace (X k)] [∀ k, T2Space (X k)]

private lemma topJoinSumHomeomorph_mem_polyhedralJoinEmpty_iff
    (M₁ : PreAbstractSimplicialComplex ι₁) (M₂ : PreAbstractSimplicialComplex ι₂)
    (w : TopJoin (IndexedTopJoin fun i ↦ X (.inl i)) (IndexedTopJoin fun j ↦ X (.inr j))) :
    topJoinSumHomeomorph w ∈ polyhedralJoinEmpty (M₁.join M₂) X ↔
      w ∈ TopJoin.subjoin (polyhedralJoinEmpty M₁ fun i ↦ X (.inl i))
        (polyhedralJoinEmpty M₂ fun j ↦ X (.inr j)) := by
  classical
  have hsub (s : Finset ι₁) (t : Finset ι₂)
      (z : TopJoin (IndexedTopJoin fun i ↦ X (.inl i)) (IndexedTopJoin fun j ↦ X (.inr j))) :
      (topJoinSumHomeomorph z).support ⊆ s.disjSum t ↔
        z ∈ TopJoin.subjoin {z₁ | z₁.support ⊆ s} {z₂ | z₂.support ⊆ t} := by
    have hL : (topJoinSumHomeomorph z).support ⊆ s.disjSum t ↔
        topJoinSumHomeomorph z ∈ subjoin (fun k ↦ if k ∈ s.disjSum t then univ else ∅) := by
      have hp : (topJoinSumHomeomorph z).support ⊆ s.disjSum t ↔
          topJoinSumHomeomorph z ∈
            polyhedralFace (fun _ ↦ (∅ : Set _)) (s.disjSum t : Set _) := by
        rw [mem_polyhedralFace_iff_outsideSupport_subset,
          show outsideSupport (fun _ ↦ (∅ : Set _)) (topJoinSumHomeomorph z) =
            (topJoinSumHomeomorph z).support from by ext k; simp, Finset.coe_subset]
      refine hp.trans (iff_of_eq (congrArg (topJoinSumHomeomorph z ∈ subjoin ·) ?_))
      funext k; by_cases hk : k ∈ s.disjSum t <;> simp [hk]
    have hfib {κ : Type w} {Y : κ → Type u} [∀ k, TopologicalSpace (Y k)] (u : Finset κ) :
        subjoin (fun k ↦ if k ∈ u then (univ : Set (Y k)) else ∅) = {z | z.support ⊆ u} := by
      ext z; simp only [mem_subjoin_iff, mem_ofPred_eq]
      exact ⟨fun h k hk ↦ by
          have := h k (mem_support_iff.1 hk); by_contra hku; simp [hku] at this,
        fun h k hk ↦ by simp [h (mem_support_iff.2 hk)]⟩
    rw [hL, topJoinSumHomeomorph_mem_subjoin_iff]; simp only [Finset.inl_mem_disjSum,
      Finset.inr_mem_disjSum, hfib]
  have hchar (u : Finset (ι₁ ⊕ ι₂)) (s₁ : Finset ι₁) (s₂ : Finset ι₂)
      (h : ∀ s t, u ⊆ s.disjSum t ↔ s₁ ⊆ s ∧ s₂ ⊆ t) : u.toLeft = s₁ ∧ u.toRight = s₂ := by
    have h1 := (h s₁ s₂).2 ⟨Subset.rfl, Subset.rfl⟩
    have h2 := (h u.toLeft u.toRight).1 fun k hk ↦ by
      rcases k with a | b <;> simp [Finset.mem_toLeft, Finset.mem_toRight, hk]
    exact ⟨Finset.Subset.antisymm
      (fun _ ha ↦ Finset.inl_mem_disjSum.1 (h1 (Finset.mem_toLeft.1 ha))) h2.1,
      Finset.Subset.antisymm
        (fun _ hb ↦ Finset.inr_mem_disjSum.1 (h1 (Finset.mem_toRight.1 hb))) h2.2⟩
  induction w using TopJoin.ind with
  | hinl z₁ =>
    obtain ⟨hL, hR⟩ := hchar _ z₁.support ∅ fun s _ ↦
      (hsub s _ (TopJoin.inl z₁)).trans (by simp [TopJoin.inl_mem_subjoin_iff])
    simp [PreAbstractSimplicialComplex.mem_join_iff, TopJoin.inl_mem_subjoin_iff, hL, hR,
      support_nonempty, Finset.ne_empty_iff_nonempty.2 z₁.support_nonempty]
  | hinr z₂ =>
    obtain ⟨hL, hR⟩ := hchar _ ∅ z₂.support fun _ t ↦
      (hsub _ t (TopJoin.inr z₂)).trans (by simp [TopJoin.inr_mem_subjoin_iff])
    simp [PreAbstractSimplicialComplex.mem_join_iff, TopJoin.inr_mem_subjoin_iff, hL, hR,
      support_nonempty, Finset.ne_empty_iff_nonempty.2 z₂.support_nonempty]
  | hseg s z₁ z₂ =>
    by_cases hs0 : s = 0
    · subst hs0
      obtain ⟨hL, hR⟩ := hchar _ z₁.support ∅ fun s _ ↦
        (hsub s _ (TopJoin.inl z₁)).trans (by simp [TopJoin.inl_mem_subjoin_iff])
      simp [TopJoin.inl_mem_subjoin_iff, PreAbstractSimplicialComplex.mem_join_iff, hL, hR,
        support_nonempty, Finset.ne_empty_iff_nonempty.2 z₁.support_nonempty]
    by_cases hs1 : s = 1
    · subst hs1
      obtain ⟨hL, hR⟩ := hchar _ ∅ z₂.support fun _ t ↦
        (hsub _ t (TopJoin.inr z₂)).trans (by simp [TopJoin.inr_mem_subjoin_iff])
      simp [TopJoin.inr_mem_subjoin_iff, PreAbstractSimplicialComplex.mem_join_iff, hL, hR,
        support_nonempty, Finset.ne_empty_iff_nonempty.2 z₂.support_nonempty]
    have hp : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Subtype.coe_ne_coe.2 hs0).symm
    have hq : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (Subtype.coe_ne_coe.2 hs1)
    obtain ⟨hL, hR⟩ := hchar _ z₁.support z₂.support fun s' t' ↦
      (hsub s' t' (TopJoin.seg s z₁ z₂)).trans
        (TopJoin.seg_mem_subjoin_iff_of_pos_of_lt_one hp hq)
    simp [PreAbstractSimplicialComplex.mem_join_iff,
      TopJoin.seg_mem_subjoin_iff_of_pos_of_lt_one hp hq, hL, hR, support_nonempty,
      Finset.ne_empty_iff_nonempty.2 z₁.support_nonempty,
      Finset.ne_empty_iff_nonempty.2 z₂.support_nonempty]

/-- Binary join decomposition at the image level for `polyhedralJoinEmpty`. -/
theorem topJoinSumHomeomorph_image_polyhedralJoinEmpty_join
    (M₁ : PreAbstractSimplicialComplex ι₁) (M₂ : PreAbstractSimplicialComplex ι₂) :
    topJoinSumHomeomorph ''
        TopJoin.subjoin (polyhedralJoinEmpty M₁ fun i ↦ X (.inl i))
          (polyhedralJoinEmpty M₂ fun j ↦ X (.inr j)) =
      polyhedralJoinEmpty (M₁.join M₂) X := by
  ext z
  rw [← (topJoinSumHomeomorph (X := X)).apply_symm_apply z,
    (topJoinSumHomeomorph (X := X)).injective.mem_set_image,
    topJoinSumHomeomorph_mem_polyhedralJoinEmpty_iff]

/-- Binary join decomposition homeomorphism for `polyhedralJoinEmpty`:
`Z(M₁; X_inl) * Z(M₂; X_inr) ≃ₜ Z(M₁ * M₂; X)`. -/
def polyhedralJoinEmptyJoinHomeomorph
    (M₁ : PreAbstractSimplicialComplex ι₁) (M₂ : PreAbstractSimplicialComplex ι₂) :
    TopJoin ↥(polyhedralJoinEmpty M₁ fun i ↦ X (.inl i))
        ↥(polyhedralJoinEmpty M₂ fun j ↦ X (.inr j)) ≃ₜ
      ↥(polyhedralJoinEmpty (M₁.join M₂) X) :=
  have _ : CompactSpace ↥(polyhedralJoinEmpty M₁ fun i ↦ X (.inl i)) :=
    isCompact_iff_compactSpace.mp (isClosed_polyhedralJoinEmpty M₁).isCompact
  have _ : CompactSpace ↥(polyhedralJoinEmpty M₂ fun j ↦ X (.inr j)) :=
    isCompact_iff_compactSpace.mp (isClosed_polyhedralJoinEmpty M₂).isCompact
  (TopJoin.subjoinHomeomorph
    (polyhedralJoinEmpty M₁ fun i ↦ X (.inl i))
    (polyhedralJoinEmpty M₂ fun j ↦ X (.inr j))).trans
    ((topJoinSumHomeomorph (X := X)).image _ |>.trans
      (Homeomorph.setCongr (topJoinSumHomeomorph_image_polyhedralJoinEmpty_join M₁ M₂)))

end JoinDecomp

section FiniteCW

variable {ι : Type w} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [Finite ι]
  [∀ i, T2Space (X i)] [hCW : ∀ i, CWComplex (univ : Set (X i))]
  [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]

/-- The finite CW subcomplex of `IndexedTopJoin X` corresponding to `polyhedralFace`. -/
noncomputable def polyhedralFaceSubcomplex (A : ∀ i, Subcomplex (univ : Set (X i)))
    (σ : Set ι) : Subcomplex (univ : Set (IndexedTopJoin X)) :=
  subjoinSubcomplex fun i ↦ @ite _ (i ∈ σ) (Classical.propDecidable _) ⊤ (A i)

@[simp, norm_cast, grind =] theorem coe_polyhedralFaceSubcomplex
    (A : ∀ i, Subcomplex (univ : Set (X i))) (σ : Set ι) :
    (polyhedralFaceSubcomplex A σ : Set (IndexedTopJoin X)) =
      polyhedralFace (fun i ↦ (A i : Set (X i))) σ := by
  rw [polyhedralFaceSubcomplex, coe_subjoinSubcomplex, polyhedralFace_def]
  congr 1; funext i; by_cases hi : i ∈ σ <;> simp [hi]

/-- The finite CW subcomplex of `IndexedTopJoin X` realizing `polyhedralJoin M A`. -/
noncomputable def polyhedralJoinSubcomplex (M : PreAbstractSimplicialComplex ι)
    (A : ∀ i, Subcomplex (univ : Set (X i))) : Subcomplex (univ : Set (IndexedTopJoin X)) :=
  polyhedralFaceSubcomplex A ∅ ⊔ ⨆ σ : M.faces, polyhedralFaceSubcomplex A (σ.val : Set ι)

@[simp, norm_cast, grind =] theorem coe_polyhedralJoinSubcomplex
    (M : PreAbstractSimplicialComplex ι) (A : ∀ i, Subcomplex (univ : Set (X i))) :
    (polyhedralJoinSubcomplex M A : Set (IndexedTopJoin X)) =
      polyhedralJoin M (fun i ↦ (A i : Set (X i))) := by
  rw [polyhedralJoinSubcomplex, RelCWComplex.Subcomplex.coe_sup, CWComplex.Subcomplex.coe_iSup,
    coe_polyhedralFaceSubcomplex, polyhedralJoin_eq_iUnion]
  congr 1
  ext z
  simp only [mem_iUnion, coe_polyhedralFaceSubcomplex, Subtype.exists, exists_prop]
  rfl

end FiniteCW

section FiniteCWEmpty

variable {ι : Type w} [Finite ι]

/-- The finite CW subcomplex of `IndexedTopJoin X` realizing `polyhedralJoinEmpty M X`. -/
noncomputable def polyhedralJoinEmptySubcomplex (M : PreAbstractSimplicialComplex ι)
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))]
    [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] :
    Subcomplex (univ : Set (IndexedTopJoin X)) :=
  polyhedralJoinSubcomplex M (fun _ ↦ ⊥)

section FiniteCWEmptyAPI

variable {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [hCW : ∀ i, CWComplex (univ : Set (X i))]
  [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]

@[simp, norm_cast, grind =] theorem coe_polyhedralJoinEmptySubcomplex
    (M : PreAbstractSimplicialComplex ι) :
    (polyhedralJoinEmptySubcomplex M X : Set (IndexedTopJoin X)) = polyhedralJoinEmpty M X := by
  rw [polyhedralJoinEmptySubcomplex, coe_polyhedralJoinSubcomplex,
    ← polyhedralJoin_empty_eq_polyhedralJoinEmpty]
  simp

@[simp, grind =] theorem polyhedralJoinEmptySubcomplex_bot :
    polyhedralJoinEmptySubcomplex (⊥ : PreAbstractSimplicialComplex ι) X = ⊥ :=
  SetLike.coe_injective (by simp)

@[simp, grind =] theorem polyhedralJoinEmptySubcomplex_sup
    (M₁ M₂ : PreAbstractSimplicialComplex ι) :
    polyhedralJoinEmptySubcomplex (M₁ ⊔ M₂) X =
      polyhedralJoinEmptySubcomplex M₁ X ⊔ polyhedralJoinEmptySubcomplex M₂ X :=
  SetLike.coe_injective (by simp [RelCWComplex.Subcomplex.coe_sup])

@[simp, grind =] theorem polyhedralJoinEmptySubcomplex_inf
    (M₁ M₂ : PreAbstractSimplicialComplex ι) :
    polyhedralJoinEmptySubcomplex (M₁ ⊓ M₂) X =
      polyhedralJoinEmptySubcomplex M₁ X ⊓ polyhedralJoinEmptySubcomplex M₂ X :=
  SetLike.coe_injective (by simp [RelCWComplex.Subcomplex.coe_inf])

end FiniteCWEmptyAPI

end FiniteCWEmpty

/-- Binary join decomposition homeomorphism for CW subcomplexes
`polyhedralJoinEmptySubcomplex`. -/
def polyhedralJoinEmptySubcomplexJoinHomeomorph {ι₁ ι₂ : Type w} {X : ι₁ ⊕ ι₂ → Type u}
    [∀ k, TopologicalSpace (X k)] [Finite ι₁] [Finite ι₂] [∀ k, T2Space (X k)]
    [hCW : ∀ k, CWComplex (univ : Set (X k))]
    [hFin : ∀ k, RelCWComplex.Finite (univ : Set (X k))]
    (M₁ : PreAbstractSimplicialComplex ι₁) (M₂ : PreAbstractSimplicialComplex ι₂) :
    TopJoin ↥(polyhedralJoinEmptySubcomplex M₁ fun i ↦ X (.inl i))
        ↥(polyhedralJoinEmptySubcomplex M₂ fun j ↦ X (.inr j)) ≃ₜ
      ↥(polyhedralJoinEmptySubcomplex (M₁.join M₂) X) :=
  have _ : ∀ k, CompactSpace (X k) := fun k ↦
    isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set (X k))))
  (TopJoin.congrHomeomorph
      (Homeomorph.setCongr (coe_polyhedralJoinEmptySubcomplex M₁))
      (Homeomorph.setCongr (coe_polyhedralJoinEmptySubcomplex M₂))).trans
    ((polyhedralJoinEmptyJoinHomeomorph M₁ M₂).trans
      (Homeomorph.setCongr (coe_polyhedralJoinEmptySubcomplex (M₁.join M₂)).symm))

end IndexedTopJoin

/-! ### 3. Simplicial Polyhedral Joins and Geometric Realization -/

namespace PreAbstractSimplicialComplex

section SimplicialPolyhedralJoin

/-- Fiber projection of `σ : Finset (Σ i : ι, V i)` over `i : ι`. -/
def sigmaFiber {ι : Type*} {V : ι → Type*} (σ : Finset (Σ i : ι, V i))
    (i : ι) : Finset (V i) :=
  σ.preimage (Sigma.mk i) (fun _ _ _ _ h ↦ by cases h; rfl)

@[simp, grind =] theorem mem_sigmaFiber_iff {ι : Type*} {V : ι → Type*}
    {σ : Finset (Σ i : ι, V i)} {i : ι} {v : V i} :
    v ∈ sigmaFiber σ i ↔ (⟨i, v⟩ : Σ j, V j) ∈ σ :=
  Finset.mem_preimage

theorem sigmaFiber_mono {ι : Type*} {V : ι → Type*}
    {τ σ : Finset (Σ i : ι, V i)} (h : τ ⊆ σ) (i : ι) :
    sigmaFiber τ i ⊆ sigmaFiber σ i := fun _ hv ↦
  mem_sigmaFiber_iff.2 (h (mem_sigmaFiber_iff.1 hv))

theorem sigmaFiber_nonempty_iff {ι : Type*} {V : ι → Type*}
    {σ : Finset (Σ i : ι, V i)} {i : ι} :
    (sigmaFiber σ i).Nonempty ↔ ∃ v : V i, (⟨i, v⟩ : Σ j, V j) ∈ σ := by
  simp only [Finset.Nonempty, mem_sigmaFiber_iff]

private def outsideSimplicialSupport {ι : Type*} {V : ι → Type*}
    (L : ∀ i, PreAbstractSimplicialComplex (V i)) (σ : Finset (Σ i : ι, V i)) : Finset ι := by
  classical
  exact (σ.image Sigma.fst).filter fun i ↦ sigmaFiber σ i ∉ L i

private lemma mem_outsideSimplicialSupport_iff {ι : Type*} {V : ι → Type*}
    {L : ∀ i, PreAbstractSimplicialComplex (V i)} {σ : Finset (Σ i : ι, V i)} {i : ι} :
    i ∈ outsideSimplicialSupport L σ ↔ (sigmaFiber σ i).Nonempty ∧ sigmaFiber σ i ∉ L i := by
  classical
  simp only [outsideSimplicialSupport, Finset.mem_filter, Finset.mem_image, Sigma.exists]
  refine ⟨fun ⟨⟨j, v, hj, hjv⟩, hn⟩ ↦ ?_, fun ⟨⟨v, hv⟩, hn⟩ ↦ ⟨⟨i, v, mem_sigmaFiber_iff.1 hv,
    rfl⟩, hn⟩⟩
  subst hjv
  exact ⟨⟨v, mem_sigmaFiber_iff.2 hj⟩, hn⟩

/-- The **simplicial polyhedral join** `M^(K, L)` on vertex type `Σ i : ι, V i`, whose faces are
nonempty finite subsets `σ` such that every nonempty fiber `σ_i` lies in `K i` and the set
`{i | σ_i ≠ ∅ ∧ σ_i ∉ L i}` is either `∅` or a face of `M`. -/
def polyhedralJoin {ι : Type*} {V : ι → Type*} (M : PreAbstractSimplicialComplex ι)
    (K L : ∀ i, PreAbstractSimplicialComplex (V i)) (_ : ∀ i, L i ≤ K i) :
    PreAbstractSimplicialComplex (Σ i, V i) where
  faces :=
    {σ | σ.Nonempty ∧ (∀ i, (sigmaFiber σ i).Nonempty → sigmaFiber σ i ∈ K i) ∧
      let S := outsideSimplicialSupport L σ; S = ∅ ∨ S ∈ M}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, hK, hM⟩
    refine ⟨hσ, fun {τ} hτσ hτ ↦ ⟨hτ, fun i hi ↦ ?_, ?_⟩⟩
    · have hiσ : (sigmaFiber σ i).Nonempty := hi.mono (sigmaFiber_mono hτσ i)
      exact ((K i).isRelLowerSet_faces (hK i hiσ)).2 (sigmaFiber_mono hτσ i) hi
    · have hsub : outsideSimplicialSupport L τ ⊆ outsideSimplicialSupport L σ := fun i hi ↦ by
        obtain ⟨hne, hnL⟩ := mem_outsideSimplicialSupport_iff.1 hi
        have hneσ : (sigmaFiber σ i).Nonempty := hne.mono (sigmaFiber_mono hτσ i)
        refine mem_outsideSimplicialSupport_iff.2 ⟨hneσ, fun hL ↦ hnL ?_⟩
        exact ((L i).isRelLowerSet_faces hL).2 (sigmaFiber_mono hτσ i) hne
      rcases hM with h0 | hmem
      · exact Or.inl (Finset.subset_empty.1 (hsub.trans (Finset.subset_empty.2 h0)))
      · by_cases he : outsideSimplicialSupport L τ = ∅
        · exact Or.inl he
        · exact Or.inr ((M.isRelLowerSet_faces hmem).2 hsub (Finset.ne_empty_iff_nonempty.1 he))

/-- Explicit characterization of faces in `PreAbstractSimplicialComplex.polyhedralJoin`. -/
theorem mem_polyhedralJoin_iff {ι : Type*} {V : ι → Type*} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {K L : ∀ i, PreAbstractSimplicialComplex (V i)}
    {hLK : ∀ i, L i ≤ K i} {σ : Finset (Σ i, V i)} :
    σ ∈ M.polyhedralJoin K L hLK ↔
      σ.Nonempty ∧ (∀ i, (sigmaFiber σ i).Nonempty → sigmaFiber σ i ∈ K i) ∧
        let _ (i : ι) : Decidable (sigmaFiber σ i ∉ L i) := Classical.propDecidable _
        let S := (σ.image Sigma.fst).filter fun i ↦ sigmaFiber σ i ∉ L i
        S = ∅ ∨ S ∈ M := by
  have hs : outsideSimplicialSupport L σ =
      let _ (i : ι) : Decidable (sigmaFiber σ i ∉ L i) := Classical.propDecidable _
      (σ.image Sigma.fst).filter fun i ↦ sigmaFiber σ i ∉ L i := by
    ext i
    dsimp only
    rw [mem_outsideSimplicialSupport_iff,
      @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _),
      Finset.mem_image, Sigma.exists]
    refine ⟨fun ⟨⟨v, hv⟩, hn⟩ ↦ ⟨⟨i, v, mem_sigmaFiber_iff.1 hv, rfl⟩, hn⟩,
      fun ⟨⟨j, v, hj, hjv⟩, hn⟩ ↦ ?_⟩
    subst hjv; exact ⟨⟨v, mem_sigmaFiber_iff.2 hj⟩, hn⟩
  change (σ.Nonempty ∧ (∀ i, (sigmaFiber σ i).Nonempty → sigmaFiber σ i ∈ K i) ∧
    (outsideSimplicialSupport L σ = ∅ ∨ outsideSimplicialSupport L σ ∈ M)) ↔ _
  rw [hs]

/-- Existential witness characterization of faces in
`PreAbstractSimplicialComplex.polyhedralJoin`. -/
theorem mem_polyhedralJoin_iff_exists {ι : Type*} {V : ι → Type*} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} {K L : ∀ i, PreAbstractSimplicialComplex (V i)}
    {hLK : ∀ i, L i ≤ K i} {σ : Finset (Σ i, V i)} :
    σ ∈ M.polyhedralJoin K L hLK ↔
      σ.Nonempty ∧ ∃ S : Finset ι, (S = ∅ ∨ S ∈ M) ∧
        ∀ i, (sigmaFiber σ i).Nonempty →
          sigmaFiber σ i ∈ if i ∈ S then K i else L i := by
  classical
  change (σ.Nonempty ∧ (∀ i, (sigmaFiber σ i).Nonempty → sigmaFiber σ i ∈ K i) ∧
    (outsideSimplicialSupport L σ = ∅ ∨ outsideSimplicialSupport L σ ∈ M)) ↔ _
  refine ⟨fun ⟨hσ, hK, hS⟩ ↦ ⟨hσ, outsideSimplicialSupport L σ, hS, fun i hi ↦ ?_⟩,
    fun ⟨hσ, S, hS, hfib⟩ ↦ ⟨hσ, fun i hi ↦ ?_, ?_⟩⟩
  · by_cases hiS : i ∈ outsideSimplicialSupport L σ
    · simp [hiS, hK i hi]
    · simp only [hiS, ↓reduceIte]
      by_contra hn
      exact hiS (mem_outsideSimplicialSupport_iff.2 ⟨hi, hn⟩)
  · have h := hfib i hi
    by_cases hiS : i ∈ S
    · simpa [hiS] using h
    · rw [ite_eq_right_iff.mpr (fun hi' ↦ (hiS hi').elim)] at h
      exact hLK i h
  · have hsub : outsideSimplicialSupport L σ ⊆ S := fun i hi ↦ by
      obtain ⟨hne, hnL⟩ := mem_outsideSimplicialSupport_iff.1 hi
      have h := hfib i hne
      by_contra hiS
      rw [ite_eq_right_iff.mpr (fun hi' ↦ (hiS hi').elim)] at h
      exact hnL h
    rcases hS with rfl | hSM
    · exact Or.inl (Finset.subset_empty.1 hsub)
    · by_cases he : outsideSimplicialSupport L σ = ∅
      · exact Or.inl he
      · exact Or.inr ((M.isRelLowerSet_faces hSM).2 hsub (Finset.ne_empty_iff_nonempty.1 he))

end SimplicialPolyhedralJoin

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex (sigmaFiber mem_sigmaFiber_iff mem_polyhedralJoin_iff_exists)
open IndexedTopJoin

section SimplicialDef

/-- The **simplicial polyhedral join** `M^(K, L)` of abstract simplicial complexes `M`, `K_i`
and subcomplexes `L_i ≤ K_i`. -/
def polyhedralJoin {ι : Type*} {V : ι → Type*} (M : AbstractSimplicialComplex ι)
    (K : ∀ i, AbstractSimplicialComplex (V i)) (L : ∀ i, PreAbstractSimplicialComplex (V i))
    (hLK : ∀ i, L i ≤ (K i).toPreAbstractSimplicialComplex) :
    AbstractSimplicialComplex (Σ i, V i) where
  toPreAbstractSimplicialComplex :=
    M.toPreAbstractSimplicialComplex.polyhedralJoin
      (fun i ↦ (K i).toPreAbstractSimplicialComplex) L hLK
  singleton_mem := by
    classical
    rintro ⟨i, v⟩
    change ({⟨i, v⟩} : Finset (Σ j, V j)) ∈ M.toPreAbstractSimplicialComplex.polyhedralJoin
      (fun j ↦ (K j).toPreAbstractSimplicialComplex) L hLK
    rw [mem_polyhedralJoin_iff_exists]
    refine ⟨Finset.singleton_nonempty _, {i}, Or.inr (M.singleton_mem i), fun j hj ↦ ?_⟩
    obtain ⟨w, hw⟩ := hj
    rw [mem_sigmaFiber_iff, Finset.mem_singleton] at hw
    obtain rfl : j = i := congrArg Sigma.fst hw
    have hwv : w = v := eq_of_heq (Sigma.ext_iff.1 hw).2
    subst hwv
    have hfib : sigmaFiber ({⟨j, w⟩} : Finset (Σ k, V k)) j = {w} := by
      ext u; simp [mem_sigmaFiber_iff]
    rw [hfib, ite_eq_left_iff.mpr (fun hn ↦ (hn (Finset.mem_singleton_self j)).elim)]
    exact (K j).singleton_mem w

@[simp, grind =] theorem toPreAbstractSimplicialComplex_polyhedralJoin {ι : Type*}
    {V : ι → Type*} (M : AbstractSimplicialComplex ι)
    (K : ∀ i, AbstractSimplicialComplex (V i)) (L : ∀ i, PreAbstractSimplicialComplex (V i))
    (hLK : ∀ i, L i ≤ (K i).toPreAbstractSimplicialComplex) :
    (M.polyhedralJoin K L hLK).toPreAbstractSimplicialComplex =
      M.toPreAbstractSimplicialComplex.polyhedralJoin
        (fun i ↦ (K i).toPreAbstractSimplicialComplex) L hLK := by rfl

@[simp, grind =] theorem mem_polyhedralJoin_iff {ι : Type*} {V : ι → Type*}
    {M : AbstractSimplicialComplex ι} {K : ∀ i, AbstractSimplicialComplex (V i)}
    {L : ∀ i, PreAbstractSimplicialComplex (V i)}
    {hLK : ∀ i, L i ≤ (K i).toPreAbstractSimplicialComplex} {σ : Finset (Σ i, V i)} :
    σ ∈ M.polyhedralJoin K L hLK ↔
      σ ∈ M.toPreAbstractSimplicialComplex.polyhedralJoin
        (fun i ↦ (K i).toPreAbstractSimplicialComplex) L hLK := Iff.rfl

end SimplicialDef

section BarycentricRealization

private def simplexOfRealization {ι : Type w} [Fintype ι] (K : AbstractSimplicialComplex ι)
    (x : Realization K) : StdSimplex ℝ (Finset.univ : Finset ι) where
  weights := Finsupp.equivFunOnFinite.symm fun i : (Finset.univ : Finset ι) ↦ x.val i.val
  nonneg _ := by
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Realization.nonneg K x _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.univ_eq_attach,
      Finset.sum_attach (Finset.univ : Finset ι) (fun i ↦ x.val i)]
    rw [← Finsupp.sum_fintype x.val (fun _ r ↦ r) (fun _ ↦ rfl)]
    exact Realization.sum_eq_one K x

private lemma realizationToJoin_continuous {ι : Type w} [Fintype ι] [Nonempty ι]
    (K : AbstractSimplicialComplex ι) :
    Continuous (fun x : Realization K ↦
      (IndexedTopJoin.mk ⟨Finset.univ, Finset.univ_nonempty⟩ (simplexOfRealization K x)
        (fun _ ↦ PUnit.unit) : IndexedTopJoin (fun _ : ι ↦ PUnit.{u + 1}))) := by
  refine (continuous_mk (X := fun _ : ι ↦ PUnit.{u + 1})
    ⟨Finset.univ, Finset.univ_nonempty⟩).comp (Continuous.prodMk ?_ continuous_const)
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Finset.univ : Finset ι)).continuous_iff]
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x : Realization K ↦
    (simplexOfRealization K x).weights i
  simp only [simplexOfRealization, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact (continuous_apply i.val).comp (continuous_realization_coe K)

private def realizationToJoinFun {ι : Type w} [Fintype ι] [Nonempty ι]
    (K : AbstractSimplicialComplex ι) (x : Realization K) :
    IndexedTopJoin (fun _ : ι ↦ PUnit.{u + 1}) :=
  IndexedTopJoin.mk ⟨Finset.univ, Finset.univ_nonempty⟩ (simplexOfRealization K x)
    (fun _ ↦ PUnit.unit)

private lemma weight_realizationToJoinFun {ι : Type w} [Fintype ι] [Nonempty ι]
    (K : AbstractSimplicialComplex ι) (x : Realization K) (i : ι) :
    (weight i (realizationToJoinFun K x :
      IndexedTopJoin (fun _ : ι ↦ PUnit.{u + 1})) : ℝ) = x.val i := by
  dsimp only [realizationToJoinFun]
  rw [weight_mk_of_mem (Finset.mem_univ i)]
  simp [simplexOfRealization]

private def realizationHomeoNonempty {ι : Type w} [Fintype ι] [Nonempty ι]
    (K : AbstractSimplicialComplex ι) :
    Realization K ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoinEmpty K.toPreAbstractSimplicialComplex
        (fun _ : ι ↦ PUnit.{u + 1})) := by
  let f : Realization K → IndexedTopJoin (fun _ : ι ↦ PUnit.{u + 1}) :=
    realizationToJoinFun K
  have hwf (x : Realization K) (i : ι) : (weight i (f x) : ℝ) = x.val i :=
    weight_realizationToJoinFun K x i
  have hsupp (x : Realization K) : (f x).support = x.val.support := by
    ext i
    rw [mem_support_iff, ne_eq, Subtype.ext_iff]
    change (weight i (f x) : ℝ) ≠ 0 ↔ i ∈ x.val.support
    rw [hwf, Finsupp.mem_support_iff]
  have hfmem (x : Realization K) :
      f x ∈ polyhedralJoinEmpty K.toPreAbstractSimplicialComplex (fun _ : ι ↦ PUnit.{u + 1}) := by
    rw [mem_polyhedralJoinEmpty_iff, hsupp]; exact support_mem K x
  let g : Realization K →
      ↥(polyhedralJoinEmpty K.toPreAbstractSimplicialComplex (fun _ : ι ↦ PUnit.{u + 1})) :=
    fun x ↦ ⟨f x, hfmem x⟩
  have hgcont : Continuous g := (realizationToJoin_continuous K).subtype_mk hfmem
  have hginj : Function.Injective g := fun x y hxy ↦ by
    apply injective_realization_coe K
    ext i
    have hw : weight i (f x) = weight i (f y) :=
      congrArg (fun p : ↥(polyhedralJoinEmpty _ _) ↦ weight i p.val) hxy
    simpa [hwf] using congrArg Subtype.val hw
  have hgsurj : Function.Surjective g := fun z ↦ by
    let w : ι → ℝ := fun i ↦ (weight i z.val : ℝ)
    have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (weight i z.val).property.1
    have hwsum : ∑ i, w i = 1 := sum_weight z.val
    have hwsupp : (Finsupp.equivFunOnFinite.symm w).support ∈ K := by
      have heq : (Finsupp.equivFunOnFinite.symm w).support = z.val.support := by
        ext i
        rw [Finsupp.mem_support_iff, mem_support_iff, ne_eq, ne_eq, Subtype.ext_iff]
        rfl
      rw [heq]; exact z.property
    obtain ⟨x, hx⟩ := (mem_range_realization_coe_iff (K := K)).2 ⟨hw0, hwsum, hwsupp⟩
    refine ⟨x, Subtype.ext (IndexedTopJoin.ext (fun i ↦ Subtype.ext ?_)
      (fun _ _ _ ↦ Subsingleton.elim _ _))⟩
    rw [hwf]; exact congrFun hx i
  exact hgcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgsurj⟩)

/-- Canonical homeomorphism `|K| ≃ₜ Z(K; PUnit)` identifying the geometric realization of a
finite abstract simplicial complex with its empty-pair polyhedral join over `PUnit`. -/
def realizationHomeomorphPolyhedralJoinEmpty {ι : Type w} [Finite ι]
    (K : AbstractSimplicialComplex ι) :
    Realization K ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoinEmpty K.toPreAbstractSimplicialComplex
        (fun _ : ι ↦ PUnit.{u + 1})) :=
  let _ := Classical.propDecidable
  let _ := Fintype.ofFinite ι
  if hι : Nonempty ι then
    let _ := hι
    realizationHomeoNonempty K
  else
    let _ : IsEmpty ι := not_nonempty_iff.1 hι
    let _ : IsEmpty (Realization K) := ⟨fun x ↦ by
      have hs := Realization.sum_eq_one K x
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
      simp at hs⟩
    let _ : IsEmpty ↥(polyhedralJoinEmpty K.toPreAbstractSimplicialComplex
        (fun _ : ι ↦ PUnit.{u + 1})) := ⟨fun z ↦ isEmptyElim z.val⟩
    { toEquiv := Equiv.equivOfIsEmpty _ _
      continuous_toFun := continuous_iff_isClosed.2 fun _ _ ↦ by
        rw [Set.eq_empty_of_isEmpty (_ ⁻¹' _)]; exact isClosed_empty
      continuous_invFun := continuous_iff_isClosed.2 fun _ _ ↦ by
        rw [Set.eq_empty_of_isEmpty (_ ⁻¹' _)]; exact isClosed_empty }

@[simp, grind =] theorem weight_realizationHomeomorphPolyhedralJoinEmpty {ι : Type w} [Finite ι]
    (K : AbstractSimplicialComplex ι) (x : Realization K) (i : ι) :
    (weight i (realizationHomeomorphPolyhedralJoinEmpty K x :
      IndexedTopJoin (fun _ : ι ↦ PUnit.{u + 1})) : ℝ) = x.val i := by
  let _ := Classical.propDecidable
  let _ := Fintype.ofFinite ι
  dsimp only [realizationHomeomorphPolyhedralJoinEmpty]
  split_ifs with hι
  · exact weight_realizationToJoinFun K x i
  · exact absurd ⟨i⟩ hι

@[simp, grind =] theorem support_realizationHomeomorphPolyhedralJoinEmpty {ι : Type w}
    [Finite ι] (K : AbstractSimplicialComplex ι) (x : Realization K) :
    (realizationHomeomorphPolyhedralJoinEmpty K x :
      IndexedTopJoin (fun _ : ι ↦ PUnit.{u + 1})).support = x.val.support := by
  ext i
  rw [mem_support_iff, ne_eq, Subtype.ext_iff]
  change (weight i _ : ℝ) ≠ 0 ↔ i ∈ x.val.support
  rw [weight_realizationHomeomorphPolyhedralJoinEmpty, Finsupp.mem_support_iff]

end BarycentricRealization

section RealizationTheorems

/-- For finite `ι`, finite `V i`, and compact Hausdorff `X`, the empty-pair polyhedral join
of `M.polyhedralJoin K L hLK` is homeomorphic to the topological polyhedral join of `M` applied to
the pairs `(Z(K_i; X_i), Z(L_i; X_i))`. -/
def polyhedralJoinEmptyPolyhedralJoinHomeomorph {ι : Type w} {V : ι → Type w'}
    {X : (Σ i, V i) → Type u} [Finite ι] [∀ i, Finite (V i)] [∀ p, TopologicalSpace (X p)]
    [∀ p, CompactSpace (X p)] [∀ p, T2Space (X p)] (M : PreAbstractSimplicialComplex ι)
    (K L : ∀ i, PreAbstractSimplicialComplex (V i)) (hLK : ∀ i, L i ≤ K i) :
    ↥(polyhedralJoinEmpty (M.polyhedralJoin K L hLK) X) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoin M (fun i ↦
        {y : ↥(polyhedralJoinEmpty (K i) fun v ↦ X ⟨i, v⟩) |
          (y : IndexedTopJoin fun v ↦ X ⟨i, v⟩) ∈
            polyhedralJoinEmpty (L i) fun v ↦ X ⟨i, v⟩})) := by
  classical
  have _ : DecidableEq ι := Classical.decEq ι
  let B : ∀ i : ι, Set (IndexedTopJoin fun v : V i ↦ X ⟨i, v⟩) :=
    fun i ↦ polyhedralJoinEmpty (K i) fun v ↦ X ⟨i, v⟩
  let A_L : ∀ i : ι, Set ↥(B i) :=
    fun i ↦ {y : ↥(B i) | (y : IndexedTopJoin fun v ↦ X ⟨i, v⟩) ∈
      polyhedralJoinEmpty (L i) fun v ↦ X ⟨i, v⟩}
  have _ : ∀ i, CompactSpace ↥(B i) := fun i ↦
    isCompact_iff_compactSpace.mp (isClosed_polyhedralJoinEmpty (K i)).isCompact
  let e₁ := sigmaHomeomorph (V := V) (X := X)
  let e₂ := subjoinHomeomorph B
  have he2w (w : IndexedTopJoin fun i ↦ ↥(B i)) (i : ι) : weight i (e₂ w).val = weight i w := by
    simp [e₂]
  have he2c (w : IndexedTopJoin fun i ↦ ↥(B i)) (i : ι) (h1 : weight i (e₂ w).val ≠ 0) :
      coord (e₂ w).val i h1 =
        (coord w i (by simpa [he2w] using h1)).val :=
    Option.some.inj <| by
      conv_lhs =>
        rw [← coordOption_eq_some_coord h1, coe_subjoinHomeomorph_apply, coordOption_map]
      rw [coordOption_eq_some_coord (by simpa [he2w] using h1)]
      rfl
  have hfib (w : IndexedTopJoin fun i ↦ ↥(B i)) (i : ι) (v : V i) :
      v ∈ sigmaFiber (e₁ (e₂ w).val).support i ↔
        ∃ h : weight i w ≠ 0, v ∈ (coord w i h).val.support := by
    rw [mem_sigmaFiber_iff, mem_support_sigmaHomeomorph_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · refine ⟨by simpa [he2w] using h1, ?_⟩; rwa [he2c] at h2
    · have h1' : weight i (e₂ w).val ≠ 0 := by simpa [he2w] using h1
      refine ⟨h1', ?_⟩; rw [he2c w i h1']; exact h2
  have hmem (w : IndexedTopJoin fun i ↦ ↥(B i)) :
      e₁ (e₂ w).val ∈ polyhedralJoinEmpty (M.polyhedralJoin K L hLK) X ↔
        w ∈ IndexedTopJoin.polyhedralJoin M A_L := by
    rw [mem_polyhedralJoinEmpty_iff, mem_polyhedralJoin_iff_exists,
      IndexedTopJoin.mem_polyhedralJoin_iff]
    refine ⟨fun ⟨_, S, hS, hfibS⟩ ↦ ?_, fun hM ↦ ?_⟩
    · have hsub : outsideSupport A_L w ⊆ S := fun i hi ↦ by
        obtain ⟨hw, hnA⟩ := mem_outsideSupport_iff.1 hi
        have hne : (sigmaFiber (e₁ (e₂ w).val).support i).Nonempty := by
          obtain ⟨v, hv⟩ := (coord w i hw).val.support_nonempty
          exact ⟨v, (hfib w i v).2 ⟨hw, hv⟩⟩
        have hKL := hfibS i hne
        by_contra hiS
        rw [ite_eq_right_iff.mpr (fun hi' ↦ (hiS hi').elim)] at hKL
        apply hnA
        change (coord w i hw).val.support ∈ L i
        convert hKL using 1
        ext v; exact ((hfib w i v).trans ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hw, hv⟩⟩).symm
      rcases hS with rfl | hSM
      · exact Or.inl (Finset.subset_empty.1 hsub)
      · by_cases he : outsideSupport A_L w = ∅
        · exact Or.inl he
        · exact Or.inr ((M.isRelLowerSet_faces hSM).2 hsub (Finset.ne_empty_iff_nonempty.1 he))
    · refine ⟨IndexedTopJoin.support_nonempty _, outsideSupport A_L w, hM, fun i hi ↦ ?_⟩
      obtain ⟨v, hv⟩ := hi
      obtain ⟨hw, _⟩ := (hfib w i v).1 hv
      have hEq : sigmaFiber (e₁ (e₂ w).val).support i = (coord w i hw).val.support := by
        ext u; exact (hfib w i u).trans ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hw, hu⟩⟩
      rw [hEq]
      by_cases hiS : i ∈ outsideSupport A_L w
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hiS).elim)]; exact (coord w i hw).property
      · rw [ite_eq_right_iff.mpr (fun hi' ↦ (hiS hi').elim)]
        by_contra hnL
        exact hiS (mem_outsideSupport_iff.2 ⟨hw, hnL⟩)
  have hsubB : ∀ u : ↥(polyhedralJoinEmpty (M.polyhedralJoin K L hLK) X),
      e₁.symm u.val ∈ subjoin B := fun u ↦ by
    rw [mem_subjoin_iff]
    intro i hi
    obtain ⟨S, _, hfibS⟩ := (mem_polyhedralJoin_iff_exists (hLK := hLK).1 u.property).2
    have heq1 : e₁ (e₁.symm u.val) = u.val := e₁.apply_symm_apply u.val
    have hsf : (coord (e₁.symm u.val) i hi).support = sigmaFiber u.val.support i := by
      ext v
      rw [mem_sigmaFiber_iff]
      conv_rhs => rw [← heq1, mem_support_sigmaHomeomorph_iff]
      exact ⟨fun hv ↦ ⟨hi, hv⟩, fun ⟨_, hv⟩ ↦ hv⟩
    have hne : (sigmaFiber u.val.support i).Nonempty := by
      rw [← hsf]; exact IndexedTopJoin.support_nonempty _
    have hKL := hfibS i hne
    rw [← hsf] at hKL
    change (coord (e₁.symm u.val) i hi).support ∈ K i
    by_cases hiS : i ∈ S
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hiS).elim)] at hKL; exact hKL
    · rw [ite_eq_right_iff.mpr (fun hi' ↦ (hiS hi').elim)] at hKL; exact hLK i hKL
  refine {
    toFun := fun u ↦
      ⟨e₂.symm ⟨e₁.symm u.val, hsubB u⟩,
        (hmem _).1 (by
          have h1 : (e₂ (e₂.symm ⟨e₁.symm u.val, hsubB u⟩)).val = e₁.symm u.val :=
            congrArg Subtype.val (e₂.apply_symm_apply ⟨e₁.symm u.val, hsubB u⟩)
          rw [h1, e₁.apply_symm_apply]; exact u.property)⟩
    invFun := fun w ↦ ⟨e₁ (e₂ w.val).val, (hmem w.val).2 w.property⟩
    left_inv := fun u ↦ Subtype.ext <| by
      dsimp only
      have h1 : (e₂ (e₂.symm ⟨e₁.symm u.val, hsubB u⟩)).val = e₁.symm u.val :=
        congrArg Subtype.val (e₂.apply_symm_apply ⟨e₁.symm u.val, hsubB u⟩)
      rw [h1, e₁.apply_symm_apply]
    right_inv := fun w ↦ Subtype.ext <| e₂.injective <| Subtype.ext <| by
      simp [e₁.symm_apply_apply]
    continuous_toFun :=
      (e₂.symm.continuous.comp ((e₁.symm.continuous.comp continuous_subtypeVal).subtype_mk
        hsubB)).subtype_mk _
    continuous_invFun :=
      (e₁.continuous.comp (continuous_subtypeVal.comp (e₂.continuous.comp
        continuous_subtypeVal))).subtype_mk _ }

/-- For finite `ι`, finite `V i`, abstract simplicial complexes `M`, `K_i`, and subcomplexes
`L_i ≤ K_i`, the geometric realization `|M^(K, L)|` is homeomorphic to the topological polyhedral
join `Z(M; (|K|, |L|))`. -/
def realizationHomeomorphPolyhedralJoin {ι : Type w} {V : ι → Type w'} [Finite ι]
    [∀ i, Finite (V i)] (M : AbstractSimplicialComplex ι)
    (K : ∀ i, AbstractSimplicialComplex (V i)) (L : ∀ i, PreAbstractSimplicialComplex (V i))
    (hLK : ∀ i, L i ≤ (K i).toPreAbstractSimplicialComplex) :
    Realization (M.polyhedralJoin K L hLK) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoin M.toPreAbstractSimplicialComplex
        (fun i ↦ {x : Realization (K i) | x.val.support ∈ L i})) := by
  let h1 : Realization (M.polyhedralJoin K L hLK) ≃ₜ
      ↥(polyhedralJoinEmpty (M.polyhedralJoin K L hLK).toPreAbstractSimplicialComplex
        (fun _ : Σ i, V i ↦ PUnit.{1})) :=
    realizationHomeomorphPolyhedralJoinEmpty (M.polyhedralJoin K L hLK)
  let h2 := polyhedralJoinEmptyPolyhedralJoinHomeomorph (X := fun _ : Σ i, V i ↦ PUnit.{1})
    M.toPreAbstractSimplicialComplex (fun i ↦ (K i).toPreAbstractSimplicialComplex) L hLK
  let e : ∀ i, ↥(polyhedralJoinEmpty (K i).toPreAbstractSimplicialComplex
      (fun _ : V i ↦ PUnit.{1})) ≃ₜ Realization (K i) :=
    fun i ↦ (realizationHomeomorphPolyhedralJoinEmpty (K i)).symm
  let hc := congrHomeomorph e
  have hmem (z : IndexedTopJoin fun i ↦
      ↥(polyhedralJoinEmpty (K i).toPreAbstractSimplicialComplex (fun _ : V i ↦ PUnit.{1}))) :
      hc z ∈ IndexedTopJoin.polyhedralJoin M.toPreAbstractSimplicialComplex
          (fun i ↦ {x : Realization (K i) | x.val.support ∈ L i}) ↔
        z ∈ IndexedTopJoin.polyhedralJoin M.toPreAbstractSimplicialComplex
          (fun i ↦ {y : ↥(polyhedralJoinEmpty (K i).toPreAbstractSimplicialComplex
              (fun _ : V i ↦ PUnit.{1})) |
            (y : IndexedTopJoin _) ∈ polyhedralJoinEmpty (L i) (fun _ : V i ↦ PUnit.{1})}) := by
    rw [congrHomeomorph_mem_polyhedralJoin_iff]
    refine iff_of_eq (congrArg (z ∈ IndexedTopJoin.polyhedralJoin _ ·)
      (funext fun i ↦ Set.ext fun y ↦ ?_))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_polyhedralJoinEmpty_iff]
    have hy : y = realizationHomeomorphPolyhedralJoinEmpty (K i) (e i y) :=
      ((realizationHomeomorphPolyhedralJoinEmpty (K i)).apply_symm_apply y).symm
    conv_rhs => rw [hy, support_realizationHomeomorphPolyhedralJoinEmpty]
  let h3 : ↥(IndexedTopJoin.polyhedralJoin M.toPreAbstractSimplicialComplex
      (fun i ↦ {y : ↥(polyhedralJoinEmpty (K i).toPreAbstractSimplicialComplex
          (fun _ : V i ↦ PUnit.{1})) |
        (y : IndexedTopJoin _) ∈ polyhedralJoinEmpty (L i) (fun _ : V i ↦ PUnit.{1})})) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoin M.toPreAbstractSimplicialComplex
        (fun i ↦ {x : Realization (K i) | x.val.support ∈ L i})) :=
    { toFun := fun z ↦ ⟨hc z.val, (hmem z.val).2 z.property⟩
      invFun := fun w ↦ ⟨hc.symm w.val, (hmem (hc.symm w.val)).1 (by simp)⟩
      left_inv := fun z ↦ Subtype.ext (hc.symm_apply_apply z.val)
      right_inv := fun w ↦ Subtype.ext (hc.apply_symm_apply w.val)
      continuous_toFun := (hc.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (hc.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
  exact h1.trans (h2.trans h3)

/-- Specialization of `realizationHomeomorphPolyhedralJoin` to `L i = ⊥`, giving
`|M^(K, ⊥)| ≃ₜ Z(M; |K|)`. -/
def realizationHomeomorphPolyhedralJoinEmptyOfBot {ι : Type w} {V : ι → Type w'} [Finite ι]
    [∀ i, Finite (V i)] (M : AbstractSimplicialComplex ι)
    (K : ∀ i, AbstractSimplicialComplex (V i)) :
    Realization (M.polyhedralJoin K (fun _ ↦ ⊥) (fun _ ↦ bot_le)) ≃ₜ
      ↥(polyhedralJoinEmpty M.toPreAbstractSimplicialComplex (fun i ↦ Realization (K i))) := by
  refine (realizationHomeomorphPolyhedralJoin M K (fun _ ↦ ⊥) (fun _ ↦ bot_le)).trans
    (Homeomorph.setCongr ?_)
  have h0 : (fun i ↦ {x : Realization (K i) |
      x.val.support ∈ (⊥ : PreAbstractSimplicialComplex (V i))}) = fun _ ↦ ∅ := by
    funext i; ext x; exact ⟨fun h ↦ Set.notMem_empty _ h, fun h ↦ h.elim⟩
  rw [h0, polyhedralJoin_empty_eq_polyhedralJoinEmpty]

end RealizationTheorems

/-! ### 4. Domain-Authentic Non-Vacuity and Boundary Witnesses -/

section Witnesses

/-- Non-vacuity witness on `M = S⁰ = (⊥ : AbstractSimplicialComplex (Fin 2))`:
both the topological polyhedral join over `(S¹, sk_{< 1} S¹)` and the simplicial polyhedral joins
over `(Δ¹, ⊥)` and `(Δ¹, S⁰)` yield `[Nontrivial]`, `[CompactSpace]` spaces, strict CW subcomplex
inclusions, and empty-complex boundary identities. -/
theorem nontrivial_polyhedralJoin_witness :
    let h2 : Fintype.card (Fin 2) = 1 + 1 := rfl
    let _ : CWComplex (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := TauCeti.sphereCWComplex h2
    have _ : RelCWComplex.Finite (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      TauCeti.finite_sphereCWComplex h2
    let S1 := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let _ : CWComplex (univ : Set S1) := CWComplex.univOfSubtype S1
    have _ : RelCWComplex.Finite (univ : Set S1) := CWComplex.finite_univOfSubtype S1
    let E0 : Subcomplex (univ : Set S1) := RelCWComplex.skeletonLT (univ : Set S1) 1
    let M : AbstractSimplicialComplex (Fin 2) := ⊥
    let K : Fin 2 → AbstractSimplicialComplex (Fin 2) := fun _ ↦ ⊤
    let L : Fin 2 → PreAbstractSimplicialComplex (Fin 2) :=
      fun _ ↦ (⊥ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex
    let hLK : ∀ i, L i ≤ (K i).toPreAbstractSimplicialComplex := fun i _ h ↦
      (TauCeti.AbstractSimplicialComplex.mem_top_iff).2 ((L i).isRelLowerSet_faces h).1
    Nontrivial ↥(polyhedralJoinEmpty M.toPreAbstractSimplicialComplex (fun _ : Fin 2 ↦ S1)) ∧
      Nontrivial ↥(IndexedTopJoin.polyhedralJoin M.toPreAbstractSimplicialComplex
        (fun _ : Fin 2 ↦ (E0 : Set S1))) ∧
      (⊥ < polyhedralJoinEmptySubcomplex M.toPreAbstractSimplicialComplex (fun _ : Fin 2 ↦ S1) ∧
        polyhedralJoinEmptySubcomplex M.toPreAbstractSimplicialComplex (fun _ : Fin 2 ↦ S1) <
          polyhedralJoinSubcomplex M.toPreAbstractSimplicialComplex (fun _ ↦ E0) ∧
        polyhedralJoinSubcomplex M.toPreAbstractSimplicialComplex (fun _ ↦ E0) < ⊤) ∧
      Nontrivial (Realization (M.polyhedralJoin K (fun _ ↦ ⊥) (fun _ ↦ bot_le))) ∧
      Nontrivial (Realization (M.polyhedralJoin K L hLK)) ∧
      IsEmpty ↥(polyhedralJoinEmpty (⊥ : PreAbstractSimplicialComplex (Fin 2))
        (fun _ : Fin 2 ↦ S1)) ∧
      IndexedTopJoin.polyhedralJoin (⊥ : PreAbstractSimplicialComplex (Fin 2))
        (fun _ : Fin 2 ↦ (E0 : Set S1)) = subjoin (fun _ : Fin 2 ↦ (E0 : Set S1)) := by
  intro h2 _ _ S1 _ _ E0 M K L hLK
  let p : S1 := ⟨TauCeti.spherePole h2, TauCeti.spherePole_mem_sphere h2⟩
  let q : S1 := ⟨-TauCeti.spherePole h2,
    by simpa [S1, mem_sphere_zero_iff_norm] using TauCeti.spherePole_mem_sphere h2⟩
  have hpe0 : p ∈ (E0 : Set S1) := by
    have hsp : TauCeti.spherePole h2 ∈ (RelCWComplex.skeletonLT S1 1 : Set _) := by
      rw [TauCeti.skeletonLT_sphereCWComplex h2 (k := 1) le_rfl (by norm_num), mem_singleton_iff]
    obtain ⟨m, hm, j, hzm⟩ := CWComplex.mem_skeletonLT_iff.1 hsp
    change p ∈ E0; dsimp only [E0]; rw [CWComplex.mem_skeletonLT_iff]
    refine ⟨m, hm, (CWComplex.univOfSubtypeCellEquiv S1 m).symm j, ?_⟩
    rw [CWComplex.openCell_univOfSubtype]; exact hzm
  have hqn0 : q ∉ (E0 : Set S1) := fun hq ↦ by
    obtain ⟨m, hm, j, hzm⟩ := CWComplex.mem_skeletonLT_iff.1 hq
    rw [← (CWComplex.univOfSubtypeCellEquiv S1 m).symm_apply_apply j,
      CWComplex.openCell_univOfSubtype] at hzm
    have hmem : -TauCeti.spherePole h2 ∈ (RelCWComplex.skeletonLT S1 1 : Set _) :=
      CWComplex.mem_skeletonLT_iff.2 ⟨m, hm, _, hzm⟩
    rw [TauCeti.skeletonLT_sphereCWComplex h2 (k := 1) le_rfl (by norm_num),
      mem_singleton_iff] at hmem
    have hp0 : TauCeti.spherePole h2 = 0 := (smul_eq_zero.1 (show (2 : ℝ) •
        TauCeti.spherePole h2 = 0 by
      rw [two_smul]; nth_rw 1 [← hmem]; exact neg_add_cancel _)).resolve_left two_ne_zero
    have hp1 := TauCeti.spherePole_mem_sphere h2; simp [hp0] at hp1
  have hsupp_inl (i : Fin 2) (x : S1) : (inl (X := fun _ : Fin 2 ↦ S1) i x).support = {i} := by
    ext j; simp only [mem_support_iff, Finset.mem_singleton]
    exact ⟨fun hj ↦ by_contra fun hne ↦ by simp [weight_inl_of_ne hne] at hj,
      fun hj ↦ by subst hj; simp⟩
  have hin (i : Fin 2) : (inl i p : IndexedTopJoin (fun _ : Fin 2 ↦ S1)) ∈
      polyhedralJoinEmpty M.toPreAbstractSimplicialComplex (fun _ : Fin 2 ↦ S1) := by
    rw [mem_polyhedralJoinEmpty_iff, hsupp_inl]; exact M.singleton_mem i
  have hin' (i : Fin 2) : (inl i p : IndexedTopJoin (fun _ : Fin 2 ↦ S1)) ∈
      IndexedTopJoin.polyhedralJoin M.toPreAbstractSimplicialComplex (fun _ ↦ (E0 : Set S1)) :=
    polyhedralJoin_mono_pair _ (fun _ ↦ empty_subset _)
      (by rw [polyhedralJoin_empty_eq_polyhedralJoinEmpty]; exact hin i)
  have hlt1 : ⊥ < polyhedralJoinEmptySubcomplex M.toPreAbstractSimplicialComplex
      (fun _ : Fin 2 ↦ S1) := lt_of_le_of_ne bot_le fun h ↦ by
    have hmem : (inl 0 p : IndexedTopJoin (fun _ : Fin 2 ↦ S1)) ∈
        (⊥ : Subcomplex (univ : Set (IndexedTopJoin (fun _ : Fin 2 ↦ S1)))) := by
      rw [h, ← SetLike.mem_coe, coe_polyhedralJoinEmptySubcomplex]; exact hin 0
    simp at hmem
  have hle2 :
      polyhedralJoinEmptySubcomplex M.toPreAbstractSimplicialComplex (fun _ : Fin 2 ↦ S1) ≤
      polyhedralJoinSubcomplex M.toPreAbstractSimplicialComplex (fun _ ↦ E0) := by
    intro z hz
    rw [← SetLike.mem_coe, coe_polyhedralJoinEmptySubcomplex] at hz
    rw [← SetLike.mem_coe, coe_polyhedralJoinSubcomplex]
    exact polyhedralJoin_mono_pair _ (fun _ ↦ empty_subset _)
      (by rwa [polyhedralJoin_empty_eq_polyhedralJoinEmpty])
  let mkMid (x : S1) : IndexedTopJoin (fun _ : Fin 2 ↦ S1) :=
    IndexedTopJoin.mk ⟨{0, 1}, Finset.insert_nonempty _ _⟩
      { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ)
        nonneg := fun _ ↦ by rw [Finsupp.equivFunOnFinite_symm_apply_apply]; norm_num
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.univ_eq_attach,
            Finset.sum_attach ({0, 1} : Finset (Fin 2)) (fun _ ↦ (1 / 2 : ℝ))]
          rw [Finset.sum_pair Fin.zero_ne_one]; norm_num }
      (fun _ ↦ x)
  have hmid_hw (x : S1) (i : Fin 2) : weight i (mkMid x) ≠ 0 := by
    have hi01 : i ∈ ({0, 1} : Finset (Fin 2)) := by fin_cases i <;> simp
    rw [ne_eq, Subtype.ext_iff]; change (weight i (mkMid x) : ℝ) ≠ 0
    rw [weight_mk_of_mem hi01]; simp
  have hmid_notBot (s : Finset (Fin 2)) (hs : s = {0, 1}) :
      s ∉ (⊥ : AbstractSimplicialComplex (Fin 2)) := by
    rw [TauCeti.AbstractSimplicialComplex.mem_bot]; rintro ⟨v, hv⟩
    have h0 : (0 : Fin 2) = v := Finset.mem_singleton.1 (hv ▸ hs ▸ by simp)
    have h1 : (1 : Fin 2) = v := Finset.mem_singleton.1 (hv ▸ hs ▸ by simp)
    exact Fin.zero_ne_one (h0.trans h1.symm)
  have hlt2 :
      polyhedralJoinEmptySubcomplex M.toPreAbstractSimplicialComplex (fun _ : Fin 2 ↦ S1) <
      polyhedralJoinSubcomplex M.toPreAbstractSimplicialComplex (fun _ ↦ E0) := by
    refine lt_of_le_of_ne hle2 fun h ↦ ?_
    have hmidJ : mkMid p ∈ (polyhedralJoinSubcomplex M.toPreAbstractSimplicialComplex
        (fun _ ↦ E0) : Set _) := by
      rw [coe_polyhedralJoinSubcomplex, IndexedTopJoin.mem_polyhedralJoin_iff]
      left; ext i
      simp only [mem_outsideSupport_iff, Finset.notMem_empty, iff_false, not_exists, not_not]
      intro hw; rw [coord_mk (by fin_cases i <;> simp) hw]; exact hpe0
    rw [← h, coe_polyhedralJoinEmptySubcomplex, mem_polyhedralJoinEmpty_iff] at hmidJ
    refine hmid_notBot _ (by ext i; rw [mem_support_iff]; exact ⟨fun _ ↦ by
      fin_cases i <;> simp, fun _ ↦ hmid_hw p i⟩) hmidJ
  have hlt3 : polyhedralJoinSubcomplex M.toPreAbstractSimplicialComplex (fun _ ↦ E0) < ⊤ := by
    refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hmem : mkMid q ∈ (polyhedralJoinSubcomplex M.toPreAbstractSimplicialComplex
        (fun _ ↦ E0) : Set _) := h ▸ mem_univ _
    rw [coe_polyhedralJoinSubcomplex, IndexedTopJoin.mem_polyhedralJoin_iff] at hmem
    have hsupp : outsideSupport (fun _ ↦ (E0 : Set S1)) (mkMid q) = {0, 1} := by
      ext i; rw [mem_outsideSupport_iff]
      refine ⟨fun _ ↦ by fin_cases i <;> simp, fun _ ↦ ⟨hmid_hw q i, ?_⟩⟩
      rw [coord_mk (by fin_cases i <;> simp) (hmid_hw q i)]; exact hqn0
    rw [hsupp] at hmem
    rcases hmem with h0 | hM
    · simp at h0
    · exact hmid_notBot _ rfl hM
  exact ⟨⟨⟨⟨_, hin 0⟩, ⟨_, hin 1⟩, fun h ↦ inl_ne_inl (X := fun _ : Fin 2 ↦ S1)
      Fin.zero_ne_one p p (congrArg Subtype.val h)⟩⟩,
    ⟨⟨⟨_, hin' 0⟩, ⟨_, hin' 1⟩, fun h ↦ inl_ne_inl (X := fun _ : Fin 2 ↦ S1)
      Fin.zero_ne_one p p (congrArg Subtype.val h)⟩⟩,
    ⟨hlt1, hlt2, hlt3⟩,
    ⟨⟨vertex _ ⟨0, 0⟩, vertex _ ⟨1, 0⟩, fun h ↦ by cases vertex_injective _ h⟩⟩,
    ⟨⟨vertex _ ⟨0, 0⟩, vertex _ ⟨1, 0⟩, fun h ↦ by cases vertex_injective _ h⟩⟩,
    ⟨fun z ↦ by have hz := z.property; simp at hz⟩,
    by rw [polyhedralJoin_bot, polyhedralFace_empty_set]⟩

end Witnesses

end AbstractSimplicialComplex

end
