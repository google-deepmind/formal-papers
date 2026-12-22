module

public import PaperLib.Topology.Category.InverseLimit
public import PaperLib.Topology.Connected.Composant
public import PaperLib.Topology.Connected.CrookedWalk

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The Pseudo-Arc: Crooked Inverse Limits and Hereditary Indecomposability

This module defines hereditary indecomposability (`TopologicalSpace.IsHereditarilyIndecomposable`),
constructs the pseudo-arc `TopologicalSpace.PseudoArc` as the sequential inverse limit of a
progressively crooked tower of bonding surjections on `unitInterval`, equips it with its compatible
weighted product metric `TopologicalSpace.pseudoArcDist`, proves compactness, connectedness,
nontriviality, second-countability, hereditary indecomposability, and arc-likeness, and exhibits
distinct disjoint composants on `TopologicalSpace.PseudoArc`.

## Main declarations

- `TopologicalSpace.IsHereditarilyIndecomposable`,
  `TopologicalSpace.isHereditarilyIndecomposable_def`,
  `TopologicalSpace.isHereditarilyIndecomposable_iff`,
  `Homeomorph.isHereditarilyIndecomposable_iff`:
  hereditary indecomposability (every nontrivial subcontinuum is indecomposable).
- `TopologicalSpace.pseudoArcBond`, `TopologicalSpace.pseudoArcSeq`,
  `TopologicalSpace.isCrooked_pseudoArcSeq_bondingMap`:
  recursively constructed endpoint-fixing continuous surjections on `unitInterval` whose iterated
  bonding maps `f_{k, m + 1}` are `(1 / (m + 1))`-crooked for all `k ≤ m`.
- `TopologicalSpace.PseudoArc`, `TopologicalSpace.pseudoArcProj`,
  `TopologicalSpace.pseudoArcHomeomorphInverseLimit`,
  `TopologicalSpace.pseudoArcZero`, `TopologicalSpace.pseudoArcOne`,
  `TopologicalSpace.pseudoArcDist`:
  the pseudo-arc inverse limit, coordinate projections, distinct constant threads `0` and `1`, and
  the compatible weighted product metric $\sum_{n=0}^{\infty} 2^{-(n + 1)} |x_n - y_n|$.
- `TopologicalSpace.instCompactSpacePseudoArc`,
  `TopologicalSpace.instConnectedSpacePseudoArc`,
  `TopologicalSpace.instNontrivialPseudoArc`,
  `TopologicalSpace.instSecondCountableTopologyPseudoArc`,
  `TopologicalSpace.instMetricSpacePseudoArc`:
  compactness, connectedness, nontriviality, second-countability, and metrizability of `PseudoArc`.
- `TopologicalSpace.isIndecomposable_of_isContinuum_nontrivial_pseudoArc`,
  `TopologicalSpace.isHereditarilyIndecomposable_pseudoArc`,
  `TopologicalSpace.isIndecomposable_pseudoArc`,
  `TopologicalSpace.isArcLike_pseudoArc`,
  `TopologicalSpace.not_isTopologicalArc_pseudoArc`,
  `TopologicalSpace.exists_composant_ne_pseudoArc`,
  `TopologicalSpace.not_isHereditarilyIndecomposable_unitInterval`:
  hereditary indecomposability, arc-likeness, non-arcness, distinct composants of `PseudoArc`, and
  failure of hereditary indecomposability on `unitInterval`.

## References

* Alejandro Illanes, Benjamin Vejnar, *The hyperspace of non-blockers of singletons, all the
  possible examples*, arXiv:2212.07077 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace TopologicalSpace

open Filter Set Topology
open scoped unitInterval

section HereditarilyIndecomposable

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- A topological space `X` is *hereditarily indecomposable* if it is a nontrivial compact
connected space every nontrivial continuum of which is indecomposable as a subspace. -/
@[expose]
def IsHereditarilyIndecomposable : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
    ∀ K : Set X, IsContinuum K → K.Nontrivial → IsIndecomposable K

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.IsHereditarilyIndecomposable`. -/
lemma isHereditarilyIndecomposable_def :
    IsHereditarilyIndecomposable X =
      (CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
        ∀ K : Set X, IsContinuum K → K.Nontrivial → IsIndecomposable K) :=
  rfl

/-- Characterization of `TopologicalSpace.IsHereditarilyIndecomposable`. -/
lemma isHereditarilyIndecomposable_iff :
    IsHereditarilyIndecomposable X ↔
      CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
        ∀ K : Set X, IsContinuum K → K.Nontrivial → IsIndecomposable K :=
  Iff.rfl

/-- Every hereditarily indecomposable space is compact. -/
lemma IsHereditarilyIndecomposable.compactSpace (hX : IsHereditarilyIndecomposable X) :
    CompactSpace X :=
  hX.1

/-- Every hereditarily indecomposable space is connected. -/
lemma IsHereditarilyIndecomposable.connectedSpace (hX : IsHereditarilyIndecomposable X) :
    ConnectedSpace X :=
  hX.2.1

/-- Every hereditarily indecomposable space is nontrivial. -/
lemma IsHereditarilyIndecomposable.nontrivial (hX : IsHereditarilyIndecomposable X) :
    Nontrivial X :=
  hX.2.2.1

/-- Every nontrivial continuum in a hereditarily indecomposable space is indecomposable. -/
theorem IsHereditarilyIndecomposable.isIndecomposable_of_isContinuum_nontrivial
    (hX : IsHereditarilyIndecomposable X) {K : Set X} (hK : IsContinuum K)
    (hnt : K.Nontrivial) : IsIndecomposable K :=
  hX.2.2.2 K hK hnt

/-- Every hereditarily indecomposable space is itself indecomposable. -/
theorem IsHereditarilyIndecomposable.isIndecomposable (hX : IsHereditarilyIndecomposable X) :
    IsIndecomposable X := by
  have : CompactSpace X := hX.compactSpace
  have : ConnectedSpace X := hX.connectedSpace
  have : Nontrivial X := hX.nontrivial
  have hK : IsIndecomposable (univ : Set X) :=
    hX.isIndecomposable_of_isContinuum_nontrivial isContinuum_univ nontrivial_univ
  exact (Homeomorph.Set.univ X).isIndecomposable_iff.mp hK

private lemma isHereditarilyIndecomposable_of_homeomorph (hX : IsHereditarilyIndecomposable X)
    (e : X ≃ₜ Y) : IsHereditarilyIndecomposable Y := by
  have : CompactSpace X := hX.compactSpace
  have : ConnectedSpace X := hX.connectedSpace
  have : Nontrivial X := hX.nontrivial
  refine ⟨e.compactSpace, e.surjective.connectedSpace e.continuous, e.injective.nontrivial,
    fun L hL hnt ↦ ?_⟩
  let K : Set X := e.symm '' L
  have hK : IsContinuum K := hL.image e.symm.continuous.continuousOn
  have hK_nt : K.Nontrivial := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := hnt
    exact ⟨e.symm y₁, mem_image_of_mem e.symm hy₁, e.symm y₂, mem_image_of_mem e.symm hy₂,
      fun h ↦ hy (e.symm.injective h)⟩
  have hK_indec : IsIndecomposable K := hX.isIndecomposable_of_isContinuum_nontrivial hK hK_nt
  have hto : ∀ x : K, e x.val ∈ L := fun x ↦ by
    rcases x.property with ⟨y, hy, hyx⟩
    rw [← hyx, e.apply_symm_apply]
    exact hy
  let hKL : K ≃ₜ L :=
    { toFun := fun x ↦ ⟨e x.val, hto x⟩
      invFun := fun y ↦ ⟨e.symm y.val, mem_image_of_mem e.symm y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk hto
      continuous_invFun :=
        (e.symm.continuous.comp continuous_subtypeVal).subtype_mk
          fun y ↦ mem_image_of_mem e.symm y.property }
  exact hKL.isIndecomposable_iff.mp hK_indec

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsHereditarilyIndecomposable`. -/
theorem _root_.Homeomorph.isHereditarilyIndecomposable_iff (e : X ≃ₜ Y) :
    IsHereditarilyIndecomposable X ↔ IsHereditarilyIndecomposable Y :=
  ⟨fun hX ↦ isHereditarilyIndecomposable_of_homeomorph hX e,
    fun hY ↦ isHereditarilyIndecomposable_of_homeomorph hY e.symm⟩

/-- No hereditarily indecomposable space is a topological arc. -/
theorem IsHereditarilyIndecomposable.not_isTopologicalArc
    (hX : IsHereditarilyIndecomposable X) : ¬ IsTopologicalArc X :=
  hX.isIndecomposable.not_isTopologicalArc

end HereditarilyIndecomposable

section PseudoArcConstruction

private abbrev seqOf (f : ℕ → unitInterval → unitInterval) : Topology.InverseSeq.{0} where
  obj _ := unitInterval
  bond := f

private noncomputable def iterBond (f : ℕ → unitInterval → unitInterval) (k n : ℕ) :
    unitInterval → unitInterval :=
  if h : k ≤ n then (seqOf f).bondingMap k n h else id

private lemma iterBond_of_le (f : ℕ → unitInterval → unitInterval) {k n : ℕ} (h : k ≤ n) :
    iterBond f k n = (seqOf f).bondingMap k n h := by
  simp [iterBond, h]

private lemma iterBond_succ_right (f : ℕ → unitInterval → unitInterval) {k m : ℕ} (h : k ≤ m) :
    iterBond f k (m + 1) = iterBond f k m ∘ f m := by
  funext x
  rw [iterBond_of_le f (Nat.le_succ_of_le h), iterBond_of_le f h]
  exact (seqOf f).bondingMap_succ_right h x

private lemma iterBond_congr (f g : ℕ → unitInterval → unitInterval) :
    ∀ {n k : ℕ}, k ≤ n → (∀ j < n, f j = g j) → iterBond f k n = iterBond g k n
  | n, k, hkn, hfg => by
    rw [iterBond_of_le f hkn, iterBond_of_le g hkn]
    induction hkn with
    | refl =>
      rw [(seqOf f).bondingMap_self, (seqOf g).bondingMap_self]
    | @step m hkm ih =>
      have hm_lt : m < m + 1 := Nat.lt_succ_self m
      have ih' : (seqOf f).bondingMap k m hkm = (seqOf g).bondingMap k m hkm :=
        ih fun j hj ↦ hfg j (hj.trans hm_lt)
      funext x
      rw [(seqOf f).bondingMap_succ_right hkm, (seqOf g).bondingMap_succ_right hkm]
      change (seqOf f).bondingMap k m hkm (f m x) = (seqOf g).bondingMap k m hkm (g m x)
      rw [hfg m hm_lt, ih']

private lemma continuous_iterBond (f : ℕ → unitInterval → unitInterval) (m : ℕ)
    (hf : ∀ j < m, Continuous (f j)) {k n : ℕ} (hn : n ≤ m) :
    Continuous (iterBond f k n) := by
  by_cases hkn : k ≤ n
  · rw [iterBond_of_le f hkn]
    induction hkn with
    | refl =>
      rw [(seqOf f).bondingMap_self]
      exact continuous_id
    | @step j hkj ih =>
      have hj_lt : j < m := lt_of_lt_of_le (Nat.lt_succ_self j) hn
      have hcomp : (seqOf f).bondingMap k (j + 1) (Nat.le_succ_of_le hkj) =
          (seqOf f).bondingMap k j hkj ∘ f j := by
        funext x
        exact (seqOf f).bondingMap_succ_right hkj x
      rw [hcomp]
      exact (ih ((Nat.le_succ j).trans hn)).comp (hf j hj_lt)
  · simp only [iterBond, hkn, ↓reduceDIte]
    exact continuous_id

private structure PseudoArcPrefix (m : ℕ) where
  bond : ℕ → unitInterval → unitInterval
  cont : ∀ k < m, Continuous (bond k)
  surj : ∀ k < m, Function.Surjective (bond k)
  zero : ∀ k < m, bond k 0 = 0
  one : ∀ k < m, bond k 1 = 1
  crook : ∀ j < m, ∀ k ≤ j, Metric.IsCrooked (iterBond bond k (j + 1)) (1 / ((j : ℝ) + 1))

private noncomputable def pseudoArcStep (m : ℕ) (p : PseudoArcPrefix m) :
    PseudoArcPrefix (m + 1) := by
  classical
  have hcont_iter : ∀ k ≤ m, Continuous (iterBond p.bond k m) := fun k _ ↦
    continuous_iterBond p.bond m p.cont le_rfl
  have hex_delta :=
    Metric.exists_delta_isCrooked_comp (fun k ↦ iterBond p.bond k m) m hcont_iter
      (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
  let δ : ℝ := Classical.choose hex_delta
  have hδ_spec := Classical.choose_spec hex_delta
  have hex_map := Metric.exists_crookedMap δ hδ_spec.1
  let g : unitInterval → unitInterval := Classical.choose hex_map
  have hg_spec := Classical.choose_spec hex_map
  let bond' : ℕ → unitInterval → unitInterval := fun k ↦ if k = m then g else p.bond k
  have hagree : ∀ j < m, p.bond j = bond' j := fun j hj ↦ by
    simp only [bond', ne_of_lt hj, ↓reduceIte]
  have hbond'_m : bond' m = g := by simp [bond']
  refine ⟨bond', ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
    · rw [← hagree k hkm]; exact p.cont k hkm
    · rw [hbond'_m]; exact hg_spec.1
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
    · rw [← hagree k hkm]; exact p.surj k hkm
    · rw [hbond'_m]; exact hg_spec.2.1
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
    · rw [← hagree k hkm]; exact p.zero k hkm
    · rw [hbond'_m]; exact hg_spec.2.2.1
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
    · rw [← hagree k hkm]; exact p.one k hkm
    · rw [hbond'_m]; exact hg_spec.2.2.2.1
  · intro j hj k hkj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
    · have hcongr : iterBond p.bond k (j + 1) = iterBond bond' k (j + 1) :=
        iterBond_congr p.bond bond' (Nat.le_succ_of_le hkj)
          fun i hi ↦ hagree i (lt_of_lt_of_le hi hjm)
      rw [← hcongr]
      exact p.crook j hjm k hkj
    · have hcongr_j : iterBond bond' k j = iterBond p.bond k j :=
        (iterBond_congr p.bond bond' hkj hagree).symm
      rw [iterBond_succ_right bond' hkj, hbond'_m, hcongr_j]
      exact hδ_spec.2 g hg_spec.2.2.2.2 k hkj

private noncomputable def pseudoArcPrefix : ∀ m : ℕ, PseudoArcPrefix m
  | 0 =>
    { bond := fun _ ↦ id
      cont := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
      surj := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
      zero := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
      one := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
      crook := fun _ hj ↦ absurd hj (Nat.not_lt_zero _) }
  | m + 1 => pseudoArcStep m (pseudoArcPrefix m)

private lemma pseudoArcStep_agree (m : ℕ) (p : PseudoArcPrefix m) {k : ℕ} (hk : k < m) :
    (pseudoArcStep m p).bond k = p.bond k := by
  change (if k = m then _ else p.bond k) = p.bond k
  simp [ne_of_lt hk]

private lemma pseudoArcPrefix_agree :
    ∀ {n m : ℕ}, m ≤ n → ∀ k < m, (pseudoArcPrefix n).bond k = (pseudoArcPrefix m).bond k
  | n, m, hmn, k, hkm => by
    induction hmn with
    | refl => rfl
    | @step l hml ih =>
      rw [pseudoArcPrefix, pseudoArcStep_agree l (pseudoArcPrefix l) (lt_of_lt_of_le hkm hml)]
      exact ih

/-- The recursively constructed `n`-th bonding map `unitInterval → unitInterval` of the
pseudo-arc inverse sequence. -/
noncomputable def pseudoArcBond (n : ℕ) : unitInterval → unitInterval :=
  (pseudoArcPrefix (n + 1)).bond n

private lemma pseudoArcPrefix_bond_eq {n k : ℕ} (hk : k < n) :
    (pseudoArcPrefix n).bond k = pseudoArcBond k :=
  pseudoArcPrefix_agree (Nat.succ_le_of_lt hk) k (Nat.lt_succ_self k)

/-- Each bonding map `pseudoArcBond n` is continuous on `unitInterval`. -/
@[continuity, fun_prop]
theorem continuous_pseudoArcBond (n : ℕ) : Continuous (pseudoArcBond n) :=
  (pseudoArcPrefix (n + 1)).cont n (Nat.lt_succ_self n)

/-- Each bonding map `pseudoArcBond n` is surjective onto `unitInterval`. -/
theorem surjective_pseudoArcBond (n : ℕ) : Function.Surjective (pseudoArcBond n) :=
  (pseudoArcPrefix (n + 1)).surj n (Nat.lt_succ_self n)

/-- Each bonding map `pseudoArcBond n` fixes `0`. -/
@[simp, grind =]
theorem pseudoArcBond_zero (n : ℕ) : pseudoArcBond n 0 = 0 :=
  (pseudoArcPrefix (n + 1)).zero n (Nat.lt_succ_self n)

/-- Each bonding map `pseudoArcBond n` fixes `1`. -/
@[simp, grind =]
theorem pseudoArcBond_one (n : ℕ) : pseudoArcBond n 1 = 1 :=
  (pseudoArcPrefix (n + 1)).one n (Nat.lt_succ_self n)

/-- The sequential inverse sequence `([0, 1], pseudoArcBond n)` defining the pseudo-arc. -/
noncomputable abbrev pseudoArcSeq : Topology.InverseSeq.{0} where
  obj _ := unitInterval
  bond := pseudoArcBond

/-- Definitional unfolding of `TopologicalSpace.pseudoArcSeq`. -/
lemma pseudoArcSeq_def :
    pseudoArcSeq = { obj := fun _ ↦ unitInterval, bond := pseudoArcBond } :=
  rfl

/-- Every bonding map of `pseudoArcSeq` is continuous. -/
@[continuity, fun_prop]
lemma continuous_pseudoArcSeq_bond (n : ℕ) : Continuous (pseudoArcSeq.bond n) :=
  continuous_pseudoArcBond n

/-- For every `k ≤ m`, the iterated bonding map `pseudoArcSeq.bondingMap k (m + 1)` is
`(1 / (m + 1))`-crooked. -/
theorem isCrooked_pseudoArcSeq_bondingMap {k m : ℕ} (hkm : k ≤ m) :
    Metric.IsCrooked
      (pseudoArcSeq.bondingMap k (m + 1) (Nat.le_succ_of_le hkm)) (1 / ((m : ℝ) + 1)) := by
  have hcongr : iterBond (pseudoArcPrefix (m + 1)).bond k (m + 1) =
      iterBond pseudoArcBond k (m + 1) :=
    iterBond_congr _ _ (Nat.le_succ_of_le hkm) fun j hj ↦ pseudoArcPrefix_bond_eq hj
  have hle : k ≤ m + 1 := Nat.le_succ_of_le hkm
  have heq : iterBond pseudoArcBond k (m + 1) = pseudoArcSeq.bondingMap k (m + 1) hle := by
    rw [iterBond_of_le pseudoArcBond hle]
  rw [← heq, ← hcongr]
  exact (pseudoArcPrefix (m + 1)).crook m (Nat.lt_succ_self m) k hkm

/-- The *pseudo-arc*: the sequential inverse limit of `pseudoArcSeq = ([0, 1], pseudoArcBond n)`. -/
@[expose]
def PseudoArc : Type :=
  Topology.InverseLimit pseudoArcSeq

/-- Definitional unfolding of `TopologicalSpace.PseudoArc`. -/
lemma pseudoArc_def : PseudoArc = Topology.InverseLimit pseudoArcSeq :=
  rfl

/-- Subspace topology on `TopologicalSpace.PseudoArc` inherited from `Topology.InverseLimit`. -/
instance instTopologicalSpacePseudoArc : TopologicalSpace PseudoArc :=
  inferInstanceAs (TopologicalSpace (Topology.InverseLimit pseudoArcSeq))

/-- Coercion of elements of `PseudoArc` to sequences `ℕ → unitInterval`. -/
instance instCoeFunPseudoArc : CoeFun PseudoArc (fun _ ↦ ℕ → unitInterval) :=
  inferInstanceAs (CoeFun (Topology.InverseLimit pseudoArcSeq) (fun _ ↦ ℕ → unitInterval))

/-- Two points of `PseudoArc` are equal if and only if all their coordinate projections agree. -/
@[ext]
lemma PseudoArc.ext {x y : PseudoArc} (h : ∀ n : ℕ, x n = y n) : x = y :=
  Topology.InverseLimit.ext h

/-- The `n`-th coordinate projection `pseudoArcProj n : PseudoArc → unitInterval`. -/
@[expose]
noncomputable def pseudoArcProj (n : ℕ) (x : PseudoArc) : unitInterval :=
  Topology.InverseLimit.proj pseudoArcSeq n x

/-- Definitional unfolding of `TopologicalSpace.pseudoArcProj`. -/
lemma pseudoArcProj_def (n : ℕ) :
    pseudoArcProj n = fun x : PseudoArc ↦ Topology.InverseLimit.proj pseudoArcSeq n x :=
  rfl

/-- Coordinate application formula for `TopologicalSpace.pseudoArcProj`. -/
@[simp, grind =]
lemma pseudoArcProj_apply (n : ℕ) (x : PseudoArc) : pseudoArcProj n x = x n :=
  rfl

/-- Single-step coherence `pseudoArcBond n (x (n + 1)) = x n` on `PseudoArc`. -/
@[simp, grind =]
lemma pseudoArcSeq_bond_proj (x : PseudoArc) (n : ℕ) : pseudoArcBond n (x (n + 1)) = x n :=
  Topology.InverseLimit.bond_proj x n

/-- Multi-step coherence `pseudoArcSeq.bondingMap k n h (x n) = x k` on `PseudoArc`. -/
@[simp, grind =]
lemma pseudoArcSeq_bondingMap_proj (x : PseudoArc) {k n : ℕ} (h : k ≤ n) :
    pseudoArcSeq.bondingMap k n h (x n) = x k :=
  Topology.InverseLimit.bondingMap_proj x h

/-- Every coordinate projection `pseudoArcProj n : PseudoArc → unitInterval` is continuous. -/
@[continuity, fun_prop]
lemma continuous_pseudoArcProj (n : ℕ) : Continuous (pseudoArcProj n) :=
  Topology.InverseLimit.continuous_proj n

/-- Canonical homeomorphism between `PseudoArc` and `Topology.InverseLimit pseudoArcSeq`. -/
@[expose]
def pseudoArcHomeomorphInverseLimit : PseudoArc ≃ₜ Topology.InverseLimit pseudoArcSeq :=
  Homeomorph.refl _

/-- Definitional unfolding of `TopologicalSpace.pseudoArcHomeomorphInverseLimit`. -/
lemma pseudoArcHomeomorphInverseLimit_def :
    pseudoArcHomeomorphInverseLimit = Homeomorph.refl _ :=
  rfl

/-- Forward application of `TopologicalSpace.pseudoArcHomeomorphInverseLimit`. -/
@[simp, grind =]
lemma pseudoArcHomeomorphInverseLimit_apply (x : PseudoArc) :
    pseudoArcHomeomorphInverseLimit x = x :=
  rfl

/-- Inverse application of `TopologicalSpace.pseudoArcHomeomorphInverseLimit`. -/
@[simp, grind =]
lemma pseudoArcHomeomorphInverseLimit_symm_apply (x : Topology.InverseLimit pseudoArcSeq) :
    pseudoArcHomeomorphInverseLimit.symm x = x :=
  rfl

/-- The constant `0` thread in `PseudoArc`. -/
@[expose]
noncomputable def pseudoArcZero : PseudoArc :=
  ⟨fun _ ↦ 0, fun n ↦ pseudoArcBond_zero n⟩

/-- Definitional unfolding of `TopologicalSpace.pseudoArcZero`. -/
lemma pseudoArcZero_def : pseudoArcZero = ⟨fun _ ↦ 0, fun n ↦ pseudoArcBond_zero n⟩ :=
  rfl

/-- Every coordinate of `pseudoArcZero` is `0`. -/
@[simp, grind =]
lemma pseudoArcZero_apply (n : ℕ) : pseudoArcZero n = 0 :=
  rfl

/-- The constant `1` thread in `PseudoArc`. -/
@[expose]
noncomputable def pseudoArcOne : PseudoArc :=
  ⟨fun _ ↦ 1, fun n ↦ pseudoArcBond_one n⟩

/-- Definitional unfolding of `TopologicalSpace.pseudoArcOne`. -/
lemma pseudoArcOne_def : pseudoArcOne = ⟨fun _ ↦ 1, fun n ↦ pseudoArcBond_one n⟩ :=
  rfl

/-- Every coordinate of `pseudoArcOne` is `1`. -/
@[simp, grind =]
lemma pseudoArcOne_apply (n : ℕ) : pseudoArcOne n = 1 :=
  rfl

/-- The constant `0` and `1` threads in `PseudoArc` are distinct. -/
@[simp]
lemma pseudoArcZero_ne_pseudoArcOne : pseudoArcZero ≠ pseudoArcOne := by
  intro h
  have h0 := congrArg (fun x : PseudoArc ↦ (x 0 : ℝ)) h
  norm_num at h0

/-- `PseudoArc` is nontrivial, witnessed by `pseudoArcZero ≠ pseudoArcOne`. -/
instance instNontrivialPseudoArc : Nontrivial PseudoArc :=
  ⟨⟨pseudoArcZero, pseudoArcOne, pseudoArcZero_ne_pseudoArcOne⟩⟩

/-- `PseudoArc` is a nontrivial type. -/
theorem nontrivial_pseudoArc : Nontrivial PseudoArc :=
  instNontrivialPseudoArc

/-- `PseudoArc` is Hausdorff (`T2Space`). -/
instance instT2SpacePseudoArc : T2Space PseudoArc :=
  Topology.InverseLimit.instT2Space

/-- `PseudoArc` is compact. -/
instance instCompactSpacePseudoArc : CompactSpace PseudoArc :=
  Topology.InverseLimit.compactSpace_of_compact_t2 continuous_pseudoArcSeq_bond

/-- `PseudoArc` has a second-countable topology. -/
instance instSecondCountableTopologyPseudoArc : SecondCountableTopology PseudoArc :=
  (Topology.InverseLimit.isEmbedding_val (C := pseudoArcSeq)).secondCountableTopology

end PseudoArcConstruction

section MetricAndConnectedness

/-- The compatible weighted product metric on `PseudoArc`:
$d_P(x, y) := \sum_{n=0}^{\infty} 2^{-(n+1)} |x_n - y_n|$. -/
@[expose]
noncomputable def pseudoArcDist (x y : PseudoArc) : ℝ :=
  ∑' n : ℕ, |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1)

/-- Definitional unfolding of `TopologicalSpace.pseudoArcDist`. -/
lemma pseudoArcDist_def (x y : PseudoArc) :
    pseudoArcDist x y = ∑' n : ℕ, |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1) :=
  rfl

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  simpa only [pow_succ'] using h0.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ_eq_one : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hmul : (∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) =
      (1 / 2 : ℝ) * (∑' n : ℕ, (1 / 2 : ℝ) ^ n) :=
    tsum_mul_left
  calc (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1))
      = ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by simp_rw [pow_succ']
    _ = (1 / 2 : ℝ) * (∑' n : ℕ, (1 / 2 : ℝ) ^ n) := hmul
    _ = (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ := by
      rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    _ = 1 := by norm_num

private lemma abs_unitInterval_sub_le_one (a b : unitInterval) :
    |(a : ℝ) - (b : ℝ)| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [a.property.1, a.property.2, b.property.1, b.property.2]

private lemma summable_pseudoArcDist (x y : PseudoArc) :
    Summable (fun n : ℕ ↦ |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) summable_half_pow_succ
  have hle : |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1) ≤ 1 / (2 : ℝ) ^ (n + 1) :=
    div_le_div_of_nonneg_right (abs_unitInterval_sub_le_one (x n) (y n)) (by positivity)
  simpa only [one_div, inv_pow] using hle

/-- Reflexivity of `TopologicalSpace.pseudoArcDist`. -/
lemma pseudoArcDist_self (x : PseudoArc) : pseudoArcDist x x = 0 := by
  simp [pseudoArcDist]

/-- Symmetry of `TopologicalSpace.pseudoArcDist`. -/
lemma pseudoArcDist_comm (x y : PseudoArc) :
    pseudoArcDist x y = pseudoArcDist y x := by
  simp only [pseudoArcDist, abs_sub_comm]

/-- Triangle inequality for `TopologicalSpace.pseudoArcDist`. -/
lemma pseudoArcDist_triangle (x y z : PseudoArc) :
    pseudoArcDist x z ≤ pseudoArcDist x y + pseudoArcDist y z := by
  have hle : ∀ n : ℕ,
      |(x n : ℝ) - (z n : ℝ)| / (2 : ℝ) ^ (n + 1) ≤
        |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1) +
          |(y n : ℝ) - (z n : ℝ)| / (2 : ℝ) ^ (n + 1) := fun n ↦ by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simpa only [sub_add_sub_cancel] using
      abs_add_le ((x n : ℝ) - (y n : ℝ)) ((y n : ℝ) - (z n : ℝ))
  calc pseudoArcDist x z
      ≤ ∑' n : ℕ, (|(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1) +
          |(y n : ℝ) - (z n : ℝ)| / (2 : ℝ) ^ (n + 1)) :=
        (summable_pseudoArcDist x z).tsum_le_tsum hle
          ((summable_pseudoArcDist x y).add (summable_pseudoArcDist y z))
    _ = pseudoArcDist x y + pseudoArcDist y z :=
        (summable_pseudoArcDist x y).tsum_add (summable_pseudoArcDist y z)

/-- Separation of points by `TopologicalSpace.pseudoArcDist`. -/
lemma eq_of_pseudoArcDist_eq_zero (x y : PseudoArc) (h : pseudoArcDist x y = 0) :
    x = y := by
  ext n
  have hnonneg : ∀ k : ℕ, 0 ≤ |(x k : ℝ) - (y k : ℝ)| / (2 : ℝ) ^ (k + 1) :=
    fun _ ↦ by positivity
  have hle : |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1) ≤ pseudoArcDist x y :=
    (summable_pseudoArcDist x y).le_tsum n fun k _ ↦ hnonneg k
  rw [h] at hle
  have hzero : |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1) = 0 :=
    le_antisymm hle (hnonneg n)
  have hpow : ((2 : ℝ) ^ (n + 1)) ≠ 0 := by positivity
  have habs : |(x n : ℝ) - (y n : ℝ)| = 0 := (div_eq_zero_iff.mp hzero).resolve_right hpow
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- Compatibility of `TopologicalSpace.pseudoArcDist` with the inverse-limit topology on
`PseudoArc`. -/
lemma isOpen_iff_pseudoArcDist (s : Set PseudoArc) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y : PseudoArc, pseudoArcDist x y < ε → y ∈ s := by
  classical
  constructor
  · intro hs x hx
    obtain ⟨U, hU, hs_eq⟩ :=
      (Topology.InverseLimit.isInducing_val (C := pseudoArcSeq)).isOpen_iff.mp hs
    have hxU : (x : ℕ → unitInterval) ∈ U := by
      rw [← hs_eq] at hx
      exact hx
    obtain ⟨J, u, hu, hJU⟩ := isOpen_pi_iff.mp hU (x : ℕ → unitInterval) hxU
    have hball : ∀ i : ℕ, ∃ r : ℝ, 0 < r ∧
        (i ∈ J → ∀ w : unitInterval, dist w (x i) < r → w ∈ u i) := by
      intro i
      by_cases hi : i ∈ J
      · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hu i hi).1 (x i) (hu i hi).2
        exact ⟨r, hr, fun _ w hw ↦ hsub hw⟩
      · exact ⟨1, one_pos, fun hi' ↦ False.elim (hi hi')⟩
    choose r hr_pos hr_mem using hball
    let δ : ℝ := if hJ : J.Nonempty then J.inf' hJ r else 1
    have hδ_pos : 0 < δ := by
      by_cases hJ : J.Nonempty
      · simp only [δ, hJ, ↓reduceDIte]
        exact (Finset.lt_inf'_iff hJ).mpr fun i _ ↦ hr_pos i
      · simp only [δ, hJ, ↓reduceDIte]
        exact one_pos
    have hδ_le : ∀ i ∈ J, δ ≤ r i := by
      intro i hi
      have hJ : J.Nonempty := ⟨i, hi⟩
      simp only [δ, hJ, ↓reduceDIte]
      exact Finset.inf'_le r hi
    let K : ℕ := J.sup id
    let ε : ℝ := δ / (2 : ℝ) ^ (K + 1)
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [← hs_eq]
    refine hJU fun i hi ↦ ?_
    have hiK : i ≤ K := Finset.le_sup (f := id) hi
    have hpow_le : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (K + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hiK 1)
    have hterm_le : |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ (i + 1) ≤ pseudoArcDist x y :=
      (summable_pseudoArcDist x y).le_tsum i fun k _ ↦ by positivity
    have hlt_eps : |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ (i + 1) < δ / (2 : ℝ) ^ (K + 1) :=
      hterm_le.trans_lt hy
    have hpow_i : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
    have hdiv_le : δ / (2 : ℝ) ^ (K + 1) ≤ δ / (2 : ℝ) ^ (i + 1) :=
      div_le_div_of_nonneg_left hδ_pos.le hpow_i hpow_le
    have hlt_i : |(x i : ℝ) - (y i : ℝ)| / (2 : ℝ) ^ (i + 1) < δ / (2 : ℝ) ^ (i + 1) :=
      hlt_eps.trans_le hdiv_le
    have hdist_lt : dist (y i) (x i) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      exact (div_lt_div_iff_of_pos_right hpow_i).mp hlt_i
    exact hr_mem i hi (y i) (hdist_lt.trans_le (hδ_le i hi))
  · intro hs
    refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hball⟩ := hs x hx
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let W : Set PseudoArc :=
      ⋂ n ∈ Finset.range (K + 1),
        (fun y : PseudoArc ↦ |(y n : ℝ) - (x n : ℝ)|) ⁻¹' Iio (ε / 2)
    refine ⟨W, fun y hy ↦ hball y ?_, ?_, ?_⟩
    · have hsum_split : pseudoArcDist x y =
          (∑ n ∈ Finset.range (K + 1), |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1)) +
            ∑' m : ℕ, |(x (m + (K + 1)) : ℝ) - (y (m + (K + 1)) : ℝ)| /
              (2 : ℝ) ^ (m + (K + 1) + 1) :=
        ((summable_pseudoArcDist x y).sum_add_tsum_nat_add (K + 1)).symm
      have hhead :
          (∑ n ∈ Finset.range (K + 1), |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1)) <
            ε / 2 := by
        have hlt_term : ∀ n ∈ Finset.range (K + 1),
            |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1) <
              (ε / 2) * (1 / 2 : ℝ) ^ (n + 1) := by
          intro n hn
          have hyn := mem_iInter₂.mp hy n hn
          rw [mem_preimage, mem_Iio, abs_sub_comm] at hyn
          have hpow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
          calc |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1)
              < (ε / 2) / (2 : ℝ) ^ (n + 1) := div_lt_div_of_pos_right hyn hpow
            _ = (ε / 2) * (1 / 2 : ℝ) ^ (n + 1) := by rw [div_eq_mul_inv, one_div, inv_pow]
        have hne : (Finset.range (K + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
        have hlt_sum := Finset.sum_lt_sum_of_nonempty hne hlt_term
        have hsum_le : ∑ n ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := calc
          ∑ n ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ (n + 1)
              ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
                summable_half_pow_succ.sum_le_tsum _ fun _ _ ↦ by positivity
          _ = 1 := tsum_half_pow_succ_eq_one
        calc (∑ n ∈ Finset.range (K + 1), |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1))
            < ∑ n ∈ Finset.range (K + 1), (ε / 2) * (1 / 2 : ℝ) ^ (n + 1) := hlt_sum
          _ = (ε / 2) * ∑ n ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ (n + 1) := by
            rw [← Finset.mul_sum]
          _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ε / 2 := mul_one _
      have htail_summable :
          Summable (fun m : ℕ ↦ |(x (m + (K + 1)) : ℝ) - (y (m + (K + 1)) : ℝ)| /
            (2 : ℝ) ^ (m + (K + 1) + 1)) :=
        (summable_nat_add_iff (K + 1)).mpr (summable_pseudoArcDist x y)
      have htail_bound_summable :
          Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ (m + 1)) :=
        summable_half_pow_succ.mul_left _
      have htail :
          (∑' m : ℕ, |(x (m + (K + 1)) : ℝ) - (y (m + (K + 1)) : ℝ)| /
              (2 : ℝ) ^ (m + (K + 1) + 1)) ≤ (1 / 2 : ℝ) ^ (K + 1) := by
        calc (∑' m : ℕ, |(x (m + (K + 1)) : ℝ) - (y (m + (K + 1)) : ℝ)| /
              (2 : ℝ) ^ (m + (K + 1) + 1))
            ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
              refine htail_summable.tsum_le_tsum (fun m ↦ ?_) htail_bound_summable
              have hle1 : |(x (m + (K + 1)) : ℝ) - (y (m + (K + 1)) : ℝ)| ≤ 1 :=
                abs_unitInterval_sub_le_one _ _
              have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + (K + 1) + 1) := by positivity
              calc |(x (m + (K + 1)) : ℝ) - (y (m + (K + 1)) : ℝ)| /
                    (2 : ℝ) ^ (m + (K + 1) + 1)
                  ≤ 1 / (2 : ℝ) ^ (m + (K + 1) + 1) :=
                    div_le_div_of_nonneg_right hle1 hpow.le
                _ = (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
                  simp only [one_div, inv_pow, ← mul_inv, ← pow_add]
                  congr 2
                  omega
          _ = (1 / 2 : ℝ) ^ (K + 1) * ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) := tsum_mul_left
          _ = (1 / 2 : ℝ) ^ (K + 1) := by rw [tsum_half_pow_succ_eq_one, mul_one]
      have hpow_le : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ K := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
      have htail_lt :
          (∑' m : ℕ, |(x (m + (K + 1)) : ℝ) - (y (m + (K + 1)) : ℝ)| /
              (2 : ℝ) ^ (m + (K + 1) + 1)) < ε / 2 :=
        (htail.trans hpow_le).trans_lt hK
      linarith
    · refine isOpen_biInter_finset fun n _ ↦ isOpen_Iio.preimage ?_
      exact (((continuous_subtypeVal.comp (continuous_pseudoArcProj n)).sub continuous_const).abs)
    · simp only [W, mem_iInter, mem_preimage, mem_Iio, sub_self, abs_zero]
      intro _ _
      exact half_pos hε

/-- Compatible metric space structure on `TopologicalSpace.PseudoArc` whose underlying topology
is definitionally equal to `instTopologicalSpacePseudoArc`. -/
noncomputable instance instMetricSpacePseudoArc : MetricSpace PseudoArc :=
  MetricSpace.ofDistTopology pseudoArcDist pseudoArcDist_self pseudoArcDist_comm
    pseudoArcDist_triangle isOpen_iff_pseudoArcDist eq_of_pseudoArcDist_eq_zero

/-- Explicit series formula for `dist x y` on `PseudoArc`. -/
@[simp, grind =]
theorem pseudoArcDist_eq (x y : PseudoArc) :
    dist x y = ∑' n : ℕ, |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1) :=
  rfl

private noncomputable def prefixApprox (N : ℕ) (t : ℕ → unitInterval) : ℕ → unitInterval :=
  fun n ↦ if h : n ≤ N then pseudoArcSeq.bondingMap n N h (t N) else t n

private lemma continuous_prefixApprox (N : ℕ) : Continuous (prefixApprox N) := by
  refine continuous_pi fun n ↦ ?_
  by_cases hn : n ≤ N
  · have hfn : (fun t : ℕ → unitInterval ↦ prefixApprox N t n) =
        fun t ↦ pseudoArcSeq.bondingMap n N hn (t N) := by
      ext t
      simp [prefixApprox, hn]
    rw [hfn]
    exact (pseudoArcSeq.continuous_bondingMap continuous_pseudoArcSeq_bond hn).comp
      (continuous_apply N)
  · have hfn : (fun t : ℕ → unitInterval ↦ prefixApprox N t n) = fun t ↦ t n := by
      ext t
      simp [prefixApprox, hn]
    rw [hfn]
    exact continuous_apply n

private def prefixSlice (N : ℕ) : Set (ℕ → unitInterval) :=
  { x : ℕ → unitInterval | ∀ n < N, pseudoArcBond n (x (n + 1)) = x n }

private lemma prefixSlice_eq_range (N : ℕ) :
    prefixSlice N = range (prefixApprox N) := by
  ext x
  refine ⟨fun hx ↦ ⟨x, funext fun n ↦ ?_⟩, ?_⟩
  · by_cases hn : n ≤ N
    · simp only [prefixApprox, hn, ↓reduceDIte]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
      have hrev : ∀ (d : ℕ) {n : ℕ} (hnd : n + d = N),
          pseudoArcSeq.bondingMap n N (Nat.le_of_add_right_le hnd.le) (x N) = x n := by
        intro d
        induction d with
        | zero =>
          intro n hnd
          obtain rfl : n = N := by omega
          simp
        | succ d ih =>
          intro n hnd
          have hn1 : n + 1 ≤ N := by omega
          have hlt : n < N := by omega
          rw [← pseudoArcSeq.bondingMap_succ_left hn1 (x N), ih (by omega)]
          exact hx n hlt
      exact hrev d hd.symm
    · simp [prefixApprox, hn]
  · rintro ⟨t, rfl⟩ n hn
    have hn1 : n + 1 ≤ N := Nat.succ_le_of_lt hn
    have hle : n ≤ N := Nat.le_of_lt hn
    simp only [prefixApprox, hle, hn1, ↓reduceDIte]
    exact pseudoArcSeq.bondingMap_succ_left hn1 (t N)

private lemma isContinuum_prefixSlice (N : ℕ) : IsContinuum (prefixSlice N) := by
  rw [prefixSlice_eq_range N, ← image_univ]
  exact isContinuum_univ.image (continuous_prefixApprox N).continuousOn

/-- `PseudoArc` is connected. -/
instance instConnectedSpacePseudoArc : ConnectedSpace PseudoArc := by
  have hdir : Directed (· ⊇ ·) prefixSlice := fun m n ↦
    ⟨max m n, fun x hx k hk ↦ hx k (lt_of_lt_of_le hk (le_max_left m n)),
      fun x hx k hk ↦ hx k (lt_of_lt_of_le hk (le_max_right m n))⟩
  have hinter_cont : IsContinuum (⋂ N : ℕ, prefixSlice N) :=
    isContinuum_iInter_of_directed isContinuum_prefixSlice hdir
  have hrange : range (Subtype.val : PseudoArc → ℕ → unitInterval) = ⋂ N : ℕ, prefixSlice N := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact mem_iInter.mpr fun N n _ ↦ hy n
    · intro hx
      have hx' : ∀ N : ℕ, x ∈ prefixSlice N := mem_iInter.mp hx
      exact ⟨⟨x, fun n ↦ hx' (n + 1) n (Nat.lt_succ_self n)⟩, rfl⟩
  have himg_conn : IsConnected (range (Subtype.val : PseudoArc → ℕ → unitInterval)) := by
    rw [hrange]
    exact hinter_cont.isConnected
  have himg_eq :
      (Subtype.val : Topology.InverseLimit pseudoArcSeq → ℕ → unitInterval) '' univ =
        range (Subtype.val : PseudoArc → ℕ → unitInterval) := by
    ext x
    exact ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, trivial, hy⟩⟩
  have huniv_pre : IsPreconnected (univ : Set (Topology.InverseLimit pseudoArcSeq)) :=
    (Topology.InverseLimit.isInducing_val (C := pseudoArcSeq)).isPreconnected_image.mp
      (himg_eq.symm ▸ himg_conn.isPreconnected)
  exact connectedSpace_iff_univ.mpr ⟨⟨pseudoArcZero, mem_univ _⟩, huniv_pre⟩

/-- Every coordinate projection `pseudoArcProj n : PseudoArc → unitInterval` is surjective. -/
theorem surjective_pseudoArcProj (n : ℕ) : Function.Surjective (pseudoArcProj n) := by
  intro y
  have hord : OrdConnected (pseudoArcProj n '' univ) :=
    (isConnected_univ.isPreconnected.image (pseudoArcProj n)
      (continuous_pseudoArcProj n).continuousOn).ordConnected
  have h0 : (0 : unitInterval) ∈ pseudoArcProj n '' univ :=
    ⟨pseudoArcZero, mem_univ _, rfl⟩
  have h1 : (1 : unitInterval) ∈ pseudoArcProj n '' univ :=
    ⟨pseudoArcOne, mem_univ _, rfl⟩
  obtain ⟨x, -, hx⟩ := hord.out h0 h1 ⟨y.property.1, y.property.2⟩
  exact ⟨x, hx⟩

end MetricAndConnectedness

section HereditaryIndecomposability

private lemma exists_proj_disjoint_endpoints {A B : Set PseudoArc}
    (hA : IsContinuum A) (hB : IsContinuum B) {a b : PseudoArc}
    (haB : a ∉ B) (hbA : b ∉ A) :
    ∃ k : ℕ, (pseudoArcProj k a ∉ pseudoArcProj k '' B) ∧
      (pseudoArcProj k b ∉ pseudoArcProj k '' A) := by
  let U : ℕ → Set PseudoArc := fun n ↦ {y : PseudoArc | y n ≠ a n}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦
    isClosed_singleton.isOpen_compl.preimage (continuous_pseudoArcProj n)
  have hB_cov : B ⊆ ⋃ n : ℕ, U n := by
    intro y hyB
    by_contra hy_not
    simp only [mem_iUnion, not_exists, U, mem_ofPred_eq, not_not] at hy_not
    exact haB ((PseudoArc.ext hy_not) ▸ hyB)
  obtain ⟨t₁, ht₁⟩ := hB.isCompact.elim_finite_subcover U hU_open hB_cov
  let k₁ : ℕ := t₁.sup id
  have hk₁ : pseudoArcProj k₁ a ∉ pseudoArcProj k₁ '' B := by
    rintro ⟨y, hyB, hy_eq⟩
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp (ht₁ hyB)
    exact hym (by
      have hmk : m ≤ k₁ := Finset.le_sup (f := id) hm
      rw [← pseudoArcSeq_bondingMap_proj y hmk, ← pseudoArcSeq_bondingMap_proj a hmk]
      exact congrArg (pseudoArcSeq.bondingMap m k₁ hmk) hy_eq)
  let V : ℕ → Set PseudoArc := fun n ↦ {y : PseudoArc | y n ≠ b n}
  have hV_open : ∀ n, IsOpen (V n) := fun n ↦
    isClosed_singleton.isOpen_compl.preimage (continuous_pseudoArcProj n)
  have hA_cov : A ⊆ ⋃ n : ℕ, V n := by
    intro y hyA
    by_contra hy_not
    simp only [mem_iUnion, not_exists, V, mem_ofPred_eq, not_not] at hy_not
    exact hbA ((PseudoArc.ext hy_not) ▸ hyA)
  obtain ⟨t₂, ht₂⟩ := hA.isCompact.elim_finite_subcover V hV_open hA_cov
  let k₂ : ℕ := t₂.sup id
  have hk₂ : pseudoArcProj k₂ b ∉ pseudoArcProj k₂ '' A := by
    rintro ⟨y, hyA, hy_eq⟩
    obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp (ht₂ hyA)
    exact hym (by
      have hmk : m ≤ k₂ := Finset.le_sup (f := id) hm
      rw [← pseudoArcSeq_bondingMap_proj y hmk, ← pseudoArcSeq_bondingMap_proj b hmk]
      exact congrArg (pseudoArcSeq.bondingMap m k₂ hmk) hy_eq)
  let k : ℕ := max k₁ k₂
  refine ⟨k, ?_, ?_⟩
  · rintro ⟨y, hyB, hy_eq⟩
    apply hk₁
    refine ⟨y, hyB, ?_⟩
    dsimp only [pseudoArcProj_apply] at hy_eq ⊢
    rw [← pseudoArcSeq_bondingMap_proj y (le_max_left k₁ k₂),
      ← pseudoArcSeq_bondingMap_proj a (le_max_left k₁ k₂)]
    exact congrArg (pseudoArcSeq.bondingMap k₁ k (le_max_left k₁ k₂)) hy_eq
  · rintro ⟨y, hyA, hy_eq⟩
    apply hk₂
    refine ⟨y, hyA, ?_⟩
    dsimp only [pseudoArcProj_apply] at hy_eq ⊢
    rw [← pseudoArcSeq_bondingMap_proj y (le_max_right k₁ k₂),
      ← pseudoArcSeq_bondingMap_proj b (le_max_right k₁ k₂)]
    exact congrArg (pseudoArcSeq.bondingMap k₂ k (le_max_right k₁ k₂)) hy_eq

private lemma exists_sep_of_notMem_continua {A B : Set unitInterval}
    (hA : IsContinuum A) (hB : IsContinuum B) {x y : unitInterval}
    (hxA : x ∈ A) (hxB : x ∉ B) (hyB : y ∈ B) (hyA : y ∉ A) :
    ∃ ε > 0, (∀ s ∈ A, ε ≤ |(s : ℝ) - (y : ℝ)|) ∧ (∀ t ∈ B, ε ≤ |(t : ℝ) - (x : ℝ)|) := by
  obtain ⟨cA, dA, hcAdA, hAeq⟩ := hA.exists_eq_Icc
  obtain ⟨cB, dB, hcBdB, hBeq⟩ := hB.exists_eq_Icc
  have hxy : x ≠ y := fun h ↦ hyA (h ▸ hxA)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hx_lt_cB : x < cB := by
      by_contra hcB
      have hcB_le : cB ≤ x := not_lt.mp hcB
      have hy_le_dB : y ≤ dB := by
        have h := hyB; rw [hBeq] at h; exact h.2
      exact hxB (hBeq ▸ ⟨hcB_le, hlt.le.trans hy_le_dB⟩)
    have hdA_lt_y : dA < y := by
      by_contra hdA
      have hy_le_dA : y ≤ dA := not_lt.mp hdA
      have hcA_le_x : cA ≤ x := by
        have h := hxA; rw [hAeq] at h; exact h.1
      exact hyA (hAeq ▸ ⟨hcA_le_x.trans hlt.le, hy_le_dA⟩)
    let ε : ℝ := min ((cB : ℝ) - x) ((y : ℝ) - dA)
    have hε : 0 < ε := lt_min (sub_pos.mpr hx_lt_cB) (sub_pos.mpr hdA_lt_y)
    refine ⟨ε, hε, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hAeq] at hs
      have hle : (s : ℝ) ≤ dA := hs.2
      have hsub : (y : ℝ) - dA ≤ (y : ℝ) - s := sub_le_sub_left hle y
      rw [abs_sub_comm, abs_of_nonneg (by linarith [min_le_right ((cB : ℝ) - x) ((y : ℝ) - dA)])]
      exact (min_le_right _ _).trans hsub
    · rw [hBeq] at ht
      have hle : (cB : ℝ) ≤ t := ht.1
      have hsub : (cB : ℝ) - x ≤ (t : ℝ) - x := sub_le_sub_right hle x
      rw [abs_of_nonneg (by linarith [min_le_left ((cB : ℝ) - x) ((y : ℝ) - dA)])]
      exact (min_le_left _ _).trans hsub
  · have hdB_lt_x : dB < x := by
      by_contra hdB
      have hx_le_dB : x ≤ dB := not_lt.mp hdB
      have hcB_le_y : cB ≤ y := by
        have h := hyB; rw [hBeq] at h; exact h.1
      exact hxB (hBeq ▸ ⟨hcB_le_y.trans hgt.le, hx_le_dB⟩)
    have hy_lt_cA : y < cA := by
      by_contra hcA
      have hcA_le_y : cA ≤ y := not_lt.mp hcA
      have hx_le_dA : x ≤ dA := by
        have h := hxA; rw [hAeq] at h; exact h.2
      exact hyA (hAeq ▸ ⟨hcA_le_y, hgt.le.trans hx_le_dA⟩)
    let ε : ℝ := min ((x : ℝ) - dB) ((cA : ℝ) - y)
    have hε : 0 < ε := lt_min (sub_pos.mpr hdB_lt_x) (sub_pos.mpr hy_lt_cA)
    refine ⟨ε, hε, fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hAeq] at hs
      have hle : (cA : ℝ) ≤ s := hs.1
      have hsub : (cA : ℝ) - y ≤ (s : ℝ) - y := sub_le_sub_right hle y
      rw [abs_of_nonneg (by linarith [min_le_right ((x : ℝ) - dB) ((cA : ℝ) - y)])]
      exact (min_le_right _ _).trans hsub
    · rw [hBeq] at ht
      have hle : (t : ℝ) ≤ dB := ht.2
      have hsub : (x : ℝ) - dB ≤ (x : ℝ) - t := sub_le_sub_left hle x
      rw [abs_sub_comm, abs_of_nonneg (by linarith [min_le_left ((x : ℝ) - dB) ((cA : ℝ) - y)])]
      exact (min_le_left _ _).trans hsub

/-- Every nontrivial continuum `K ⊆ PseudoArc` is indecomposable as a topological subspace. -/
theorem isIndecomposable_of_isContinuum_nontrivial_pseudoArc {K : Set PseudoArc}
    (hK : IsContinuum K) (hnt : K.Nontrivial) : IsIndecomposable K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK.isConnected
  have : Nontrivial K :=
    let ⟨x, hx, y, hy, hxy⟩ := hnt
    ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩
  refine ⟨inferInstance, inferInstance, inferInstance, fun hdec ↦ ?_⟩
  obtain ⟨_, _, A', B', hA', hB', hA'_ne, hB'_ne, hcov'⟩ := isDecomposable_iff.mp hdec
  let A : Set PseudoArc := Subtype.val '' A'
  let B : Set PseudoArc := Subtype.val '' B'
  have hA : IsContinuum A := hA'.image continuous_subtypeVal.continuousOn
  have hB : IsContinuum B := hB'.image continuous_subtypeVal.continuousOn
  have hAK : A ⊆ K := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hBK : B ⊆ K := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hcov : A ∪ B = K := by
    ext x
    refine ⟨fun hx ↦ hx.elim (fun h ↦ hAK h) (fun h ↦ hBK h), fun hxK ↦ ?_⟩
    have hx' : (⟨x, hxK⟩ : K) ∈ A' ∪ B' := hcov'.symm ▸ mem_univ _
    rcases hx' with h | h
    · exact Or.inl ⟨⟨x, hxK⟩, h, rfl⟩
    · exact Or.inr ⟨⟨x, hxK⟩, h, rfl⟩
  have hA_ne : A ≠ K := by
    intro hAK_eq
    apply hA'_ne
    ext x
    simp only [mem_univ, iff_true]
    have hx : x.val ∈ A := hAK_eq.symm ▸ x.property
    obtain ⟨y, hyA', hyx⟩ := hx
    exact Subtype.ext hyx ▸ hyA'
  have hB_ne : B ≠ K := by
    intro hBK_eq
    apply hB'_ne
    ext x
    simp only [mem_univ, iff_true]
    have hx : x.val ∈ B := hBK_eq.symm ▸ x.property
    obtain ⟨y, hyB', hyx⟩ := hx
    exact Subtype.ext hyx ▸ hyB'
  obtain ⟨a, haK, haB⟩ : ∃ a ∈ K, a ∉ B := by
    by_contra hnot
    push Not at hnot
    exact hB_ne (Subset.antisymm hBK hnot)
  obtain ⟨b, hbK, hbA⟩ : ∃ b ∈ K, b ∉ A := by
    by_contra hnot
    push Not at hnot
    exact hA_ne (Subset.antisymm hAK hnot)
  have haA : a ∈ A := (hcov ▸ haK).resolve_right haB
  have hbB : b ∈ B := (hcov ▸ hbK).resolve_left hbA
  obtain ⟨k, hka_not_B, hkb_not_A⟩ :=
    exists_proj_disjoint_endpoints hA hB haB hbA
  have hpkA : IsContinuum (pseudoArcProj k '' A) :=
    hA.image (continuous_pseudoArcProj k).continuousOn
  have hpkB : IsContinuum (pseudoArcProj k '' B) :=
    hB.image (continuous_pseudoArcProj k).continuousOn
  obtain ⟨ε, hε, hsepA, hsepB⟩ :=
    exists_sep_of_notMem_continua hpkA hpkB (mem_image_of_mem _ haA) hka_not_B
      (mem_image_of_mem _ hbB) hkb_not_A
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hε
  let m : ℕ := max k M₀
  let n : ℕ := m + 1
  have hkm : k ≤ m := le_max_left k M₀
  have hkn : k ≤ n := Nat.le_succ_of_le hkm
  have hm_lt : 1 / ((m : ℝ) + 1) < ε := by
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((M₀ : ℝ) + 1) := by
      gcongr
      exact le_max_right k M₀
    exact hle.trans_lt hM₀
  have hcrook := isCrooked_pseudoArcSeq_bondingMap hkm
  let πA : Set unitInterval := pseudoArcProj n '' A
  let πB : Set unitInterval := pseudoArcProj n '' B
  let πK : Set unitInterval := pseudoArcProj n '' K
  have hπA_conn : IsConnected πA := (hA.image (continuous_pseudoArcProj n).continuousOn).isConnected
  have hπB_conn : IsConnected πB := (hB.image (continuous_pseudoArcProj n).continuousOn).isConnected
  have hπK_conn : IsConnected πK := (hK.image (continuous_pseudoArcProj n).continuousOn).isConnected
  have hπK_cov : πK = πA ∪ πB := by
    dsimp [πK, πA, πB]
    rw [← hcov, image_union]
  have hfn_a : pseudoArcSeq.bondingMap k n hkn (pseudoArcProj n a) = pseudoArcProj k a :=
    pseudoArcSeq_bondingMap_proj a hkn
  have hfn_b : pseudoArcSeq.bondingMap k n hkn (pseudoArcProj n b) = pseudoArcProj k b :=
    pseudoArcSeq_bondingMap_proj b hkn
  rcases le_total (pseudoArcProj n a) (pseudoArcProj n b) with hab | hba
  · obtain ⟨c, d, hac, hcd, hdb, hcb_lt, hda_lt⟩ := hcrook.2 hab
    have hcK : c ∈ πK := hπK_conn.isPreconnected.ordConnected.out
      (mem_image_of_mem _ haK) (mem_image_of_mem _ hbK) ⟨hac, hcd.trans hdb⟩
    have hdK : d ∈ πK := hπK_conn.isPreconnected.ordConnected.out
      (mem_image_of_mem _ haK) (mem_image_of_mem _ hbK) ⟨hac.trans hcd, hdb⟩
    have hc_not_A : c ∉ πA := by
      rintro ⟨y, hyA, rfl⟩
      have hky : pseudoArcSeq.bondingMap k n hkn (pseudoArcProj n y) = pseudoArcProj k y :=
        pseudoArcSeq_bondingMap_proj y hkn
      have hge := hsepA (pseudoArcProj k y) (mem_image_of_mem _ hyA)
      rw [← hky, ← hfn_b] at hge
      exact not_lt_of_ge hge (hcb_lt.trans hm_lt)
    have hd_not_B : d ∉ πB := by
      rintro ⟨y, hyB, rfl⟩
      have hky : pseudoArcSeq.bondingMap k n hkn (pseudoArcProj n y) = pseudoArcProj k y :=
        pseudoArcSeq_bondingMap_proj y hkn
      have hge := hsepB (pseudoArcProj k y) (mem_image_of_mem _ hyB)
      rw [← hky, ← hfn_a] at hge
      exact not_lt_of_ge hge (hda_lt.trans hm_lt)
    have hdA : d ∈ πA := (hπK_cov ▸ hdK).resolve_right hd_not_B
    exact hc_not_A (hπA_conn.isPreconnected.ordConnected.out
      (mem_image_of_mem _ haA) hdA ⟨hac, hcd⟩)
  · obtain ⟨c, d, hbc, hcd, hda, hca_lt, hdb_lt⟩ := hcrook.2 hba
    have hcK : c ∈ πK := hπK_conn.isPreconnected.ordConnected.out
      (mem_image_of_mem _ hbK) (mem_image_of_mem _ haK) ⟨hbc, hcd.trans hda⟩
    have hdK : d ∈ πK := hπK_conn.isPreconnected.ordConnected.out
      (mem_image_of_mem _ hbK) (mem_image_of_mem _ haK) ⟨hbc.trans hcd, hda⟩
    have hc_not_B : c ∉ πB := by
      rintro ⟨y, hyB, rfl⟩
      have hky : pseudoArcSeq.bondingMap k n hkn (pseudoArcProj n y) = pseudoArcProj k y :=
        pseudoArcSeq_bondingMap_proj y hkn
      have hge := hsepB (pseudoArcProj k y) (mem_image_of_mem _ hyB)
      rw [← hky, ← hfn_a] at hge
      exact not_lt_of_ge hge (hca_lt.trans hm_lt)
    have hd_not_A : d ∉ πA := by
      rintro ⟨y, hyA, rfl⟩
      have hky : pseudoArcSeq.bondingMap k n hkn (pseudoArcProj n y) = pseudoArcProj k y :=
        pseudoArcSeq_bondingMap_proj y hkn
      have hge := hsepA (pseudoArcProj k y) (mem_image_of_mem _ hyA)
      rw [← hky, ← hfn_b] at hge
      exact not_lt_of_ge hge (hdb_lt.trans hm_lt)
    have hdB : d ∈ πB := (hπK_cov ▸ hdK).resolve_left hd_not_A
    exact hc_not_B (hπB_conn.isPreconnected.ordConnected.out
      (mem_image_of_mem _ hbB) hdB ⟨hbc, hcd⟩)

/-- The pseudo-arc `TopologicalSpace.PseudoArc` is hereditarily indecomposable. -/
theorem isHereditarilyIndecomposable_pseudoArc : IsHereditarilyIndecomposable PseudoArc :=
  ⟨inferInstance, inferInstance, inferInstance,
    fun _ hK hnt ↦ isIndecomposable_of_isContinuum_nontrivial_pseudoArc hK hnt⟩

/-- The pseudo-arc `TopologicalSpace.PseudoArc` is indecomposable. -/
theorem isIndecomposable_pseudoArc : IsIndecomposable PseudoArc :=
  isHereditarilyIndecomposable_pseudoArc.isIndecomposable

/-- `PseudoArc` is arc-like (`Metric.IsArcLike`). -/
theorem isArcLike_pseudoArc : Metric.IsArcLike PseudoArc := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨pseudoArcProj k, hε, continuous_pseudoArcProj k, surjective_pseudoArcProj k, fun t ↦ ?_⟩
  refine ⟨isCompact_univ.isBounded.subset (subset_univ _), ?_⟩
  refine lt_of_le_of_lt
    (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_) hk
  have hxy_k : x k = y k := by
    have hxt : pseudoArcProj k x = t := hx
    have hyt : pseudoArcProj k y = t := hy
    exact hxt.trans hyt.symm
  have hxy_le : ∀ n ≤ k, x n = y n := fun n hn ↦ by
    rw [← pseudoArcSeq_bondingMap_proj x hn, ← pseudoArcSeq_bondingMap_proj y hn, hxy_k]
  have hsum_split : dist x y =
      (∑ n ∈ Finset.range (k + 1), |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1)) +
        ∑' m : ℕ, |(x (m + (k + 1)) : ℝ) - (y (m + (k + 1)) : ℝ)| /
          (2 : ℝ) ^ (m + (k + 1) + 1) := by
    rw [pseudoArcDist_eq, ← (summable_pseudoArcDist x y).sum_add_tsum_nat_add (k + 1)]
  have hhead_zero :
      (∑ n ∈ Finset.range (k + 1), |(x n : ℝ) - (y n : ℝ)| / (2 : ℝ) ^ (n + 1)) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [hxy_le n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), sub_self, abs_zero, zero_div]
  have htail_summable :
      Summable (fun m : ℕ ↦ |(x (m + (k + 1)) : ℝ) - (y (m + (k + 1)) : ℝ)| /
        (2 : ℝ) ^ (m + (k + 1) + 1)) :=
    (summable_nat_add_iff (k + 1)).mpr (summable_pseudoArcDist x y)
  have htail_bound_summable :
      Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (m + 1)) :=
    summable_half_pow_succ.mul_left _
  rw [hsum_split, hhead_zero, zero_add]
  calc (∑' m : ℕ, |(x (m + (k + 1)) : ℝ) - (y (m + (k + 1)) : ℝ)| /
        (2 : ℝ) ^ (m + (k + 1) + 1))
      ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
        refine htail_summable.tsum_le_tsum (fun m ↦ ?_) htail_bound_summable
        have hle1 : |(x (m + (k + 1)) : ℝ) - (y (m + (k + 1)) : ℝ)| ≤ 1 :=
          abs_unitInterval_sub_le_one _ _
        have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + (k + 1) + 1) := by positivity
        calc |(x (m + (k + 1)) : ℝ) - (y (m + (k + 1)) : ℝ)| /
              (2 : ℝ) ^ (m + (k + 1) + 1)
            ≤ 1 / (2 : ℝ) ^ (m + (k + 1) + 1) :=
              div_le_div_of_nonneg_right hle1 hpow.le
          _ = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
            simp only [one_div, inv_pow, ← mul_inv, ← pow_add]
            congr 2
            omega
    _ = (1 / 2 : ℝ) ^ (k + 1) * ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) := tsum_mul_left
    _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [tsum_half_pow_succ_eq_one, mul_one]
    _ ≤ (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]

/-- `PseudoArc` is not a topological arc. -/
theorem not_isTopologicalArc_pseudoArc : ¬ IsTopologicalArc PseudoArc :=
  isIndecomposable_pseudoArc.not_isTopologicalArc

/-- `PseudoArc` admits points `p, q` lying in distinct disjoint composants. -/
theorem exists_composant_ne_pseudoArc :
    ∃ p q : PseudoArc, composant p ≠ composant q ∧ Disjoint (composant p) (composant q) := by
  obtain ⟨p, q, hpq⟩ := isIndecomposable_pseudoArc.exists_composant_ne
  refine ⟨p, q, hpq, ?_⟩
  rw [isIndecomposable_pseudoArc.disjoint_composant_iff]
  intro hmem
  exact hpq (isIndecomposable_pseudoArc.composant_eq_iff.mpr (composant_symm hmem))

/-- Negative domain witness: `unitInterval` is not hereditarily indecomposable. -/
theorem not_isHereditarilyIndecomposable_unitInterval :
    ¬ IsHereditarilyIndecomposable unitInterval :=
  fun h ↦ not_isIndecomposable_unitInterval h.isIndecomposable

end HereditaryIndecomposability

end TopologicalSpace
