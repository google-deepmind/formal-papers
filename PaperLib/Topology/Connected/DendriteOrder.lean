module

public import PaperLib.Topology.Connected.Dendrite
public import PaperLib.Topology.Connected.TopologicalTree

import Mathlib.Order.Zorn
import TauCeti.Topology.Frontier

/-!
# Menger–Urysohn Order, Complementary Components, and Endpoints on Dendrites

This module develops the pointwise Menger–Urysohn order (`TopologicalSpace.mengerOrderLe`), the
classification of points on dendrites into endpoints (`TopologicalSpace.endPoints`), ordinary points
(`TopologicalSpace.ordinaryPoints`), and branch points (`TopologicalSpace.branchPoints`), the
complementary-component order formula, and the existence of endpoints in complementary components:

1. **Menger–Urysohn order and point classification**: `TopologicalSpace.mengerOrderLe`,
   `TopologicalSpace.ordinaryPoints`, compatibility with `TopologicalSpace.branchPoints`
   (`PaperLib.Topology.Connected.TopologicalGraph`), homeomorphism invariance, mutual
   disjointness, and partition of any dendrite into `endPoints X`, `ordinaryPoints X`, and
   `branchPoints X`.
2. **Complementary-component order formula on dendrites**: for any point `p` in a dendrite `X` and
   `n : ℕ`, `mengerOrderLe X p n ↔ (complComponents {p}).encard ≤ n`, yielding exact
   characterizations of `endPoints X` (`ord = 1`, equivalently `{p}ᶜ` connected),
   `ordinaryPoints X` (`ord = 2`), and `branchPoints X` (`ord ≥ 3`), as well as the fact that
   interior points of arcs are never endpoints.
3. **Endpoints in complementary components**: every component of `X \ P` (for a continuum `P ⊆ X`)
   contains an endpoint of `X` (proved via Zorn's lemma along root-to-point arcs), and every
   dendrite has at least two endpoints.
4. **Topological trees are dendrites**: `TopologicalSpace.IsTopologicalTree.isDendrite`, plus
   concrete evaluation of `ordinaryPoints` and `branchPoints` on `unitInterval`.

## Main declarations

- `TopologicalSpace.mengerOrderLe`, `TopologicalSpace.ordinaryPoints`: pointwise Menger–Urysohn
  order bound and set of ordinary points.
- `TopologicalSpace.IsDendrite.mengerOrderLe_iff_complComponents_encard_le`,
  `TopologicalSpace.IsDendrite.mem_endPoints_iff_isConnected_compl`,
  `TopologicalSpace.IsDendrite.mem_ordinaryPoints_iff_complComponents_encard_eq_two`,
  `TopologicalSpace.IsDendrite.mem_branchPoints_iff_three_le_complComponents_encard`:
  complementary-component characterizations of order on dendrites.
- `TopologicalSpace.IsDendrite.nonempty_inter_endPoints_connectedComponentIn_compl`,
  `TopologicalSpace.IsDendrite.two_le_encard_endPoints`: endpoints in complementary components.
- `TopologicalSpace.IsTopologicalTree.isDendrite`, `TopologicalSpace.ordinaryPoints_unitInterval`,
  `TopologicalSpace.branchPoints_unitInterval`: topological-tree bridge and interval witnesses.

## References

* Jorge M. Martínez-Montejano, Héctor Méndez, Yajaida N. Velázquez-Inzunza, *The hyperspace ω(f)
  when f is a transitive dendrite mapping*, arXiv:2502.02778 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace TopologicalSpace

open Function Set Topology

section OrderDefinitions

/-- A point `x : X` has Menger–Urysohn order at most `n : ℕ∞` (`mengerOrderLe X x n`) if every
neighborhood of `x` contains an open neighborhood `U` of `x` with `(frontier U).encard ≤ n`. -/
def mengerOrderLe (X : Type*) [TopologicalSpace X] (x : X) (n : ℕ∞) : Prop :=
  ∀ V ∈ 𝓝 x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ (frontier U).encard ≤ n

lemma mengerOrderLe_def (X : Type*) [TopologicalSpace X] (x : X) (n : ℕ∞) :
    mengerOrderLe X x n =
      (∀ V ∈ 𝓝 x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ (frontier U).encard ≤ n) :=
  (rfl)

/-- The set of ordinary points of `X`, i.e., points of Menger–Urysohn order `2`. -/
def ordinaryPoints (X : Type*) [TopologicalSpace X] : Set X :=
  {x : X | mengerOrderLe X x 2 ∧ ¬ mengerOrderLe X x 1}

lemma ordinaryPoints_def (X : Type*) [TopologicalSpace X] :
    ordinaryPoints X = {x : X | mengerOrderLe X x 2 ∧ ¬ mengerOrderLe X x 1} :=
  (rfl)

variable {X : Type*} [TopologicalSpace X]

@[simp, grind =]
lemma mengerOrderLe_iff {x : X} {n : ℕ∞} :
    mengerOrderLe X x n ↔
      ∀ V ∈ 𝓝 x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ (frontier U).encard ≤ n :=
  Iff.rfl

/-- Monotonicity of `mengerOrderLe` in the order bound. -/
lemma mengerOrderLe.mono {x : X} {m n : ℕ∞} (hmn : m ≤ n) (hx : mengerOrderLe X x m) :
    mengerOrderLe X x n := fun V hV ↦ by
  obtain ⟨U, hUo, hxU, hUV, hfr⟩ := hx V hV
  exact ⟨U, hUo, hxU, hUV, hfr.trans hmn⟩

@[simp, grind =]
lemma mem_ordinaryPoints_iff {x : X} :
    x ∈ ordinaryPoints X ↔ mengerOrderLe X x 2 ∧ ¬ mengerOrderLe X x 1 :=
  Iff.rfl

/-- Characterization of `TopologicalSpace.branchPoints` in terms of `mengerOrderLe`. -/
lemma mem_branchPoints_iff_not_mengerOrderLe_two {x : X} :
    x ∈ branchPoints X ↔ ¬ mengerOrderLe X x 2 :=
  Iff.rfl

lemma ordinaryPoints_disjoint_branchPoints :
    Disjoint (ordinaryPoints X) (branchPoints X) :=
  disjoint_left.mpr fun _ hxO hxB ↦ hxB hxO.1

lemma endPoints_subset_mengerOrderLe_one :
    endPoints X ⊆ {x : X | mengerOrderLe X x 1} := by
  intro x hx V hV
  obtain ⟨U, hUo, hxU, hUV, y, hfr⟩ := hx V hV
  exact ⟨U, hUo, hxU, hUV, by rw [hfr, encard_singleton]⟩

lemma endPoints_disjoint_ordinaryPoints : Disjoint (endPoints X) (ordinaryPoints X) :=
  disjoint_left.mpr fun _ hxE hxO ↦ hxO.2 (endPoints_subset_mengerOrderLe_one hxE)

lemma endPoints_disjoint_branchPoints :
    Disjoint (endPoints X) (branchPoints X) :=
  disjoint_left.mpr fun _ hxE hxB ↦
    hxB ((endPoints_subset_mengerOrderLe_one hxE).mono (by norm_num))

/-- In any dendrite `X`, `x ∈ endPoints X` if and only if `mengerOrderLe X x 1`. -/
theorem IsDendrite.mem_endPoints_iff_mengerOrderLe_one (hX : IsDendrite X) {x : X} :
    x ∈ endPoints X ↔ mengerOrderLe X x 1 := by
  refine ⟨fun hx ↦ endPoints_subset_mengerOrderLe_one hx, fun hx V hV ↦ ?_⟩
  have := hX.t2Space
  have := hX.connectedSpace
  have := hX.nontrivial
  obtain ⟨z, hzx⟩ := exists_ne x
  have hVz : V ∩ ({z}ᶜ : Set X) ∈ 𝓝 x :=
    Filter.inter_mem hV (isClosed_singleton.isOpen_compl.mem_nhds hzx.symm)
  obtain ⟨U, hUo, hxU, hUVz, hfr⟩ := hx _ hVz
  have hUne : U.Nonempty := ⟨x, hxU⟩
  have hUnuniv : U ≠ univ := fun hU ↦ (hUVz (hU ▸ mem_univ z)).2 rfl
  obtain ⟨y, hy⟩ := nonempty_frontier_iff.mpr ⟨hUne, hUnuniv⟩
  refine ⟨U, hUo, hxU, hUVz.trans inter_subset_left, y, ?_⟩
  have hsub : (frontier U).Subsingleton := Set.encard_le_one_iff_subsingleton.mp hfr
  exact hsub.eq_singleton_of_mem hy

/-- Every dendrite is partitioned into its endpoints, ordinary points, and branch points. -/
theorem IsDendrite.union_endPoints_ordinaryPoints_branchPoints (hX : IsDendrite X) :
    endPoints X ∪ ordinaryPoints X ∪ branchPoints X = Set.univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true, hX.mem_endPoints_iff_mengerOrderLe_one,
    mem_ordinaryPoints_iff, mem_branchPoints_iff_not_mengerOrderLe_two]
  by_cases h2 : mengerOrderLe X x 2
  · by_cases h1 : mengerOrderLe X x 1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
  · exact Or.inr h2

end OrderDefinitions

end TopologicalSpace

namespace Homeomorph

open _root_.Set TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphisms preserve Menger–Urysohn order bounds. -/
theorem mengerOrderLe_iff (e : X ≃ₜ Y) {x : X} {n : ℕ∞} :
    mengerOrderLe X x n ↔ mengerOrderLe Y (e x) n := by
  constructor
  · intro hx V hV
    obtain ⟨U, hUo, hxU, hUV, hfr⟩ := hx (e ⁻¹' V) (e.continuous.continuousAt hV)
    refine ⟨e '' U, e.isOpenMap U hUo, mem_image_of_mem e hxU, image_subset_iff.mpr hUV, ?_⟩
    rw [← e.image_frontier, e.injective.encard_image]
    exact hfr
  · intro hx V hV
    obtain ⟨U, hUo, hexU, hUV, hfr⟩ :=
      hx (e.symm ⁻¹' V) (e.symm.continuous.continuousAt (by simpa using hV))
    refine ⟨e.symm '' U, e.symm.isOpenMap U hUo, ⟨e x, hexU, e.symm_apply_apply x⟩,
      image_subset_iff.mpr hUV, ?_⟩
    rw [← e.symm.image_frontier, e.symm.injective.encard_image]
    exact hfr

theorem mem_ordinaryPoints_iff (e : X ≃ₜ Y) {x : X} :
    e x ∈ ordinaryPoints Y ↔ x ∈ ordinaryPoints X := by
  simp only [TopologicalSpace.mem_ordinaryPoints_iff, e.mengerOrderLe_iff]

theorem image_ordinaryPoints (e : X ≃ₜ Y) : e '' ordinaryPoints X = ordinaryPoints Y := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [e.injective.eq_iff, e.mem_ordinaryPoints_iff]

theorem mem_branchPoints_iff (e : X ≃ₜ Y) {x : X} :
    e x ∈ branchPoints Y ↔ x ∈ branchPoints X := by
  simp only [mem_branchPoints_iff_not_mengerOrderLe_two, e.mengerOrderLe_iff]

theorem image_branchPoints (e : X ≃ₜ Y) : e '' branchPoints X = branchPoints Y := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [e.injective.eq_iff, e.mem_branchPoints_iff]

end Homeomorph

namespace TopologicalSpace

open Function Set Topology

section ComplementaryComponentsAndOrder

variable {X : Type*} [TopologicalSpace X]

/-- In a dendrite `X`, for `p ≠ x`, `frontier (connectedComponentIn ({p}ᶜ) x) = {p}`. -/
theorem IsDendrite.frontier_connectedComponentIn_compl_singleton (hX : IsDendrite X)
    {p x : X} (hpx : p ≠ x) :
    frontier (connectedComponentIn ({p}ᶜ : Set X) x) = {p} := by
  have := hX.t2Space
  obtain ⟨a, ha, -⟩ := hX.existsUnique_mem_frontier_connectedComponentIn_compl
    isClosed_singleton (singleton_nonempty p) isPreconnected_singleton (q := x) hpx.symm
  have ha_mem : a ∈ frontier (connectedComponentIn ({p}ᶜ : Set X) x) := ha ▸ mem_singleton a
  have hsub := hX.first_hit_mem_frontier_connectedComponentIn_compl
    isClosed_singleton (q := x) hpx.symm ha_mem
  have hap : a ∈ ({p} : Set X) := (hsub.symm.subset (mem_singleton a)).2
  rw [mem_singleton_iff.mp hap] at ha
  exact ha

/-- For any dendrite `X` and component `C` of `X \ {p}`, `p ∈ closure C`. -/
lemma IsDendrite.mem_closure_complComponent (hX : IsDendrite X) {p : X} {C : Set X}
    (hC : C ∈ complComponents ({p} : Set X)) : p ∈ closure C := by
  obtain ⟨x, hx, rfl⟩ := mem_complComponents_iff.mp hC
  have hfr := hX.frontier_connectedComponentIn_compl_singleton (Ne.symm hx)
  exact frontier_subset_closure (by rw [hfr]; exact mem_singleton p)

/-- For any dendrite `X` and component `C` of `X \ {p}`, `closure C = C ∪ {p}`. -/
lemma IsDendrite.closure_complComponent_eq (hX : IsDendrite X) {p : X} {C : Set X}
    (hC : C ∈ complComponents ({p} : Set X)) : closure C = C ∪ {p} := by
  obtain ⟨x, hx, rfl⟩ := mem_complComponents_iff.mp hC
  have hfr := hX.frontier_connectedComponentIn_compl_singleton (Ne.symm hx)
  rw [closure_eq_self_union_frontier, hfr]

/-- Given `x ≠ p` and `y` in a dendrite `X`, `y` lies in the component of `x` in `X \ {p}` if and
only if `p ∉ dendriteArc x y`. -/
theorem IsDendrite.mem_connectedComponentIn_compl_singleton_iff (hX : IsDendrite X)
    {p x y : X} (hx : x ≠ p) :
    y ∈ connectedComponentIn ({p}ᶜ : Set X) x ↔ p ∉ dendriteArc x y := by
  constructor
  · intro hyC hp_arc
    have hsub := hX.dendriteArc_subset_of_isPreconnected
      (isPreconnected_connectedComponentIn (F := ({p}ᶜ : Set X)) (x := x))
      (mem_connectedComponentIn hx) hyC
    exact connectedComponentIn_subset ({p}ᶜ : Set X) x (hsub hp_arc) rfl
  · intro hp_not
    have harc_sub : dendriteArc x y ⊆ ({p}ᶜ : Set X) := fun z hz hzp ↦
      hp_not (hzp ▸ hz)
    have harc_comp : dendriteArc x y ⊆ connectedComponentIn ({p}ᶜ : Set X) x :=
      (hX.isContinuum_dendriteArc x y).isPreconnected.subset_connectedComponentIn
        (hX.fst_mem_dendriteArc x y) harc_sub
    exact harc_comp (hX.snd_mem_dendriteArc x y)

private lemma IsDendrite.exists_common_branch_point (hX : IsDendrite X) {p : X} {C : Set X}
    (hC : C ∈ complComponents ({p} : Set X)) {S : Finset X} (hS_ne : S.Nonempty)
    (hSC : ∀ y ∈ S, y ∈ C) :
    ∃ q ∈ C, ∀ y ∈ S, q ∈ dendriteArc p y := by
  have := hX.t2Space
  induction hS_ne using Finset.Nonempty.cons_induction with
  | singleton b =>
    refine ⟨b, hSC b (Finset.mem_singleton_self b), fun y hy ↦ ?_⟩
    rw [Finset.mem_singleton.mp hy]
    exact hX.snd_mem_dendriteArc p b
  | cons b T hbT hT_ne ih =>
    obtain ⟨q₁, hq₁C, hq₁T⟩ := ih fun y hy ↦ hSC y (Finset.mem_cons_of_mem hy)
    have hbC : b ∈ C := hSC b (Finset.mem_cons_self b T)
    obtain ⟨x₀, hx₀, rfl⟩ := mem_complComponents_iff.mp hC
    have hbp : b ≠ p := connectedComponentIn_subset _ _ hbC
    have hq₁p : q₁ ≠ p := connectedComponentIn_subset _ _ hq₁C
    have hnot_eq : (dendriteArc p b ∩ dendriteArc p q₁) ≠ {p} := by
      intro heq
      have hC_conn : IsConnected (connectedComponentIn ({p}ᶜ : Set X) x₀) :=
        isConnected_connectedComponentIn_iff.mpr hx₀
      have hbq_sub_C : dendriteArc b q₁ ⊆ connectedComponentIn ({p}ᶜ : Set X) x₀ :=
        hX.dendriteArc_subset_of_isPreconnected hC_conn.isPreconnected hbC hq₁C
      have hbq_sub_compl : dendriteArc b q₁ ⊆ ({p}ᶜ : Set X) :=
        hbq_sub_C.trans (connectedComponentIn_subset _ _)
      let U₁ : Set X := (dendriteArc p q₁)ᶜ
      let U₂ : Set X := (dendriteArc p b)ᶜ
      have hU₁ : IsOpen U₁ := (hX.isContinuum_dendriteArc p q₁).isClosed.isOpen_compl
      have hU₂ : IsOpen U₂ := (hX.isContinuum_dendriteArc p b).isClosed.isOpen_compl
      have hcov : dendriteArc b q₁ ⊆ U₁ ∪ U₂ := fun z hz ↦ by
        by_contra hnot
        simp only [U₁, U₂, mem_union, mem_compl_iff, not_or, not_not] at hnot
        have hz_eq : z = p := mem_singleton_iff.mp (heq.subset ⟨hnot.2, hnot.1⟩)
        exact hbq_sub_compl hz hz_eq
      have h1_ne : (dendriteArc b q₁ ∩ U₁).Nonempty := by
        refine ⟨b, hX.fst_mem_dendriteArc b q₁, fun hb_pq ↦ hbp ?_⟩
        exact mem_singleton_iff.mp (heq.subset ⟨hX.snd_mem_dendriteArc p b, hb_pq⟩)
      have h2_ne : (dendriteArc b q₁ ∩ U₂).Nonempty := by
        refine ⟨q₁, hX.snd_mem_dendriteArc b q₁, fun hq_pb ↦ hq₁p ?_⟩
        exact mem_singleton_iff.mp (heq.subset ⟨hq_pb, hX.snd_mem_dendriteArc p q₁⟩)
      obtain ⟨z, hz_bq, hzU₁, hzU₂⟩ :=
        (hX.isContinuum_dendriteArc b q₁).isPreconnected U₁ U₂ hU₁ hU₂ hcov h1_ne h2_ne
      have hpb_pq : IsPreconnected (dendriteArc p b ∪ dendriteArc p q₁) :=
        (hX.isContinuum_dendriteArc p b).isPreconnected.union p
          (hX.fst_mem_dendriteArc p b) (hX.fst_mem_dendriteArc p q₁)
          (hX.isContinuum_dendriteArc p q₁).isPreconnected
      have hbq_sub : dendriteArc b q₁ ⊆ dendriteArc p b ∪ dendriteArc p q₁ :=
        hX.dendriteArc_subset_of_isPreconnected hpb_pq
          (Or.inl (hX.snd_mem_dendriteArc p b)) (Or.inr (hX.snd_mem_dendriteArc p q₁))
      exact (hbq_sub hz_bq).elim hzU₂ hzU₁
    have hex_q : ((dendriteArc p b ∩ dendriteArc p q₁) \ {p}).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      exact hnot_eq (Subset.antisymm hempty
        (singleton_subset_iff.mpr ⟨hX.fst_mem_dendriteArc p b, hX.fst_mem_dendriteArc p q₁⟩))
    obtain ⟨q, ⟨hq_pb, hq_pq⟩, hqp⟩ := hex_q
    have hpb_sub : dendriteArc p b ⊆ connectedComponentIn ({p}ᶜ : Set X) x₀ ∪ {p} := by
      rw [← hX.closure_complComponent_eq (mem_complComponents_iff.mpr ⟨x₀, hx₀, rfl⟩)]
      exact hX.dendriteArc_subset_of_isPreconnected
        (isConnected_connectedComponentIn_iff.mpr hx₀).isPreconnected.closure
        (hX.mem_closure_complComponent (mem_complComponents_iff.mpr ⟨x₀, hx₀, rfl⟩))
        (subset_closure hbC)
    have hqC : q ∈ connectedComponentIn ({p}ᶜ : Set X) x₀ :=
      (hpb_sub hq_pb).elim id fun h ↦ absurd h hqp
    refine ⟨q, hqC, fun y hy ↦ ?_⟩
    rcases Finset.mem_cons.mp hy with rfl | hyT
    · exact hq_pb
    · exact hX.dendriteArc_subset_of_isPreconnected
        (hX.isContinuum_dendriteArc p y).isPreconnected
        (hX.fst_mem_dendriteArc p y) (hq₁T y hyT) hq_pq

/-- **Complementary-component order formula**: in a dendrite `X`, for any point `p : X` and
natural number `n : ℕ`, `mengerOrderLe X p n ↔ (complComponents ({p} : Set X)).encard ≤ n`. -/
theorem IsDendrite.mengerOrderLe_iff_complComponents_encard_le (hX : IsDendrite X)
    (p : X) (n : ℕ) :
    mengerOrderLe X p n ↔ (complComponents ({p} : Set X)).encard ≤ n := by
  have := hX.t2Space
  have := hX.locallyConnectedSpace
  constructor
  · intro hmenger
    by_contra hnot
    have hlt : (n : ℕ∞) < (complComponents ({p} : Set X)).encard := lt_of_not_ge hnot
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (complComponents ({p} : Set X)).encard := by
      simpa [Nat.cast_add, Nat.cast_one] using Order.add_one_le_of_lt hlt
    obtain ⟨T, hT_sub, hT_card⟩ := Set.exists_subset_encard_eq hle
    have hT_fin : T.Finite := Set.finite_of_encard_le_coe hT_card.le
    have hx_ex : ∀ C : T, ∃ x : X, x ∈ C.val := fun C ↦ by
      obtain ⟨y, hy, hyC⟩ := mem_complComponents_iff.mp (hT_sub C.property)
      exact ⟨y, hyC ▸ mem_connectedComponentIn hy⟩
    choose x hxC using hx_ex
    let V : Set X := (Set.range x)ᶜ
    have hV_open : IsOpen V := by
      have : Finite T := hT_fin.to_subtype
      exact (Set.finite_range x).isClosed.isOpen_compl
    have hpV : p ∈ V := by
      rintro ⟨C, hCx⟩
      obtain ⟨y, _, hCeq⟩ := mem_complComponents_iff.mp (hT_sub C.property)
      exact connectedComponentIn_subset ({p}ᶜ : Set X) y (hCeq ▸ hxC C) hCx
    obtain ⟨U, hUo, hpU, hUV, hfr⟩ := hmenger V (hV_open.mem_nhds hpV)
    have hb_ex : ∀ C : T, ∃ b : X, b ∈ C.val ∩ frontier U := fun C ↦ by
      obtain ⟨y, _, hCeq⟩ := mem_complComponents_iff.mp (hT_sub C.property)
      have hC_pre : IsPreconnected C.val := hCeq ▸ isPreconnected_connectedComponentIn
      have hp_cl : p ∈ closure C.val := hX.mem_closure_complComponent (hT_sub C.property)
      obtain ⟨u, huU, huC⟩ := mem_closure_iff.mp hp_cl U hUo hpU
      have hx_not_U : x C ∉ U := fun h ↦ hUV h (mem_range_self C)
      exact hC_pre.inter_frontier_nonempty ⟨u, huC, huU⟩ ⟨x C, hxC C, hx_not_U⟩
    choose b hbC hb_fr using hb_ex
    have hb_inj : Function.Injective b := fun C₁ C₂ h_eq ↦ by
      obtain ⟨y₁, _, hC₁⟩ := mem_complComponents_iff.mp (hT_sub C₁.property)
      obtain ⟨y₂, _, hC₂⟩ := mem_complComponents_iff.mp (hT_sub C₂.property)
      have h1 : b C₁ ∈ connectedComponentIn ({p}ᶜ : Set X) y₁ := hC₁ ▸ hbC C₁
      have h2 : b C₁ ∈ connectedComponentIn ({p}ᶜ : Set X) y₂ := h_eq.symm ▸ (hC₂ ▸ hbC C₂)
      exact Subtype.ext (hC₁.symm.trans ((connectedComponentIn_eq h1).trans
        ((connectedComponentIn_eq h2).symm.trans hC₂)))
    have hcard_le : ((n + 1 : ℕ) : ℕ∞) ≤ (frontier U).encard := by
      calc ((n + 1 : ℕ) : ℕ∞) = T.encard := hT_card.symm
        _ = (Subtype.val '' (univ : Set T)).encard := by simp
        _ = (univ : Set T).encard := Subtype.val_injective.encard_image univ
        _ = (Set.range b).encard := by
            rw [← image_univ]
            exact (hb_inj.encard_image univ).symm
        _ ≤ (frontier U).encard := encard_mono (range_subset_iff.mpr hb_fr)
    have hlt_contr : ((n + 1 : ℕ) : ℕ∞) ≤ n := hcard_le.trans hfr
    have : n + 1 ≤ n := by exact_mod_cast hlt_contr
    omega
  · intro hcard V hV
    obtain ⟨W, hWV, hWo, hpW⟩ := mem_nhds_iff.mp hV
    obtain ⟨V₀, hV₀o, hV₀c, hpV₀, hV₀_cl, hfrV₀_fin⟩ :=
      hX.exists_isOpen_isConnected_closure_subset_frontier_finite hWo hpW
    have hcc_fin : (complComponents ({p} : Set X)).Finite := Set.finite_of_encard_le_coe hcard
    let F_ne : Set (Set X) := {C ∈ complComponents ({p} : Set X) | (C ∩ frontier V₀).Nonempty}
    have hr_ex : ∀ C : F_ne,
        ∃ r : X, r ∈ C.val ∧ ∀ b ∈ C.val ∩ frontier V₀, r ∈ dendriteArc p b :=
      fun C ↦ by
        have hBC_fin : (C.val ∩ frontier V₀).Finite := hfrV₀_fin.subset inter_subset_right
        have hBC_ne : (hBC_fin.toFinset).Nonempty := hBC_fin.toFinset_nonempty.mpr C.property.2
        obtain ⟨r, hrC, hr_all⟩ := hX.exists_common_branch_point C.property.1 hBC_ne
          fun b hb ↦ (hBC_fin.mem_toFinset.mp hb).1
        exact ⟨r, hrC, fun b hb ↦ hr_all b (hBC_fin.mem_toFinset.mpr hb)⟩
    choose r hrC hr_arc using hr_ex
    let R : Set X := Set.range r
    have hR_fin : R.Finite := by
      have hF_fin : F_ne.Finite := hcc_fin.subset fun _ h ↦ h.1
      have : Finite F_ne := hF_fin.to_subtype
      exact Set.finite_range r
    have hR_closed : IsClosed R := hR_fin.isClosed
    have hp_not_R : p ∉ R := by
      rintro ⟨C, hCp⟩
      obtain ⟨y, _, hCeq⟩ := mem_complComponents_iff.mp C.property.1
      exact connectedComponentIn_subset ({p}ᶜ : Set X) y (hCeq ▸ hrC C) hCp
    let U : Set X := connectedComponentIn (Rᶜ) p
    have hUo : IsOpen U := hR_closed.isOpen_compl.connectedComponentIn
    have hpU : p ∈ U := mem_connectedComponentIn hp_not_R
    have hU_conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr hp_not_R
    have hfrU_sub : frontier U ⊆ R := by
      intro z hz
      rw [hUo.frontier_eq] at hz
      by_contra hzR
      have hcz_open : IsOpen (connectedComponentIn (Rᶜ) z) :=
        hR_closed.isOpen_compl.connectedComponentIn
      obtain ⟨w, hwz, hwU⟩ := mem_closure_iff.mp hz.1 _ hcz_open (mem_connectedComponentIn hzR)
      have hU_eq : connectedComponentIn (Rᶜ) z = U :=
        (connectedComponentIn_eq hwz).trans (connectedComponentIn_eq hwU).symm
      exact hz.2 (hU_eq ▸ mem_connectedComponentIn hzR)
    have hR_le : R.encard ≤ (complComponents ({p} : Set X)).encard := by
      calc R.encard = (r '' (univ : Set F_ne)).encard := by simp [R]
        _ ≤ (univ : Set F_ne).encard := encard_image_le r univ
        _ = (Subtype.val '' (univ : Set F_ne)).encard :=
            (Subtype.val_injective.encard_image univ).symm
        _ = F_ne.encard := by simp
        _ ≤ (complComponents ({p} : Set X)).encard := encard_mono fun _ h ↦ h.1
    have hUV₀ : U ⊆ V₀ := fun z hzU ↦ by
      by_cases hzp : z = p
      · exact hzp ▸ hpV₀
      · let C : Set X := connectedComponentIn ({p}ᶜ : Set X) z
        have hC_mem : C ∈ complComponents ({p} : Set X) :=
          mem_complComponents_iff.mpr ⟨z, hzp, rfl⟩
        have hzC : z ∈ C := mem_connectedComponentIn hzp
        by_cases hC_fr : (C ∩ frontier V₀).Nonempty
        · have hz_not_V₀ : z ∉ V₀ → False := fun hzV₀ ↦ by
            have harc := hX.isArcBetween_dendriteArc (Ne.symm hzp)
            obtain ⟨b, hb_arc, hb_fr⟩ := harc.isContinuum.isPreconnected.inter_frontier_nonempty
              ⟨p, hX.fst_mem_dendriteArc p z, hpV₀⟩ ⟨z, hX.snd_mem_dendriteArc p z, hzV₀⟩
            have hbp : b ≠ p := fun h ↦ by
              rw [hV₀o.frontier_eq] at hb_fr
              exact hb_fr.2 (h ▸ hpV₀)
            have harc_cl : dendriteArc p z ⊆ C ∪ {p} := by
              rw [← hX.closure_complComponent_eq hC_mem]
              exact hX.dendriteArc_subset_of_isPreconnected
                (isConnected_connectedComponentIn_iff.mpr hzp).isPreconnected.closure
                (hX.mem_closure_complComponent hC_mem) (subset_closure hzC)
            have hbC : b ∈ C := (harc_cl hb_arc).elim id fun h ↦ absurd h hbp
            let C' : F_ne := ⟨C, hC_mem, hC_fr⟩
            have hrb : r C' ∈ dendriteArc p b := hr_arc C' b ⟨hbC, hb_fr⟩
            have hpb_sub : dendriteArc p b ⊆ dendriteArc p z :=
              hX.dendriteArc_subset_of_isPreconnected
                (hX.isContinuum_dendriteArc p z).isPreconnected
                (hX.fst_mem_dendriteArc p z) hb_arc
            have hpz_sub : dendriteArc p z ⊆ U :=
              hX.dendriteArc_subset_of_isPreconnected hU_conn.isPreconnected hpU hzU
            exact connectedComponentIn_subset (Rᶜ) p (hpz_sub (hpb_sub hrb)) ⟨C', rfl⟩
          exact by_contra hz_not_V₀
        · have hC_disj : Disjoint C (frontier V₀) := disjoint_iff_inter_eq_empty.mpr
            (not_nonempty_iff_eq_empty.mp hC_fr)
          have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
          rcases hC_conn.subset_interior_or_subset_compl_closure hC_disj with hsub | hsub
          · exact interior_subset (hsub hzC)
          · obtain ⟨w, hwV₀, hwC⟩ := mem_closure_iff.mp (hX.mem_closure_complComponent hC_mem)
              V₀ hV₀o hpV₀
            exact False.elim (hsub hwC (subset_closure hwV₀))
    exact ⟨U, hUo, hpU, hUV₀.trans (subset_closure.trans (hV₀_cl.trans hWV)),
      (encard_mono hfrU_sub).trans (hR_le.trans hcard)⟩

/-- In a dendrite `X`, `p ∈ endPoints X` if and only if `(complComponents {p}).encard = 1`. -/
theorem IsDendrite.mem_endPoints_iff_complComponents_encard_eq_one (hX : IsDendrite X) (p : X) :
    p ∈ endPoints X ↔ (complComponents ({p} : Set X)).encard = 1 := by
  have := hX.nontrivial
  obtain ⟨q, hqp⟩ := exists_ne p
  have h1 : (1 : ℕ∞) ≤ (complComponents ({p} : Set X)).encard := by
    rw [one_le_encard_iff_nonempty]
    exact ⟨connectedComponentIn ({p}ᶜ : Set X) q, mem_complComponents_iff.mpr ⟨q, hqp, rfl⟩⟩
  rw [hX.mem_endPoints_iff_mengerOrderLe_one,
    show mengerOrderLe X p 1 ↔ (complComponents ({p} : Set X)).encard ≤ 1 by
      simpa using hX.mengerOrderLe_iff_complComponents_encard_le p 1]
  exact ⟨fun h ↦ le_antisymm h h1, fun h ↦ h.le⟩

/-- In a dendrite `X`, `p ∈ endPoints X` if and only if `{p}ᶜ` is connected. -/
theorem IsDendrite.mem_endPoints_iff_isConnected_compl (hX : IsDendrite X) (p : X) :
    p ∈ endPoints X ↔ IsConnected ({p}ᶜ : Set X) := by
  have := hX.nontrivial
  obtain ⟨q, hqp⟩ := exists_ne p
  rw [hX.mem_endPoints_iff_complComponents_encard_eq_one p]
  constructor
  · intro h1
    have hsub : (complComponents ({p} : Set X)).Subsingleton :=
      encard_le_one_iff_subsingleton.mp h1.le
    have hcov : ({p}ᶜ : Set X) = connectedComponentIn ({p}ᶜ : Set X) q := by
      refine Subset.antisymm (fun z hz ↦ ?_) (connectedComponentIn_subset _ _)
      have heq := hsub (mem_complComponents_iff.mpr ⟨z, hz, rfl⟩)
        (mem_complComponents_iff.mpr ⟨q, hqp, rfl⟩)
      exact heq ▸ mem_connectedComponentIn hz
    rw [hcov]
    exact isConnected_connectedComponentIn_iff.mpr hqp
  · intro hc
    have h_eq : complComponents ({p} : Set X) = {({p}ᶜ : Set X)} := by
      ext C
      rw [mem_complComponents_iff, mem_singleton_iff]
      refine ⟨?_, fun h ↦ ⟨q, hqp, ?_⟩⟩
      · rintro ⟨x, hx, rfl⟩
        exact Subset.antisymm (connectedComponentIn_subset _ _)
          (hc.isPreconnected.subset_connectedComponentIn hx Subset.rfl)
      · rw [h]
        exact Subset.antisymm (connectedComponentIn_subset _ _)
          (hc.isPreconnected.subset_connectedComponentIn hqp Subset.rfl)
    rw [h_eq, encard_singleton]

/-- In a dendrite `X`, `p ∈ ordinaryPoints X` if and only if `(complComponents {p}).encard = 2`. -/
theorem IsDendrite.mem_ordinaryPoints_iff_complComponents_encard_eq_two (hX : IsDendrite X)
    (p : X) :
    p ∈ ordinaryPoints X ↔ (complComponents ({p} : Set X)).encard = 2 := by
  rw [mem_ordinaryPoints_iff,
    show mengerOrderLe X p 2 ↔ (complComponents ({p} : Set X)).encard ≤ 2 by
      simpa using hX.mengerOrderLe_iff_complComponents_encard_le p 2,
    show mengerOrderLe X p 1 ↔ (complComponents ({p} : Set X)).encard ≤ 1 by
      simpa using hX.mengerOrderLe_iff_complComponents_encard_le p 1]
  constructor
  · rintro ⟨h2, h1⟩
    have hgt : (1 : ℕ∞) < (complComponents ({p} : Set X)).encard := lt_of_not_ge h1
    have hge : (2 : ℕ∞) ≤ (complComponents ({p} : Set X)).encard := by
      simpa [one_add_one_eq_two] using Order.add_one_le_of_lt hgt
    exact le_antisymm h2 hge
  · intro h2
    rw [h2]
    exact ⟨le_rfl, by norm_num⟩

/-- In a dendrite `X`, `p ∈ branchPoints X` if and only if
`3 ≤ (complComponents {p}).encard`. -/
theorem IsDendrite.mem_branchPoints_iff_three_le_complComponents_encard
    (hX : IsDendrite X) (p : X) :
    p ∈ branchPoints X ↔ (3 : ℕ∞) ≤ (complComponents ({p} : Set X)).encard := by
  rw [mem_branchPoints_iff_not_mengerOrderLe_two,
    show mengerOrderLe X p 2 ↔ (complComponents ({p} : Set X)).encard ≤ 2 by
      simpa using hX.mengerOrderLe_iff_complComponents_encard_le p 2]
  constructor
  · intro hnot
    have hgt : (2 : ℕ∞) < (complComponents ({p} : Set X)).encard := lt_of_not_ge hnot
    exact (show (3 : ℕ∞) = 2 + 1 by norm_num).trans_le (Order.add_one_le_of_lt hgt)
  · intro h3 h2
    have : (3 : ℕ∞) ≤ 2 := h3.trans h2
    norm_num at this

/-- Every interior point of an arc subset `A` in a `T₁` space is not an endpoint of `X`. -/
theorem mem_arcOpenInterior_notMem_endPoints [T1Space X] {A : Set X} (hA : IsArcSubset A)
    {c : X} (hc : c ∈ arcOpenInterior A) : c ∉ endPoints X := by
  obtain ⟨x, y, _, harc, hsub_end⟩ := hA.exists_isArcBetween
  have hcx : c ≠ x := fun h ↦ hc.2 (hsub_end ▸ h ▸ Or.inl rfl)
  have hcy : c ≠ y := fun h ↦ hc.2 (hsub_end ▸ h ▸ Or.inr rfl)
  obtain ⟨A₁, A₂, h₁, h₂, _, h_inter⟩ := harc.exists_split hc.1 hcx hcy
  exact notMem_endPoints_of_inter_eq_singleton h₁.isContinuum.isPreconnected
    h₂.isContinuum.isPreconnected h_inter ⟨x, h₁.fst_mem, hcx.symm⟩ ⟨y, h₂.snd_mem, hcy.symm⟩

end ComplementaryComponentsAndOrder

section EndpointsInComponents

variable {X : Type*} [TopologicalSpace X]

private lemma IsDendrite.dendriteArc_right_eq_iff (hX : IsDendrite X) {p₀ y z : X}
    (hy : y ∈ dendriteArc p₀ z) (hz : z ∈ dendriteArc p₀ y) : y = z := by
  have heq : dendriteArc p₀ y = dendriteArc p₀ z := by
    refine Subset.antisymm ?_ ?_
    · exact hX.dendriteArc_subset_of_isPreconnected
        (hX.isContinuum_dendriteArc p₀ z).isPreconnected (hX.fst_mem_dendriteArc p₀ z) hy
    · exact hX.dendriteArc_subset_of_isPreconnected
        (hX.isContinuum_dendriteArc p₀ y).isPreconnected (hX.fst_mem_dendriteArc p₀ y) hz
  by_cases hpy : p₀ = y
  · subst hpy
    rw [dendriteArc_self] at heq
    exact (mem_singleton_iff.mp (heq ▸ hX.snd_mem_dendriteArc p₀ z)).symm
  · have hpz : p₀ ≠ z := fun h ↦ by
      have h2 := hX.snd_mem_dendriteArc p₀ y
      rw [heq, ← h, dendriteArc_self] at h2
      exact hpy (mem_singleton_iff.mp h2).symm
    have h1 := (hX.isArcBetween_dendriteArc hpy).subEndPoints_eq
    have h2 := (hX.isArcBetween_dendriteArc hpz).subEndPoints_eq
    rw [heq] at h1
    have hmem : y ∈ ({p₀, z} : Set X) := h2 ▸ h1.symm ▸ Or.inr rfl
    rcases hmem with rfl | rfl
    · exact absurd rfl hpy
    · rfl

/-- For any dendrite `X`, continuum `P ⊆ X`, and `x ∈ Pᶜ`, the connected component
`connectedComponentIn Pᶜ x` meets `endPoints X`. -/
theorem IsDendrite.nonempty_inter_endPoints_connectedComponentIn_compl (hX : IsDendrite X)
    {P : Set X} (hP : IsContinuum P) {x : X} (hx : x ∈ Pᶜ) :
    (connectedComponentIn (Pᶜ) x ∩ endPoints X).Nonempty := by
  have := hX.compactSpace
  have := hX.t2Space
  have := hX.locallyConnectedSpace
  obtain ⟨p₀, hp₀⟩ := hP.nonempty
  let C : Set X := connectedComponentIn (Pᶜ) x
  have hC_sub : C ⊆ Pᶜ := connectedComponentIn_subset (Pᶜ) x
  let F : X → Set X := fun y ↦ (connectedComponentIn ({y}ᶜ : Set X) p₀)ᶜ
  have hF_closed : ∀ y : X, IsClosed (F y) := fun _ ↦
    isClosed_singleton.isOpen_compl.connectedComponentIn.isClosed_compl
  have hF_eq : ∀ y ∈ C, F y = {z : X | y ∈ dendriteArc p₀ z} := fun y hyC ↦ by
    have hyp : y ≠ p₀ := fun h ↦ hC_sub hyC (h ▸ hp₀)
    ext z
    simp only [F, mem_compl_iff, mem_ofPred_eq]
    by_cases hzy : z = y
    · subst hzy
      have h1 : z ∉ connectedComponentIn ({z}ᶜ : Set X) p₀ := fun hz ↦
        connectedComponentIn_subset ({z}ᶜ : Set X) p₀ hz rfl
      exact iff_of_true h1 (hX.snd_mem_dendriteArc p₀ z)
    · rw [hX.mem_connectedComponentIn_compl_singleton_iff hyp.symm, not_not]
  have hFy_conn : ∀ y ∈ C, IsConnected (F y) := fun y hyC ↦ by
    refine IsPathConnected.isConnected ⟨y, ?_, fun z hzF ↦ ?_⟩
    · rw [hF_eq y hyC]; exact hX.snd_mem_dendriteArc p₀ y
    · by_cases hzy : z = y
      · rw [hzy]
        exact JoinedIn.refl (by rw [hF_eq y hyC]; exact hX.snd_mem_dendriteArc p₀ y)
      · have harc := hX.isArcBetween_dendriteArc (Ne.symm hzy)
        have hsub : dendriteArc y z ⊆ F y := by
          intro w hw
          rw [hF_eq y hyC] at hzF ⊢
          by_cases hwy : w = y
          · exact hwy ▸ hX.snd_mem_dendriteArc p₀ y
          · by_contra hy_not_pw
            have hU_pre : IsPreconnected (dendriteArc p₀ w ∪ dendriteArc w z) :=
              (hX.isContinuum_dendriteArc p₀ w).isPreconnected.union w
                (hX.snd_mem_dendriteArc p₀ w) (hX.fst_mem_dendriteArc w z)
                (hX.isContinuum_dendriteArc w z).isPreconnected
            have hpz_sub : dendriteArc p₀ z ⊆ dendriteArc p₀ w ∪ dendriteArc w z :=
              hX.dendriteArc_subset_of_isPreconnected hU_pre
                (Or.inl (hX.fst_mem_dendriteArc p₀ w)) (Or.inr (hX.snd_mem_dendriteArc w z))
            have hy_wz : y ∈ dendriteArc w z := (hpz_sub hzF).elim
              (fun h ↦ absurd h hy_not_pw) id
            obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc
            obtain ⟨t, rfl⟩ := hrng ▸ hw
            have ht0 : (0 : unitInterval) < t :=
              unitInterval.pos_iff_ne_zero.mpr fun h ↦ hwy (h ▸ h0)
            have hteq : dendriteArc (f t) z = f '' Icc t 1 := by
              rcases eq_or_lt_of_le (unitInterval.le_one' : t ≤ 1) with ht1 | ht1
              · rw [ht1, Icc_self, image_singleton, h1, dendriteArc_self]
              · exact hX.dendriteArc_eq_of_isArcBetween (h1 ▸ IsArcBetween.subarc hf ht1)
            rw [hteq, mem_image] at hy_wz
            obtain ⟨s, hs, hfs⟩ := hy_wz
            have hs0 : s = 0 := hf.injective (hfs.trans h0.symm)
            exact (ht0.trans_le hs.1).ne' hs0
        obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc
        exact ⟨⟨⟨f, hf.continuous⟩, h0, h1⟩, fun t ↦ hsub (hrng ▸ mem_range_self t)⟩
  have hF_sub_C : ∀ y ∈ C, F y ⊆ C := fun y hyC ↦ by
    have hFy_Pc : F y ⊆ Pᶜ := fun z hzF hzP ↦ by
      rw [hF_eq y hyC] at hzF
      have hpz_P := hX.dendriteArc_subset_of_isPreconnected hP.isPreconnected hp₀ hzP hzF
      exact hC_sub hyC hpz_P
    change F y ⊆ connectedComponentIn (Pᶜ) x
    rw [connectedComponentIn_eq hyC]
    exact (hFy_conn y hyC).isPreconnected.subset_connectedComponentIn
      (by rw [hF_eq y hyC]; exact hX.snd_mem_dendriteArc p₀ y) hFy_Pc
  have hF_cont : ∀ y ∈ C, IsContinuum (F y) := fun y hyC ↦
    ⟨⟨y, by rw [hF_eq y hyC]; exact hX.snd_mem_dendriteArc p₀ y⟩,
      (hF_closed y).isCompact, (hFy_conn y hyC)⟩
  let 𝒮 : Set (Set X) := {A : Set X | ∃ z ∈ C, A = dendriteArc p₀ z}
  have h𝒮_chain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒮, ∀ s ∈ c, s ⊆ ub := by
    intro c hc𝒮 hchain ⟨s₀, hs₀⟩
    let S : Set X := {z ∈ C | dendriteArc p₀ z ∈ c}
    have hS_ne : S.Nonempty := by
      obtain ⟨z₀, hz₀C, rfl⟩ := hc𝒮 hs₀
      exact ⟨z₀, hz₀C, hs₀⟩
    have : Nonempty S := hS_ne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun y : S ↦ F y.val) := fun y₁ y₂ ↦ by
      rcases hchain.total y₁.property.2 y₂.property.2 with h12 | h21
      · refine ⟨y₂, fun z hz ↦ ?_, Subset.rfl⟩
        dsimp only at hz ⊢
        rw [hF_eq y₁.val y₁.property.1] at ⊢
        rw [hF_eq y₂.val y₂.property.1] at hz
        have hsub2 : dendriteArc p₀ y₂.val ⊆ dendriteArc p₀ z :=
          hX.dendriteArc_subset_of_isPreconnected
            (hX.isContinuum_dendriteArc p₀ z).isPreconnected (hX.fst_mem_dendriteArc p₀ z) hz
        exact hsub2 (h12 (hX.snd_mem_dendriteArc p₀ y₁.val))
      · refine ⟨y₁, Subset.rfl, fun z hz ↦ ?_⟩
        dsimp only at hz ⊢
        rw [hF_eq y₂.val y₂.property.1] at ⊢
        rw [hF_eq y₁.val y₁.property.1] at hz
        have hsub1 : dendriteArc p₀ y₁.val ⊆ dendriteArc p₀ z :=
          hX.dendriteArc_subset_of_isPreconnected
            (hX.isContinuum_dendriteArc p₀ z).isPreconnected (hX.fst_mem_dendriteArc p₀ z) hz
        exact hsub1 (h21 (hX.snd_mem_dendriteArc p₀ y₂.val))
    obtain ⟨z_star, hz_star⟩ := (isContinuum_iInter_of_directed
      (fun y : S ↦ hF_cont y.val y.property.1) hdir).nonempty
    obtain ⟨y₀, hy₀S⟩ := hS_ne
    have hzC : z_star ∈ C := hF_sub_C y₀ hy₀S.1 (mem_iInter.mp hz_star ⟨y₀, hy₀S⟩)
    refine ⟨dendriteArc p₀ z_star, ⟨z_star, hzC, rfl⟩, fun A hA ↦ ?_⟩
    obtain ⟨y, hyC, rfl⟩ := hc𝒮 hA
    have hy_in : y ∈ dendriteArc p₀ z_star := by
      have hz_Fy : z_star ∈ F y := mem_iInter.mp hz_star ⟨y, hyC, hA⟩
      rwa [hF_eq y hyC] at hz_Fy
    exact hX.dendriteArc_subset_of_isPreconnected
      (hX.isContinuum_dendriteArc p₀ z_star).isPreconnected
      (hX.fst_mem_dendriteArc p₀ z_star) hy_in
  obtain ⟨M, -, hM_max⟩ :=
    zorn_subset_nonempty 𝒮 h𝒮_chain (dendriteArc p₀ x) ⟨x, mem_connectedComponentIn hx, rfl⟩
  obtain ⟨e, heC, rfl⟩ := hM_max.prop
  refine ⟨e, heC, ?_⟩
  by_contra he_not_end
  have hnot_conn : ¬ IsConnected ({e}ᶜ : Set X) := fun hc ↦
    he_not_end ((hX.mem_endPoints_iff_isConnected_compl e).mpr hc)
  have hp₀e : p₀ ∈ ({e}ᶜ : Set X) := fun h ↦ hC_sub heC (h ▸ hp₀)
  have hex_z : ∃ z ∈ ({e}ᶜ : Set X), z ∉ connectedComponentIn ({e}ᶜ : Set X) p₀ := by
    by_contra hall
    push Not at hall
    have heq : ({e}ᶜ : Set X) = connectedComponentIn ({e}ᶜ : Set X) p₀ :=
      Subset.antisymm hall (connectedComponentIn_subset _ _)
    exact hnot_conn (heq ▸ isConnected_connectedComponentIn_iff.mpr hp₀e)
  obtain ⟨z, hze, hz_not⟩ := hex_z
  have hzFe : z ∈ F e := hz_not
  have hzC : z ∈ C := hF_sub_C e heC hzFe
  have he_arc_z : e ∈ dendriteArc p₀ z := by rwa [hF_eq e heC] at hzFe
  have hsub_ez : dendriteArc p₀ e ⊆ dendriteArc p₀ z :=
    hX.dendriteArc_subset_of_isPreconnected (hX.isContinuum_dendriteArc p₀ z).isPreconnected
      (hX.fst_mem_dendriteArc p₀ z) he_arc_z
  have hz_arc_e : z ∈ dendriteArc p₀ e :=
    (hM_max.le_of_ge ⟨z, hzC, rfl⟩ hsub_ez) (hX.snd_mem_dendriteArc p₀ z)
  exact hze (hX.dendriteArc_right_eq_iff he_arc_z hz_arc_e).symm

/-- Variant of `IsDendrite.nonempty_inter_endPoints_connectedComponentIn_compl` for a singleton
cut set `{p}`. -/
theorem IsDendrite.nonempty_inter_endPoints_compl_singleton (hX : IsDendrite X) {p x : X}
    (hx : x ≠ p) : (connectedComponentIn ({p}ᶜ : Set X) x ∩ endPoints X).Nonempty := by
  have := hX.t2Space
  exact hX.nonempty_inter_endPoints_connectedComponentIn_compl
    (isContinuum_iff.mpr ⟨singleton_nonempty p, isCompact_singleton, isConnected_singleton⟩) hx

/-- Every dendrite has at least two intrinsic endpoints. -/
theorem IsDendrite.two_le_encard_endPoints (hX : IsDendrite X) :
    (2 : ℕ∞) ≤ (endPoints X).encard := by
  have := hX.t2Space
  have := hX.nontrivial
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨e₁, he₁_comp, he₁_end⟩ := hX.nonempty_inter_endPoints_compl_singleton hxy.symm
  have he₁x : e₁ ≠ x := connectedComponentIn_subset ({x}ᶜ : Set X) y he₁_comp
  obtain ⟨e₂, he₂_comp, he₂_end⟩ := hX.nonempty_inter_endPoints_compl_singleton he₁x.symm
  have he₂e₁ : e₂ ≠ e₁ := connectedComponentIn_subset ({e₁}ᶜ : Set X) x he₂_comp
  calc (2 : ℕ∞) = ({e₁, e₂} : Set X).encard := (encard_pair he₂e₁.symm).symm
    _ ≤ (endPoints X).encard :=
      encard_mono (insert_subset he₁_end (singleton_subset_iff.mpr he₂_end))

end EndpointsInComponents

section TreeBridgeAndIntervalWitnesses

variable {X : Type*} [TopologicalSpace X]

/-- Every topological tree (`IsTopologicalTree`) is a dendrite (`IsDendrite`). -/
theorem IsTopologicalTree.isDendrite (hX : IsTopologicalTree X) : IsDendrite X := by
  have := hX.t2Space
  rw [isDendrite_iff]
  refine ⟨⟨hX.compactSpace, hX.connectedSpace, hX.locallyConnectedSpace,
    hX.metrizableSpace⟩, hX.nontrivial, fun C hC ↦ ?_⟩
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  obtain ⟨_, ⟨α₁, α₂, hα₁, hα₂, hne⟩, _⟩ := Path.exists_distinct_arcs_circle
  let φ : Circle → X := fun z ↦ (e.symm z).val
  have hφ_emb : Topology.IsEmbedding φ :=
    Topology.IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  let x₀ : X := φ 1
  let x₁ : X := φ (-1)
  have hne01 : x₀ ≠ x₁ := hφ_emb.injective.ne fun h ↦ by
    have := congrArg (fun z : Circle ↦ (z : ℂ).re) h
    norm_num at this
  let β₁ : Path x₀ x₁ := α₁.map hφ_emb.continuous
  let β₂ : Path x₀ x₁ := α₂.map hφ_emb.continuous
  have hβ₁_emb : Topology.IsEmbedding β₁ :=
    (β₁.continuous.isClosedEmbedding (hφ_emb.injective.comp hα₁)).isEmbedding
  have hβ₂_emb : Topology.IsEmbedding β₂ :=
    (β₂.continuous.isClosedEmbedding (hφ_emb.injective.comp hα₂)).isEmbedding
  have hA₁ : IsArcBetween (range β₁) x₀ x₁ :=
    isArcBetween_iff.mpr ⟨β₁, hβ₁_emb, rfl, β₁.source, β₁.target⟩
  have hA₂ : IsArcBetween (range β₂) x₀ x₁ :=
    isArcBetween_iff.mpr ⟨β₂, hβ₂_emb, rfl, β₂.source, β₂.target⟩
  have heq : range β₁ = range β₂ := hX.eq_of_isArcBetween hA₁ hA₂
  have heq_img : φ '' range α₁ = φ '' range α₂ := by
    simpa [β₁, β₂, Path.map_coe, range_comp] using heq
  exact hne (hφ_emb.injective.image_injective heq_img)

private lemma mengerOrderLe_unitInterval_two (t : unitInterval) :
    mengerOrderLe unitInterval t 2 := by
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let r : ℝ := min (ε / 2) (1 / 4)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  let a : ℝ := (t : ℝ) - r
  let b : ℝ := (t : ℝ) + r
  let U : Set unitInterval := {u : unitInterval | a < (u : ℝ) ∧ (u : ℝ) < b}
  have hUo : IsOpen U :=
    (isOpen_Ioi.preimage continuous_subtypeVal).inter
      (isOpen_Iio.preimage continuous_subtypeVal)
  have htU : t ∈ U := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hUV : U ⊆ V := fun u hu ↦ hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hr_le : r ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith [hu.1, hu.2])
  have hcl_U : closure U ⊆ {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) ≤ b} := by
    refine closure_minimal (fun u hu ↦ ⟨hu.1.le, hu.2.le⟩) ?_
    exact (isClosed_Ici.preimage continuous_subtypeVal).inter
      (isClosed_Iic.preimage continuous_subtypeVal)
  have hfr_img : (Subtype.val '' frontier U) ⊆ ({a, b} : Set ℝ) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hUo.frontier_eq] at hu
    have hle := hcl_U hu.1
    rcases eq_or_lt_of_le hle.1 with hau | hau
    · exact Or.inl hau.symm
    · rcases eq_or_lt_of_le hle.2 with hub | hub
      · exact Or.inr hub
      · exact absurd ⟨hau, hub⟩ hu.2
  have hfr_le : (frontier U).encard ≤ 2 := by
    calc (frontier U).encard = (Subtype.val '' frontier U).encard :=
          (Subtype.val_injective.encard_image (frontier U)).symm
      _ ≤ ({a, b} : Set ℝ).encard := encard_mono hfr_img
      _ ≤ ({b} : Set ℝ).encard + 1 := encard_insert_le {b} a
      _ = 2 := by rw [encard_singleton]; norm_num
  exact ⟨U, hUo, htU, hUV, hfr_le⟩

/-- The ordinary points of `unitInterval` are exactly `(0, 1)`. -/
theorem ordinaryPoints_unitInterval :
    ordinaryPoints unitInterval = Set.Ioo (0 : unitInterval) 1 := by
  ext t
  rw [mem_ordinaryPoints_iff, ← isDendrite_unitInterval.mem_endPoints_iff_mengerOrderLe_one,
    endPoints_unitInterval]
  refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun ht ↦ ⟨mengerOrderLe_unitInterval_two t, fun h ↦ ?_⟩⟩
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    exact ⟨unitInterval.pos_iff_ne_zero.mpr hnot.1, unitInterval.lt_one_iff_ne_one.mpr hnot.2⟩
  · rcases h with rfl | rfl
    · exact ht.1.ne' rfl
    · exact ht.2.ne rfl

/-- `unitInterval` has no branch points. -/
theorem branchPoints_unitInterval : branchPoints unitInterval = ∅ := by
  ext t
  simp only [mem_branchPoints_iff_not_mengerOrderLe_two, mem_empty_iff_false, iff_false, not_not]
  exact mengerOrderLe_unitInterval_two t

end TreeBridgeAndIntervalWitnesses

end TopologicalSpace
