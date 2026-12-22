module

public import PaperLib.Combinatorics.GraphMinor.VertexSplit
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import PaperLib.Probability.Independence.DependencyGraph

import PaperLib.Combinatorics.GraphMinor.FourCutNeighborhood
import PaperLib.Combinatorics.SimpleGraph.CyclePowerGraph
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Uncontractible Four-Connected Graphs and Martinov's Classification

This module proves Martinov's classification of finite 4-vertex-connected simple graphs with no
4-contractible edge as cycle squares `(SimpleGraph.cycleGraph n).graphPower 2` (`5 ≤ n`) and
line graphs of finite cyclically 4-connected 3-regular simple graphs, together with a
second-contractible-edge theorem when a distinguished edge joins two vertices of degree at least `5`
whose combined neighborhood outside the edge has cardinality at least `6`.

## Main results

* `exists_contractEdge_isVertexConnected_four_of_not_cyclePower_not_lineGraph`:
  every finite 4-vertex-connected simple graph not isomorphic to
  `(SimpleGraph.cycleGraph n).graphPower 2` (`5 ≤ n`) nor to `R.lineGraph` for any finite
  cyclically 4-connected 3-regular simple graph `R` admits an edge `s(x, y)` whose contraction
  `G.contractEdge s(x, y)` is 4-vertex-connected.
* `exists_contractEdge_isVertexConnected_four_ne_of_ncard_neighborSet_ge_five`:
  if `G` is a finite 4-vertex-connected simple graph and `G.Adj u v` satisfies
  `5 ≤ (G.neighborSet u).ncard`, `5 ≤ (G.neighborSet v).ncard`, and
  `6 ≤ ((G.neighborSet u ∪ G.neighborSet v) \ {u, v}).ncard`, then `G` admits an edge
  `s(x, y) ≠ s(u, v)` whose contraction `G.contractEdge s(x, y)` is 4-vertex-connected.

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.GraphMinor

/-! ### 1. Cycle-Square Reconstruction and Common Degree-4 Neighbors -/

section CycleSquare

variable {V : Type*} [Fintype V]

private lemma exists_max_nat_le {n : ℕ} {P : ℕ → Prop} (h1 : P 1) (hle : ∀ k, P k → k ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ P m ∧ ¬ P (m + 1) := by
  classical
  have hn1 : 1 ≤ n := hle 1 h1
  let q : ℕ → Prop := fun d ↦ d ≤ n - 1 ∧ P (n - d)
  have hq : ∃ d, q d := ⟨n - 1, le_rfl, by rw [Nat.sub_sub_self hn1]; exact h1⟩
  let d₀ := Nat.find hq; obtain ⟨hd₀, hPd⟩ := Nat.find_spec hq
  refine ⟨n - d₀, by omega, by omega, hPd, fun hsucc ↦ ?_⟩
  have hmn : n - d₀ + 1 ≤ n := hle _ hsucc
  refine Nat.find_min hq (by omega : d₀ - 1 < d₀) ⟨by omega, ?_⟩
  rwa [show n - (d₀ - 1) = n - d₀ + 1 by omega]

private lemma iso_cyclePower_of_twoRegular_square {G B : SimpleGraph V}
    [DecidableRel B.Adj] (hV6 : 6 ≤ Fintype.card V) (hconn : B.Connected)
    (hB2 : ∀ x : V, (B.neighborFinset x).card = 2)
    (hsq : ∀ x y : V, G.Adj x y ↔ B.Adj x y ∨ (x ≠ y ∧ ∃ z, B.Adj x z ∧ B.Adj z y)) :
    Nonempty (G ≃g (SimpleGraph.cycleGraph (Fintype.card V)).graphPower 2) := by
  classical
  let IsPath : ℕ → Prop := fun k ↦ ∃ (_ : 1 ≤ k) (f : Fin k → V),
    Function.Injective f ∧ ∀ i : ℕ, (hi : i + 1 < k) → B.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨m, hm1, _, ⟨_, f, hf_inj, hf_adj⟩, hm_max⟩ := exists_max_nat_le (n := Fintype.card V)
    (P := IsPath) ⟨le_rfl, fun _ ↦ v₀, fun a b _ ↦ Subsingleton.elim a b, fun _ hi ↦ by omega⟩
    fun k ⟨_, g, hg, _⟩ ↦ by simpa using Fintype.card_le_of_injective g hg
  have hmem_range_of_adj0 : ∀ u : V, B.Adj u (f ⟨0, hm1⟩) → u ∈ Set.range f := by
    intro u hu; by_contra hu_not; apply hm_max
    let g : Fin (m + 1) → V := fun j ↦ if _hj : j.val = 0 then u else f ⟨j.val - 1, by omega⟩
    refine ⟨by omega, g, fun a b hab ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only [g] at hab; split_ifs at hab with ha hb hb
      · exact Fin.ext (ha.trans hb.symm)
      · exact (hu_not ⟨_, hab.symm⟩).elim
      · exact (hu_not ⟨_, hab⟩).elim
      · have hv := congrArg Fin.val (hf_inj hab); dsimp only at hv
        exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    · by_cases hi0 : i = 0
      · subst hi0; simp [g, hu]
      · have h1 : i ≠ 0 := hi0; have h2 : i + 1 ≠ 0 := by omega
        simp only [g, h1, h2, ↓reduceDIte]
        convert hf_adj (i - 1) (by omega) using 2; exact Fin.ext (by dsimp only; omega)
  obtain ⟨u₁, u₂, hu₁, hu₂, hu12⟩ := Finset.one_lt_card_iff.mp
    (by rw [hB2]; decide : 1 < (B.neighborFinset (f ⟨0, hm1⟩)).card)
  obtain ⟨idx₁, rfl⟩ := hmem_range_of_adj0 u₁ ((B.mem_neighborFinset _ _).mp hu₁).symm
  obtain ⟨idx₂, rfl⟩ := hmem_range_of_adj0 u₂ ((B.mem_neighborFinset _ _).mp hu₂).symm
  have hidx1_ne0 : idx₁.val ≠ 0 := fun h ↦
    ((B.mem_neighborFinset _ _).mp hu₁).ne (congrArg f (Fin.ext (by dsimp only; exact h.symm)))
  have hidx2_ne0 : idx₂.val ≠ 0 := fun h ↦
    ((B.mem_neighborFinset _ _).mp hu₂).ne (congrArg f (Fin.ext (by dsimp only; exact h.symm)))
  have hidx12_ne : idx₁.val ≠ idx₂.val := fun h ↦ hu12 (congrArg f (Fin.ext h))
  obtain ⟨idx, hidx2, hadj_close⟩ : ∃ idx : Fin m, 2 ≤ idx.val ∧ B.Adj (f ⟨0, hm1⟩) (f idx) :=
    if h1 : 2 ≤ idx₁.val then ⟨idx₁, h1, (B.mem_neighborFinset _ _).mp hu₁⟩
    else ⟨idx₂, by omega, (B.mem_neighborFinset _ _).mp hu₂⟩
  have hm3 : 3 ≤ m := by have := idx.isLt; omega
  have hidx_last : idx.val = m - 1 := by
    by_contra hne; have hlt : idx.val + 1 < m := by have := idx.isLt; omega
    let s3 : Finset V := {f ⟨0, hm1⟩, f ⟨idx.val - 1, by omega⟩, f ⟨idx.val + 1, hlt⟩}
    have hs3_sub : s3 ⊆ B.neighborFinset (f idx) := fun w hw ↦ by
      simp only [s3, Finset.mem_insert, Finset.mem_singleton] at hw; rw [B.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact hadj_close.symm
      · convert (hf_adj (idx.val - 1) (by omega)).symm using 2; exact Fin.ext (by dsimp; omega)
      · exact hf_adj idx.val hlt
    have ne01 : f ⟨0, hm1⟩ ≠ f ⟨idx.val - 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val (hf_inj h); dsimp at hv; omega
    have ne02 : f ⟨0, hm1⟩ ≠ f ⟨idx.val + 1, hlt⟩ := fun h ↦ by
      have hv := congrArg Fin.val (hf_inj h); dsimp at hv; omega
    have ne12 : f ⟨idx.val - 1, by omega⟩ ≠ f ⟨idx.val + 1, hlt⟩ := fun h ↦ by
      have hv := congrArg Fin.val (hf_inj h); dsimp at hv; omega
    have hle := Finset.card_le_card hs3_sub
    rw [Finset.card_insert_of_notMem (by simp [ne01, ne02]), Finset.card_pair ne12,
      hB2 (f idx)] at hle; omega
  have hadj_end : B.Adj (f ⟨m - 1, by omega⟩) (f ⟨0, hm1⟩) := by
    convert hadj_close.symm using 2; exact Fin.ext hidx_last.symm
  have hadj_succ : ∀ i : Fin m, B.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ hm1⟩) := fun i ↦ by
    by_cases hi : i.val + 1 < m
    · convert hf_adj i.val hi using 2; exact Fin.ext (Nat.mod_eq_of_lt hi)
    · have him : i.val = m - 1 := by have := i.isLt; omega
      have hmod : (i.val + 1) % m = 0 := by rw [show i.val + 1 = m by omega, Nat.mod_self]
      convert hadj_end using 2 <;> [exact Fin.ext him; exact Fin.ext hmod]
  have hprev_mod : ∀ i : Fin m, (i.val + m - 1) % m = if i.val = 0 then m - 1 else i.val - 1 :=
      fun i ↦ by
    split_ifs with hi0
    · rw [hi0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have hprev_succ : ∀ i : Fin m, ((i.val + m - 1) % m + 1) % m = i.val := fun i ↦ by
    rw [hprev_mod i]; split_ifs with hi0
    · rw [hi0, show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  have hB_nbhd : ∀ i : Fin m, B.neighborFinset (f i) =
      {f ⟨(i.val + 1) % m, Nat.mod_lt _ hm1⟩, f ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm1⟩} :=
          fun i ↦ by
    let i_next : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm1⟩
    let i_prev : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm1⟩
    have hadj_p : B.Adj (f i) (f i_prev) := by
      convert (hadj_succ i_prev).symm using 2; exact Fin.ext (hprev_succ i).symm
    have hne_np : f i_next ≠ f i_prev := fun h ↦ by
      have hv := congrArg Fin.val (hf_inj h)
      dsimp only [i_next, i_prev] at hv; rw [hprev_mod i] at hv
      by_cases h1 : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1] at hv; split_ifs at hv <;> omega
      · have hi_lt := i.isLt; rw [show i.val + 1 = m by omega, Nat.mod_self] at hv
        split_ifs at hv <;> omega
    have hsub : ({f i_next, f i_prev} : Finset V) ⊆ B.neighborFinset (f i) := fun w hw ↦ by
      rw [B.mem_neighborFinset]
      exact (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hadj_succ i)
        fun h ↦ Finset.mem_singleton.mp h ▸ hadj_p
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hB2 (f i), Finset.card_pair hne_np])).symm
  have hm_eq : m = Fintype.card V := by
    have hle := Fintype.card_le_of_injective f hf_inj; rw [Fintype.card_fin] at hle
    by_contra hne
    let Im : Finset V := Finset.univ.image f
    have hIm_card : Im.card = m := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hne_sdiff : (Finset.univ \ Im).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      intro hsub; have hc := Finset.card_le_card hsub; rw [Finset.card_univ, hIm_card] at hc; omega
    obtain ⟨y, hy⟩ := hne_sdiff; obtain ⟨p⟩ := hconn.preconnected (f ⟨0, hm1⟩) y
    have hwalk : ∀ {a b : V} (_ : B.Walk a b), a ∈ Im → b ∈ Im := by
      intro a b q ha; induction q with
      | nil => exact ha
      | @cons u w _ hadj _ ih =>
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        have hw : w ∈ B.neighborFinset (f i) := (B.mem_neighborFinset _ _).mpr hadj
        rw [hB_nbhd i] at hw
        exact ih ((Finset.mem_insert.mp hw).elim
          (fun h ↦ h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
          fun h ↦ Finset.mem_singleton.mp h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
    exact (Finset.mem_sdiff.mp hy).2 (hwalk p (Finset.mem_image_of_mem f (Finset.mem_univ _)))
  subst hm_eq
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin _⟩
  have hB_iff : ∀ i j : Fin (Fintype.card V), B.Adj (f i) (f j) ↔
      j.val = (i.val + 1) % Fintype.card V ∨ i.val = (j.val + 1) % Fintype.card V := fun i j ↦ by
    rw [← B.mem_neighborFinset, hB_nbhd i, Finset.mem_insert, Finset.mem_singleton,
      hf_inj.eq_iff, hf_inj.eq_iff, Fin.ext_iff, Fin.ext_iff]
    dsimp only
    refine or_congr Iff.rfl ⟨fun h ↦ h ▸ (hprev_succ i).symm, fun h ↦ ?_⟩
    rw [h]
    by_cases hj : j.val + 1 < Fintype.card V
    · rw [Nat.mod_eq_of_lt hj, show j.val + 1 + Fintype.card V - 1 =
        j.val + Fintype.card V by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hj_eq : j.val = Fintype.card V - 1 := by have := j.isLt; omega
      rw [show j.val + 1 = Fintype.card V by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega), hj_eq]
  have heqv : ∀ k, (Equiv.ofBijective f hf_bij).symm (f k) = k := fun k ↦
    (Equiv.ofBijective f hf_bij).symm_apply_eq.mpr rfl
  refine ⟨{ toEquiv := (Equiv.ofBijective f hf_bij).symm, map_rel_iff' := fun {x y} ↦ ?_ }⟩
  obtain ⟨i, rfl⟩ := hf_bij.2 x; obtain ⟨j, rfl⟩ := hf_bij.2 y
  change ((SimpleGraph.cycleGraph _).graphPower 2).Adj ((Equiv.ofBijective f hf_bij).symm (f i))
    ((Equiv.ofBijective f hf_bij).symm (f j)) ↔ G.Adj (f i) (f j)
  rw [heqv i, heqv j, hsq, PaperLib.SimpleGraph.cyclePowerGraph_adj]
  have hmod_eq : ∀ a : Fin (Fintype.card V), ∀ s : ℕ,
      (a.val ≡ s [MOD Fintype.card V]) ↔ a.val = s % Fintype.card V := fun a s ↦ by
    change a.val % _ = s % _ ↔ _; rw [Nat.mod_eq_of_lt a.isLt]
  have hIcc : ∀ P : ℕ → Prop, (∃ s ∈ Finset.Icc 1 2, P s) ↔ P 1 ∨ P 2 := fun P ↦
    ⟨fun ⟨s, hs, hP⟩ ↦ by
      rw [Finset.mem_Icc] at hs
      rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl <;> [exact Or.inl hP; exact Or.inr hP],
     fun h ↦ h.elim (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, ·⟩)
       (⟨2, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, ·⟩)⟩
  rw [hIcc, hmod_eq, hmod_eq, hmod_eq, hmod_eq, hB_iff]
  constructor
  · rintro ⟨hij, (h1 | h2)⟩
    · exact Or.inl h1
    · refine Or.inr ⟨hf_inj.ne hij, ?_⟩
      rcases h2 with hj2 | hi2
      · refine ⟨f ⟨(i.val + 1) % _, Nat.mod_lt _ hm1⟩, (hB_iff _ _).mpr (Or.inl rfl),
          (hB_iff _ _).mpr (Or.inl ?_)⟩
        dsimp only; rw [hj2, Nat.mod_add_mod]
      · refine ⟨f ⟨(j.val + 1) % _, Nat.mod_lt _ hm1⟩, (hB_iff _ _).mpr (Or.inr ?_),
          (hB_iff _ _).mpr (Or.inr rfl)⟩
        dsimp only; rw [hi2, Nat.mod_add_mod]
  · rintro (h1 | ⟨hne_f, z, hxz, hzy⟩)
    · exact ⟨fun h ↦ ((hB_iff i j).mpr h1).ne (congrArg f h), Or.inl h1⟩
    · obtain ⟨k, rfl⟩ := hf_bij.2 z; rw [hB_iff] at hxz hzy
      have hne_ij : i.val ≠ j.val := fun h ↦ hne_f (congrArg f (Fin.ext h))
      refine ⟨hf_inj.ne_iff.mp hne_f, ?_⟩
      rcases hxz with hki | hik <;> rcases hzy with hjk | hkj
      · right; left; rw [hjk, hki, Nat.mod_add_mod]
      · exfalso; apply hne_ij
        have hi_lt := i.isLt; have hj_lt := j.isLt; have hij_mod := hki.symm.trans hkj
        by_cases hi1 : i.val + 1 < Fintype.card V <;> by_cases hj1 : j.val + 1 < Fintype.card V
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hij_mod; omega
        · rw [Nat.mod_eq_of_lt hi1, show j.val + 1 = Fintype.card V by omega,
            Nat.mod_self] at hij_mod; omega
        · rw [show i.val + 1 = Fintype.card V by omega, Nat.mod_self,
            Nat.mod_eq_of_lt hj1] at hij_mod; omega
        · omega
      · exact (hne_ij (hik.trans hjk.symm)).elim
      · right; right; rw [hik, hkj, Nat.mod_add_mod]


end CycleSquare

section FinsetHelpers

variable {V : Type*} [DecidableEq V]

private lemma card_triple_le (a b c : V) : ({a, b, c} : Finset V).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)

private lemma quad_subset {a b c d : V} {S : Finset V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) : ({a, b, c, d} : Finset V) ⊆ S := by
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

private lemma quad_pairwise_ne_of_card_four {p₁ p₂ p₃ p₄ : V}
    (h : ({p₁, p₂, p₃, p₄} : Finset V).card = 4) :
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ := by
  have c2 := card_triple_le p₂ p₃ p₄
  have c3 := Finset.card_insert_le p₃ ({p₄} : Finset V)
  have hp1 : p₁ ∉ ({p₂, p₃, p₄} : Finset V) := fun hm ↦ by
    rw [Finset.insert_eq_of_mem hm] at h; omega
  have hp2 : p₂ ∉ ({p₃, p₄} : Finset V) := fun hm ↦ by
    rw [Finset.card_insert_of_notMem hp1, Finset.insert_eq_of_mem hm] at h
    simp only [Finset.card_singleton] at c3; omega
  have hp3 : p₃ ∉ ({p₄} : Finset V) := fun hm ↦ by
    rw [Finset.card_insert_of_notMem hp1, Finset.card_insert_of_notMem hp2,
      Finset.insert_eq_of_mem hm, Finset.card_singleton] at h; omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hp3; tauto

private lemma eq_quad_of_mem_card_four {S : Finset V} (hcard : S.card = 4) {p₁ p₂ p₃ p₄ : V}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S) (hp₄ : p₄ ∈ S)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) : S = {p₁, p₂, p₃, p₄} := by
  have hq4 : ({p₁, p₂, p₃, p₄} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  exact (Finset.eq_of_subset_of_card_le (quad_subset hp₁ hp₂ hp₃ hp₄) (by omega)).symm

end FinsetHelpers

section UncontractibleCore

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma iso_cyclePower_of_isP4At {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4) (hV6 : 6 ≤ Fintype.card V)
    (hcut4 : ∀ z ∈ degFourFinset G, ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T)
    {z₀ q₁ q₂ q₃ q₄ : V} (hz₀ : z₀ ∈ degFourFinset G) (hp4₀ : IsP4At G z₀ q₁ q₂ q₃ q₄) :
    Nonempty (G ≃g (SimpleGraph.cycleGraph (Fintype.card V)).graphPower 2) := by
  classical
  have hall_P4 := forall_isP4At_of_isP4At h4 hcut4 hz₀ hp4₀
  have hconnG : G.Connected := h4.connected (by decide)
  let B : SimpleGraph V := {
    Adj := fun x y ↦ ∃ a c d, IsP4At G x a y c d
    symm := ⟨fun x y ⟨a, c, d, h⟩ ↦
      let ⟨_, q, hq⟩ := p4_step_neighbor h4 hcut4 (hall_P4 x).1 h; ⟨c, a, q, hq.rev⟩⟩
    loopless := ⟨fun x ⟨_, _, _, h⟩ ↦
      ((G.mem_neighborFinset x x).mp ((isP4At_iff.mp h).1 ▸ by simp)).ne rfl⟩
  }
  have hB_nbhd : ∀ {x p₁ p₂ p₃ p₄ : V}, IsP4At G x p₁ p₂ p₃ p₄ →
      B.neighborFinset x = {p₂, p₃} := by
    intro x p₁ p₂ p₃ p₄ hp4
    have hp4' := isP4At_iff.mp hp4
    ext w; rw [B.mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, c, d, hw⟩
      have hw' := isP4At_iff.mp hw
      have hcard4 : (G.neighborFinset x).card = 4 := by
        rw [G.card_neighborFinset_eq_degree]; exact mem_degFourFinset_iff.mp (hall_P4 x).1
      obtain ⟨_, hac_ne, _, _, _, _⟩ :=
        quad_pairwise_ne_of_card_four (hw'.1 ▸ hcard4)
      have hend_not : ∀ {e m o₁ o₂ : V}, G.neighborFinset x = {e, m, o₁, o₂} →
          ¬ G.Adj e o₁ → ¬ G.Adj e o₂ → w = e → False := by
        intro e m o₁ o₂ hNx hno1 hno2 hwe
        have huniq : ∀ {u : V}, u ∈ G.neighborFinset x → G.Adj e u → u = m := fun {u} hu heu ↦ by
          rw [hNx] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact (heu.ne rfl).elim
          · rfl
          · exact (hno1 heu).elim
          · exact (hno2 heu).elim
        exact hac_ne ((huniq (hw'.1 ▸ by simp) (hwe ▸ hw'.2.1.symm)).trans
          (huniq (hw'.1 ▸ by simp) (hwe ▸ hw'.2.2.1)).symm)
      have hwN : w ∈ ({p₁, p₂, p₃, p₄} : Finset V) := hp4'.1 ▸ hw'.1 ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
      rcases hwN with hw1 | hw2 | hw3 | hw4
      · exact (hend_not hp4'.1 hp4'.2.2.2.2.1 hp4'.2.2.2.2.2.2 hw1).elim
      · exact Or.inl hw2
      · exact Or.inr hw3
      · have hrev := isP4At_iff.mp hp4.rev
        exact (hend_not hrev.1 hrev.2.2.2.2.1 hrev.2.2.2.2.2.2 hw4).elim
    · rintro (h2 | h3)
      · rw [h2]; exact ⟨p₁, p₃, p₄, hp4⟩
      · rw [h3]; exact ⟨p₄, p₂, p₁, hp4.rev⟩
  have hB2 : ∀ x : V, (B.neighborFinset x).card = 2 := fun x ↦ by
    obtain ⟨_, p₁, p₂, p₃, p₄, hp4⟩ := hall_P4 x
    rw [hB_nbhd hp4, Finset.card_pair (isP4At_iff.mp hp4).2.2.1.ne]
  have hsq : ∀ x y : V, G.Adj x y ↔ B.Adj x y ∨ (x ≠ y ∧ ∃ z, B.Adj x z ∧ B.Adj z y) := by
    intro x y
    obtain ⟨hx_d4, p₁, p₂, p₃, p₄, hp4⟩ := hall_P4 x
    have hp4' := isP4At_iff.mp hp4
    obtain ⟨_, q, hp4_2⟩ := p4_step_neighbor h4 hcut4 hx_d4 hp4
    obtain ⟨_, r, hp4_3⟩ := p4_step_neighbor h4 hcut4 hx_d4 hp4.rev
    refine ⟨fun hxy ↦ ?_, fun h ↦ ?_⟩
    · have hy : y ∈ ({p₁, p₂, p₃, p₄} : Finset V) := hp4'.1 ▸ (G.mem_neighborFinset x y).mpr hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy1 | hy2 | hy3 | hy4
      · rw [hy1] at hxy ⊢; exact Or.inr ⟨hxy.ne, p₂, ⟨p₁, p₃, p₄, hp4⟩, ⟨q, x, p₃, hp4_2⟩⟩
      · rw [hy2]; exact Or.inl ⟨p₁, p₃, p₄, hp4⟩
      · rw [hy3]; exact Or.inl ⟨p₄, p₂, p₁, hp4.rev⟩
      · rw [hy4] at hxy ⊢; exact Or.inr ⟨hxy.ne, p₃, ⟨p₄, p₂, p₁, hp4.rev⟩, ⟨r, x, p₂, hp4_3⟩⟩
    · rcases h with ⟨a, c, d, hB⟩ | ⟨hne, z, hBxz, hBzy⟩
      · exact (G.mem_neighborFinset x y).mp ((isP4At_iff.mp hB).1 ▸ by simp)
      · rcases Finset.mem_insert.mp (hB_nbhd hp4 ▸ (B.mem_neighborFinset x z).mpr hBxz) with
          hz2 | hz'
        · rw [hz2] at hBzy
          rcases Finset.mem_insert.mp (hB_nbhd hp4_2 ▸ (B.mem_neighborFinset p₂ y).mpr hBzy) with
            hy1 | hyx
          · rw [hy1]; exact (G.mem_neighborFinset x p₁).mp (hp4'.1 ▸ by simp)
          · exact (hne (Finset.mem_singleton.mp hyx).symm).elim
        · rw [Finset.mem_singleton.mp hz'] at hBzy
          rcases Finset.mem_insert.mp (hB_nbhd hp4_3 ▸ (B.mem_neighborFinset p₃ y).mpr hBzy) with
            hy4 | hyx
          · rw [hy4]; exact (G.mem_neighborFinset x p₄).mp (hp4'.1 ▸ by simp)
          · exact (hne (Finset.mem_singleton.mp hyx).symm).elim
  have hconnB : B.Connected := by
    rw [SimpleGraph.connected_iff]; refine ⟨fun u w ↦ ?_, ⟨z₀⟩⟩
    obtain ⟨p⟩ := hconnG.preconnected u w; induction p with
    | nil => exact .refl _
    | @cons a b _ hadj _ ih =>
      rcases (hsq a b).mp hadj with hB | ⟨_, _, h1, h2⟩
      · exact hB.reachable.trans ih
      · exact h1.reachable.trans (h2.reachable.trans ih)
  exact iso_cyclePower_of_twoRegular_square hV6 hconnB hB2 hsq

private lemma exists_common_degFour_of_max_deg_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : G.IsVertexConnected 4) {U₀ : Finset V}
    (hU_not : ∀ u ∈ U₀, u ∉ degFourFinset G)
    (hside : ∀ C : FourCut G, (C.A \ U₀).Nonempty)
    (hcut : ∀ x y : V, G.Adj x y → ¬ ({x, y} : Finset V) ⊆ U₀ →
      ∃ C : FourCut G, x ∈ C.T ∧ y ∈ C.T)
    (hmax1 : ∀ z ∈ degFourFinset G, ∀ a b c : V,
      G.Adj z a → G.Adj z b → G.Adj z c → G.Adj b a → G.Adj b c → a = c)
    {x y : V} (hxy : G.Adj x y) (hnotU : ¬ ({x, y} : Finset V) ⊆ U₀) :
    ∃ z ∈ degFourFinset G, G.Adj z x ∧ G.Adj z y := by
  by_contra hno_xy
  let Bad : V → V → Prop := fun u v ↦
    ¬ ({u, v} : Finset V) ⊆ U₀ ∧ ¬ ∃ z ∈ degFourFinset G, G.Adj z u ∧ G.Adj z v
  obtain ⟨C_init, hxT, hyT⟩ := hcut x y hxy hnotU
  obtain ⟨C, ⟨x₀, hx₀, y₀, hy₀, hxy₀, hbad₀⟩, hmin⟩ :=
    exists_min_fourCut (P := fun C' : FourCut G ↦ ∃ u ∈ C'.T, ∃ v ∈ C'.T, G.Adj u v ∧ Bad u v)
      ⟨C_init, x, hxT, y, hyT, hxy, hnotU, hno_xy⟩
  have hm2_le : 2 ≤ C.A.card := by
    have hp := C.nonempty_A.card_pos; by_contra! hlt
    have h1 : C.A.card = 1 := by omega
    obtain ⟨z, hzA⟩ := C.nonempty_A
    have hNz := C.neighborFinset_of_card_A_eq_one h4 h1 hzA
    have hz_deg : G.degree z = 4 := by
      rw [← G.card_neighborFinset_eq_degree, hNz, C.card_T]
    exact hbad₀.2 ⟨z, mem_degFourFinset_iff.mpr hz_deg,
      C.adj_of_card_A_eq_one h4 h1 hzA hx₀, C.adj_of_card_A_eq_one h4 h1 hzA hy₀⟩
  have hconnA : (G.induce (C.A : Set V)).Connected :=
    C.connected_induce_A_of_min fun C' hT ↦
      hmin C' ⟨x₀, hT ▸ hx₀, y₀, hT ▸ hy₀, hxy₀, hbad₀⟩
  by_cases hm2 : C.A.card = 2
  · obtain ⟨a₁, ha₁_sd⟩ := hside C
    obtain ⟨ha₁A, ha₁_notU⟩ := Finset.mem_sdiff.mp ha₁_sd
    have herase1 : (C.A.erase a₁).card = 1 := by rw [Finset.card_erase_of_mem ha₁A]; omega
    obtain ⟨a₂, ha₂_eq⟩ := Finset.card_eq_one.mp herase1
    obtain ⟨ha₁₂_ne, ha₂A⟩ :=
      Finset.mem_erase.mp (ha₂_eq ▸ Finset.mem_singleton_self a₂)
    have hCA_eq : C.A = {a₁, a₂} := by
      rw [← Finset.insert_erase ha₁A, ha₂_eq]
    obtain ⟨p⟩ := hconnA.preconnected ⟨a₁, ha₁A⟩ ⟨a₂, ha₂A⟩
    have ha₁a₂ : G.Adj a₁ a₂ := by
      cases p with
      | nil => exact (ha₁₂_ne.symm rfl).elim
      | @cons _ w _ hadj _ =>
        have hne_w : a₁ ≠ w.val := SimpleGraph.Adj.ne (G := G) hadj
        have hw_mem : w.val ∈ ({a₁, a₂} : Finset V) := hCA_eq ▸ Finset.mem_coe.mp w.property
        rcases Finset.mem_insert.mp hw_mem with hw1 | hw2
        · exact (hne_w hw1.symm).elim
        · have hw2' : w.val = a₂ := Finset.mem_singleton.mp hw2
          exact hw2' ▸ hadj
    have hnb_split : ∀ {u v : V}, C.A = {u, v} → G.Adj u v →
        (G.neighborFinset u).card = (G.neighborFinset u ∩ C.T).card + 1 := fun {u v} hCA huv ↦ by
      have hv_not : v ∉ G.neighborFinset u ∩ C.T := fun hm ↦
        Finset.disjoint_left.mp C.disj_AT (hCA ▸ by simp) (Finset.mem_inter.mp hm).2
      have heq : G.neighborFinset u = insert v (G.neighborFinset u ∩ C.T) := by
        ext w; simp only [Finset.mem_insert, Finset.mem_inter, G.mem_neighborFinset]
        refine ⟨fun huw ↦ ?_, fun h ↦ h.elim (fun hwv ↦ hwv ▸ huv) And.left⟩
        rcases Finset.mem_union.mp (C.adj_mem_union_T (hCA ▸ by simp) huw) with hwA | hwT
        · rcases Finset.mem_insert.mp (hCA ▸ hwA) with rfl | hwv
          · exact (huw.ne rfl).elim
          · exact Or.inl (Finset.mem_singleton.mp hwv)
        · exact Or.inr ⟨huw, hwT⟩
      exact (congrArg Finset.card heq).trans (Finset.card_insert_of_notMem hv_not)
    have ha₁_deg4 : 4 ≤ (G.neighborFinset a₁).card := by
      rw [G.card_neighborFinset_eq_degree]; exact h4.le_degree a₁
    have ha₂_deg4 : 4 ≤ (G.neighborFinset a₂).card := by
      rw [G.card_neighborFinset_eq_degree]; exact h4.le_degree a₂
    have ha₁T_3 : 3 ≤ (G.neighborFinset a₁ ∩ C.T).card := by
      have := hnb_split hCA_eq ha₁a₂; omega
    have hCA_swap : C.A = {a₂, a₁} := by
      rw [hCA_eq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have ha₂_not_d4 : a₂ ∉ degFourFinset G := fun ha₂_d4 ↦ by
      have ha₂T_3 : (G.neighborFinset a₂ ∩ C.T).card = 3 := by
        have hdeg4 : (G.neighborFinset a₂).card = 4 := by
          rw [G.card_neighborFinset_eq_degree]; exact mem_degFourFinset_iff.mp ha₂_d4
        have hs := hnb_split hCA_swap ha₁a₂.symm; omega
      let S₁ := G.neighborFinset a₁ ∩ C.T; let S₂ := G.neighborFinset a₂ ∩ C.T
      have hU_le : (S₁ ∪ S₂).card ≤ 4 := C.card_T ▸ Finset.card_le_card
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hI_2 : 1 < (S₁ ∩ S₂).card := by
        have hsum := Finset.card_union_add_card_inter S₁ S₂
        dsimp only [S₁, S₂] at hsum hU_le ⊢; omega
      obtain ⟨t₁, t₂, ht₁, ht₂, ht₁₂_ne⟩ := Finset.one_lt_card_iff.mp hI_2
      exact ht₁₂_ne (hmax1 a₂ ha₂_d4 t₁ a₁ t₂
        ((G.mem_neighborFinset a₂ t₁).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ht₁).2).1)
        ha₁a₂.symm
        ((G.mem_neighborFinset a₂ t₂).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ht₂).2).1)
        ((G.mem_neighborFinset a₁ t₁).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ht₁).1).1)
        ((G.mem_neighborFinset a₁ t₂).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ht₂).1).1))
    have ha₂_neq4 : (G.neighborFinset a₂).card ≠ 4 := fun h4_eq ↦ by
      rw [G.card_neighborFinset_eq_degree] at h4_eq
      exact ha₂_not_d4 (mem_degFourFinset_iff.mpr h4_eq)
    have ha₂T_eq : G.neighborFinset a₂ ∩ C.T = C.T := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right
      (by have := hnb_split hCA_swap ha₁a₂.symm; rw [C.card_T]; omega)
    have ha₂_allT : ∀ t ∈ C.T, G.Adj a₂ t := fun t ht ↦
      (G.mem_neighborFinset a₂ t).mp (Finset.mem_inter.mp (ha₂T_eq.symm ▸ ht)).1
    obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a₁ ∩ C.T).card)
    have ha₁t₁ : G.Adj a₁ t₁ := (G.mem_neighborFinset a₁ t₁).mp (Finset.mem_inter.mp ht₁).1
    have ht₁T : t₁ ∈ C.T := (Finset.mem_inter.mp ht₁).2
    have hnotU_a₁t₁ : ¬ ({a₁, t₁} : Finset V) ⊆ U₀ := fun h ↦
      ha₁_notU (h (Finset.mem_insert_self a₁ {t₁}))
    have hcom_a₁t₁ : ∃ z ∈ degFourFinset G, G.Adj z a₁ ∧ G.Adj z t₁ := by
      by_contra hnc
      exact not_badEdge_touching_min_fourCut h4 rfl hmin hx₀ hy₀ hxy₀ hbad₀
        ha₁A (Finset.mem_union_right _ ht₁T) (Or.inl ⟨ht₁T, hm2_le⟩) ha₁t₁
        ⟨hnotU_a₁t₁, hnc⟩ (hcut a₁ t₁ ha₁t₁ hnotU_a₁t₁)
    obtain ⟨z, hz_d4, hza₁, hzt₁⟩ := hcom_a₁t₁
    have hzT : z ∈ C.T := by
      rcases Finset.mem_union.mp (C.adj_mem_union_T ha₁A hza₁.symm) with hzA | hzT
      · rcases Finset.mem_insert.mp (hCA_eq ▸ hzA) with rfl | hza₂
        · exact (hza₁.ne rfl).elim
        · exact (ha₂_not_d4 (Finset.mem_singleton.mp hza₂ ▸ hz_d4)).elim
      · exact hzT
    exact Finset.disjoint_left.mp C.disj_AT ha₁A
      (hmax1 z hz_d4 a₁ a₂ t₁ hza₁ (ha₂_allT z hzT).symm hzt₁ ha₁a₂.symm (ha₂_allT t₁ ht₁T) ▸ ht₁T)
  · have hm3 : 3 ≤ C.A.card := by omega
    have hcom_sdiff : ∀ {a : V}, a ∈ C.A → a ∉ U₀ →
        ∀ w : V, G.Adj a w → ∃ z ∈ degFourFinset G, G.Adj z a ∧ G.Adj z w := by
      intro a haA ha_notU w haw
      have hnotU_aw : ¬ ({a, w} : Finset V) ⊆ U₀ := fun h ↦
        ha_notU (h (Finset.mem_insert_self a {w}))
      by_contra hnc
      exact not_badEdge_touching_min_fourCut h4 rfl hmin hx₀ hy₀ hxy₀ hbad₀
        haA (C.adj_mem_union_T haA haw) (Or.inr hm3) haw ⟨hnotU_aw, hnc⟩
        (hcut a w haw hnotU_aw)
    have hCA_notU : ∀ a ∈ C.A, a ∉ U₀ := by
      obtain ⟨a₀, ha₀_sd⟩ := hside C
      obtain ⟨ha₀A, ha₀_notU⟩ := Finset.mem_sdiff.mp ha₀_sd
      intro a ha
      obtain ⟨p⟩ := hconnA.preconnected ⟨a₀, ha₀A⟩ ⟨a, ha⟩
      have hwalk : ∀ {u w : C.A} (_ : (G.induce (C.A : Set V)).Walk u w),
          u.val ∉ U₀ → w.val ∉ U₀ := by
        intro u w q hu; induction q with
        | nil => exact hu
        | @cons r s _ hadj _ ih =>
          have hs_d4 := subset_degFour_of_forall_adj_exists_common hmax1
              (hcom_sdiff r.property hu) hadj
          exact ih fun hsU ↦ hU_not s.val hsU hs_d4
      exact hwalk p ha₀_notU
    have hCAT_d4 : C.A ∪ C.T ⊆ degFourFinset G := fun v hv ↦ by
      rcases Finset.mem_union.mp hv with hvA | hvT
      · have herase : (C.A.erase v).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvA]; omega)
        obtain ⟨b, hb⟩ := herase
        obtain ⟨hne_bv, hbA⟩ := Finset.mem_erase.mp hb
        obtain ⟨p⟩ := hconnA.preconnected ⟨v, hvA⟩ ⟨b, hbA⟩
        cases p with
        | nil => exact (hne_bv rfl).elim
        | @cons _ w _ hadj _ =>
          exact subset_degFour_of_forall_adj_exists_common hmax1
            (hcom_sdiff w.property (hCA_notU w.val w.property)) (SimpleGraph.Adj.symm (G := G) hadj)
      · obtain ⟨a, haA, hta⟩ := C.exists_adj_A h4 hvT
        exact subset_degFour_of_forall_adj_exists_common hmax1
          (hcom_sdiff haA (hCA_notU a haA)) hta.symm
    have huniqB : ∀ {u v : V}, u ∈ C.T → v ∈ C.T → G.Adj u v →
        (¬ ∃ z ∈ degFourFinset G, G.Adj z u ∧ G.Adj z v) →
        ∃ w ∈ C.B, G.Adj u w ∧ G.Adj v w ∧ G.neighborFinset u ⊆ (C.A ∪ C.T) ∪ {w} := by
      intro u v huT hvT huv hno_uv
      have hu_d4 : u ∈ degFourFinset G := hCAT_d4 (Finset.mem_union_right _ huT)
      obtain ⟨aᵤ, haᵤA, huaᵤ⟩ := C.exists_adj_A h4 huT
      obtain ⟨zᵤ, hzᵤ_d4, hzᵤaᵤ, hzᵤu⟩ := hcom_sdiff haᵤA (hCA_notU aᵤ haᵤA) u huaᵤ.symm
      have hcut_u : ∀ p : V, G.Adj u p → ∃ C' : FourCut G, u ∈ C'.T ∧ p ∈ C'.T := by
        intro p hup
        have hu_notU : u ∉ U₀ := fun hm ↦ hU_not u hm hu_d4
        exact hcut u p hup fun hsub ↦ hu_notU (hsub (Finset.mem_insert_self u {p}))
      have hw_ex : ∃ w, G.Adj u w ∧ G.Adj v w := by
        by_contra! hiso
        exact not_isolated_and_edge_in_neighborSet h4 hu_d4 hcut_u huaᵤ hzᵤu.symm huv hzᵤaᵤ.symm
          fun w huw hvw ↦ hiso w huw hvw
      obtain ⟨w, huw, hvw⟩ := hw_ex
      have hw_not_d4 : w ∉ degFourFinset G := fun hw_d4 ↦ hno_uv ⟨w, hw_d4, huw.symm, hvw.symm⟩
      have hwB : w ∈ C.B := (C.mem_cases w).elim
        (fun h ↦ (hw_not_d4 (hCAT_d4 (Finset.mem_union_left _ h))).elim)
        fun h ↦ h.elim (fun h ↦ (hw_not_d4 (hCAT_d4 (Finset.mem_union_right _ h))).elim) id
      have hzᵤ_ne_v : zᵤ ≠ v := fun h ↦
        hno_uv ⟨aᵤ, hCAT_d4 (Finset.mem_union_left _ haᵤA), huaᵤ.symm, (h ▸ hzᵤaᵤ).symm⟩
      have hNu_card : (G.neighborFinset u).card = 4 := by
        rw [G.card_neighborFinset_eq_degree]; exact mem_degFourFinset_iff.mp hu_d4
      have hNu_eq : G.neighborFinset u = {aᵤ, zᵤ, v, w} := eq_quad_of_mem_card_four
        hNu_card ((G.mem_neighborFinset u aᵤ).mpr huaᵤ)
        ((G.mem_neighborFinset u zᵤ).mpr hzᵤu.symm) ((G.mem_neighborFinset u v).mpr huv)
        ((G.mem_neighborFinset u w).mpr huw) hzᵤaᵤ.ne.symm
        (fun h ↦ Finset.disjoint_left.mp C.disj_AT haᵤA (h ▸ hvT))
        (fun h ↦ Finset.disjoint_left.mp C.disj_AB haᵤA (h ▸ hwB))
        hzᵤ_ne_v (fun h ↦ hw_not_d4 (h ▸ hzᵤ_d4))
        (fun h ↦ Finset.disjoint_left.mp C.disj_TB hvT (h ▸ hwB))
      refine ⟨w, hwB, huw, hvw, hNu_eq ▸ quad_subset ?_ ?_ ?_ (by simp)⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ haᵤA)
      · exact Finset.mem_union_left _ (C.adj_mem_union_T haᵤA hzᵤaᵤ.symm)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvT)
    obtain ⟨w, hwB, hx₀w, _, hx₀_sub⟩ := huniqB hx₀ hy₀ hxy₀ hbad₀.2
    obtain ⟨w', hw'B, _, hx₀w', hy₀_sub⟩ := huniqB hy₀ hx₀ hxy₀.symm
      (fun ⟨z, hz, h1, h2⟩ ↦ hbad₀.2 ⟨z, hz, h2, h1⟩)
    have hww' : w' = w := by
      rcases Finset.mem_union.mp (hx₀_sub ((G.mem_neighborFinset x₀ w').mpr hx₀w')) with hAT | hw
      · exact ((Finset.mem_union.mp hAT).elim
          (fun h ↦ Finset.disjoint_left.mp C.disj_AB h hw'B)
          fun h ↦ Finset.disjoint_left.mp C.disj_TB h hw'B).elim
      · exact Finset.mem_singleton.mp hw
    subst hww'
    let K : Finset V := C.A ∪ {x₀, y₀}; let S : Finset V := (C.T \ {x₀, y₀}) ∪ {w'}
    have hKS_union : K ∪ S = (C.A ∪ C.T) ∪ {w'} := by
      ext v; simp only [K, S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with (hA | rfl | rfl) | (⟨hT, _⟩ | rfl)
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr hx₀)
        · exact Or.inl (Or.inr hy₀)
        · exact Or.inl (Or.inr hT)
        · exact Or.inr rfl
      · rcases h with (hA | hT) | rfl
        · exact Or.inl (Or.inl hA)
        · exact if hxy : v = x₀ ∨ v = y₀ then Or.inl (Or.inr hxy)
            else Or.inr (Or.inl ⟨hT, hxy⟩)
        · exact Or.inr (Or.inr rfl)
    have hKS_disj : Disjoint K S := Finset.disjoint_left.mpr fun v hvK hvS ↦ by
      rcases Finset.mem_union.mp hvK with hvA | hvxy
      · rcases Finset.mem_union.mp hvS with hvT | hvw
        · exact Finset.disjoint_left.mp C.disj_AT hvA (Finset.sdiff_subset hvT)
        · exact Finset.disjoint_left.mp C.disj_AB hvA (Finset.mem_singleton.mp hvw ▸ hw'B)
      · rcases Finset.mem_union.mp hvS with hvT | hvw
        · exact (Finset.mem_sdiff.mp hvT).2 hvxy
        · rcases Finset.mem_insert.mp (Finset.mem_singleton.mp hvw ▸ hvxy) with h1 | h2
          · exact Finset.disjoint_left.mp C.disj_TB (h1 ▸ hx₀) hw'B
          · exact Finset.disjoint_left.mp C.disj_TB (Finset.mem_singleton.mp h2 ▸ hy₀) hw'B
    have hS_lt4 : S.card < 4 := by
      have hsub : ({x₀, y₀} : Finset V) ⊆ C.T := fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hx₀
        · exact Finset.mem_singleton.mp hv' ▸ hy₀
      have hsdiff_add := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hxy₀.ne, C.card_T] at hsdiff_add
      have hle := Finset.card_union_le (C.T \ {x₀, y₀}) {w'}
      dsimp only [S]; rw [Finset.card_singleton] at hle; omega
    have hCB_3 : 3 ≤ C.B.card := by
      simpa using hm3.trans (hmin C.symm
        ⟨x₀, by simpa using hx₀, y₀, by simpa using hy₀, hxy₀, hbad₀⟩)
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hw'B]; omega : 0 < (C.B.erase w').card)
    obtain ⟨hb₀_ne_w, hb₀B⟩ := Finset.mem_erase.mp hb₀
    have hb₀_not : b₀ ∉ K ∪ S := by
      rw [hKS_union]; intro hm
      rcases Finset.mem_union.mp hm with hAT | hbw
      · exact (Finset.mem_union.mp hAT).elim
          (fun h ↦ Finset.disjoint_left.mp C.disj_AB h hb₀B)
          fun h ↦ Finset.disjoint_left.mp C.disj_TB h hb₀B
      · exact hb₀_ne_w (Finset.mem_singleton.mp hbw)
    refine not_sep_of_isVertexConnected_four h4
      (Finset.mem_union_right _ (Finset.mem_insert_self x₀ {y₀})) hb₀_not hKS_disj hS_lt4 ?_
    intro u hu z huz; rw [hKS_union]
    rcases Finset.mem_union.mp hu with huA | huxy
    · exact Finset.mem_union_left _ (C.adj_mem_union_T huA huz)
    · rcases Finset.mem_insert.mp huxy with hux | huy
      · exact hx₀_sub ((G.mem_neighborFinset x₀ z).mpr (hux ▸ huz))
      · exact hy₀_sub ((G.mem_neighborFinset y₀ z).mpr (Finset.mem_singleton.mp huy ▸ huz))


end UncontractibleCore

/-! ### 2. Triangle Graph, Line-Graph Isomorphism, and Main Theorems -/

section LineGraphIso

variable {V : Type*} [Fintype V]

private lemma reachable_deleteEdges_of_lineGraph_walk {W : Type*} {R : SimpleGraph W}
    {F : Set (Sym2 W)} {S : Set R.edgeSet} (hSF : ∀ e : R.edgeSet, e ∉ S → (e : Sym2 W) ∉ F)
    {x y : (Sᶜ : Set R.edgeSet)} (p : (R.lineGraph.induce Sᶜ).Walk x y) :
    ∀ {u w : W}, u ∈ (x.val : Sym2 W) → w ∈ (y.val : Sym2 W) → (R.deleteEdges F).Reachable u w := by
  have hedge : ∀ (z : (Sᶜ : Set R.edgeSet)) {a b : W},
      a ∈ (z.val : Sym2 W) → b ∈ (z.val : Sym2 W) → (R.deleteEdges F).Reachable a b := by
    intro ⟨⟨q, hq⟩, hzS⟩ a b ha hb
    have hqF : q ∉ F := hSF ⟨q, hq⟩ hzS
    induction q using Sym2.ind with
    | _ v₁ v₂ =>
      have hadj : (R.deleteEdges F).Adj v₁ v₂ :=
        SimpleGraph.deleteEdges_adj.mpr ⟨R.mem_edgeSet.mp hq, hqF⟩
      simp only [Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact .refl _
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact .refl _
  induction p with
  | nil => intro u w hu hw; exact hedge _ hu hw
  | @cons z₁ z₂ _ hadj _ ih =>
    intro u w hu hw
    obtain ⟨_, m, hm1, hm2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    exact (hedge z₁ hu hm1).trans (ih hm2 hw)

private lemma isCyclicallyFourConnected_of_isVertexConnected_lineGraph {W : Type*} [Finite W]
    {R : SimpleGraph W} (hneW : Nonempty W) (hinc : ∀ w : W, ∃ w' : W, R.Adj w w')
    (hL4 : R.lineGraph.IsVertexConnected 4) : R.IsCyclicallyFourConnected := by
  rw [SimpleGraph.isCyclicallyFourConnected_iff]
  have hconnR : R.Connected := by
    rw [SimpleGraph.connected_iff]; refine ⟨fun u w ↦ ?_, hneW⟩
    obtain ⟨u', hu'⟩ := hinc u; obtain ⟨w', hw'⟩ := hinc w
    let e₁ : R.edgeSet := ⟨s(u, u'), R.mem_edgeSet.mpr hu'⟩
    let e₂ : R.edgeSet := ⟨s(w, w'), R.mem_edgeSet.mpr hw'⟩
    have hS0 : (∅ : Set R.edgeSet).encard < 4 := by simp
    obtain ⟨p⟩ := (SimpleGraph.isVertexConnected_iff.mp hL4).2 hS0
      ⟨e₁, Set.notMem_empty _⟩ ⟨e₂, Set.notMem_empty _⟩
    have hr := reachable_deleteEdges_of_lineGraph_walk (F := ∅)
      (fun _ _ ↦ Set.notMem_empty _) p (Sym2.mem_mk_left u u') (Sym2.mem_mk_left w w')
    rwa [SimpleGraph.deleteEdges_empty] at hr
  refine ⟨hconnR, fun F _ hF_lt C₁ C₂ hne ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hex_edge : ∀ (C : (R.deleteEdges F).ConnectedComponent), ¬ C.toSimpleGraph.IsAcyclic →
      ∃ (a : W) (e : R.edgeSet), a ∈ C.supp ∧ a ∈ (e : Sym2 W) ∧ (e : Sym2 W) ∉ F := by
    intro C hna; unfold SimpleGraph.IsAcyclic at hna; push Not at hna
    obtain ⟨v, c, hc⟩ := hna
    cases c with
    | nil => have h3 := hc.three_le_length; simp at h3
    | @cons _ w _ hadj _ =>
      rw [SimpleGraph.ConnectedComponent.toSimpleGraph_adj, SimpleGraph.deleteEdges_adj] at hadj
      exact ⟨v.val, ⟨s(v.val, w.val), R.mem_edgeSet.mpr hadj.1⟩, v.property,
        Sym2.mem_mk_left v.val w.val, hadj.2⟩
  obtain ⟨a₁, e₁, ha₁C, ha₁e, he₁F⟩ := hex_edge C₁ hnot.1
  obtain ⟨a₂, e₂, ha₂C, ha₂e, he₂F⟩ := hex_edge C₂ hnot.2
  let S : Set R.edgeSet := {e : R.edgeSet | (e : Sym2 W) ∈ F}
  have hS_lt : S.encard < 4 := by
    have hle : S.ncard ≤ F.ncard := by
      rw [← Set.ncard_image_of_injective S Subtype.val_injective]
      exact Set.ncard_le_ncard (by rintro _ ⟨e, he, rfl⟩; exact he) (Set.toFinite F)
    rw [← (Set.toFinite S).cast_ncard_eq]; exact_mod_cast lt_of_le_of_lt hle hF_lt
  obtain ⟨p⟩ := (SimpleGraph.isVertexConnected_iff.mp hL4).2 hS_lt ⟨e₁, he₁F⟩ ⟨e₂, he₂F⟩
  have hr : (R.deleteEdges F).Reachable a₁ a₂ :=
    reachable_deleteEdges_of_lineGraph_walk (fun _ he ↦ he) p ha₁e ha₂e
  exact hne (((C₁.mem_supp_iff a₁).mp ha₁C).symm.trans
    ((SimpleGraph.ConnectedComponent.eq.mpr hr).trans ((C₂.mem_supp_iff a₂).mp ha₂C)))

private lemma exists_lineGraph_iso_of_fourRegular_unique_triangle {G : SimpleGraph V}
    [DecidableRel G.Adj] (h4 : G.IsVertexConnected 4) (hV6 : 6 ≤ Fintype.card V)
    (hdeg4 : ∀ x : V, (G.neighborFinset x).card = 4)
    (huniq : ∀ x y : V, G.Adj x y → ∃! z : V, G.Adj z x ∧ G.Adj z y) :
    ∃ (m : ℕ) (R : SimpleGraph (Fin m)),
      (∀ w, (R.neighborSet w).ncard = 3) ∧ R.IsCyclicallyFourConnected ∧
        Nonempty (G ≃g R.lineGraph) := by
  classical
  let Tri : Finset (Finset V) :=
    (Finset.univ.powersetCard 3).filter fun K ↦ (K : Set V).Pairwise G.Adj
  have hmem_Tri : ∀ {K : Finset V}, K ∈ Tri ↔
      K.card = 3 ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v := fun {K} ↦ by
    simp only [Tri, Finset.mem_filter, Finset.mem_powersetCard, Set.Pairwise, Finset.mem_coe]
    exact ⟨fun ⟨⟨_, hc⟩, hp⟩ ↦ ⟨hc, hp⟩, fun ⟨hc, hp⟩ ↦ ⟨⟨Finset.subset_univ _, hc⟩, hp⟩⟩
  let triOf : ∀ {x y : V}, G.Adj x y → Finset V := fun {x y} hxy ↦
    {x, y, Classical.choose (huniq x y hxy)}
  have htriOf_mem : ∀ {x y : V} (hxy : G.Adj x y), triOf hxy ∈ Tri := fun {x y} hxy ↦ by
    obtain ⟨⟨hzx, hzy⟩, _⟩ := Classical.choose_spec (huniq x y hxy)
    rw [hmem_Tri]
    refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
    · have hnot_mem : x ∉ ({y, Classical.choose (huniq x y hxy)} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxy.ne, hzx.ne.symm⟩
      rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_pair hzy.ne.symm]
    · simp only [triOf, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact hxy
      · exact hzx.symm
      · exact hxy.symm
      · exact (huv rfl).elim
      · exact hzy.symm
      · exact hzx
      · exact hzy
      · exact (huv rfl).elim
  have htri_eq : ∀ {K : Finset V} {x y : V} (hxy : G.Adj x y),
      K ∈ Tri → x ∈ K → y ∈ K → K = triOf hxy := by
    intro K x y hxy hKT hxK hyK
    obtain ⟨hc3, hp⟩ := hmem_Tri.mp hKT
    have hsub : ({x, y} : Finset V) ⊆ K := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hxK
      · exact Finset.mem_singleton.mp hw' ▸ hyK
    have hsdiff1 : (K \ {x, y}).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hxy.ne, hc3] at hadd; omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff1
    obtain ⟨hzK, hz_not⟩ := Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)
    have hzx_ne : z ≠ x := fun h ↦ hz_not (by simp [h])
    have hzy_ne : z ≠ y := fun h ↦ hz_not (by simp [h])
    have hz_ch : z = Classical.choose (huniq x y hxy) :=
      (Classical.choose_spec (huniq x y hxy)).2 z ⟨hp z hzK x hxK hzx_ne, hp z hzK y hyK hzy_ne⟩
    ext w; simp only [triOf, ← hz_ch, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hwK ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
    by_cases hwxy : w ∈ ({x, y} : Finset V)
    · rcases Finset.mem_insert.mp hwxy with rfl | hwy
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp hwy))
    · exact Or.inr (Or.inr (Finset.mem_singleton.mp
        (hz_eq ▸ Finset.mem_sdiff.mpr ⟨hwK, hwxy⟩)))
  let W := {K : Finset V // K ∈ Tri}
  have hinter_le1 : ∀ {A B : W}, A ≠ B → (A.val ∩ B.val).card ≤ 1 := fun {A B} hne ↦ by
    by_contra! hgt
    obtain ⟨u, v, hu, hv, huv_ne⟩ := Finset.one_lt_card_iff.mp hgt
    obtain ⟨huA, huB⟩ := Finset.mem_inter.mp hu; obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
    have huv_adj : G.Adj u v := (hmem_Tri.mp A.property).2 u huA v hvA huv_ne
    exact hne (Subtype.ext ((htri_eq huv_adj A.property huA hvA).trans
      (htri_eq huv_adj B.property huB hvB).symm))
  have htwo_at : ∀ x : V, ∃ K₁ K₂ : W, K₁ ≠ K₂ ∧ K₁.val ∩ K₂.val = {x} ∧
      ∀ K : W, x ∈ K.val ↔ K = K₁ ∨ K = K₂ := fun x ↦ by
    obtain ⟨p₁, hp₁N⟩ := Finset.card_pos.mp (by rw [hdeg4 x]; decide)
    have hxp₁ : G.Adj x p₁ := (G.mem_neighborFinset x p₁).mp hp₁N
    let p₂ := Classical.choose (huniq x p₁ hxp₁)
    obtain ⟨⟨hp₂x, hp₂p₁⟩, _⟩ := Classical.choose_spec (huniq x p₁ hxp₁)
    let K₁ : W := ⟨triOf hxp₁, htriOf_mem hxp₁⟩
    have hsub12 : ({p₁, p₂} : Finset V) ⊆ G.neighborFinset x := fun w hw ↦ by
      rw [G.mem_neighborFinset]
      exact (Finset.mem_insert.mp hw).elim (fun hw1 ↦ hw1 ▸ hxp₁)
        fun hw' ↦ Finset.mem_singleton.mp hw' ▸ hp₂x.symm
    have hsdiff2 : (G.neighborFinset x \ {p₁, p₂}).card = 2 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hsub12
      rw [Finset.card_pair hp₂p₁.ne.symm, hdeg4 x] at hadd; omega
    obtain ⟨p₃, hp₃_sd⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x \ {p₁, p₂}).card)
    obtain ⟨hp₃N, hp₃_not⟩ := Finset.mem_sdiff.mp hp₃_sd
    have hxp₃ : G.Adj x p₃ := (G.mem_neighborFinset x p₃).mp hp₃N
    let p₄ := Classical.choose (huniq x p₃ hxp₃)
    obtain ⟨⟨hp₄x, hp₄p₃⟩, _⟩ := Classical.choose_spec (huniq x p₃ hxp₃)
    let K₂ : W := ⟨triOf hxp₃, htriOf_mem hxp₃⟩
    have hK₁₂_ne : K₁ ≠ K₂ := fun heq ↦ by
      have hp₃_in : p₃ ∈ K₁.val := heq ▸ (by simp [K₂, triOf] : p₃ ∈ K₂.val)
      simp only [K₁, triOf, Finset.mem_insert, Finset.mem_singleton] at hp₃_in
      rcases hp₃_in with rfl | rfl | rfl
      · exact hxp₃.ne rfl
      · exact hp₃_not (by simp)
      · exact hp₃_not (by simp [p₂])
    have hinter_eq : K₁.val ∩ K₂.val = {x} := (Finset.eq_of_subset_of_card_le
      (by simp [K₁, K₂, triOf]) (by rw [Finset.card_singleton]; exact hinter_le1 hK₁₂_ne)).symm
    have hp₄_not : p₄ ∉ ({p₁, p₂} : Finset V) := fun hm ↦ by
      have hp₄_inter : p₄ ∈ K₁.val ∩ K₂.val := Finset.mem_inter.mpr
        ⟨(Finset.mem_insert.mp hm).elim (fun h ↦ by simp [K₁, triOf, h])
          fun h ↦ by simp [K₁, triOf, p₂, Finset.mem_singleton.mp h],
         by simp [K₂, triOf, p₄]⟩
      exact hp₄x.ne (Finset.mem_singleton.mp (hinter_eq ▸ hp₄_inter))
    have hNx_eq : G.neighborFinset x = {p₁, p₂, p₃, p₄} := eq_quad_of_mem_card_four (hdeg4 x)
      hp₁N ((G.mem_neighborFinset x p₂).mpr hp₂x.symm) hp₃N
      ((G.mem_neighborFinset x p₄).mpr hp₄x.symm) hp₂p₁.ne.symm
      (fun h ↦ hp₃_not (by simp [h])) (fun h ↦ hp₄_not (by simp [h]))
      (fun h ↦ hp₃_not (by simp [h])) (fun h ↦ hp₄_not (by simp [h])) hp₄p₃.ne.symm
    refine ⟨K₁, K₂, hK₁₂_ne, hinter_eq, fun K ↦ ⟨fun hxK ↦ ?_, fun h ↦ ?_⟩⟩
    · obtain ⟨u, hu_er⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hxK, (hmem_Tri.mp K.property).1]; decide)
      obtain ⟨hux_ne, huK⟩ := Finset.mem_erase.mp hu_er
      have hxu : G.Adj x u := (hmem_Tri.mp K.property).2 x hxK u huK hux_ne.symm
      have huN : u ∈ ({p₁, p₂, p₃, p₄} : Finset V) := hNx_eq ▸ (G.mem_neighborFinset x u).mpr hxu
      simp only [Finset.mem_insert, Finset.mem_singleton] at huN
      rcases huN with rfl | rfl | rfl | rfl
      · exact Or.inl (Subtype.ext (htri_eq hxp₁ K.property hxK huK))
      · exact Or.inl (Subtype.ext ((htri_eq hxu K.property hxK huK).trans
          (htri_eq hxu K₁.property (by simp [K₁, triOf]) (by simp [K₁, triOf, p₂])).symm))
      · exact Or.inr (Subtype.ext (htri_eq hxp₃ K.property hxK huK))
      · exact Or.inr (Subtype.ext ((htri_eq hxu K.property hxK huK).trans
          (htri_eq hxu K₂.property (by simp [K₂, triOf]) (by simp [K₂, triOf, p₄])).symm))
    · rcases h with rfl | rfl <;> simp [K₁, K₂, triOf]
  let k1 : V → W := fun x ↦ Classical.choose (htwo_at x)
  let k2 : V → W := fun x ↦ Classical.choose (Classical.choose_spec (htwo_at x))
  have hk_spec : ∀ x : V, k1 x ≠ k2 x ∧ (k1 x).val ∩ (k2 x).val = {x} ∧
      ∀ K : W, x ∈ K.val ↔ K = k1 x ∨ K = k2 x :=
    fun x ↦ Classical.choose_spec (Classical.choose_spec (htwo_at x))
  let R_W : SimpleGraph W := {
    Adj := fun A B ↦ A ≠ B ∧ (A.val ∩ B.val).Nonempty
    symm := ⟨fun A B ⟨hne, h⟩ ↦ ⟨hne.symm, Finset.inter_comm A.val B.val ▸ h⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩
  }
  let toEdge : V → R_W.edgeSet := fun x ↦
    ⟨s(k1 x, k2 x), R_W.mem_edgeSet.mpr ⟨(hk_spec x).1, x, (hk_spec x).2.1 ▸ by simp⟩⟩
  have htoEdge_inj : Function.Injective toEdge := fun x y hxy ↦ by
    have hs : s(k1 x, k2 x) = s(k1 y, k2 y) := Subtype.mk.inj hxy
    have hi : (k1 x).val ∩ (k2 x).val = (k1 y).val ∩ (k2 y).val := by
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Finset.inter_comm]
    rw [(hk_spec x).2.1, (hk_spec y).2.1] at hi
    exact Finset.singleton_injective hi
  have htoEdge_bij : Function.Bijective toEdge := ⟨htoEdge_inj, fun ⟨q, hq⟩ ↦ by
    induction q using Sym2.ind with
    | _ A B =>
      obtain ⟨hneAB, x, hxAB⟩ := R_W.mem_edgeSet.mp hq
      have hxA := ((hk_spec x).2.2 A).mp (Finset.mem_inter.mp hxAB).1
      have hxB := ((hk_spec x).2.2 B).mp (Finset.mem_inter.mp hxAB).2
      refine ⟨x, Subtype.ext (Sym2.eq_iff.mpr ?_)⟩
      rcases hxA with rfl | rfl <;> rcases hxB with rfl | rfl
      · exact (hneAB rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hneAB rfl).elim⟩
  let φ : G ≃g R_W.lineGraph := {
    toEquiv := Equiv.ofBijective toEdge htoEdge_bij
    map_rel_iff' := fun {x y} ↦ by
      change R_W.lineGraph.Adj (toEdge x) (toEdge y) ↔ G.Adj x y
      rw [SimpleGraph.lineGraph_adj_iff_exists, htoEdge_inj.ne_iff]
      simp only [toEdge, Sym2.mem_iff]
      refine ⟨fun ⟨hne, K, hKx, hKy⟩ ↦ ?_, fun hxy ↦ ⟨hxy.ne, ⟨triOf hxy, htriOf_mem hxy⟩,
        ((hk_spec x).2.2 _).mp (by simp [triOf]), ((hk_spec y).2.2 _).mp (by simp [triOf])⟩⟩
      exact (hmem_Tri.mp K.property).2 x (((hk_spec x).2.2 K).mpr hKx)
        y (((hk_spec y).2.2 K).mpr hKy) hne
  }
  have hR_W_deg3 : ∀ K : W, (R_W.neighborSet K).ncard = 3 := fun K ↦ by
    let p : V → W := fun x ↦ if K = k1 x then k2 x else k1 x
    have hp_inter : ∀ x ∈ K.val, R_W.Adj K (p x) ∧ K.val ∩ (p x).val = {x} := fun x hxK ↦ by
      dsimp only [p]; split_ifs with h1
      · subst h1; exact ⟨⟨(hk_spec x).1, x, (hk_spec x).2.1 ▸ by simp⟩, (hk_spec x).2.1⟩
      · have h2 : K = k2 x := (((hk_spec x).2.2 K).mp hxK).resolve_left h1
        subst h2
        have hi : (k2 x).val ∩ (k1 x).val = {x} :=
            Finset.inter_comm (k1 x).val (k2 x).val ▸ (hk_spec x).2.1
        exact ⟨⟨(hk_spec x).1.symm, x, hi ▸ by simp⟩, hi⟩
    have hinj : Set.InjOn p (K.val : Set V) := fun x hx y hy hp_eq ↦ by
      have h1 := (hp_inter x hx).2; rw [hp_eq, (hp_inter y hy).2] at h1
      exact (Finset.singleton_injective h1).symm
    have himg : p '' (K.val : Set V) = R_W.neighborSet K := by
      ext B; simp only [Set.mem_image, Finset.mem_coe, SimpleGraph.mem_neighborSet]
      refine ⟨fun ⟨x, hxK, hpx⟩ ↦ hpx ▸ (hp_inter x hxK).1, fun ⟨hne, x, hxKB⟩ ↦ ?_⟩
      obtain ⟨hxK, hxB⟩ := Finset.mem_inter.mp hxKB
      refine ⟨x, hxK, ?_⟩; dsimp only [p]; split_ifs with h1
      · exact ((((hk_spec x).2.2 B).mp hxB).resolve_left fun hB ↦ hne (h1.trans hB.symm)).symm
      · have h2 : K = k2 x := (((hk_spec x).2.2 K).mp hxK).resolve_left h1
        exact ((((hk_spec x).2.2 B).mp hxB).resolve_right fun hB ↦ hne (h2.trans hB.symm)).symm
    rw [← himg, hinj.ncard_image, Set.ncard_coe_finset, (hmem_Tri.mp K.property).1]
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp
    (by rw [Finset.card_univ]; omega : 0 < (Finset.univ : Finset V).card)
  have hR_W_cyc : R_W.IsCyclicallyFourConnected :=
    isCyclicallyFourConnected_of_isVertexConnected_lineGraph ⟨k1 v₀⟩
      (fun K ↦ by
        obtain ⟨B, hB⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hR_W_deg3 K]; decide)
        exact ⟨B, hB⟩)
      (φ.isVertexConnected_iff.mpr h4)
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let R : SimpleGraph (Fin (Fintype.card W)) := R_W.comap eW.symm
  let isoR : R_W ≃g R := {
    toEquiv := eW
    map_rel_iff' := fun {a b} ↦ by
      change R_W.Adj (eW.symm (eW a)) (eW.symm (eW b)) ↔ R_W.Adj a b
      rw [eW.symm_apply_apply, eW.symm_apply_apply]
  }
  refine ⟨Fintype.card W, R, fun w ↦ ?_, isoR.isCyclicallyFourConnected_iff.mp hR_W_cyc,
    ⟨φ.trans isoR.lineGraph⟩⟩
  have hset : R.neighborSet w = eW '' R_W.neighborSet (eW.symm w) := by
    ext u; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    refine ⟨fun h ↦ ⟨eW.symm u, h, eW.apply_symm_apply u⟩, fun ⟨k, hk, hku⟩ ↦ hku ▸ ?_⟩
    change R_W.Adj (eW.symm w) (eW.symm (eW k)); rwa [eW.symm_apply_apply]
  rw [hset, Set.ncard_image_of_injective _ eW.injective, hR_W_deg3]


end LineGraphIso

/-- If `G` is a finite 4-vertex-connected simple graph and `G.Adj u v` joins two vertices of degree
at least `5` with `6 ≤ ((G.neighborSet u ∪ G.neighborSet v) \ {u, v}).ncard`, then `G` admits a
4-contractible edge `s(x, y) ≠ s(u, v)`. -/
theorem exists_contractEdge_isVertexConnected_four_ne_of_ncard_neighborSet_ge_five
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4) {u v : V} (huv : G.Adj u v)
    (hu5 : 5 ≤ (G.neighborSet u).ncard) (hv5 : 5 ≤ (G.neighborSet v).ncard)
    (huv6 : 6 ≤ ((G.neighborSet u ∪ G.neighborSet v) \ {u, v}).ncard) :
    ∃ x y : V, G.Adj x y ∧ s(x, y) ≠ s(u, v) ∧ (G.contractEdge s(x, y)).IsVertexConnected 4 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra! hno
  have hu_deg : 5 ≤ G.degree u := by
    rwa [← G.coe_neighborFinset u, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree] at hu5
  have hv_deg : 5 ≤ G.degree v := by
    rwa [← G.coe_neighborFinset v, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree] at hv5
  let Nuv : Finset V := (G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}
  have hNuv_coe : (Nuv : Set V) = (G.neighborSet u ∪ G.neighborSet v) \ {u, v} := by
    ext w; simp [Nuv]
  have hNuv6 : 6 ≤ Nuv.card := by rwa [← hNuv_coe, Set.ncard_coe_finset] at huv6
  have hV8 : 8 ≤ Fintype.card V := by
    have hdisj : Disjoint Nuv ({u, v} : Finset V) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hx).2 hy
    have hle := Finset.card_le_univ (Nuv ∪ {u, v})
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv.ne] at hle; omega
  have hU_not : ∀ w ∈ ({u, v} : Finset V), w ∉ degFourFinset G := fun w hw hw_d4 ↦ by
    have hw_deg : G.degree w = 4 := mem_degFourFinset_iff.mp hw_d4
    rcases Finset.mem_insert.mp hw with rfl | hwv
    · omega
    · have : w = v := Finset.mem_singleton.mp hwv
      subst this; omega
  have hside : ∀ C : FourCut G, (C.A \ ({u, v} : Finset V)).Nonempty := by
    intro C
    rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    intro hsub
    by_cases huA : u ∈ C.A
    · by_cases hvA : v ∈ C.A
      · have hsubT : Nuv ⊆ C.T := fun w hw ↦ by
          obtain ⟨hwU, hwnot⟩ := Finset.mem_sdiff.mp hw
          have hwAT : w ∈ C.A ∪ C.T := (Finset.mem_union.mp hwU).elim
            (fun h ↦ C.adj_mem_union_T huA ((G.mem_neighborFinset u w).mp h))
            fun h ↦ C.adj_mem_union_T hvA ((G.mem_neighborFinset v w).mp h)
          exact (Finset.mem_union.mp hwAT).resolve_left fun hwA ↦ hwnot (hsub hwA)
        have hle := Finset.card_le_card hsubT; rw [C.card_T] at hle; omega
      · have hsubT : G.neighborFinset u ⊆ C.T := fun w hw ↦ by
          have hadj := (G.mem_neighborFinset u w).mp hw
          exact (Finset.mem_union.mp (C.adj_mem_union_T huA hadj)).resolve_left fun hwA ↦
            (Finset.mem_insert.mp (hsub hwA)).elim (fun h ↦ hadj.ne h.symm)
              fun h ↦ hvA (Finset.mem_singleton.mp h ▸ hwA)
        have hle := Finset.card_le_card hsubT
        rw [G.card_neighborFinset_eq_degree, C.card_T] at hle; omega
    · obtain ⟨w₀, hw₀A⟩ := C.nonempty_A
      have hvA : v ∈ C.A := (Finset.mem_insert.mp (hsub hw₀A)).elim
        (fun h ↦ (huA (h ▸ hw₀A)).elim) fun h ↦ Finset.mem_singleton.mp h ▸ hw₀A
      have hsubT : G.neighborFinset v ⊆ C.T := fun w hw ↦ by
        have hadj := (G.mem_neighborFinset v w).mp hw
        exact (Finset.mem_union.mp (C.adj_mem_union_T hvA hadj)).resolve_left fun hwA ↦
          (Finset.mem_insert.mp (hsub hwA)).elim (fun h ↦ huA (h ▸ hwA))
            fun h ↦ hadj.ne (Finset.mem_singleton.mp h).symm
      have hle := Finset.card_le_card hsubT
      rw [G.card_neighborFinset_eq_degree, C.card_T] at hle; omega
  have hcut : ∀ x y : V, G.Adj x y → ¬ ({x, y} : Finset V) ⊆ ({u, v} : Finset V) →
      ∃ C : FourCut G, x ∈ C.T ∧ y ∈ C.T := by
    intro x y hxy hnotU
    refine exists_fourCut_of_not_isVertexConnected_contractEdge h4 (by omega) hxy
      (hno x y hxy fun hs ↦ hnotU fun w hw ↦ ?_)
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw
    · simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using hw
  have hcut4 : ∀ z ∈ degFourFinset G, ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T := by
    intro z hz p hzp
    have hz_notU : z ∉ ({u, v} : Finset V) := fun hm ↦ hU_not z hm hz
    exact hcut z p hzp fun hsub ↦ hz_notU (hsub (Finset.mem_insert_self z {p}))
  have hmax1 : ∀ z ∈ degFourFinset G, ∀ a b c : V,
      G.Adj z a → G.Adj z b → G.Adj z c → G.Adj b a → G.Adj b c → a = c := by
    intro z hz a b c hza hzb hzc hba hbc; by_contra hac_ne
    rcases c4_or_p4_of_deg_two_in_neighbor h4 hz (hcut4 z hz) hza hzb hzc hac_ne hba hbc with
      ⟨d, hc4⟩ | ⟨d, hp4⟩ | ⟨d, hp4⟩
    · have ⟨hc6, _⟩ := iso_cyclePowerSix_of_isC4At h4 hcut4 hz hc4; omega
    · exact hU_not u (Finset.mem_insert_self u {v})
        (forall_isP4At_of_isP4At h4 hcut4 hz hp4 u).1
    · exact hU_not u (Finset.mem_insert_self u {v})
        (forall_isP4At_of_isP4At h4 hcut4 hz hp4 u).1
  have herase_pos : 0 < ((G.neighborFinset u).erase v).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
      G.card_neighborFinset_eq_degree]; omega
  obtain ⟨a, ha_er⟩ := Finset.card_pos.mp herase_pos
  obtain ⟨hav_ne, haN⟩ := Finset.mem_erase.mp ha_er
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp haN
  have ha_notU : a ∉ ({u, v} : Finset V) := by simp [hua.ne.symm, hav_ne]
  have hu_d4 : u ∈ degFourFinset G := subset_degFour_of_forall_adj_exists_common hmax1
    (fun y hay ↦ exists_common_degFour_of_max_deg_one h4 hU_not hside hcut hmax1 hay
      fun h ↦ ha_notU (h (Finset.mem_insert_self a {y})))
    hua.symm
  exact hU_not u (Finset.mem_insert_self u {v}) hu_d4

/-- Martinov's theorem: every finite 4-vertex-connected simple graph not isomorphic to a cycle
square `(SimpleGraph.cycleGraph n).graphPower 2` (`5 ≤ n`) nor to the line graph `R.lineGraph`
of a finite cyclically 4-connected 3-regular simple graph `R` admits a 4-contractible edge. -/
theorem exists_contractEdge_isVertexConnected_four_of_not_cyclePower_not_lineGraph
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h4 : G.IsVertexConnected 4)
    (hnotC : ∀ n : ℕ, 5 ≤ n → IsEmpty (G ≃g (SimpleGraph.cycleGraph n).graphPower 2))
    (hnotL : ∀ (m : ℕ) (R : SimpleGraph (Fin m)),
      (∀ w, (R.neighborSet w).ncard = 3) → R.IsCyclicallyFourConnected →
        IsEmpty (G ≃g R.lineGraph)) :
    ∃ x y : V, G.Adj x y ∧ (G.contractEdge s(x, y)).IsVertexConnected 4 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra! hno
  have hV5 : 5 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using h4.add_one_le_natCard
  by_cases hV_eq5 : Fintype.card V = 5
  · let eqv : V ≃ Fin 5 := Fintype.equivFinOfCardEq hV_eq5
    have hall_adj : ∀ x y : V, G.Adj x y ↔ x ≠ y := fun x y ↦ by
      refine ⟨SimpleGraph.Adj.ne, fun hne ↦ ?_⟩
      have hsub : G.neighborFinset x ⊆ Finset.univ.erase x := fun w hw ↦
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset x w).mp hw).ne.symm, Finset.mem_univ w⟩
      have hx4 : 4 ≤ (G.neighborFinset x).card := by
        rw [G.card_neighborFinset_eq_degree]; exact h4.le_degree x
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hV_eq5]; omega)
      exact (G.mem_neighborFinset x y).mp
        (heq ▸ Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩)
    refine (hnotC 5 le_rfl).false
      { toEquiv := eqv
        map_rel_iff' := fun {x y} ↦ by
          change ((SimpleGraph.cycleGraph 5).graphPower 2).Adj (eqv x) (eqv y) ↔ G.Adj x y
          rw [hall_adj, PaperLib.SimpleGraph.cyclePowerGraph_adj, eqv.injective.ne_iff]
          refine ⟨And.left, fun hne ↦ ⟨hne, ?_⟩⟩
          have hne_eqv : (eqv x).val ≠ (eqv y).val := fun h ↦ hne (eqv.injective (Fin.ext h))
          refine if h1 : (eqv y).val = ((eqv x).val + 1) % 5 ∨
              (eqv x).val = ((eqv y).val + 1) % 5 then
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, ?_⟩
          else ⟨2, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, ?_⟩
          · change (eqv y).val % 5 = _ ∨ (eqv x).val % 5 = _
            have := (eqv x).isLt; have := (eqv y).isLt; omega
          · change (eqv y).val % 5 = _ ∨ (eqv x).val % 5 = _
            have := (eqv x).isLt; have := (eqv y).isLt; omega }
  · have hV6 : 6 ≤ Fintype.card V := by omega
    have hU_not : ∀ u ∈ (∅ : Finset V), u ∉ degFourFinset G := fun _ h ↦
      (Finset.notMem_empty _ h).elim
    have hside : ∀ C : FourCut G, (C.A \ ∅).Nonempty := fun C ↦ by
      simpa using C.nonempty_A
    have hcut : ∀ x y : V, G.Adj x y → ¬ ({x, y} : Finset V) ⊆ ∅ →
        ∃ C : FourCut G, x ∈ C.T ∧ y ∈ C.T := fun x y hxy _ ↦
      exists_fourCut_of_not_isVertexConnected_contractEdge h4 hV6 hxy (hno x y hxy)
    have hcut4 : ∀ z ∈ degFourFinset G, ∀ p : V, G.Adj z p → ∃ C : FourCut G, z ∈ C.T ∧ p ∈ C.T :=
      fun z _ p hzp ↦ exists_fourCut_of_not_isVertexConnected_contractEdge h4 hV6 hzp (hno z p hzp)
    have hmax1 : ∀ z ∈ degFourFinset G, ∀ a b c : V,
        G.Adj z a → G.Adj z b → G.Adj z c → G.Adj b a → G.Adj b c → a = c := by
      intro z hz a b c hza hzb hzc hba hbc; by_contra hac_ne
      rcases c4_or_p4_of_deg_two_in_neighbor h4 hz (hcut4 z hz) hza hzb hzc hac_ne hba hbc with
        ⟨d, hc4⟩ | ⟨d, hp4⟩ | ⟨d, hp4⟩
      · obtain ⟨_, ⟨iso6⟩⟩ := iso_cyclePowerSix_of_isC4At h4 hcut4 hz hc4
        exact (hnotC 6 (by decide)).false iso6
      · obtain ⟨isoN⟩ := iso_cyclePower_of_isP4At h4 hV6 hcut4 hz hp4
        exact (hnotC (Fintype.card V) (by omega)).false isoN
      · obtain ⟨isoN⟩ := iso_cyclePower_of_isP4At h4 hV6 hcut4 hz hp4
        exact (hnotC (Fintype.card V) (by omega)).false isoN
    have hcom_all : ∀ x y : V, G.Adj x y → ∃ z ∈ degFourFinset G, G.Adj z x ∧ G.Adj z y :=
      fun x y hxy ↦ exists_common_degFour_of_max_deg_one h4 hU_not hside hcut hmax1 hxy
        fun h ↦ Finset.notMem_empty x (h (Finset.mem_insert_self x {y}))
    have hdeg4 : ∀ x : V, (G.neighborFinset x).card = 4 := fun x ↦ by
      have hx4 : 4 ≤ (G.neighborFinset x).card := by
        rw [G.card_neighborFinset_eq_degree]; exact h4.le_degree x
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x).card)
      have hx_d4 : x ∈ degFourFinset G := subset_degFour_of_forall_adj_exists_common hmax1
        (fun w hyw ↦ hcom_all y w hyw) ((G.mem_neighborFinset x y).mp hy).symm
      rw [G.card_neighborFinset_eq_degree]
      exact mem_degFourFinset_iff.mp hx_d4
    have huniq : ∀ x y : V, G.Adj x y → ∃! z : V, G.Adj z x ∧ G.Adj z y := fun x y hxy ↦ by
      obtain ⟨z, _, hzx, hzy⟩ := hcom_all x y hxy
      refine ⟨z, ⟨hzx, hzy⟩, fun z' ⟨hz'x, hz'y⟩ ↦ ?_⟩
      have hx_deg : G.degree x = 4 := by
        rw [← G.card_neighborFinset_eq_degree]; exact hdeg4 x
      have hx_d4 : x ∈ degFourFinset G := mem_degFourFinset_iff.mpr hx_deg
      exact hmax1 x hx_d4 z' y z hz'x.symm hxy hzx.symm hz'y.symm hzy.symm
    obtain ⟨m, R, hR3, hRcyc, ⟨isoL⟩⟩ :=
      exists_lineGraph_iso_of_fourRegular_unique_triangle h4 hV6 hdeg4 huniq
    exact (hnotL m R hR3 hRcyc).false isoL

end PaperLib.Combinatorics.GraphMinor
