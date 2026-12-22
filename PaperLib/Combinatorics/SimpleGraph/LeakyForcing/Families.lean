module

public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.Basic
public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.NullityBound

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Leaky Forcing Evaluations and Fort Witnesses on Standard Graph Families

Exact $\ell$-leaky forcing numbers $Z_{(\ell)}(G)$, explicit $\ell$-leaky forcing sets, sequential
two-force witnesses, and fort classifications across standard finite graph families:

1. **Path graphs $P_3$ and $P_n$ ($n \ge 2$)**: leaky fort boundaries and two-force witnesses on
   $P_3$, endpoint $1$-leaky forcing sets $\{0, n - 1\}$ for $n \ge 2$, and exact spectrum
   $Z_{(0)}(P_n) = 1$, $Z_{(1)}(P_n) = 2$, and $Z_{(\ell)}(P_n) = n$ for $\ell \ge 2$.
2. **Four-cycle $C_4$ and cycle graphs $C_n$ ($n \ge 3$)**: exact zero forcing number $Z(C_n) = 2$,
   adjacent-pair $1$-leaky forcing sets via clockwise and counterclockwise forcing chains, exact
   spectrum $Z_{(0)}(C_n) = Z_{(1)}(C_n) = 2$ and $Z_{(\ell)}(C_n) = n$ for $\ell \ge 2$,
   equality $M(C_4; K) = Z_{(0)}(C_4) = Z_{(1)}(C_4) = 2$ over every field $K$, and complete
   classification of $0$-leaky and $1$-leaky forts on $C_4$.
3. **Edgeless and complete graphs**: $Z_{(\ell)}(\overline{K_V}) = |V|$ for all $\ell$,
   $Z_{(\ell)}(K_V) = |V| - 1$ for $\ell + 2 \le |V|$, and $Z_{(\ell)}(K_V) = |V|$ for
   $|V| \le \ell + 1$.

## Main results

- **Path graphs**: `PaperLib.SimpleGraph.leakyFortBoundary_pathGraph_three_endpoints`,
  `PaperLib.SimpleGraph.leakyFortBoundary_pathGraph_three_zero`,
  `PaperLib.SimpleGraph.leakyFortBoundary_pathGraph_three_two`,
  `PaperLib.SimpleGraph.isLeakyFort_one_pathGraph_three_two`,
  `PaperLib.SimpleGraph.not_isZeroForcingSet_pathGraph_three_middle`,
  `PaperLib.SimpleGraph.isOriginatingForce_pathGraph_three_zero_one`,
  `PaperLib.SimpleGraph.isOriginatingForce_pathGraph_three_two_one`,
  `PaperLib.SimpleGraph.leakyForcingNumber_pathGraph_three_of_two_le`,
  `PaperLib.SimpleGraph.leakyForcingNumber_pathGraph_zero`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_one_pathGraph_endpoints`,
  `PaperLib.SimpleGraph.leakyForcingNumber_pathGraph_one`,
  `PaperLib.SimpleGraph.leakyForcingNumber_pathGraph_of_two_le`.
- **Cycles ($C_4$, $C_n$)**: `PaperLib.SimpleGraph.leakyForcingNumber_cycleGraph_four_zero`,
  `PaperLib.SimpleGraph.isForcingSeq_cycleGraph_four_clockwise`,
  `PaperLib.SimpleGraph.isForcingSeq_cycleGraph_four_counterclockwise`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_one_cycleGraph_four_adj`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_one_cycleGraph_four_pair`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_one_cycleGraph_four_of_adj`,
  `PaperLib.SimpleGraph.not_isZeroForcingSet_cycleGraph_four_zero_two`,
  `PaperLib.SimpleGraph.not_isZeroForcingSet_cycleGraph_four_one_three`,
  `PaperLib.SimpleGraph.leakyForcingNumber_cycleGraph_four_one`,
  `PaperLib.SimpleGraph.leakyForcingNumber_cycleGraph_four_of_two_le`,
  `PaperLib.SimpleGraph.maxNullity_cycleGraph_four_eq_leakyForcingNumber_zero`,
  `PaperLib.SimpleGraph.maxNullity_cycleGraph_four_eq_leakyForcingNumber_one`,
  `PaperLib.SimpleGraph.isLeakyFort_zero_cycleGraph_four_iff`,
  `PaperLib.SimpleGraph.isLeakyFort_one_cycleGraph_four_iff_zero`,
  `PaperLib.SimpleGraph.isLeakyFort_one_cycleGraph_four_iff`,
  `PaperLib.SimpleGraph.not_isLeakyFort_one_cycleGraph_four_singleton`,
  `PaperLib.SimpleGraph.leakyFortBoundary_cycleGraph_four_two_three`,
  `PaperLib.SimpleGraph.not_isLeakyFort_one_cycleGraph_four_two_three`,
  `PaperLib.SimpleGraph.not_isLeakyFort_one_cycleGraph_four_of_adj`,
  `PaperLib.SimpleGraph.isLeakyFort_two_cycleGraph_four_singleton`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_one_cycleGraph_pair`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_one_cycleGraph_pair_succ`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_one_cycleGraph_of_adj`,
  `PaperLib.SimpleGraph.zeroForcingNumber_cycleGraph`,
  `PaperLib.SimpleGraph.leakyForcingNumber_cycleGraph_zero`,
  `PaperLib.SimpleGraph.leakyForcingNumber_cycleGraph_one`,
  `PaperLib.SimpleGraph.leakyForcingNumber_cycleGraph_of_two_le`.
- **Edgeless & complete**: `PaperLib.SimpleGraph.leakyForcingNumber_bot_of_fintype`,
  `PaperLib.SimpleGraph.isLeakyForcingSet_top_compl_singleton`,
  `PaperLib.SimpleGraph.leakyForcingNumber_top_of_add_two_le`,
  `PaperLib.SimpleGraph.leakyForcingNumber_top_of_card_le_add_one`.

## References

- J. S. Alameda, J. Kritschgau, N. Warnberg, and M. Young, *On leaky forcing and resilience*,
  Discrete Applied Mathematics (2021). DOI: `10.1016/j.dam.2021.09.005`.
- J. S. Alameda, J. Kritschgau, and M. Young, *Generalizations of leaky forcing*,
  Journal of Combinatorics 14 (2023), no. 4. DOI: `10.4310/joc.2023.v14.n4.a1`.
- F. Barioli, W. Barrett, S. M. Fallat, H. T. Hall, L. Hogben, B. Shader, P. van den Driessche,
  and H. van der Holst, *Parameters Related to Tree-Width, Zero Forcing, and Maximum Nullity of a
  Graph*, Journal of Graph Theory (2012). DOI: `10.1002/jgt.21637`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer London,
  2008. DOI: `10.1007/978-1-84628-970-5`.
- L. Hogben, J. Lin, and B. Shader, *Inverse Problems and Zero Forcing for Graphs*, Mathematical
  Surveys and Monographs, Vol. 270, American Mathematical Society, 2022. DOI: `10.1090/surv/270`.
* Ryan Moruzzi Jr, Sagar Shah, Aaditeya Tripathi, *Leaky Zero Forcing on Subgraphs of
  $d$-dimensional Grid Graphs with an Application to Diamond Rectangles*, arXiv:2509.21529
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Shared Sequential Helper and Path Graphs $P_3$, $P_n$ ($n \ge 2$) -/

section PathGraphs

private lemma isOriginatingForce_of_zeroForces {V : Type*} {G : SimpleGraph V} {B : Set V}
    {u v : V} (h : G.ZeroForces B u v) : IsOriginatingForce G B u v :=
  ⟨[(u, v)], (G.isForcingSeq_iff B [(u, v)]).mpr fun i ↦ by fin_cases i; simpa using h, by simp⟩

private lemma isOriginatingForce_range_succ {n : ℕ} (G : SimpleGraph (Fin n)) (B : Set (Fin n))
    (s k : ℕ) (hk : 0 < k) (hsk : s + k < n) (hsB : (⟨s, by omega⟩ : Fin n) ∈ B)
    (hnotB : ∀ (j : ℕ) (hj : j < k), (⟨j + s + 1, by omega⟩ : Fin n) ∉ B)
    (hadj : ∀ (j : ℕ) (hj : j < k), G.Adj ⟨j + s, by omega⟩ ⟨j + s + 1, by omega⟩)
    (hprev : ∀ (j : ℕ) (hj : j < k) (w : Fin n), G.Adj ⟨j + s, by omega⟩ w → w ∉ B →
      (s ≤ w.val ∧ w.val ≤ j + s) ∨ w.val = j + s + 1) :
    IsOriginatingForce G B ⟨k - 1 + s, by omega⟩ ⟨k + s, by omega⟩ := by
  let M : List (Fin n × Fin n) :=
    List.ofFn fun i : Fin k ↦ (⟨i.val + s, by omega⟩, ⟨i.val + s + 1, by omega⟩)
  have hpref : ∀ (m : ℕ) (w : Fin n),
      w ∈ forcingPrefix B M m ↔ w ∈ B ∨ (s + 1 ≤ w.val ∧ w.val ≤ min m k + s) := by
    intro m w; rw [mem_forcingPrefix]
    simp only [M, List.mem_map, List.mem_take_iff_getElem, List.getElem_ofFn, Prod.exists,
      List.length_ofFn]
    refine or_congr_right ⟨fun ⟨_, b, ⟨j, hj, hab⟩, hbw⟩ ↦ ?_, fun ⟨hsw, hwle⟩ ↦ ?_⟩
    · have hb : j + s + 1 = b.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) hab
      subst hbw; omega
    · exact ⟨⟨w.val - 1, by omega⟩, w, ⟨w.val - s - 1, by omega,
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩, rfl⟩
  have hM : G.IsForcingSeq B M := by
    rw [isForcingSeq_iff]; intro i
    have hi : i.val < k := by simpa [M] using i.isLt
    simp only [M, Fin.getElem_fin, List.getElem_ofFn]
    refine (G.zeroForces_iff _ _ _).mpr ⟨?_, ?_, hadj i.val hi, fun w hwa hwP ↦ ?_⟩
    · rw [hpref]; rcases eq_or_ne i.val 0 with hi0 | hi0
      · exact Or.inl ((Fin.ext (by dsimp; omega) :
          (⟨i.val + s, by omega⟩ : Fin n) = ⟨s, by omega⟩) ▸ hsB)
      · exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩
    · rw [hpref]; rintro (hwB | ⟨_, hwle⟩); exacts [hnotB i.val hi hwB, by dsimp at hwle; omega]
    · rw [hpref] at hwP
      rcases hprev i.val hi w hwa (fun hwB ↦ hwP (Or.inl hwB)) with ⟨hsw, hwle⟩ | hweq
      · rcases eq_or_ne w.val s with hws | hws
        · exact absurd (Or.inl ((Fin.ext hws : w = ⟨s, by omega⟩) ▸ hsB)) hwP
        · exact absurd (Or.inr ⟨by omega, by omega⟩) hwP
      · exact Fin.ext hweq
  refine ⟨M, hM, ?_⟩
  have heq : M[k - 1]'(by simp [M]; omega) = (⟨k - 1 + s, by omega⟩, ⟨k + s, by omega⟩) := by
    rw [List.getElem_ofFn]; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  exact heq ▸ List.getElem_mem (by simp [M]; omega)

/-- The leaky fort boundary of `{0, 2}` in `pathGraph 3` is empty. -/
theorem leakyFortBoundary_pathGraph_three_endpoints :
    leakyFortBoundary (pathGraph 3) ({0, 2} : Set (Fin 3)) = ∅ := by
  ext v; rw [mem_leakyFortBoundary_iff]; fin_cases v
  · simp
  · simp only [Set.mem_empty_iff_false, iff_false, not_and]; rintro _ ⟨w, _, h⟩
    exact absurd ((h 0 ⟨by decide, by simp⟩).trans (h 2 ⟨by decide, by simp⟩).symm) (by decide)
  · simp

/-- The leaky fort boundary of `{0}` in `pathGraph 3` is `{1}`. -/
theorem leakyFortBoundary_pathGraph_three_zero :
    leakyFortBoundary (pathGraph 3) ({0} : Set (Fin 3)) = {1} := by
  rw [leakyFortBoundary_singleton]; ext v; fin_cases v <;> simp [pathGraph_adj]

/-- The leaky fort boundary of `{2}` in `pathGraph 3` is `{1}`. -/
theorem leakyFortBoundary_pathGraph_three_two :
    leakyFortBoundary (pathGraph 3) ({2} : Set (Fin 3)) = {1} := by
  rw [leakyFortBoundary_singleton]; ext v; fin_cases v <;> simp [pathGraph_adj]

/-- Positive witness: `{2}` is a `1`-leaky fort of `pathGraph 3` (disjoint from `{0}`). -/
theorem isLeakyFort_one_pathGraph_three_two : IsLeakyFort (pathGraph 3) 1 ({2} : Set (Fin 3)) :=
  isLeakyFort_singleton_of_degree_le (by decide)

/-- Witness via the `0`-leaky fort `{0, 2}`: `{1}` is not a zero forcing set of `pathGraph 3`. -/
theorem not_isZeroForcingSet_pathGraph_three_middle :
    ¬ (pathGraph 3).IsZeroForcingSet ({1} : Set (Fin 3)) := by
  rw [← isLeakyForcingSet_zero_iff, isLeakyForcingSet_iff_inter_isLeakyFort]
  intro h; obtain ⟨x, hx1, hx02⟩ := h _ isLeakyFort_zero_pathGraph_three
  revert hx1 hx02; fin_cases x <;> decide

/-- Originating force witness in `pathGraph 3`: `(0, 1)` originates from `{0, 2}`. -/
theorem isOriginatingForce_pathGraph_three_zero_one :
    IsOriginatingForce (pathGraph 3) ({0, 2} : Set (Fin 3)) 0 1 :=
  isOriginatingForce_of_zeroForces <| (zeroForces_iff _ _ _ _).mpr
    ⟨by simp, by decide, by decide, fun w hw hwB ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩

/-- Originating force witness in `pathGraph 3`: `(2, 1)` originates from `{0, 2}`. -/
theorem isOriginatingForce_pathGraph_three_two_one :
    IsOriginatingForce (pathGraph 3) ({0, 2} : Set (Fin 3)) 2 1 :=
  isOriginatingForce_of_zeroForces <| (zeroForces_iff _ _ _ _).mpr
    ⟨by simp, by decide, by decide, fun w hw hwB ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩

private lemma pathGraph_degree_le_two {n : ℕ} (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  rcases le_or_gt 3 n with hn | hn
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hsub : (pathGraph (m + 3)).neighborFinset v ⊆ (cycleGraph (m + 3)).neighborFinset v :=
      fun w hw ↦ by rw [mem_neighborFinset] at hw ⊢; exact pathGraph_le_cycleGraph hw
    have hle := Finset.card_le_card hsub
    rwa [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      cycleGraph_degree_three_le] at hle
  · have hlt := (pathGraph n).degree_lt_card_verts v; rw [Fintype.card_fin] at hlt; omega

/-- For every `ℓ ≥ 2`, the `ℓ`-leaky forcing number of `pathGraph 3` equals `3`. -/
theorem leakyForcingNumber_pathGraph_three_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    leakyForcingNumber (pathGraph 3) ℓ = 3 :=
  leakyForcingNumber_eq_card_of_forall_degree_le fun v ↦ (pathGraph_degree_le_two v).trans hℓ

/-- For every `n ≥ 1`, the `0`-leaky forcing number of `pathGraph n` equals `1`. -/
theorem leakyForcingNumber_pathGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    leakyForcingNumber (pathGraph n) 0 = 1 := by
  rw [leakyForcingNumber_zero]; exact zeroForcingNumber_pathGraph hn

private lemma isOriginatingForce_pathGraph_endpoints_fwd {n : ℕ} (hn : 2 ≤ n) {v : Fin n}
    (hv0 : 0 < v.val) (hvn : v.val + 1 < n) :
    IsOriginatingForce (pathGraph n) ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n))
      ⟨v.val - 1, by omega⟩ v := by
  have h := isOriginatingForce_range_succ (pathGraph n) {⟨0, by omega⟩, ⟨n - 1, by omega⟩} 0
    v.val hv0 (by omega) (by simp)
    (fun j hj hmem ↦ by rcases hmem with hmem' | hmem' <;>
      (have hval := congrArg Fin.val hmem'; dsimp at hval; omega))
    (fun j _ ↦ pathGraph_adj.mpr (Or.inl rfl))
    (fun j _ w hadj _ ↦ (pathGraph_adj.mp hadj).elim
      (fun h1 ↦ Or.inr (by dsimp at h1; omega)) (fun h2 ↦ Or.inl (by dsimp at h2; omega)))
  rwa [show (⟨v.val - 1 + 0, by omega⟩ : Fin n) = ⟨v.val - 1, by omega⟩ from rfl,
    show (⟨v.val + 0, by omega⟩ : Fin n) = v from Fin.eta v v.isLt] at h

/-- For every `n ≥ 2`, `{0, n - 1}` is a `1`-leaky forcing set of `pathGraph n`. -/
theorem isLeakyForcingSet_one_pathGraph_endpoints {n : ℕ} (hn : 2 ≤ n) :
    IsLeakyForcingSet (pathGraph n) 1 ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) := by
  refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun v hvB ↦ ?_
  have hv0 : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ hvB (Or.inl (Fin.ext h))
  have hvn : v.val + 1 < n := by
    have hne : v.val ≠ n - 1 := fun h ↦ hvB (Or.inr (Fin.ext h)); omega
  set B : Set (Fin n) := {⟨0, by omega⟩, ⟨n - 1, by omega⟩}
  let e := TauCeti.pathGraphRevIso n
  have heB : e '' B = B := by
    ext x; simp only [Set.mem_image, B, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl, rfl⟩
      · right; exact Fin.ext (by simp [e, TauCeti.pathGraphRevIso_apply])
      · left; exact Fin.ext (by simp [e, TauCeti.pathGraphRevIso_apply]; omega)
    · rintro (rfl | rfl)
      · exact ⟨⟨n - 1, by omega⟩, Or.inr rfl,
          Fin.ext (by simp [e, TauCeti.pathGraphRevIso_apply]; omega)⟩
      · exact ⟨⟨0, by omega⟩, Or.inl rfl, Fin.ext (by simp [e, TauCeti.pathGraphRevIso_apply])⟩
  have hfwd := isOriginatingForce_pathGraph_endpoints_fwd hn hv0 hvn
  have hbwd := (Iso.isOriginatingForce_iff e B ⟨v.rev.val - 1, by omega⟩ v.rev).mpr
    (isOriginatingForce_pathGraph_endpoints_fwd hn
      (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega))
  rw [heB, show e v.rev = v by simp [e, TauCeti.pathGraphRevIso_apply],
    show e ⟨v.rev.val - 1, by omega⟩ = ⟨v.val + 1, by omega⟩ from
      Fin.ext (by simp [e, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega)] at hbwd
  exact ⟨⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩,
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, hfwd, hbwd⟩

private lemma degree_le_one_of_forall_adj_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u w₀ : V} (h : ∀ w, G.Adj u w → w = w₀) : G.degree u ≤ 1 := by
  simpa [card_neighborFinset_eq_degree] using Finset.card_le_card (s := G.neighborFinset u)
    (t := {w₀}) fun w hw ↦ by rw [mem_neighborFinset] at hw; exact Finset.mem_singleton.mpr (h w hw)

/-- For every `n ≥ 2`, the `1`-leaky forcing number of `pathGraph n` equals `2`. -/
theorem leakyForcingNumber_pathGraph_one {n : ℕ} (hn : 2 ≤ n) :
    leakyForcingNumber (pathGraph n) 1 = 2 := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  refine le_antisymm ?_ (le_leakyForcingNumber_iff.mpr fun B hB ↦ ?_)
  · simpa [Set.ncard_pair hne] using
      leakyForcingNumber_le_of_isLeakyForcingSet (isLeakyForcingSet_one_pathGraph_endpoints hn)
  · have hdeg0 : (pathGraph n).degree ⟨0, by omega⟩ ≤ 1 :=
      degree_le_one_of_forall_adj_eq (w₀ := ⟨1, by omega⟩) fun w hw ↦ by
        rw [pathGraph_adj] at hw; change 0 + 1 = w.val ∨ w.val + 1 = 0 at hw
        exact Fin.ext (by dsimp; omega)
    have hdeglast : (pathGraph n).degree ⟨n - 1, by omega⟩ ≤ 1 :=
      degree_le_one_of_forall_adj_eq (w₀ := ⟨n - 2, by omega⟩) fun w hw ↦ by
        rw [pathGraph_adj] at hw; have := w.isLt
        change (n - 1) + 1 = w.val ∨ w.val + 1 = n - 1 at hw; exact Fin.ext (by dsimp; omega)
    have hsub : ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Set (Fin n)) ⊆ B :=
      Set.insert_subset (hB.mem_of_degree_le hdeg0)
        (Set.singleton_subset_iff.mpr (hB.mem_of_degree_le hdeglast))
    simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub (Set.toFinite B)

/-- For every `n ≥ 1` and `ℓ ≥ 2`, the `ℓ`-leaky forcing number of `pathGraph n` equals `n`. -/
theorem leakyForcingNumber_pathGraph_of_two_le {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) :
    leakyForcingNumber (pathGraph n) ℓ = n := by
  cases n with
  | zero => omega
  | succ m =>
    simpa using leakyForcingNumber_eq_card_of_forall_degree_le fun v : Fin (m + 1) ↦
      (pathGraph_degree_le_two v).trans hℓ

end PathGraphs

/-! ### 2. Cycle Graphs $C_n$ ($n \ge 3$) and Four-Cycle $C_4$ -/

section CycleGraphs

private lemma fin_val_one_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_add_one_mk {n : ℕ} [NeZero n] (hn : 2 ≤ n) {k : ℕ} (hk : k + 1 < n) :
    (⟨k, by omega⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
  apply Fin.ext; rw [Fin.val_add, fin_val_one_of_two_le hn]; exact Nat.mod_eq_of_lt hk

private def cycleGraphAddIso {n : ℕ} [NeZero n] (u : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun x := x + u
  invFun x := x - u
  left_inv x := add_sub_cancel_right x u
  right_inv x := sub_add_cancel x u
  map_rel_iff' := by
    intro a b; rw [cycleGraph_adj', cycleGraph_adj']
    change ((a + u) - (b + u)).val = 1 ∨ ((b + u) - (a + u)).val = 1 ↔ _
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

private lemma cycleGraphAddIso_apply {n : ℕ} [NeZero n] (u x : Fin n) :
    cycleGraphAddIso u x = x + u := rfl

private def cycleGraphReflectIso (n : ℕ) [NeZero n] : cycleGraph n ≃g cycleGraph n where
  toFun x := 1 - x
  invFun x := 1 - x
  left_inv x := sub_sub_cancel 1 x
  right_inv x := sub_sub_cancel 1 x
  map_rel_iff' := by
    intro a b; rw [cycleGraph_adj', cycleGraph_adj']
    change ((1 - a) - (1 - b)).val = 1 ∨ ((1 - b) - (1 - a)).val = 1 ↔ _
    rw [show (1 - a) - (1 - b) = b - a by abel, show (1 - b) - (1 - a) = a - b by abel, or_comm]

private lemma cycleGraphReflectIso_apply (n : ℕ) [NeZero n] (x : Fin n) :
    cycleGraphReflectIso n x = 1 - x := rfl

private lemma isOriginatingForce_cycleGraph_pair_cw {n : ℕ} [NeZero n] (hn : 3 ≤ n) {v : Fin n}
    (hv0 : v.val ≠ 0) (hv1 : v.val ≠ 1) :
    IsOriginatingForce (cycleGraph n) ({0, 1} : Set (Fin n)) (v - 1) v := by
  have hvlt := v.isLt
  have h1 : (1 : Fin n) = ⟨1, by omega⟩ := Fin.ext (fin_val_one_of_two_le (by omega))
  have h := isOriginatingForce_range_succ (cycleGraph n) ({0, 1} : Set (Fin n)) 1 (v.val - 1)
    (by omega) (by omega) (Or.inr h1.symm)
    (fun j hj hmem ↦ by
      rcases hmem with hmem' | hmem'
      · have hval := congrArg Fin.val hmem'; dsimp at hval; omega
      · have hval := congrArg Fin.val hmem'
        rw [fin_val_one_of_two_le (by omega)] at hval; dsimp at hval; omega)
    (fun j hj ↦ by
      have hsucc := fin_add_one_mk (n := n) (by omega) (k := j + 1) (by omega)
      exact hsucc ▸ TauCeti.cycleGraph_adj_add_one hn ⟨j + 1, by omega⟩)
    (fun j hj w hadj hwB ↦ by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h2
      · right; rw [fin_add_one_mk (by omega) (k := j + 1) (by omega)]
      · have hweq : w = ⟨j, by omega⟩ := add_right_cancel (b := (1 : Fin n))
          (by rw [← h2, fin_add_one_mk (by omega) (k := j) (by omega)])
        rcases eq_or_ne j 0 with rfl | hj0
        · exact absurd (by simp [hweq]) hwB
        · left; rw [hweq]; dsimp; omega)
  have hpred : (⟨v.val - 1 - 1 + 1, by omega⟩ : Fin n) = v - 1 :=
    add_right_cancel (b := (1 : Fin n)) (by
      rw [sub_add_cancel, fin_add_one_mk (by omega) (k := v.val - 1 - 1 + 1) (by omega)]
      exact Fin.ext (by dsimp; omega))
  rwa [hpred, show (⟨v.val - 1 + 1, by omega⟩ : Fin n) = v from Fin.ext (by dsimp; omega)] at h

/-- For every `n ≥ 3`, `{0, 1}` is a `1`-leaky forcing set of `cycleGraph n`. -/
theorem isLeakyForcingSet_one_cycleGraph_pair {n : ℕ} (hn : 3 ≤ n) :
    IsLeakyForcingSet (cycleGraph n) 1 ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n)) := by
  have hnz : NeZero n := ⟨by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext rfl
  have h1 : (⟨1, by omega⟩ : Fin n) = 1 := Fin.ext (fin_val_one_of_two_le (by omega)).symm
  rw [h0, h1]
  refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun v hvB ↦ ?_
  have hv0 : v.val ≠ 0 := fun h ↦ hvB (Or.inl (Fin.ext h))
  have hv1 : v.val ≠ 1 := fun h ↦ hvB (Or.inr (h1 ▸ Fin.ext h))
  have hcw := isOriginatingForce_cycleGraph_pair_cw hn hv0 hv1
  let e := cycleGraphReflectIso n
  have heB : e '' ({0, 1} : Set (Fin n)) = {0, 1} := by
    ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, e,
      cycleGraphReflectIso_apply]
    exact ⟨by rintro ⟨y, rfl | rfl, rfl⟩ <;> simp,
      by rintro (rfl | rfl); exacts [⟨1, Or.inr rfl, by simp⟩, ⟨0, Or.inl rfl, by simp⟩]⟩
  have hev_not : e v ∉ ({0, 1} : Set (Fin n)) := fun hmem ↦
    hvB (e.injective.mem_set_image.mp (by rw [heB]; exact hmem))
  have hccw := (Iso.isOriginatingForce_iff e {0, 1} (e v - 1) (e v)).mpr
    (isOriginatingForce_cycleGraph_pair_cw hn (fun h ↦ hev_not (Or.inl (Fin.ext h)))
      (fun h ↦ hev_not (Or.inr (h1 ▸ Fin.ext h))))
  rw [heB, show e (e v) = v from sub_sub_cancel 1 v,
    show e (e v - 1) = v + 1 by change 1 - ((1 - v) - 1) = v + 1; abel] at hccw
  have hne : v - 1 ≠ v + 1 := by
    intro h
    have h2 : (1 : Fin n) + 1 = 0 := by
      have := congrArg (· + (1 - v)) h
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this.symm
    have h11 : (1 : Fin n) + 1 = ⟨2, by omega⟩ := by
      apply Fin.ext; rw [Fin.val_add, fin_val_one_of_two_le (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hval := congrArg Fin.val (h11.symm.trans h2); dsimp at hval; omega
  exact ⟨v - 1, v + 1, hne, hcw, hccw⟩

/-- For every `n ≥ 3` and `u : Fin n`, `{u, u + 1}` is a `1`-leaky forcing set of `cycleGraph n`. -/
theorem isLeakyForcingSet_one_cycleGraph_pair_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) :
    IsLeakyForcingSet (cycleGraph n) 1 ({u, u + 1} : Set (Fin n)) := by
  have hbase := isLeakyForcingSet_one_cycleGraph_pair hn
  rw [show (⟨0, by omega⟩ : Fin n) = 0 from Fin.ext rfl,
    show (⟨1, by omega⟩ : Fin n) = 1 from Fin.ext (fin_val_one_of_two_le (by omega)).symm] at hbase
  have himg : (cycleGraphAddIso u) '' ({0, 1} : Set (Fin n)) = {u, u + 1} := by
    ext x; simp [cycleGraphAddIso_apply, add_comm]
  rw [← himg]; exact (Iso.isLeakyForcingSet_image_iff (cycleGraphAddIso u) 1 _).mpr hbase

/-- For every `n ≥ 3`, any two adjacent vertices of `cycleGraph n` form a `1`-leaky forcing set. -/
theorem isLeakyForcingSet_one_cycleGraph_of_adj {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (hadj : (cycleGraph n).Adj u v) :
    IsLeakyForcingSet (cycleGraph n) 1 ({u, v} : Set (Fin n)) := by
  have hnz : NeZero n := ⟨by omega⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  · exact isLeakyForcingSet_one_cycleGraph_pair_succ hn u
  · rw [Set.pair_comm]; exact isLeakyForcingSet_one_cycleGraph_pair_succ hn v

/-- For every `n ≥ 3`, the zero forcing number of `cycleGraph n` equals `2`. -/
theorem zeroForcingNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).zeroForcingNumber = 2 := by
  have hne_type : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have hzf : (cycleGraph n).IsZeroForcingSet ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n)) :=
    isLeakyForcingSet_zero_iff.mp
      ((isLeakyForcingSet_one_cycleGraph_pair hn).anti_leaks (Nat.zero_le 1))
  refine le_antisymm ?_ ((cycleGraph n).le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_)
  · simpa [Set.ncard_pair hne] using (cycleGraph n).zeroForcingNumber_le_of_isZeroForcingSet hzf
  · by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : B.ncard ≤ 1) with h0 | h1
    · rw [(Set.ncard_eq_zero (Set.toFinite B)).mp h0, isZeroForcingSet_empty_iff] at hB
      exact not_isEmpty_of_nonempty (Fin n) hB
    · obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hst : (cycleGraph (m + 3)).IsStalledZeroForcingSet ({v} : Set (Fin (m + 3))) := by
        rw [isStalledZeroForcingSet_iff_two_uncolored_neighbors]; intro u hu
        rw [Set.mem_singleton_iff.mp hu]
        have hpair : v - 1 ≠ v + 1 := fun heq ↦ by
          have hcard := cycleGraph_degree_three_le (n := m) (v := v)
          rw [cycleGraph_degree_two_le, heq, Finset.pair_eq_singleton, Finset.card_singleton]
            at hcard; omega
        have hadj1 : (cycleGraph (m + 3)).Adj v (v - 1) := by
          rw [← mem_neighborSet, cycleGraph_neighborSet]; simp
        have hadj2 : (cycleGraph (m + 3)).Adj v (v + 1) := by
          rw [← mem_neighborSet, cycleGraph_neighborSet]; simp
        exact Or.inr ⟨v - 1, v + 1, hpair,
          fun h ↦ ((cycleGraph (m + 3)).ne_of_adj hadj1).symm (Set.mem_singleton_iff.mp h),
          fun h ↦ ((cycleGraph (m + 3)).ne_of_adj hadj2).symm (Set.mem_singleton_iff.mp h),
          hadj1, hadj2⟩
      rw [isZeroForcingSet_iff,
        ((cycleGraph (m + 3)).isStalledZeroForcingSet_iff_zeroForcingClosure_eq _).mp hst] at hB
      have heq : v + 1 = v := Set.mem_singleton_iff.mp (hB ▸ Set.mem_univ (v + 1))
      have h10 : (1 : Fin (m + 3)) = 0 := by have := congrArg (· - v) heq; simp at this
      have hval := congrArg Fin.val h10; rw [Fin.val_zero, fin_val_one_of_two_le (by omega)]
        at hval; omega

/-- For every `n ≥ 3`, the `0`-leaky forcing number of `cycleGraph n` equals `2`. -/
theorem leakyForcingNumber_cycleGraph_zero {n : ℕ} (hn : 3 ≤ n) :
    leakyForcingNumber (cycleGraph n) 0 = 2 := by
  rw [leakyForcingNumber_zero]; exact zeroForcingNumber_cycleGraph hn

/-- For every `n ≥ 3`, the `1`-leaky forcing number of `cycleGraph n` equals `2`. -/
theorem leakyForcingNumber_cycleGraph_one {n : ℕ} (hn : 3 ≤ n) :
    leakyForcingNumber (cycleGraph n) 1 = 2 := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  refine le_antisymm ?_ ?_
  · simpa [Set.ncard_pair hne] using
      leakyForcingNumber_le_of_isLeakyForcingSet (isLeakyForcingSet_one_cycleGraph_pair hn)
  · simpa [zeroForcingNumber_cycleGraph hn] using
      zeroForcingNumber_le_leakyForcingNumber (cycleGraph n) 1

/-- For every `n ≥ 3` and `ℓ ≥ 2`, the `ℓ`-leaky forcing number of `cycleGraph n` equals `n`. -/
theorem leakyForcingNumber_cycleGraph_of_two_le {n ℓ : ℕ} (hn : 3 ≤ n) (hℓ : 2 ≤ ℓ) :
    leakyForcingNumber (cycleGraph n) ℓ = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simpa using leakyForcingNumber_eq_card_of_forall_degree_le fun v : Fin (m + 3) ↦
    (cycleGraph_degree_three_le (n := m) (v := v)).le.trans hℓ

/-- The `0`-leaky forcing number of `cycleGraph 4` equals `2`. -/
theorem leakyForcingNumber_cycleGraph_four_zero : leakyForcingNumber (cycleGraph 4) 0 = 2 := by
  rw [leakyForcingNumber_zero, zeroForcingNumber_cycleGraph_four]

private lemma isForcingSeq_cycleGraph_four_pair_seq {a c d : Fin 4}
    (ha : a = 0 ∨ a = 1) (hc : c ≠ 0 ∧ c ≠ 1) (hd : d ≠ 0 ∧ d ≠ 1) (hcd : c ≠ d)
    (h1 : (cycleGraph 4).Adj a c) (h2 : (cycleGraph 4).Adj c d)
    (hu1 : ∀ w, (cycleGraph 4).Adj a w → w ≠ 0 ∧ w ≠ 1 → w = c)
    (hu2 : ∀ w, (cycleGraph 4).Adj c w → w ≠ 0 ∧ w ≠ 1 → w ≠ c → w = d) :
    (cycleGraph 4).IsForcingSeq ({0, 1} : Set (Fin 4)) [(a, c), (c, d)] := by
  rw [isForcingSeq_iff]; intro i; fin_cases i
  · rw [forcingPrefix_zero]
    exact (zeroForces_iff _ _ _ _).mpr ⟨by simpa using ha, by simp [hc], h1, fun w hw hnw ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnw; exact hu1 w hw hnw⟩
  · dsimp
    have hpref : ∀ w : Fin 4, w ∈ forcingPrefix ({0, 1} : Set (Fin 4)) [(a, c), (c, d)] 1 ↔
        w = 0 ∨ w = 1 ∨ w = c := fun w ↦ by
      simp [mem_forcingPrefix, List.take_succ_cons, or_assoc]
    refine (zeroForces_iff _ _ _ _).mpr ⟨(hpref c).mpr (Or.inr (Or.inr rfl)),
      fun hdP ↦ ((hpref d).mp hdP).elim (fun h ↦ hd.1 h) fun h ↦ h.elim hd.2 hcd.symm, h2,
      fun w hw hwP ↦ ?_⟩
    rw [hpref] at hwP; push Not at hwP; exact hu2 w hw ⟨hwP.1, hwP.2.1⟩ hwP.2.2

/-- Clockwise forcing chain `((1, 2), (2, 3))` from `{0, 1}` in `cycleGraph 4`. -/
theorem isForcingSeq_cycleGraph_four_clockwise :
    (cycleGraph 4).IsForcingSeq ({0, 1} : Set (Fin 4)) [(1, 2), (2, 3)] :=
  isForcingSeq_cycleGraph_four_pair_seq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Counterclockwise forcing chain `((0, 3), (3, 2))` from `{0, 1}` in `cycleGraph 4`. -/
theorem isForcingSeq_cycleGraph_four_counterclockwise :
    (cycleGraph 4).IsForcingSeq ({0, 1} : Set (Fin 4)) [(0, 3), (3, 2)] :=
  isForcingSeq_cycleGraph_four_pair_seq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Adjacent pair `{0, 1}` is a `1`-leaky forcing set of `cycleGraph 4`. -/
theorem isLeakyForcingSet_one_cycleGraph_four_adj :
    IsLeakyForcingSet (cycleGraph 4) 1 ({0, 1} : Set (Fin 4)) := by
  refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun v hvB ↦ ?_; fin_cases v
  · exact (hvB (by simp)).elim
  · exact (hvB (by simp)).elim
  · exact ⟨1, 3, by decide, ⟨_, isForcingSeq_cycleGraph_four_clockwise, by simp⟩,
      ⟨_, isForcingSeq_cycleGraph_four_counterclockwise, by simp⟩⟩
  · exact ⟨2, 0, by decide, ⟨_, isForcingSeq_cycleGraph_four_clockwise, by simp⟩,
      ⟨_, isForcingSeq_cycleGraph_four_counterclockwise, by simp⟩⟩

/-- Every adjacent pair `{u, u + 1}` is a `1`-leaky forcing set of `cycleGraph 4`. -/
theorem isLeakyForcingSet_one_cycleGraph_four_pair (u : Fin 4) :
    IsLeakyForcingSet (cycleGraph 4) 1 ({u, u + 1} : Set (Fin 4)) :=
  isLeakyForcingSet_one_cycleGraph_pair_succ (by omega) u

/-- Any two adjacent vertices of `cycleGraph 4` form a `1`-leaky forcing set. -/
theorem isLeakyForcingSet_one_cycleGraph_four_of_adj {u v : Fin 4}
    (hadj : (cycleGraph 4).Adj u v) : IsLeakyForcingSet (cycleGraph 4) 1 ({u, v} : Set (Fin 4)) :=
  isLeakyForcingSet_one_cycleGraph_of_adj (by omega) hadj

/-- The `1`-leaky forcing number of `cycleGraph 4` equals `2`. -/
theorem leakyForcingNumber_cycleGraph_four_one : leakyForcingNumber (cycleGraph 4) 1 = 2 :=
  leakyForcingNumber_cycleGraph_one (by omega)

/-- For every `ℓ ≥ 2`, the `ℓ`-leaky forcing number of `cycleGraph 4` equals `4`. -/
theorem leakyForcingNumber_cycleGraph_four_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    leakyForcingNumber (cycleGraph 4) ℓ = 4 := leakyForcingNumber_cycleGraph_of_two_le (by omega) hℓ

/-- Over every field `K`, the maximum nullity `PaperLib.SimpleGraph.maxNullity (cycleGraph 4) K`
equals `PaperLib.SimpleGraph.leakyForcingNumber (cycleGraph 4) 0`. -/
theorem maxNullity_cycleGraph_four_eq_leakyForcingNumber_zero (K : Type*) [Field K] :
    maxNullity (cycleGraph 4) K = leakyForcingNumber (cycleGraph 4) 0 := by
  rw [maxNullity_cycleGraph_four, leakyForcingNumber_cycleGraph_four_zero]

/-- Over every field `K`, the maximum nullity `PaperLib.SimpleGraph.maxNullity (cycleGraph 4) K`
equals `PaperLib.SimpleGraph.leakyForcingNumber (cycleGraph 4) 1`. -/
theorem maxNullity_cycleGraph_four_eq_leakyForcingNumber_one (K : Type*) [Field K] :
    maxNullity (cycleGraph 4) K = leakyForcingNumber (cycleGraph 4) 1 := by
  rw [maxNullity_cycleGraph_four, leakyForcingNumber_cycleGraph_four_one]

private lemma leakyFortBoundary_cycleGraph_four_zero_two :
    leakyFortBoundary (cycleGraph 4) ({0, 2} : Set (Fin 4)) = ∅ := by
  ext v; rw [mem_leakyFortBoundary_iff]; fin_cases v
  · simp
  · simp only [Set.mem_empty_iff_false, iff_false, not_and]; rintro _ ⟨w, _, hu⟩
    exact absurd ((hu 0 ⟨by decide, by simp⟩).trans (hu 2 ⟨by decide, by simp⟩).symm) (by decide)
  · simp
  · simp only [Set.mem_empty_iff_false, iff_false, not_and]; rintro _ ⟨w, _, hu⟩
    exact absurd ((hu 0 ⟨by decide, by simp⟩).trans (hu 2 ⟨by decide, by simp⟩).symm) (by decide)

private lemma leakyFortBoundary_cycleGraph_four_one_three :
    leakyFortBoundary (cycleGraph 4) ({1, 3} : Set (Fin 4)) = ∅ := by
  have himg : (cycleGraphAddIso 1) '' ({0, 2} : Set (Fin 4)) = {1, 3} := by
    ext x; fin_cases x <;> simp [cycleGraphAddIso_apply]
  rw [← himg, ← Iso.image_leakyFortBoundary (cycleGraphAddIso 1),
    leakyFortBoundary_cycleGraph_four_zero_two, Set.image_empty]

private lemma leakyFortBoundary_cycleGraph_four_of_three_le {F : Set (Fin 4)} (hF : 3 ≤ F.ncard) :
    leakyFortBoundary (cycleGraph 4) F = ∅ := by
  have hsum := Set.ncard_add_ncard_compl F; rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : Fᶜ.ncard ≤ 1) with h0 | h1
  · rw [← compl_compl F, (Set.ncard_eq_zero (Set.toFinite Fᶜ)).mp h0, Set.compl_empty,
      leakyFortBoundary_univ]
  · obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp h1
    rw [← compl_compl F, hv]; ext u; rw [mem_leakyFortBoundary_iff_ncard]
    simp only [Set.mem_empty_iff_false, iff_false, not_and, Set.mem_compl_iff,
      Set.mem_singleton_iff, not_not]; rintro rfl
    have hinter : (cycleGraph 4).neighborSet u ∩ ({u}ᶜ : Set (Fin 4)) =
        (cycleGraph 4).neighborSet u := Set.inter_eq_left.mpr fun w hw hwu ↦
      (cycleGraph 4).ne_of_adj hw (Set.mem_singleton_iff.mp hwu).symm
    rw [hinter, ← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree,
      cycleGraph_degree_three_le (n := 1) (v := u)]; omega

private lemma leakyFortBoundary_cycleGraph_four_zero_one :
    leakyFortBoundary (cycleGraph 4) ({0, 1} : Set (Fin 4)) = {2, 3} := by
  ext v; rw [mem_leakyFortBoundary_iff]; fin_cases v
  · simp
  · simp
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, 1, ⟨by decide, by simp⟩,
      fun w ⟨hw, hw01⟩ ↦ by fin_cases w <;> revert hw hw01 <;> decide⟩⟩
  · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨by simp, 0, ⟨by decide, by simp⟩,
      fun w ⟨hw, hw01⟩ ↦ by fin_cases w <;> revert hw hw01 <;> decide⟩⟩

private lemma leakyFortBoundary_cycleGraph_four_pair_succ (u : Fin 4) :
    leakyFortBoundary (cycleGraph 4) ({u, u + 1} : Set (Fin 4)) = {u + 2, u + 3} := by
  have himg1 : (cycleGraphAddIso u) '' ({0, 1} : Set (Fin 4)) = {u, u + 1} := by
    ext x; simp [cycleGraphAddIso_apply, add_comm]
  have himg2 : (cycleGraphAddIso u) '' ({2, 3} : Set (Fin 4)) = {u + 2, u + 3} := by
    ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      cycleGraphAddIso_apply]
    exact ⟨by rintro ⟨y, rfl | rfl, rfl⟩ <;> [left; right] <;> abel,
      by rintro (rfl | rfl); exacts [⟨2, Or.inl rfl, add_comm _ _⟩, ⟨3, Or.inr rfl, add_comm _ _⟩]⟩
  rw [← himg1, ← himg2, ← Iso.image_leakyFortBoundary (cycleGraphAddIso u),
    leakyFortBoundary_cycleGraph_four_zero_one]

private lemma fin4_add_two_ne_add_three (u : Fin 4) : u + 2 ≠ u + 3 := by fin_cases u <;> decide

private lemma isLeakyFort_one_cycleGraph_four_mp {F : Set (Fin 4)}
    (hF : IsLeakyFort (cycleGraph 4) 1 F) : F = {0, 2} ∨ F = {1, 3} ∨ 3 ≤ F.ncard := by
  obtain ⟨hSne, _, hScard⟩ := hF
  by_cases h3 : 3 ≤ F.ncard
  · exact Or.inr (Or.inr h3)
  · have hpos : 1 ≤ F.ncard := (Set.ncard_pos (Set.toFinite F)).mpr hSne
    rcases (by omega : F.ncard = 2 ∨ F.ncard = 1) with h2 | h1
    · obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp h2
      by_cases hadj : (cycleGraph 4).Adj u v
      · have hbnd : (leakyFortBoundary (cycleGraph 4) {u, v}).ncard = 2 := by
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
          · rw [leakyFortBoundary_cycleGraph_four_pair_succ,
              Set.ncard_pair (fin4_add_two_ne_add_three u)]
          · rw [Set.pair_comm, leakyFortBoundary_cycleGraph_four_pair_succ,
              Set.ncard_pair (fin4_add_two_ne_add_three v)]
        omega
      · fin_cases u <;> fin_cases v <;> (first
          | exact absurd rfl huv | exact absurd (by decide : (cycleGraph 4).Adj _ _) hadj
          | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
          | (rw [Set.pair_comm]; exact Or.inl rfl)
          | (rw [Set.pair_comm]; exact Or.inr (Or.inl rfl)))
    · obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
      rw [leakyFortBoundary_singleton, ← coe_neighborFinset, Set.ncard_coe_finset,
        card_neighborFinset_eq_degree, cycleGraph_degree_three_le (n := 1) (v := v)] at hScard
      omega

/-- Exact characterization of `0`-leaky forts on `cycleGraph 4`. -/
theorem isLeakyFort_zero_cycleGraph_four_iff {F : Set (Fin 4)} :
    IsLeakyFort (cycleGraph 4) 0 F ↔ F = {0, 2} ∨ F = {1, 3} ∨ 3 ≤ F.ncard := by
  refine ⟨fun hF ↦ isLeakyFort_one_cycleGraph_four_mp (hF.mono_leaks (Nat.zero_le 1)), fun hF ↦ ?_⟩
  rcases hF with rfl | rfl | h3
  · exact ⟨⟨0, by simp⟩, Set.toFinite _, by rw [leakyFortBoundary_cycleGraph_four_zero_two]; simp⟩
  · exact ⟨⟨1, by simp⟩, Set.toFinite _, by rw [leakyFortBoundary_cycleGraph_four_one_three]; simp⟩
  · exact ⟨(Set.ncard_pos (Set.toFinite F)).mp (by omega), Set.toFinite _,
      by rw [leakyFortBoundary_cycleGraph_four_of_three_le h3]; simp⟩

/-- On `cycleGraph 4`, `1`-leaky forts coincide with `0`-leaky forts. -/
theorem isLeakyFort_one_cycleGraph_four_iff_zero {F : Set (Fin 4)} :
    IsLeakyFort (cycleGraph 4) 1 F ↔ IsLeakyFort (cycleGraph 4) 0 F :=
  ⟨fun hF ↦ isLeakyFort_zero_cycleGraph_four_iff.mpr (isLeakyFort_one_cycleGraph_four_mp hF),
    fun h ↦ h.mono_leaks (Nat.zero_le 1)⟩

/-- Exact characterization of `1`-leaky forts on `cycleGraph 4`. -/
theorem isLeakyFort_one_cycleGraph_four_iff {F : Set (Fin 4)} :
    IsLeakyFort (cycleGraph 4) 1 F ↔ F = {0, 2} ∨ F = {1, 3} ∨ 3 ≤ F.ncard :=
  isLeakyFort_one_cycleGraph_four_iff_zero.trans isLeakyFort_zero_cycleGraph_four_iff

/-- Negative witness: `{0, 2}` is not a zero forcing set of `cycleGraph 4`. -/
theorem not_isZeroForcingSet_cycleGraph_four_zero_two :
    ¬ (cycleGraph 4).IsZeroForcingSet ({0, 2} : Set (Fin 4)) := by
  rw [← isLeakyForcingSet_zero_iff, isLeakyForcingSet_iff_inter_isLeakyFort]
  intro h; obtain ⟨x, hx02, hx13⟩ :=
    h _ (isLeakyFort_zero_cycleGraph_four_iff.mpr (Or.inr (Or.inl rfl)))
  revert hx02 hx13; fin_cases x <;> decide

/-- Negative witness: `{1, 3}` is not a zero forcing set of `cycleGraph 4`. -/
theorem not_isZeroForcingSet_cycleGraph_four_one_three :
    ¬ (cycleGraph 4).IsZeroForcingSet ({1, 3} : Set (Fin 4)) := by
  rw [← isLeakyForcingSet_zero_iff, isLeakyForcingSet_iff_inter_isLeakyFort]
  intro h; obtain ⟨x, hx13, hx02⟩ := h _ (isLeakyFort_zero_cycleGraph_four_iff.mpr (Or.inl rfl))
  revert hx13 hx02; fin_cases x <;> decide

/-- Negative fort benchmark: no singleton `{v}` is a `1`-leaky fort of `cycleGraph 4`. -/
theorem not_isLeakyFort_one_cycleGraph_four_singleton (v : Fin 4) :
    ¬ IsLeakyFort (cycleGraph 4) 1 ({v} : Set (Fin 4)) := fun h ↦ by
  have hle := h.2.2
  rw [leakyFortBoundary_singleton, ← coe_neighborFinset, Set.ncard_coe_finset,
    card_neighborFinset_eq_degree, cycleGraph_degree_three_le (n := 1) (v := v)] at hle; omega

/-- The leaky fort boundary of `{2, 3}` in `cycleGraph 4` is `{0, 1}`. -/
theorem leakyFortBoundary_cycleGraph_four_two_three :
    leakyFortBoundary (cycleGraph 4) ({2, 3} : Set (Fin 4)) = {0, 1} := by
  simpa using leakyFortBoundary_cycleGraph_four_pair_succ 2

/-- Negative fort benchmark: `{2, 3}` is not a `1`-leaky fort of `cycleGraph 4`. -/
theorem not_isLeakyFort_one_cycleGraph_four_two_three :
    ¬ IsLeakyFort (cycleGraph 4) 1 ({2, 3} : Set (Fin 4)) := fun h ↦ by
  have hle := h.2.2
  rw [leakyFortBoundary_cycleGraph_four_two_three, Set.ncard_pair (by decide)] at hle; omega

/-- Negative fort benchmark: no adjacent pair `{u, v}` is a `1`-leaky fort of `cycleGraph 4`. -/
theorem not_isLeakyFort_one_cycleGraph_four_of_adj {u v : Fin 4}
    (hadj : (cycleGraph 4).Adj u v) : ¬ IsLeakyFort (cycleGraph 4) 1 ({u, v} : Set (Fin 4)) := by
  intro h; have hle := h.2.2
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl <;>
    [rw [leakyFortBoundary_cycleGraph_four_pair_succ,
      Set.ncard_pair (fin4_add_two_ne_add_three u)] at hle;
     rw [Set.pair_comm, leakyFortBoundary_cycleGraph_four_pair_succ,
      Set.ncard_pair (fin4_add_two_ne_add_three v)] at hle] <;> omega

/-- Positive fort benchmark: every singleton `{v}` is a `2`-leaky fort of `cycleGraph 4`. -/
theorem isLeakyFort_two_cycleGraph_four_singleton (v : Fin 4) :
    IsLeakyFort (cycleGraph 4) 2 ({v} : Set (Fin 4)) :=
  isLeakyFort_singleton_of_degree_le (cycleGraph_degree_three_le (n := 1) (v := v)).le

end CycleGraphs

/-! ### 3. Edgeless and Complete Graphs -/

section ExtremalGraphs

variable {V : Type*}

/-- For every `ℓ : ℕ`, `Z_{(ℓ)}(⊥) = Fintype.card V` on any finite vertex type `V`. -/
theorem leakyForcingNumber_bot_of_fintype [Fintype V] (ℓ : ℕ) :
    leakyForcingNumber (⊥ : SimpleGraph V) ℓ = Fintype.card V := by
  classical
  exact leakyForcingNumber_eq_card_of_forall_degree_le fun v ↦ by simp

/-- For `ℓ + 2 ≤ Fintype.card V`, `{v}ᶜ` is an `ℓ`-leaky forcing set of `⊤ : SimpleGraph V`. -/
theorem isLeakyForcingSet_top_compl_singleton [Fintype V] {ℓ : ℕ}
    (hℓ : ℓ + 2 ≤ Fintype.card V) (v : V) :
    IsLeakyForcingSet (⊤ : SimpleGraph V) ℓ ({v}ᶜ : Set V) := by
  rw [isLeakyForcingSet_iff_ncard]; intro L hL
  have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hsum
  have hnot : ¬ ({v}ᶜ : Set V) ⊆ L := fun hsub ↦ by
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite L)).trans hL; omega
  obtain ⟨u, huB, huL⟩ := Set.not_subset.mp hnot
  have hforce : LeakyForces (⊤ : SimpleGraph V) L ({v}ᶜ : Set V) u v := by
    simp only [leakyForces_iff, zeroForces_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
      not_true_eq_false, top_adj, not_false_eq_true, not_not, true_and]
    exact ⟨huL, huB, Set.mem_compl_singleton_iff.mp huB, fun _ _ hw ↦ hw⟩
  have hv_cl : v ∈ leakyForcingClosure (⊤ : SimpleGraph V) L ({v}ᶜ : Set V) :=
    leakyForcingStep_subset_leakyForcingClosure (⊤ : SimpleGraph V) L ({v}ᶜ : Set V)
      ((mem_leakyForcingStep _ _ _ _).mpr (Or.inr ⟨u, hforce⟩))
  exact Set.eq_univ_iff_forall.mpr fun w ↦ (eq_or_ne w v).elim (fun h ↦ h ▸ hv_cl)
    fun hwv ↦ subset_leakyForcingClosure (⊤ : SimpleGraph V) L ({v}ᶜ : Set V) hwv

/-- When `ℓ + 2 ≤ Fintype.card V`, `Z_{(ℓ)}(⊤) = Fintype.card V - 1`. -/
theorem leakyForcingNumber_top_of_add_two_le [Fintype V] {ℓ : ℕ}
    (hℓ : ℓ + 2 ≤ Fintype.card V) :
    leakyForcingNumber (⊤ : SimpleGraph V) ℓ = Fintype.card V - 1 := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
  have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at hsum
  refine le_antisymm ?_ ?_
  · have hle := leakyForcingNumber_le_of_isLeakyForcingSet
      (isLeakyForcingSet_top_compl_singleton hℓ v); omega
  · have hzf : (⊤ : SimpleGraph V).zeroForcingNumber = Fintype.card V - 1 := by
      simpa [Nat.card_eq_fintype_card] using zeroForcingNumber_top (V := V)
    exact hzf ▸ zeroForcingNumber_le_leakyForcingNumber (⊤ : SimpleGraph V) ℓ

/-- When `Fintype.card V ≤ ℓ + 1`, `Z_{(ℓ)}(⊤) = Fintype.card V`. -/
theorem leakyForcingNumber_top_of_card_le_add_one [Fintype V] {ℓ : ℕ}
    (hℓ : Fintype.card V ≤ ℓ + 1) :
    leakyForcingNumber (⊤ : SimpleGraph V) ℓ = Fintype.card V := by
  classical
  refine leakyForcingNumber_eq_card_of_forall_degree_le fun v ↦ ?_
  have hsub : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
    ext w; simp [ne_comm]
  have hdeg : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
    rw [← card_neighborFinset_eq_degree, hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  omega

end ExtremalGraphs

end PaperLib.SimpleGraph
