module

public import PaperLib.Combinatorics.OrderedGraph.MonotonePath
public import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Unordered and Ordered Turán Densities, Interval Colorings, and the Pach–Tardos Theorem

Asymptotic extremal density theory for unordered and ordered simple graphs under standard Lean
axioms, establishing the Erdős–Stone–Simonovits formula for `SimpleGraph.turanDensity` and the
Pach–Tardos formula for `SimpleGraph.orderedTuranDensity` in terms of the interval chromatic
number:

1. **Unordered Erdős–Stone–Simonovits Turán density**: for every finite non-edgeless simple
   graph `F`, `F.turanDensity = 1 - 1 / (F.chromaticNumber.toNat - 1)`, with path specialization
   `(pathGraph n).turanDensity = 0` (Erdős–Stone 1946; Erdős–Simonovits 1966).
2. **Ordered Turán density (`orderedTuranDensity`)**: greatest-lower-bound definition over
   `n ≥ 2`, double-counting antitonicity of `orderedTuranNumber n F / n.choose 2`, convergence as
   `n → ∞`, bounds `0 ≤ F.orderedTuranDensity ≤ 1`, comparison `F.turanDensity ≤
   F.orderedTuranDensity`, and monotonicity under `⊑ₒ`.
3. **Interval colorings and interval chromatic number (`intervalChromaticNumber`)**: proper
   colorings with order-connected color classes (`IsIntervalColoring`, `IntervalColorable`),
   equivalence on finite linearly ordered vertex sets with monotone `Fin n`-colorings, attainment,
   comparison with `chromaticNumber`, ordered-containment monotonicity, and exact evaluations on
   `pathGraph n` and complete graphs `⊤`.
4. **Pach–Tardos ordered Turán density**: for every finite linearly ordered non-edgeless graph
   `F`, `F.orderedTuranDensity = 1 - 1 / (F.intervalChromaticNumber - 1)` (Pach–Tardos 2006),
   together with specializations to monotone paths and cliques.

## Main declarations

- **Unordered Turán density**: `SimpleGraph.turanDensity_eq_one_sub_inv`,
  `SimpleGraph.turanDensity_pathGraph`.
- **Ordered Turán density**: `SimpleGraph.orderedTuranDensity`,
  `SimpleGraph.orderedTuranDensity_def`,
  `SimpleGraph.antitoneOn_orderedTuranNumber_div_choose_two`,
  `SimpleGraph.isGLB_orderedTuranDensity`, `SimpleGraph.orderedTuranDensity_le_div_choose_two`,
  `SimpleGraph.tendsto_orderedTuranDensity`, `SimpleGraph.orderedTuranDensity_nonneg`,
  `SimpleGraph.orderedTuranDensity_le_one`, `SimpleGraph.turanDensity_le_orderedTuranDensity`,
  `SimpleGraph.orderedTuranDensity_mono`.
- **Interval chromatic number**: `SimpleGraph.IsIntervalColoring`,
  `SimpleGraph.isIntervalColoring_def`, `SimpleGraph.isIntervalColoring_iff`,
  `SimpleGraph.IntervalColorable`, `SimpleGraph.intervalColorable_def`,
  `SimpleGraph.intervalColorable_iff_exists_monotone_coloring`,
  `SimpleGraph.intervalChromaticNumber`, `SimpleGraph.intervalChromaticNumber_def`,
  `SimpleGraph.intervalColorable_card`, `SimpleGraph.intervalChromaticNumber_le_iff`,
  `SimpleGraph.intervalColorable_intervalChromaticNumber`,
  `SimpleGraph.two_le_intervalChromaticNumber_of_ne_bot`,
  `SimpleGraph.chromaticNumber_le_intervalChromaticNumber`,
  `SimpleGraph.intervalChromaticNumber_mono`, `SimpleGraph.intervalChromaticNumber_pathGraph`,
  `SimpleGraph.intervalChromaticNumber_top`.
- **Pach–Tardos theorem**: `SimpleGraph.orderedTuranDensity_eq_one_sub_inv`,
  `SimpleGraph.orderedTuranDensity_pathGraph`, `SimpleGraph.orderedTuranDensity_top`.

## References

- P. Erdős and A. H. Stone, *On the structure of linear graphs*, Bull. Amer. Math. Soc. **52**
  (1946), 1087–1091.
- P. Erdős and M. Simonovits, *A limit theorem in graph theory*, Studia Sci. Math. Hungar. **1**
  (1966), 51–57.
- J. Pach and G. Tardos, *Forbidden paths and cycles in ordered graphs and matrices*, Israel J.
  Math. **155** (2006), 359–380.
* Christian Reiher, Vojtěch Rödl, Marcelo Sales, Mathias Schacht, *Relative Tur\'an densities of
  ordered graphs*, arXiv:2501.06853 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset

namespace SimpleGraph

/-! ### 1. Unordered Erdős–Stone–Simonovits Turán density formula -/

section UnorderedTuranDensity

private lemma two_mul_choose_two_real {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
  simpa [Nat.cast_sub hn] using (congrArg Nat.cast h : ((2 * n.choose 2 : ℕ) : ℝ) = _)

private lemma one_sub_inv_le_of_tendsto {u : ℕ → ℝ} {L : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (htto : Tendsto (fun n : ℕ ↦ u n / (n.choose 2 : ℝ)) atTop (nhds L))
    (hle : ∀ n ≥ 2, ((turanGraph n r).edgeFinset.card : ℝ) ≤ u n) :
    1 - 1 / (r : ℝ) ≤ L := by
  by_contra! hlt
  set ε : ℝ := (1 - 1 / (r : ℝ) - L) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp
    (htto.eventually (gt_mem_nhds (show L < L + ε by linarith)))
  let n : ℕ := max (max 2 n₁) (⌈(r : ℝ) / (8 * ε)⌉₊ + 2)
  have hn2 : 2 ≤ n := (le_max_left 2 n₁).trans (le_max_left _ _)
  have hnn₁ : n₁ ≤ n := (le_max_right 2 n₁).trans (le_max_left _ _)
  have hn_ceil : (⌈(r : ℝ) / (8 * ε)⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by
    exact_mod_cast le_max_right (max 2 n₁) (⌈(r : ℝ) / (8 * ε)⌉₊ + 2)
  have hch := two_mul_choose_two_real (by omega : 1 ≤ n)
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hch_pos : 0 < (n.choose 2 : ℝ) := by nlinarith
  have hch_ge : (n : ℝ) - 1 ≤ (n.choose 2 : ℝ) := by nlinarith
  have hr_div : (r : ℝ) / (8 * ε) ≤ (n : ℝ) - 1 := by
    linarith [Nat.le_ceil ((r : ℝ) / (8 * ε))]
  have hr_rem : (r : ℝ) / 8 ≤ ε * (n.choose 2 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (hr_div.trans hch_ge) hε.le
    have hEq : ε * ((r : ℝ) / (8 * ε)) = (r : ℝ) / 8 := by field_simp
    linarith
  have h1r_nonneg : 0 ≤ 1 - 1 / (r : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith [div_le_one_of_le₀ hr1 (by positivity)]
  have hch_le_sq : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
  have hturan := sub_le_card_edgeFinset_turanGraph_real n r (by omega)
  have hu_lt : u n < (L + ε) * (n.choose 2 : ℝ) := (div_lt_iff₀ hch_pos).mp (hn₁ n hnn₁)
  have hu_ge : (1 - 1 / (r : ℝ)) * (n.choose 2 : ℝ) - (r : ℝ) / 8 ≤ u n := by
    linarith [mul_le_mul_of_nonneg_left hch_le_sq h1r_nonneg, hle n hn2]
  have hfin : (1 - 1 / (r : ℝ) - ε) * (n.choose 2 : ℝ) < (L + ε) * (n.choose 2 : ℝ) := by
    linarith
  have hcancel : 1 - 1 / (r : ℝ) - ε < L + ε := lt_of_mul_lt_mul_right hfin hch_pos.le
  dsimp [ε] at hcancel; linarith

private lemma le_one_sub_inv_of_forall_pos {u : ℕ → ℝ} {L : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hL : ∀ n ≥ 2, L ≤ u n / (n.choose 2 : ℝ))
    (hub : ∀ η > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, u n ≤ (1 - 1 / (r : ℝ) + η) * ((n : ℝ) ^ 2 / 2)) :
    L ≤ 1 - 1 / (r : ℝ) := by
  by_contra! hlt
  have h1r_nonneg : 0 ≤ 1 - 1 / (r : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith [div_le_one_of_le₀ hr1 (by positivity)]
  set η : ℝ := (L - (1 - 1 / (r : ℝ))) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨n₀, hn₀⟩ := hub η hη
  let n : ℕ := max (max 2 n₀) (⌈L / η⌉₊ + 1)
  have hn2 : 2 ≤ n := (le_max_left 2 n₀).trans (le_max_left _ _)
  have hnn₀ : n₀ ≤ n := (le_max_right 2 n₀).trans (le_max_left _ _)
  have hn_ceil : (⌈L / η⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast le_max_right (max 2 n₀) (⌈L / η⌉₊ + 1)
  have hch := two_mul_choose_two_real (by omega : 1 ≤ n)
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hch_pos : 0 < (n.choose 2 : ℝ) := by nlinarith
  have hL_lt_ηn : L < η * (n : ℝ) := by
    have hlt_n : L / η < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil (L / η)) (by linarith)
    linarith [(div_lt_iff₀ hη).mp hlt_n]
  have hLn_lt : L * (n : ℝ) < η * (n : ℝ) ^ 2 := by nlinarith
  have hu_ge : L * (n.choose 2 : ℝ) ≤ u n := (le_div_iff₀ hch_pos).mp (hL n hn2)
  have hu_le : u n ≤ (L - η) * ((n : ℝ) ^ 2 / 2) :=
    (show 1 - 1 / (r : ℝ) + η = L - η by dsimp [η]; ring) ▸ hn₀ n hnn₀
  have h2L : 2 * (L * (n.choose 2 : ℝ)) = L * (n : ℝ) ^ 2 - L * (n : ℝ) := by
    linear_combination L * hch
  linarith

private lemma nat_le_floor_of_lt_real {a : ℕ} {x : ℝ} (hlt : (a : ℝ) < x) : a ≤ ⌊x⌋₊ := by
  by_contra! hgt
  have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
  linarith [Nat.lt_floor_add_one x]

/-- **Erdős–Stone–Simonovits Turán density theorem**: for every finite non-edgeless simple graph
`F`, the Turán density equals `1 - 1 / (χ(F) - 1)`. -/
theorem turanDensity_eq_one_sub_inv {W : Type*} [Finite W] (F : SimpleGraph W) (hF : F ≠ ⊥) :
    F.turanDensity = 1 - 1 / ((F.chromaticNumber.toNat : ℝ) - 1) := by
  have := Fintype.ofFinite W
  set k : ℕ := F.chromaticNumber.toNat
  have hne_top : F.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card W, F.colorable_of_fintype⟩
  have hcol_k : F.Colorable k := F.colorable_chromaticNumber_of_fintype
  have hk2 : 2 ≤ k := by
    by_contra! hlt; exact hF (colorable_one_iff.mp (hcol_k.mono (by omega)))
  set r : ℕ := k - 1
  have hr : 1 ≤ r := by omega
  have hr_cast : (r : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [← hr_cast]; apply le_antisymm
  · refine le_one_sub_inv_of_forall_pos hr
      (fun n hn ↦ (isGLB_turanDensity F).1 ⟨n, hn, rfl⟩) (fun η hη ↦ ?_)
    obtain ⟨c⟩ := hcol_k
    let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    have hF_sub : F ⊑ completeEquipartiteGraph (r + 1) (Fintype.card W) := by
      rw [show r + 1 = k by omega]
      exact ⟨⟨⟨fun w ↦ (c w, eW w), fun {u v} huv ↦ c.valid huv⟩,
        fun u v h ↦ eW.injective (congrArg Prod.snd h)⟩⟩
    obtain ⟨n₀, hn₀⟩ := erdos_stone_of_density (r := r) (by omega) (Fintype.card W) hη
    refine ⟨n₀, fun n hn ↦ ?_⟩
    set B : ℝ := (1 - 1 / (r : ℝ) + η) * ((n : ℝ) ^ 2 / 2)
    have hB_nonneg : 0 ≤ B := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hdiv : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1 (by positivity)
      exact mul_nonneg (by linarith) (by positivity)
    have hle_floor : extremalNumber n F ≤ ⌊B⌋₊ := by
      rw [← Fintype.card_fin n, extremalNumber_le_iff]
      intro G _ hfree; refine nat_le_floor_of_lt_real ?_; by_contra! hge
      exact hfree (hF_sub.trans (hn₀ G (by simpa using hn) (by simpa [B] using hge)))
    exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hB_nonneg)
  · refine one_sub_inv_le_of_tendsto hr (tendsto_turanDensity F) (fun n _ ↦ ?_)
    have hr_ne : NeZero r := ⟨by omega⟩
    have hcol_t : (turanGraph n r).Colorable r := Colorable.turanGraph n r
    have hfree : F.Free (turanGraph n r) := by
      rintro ⟨f⟩
      have hle_chr : F.chromaticNumber ≤ (r : ℕ∞) :=
        (Colorable.of_hom f.toHom hcol_t).chromaticNumber_le
      rw [← ENat.natCast_toNat hne_top] at hle_chr
      have : k ≤ r := Nat.cast_le.mp hle_chr
      omega
    have hcard : #(turanGraph n r).edgeFinset ≤ extremalNumber n F := by
      simpa using card_edgeFinset_le_extremalNumber hfree
    exact_mod_cast hcard

/-- Every path graph `pathGraph n` has unordered Turán density `0`. -/
theorem turanDensity_pathGraph (n : ℕ) : (pathGraph n).turanDensity = 0 := by
  by_cases hn : 2 ≤ n
  · have hne : pathGraph n ≠ ⊥ := fun hbot ↦ by
      have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (Or.inl rfl)
      rw [hbot] at hadj; exact hadj
    rw [turanDensity_eq_one_sub_inv (pathGraph n) hne, chromaticNumber_pathGraph n hn]; norm_num
  · have hex0 : extremalNumber 2 (pathGraph n) = 0 := by
      rw [← Nat.le_zero, ← Fintype.card_fin 2, extremalNumber_le_iff]
      intro G _ hfree; exfalso; apply hfree
      interval_cases n
      · exact ⟨⟨⟨Fin.elim0, fun {u} ↦ u.elim0⟩, fun u ↦ u.elim0⟩⟩
      · exact ⟨⟨⟨fun _ ↦ 0, fun {u v} huv ↦ by rw [pathGraph_adj] at huv; omega⟩,
          fun u v _ ↦ Subsingleton.elim u v⟩⟩
    have hle : (pathGraph n).turanDensity ≤ 0 := by
      simpa [hex0] using (isGLB_turanDensity (pathGraph n)).1 ⟨2, Set.mem_Ici.mpr le_rfl, rfl⟩
    exact le_antisymm hle
      ((isGLB_turanDensity (pathGraph n)).2 fun _ ⟨_, _, hx⟩ ↦ hx ▸ by positivity)

end UnorderedTuranDensity

/-! ### 2. Ordered Turán density (`orderedTuranDensity`) -/

section OrderedTuranDensity

/-- The **ordered Turán density** of an ordered graph `F`, defined as the greatest lower bound of
`orderedTuranNumber n F / n.choose 2` over `n ≥ 2`. -/
noncomputable def orderedTuranDensity {W : Type*} [Preorder W] (F : SimpleGraph W) : ℝ :=
  sInf { x : ℝ | ∃ n ∈ Set.Ici 2, (orderedTuranNumber n F : ℝ) / (n.choose 2 : ℝ) = x }

/-- Definitional expansion of `SimpleGraph.orderedTuranDensity`. -/
theorem orderedTuranDensity_def {W : Type*} [Preorder W] (F : SimpleGraph W) :
    F.orderedTuranDensity =
      sInf { x : ℝ | ∃ n ∈ Set.Ici 2, (orderedTuranNumber n F : ℝ) / (n.choose 2 : ℝ) = x } :=
  Eq.symm rfl

private lemma mul_orderedTuranNumber_succ_le {W : Type*} [Preorder W] (F : SimpleGraph W)
    {n : ℕ} (hn : 2 ≤ n) :
    orderedTuranNumber (n + 1) F * (n - 1) ≤ (n + 1) * orderedTuranNumber n F := by
  rw [← Nat.le_div_iff_mul_le (by omega : 0 < n - 1), orderedTuranNumber_le_iff]
  intro G _ hfree; classical
  rw [Nat.le_div_iff_mul_le (by omega : 0 < n - 1)]
  have h_double : #G.edgeFinset • (n - 1) ≤ #(Finset.univ : Finset (Fin (n + 1))) •
      orderedTuranNumber n F := by
    refine card_nsmul_le_card_nsmul' (r := fun (v : Fin (n + 1)) e ↦ v ∉ e) ?_ ?_
    · intro e he
      simp_rw [← Sym2.mem_toFinset, bipartiteBelow, filter_not, filter_mem_eq_inter, univ_inter,
        ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, card_toFinset_mem_edgeFinset ⟨e, he⟩]
      change n - 1 ≤ n + 1 - 2; omega
    · intro v _
      let ι : Fin n ↪ Fin (n + 1) := ⟨v.succAbove, (Fin.strictMono_succAbove v).injective⟩
      let Gv : SimpleGraph (Fin n) := G.comap ι
      have hfree_v : F.OrderedFree Gv := fun ⟨f⟩ ↦
        hfree ⟨OrderedCopy.mk' (ι ∘ f) ((Fin.strictMono_succAbove v).comp f.strictMono)
          (fun hadj ↦ f.map_adj hadj) (ι.injective.comp f.injective)⟩
      have hsub : G.edgeFinset.bipartiteAbove (fun (w : Fin (n + 1)) e ↦ w ∉ e) v ⊆
          Gv.edgeFinset.map ι.sym2Map := by
        intro e he
        rcases mem_filter.mp he with ⟨heG, hve⟩
        induction e using Sym2.ind with | _ x y =>
          rw [mem_edgeFinset, mem_edgeSet] at heG
          have hxv : x ≠ v := fun h ↦ hve (h ▸ Sym2.mem_mk_left x y)
          have hyv : y ≠ v := fun h ↦ hve (h ▸ Sym2.mem_mk_right x y)
          let i : Fin n := (finSuccAboveOrderIso v).symm ⟨x, hxv⟩
          let j : Fin n := (finSuccAboveOrderIso v).symm ⟨y, hyv⟩
          have hi : ι i = x := by
            change (⟨v.succAbove i, v.succAbove_ne i⟩ : { z : Fin (n + 1) // z ≠ v }).val = x
            rw [← finSuccAboveOrderIso_apply, (finSuccAboveOrderIso v).apply_symm_apply]
          have hj : ι j = y := by
            change (⟨v.succAbove j, v.succAbove_ne j⟩ : { z : Fin (n + 1) // z ≠ v }).val = y
            rw [← finSuccAboveOrderIso_apply, (finSuccAboveOrderIso v).apply_symm_apply]
          exact Finset.mem_map.mpr ⟨s(i, j),
            by rw [mem_edgeFinset, mem_edgeSet, comap_adj, hi, hj]; exact heG,
            by simp [Function.Embedding.sym2Map_apply, hi, hj]⟩
      calc #(G.edgeFinset.bipartiteAbove (fun (w : Fin (n + 1)) e ↦ w ∉ e) v)
          ≤ #(Gv.edgeFinset.map ι.sym2Map) := Finset.card_le_card hsub
        _ = #Gv.edgeFinset := Finset.card_map _
        _ ≤ orderedTuranNumber n F := card_edgeFinset_le_orderedTuranNumber hfree_v
  simpa using h_double

/-- The edge-density sequence `orderedTuranNumber n F / n.choose 2` is antitone on `n ≥ 2`. -/
theorem antitoneOn_orderedTuranNumber_div_choose_two {W : Type*} [Preorder W]
    (F : SimpleGraph W) :
    AntitoneOn (fun n : ℕ ↦ (orderedTuranNumber n F : ℝ) / (n.choose 2 : ℝ)) (Set.Ici 2) := by
  apply antitoneOn_nat_Ici_of_succ_le; intro n hn
  have hmul : (orderedTuranNumber (n + 1) F : ℝ) * ((n : ℝ) - 1) ≤
      ((n : ℝ) + 1) * (orderedTuranNumber n F : ℝ) := by
    have hcast : ((orderedTuranNumber (n + 1) F * (n - 1) : ℕ) : ℝ) ≤
        (((n + 1) * orderedTuranNumber n F : ℕ) : ℝ) := by
      exact_mod_cast mul_orderedTuranNumber_succ_le F hn
    simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hcast
  have hch_n := two_mul_choose_two_real (by omega : 1 ≤ n)
  have hch_s := two_mul_choose_two_real (by omega : 1 ≤ n + 1)
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos_n : 0 < (n.choose 2 : ℝ) := by nlinarith
  have hpos_s : 0 < ((n + 1).choose 2 : ℝ) := by push_cast at hch_s; nlinarith
  rw [div_le_div_iff₀ hpos_s hpos_n]; push_cast at hch_s
  have h1 : 2 * ((orderedTuranNumber (n + 1) F : ℝ) * (n.choose 2 : ℝ)) =
      (n : ℝ) * ((orderedTuranNumber (n + 1) F : ℝ) * ((n : ℝ) - 1)) := by
    linear_combination (orderedTuranNumber (n + 1) F : ℝ) * hch_n
  have h2 : 2 * ((orderedTuranNumber n F : ℝ) * ((n + 1).choose 2 : ℝ)) =
      (n : ℝ) * (((n : ℝ) + 1) * (orderedTuranNumber n F : ℝ)) := by
    linear_combination (orderedTuranNumber n F : ℝ) * hch_s
  nlinarith

/-- `F.orderedTuranDensity` is the greatest lower bound of `orderedTuranNumber n F / n.choose 2`
over `n ≥ 2`. -/
theorem isGLB_orderedTuranDensity {W : Type*} [Preorder W] (F : SimpleGraph W) :
    IsGLB { x : ℝ | ∃ n ∈ Set.Ici 2, (orderedTuranNumber n F : ℝ) / (n.choose 2 : ℝ) = x }
      F.orderedTuranDensity :=
  isGLB_csInf ⟨_, 2, Set.mem_Ici.mpr le_rfl, rfl⟩
    ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ by positivity⟩

/-- For every `n ≥ 2`, `F.orderedTuranDensity ≤ orderedTuranNumber n F / n.choose 2`. -/
theorem orderedTuranDensity_le_div_choose_two {W : Type*} [Preorder W] (F : SimpleGraph W)
    {n : ℕ} (hn : 2 ≤ n) :
    F.orderedTuranDensity ≤ (orderedTuranNumber n F : ℝ) / (n.choose 2 : ℝ) :=
  (isGLB_orderedTuranDensity F).1 ⟨n, hn, rfl⟩

/-- As `n → ∞`, `orderedTuranNumber n F / n.choose 2` converges to `F.orderedTuranDensity`. -/
theorem tendsto_orderedTuranDensity {W : Type*} [Preorder W] (F : SimpleGraph W) :
    Tendsto (fun n : ℕ ↦ (orderedTuranNumber n F : ℝ) / (n.choose 2 : ℝ))
      atTop (nhds F.orderedTuranDensity) :=
  Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici
    (antitoneOn_orderedTuranNumber_div_choose_two F) (isGLB_orderedTuranDensity F).bddBelow

/-- Ordered Turán density is nonnegative: `0 ≤ F.orderedTuranDensity`. -/
theorem orderedTuranDensity_nonneg {W : Type*} [Preorder W] (F : SimpleGraph W) :
    0 ≤ F.orderedTuranDensity :=
  (isGLB_orderedTuranDensity F).2 fun _ ⟨_, _, hx⟩ ↦ hx ▸ by positivity

/-- Ordered Turán density is at most `1`: `F.orderedTuranDensity ≤ 1`. -/
theorem orderedTuranDensity_le_one {W : Type*} [Preorder W] (F : SimpleGraph W) :
    F.orderedTuranDensity ≤ 1 := by
  have h2 := orderedTuranDensity_le_div_choose_two F (le_refl 2)
  have hub : (orderedTuranNumber 2 F : ℝ) ≤ ((2 : ℕ).choose 2 : ℝ) := by
    exact_mod_cast orderedTuranNumber_le_choose_two 2 F
  have hch : ((2 : ℕ).choose 2 : ℝ) = 1 := by norm_num
  rw [hch, div_one] at h2; linarith

/-- Unordered Turán density never exceeds ordered Turán density:
`F.turanDensity ≤ F.orderedTuranDensity`. -/
theorem turanDensity_le_orderedTuranDensity {W : Type*} [Preorder W] (F : SimpleGraph W) :
    F.turanDensity ≤ F.orderedTuranDensity := by
  refine (isGLB_orderedTuranDensity F).2 fun _ ⟨n, hn, hx⟩ ↦ hx ▸ ?_
  refine ((isGLB_turanDensity F).1 ⟨n, hn, rfl⟩).trans ?_
  gcongr; exact_mod_cast extremalNumber_le_orderedTuranNumber n F

/-- Ordered Turán density is monotone under ordered containment `F₁ ⊑ₒ F₂`. -/
theorem orderedTuranDensity_mono {W₁ W₂ : Type*} [Preorder W₁] [Preorder W₂]
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (h : F₁ ⊑ₒ F₂) :
    F₁.orderedTuranDensity ≤ F₂.orderedTuranDensity := by
  refine (isGLB_orderedTuranDensity F₂).2 fun _ ⟨n, hn, hx⟩ ↦ hx ▸ ?_
  refine (orderedTuranDensity_le_div_choose_two F₁ hn).trans ?_
  gcongr; exact_mod_cast orderedTuranNumber_mono_right h

end OrderedTuranDensity

/-! ### 3. Interval colorings and interval chromatic number (`intervalChromaticNumber`) -/

section IntervalColoring

/-- A proper vertex coloring `c` of an ordered graph `G` is an **interval coloring** if every
color class `c ⁻¹' {a}` is order-connected in `V`. -/
def IsIntervalColoring {V α : Type*} [Preorder V] {G : SimpleGraph V} (c : G.Coloring α) : Prop :=
  ∀ a : α, Set.OrdConnected (c ⁻¹' {a})

/-- Definitional expansion of `SimpleGraph.IsIntervalColoring`. -/
theorem isIntervalColoring_def {V α : Type*} [Preorder V] {G : SimpleGraph V}
    (c : G.Coloring α) :
    IsIntervalColoring c = ∀ a : α, Set.OrdConnected (c ⁻¹' {a}) := Eq.symm rfl

/-- Characterization of `SimpleGraph.IsIntervalColoring` via order-connected fibers. -/
@[simp]
theorem isIntervalColoring_iff {V α : Type*} [Preorder V] {G : SimpleGraph V}
    {c : G.Coloring α} :
    IsIntervalColoring c ↔ ∀ a : α, Set.OrdConnected (c ⁻¹' {a}) := Iff.rfl

/-- An ordered graph `G` is **interval `n`-colorable** if it admits a proper `Fin n`-coloring
whose color classes are order-connected intervals. -/
def IntervalColorable {V : Type*} [Preorder V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ c : G.Coloring (Fin n), IsIntervalColoring c

/-- Definitional expansion of `SimpleGraph.IntervalColorable`. -/
theorem intervalColorable_def {V : Type*} [Preorder V] (G : SimpleGraph V) (n : ℕ) :
    G.IntervalColorable n = ∃ c : G.Coloring (Fin n), IsIntervalColoring c := Eq.symm rfl

private lemma IntervalColorable.mono {V : Type*} [Preorder V] {G : SimpleGraph V} {m n : ℕ}
    (hmn : m ≤ n) (h : G.IntervalColorable m) : G.IntervalColorable n := by
  rw [intervalColorable_def] at h ⊢; obtain ⟨c, hc⟩ := h
  let c' : G.Coloring (Fin n) := Coloring.mk (fun v ↦ Fin.castLE hmn (c v))
    fun huv hEq ↦ c.valid huv ((Fin.strictMono_castLE hmn).injective hEq)
  refine ⟨c', isIntervalColoring_iff.mpr fun b ↦ ⟨fun x hx y hy z hz ↦ ?_⟩⟩
  have hxy : c x = c y := (Fin.strictMono_castLE hmn).injective
    ((Set.mem_preimage.mp hx).trans (Set.mem_preimage.mp hy).symm)
  have hcz : c z = c x := (isIntervalColoring_iff.mp hc (c x)).out rfl hxy.symm hz
  change Fin.castLE hmn (c z) = b; rw [hcz]; exact hx

/-- On a finite linearly ordered vertex set, `G` is interval `n`-colorable if and only if `G`
admits a monotone proper `Fin n`-coloring. -/
theorem intervalColorable_iff_exists_monotone_coloring {V : Type*} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) (n : ℕ) :
    G.IntervalColorable n ↔ ∃ c : G.Coloring (Fin n), Monotone c := by
  have := Fintype.ofFinite V
  rw [intervalColorable_def]; constructor
  · rintro ⟨c, hc⟩; rw [isIntervalColoring_iff] at hc
    let fiber (v : V) : Finset V := Finset.univ.filter (fun x : V ↦ c x = c v)
    have hmem_self (v : V) : v ∈ fiber v := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
    let μ (v : V) : V := (fiber v).min' ⟨v, hmem_self v⟩
    have hμ_col (v : V) : c (μ v) = c v := (Finset.mem_filter.mp ((fiber v).min'_mem _)).2
    have hμ_le (v : V) : μ v ≤ v := (fiber v).min'_le v (hmem_self v)
    have hμ_eq_of_col {u v : V} (hcv : c u = c v) : μ u = μ v := by
      have hfib : fiber u = fiber v := by ext x; simp [fiber, hcv]
      simp only [μ, hfib]
    have hμ_mono : Monotone μ := fun u v huv ↦ by
      rcases le_total (μ u) (μ v) with hle | hge
      · exact hle
      · have hcu : c (μ u) = c v := (hc (c v)).out (hμ_col v) rfl ⟨hge, (hμ_le u).trans huv⟩
        rw [hμ_col u] at hcu; exact (hμ_eq_of_col hcu).le
    let T : Finset V := Finset.univ.image μ
    have hT_card : #T ≤ n := by
      have hinj : Set.InjOn c (T : Set V) := fun x hx y hy hxy ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
        rw [hμ_col u, hμ_col v] at hxy; exact hμ_eq_of_col hxy
      exact (Finset.card_le_card_of_injOn c (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
        (Finset.card_fin n)
    let e : T ≃o Fin #T := (T.orderIsoOfFin rfl).symm
    let f (v : V) : Fin n :=
      Fin.castLE hT_card (e ⟨μ v, Finset.mem_image_of_mem μ (Finset.mem_univ v)⟩)
    refine ⟨Coloring.mk f (fun {u v} huv hEq ↦ ?_), fun u v huv ↦
      (Fin.strictMono_castLE hT_card).monotone (e.monotone (hμ_mono huv))⟩
    have hμeq : μ u = μ v :=
      congrArg Subtype.val (e.injective ((Fin.strictMono_castLE hT_card).injective hEq))
    exact c.valid huv (by rw [← hμ_col u, hμeq, hμ_col v])
  · rintro ⟨c, hc⟩
    refine ⟨c, isIntervalColoring_iff.mpr fun a ↦ ⟨fun x hx y hy z hz ↦ ?_⟩⟩
    exact le_antisymm ((hc hz.2).trans_eq hy) (Eq.symm hx |>.trans_le (hc hz.1))

/-- The **interval chromatic number** `χ_<(G)` of an ordered graph `G`: the minimum `n : ℕ` for
which `G` is interval `n`-colorable (`0` if none exists). -/
noncomputable def intervalChromaticNumber {V : Type*} [Preorder V] (G : SimpleGraph V) : ℕ :=
  sInf { n : ℕ | G.IntervalColorable n }

/-- Definitional expansion of `SimpleGraph.intervalChromaticNumber`. -/
theorem intervalChromaticNumber_def {V : Type*} [Preorder V] (G : SimpleGraph V) :
    G.intervalChromaticNumber = sInf { n : ℕ | G.IntervalColorable n } := Eq.symm rfl

/-- Every finite linearly ordered graph `G` on `V` is interval `|V|`-colorable. -/
theorem intervalColorable_card {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    G.IntervalColorable (Fintype.card V) := by
  rw [intervalColorable_iff_exists_monotone_coloring]
  let e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  exact ⟨Coloring.mk e (fun huv hEq ↦ huv.ne (e.injective hEq)), e.monotone⟩

/-- Every finite linearly ordered graph `G` is interval colorable with `G.intervalChromaticNumber`
colors. -/
theorem intervalColorable_intervalChromaticNumber {V : Type*} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) : G.IntervalColorable G.intervalChromaticNumber := by
  have := Fintype.ofFinite V
  rw [intervalChromaticNumber_def]
  exact Nat.sInf_mem (s := { n : ℕ | G.IntervalColorable n })
    ⟨Fintype.card V, G.intervalColorable_card⟩

/-- Characterization of `G.intervalChromaticNumber ≤ n` via `G.IntervalColorable n`. -/
theorem intervalChromaticNumber_le_iff {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} {n : ℕ} :
    G.intervalChromaticNumber ≤ n ↔ G.IntervalColorable n :=
  ⟨fun h ↦ G.intervalColorable_intervalChromaticNumber.mono h,
    fun h ↦ intervalChromaticNumber_def G ▸ Nat.sInf_le h⟩

/-- The unordered chromatic number never exceeds the interval chromatic number:
`G.chromaticNumber ≤ G.intervalChromaticNumber`. -/
theorem chromaticNumber_le_intervalChromaticNumber {V : Type*} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) : G.chromaticNumber ≤ (G.intervalChromaticNumber : ℕ∞) := by
  obtain ⟨c, _⟩ := (intervalColorable_def G G.intervalChromaticNumber).mp
    G.intervalColorable_intervalChromaticNumber
  exact Colorable.chromaticNumber_le ⟨c⟩

/-- Every finite linearly ordered non-edgeless graph has interval chromatic number at least
`2`. -/
theorem two_le_intervalChromaticNumber_of_ne_bot {V : Type*} [Finite V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G ≠ ⊥) : 2 ≤ G.intervalChromaticNumber := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra! hno
    exact hG (SimpleGraph.ext (funext₂ fun u v ↦ propext ⟨fun h ↦ (hno u v h).elim, False.elim⟩))
  obtain ⟨u, v, huv⟩ := hex
  exact Nat.cast_le.mp
    ((two_le_chromaticNumber_of_adj huv).trans G.chromaticNumber_le_intervalChromaticNumber)

/-- Interval chromatic number is monotone under ordered containment `F ⊑ₒ G`. -/
theorem intervalChromaticNumber_mono {V W : Type*} [Finite V] [LinearOrder V]
    [Finite W] [LinearOrder W] {F : SimpleGraph W} {G : SimpleGraph V} (h : F ⊑ₒ G) :
    F.intervalChromaticNumber ≤ G.intervalChromaticNumber := by
  rw [intervalChromaticNumber_le_iff, intervalColorable_iff_exists_monotone_coloring]
  obtain ⟨f⟩ := h
  obtain ⟨c, hc⟩ := (intervalColorable_iff_exists_monotone_coloring G _).mp
    G.intervalColorable_intervalChromaticNumber
  exact ⟨c.comap f.toHom, hc.comp f.monotone⟩

private lemma strictMono_of_monotone_pathGraph_coloring {n m : ℕ}
    {c : (pathGraph n).Coloring (Fin m)} (hc : Monotone c) : StrictMono c := by
  intro i j hij
  suffices h : ∀ d : ℕ, ∀ y : Fin n, y.val = i.val + d + 1 → c i < c y from
    h (j.val - i.val - 1) j (by omega)
  intro d; induction d with
  | zero =>
    intro y hy
    exact lt_of_le_of_ne (hc (show i ≤ y by change i.val ≤ y.val; omega))
      (c.valid (pathGraph_adj.mpr (Or.inl (by omega))))
  | succ d ih =>
    intro y hy
    let y' : Fin n := ⟨i.val + d + 1, by omega⟩
    exact (ih y' rfl).trans
      (lt_of_le_of_ne (hc (show y' ≤ y by change y'.val ≤ y.val; dsimp [y']; omega))
        (c.valid (pathGraph_adj.mpr (Or.inl (by dsimp [y']; omega)))))

/-- The monotone path `pathGraph n` has interval chromatic number `n`. -/
@[simp]
theorem intervalChromaticNumber_pathGraph (n : ℕ) :
    (pathGraph n).intervalChromaticNumber = n := by
  apply le_antisymm
  · simpa using intervalChromaticNumber_le_iff.mpr (pathGraph n).intervalColorable_card
  · obtain ⟨c, hc⟩ := (intervalColorable_iff_exists_monotone_coloring (pathGraph n) _).mp
      (pathGraph n).intervalColorable_intervalChromaticNumber
    simpa using Fintype.card_le_of_injective c
      (strictMono_of_monotone_pathGraph_coloring hc).injective

/-- The complete ordered graph `⊤` on `V` has interval chromatic number `|V|`. -/
@[simp]
theorem intervalChromaticNumber_top {V : Type*} [Fintype V] [LinearOrder V] :
    (⊤ : SimpleGraph V).intervalChromaticNumber = Fintype.card V := by
  apply le_antisymm
  · exact intervalChromaticNumber_le_iff.mpr (⊤ : SimpleGraph V).intervalColorable_card
  · have hle : (Fintype.card V : ℕ∞) ≤ ((⊤ : SimpleGraph V).intervalChromaticNumber : ℕ∞) := by
      rw [← chromaticNumber_top]
      exact (⊤ : SimpleGraph V).chromaticNumber_le_intervalChromaticNumber
    exact Nat.cast_le.mp hle

end IntervalColoring

/-! ### 4. The Pach–Tardos theorem (`orderedTuranDensity_eq_one_sub_inv`) -/

section PachTardos

private lemma exists_ordered_blocks_of_disjoint {V : Type*} [LinearOrder V] (t : ℕ) :
    ∀ (r : ℕ) (A : Fin r → Finset V),
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
      (∀ i, r * t ≤ #(A i)) →
      ∃ (σ : Equiv.Perm (Fin r)) (B : Fin r → Finset V),
        (∀ i, B i ⊆ A (σ i) ∧ #(B i) = t) ∧
        ∀ ⦃i j : Fin r⦄, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact fun r _ _ _ ↦ ⟨1, fun _ ↦ ∅, fun _ ↦ ⟨Finset.empty_subset _, Finset.card_empty⟩,
      fun _ _ _ _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
  · intro r; induction r with
    | zero => exact fun _ _ _ ↦ ⟨1, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ r ih =>
      intro A hdisj hcard
      have ht_le (i : Fin (r + 1)) : t ≤ #(A i) := by nlinarith [hcard i]
      let e (i : Fin (r + 1)) : Fin #(A i) ↪o V := (A i).orderEmbOfFin rfl
      let emb (i : Fin (r + 1)) : Fin t ↪ V :=
        ⟨fun k ↦ e i ⟨k.val, k.isLt.trans_le (ht_le i)⟩, fun k₁ k₂ h ↦
          Fin.ext (congrArg (fun z : Fin #(A i) ↦ z.val) ((e i).injective h))⟩
      let S (i : Fin (r + 1)) : Finset V := Finset.univ.map (emb i)
      have hS_sub (i : Fin (r + 1)) : S i ⊆ A i := fun x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.orderEmbOfFin_mem (A i) rfl _
      have hS_card (i : Fin (r + 1)) : #(S i) = t := by simp [S]
      let m (i : Fin (r + 1)) : V := e i ⟨t - 1, (Nat.sub_lt ht zero_lt_one).trans_le (ht_le i)⟩
      have hS_le_m {i : Fin (r + 1)} {x : V} (hx : x ∈ S i) : x ≤ m i := by
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
        exact (e i).monotone (show (⟨k.val, _⟩ : Fin #(A i)) ≤ ⟨t - 1, _⟩ from by
          change k.val ≤ t - 1; omega)
      have hm_lt_sdiff {i : Fin (r + 1)} {y : V} (hy : y ∈ A i \ S i) : m i < y := by
        rw [Finset.mem_sdiff] at hy
        obtain ⟨l, rfl⟩ : y ∈ Set.range (e i) := by rw [Finset.range_orderEmbOfFin]; exact hy.1
        have hlt_l : ¬ l.val < t := fun hlt ↦
          hy.2 (Finset.mem_map.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        exact (e i).strictMono (show (⟨t - 1, _⟩ : Fin #(A i)) < l by change t - 1 < l.val; omega)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
      let A' (j : Fin r) : Finset V := A (i₀.succAbove j) \ S (i₀.succAbove j)
      have hdisj' : Pairwise (fun j₁ j₂ ↦ Disjoint (A' j₁) (A' j₂)) := fun j₁ j₂ hj ↦
        (hdisj ((Fin.strictMono_succAbove i₀).injective.ne hj)).mono
          Finset.sdiff_subset Finset.sdiff_subset
      have hcard' (j : Fin r) : r * t ≤ #(A' j) := by
        rw [Finset.card_sdiff_of_subset (hS_sub _), hS_card]
        have := hcard (i₀.succAbove j); have : (r + 1) * t = r * t + t := by ring
        omega
      obtain ⟨σ', B', hB', hord'⟩ := ih A' hdisj' hcard'
      let f : Fin (r + 1) → Fin (r + 1) := Fin.cons i₀ (fun j ↦ i₀.succAbove (σ' j))
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ j₂ => exact absurd hab.symm (Fin.succAbove_ne i₀ (σ' j₂))
        | succ j₁ =>
          cases b using Fin.cases with
          | zero => exact absurd hab (Fin.succAbove_ne i₀ (σ' j₁))
          | succ j₂ =>
            exact congrArg Fin.succ (σ'.injective ((Fin.strictMono_succAbove i₀).injective hab))
      refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
        Fin.cons (S i₀) B', fun a ↦ ?_, fun a b hab x hx y hy ↦ ?_⟩
      · cases a using Fin.cases with
        | zero => exact ⟨hS_sub i₀, hS_card i₀⟩
        | succ j => exact ⟨(hB' j).1.trans Finset.sdiff_subset, (hB' j).2⟩
      · cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact absurd hab (lt_irrefl 0)
          | succ j₂ =>
            exact ((hS_le_m hx).trans (hi₀ _ (Finset.mem_univ _))).trans_lt
              (hm_lt_sdiff ((hB' j₂).1 hy))
        | succ j₁ =>
          cases b using Fin.cases with
          | zero => exact absurd hab (Nat.not_lt_zero _)
          | succ j₂ => exact hord' (Fin.succ_lt_succ_iff.mp hab) x hx y hy

/-- **Pach–Tardos theorem**: for every finite linearly ordered non-edgeless graph `F`, the ordered
Turán density equals `1 - 1 / (χ_<(F) - 1)`. -/
theorem orderedTuranDensity_eq_one_sub_inv {W : Type*} [Finite W] [LinearOrder W]
    (F : SimpleGraph W) (hF : F ≠ ⊥) :
    F.orderedTuranDensity = 1 - 1 / ((F.intervalChromaticNumber : ℝ) - 1) := by
  have := Fintype.ofFinite W
  set k : ℕ := F.intervalChromaticNumber
  have hk2 : 2 ≤ k := two_le_intervalChromaticNumber_of_ne_bot hF
  set r : ℕ := k - 1
  have hr : 1 ≤ r := by omega
  have hr_cast : (r : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [← hr_cast]; apply le_antisymm
  · refine le_one_sub_inv_of_forall_pos hr
      (fun n hn ↦ orderedTuranDensity_le_div_choose_two F hn) (fun η hη ↦ ?_)
    set t : ℕ := Fintype.card W
    obtain ⟨n₀, hn₀⟩ := erdos_stone_of_density (r := r) (by omega) (k * t) hη
    refine ⟨n₀, fun n hn ↦ ?_⟩
    set M : ℝ := (1 - 1 / (r : ℝ) + η) * ((n : ℝ) ^ 2 / 2)
    have hM_nonneg : 0 ≤ M := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hdiv : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1 (by positivity)
      exact mul_nonneg (by linarith) (by positivity)
    have hle_floor : orderedTuranNumber n F ≤ ⌊M⌋₊ := by
      rw [orderedTuranNumber_le_iff]
      intro G _ hfree; classical
      refine nat_le_floor_of_lt_real ?_; by_contra! hge
      have hge' : (1 - 1 / (r : ℝ) + η) * ((Fintype.card (Fin n) : ℝ) ^ 2 / 2) ≤
          ((@edgeFinset _ G G.fintypeEdgeSet).card : ℝ) := by
        have hEq_card : (@edgeFinset _ G _).card = (@edgeFinset _ G G.fintypeEdgeSet).card :=
          congrArg Finset.card (congrArg (@edgeFinset _ G) (Subsingleton.elim _ _))
        rw [← hEq_card, Fintype.card_fin]; exact hge
      have hES : completeEquipartiteGraph k (k * t) ⊑ G := by
        have hES' := hn₀ G (by simpa using hn) hge'
        rwa [show r + 1 = k by omega] at hES'
      obtain ⟨φ⟩ := hES
      let A (i : Fin k) : Finset (Fin n) := Finset.univ.map
        ⟨fun j : Fin (k * t) ↦ φ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp (φ.injective h)).2⟩
      have hdisj : Pairwise (fun i₁ i₂ ↦ Disjoint (A i₁) (A i₂)) := fun i₁ i₂ hne ↦
        Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hv₁
          obtain ⟨j₂, _, hEq⟩ := Finset.mem_map.mp hv₂
          exact hne (Prod.ext_iff.mp (φ.injective hEq.symm)).1
      obtain ⟨σ, B, hB, hord⟩ := exists_ordered_blocks_of_disjoint t k A hdisj (by simp [A])
      obtain ⟨c, hc⟩ := (intervalColorable_iff_exists_monotone_coloring F k).mp
        F.intervalColorable_intervalChromaticNumber
      let idx : W ≃o Fin t := (Fintype.orderIsoFinOfCardEq W rfl).symm
      let eB (i : Fin k) : Fin t ↪o Fin n := (B i).orderEmbOfFin (hB i).2
      let ψ (w : W) : Fin n := eB (c w) (idx w)
      have hψ_mem (w : W) : ψ w ∈ B (c w) := Finset.orderEmbOfFin_mem (B (c w)) (hB (c w)).2 _
      have hψ_mono : StrictMono ψ := fun w₁ w₂ hw ↦ by
        rcases eq_or_lt_of_le (hc hw.le) with hEq | hlt
        · dsimp only [ψ]; rw [hEq]; exact (eB (c w₂)).strictMono (idx.strictMono hw)
        · exact hord hlt (ψ w₁) (hψ_mem w₁) (ψ w₂) (hψ_mem w₂)
      have hψ_adj : ∀ {u v : W}, F.Adj u v → G.Adj (ψ u) (ψ v) := fun {u v} huv ↦ by
        obtain ⟨j₁, _, hu_eq⟩ := Finset.mem_map.mp ((hB (c u)).1 (hψ_mem u))
        obtain ⟨j₂, _, hv_eq⟩ := Finset.mem_map.mp ((hB (c v)).1 (hψ_mem v))
        rw [← hu_eq, ← hv_eq]; exact φ.toHom.map_adj (σ.injective.ne (c.valid huv))
      exact hfree ⟨OrderedCopy.ofStrictMono ψ hψ_mono hψ_adj⟩
    exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hM_nonneg)
  · refine one_sub_inv_le_of_tendsto hr (tendsto_orderedTuranDensity F) (fun n _ ↦ ?_)
    let c : (orderedTuranGraph r n).Coloring (Fin r) :=
      Coloring.mk (fun v ↦ ⟨turanBlock r n v, turanBlock_lt hr v⟩)
        fun {u v} huv hEq ↦ ((orderedTuranGraph_adj r n).mp huv) (congrArg Fin.val hEq)
    have hicol : (orderedTuranGraph r n).IntervalColorable r :=
      (intervalColorable_iff_exists_monotone_coloring _ r).mpr
        ⟨c, fun _ _ huv ↦ turanBlock_mono r n huv⟩
    have hfree : F.OrderedFree (orderedTuranGraph r n) := fun hsub ↦ by
      have h1 := intervalChromaticNumber_mono hsub
      have h2 := intervalChromaticNumber_le_iff.mpr hicol
      omega
    have hcard : #(turanGraph n r).edgeFinset ≤ orderedTuranNumber n F := by
      have hEq : #(orderedTuranGraph r n).edgeFinset = #(turanGraph n r).edgeFinset := by
        rw [card_edgeFinset_orderedTuranGraph, turanEdgeCount_eq_turanNumber]
      exact hEq ▸ card_edgeFinset_le_orderedTuranNumber hfree
    exact_mod_cast hcard

/-- For `k ≥ 1`, the monotone path `pathGraph (k + 1)` has ordered Turán density `(k - 1) / k`. -/
theorem orderedTuranDensity_pathGraph {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph (k + 1)).orderedTuranDensity = ((k : ℝ) - 1) / (k : ℝ) := by
  have hne : pathGraph (k + 1) ≠ ⊥ := fun hbot ↦ by
    have hadj : (pathGraph (k + 1)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      pathGraph_adj.mpr (Or.inl rfl)
    rw [hbot] at hadj; exact hadj
  rw [orderedTuranDensity_eq_one_sub_inv (pathGraph (k + 1)) hne,
    intervalChromaticNumber_pathGraph]
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  push_cast; rw [add_sub_cancel_right, one_sub_div hk0]

/-- For `r ≥ 2`, the complete ordered graph `⊤` on `Fin r` has ordered Turán density
`(r - 2) / (r - 1)`. -/
theorem orderedTuranDensity_top {r : ℕ} (hr : 2 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).orderedTuranDensity = ((r : ℝ) - 2) / ((r : ℝ) - 1) := by
  have hne : (⊤ : SimpleGraph (Fin r)) ≠ ⊥ := fun hbot ↦ by
    have hadj : (⊤ : SimpleGraph (Fin r)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [hbot] at hadj; exact hadj
  rw [orderedTuranDensity_eq_one_sub_inv (⊤ : SimpleGraph (Fin r)) hne,
    intervalChromaticNumber_top, Fintype.card_fin]
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rw [one_sub_div hr1]; ring

end PachTardos

end SimpleGraph
