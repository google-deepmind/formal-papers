module

public import PaperLib.Computability.Complexity.EdmondsMatching.Expand
public import PaperLib.Computability.Complexity.EdmondsMatching.Augment
public import PaperLib.Computability.Complexity.EdmondsMatching.Shrink
public import PaperLib.Computability.Complexity.EdmondsMatching.DualStep
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Edmonds' Maximum Weight Matching Algorithm: Correctness and Termination

This module combines the five primal-dual transition theorems (`expandStep_inv`, `growStep_inv`,
`augmentStep_inv`, `shrinkStep_inv`, and `dualStep_inv`) to prove step-by-step invariant
preservation, `3 * N * N`-step termination via a single integer global potential function, and
complementary-slackness optimality of `edmondsRun` on complete weighted graphs `K_N` (`N ≥ 2` even).

## Main definitions

* `PaperLib.Complexity.Edmonds.globalPotential`: global integer progress measure strictly
  increasing on every non-terminal iteration of `edmondsStep`.

## Main results

* `PaperLib.Complexity.Edmonds.edmondsInit_inv`: `edmondsInit N W` satisfies `EdmondsInv` at
  iteration `0` with `M₀ = W.foldl max 0`.
* `PaperLib.Complexity.Edmonds.edmondsStep_inv`: `edmondsStep N W` preserves `EdmondsInv` (with
  `k + 1`) and `N ≤ st.nextBid`, and strictly increases `globalPotential` whenever
  `2 * st.matching.length ≠ N`.
* `PaperLib.Complexity.Edmonds.edmondsRun_iter_inv`: every iterate `k ≤ 3 * N * N` satisfies
  `EdmondsInv N W T k (W.foldl max 0)` (used both for correctness and polynomial-time size bounds).
* `PaperLib.Complexity.Edmonds.edmondsRun_optimal`: for any `ValidWeightMatrix N W T` with
  `3 * N * N ≤ T`, `(edmondsRun N W).matching` is a maximum-weight perfect matching on
  `{0, …, N - 1}`.

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, Chapter 11.
-/

public section

namespace PaperLib.Complexity.Edmonds

/-! ### Initial state invariant -/

private theorem foldl_max_spec (l : List ℤ) (acc : ℤ) :
    acc ≤ l.foldl max acc ∧
    (∀ x ∈ l, x ≤ l.foldl max acc) ∧
    l.foldl max acc ∈ acc :: l := by
  induction l generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => (by cases h), List.mem_cons_self⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (max acc a)
    refine ⟨(le_max_left acc a).trans h1, fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact (le_max_right acc x).trans h1
      · exact h2 x ht
    · rcases List.mem_cons.mp h3 with heq | ht
      · by_cases h : acc ≤ a
        · rw [heq, max_eq_right h]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [heq, max_eq_left (le_of_not_ge h)]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

/-- Initial state `edmondsInit N W` satisfies `EdmondsInv` at step `0` with `M₀ = W.foldl max 0`
and `nextBid = N`. -/
theorem edmondsInit_inv {N T : ℕ} {W : List ℤ} (hW : ValidWeightMatrix N W T) :
    EdmondsInv N W T 0 (W.foldl max 0) (edmondsInit N W) ∧
    N ≤ (edmondsInit N W).nextBid := by
  obtain ⟨hN2, _, hWlen, _, _, hWnn, hWdvd⟩ := hW
  set M₀ := W.foldl max 0 with hM0_def
  obtain ⟨hM0_nn, hM0_ge, hM0_mem⟩ := foldl_max_spec W 0
  have hW_mem_wGet : ∀ x ∈ W, ∃ u < N, ∃ v < N, wGet N W u v = x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨i / N, Nat.div_lt_of_lt_mul (by omega), i % N, Nat.mod_lt _ (by omega), ?_⟩
    simp_rw [wGet_eq]
    have hidx : i / N * N + i % N = i := by
      have := Nat.div_add_mod i N; rw [Nat.mul_comm]; exact this
    rw [hidx, List.getD_eq_getElem _ _ hi]
  have hM0_dvd : (2 : ℤ) ^ T ∣ M₀ := by
    rcases List.mem_cons.mp hM0_mem with h0 | hW'
    · rw [hM0_def, h0]; exact dvd_zero _
    · obtain ⟨u, hu, v, hv, heq⟩ := hW_mem_wGet _ hW'
      rw [hM0_def, ← heq]; exact hWdvd u hu v hv
  have hwGet_le : ∀ u < N, ∀ v < N, wGet N W u v ≤ M₀ := by
    intro u hu v hv
    have hidx : u * N + v < W.length := by
      rw [hWlen]
      have : u * N + v < (u + 1) * N := by nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right N (by omega))
    simp_rw [wGet_eq]
    rw [List.getD_eq_getElem _ _ hidx]
    exact hM0_ge _ (List.getElem_mem hidx)
  have hM_valid : IsMatchingList N [] :=
    ⟨fun _ h => (by cases h), fun _ _ => by simp⟩
  have hB0 : BlossomInv N W (edmondsInit N W) :=
    ⟨fun _ h => (by cases h), List.nodup_nil, fun _ h => (by cases h),
      fun _ hi => (by simp [edmondsInit_eq] at hi), fun _ hi => by simp [edmondsInit_eq] at hi⟩
  have hT0 : TreeInv N W (edmondsInit N W) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (((List.range N).map fun v => (⟨v, false, none, (0, 0), v⟩ : TreeNode)).map
        TreeNode.pid).Nodup
      rw [List.map_map]
      exact (show (TreeNode.pid ∘ fun v => (⟨v, false, none, (0, 0), v⟩ : TreeNode)) = id from rfl)
        ▸ List.map_id _ ▸ List.nodup_range
    · intro tn htn
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp htn
      exact ⟨v, List.mem_range.mp hv, by simp [edmondsInit_eq, surface_eq, surfaceBlossom?_eq]⟩
    · intro p ⟨v, hv, hsv⟩
      have hpv : p = v := by simpa [edmondsInit_eq, surface_eq, surfaceBlossom?_eq] using hsv.symm
      subst hpv
      simp only [edmondsInit_eq, surfaceMate?_eq, List.find?_nil, Option.map_none,
        Option.isNone_none, true_iff, List.mem_map, List.mem_range]
      exact ⟨⟨p, false, none, (0, 0), p⟩, ⟨p, hv, rfl⟩, rfl, rfl⟩
    · intro tn htn _; obtain ⟨v, _, rfl⟩ := List.mem_map.mp htn; exact ⟨rfl, rfl⟩
    · intro tn htn _ hpar; obtain ⟨v, _, rfl⟩ := List.mem_map.mp htn; cases hpar
    · intro tn htn hodd; obtain ⟨v, _, rfl⟩ := List.mem_map.mp htn; cases hodd
    · exact ⟨fun _ => 0, fun tn htn _ hpar => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp htn; cases hpar⟩
  have hy_get : ∀ v < N, (edmondsInit N W).y.getD v 0 = M₀ := fun v hv => by
    simp_rw [edmondsInit_eq]
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
  refine ⟨⟨hM_valid, by simp [edmondsInit_eq], fun _ h => (by cases h), ?_, fun _ h => (by cases h),
    ?_, fun _ h => (by cases h), ?_, fun _ h => (by cases h), by simp [edmondsInit_eq], hB0, hT0⟩,
    by simp [edmondsInit_eq]⟩
  · intro u hu v hv _
    simp_rw [slack_eq, blossomDualSum_eq]
    rw [hy_get u hu, hy_get v hv]
    simp only [edmondsInit_eq, List.filter_nil, List.map_nil, List.sum_nil, add_zero]
    have := hwGet_le u hu v hv; linarith
  · intro v hv
    rw [hy_get v hv]; simpa using hM0_dvd
  · intro v hv
    rw [hy_get v hv, abs_of_nonneg hM0_nn, pow_zero, one_mul, ← hM0_def]

/-! ### Global potential and single-step progress -/

/-- Global integer progress measure strictly increasing by at least `1` on every non-terminal step
of `edmondsStep`. -/
noncomputable def globalPotential (N : ℕ) (W : List ℤ) (st : EdmondsState) : ℤ := by
  classical
  exact (4 * (N : ℤ) + 2) * (st.matching.length : ℤ) +
    2 * (phasePotential N st + (N : ℤ)) +
    (if HasStructuralStep N W st then 1 else 0)

theorem phasePotential_bounds {N : ℕ} {W : List ℤ} {T k : ℕ} {M₀ : ℤ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hInv : EdmondsInv N W T k M₀ st) :
    -(N : ℤ) ≤ phasePotential N st ∧ phasePotential N st ≤ (N : ℤ) := by
  have hev : evenVertexCount N st ≤ N := by
    simp_rw [evenVertexCount_eq]
    exact (List.length_filter_le _ _).trans (by simp)
  have hnb : nonEvenBlossomCount st ≤ N := by
    simp_rw [nonEvenBlossomCount_eq]
    have hlt := hInv.2.2.2.2.2.2.2.2.2.2.1.two_mul_length_lt (by have := hW.1; omega)
    exact (List.length_filter_le _ _).trans (by omega)
  simp_rw [phasePotential_eq]
  omega

theorem globalPotential_nonneg {N : ℕ} {W : List ℤ} {T k : ℕ} {M₀ : ℤ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hInv : EdmondsInv N W T k M₀ st) :
    0 ≤ globalPotential N W st := by
  have ⟨hlo, _⟩ := phasePotential_bounds hW hInv
  unfold globalPotential
  have h1 : (0 : ℤ) ≤ (4 * (N : ℤ) + 2) * (st.matching.length : ℤ) := by positivity
  split_ifs <;> linarith

theorem globalPotential_lt_of_not_perf {N : ℕ} {W : List ℤ} {T k : ℕ} {M₀ : ℤ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hInv : EdmondsInv N W T k M₀ st)
    (hnot_perf : 2 * st.matching.length ≠ N) :
    globalPotential N W st < 3 * (N : ℤ) * (N : ℤ) := by
  have ⟨_, hhi⟩ := phasePotential_bounds hW hInv
  have hM := hInv.1
  have hsum := sum_incident_eq_two_mul List.nodup_range fun e he =>
    ⟨(hM.1 e he).1, List.mem_range.mpr (by have := hM.1 e he; omega),
      List.mem_range.mpr (hM.1 e he).2⟩
  have hle_sum : ((List.range N).map fun u =>
      (st.matching.filter fun e => e.1 == u || e.2 == u).length).sum ≤ N := by
    have haux : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ u ∈ l, f u ≤ 1) → (l.map f).sum ≤ l.length := by
      intro l f hf; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hf a List.mem_cons_self
        have := ih fun u hu => hf u (List.mem_cons_of_mem _ hu); omega
    simpa using haux (List.range N) _ fun u hu => hM.2 u (List.mem_range.mp hu)
  have hM_le : 2 * (st.matching.length : ℤ) ≤ (N : ℤ) - 2 := by
    have hN2 := hW.1; have hNev := hW.2.1; omega
  have hN2_z : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hW.1
  unfold globalPotential
  have hprod : (4 * (N : ℤ) + 2) * (st.matching.length : ℤ) =
      (2 * (N : ℤ) + 1) * (2 * (st.matching.length : ℤ)) := by ring
  have h1 : (2 * (N : ℤ) + 1) * (2 * (st.matching.length : ℤ)) ≤
      (2 * (N : ℤ) + 1) * ((N : ℤ) - 2) :=
    mul_le_mul_of_nonneg_left hM_le (by linarith)
  split_ifs <;> nlinarith

/-- Single step of `edmondsStep`: preserves `EdmondsInv` (with `k + 1`) and `N ≤ nextBid`, and
strictly increases `globalPotential` whenever `2 * st.matching.length ≠ N`. -/
theorem edmondsStep_inv {N : ℕ} {W : List ℤ} {T k : ℕ} {M₀ : ℤ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hInv : EdmondsInv N W T k M₀ st) (hk : k + 1 ≤ T)
    (hnext_ge : N ≤ st.nextBid) :
    let st' := edmondsStep N W st
    EdmondsInv N W T (k + 1) M₀ st' ∧
    N ≤ st'.nextBid ∧
    (2 * st.matching.length = N → st' = st) ∧
    (2 * st.matching.length ≠ N → globalPotential N W st < globalPotential N W st') := by
  dsimp only
  have hM0_nn : 0 ≤ M₀ := by
    have h0 := hInv.2.2.2.2.2.2.2.1 0 (by have := hW.1; omega)
    have hpow : (0 : ℤ) < (8 : ℤ) ^ k := by positivity
    nlinarith [abs_nonneg (st.y.getD 0 0)]
  have h8 : (8 : ℤ) ^ k * M₀ ≤ (8 : ℤ) ^ (k + 1) * M₀ := by
    have : (8 : ℤ) ^ k ≤ (8 : ℤ) ^ (k + 1) := by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℤ) < 8) k]
    exact mul_le_mul_of_nonneg_right this hM0_nn
  by_cases hperf : 2 * st.matching.length = N
  · have hstep_eq : edmondsStep N W st = st := by simp_rw [edmondsStep_eq]; simp [hperf]
    rw [hstep_eq]
    rcases hInv with ⟨hM, hy_len, hz_nn, hfeas, hM_tight, hy_div, hz_div, hy_bd, hz_bd,
      hnext, hB, hT⟩
    exact ⟨⟨hM, hy_len, hz_nn, hfeas, hM_tight,
      fun v hv => dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hy_div v hv),
      fun B hBm => dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hz_div B hBm),
      fun v hv => (hy_bd v hv).trans h8,
      fun B hBm => (hz_bd B hBm).trans h8,
      by omega, hB, hT⟩, hnext_ge, fun _ => rfl, fun h => absurd hperf h⟩
  · have hperf_b : (2 * st.matching.length == N) = false := beq_eq_false_iff_ne.mpr hperf
    have hB := hInv.2.2.2.2.2.2.2.2.2.2.1
    have hT := hInv.2.2.2.2.2.2.2.2.2.2.2
    -- Helper: strict phasePotential increase with unchanged matching increases globalPotential:
    have hpot_inc : ∀ {st' : EdmondsState}, st'.matching = st.matching →
        phasePotential N st < phasePotential N st' →
        globalPotential N W st < globalPotential N W st' := by
      intro st' hMeq hlt
      unfold globalPotential; rw [hMeq]; split_ifs <;> omega
    -- Unfold `edmondsStep` and match Cases 1, 2, 3a, 3b, 4:
    simp_rw [edmondsStep_eq]
    simp only [hperf_b, Bool.false_eq_true, ↓reduceIte]
    cases hf1 : st.tree.find? (fun tn => tn.isOdd && decide (N ≤ tn.pid) &&
        ((st.blossoms.find? fun B => B.bid == tn.pid).elim false fun B => B.z == 0)) with
    | some tnB =>
      dsimp only
      have htnB_m := List.mem_of_find?_eq_some hf1
      have hp1 := List.find?_some hf1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1
      cases hfB : st.blossoms.find? (fun B => B.bid == tnB.pid) with
      | none => simp [hfB] at hp1
      | some B =>
        dsimp only
        have hBm := List.mem_of_find?_eq_some hfB
        have hpB := List.find?_some hfB
        have hBpid : B.bid = tnB.pid := beq_iff_eq.mp hpB
        have hBz : B.z = 0 := by simpa [hfB] using hp1.2
        obtain ⟨hMeq, hInv', hpot⟩ := expandStep_inv hW hInv hk htnB_m hp1.1.1 hBm hBpid hBz
        exact ⟨hInv', hnext_ge, fun h => absurd h hperf, fun _ => hpot_inc hMeq hpot⟩
    | none =>
      dsimp only
      set pairs := (List.range N).flatMap fun u => (List.range N).map fun v => (u, v)
      have hpairs_mem : ∀ e : ℕ × ℕ, e ∈ pairs ↔ e.1 < N ∧ e.2 < N := fun ⟨u, v⟩ => by
        simp [pairs, List.mem_flatMap, List.mem_map, List.mem_range]
      cases hf2 : pairs.find? (fun e =>
          let p := surface st.blossoms e.1
          let q := surface st.blossoms e.2
          isEven st.tree p && isUnlabeled st.tree q && (slack N W st e.1 e.2 == 0)) with
      | some uv =>
        rcases uv with ⟨u, v⟩
        have huv_lt : u < N ∧ v < N := (hpairs_mem (u, v)).mp (List.mem_of_find?_eq_some hf2)
        have hp2 := List.find?_some hf2
        simp only [Bool.and_eq_true, beq_iff_eq] at hp2
        obtain ⟨r, a, b, hmate⟩ :=
          isUnlabeled_surfaceMate?_isSome hT ⟨v, huv_lt.2, rfl⟩ hp2.1.2
        dsimp only
        rw [hmate]
        obtain ⟨hMeq, hnext_eq, hInv', hpot⟩ :=
          growStep_inv hW hInv hk huv_lt.1 huv_lt.2 hp2.2 hp2.1.1 hp2.1.2 hmate
        exact ⟨hInv', hnext_eq.symm ▸ hnext_ge, fun h => absurd h hperf,
          fun _ => hpot_inc hMeq hpot⟩
      | none =>
        dsimp only
        cases hf3 : pairs.find? (fun e =>
            let p := surface st.blossoms e.1
            let q := surface st.blossoms e.2
            p != q && isEven st.tree p && isEven st.tree q && (slack N W st e.1 e.2 == 0)) with
        | some uv =>
          rcases uv with ⟨u, v⟩
          have huv_lt : u < N ∧ v < N := (hpairs_mem (u, v)).mp (List.mem_of_find?_eq_some hf3)
          have hp3 := List.find?_some hf3
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hp3
          obtain ⟨tp, htp_m, htp_pid, htp_even, htp_find⟩ := exists_of_isEven hp3.1.1.2
          obtain ⟨tq, htq_m, htq_pid, htq_even, htq_find⟩ := exists_of_isEven hp3.1.2
          have hrootP : (treeNode? st.tree (surface st.blossoms u)).elim (surface st.blossoms u)
              TreeNode.root = tp.root := by rw [htp_find]; rfl
          have hrootQ : (treeNode? st.tree (surface st.blossoms v)).elim (surface st.blossoms v)
              TreeNode.root = tq.root := by rw [htq_find]; rfl
          dsimp only
          rw [hrootP, hrootQ]
          by_cases hroot_ne : tp.root ≠ tq.root
          · have hb : (tp.root != tq.root) = true := bne_iff_ne.mpr hroot_ne
            simp only [hb, ↓reduceIte]
            obtain ⟨hMlen, hInv'⟩ := augmentStep_inv hW hInv hk huv_lt.1 huv_lt.2 hp3.2
              htp_m htq_m htp_even htq_even htp_pid htq_pid hroot_ne
            have hpot_lt : globalPotential N W st <
                globalPotential N W
                  (augmentStep N st u v (surface st.blossoms u) (surface st.blossoms v)) := by
              have ⟨_, hhi1⟩ := phasePotential_bounds hW hInv
              have ⟨hlo2, _⟩ := phasePotential_bounds hW hInv'
              unfold globalPotential
              rw [hMlen, Nat.cast_add, Nat.cast_one]
              split_ifs <;> linarith
            exact ⟨hInv', hnext_ge, fun h => absurd h hperf, fun _ => hpot_lt⟩
          · have hroot_eq : tp.root = tq.root := not_ne_iff.mp hroot_ne
            have hb : (tp.root != tq.root) = false := by simp [hroot_eq]
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            have hpq_ne : tp.pid ≠ tq.pid := htp_pid.symm ▸ htq_pid.symm ▸ hp3.1.1.1
            obtain ⟨hMeq, hnext_eq, hInv', hpot⟩ := shrinkStep_inv hW hInv hk hnext_ge
              huv_lt.1 huv_lt.2 hp3.2 htp_m htq_m htp_even htq_even htp_pid htq_pid hpq_ne hroot_eq
            exact ⟨hInv', by omega, fun h => absurd h hperf, fun _ => hpot_inc hMeq hpot⟩
        | none =>
          dsimp only
          -- Case 4: prove `¬HasStructuralStep N W st` from `hf1`, `hf2`, `hf3`:
          have hno_struct : ¬HasStructuralStep N W st := by
            rintro (⟨tn, htn_m, hodd, hge, B, hBm, hBpid, hBz⟩ |
              ⟨u, hu, v, hv, huE, hvU, hsk⟩ | ⟨u, hu, v, hv, hne, huE, hvE, hsk⟩)
            · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hBm
              have hfB : st.blossoms.find? (fun B' => B'.bid == tn.pid) =
                  some st.blossoms[idx] := by
                rw [← hBpid]; exact hB.find_bid_eq hidx
              have hbad := List.find?_eq_none.mp hf1 tn htn_m
              simp [hodd, hge, hfB, hBz] at hbad
            · have hbad := List.find?_eq_none.mp hf2 (u, v) ((hpairs_mem (u, v)).mpr ⟨hu, hv⟩)
              simp [huE, hvU, hsk] at hbad
            · have hbad := List.find?_eq_none.mp hf3 (u, v) ((hpairs_mem (u, v)).mpr ⟨hu, hv⟩)
              simp [hne, huE, hvE, hsk] at hbad
          obtain ⟨hMeq, hnext_eq, hpot_eq, hInv', hstruct'⟩ :=
            dualStep_inv hW hInv hk hperf hno_struct
          have hgp_lt : globalPotential N W st < globalPotential N W (dualStep N W st) := by
            unfold globalPotential
            rw [hMeq, hpot_eq]
            simp only [hno_struct, hstruct', ↓reduceIte]
            omega
          exact ⟨hInv', hnext_eq.symm ▸ hnext_ge, fun h => absurd h hperf, fun _ => hgp_lt⟩

/-! ### Iteration invariant, termination, and optimality -/

/-- Every iterate `k ≤ T` of `edmondsStep` starting from `edmondsInit N W` preserves
`EdmondsInv N W T k (W.foldl max 0)` and `N ≤ nextBid`, and either has already found a perfect
matching or has `globalPotential ≥ k`. -/
theorem edmondsRun_iter_inv {N T : ℕ} {W : List ℤ} (hW : ValidWeightMatrix N W T) :
    ∀ k ≤ T,
      let st := (edmondsStep N W)^[k] (edmondsInit N W)
      EdmondsInv N W T k (W.foldl max 0) st ∧
      N ≤ st.nextBid ∧
      (2 * st.matching.length = N ∨ (k : ℤ) ≤ globalPotential N W st) := by
  intro k hk
  induction k with
  | zero =>
    obtain ⟨hInv0, hnext0⟩ := edmondsInit_inv hW
    exact ⟨hInv0, hnext0, Or.inr (globalPotential_nonneg hW hInv0)⟩
  | succ k' ih =>
    obtain ⟨hInv', hnext', hprog'⟩ := ih (by omega)
    dsimp only
    rw [Function.iterate_succ_apply']
    obtain ⟨hInvS, hnextS, hfixed, hinc⟩ := edmondsStep_inv hW hInv' hk hnext'
    refine ⟨hInvS, hnextS, ?_⟩
    rcases hprog' with hperf | hge
    · left; rw [hfixed hperf]; exact hperf
    · by_cases hp : 2 * ((edmondsStep N W)^[k'] (edmondsInit N W)).matching.length = N
      · left; rw [hfixed hp]; exact hp
      · right; have hlt := hinc hp; omega

/-- **Correctness and Optimality of `edmondsRun`**: for any `ValidWeightMatrix N W T` with
`3 * N * N ≤ T`, `edmondsRun N W` terminates with a perfect matching on `{0, …, N - 1}` whose
total weight is maximal among all perfect matchings on `{0, …, N - 1}`. -/
theorem edmondsRun_optimal {N T : ℕ} {W : List ℤ} (hW : ValidWeightMatrix N W T)
    (hT : 3 * N * N ≤ T) :
    let st := edmondsRun N W
    IsPerfectMatchingList N st.matching ∧
    ∀ M', IsPerfectMatchingList N M' →
      matchingTotalWeight N W M' ≤ matchingTotalWeight N W st.matching := by
  obtain ⟨hInv, _, hprog⟩ := edmondsRun_iter_inv hW (3 * N * N) hT
  have hperf_len : 2 * (edmondsRun N W).matching.length = N := by
    rcases hprog with hperf | hge
    · exact hperf
    · by_contra hne
      have hlt := globalPotential_lt_of_not_perf hW hInv hne
      have hcast : ((3 * N * N : ℕ) : ℤ) = 3 * (N : ℤ) * (N : ℤ) := by push_cast; ring
      change ((3 * N * N : ℕ) : ℤ) ≤
        globalPotential N W ((edmondsStep N W)^[3 * N * N] (edmondsInit N W)) at hge
      linarith
  have hM_perf : IsPerfectMatchingList N (edmondsRun N W).matching := ⟨hInv.1, hperf_len⟩
  have hB := hInv.2.2.2.2.2.2.2.2.2.2.1
  have hB_full : ∀ B ∈ (edmondsRun N W).blossoms,
      ((edmondsRun N W).matching.filter fun e =>
        decide (e.1 ∈ B.members) && decide (e.2 ∈ B.members)).length = B.members.length / 2 := by
    intro B hBm
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hBm
    exact (hB.blossom_full_and_base hInv.1 idx hidx).1
  have hopt := optimal_of_complementary_slackness hInv.2.2.1
    (fun B hBm => ⟨(hB.2.2.1 B hBm).1, (hB.2.2.1 B hBm).2.1, (hB.2.2.1 B hBm).2.2.2⟩)
    hInv.2.2.2.1 hM_perf hInv.2.2.2.2.1 hB_full
  exact ⟨hM_perf, hopt.2⟩

end PaperLib.Complexity.Edmonds
