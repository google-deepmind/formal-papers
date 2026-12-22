module

public import PaperLib.Computability.Complexity.EdmondsMatching.Grow
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Edmonds' Maximum Weight Matching Algorithm: Dual Update (Case 4)

This module proves invariant preservation, exact slack updates, parity-divisibility and magnitude
bounds, and tightness progress for `dualStep` (Case 4 of Edmonds' primal-dual blossom algorithm).

## Main definitions

* `PaperLib.Complexity.Edmonds.HasStructuralStep`: predicate asserting that one of the three
  structural cases (Case 1: zero-dual ODD blossom; Case 2: tight EVEN--UNLABELED edge;
  Case 3: tight edge between distinct EVEN surface pseudonodes) is available.

## Main results

* `PaperLib.Complexity.Edmonds.dualStep_inv`: when `2 * st.matching.length ≠ N` and
  `¬HasStructuralStep N W st`, `dualStep N W st` preserves `EdmondsInv` (advancing `k` to `k + 1`),
  preserves `st.matching`, `st.nextBid`, and `phasePotential`, and makes
  `HasStructuralStep N W (dualStep N W st)` hold so no two dual updates occur consecutively.

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*,
  Springer, Chapter 11.
-/

public section

namespace PaperLib.Complexity.Edmonds

/-- Whether a structural transition (Case 1: zero-dual ODD surface blossom, Case 2: tight
EVEN--UNLABELED edge, or Case 3: tight edge between two distinct EVEN surface pseudonodes) is
currently enabled in `st`. -/
@[expose] def HasStructuralStep (N : ℕ) (W : List ℤ) (st : EdmondsState) : Prop :=
  (∃ tn ∈ st.tree, tn.isOdd = true ∧ N ≤ tn.pid ∧
    ∃ B ∈ st.blossoms, B.bid = tn.pid ∧ B.z = 0) ∨
  (∃ u < N, ∃ v < N, isEven st.tree (surface st.blossoms u) = true ∧
    isUnlabeled st.tree (surface st.blossoms v) = true ∧ slack N W st u v = 0) ∨
  (∃ u < N, ∃ v < N, surface st.blossoms u ≠ surface st.blossoms v ∧
    isEven st.tree (surface st.blossoms u) = true ∧
    isEven st.tree (surface st.blossoms v) = true ∧ slack N W st u v = 0)

/-! ### Helper lemmas for `listMinInt`, `div2Nonneg`, and label-exclusivity -/

theorem listMinInt_spec {l : List ℤ} (hne : l ≠ []) (d : ℤ) :
    listMinInt l d ∈ l ∧ ∀ x ∈ l, listMinInt l d ≤ x := by
  have hfold : ∀ (xs : List ℤ) (acc : ℤ),
      xs.foldl min acc ∈ acc :: xs ∧
      xs.foldl min acc ≤ acc ∧
      ∀ x ∈ xs, xs.foldl min acc ≤ x := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨List.mem_cons_self, le_rfl, fun _ h => by cases h⟩
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons]
      obtain ⟨hmem, hle_acc, hle_t⟩ := ih (min acc a)
      refine ⟨?_, hle_acc.trans (min_le_left _ _), fun x hx => ?_⟩
      · rcases List.mem_cons.mp hmem with heq | ht
        · by_cases h : acc ≤ a
          · rw [heq, min_eq_left h]; exact List.mem_cons_self
          · rw [heq, min_eq_right (le_of_not_ge h)]
            exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
      · rcases List.mem_cons.mp hx with rfl | ht
        · exact hle_acc.trans (min_le_right _ _)
        · exact hle_t x ht
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hmem, hle_a, hle_t⟩ := hfold t a
  refine ⟨hmem, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | ht
  · exact hle_a
  · exact hle_t x ht

theorem div2Nonneg_spec {z : ℤ} (hnn : 0 ≤ z) (heven : (2 : ℤ) ∣ z) :
    0 ≤ div2Nonneg z ∧ 2 * div2Nonneg z = z := by
  obtain ⟨q, rfl⟩ := heven
  have hq_nn : 0 ≤ q := by omega
  have htoNat : (2 * q).toNat = 2 * q.toNat := by omega
  simp_rw [div2Nonneg_eq]
  rw [htoNat, Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_right _ (by omega)]
  omega

theorem div2Nonneg_dvd {z : ℤ} {m : ℕ} (hnn : 0 ≤ z) (hdvd : (2 : ℤ) ^ (m + 1) ∣ z) :
    (2 : ℤ) ^ m ∣ div2Nonneg z := by
  obtain ⟨q, rfl⟩ := hdvd
  have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ (m + 1) * q :=
    dvd_mul_of_dvd_left (by rw [pow_succ']; exact dvd_mul_right _ _) q
  have hmul := (div2Nonneg_spec hnn h2).2
  have hpow : (2 : ℤ) ^ (m + 1) * q = 2 * ((2 : ℤ) ^ m * q) := by rw [pow_succ']; ring
  exact ⟨q, by linarith⟩

private theorem isEven_and_isOdd_false (tree : List TreeNode) (p : ℕ) :
    ¬(isEven tree p = true ∧ isOdd tree p = true) := by
  rintro ⟨h1, h2⟩
  simp_rw [isEven_eq] at h1; simp_rw [isOdd_eq] at h2
  cases ht : treeNode? tree p with
  | none => simp [ht] at h1
  | some tn =>
    simp only [ht, Option.elim_some, Bool.not_eq_true'] at h1
    simp only [ht, Option.elim_some] at h2
    rw [h1] at h2; cases h2

private theorem isEven_and_isUnlabeled_false (tree : List TreeNode) (p : ℕ) :
    ¬(isEven tree p = true ∧ isUnlabeled tree p = true) := by
  rintro ⟨h1, h2⟩
  simp_rw [isEven_eq] at h1; simp_rw [isUnlabeled_eq] at h2
  cases ht : treeNode? tree p with
  | none => simp [ht] at h1
  | some tn => simp [ht] at h2

private theorem isOdd_and_isUnlabeled_false (tree : List TreeNode) (p : ℕ) :
    ¬(isOdd tree p = true ∧ isUnlabeled tree p = true) := by
  rintro ⟨h1, h2⟩
  simp_rw [isOdd_eq] at h1; simp_rw [isUnlabeled_eq] at h2
  cases ht : treeNode? tree p with
  | none => simp [ht] at h1
  | some tn => simp [ht] at h2

private theorem label_cases (tree : List TreeNode) (p : ℕ) :
    isEven tree p = true ∨ isOdd tree p = true ∨ isUnlabeled tree p = true := by
  simp_rw [isEven_eq, isOdd_eq, isUnlabeled_eq]
  cases ht : treeNode? tree p with
  | none => right; right; simp
  | some tn => cases tn.isOdd <;> simp

private def labelDelta (tree : List TreeNode) (delta : ℤ) (p : ℕ) : ℤ :=
  if isEven tree p then -delta else if isOdd tree p then delta else 0

private theorem blossomDualSum_map_dual {N : ℕ} {W : List ℤ} {st : EdmondsState}
    (hB : BlossomInv N W st) (hT : TreeInv N W st) (delta : ℤ)
    {u v : ℕ} (hu : u < N) (hv : v < N) (hne : u ≠ v) :
    let blossoms' := st.blossoms.map fun B =>
      if isEven st.tree B.bid then { B with z := B.z + 2 * delta }
      else if isOdd st.tree B.bid then { B with z := B.z - 2 * delta }
      else B
    blossomDualSum blossoms' u v =
      if surface st.blossoms u = surface st.blossoms v then
        blossomDualSum st.blossoms u v - 2 * labelDelta st.tree delta (surface st.blossoms u)
      else 0 := by
  dsimp only
  set f : Blossom → Blossom := fun B =>
    if isEven st.tree B.bid then { B with z := B.z + 2 * delta }
    else if isOdd st.tree B.bid then { B with z := B.z - 2 * delta }
    else B
  have hf_mem : ∀ B, (f B).members = B.members := fun B => by
    dsimp [f]; split_ifs <;> rfl
  have hf_z : ∀ B, (f B).z = B.z - 2 * labelDelta st.tree delta B.bid := fun B => by
    dsimp [f, labelDelta]
    by_cases he : isEven st.tree B.bid = true
    · simp [he]
    · by_cases ho : isOdd st.tree B.bid = true
      · simp [he, ho]
      · simp [he, ho]
  -- Non-surface blossoms have `labelDelta = 0` because every node in `st.tree` is surface!
  have hnon_surf_zero : ∀ B ∈ st.blossoms, u ∈ B.members → v ∈ B.members →
      surface st.blossoms u ≠ B.bid → labelDelta st.tree delta B.bid = 0 := by
    intro B hBm huB _ hne_s
    have hnone : treeNode? st.tree B.bid = none := by
      rw [treeNode?_eq, List.find?_eq_none]
      intro tn htn hbeq
      have hpid := beq_iff_eq.mp hbeq
      obtain ⟨w, hw, hsw⟩ := hT.2.1 tn htn
      have hsurf_B : surface st.blossoms u = B.bid := by
        have := hB.surface_eq_of_mem_surface hw (by
          rw [hsw, hpid, hB.membersOf_blossom hBm]; exact huB)
        exact this.trans (hsw.trans hpid)
      exact hne_s hsurf_B
    simp [labelDelta, isEven_eq, isOdd_eq, hnone]
  have hsum_diff : ∀ (L : List Blossom),
      blossomDualSum (L.map f) u v = blossomDualSum L u v -
        ((L.filter fun B => decide (u ∈ B.members) && decide (v ∈ B.members)).map fun B =>
          2 * labelDelta st.tree delta B.bid).sum := by
    intro L; induction L with
    | nil => simp [blossomDualSum_eq]
    | cons B Bs ih =>
      simp_rw [blossomDualSum_eq] at ih ⊢
      simp only [List.map_cons, List.filter_cons, hf_mem]
      cases decide (u ∈ B.members) && decide (v ∈ B.members)
      · exact ih
      · simp only [↓reduceIte, List.map_cons, List.sum_cons, hf_z]; linarith
  rw [hsum_diff st.blossoms]
  by_cases hsurf_eq : surface st.blossoms u = surface st.blossoms v
  · simp only [hsurf_eq, ↓reduceIte]
    -- Since `u ≠ v` and `surface u = surface v`, `surfaceBlossom? u = some B0`!
    have hspec := hB.surfaceBlossom?_spec u
    cases hs : surfaceBlossom? st.blossoms u with
    | none =>
      rw [hs] at hspec
      have hspecV := hB.surfaceBlossom?_spec v
      cases hsV : surfaceBlossom? st.blossoms v with
      | none =>
        rw [hsV] at hspecV
        exact absurd (hspec.2.symm.trans (hsurf_eq.trans hspecV.2)) hne
      | some Bv =>
        rw [hsV] at hspecV
        have hge := (hB.1 Bv hspecV.1).1
        have : u = Bv.bid := hspec.2.symm.trans (hsurf_eq.trans hspecV.2.2.1)
        omega
    | some B0 =>
      rw [hs] at hspec
      obtain ⟨hB0_m, huB0, hB0_surf, _, _⟩ := hspec
      have hvB0 : v ∈ B0.members := by
        have h1 := hB.mem_membersOf_surface hv
        rw [← hsurf_eq, hB0_surf, hB.membersOf_blossom hB0_m] at h1; exact h1
      have hB0_in_filt : B0 ∈ st.blossoms.filter (fun B =>
          decide (u ∈ B.members) && decide (v ∈ B.members)) :=
        List.mem_filter.mpr ⟨hB0_m, by simp [huB0, hvB0]⟩
      have hnd_filt : (st.blossoms.filter fun B =>
          decide (u ∈ B.members) && decide (v ∈ B.members)).Nodup :=
        (List.Nodup.of_map Blossom.bid hB.2.1).filter _
      have hzero_other : ∀ B ∈ st.blossoms.filter (fun B =>
          decide (u ∈ B.members) && decide (v ∈ B.members)), B ≠ B0 →
          2 * labelDelta st.tree delta B.bid = 0 := by
        intro B hBf hneB
        have ⟨hBm, hends⟩ := List.mem_filter.mp hBf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hends
        have hne_bid : surface st.blossoms u ≠ B.bid := by
          rw [hB0_surf]; intro h
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB0_m
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hBm
          have := hB.idx_eq_of_bid_eq hi hj h
          subst this; exact hneB rfl
        rw [hnon_surf_zero B hBm hends.1 hends.2 hne_bid, mul_zero]
      have hsum_single : ∀ (L : List Blossom) (x : Blossom) (g : Blossom → ℤ),
          L.Nodup → x ∈ L → (∀ y ∈ L, y ≠ x → g y = 0) → (L.map g).sum = g x := by
        intro L x g hnd hx hzero
        induction L with
        | nil => cases hx
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hx with rfl | hxt
          · have ht0 : (t.map g).sum = 0 := by
              have : t.map g = t.map (fun _ => (0 : ℤ)) := List.map_congr_left fun y hy =>
                hzero y (List.mem_cons_of_mem _ hy) (fun h => hnd.1 (h ▸ hy))
              rw [this]; simp
            rw [ht0, add_zero]
          · have ha0 : g a = 0 := hzero a List.mem_cons_self (fun h => hnd.1 (h ▸ hxt))
            rw [ha0, zero_add]
            exact ih hnd.2 hxt fun y hy hne => hzero y (List.mem_cons_of_mem _ hy) hne
      rw [hsum_single _ B0 _ hnd_filt hB0_in_filt hzero_other, ← hB0_surf, hsurf_eq]
  · simp only [hsurf_eq, ↓reduceIte]
    have hfilt_nil : (st.blossoms.filter fun B =>
        decide (u ∈ B.members) && decide (v ∈ B.members)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro B hBm hboth
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
      exact hsurf_eq (hB.surface_const_on_blossom hBm hboth.1 hboth.2)
    rw [hB.blossomDualSum_eq_zero_of_surface_ne hsurf_eq, hfilt_nil]
    simp

/-! ### Main theorem: `dualStep_inv` -/

/-- **Case 4 (Dual Update) Invariant and Tightness Progress**: when `st` is not yet a perfect
matching and no structural transition (Cases 1--3) is available, `dualStep N W st` preserves
`EdmondsInv` (with `k + 1`), preserves `st.matching`, `st.nextBid`, and `phasePotential`, and
enables a structural transition on the resulting state. -/
theorem dualStep_inv {N : ℕ} {W : List ℤ} {T k : ℕ} {M₀ : ℤ} {st : EdmondsState}
    (hW : ValidWeightMatrix N W T) (hInv : EdmondsInv N W T k M₀ st) (hk : k + 1 ≤ T)
    (hnot_perf : 2 * st.matching.length ≠ N)
    (_hno_struct : ¬HasStructuralStep N W st) :
    let st' := dualStep N W st
    st'.matching = st.matching ∧
    st'.nextBid = st.nextBid ∧
    phasePotential N st' = phasePotential N st ∧
    EdmondsInv N W T (k + 1) M₀ st' ∧
    HasStructuralStep N W st' := by
  rcases hInv with ⟨hM, hy_len, hz_nn, hfeas, hM_tight, hy_div, hz_div, hy_bd, hz_bd,
    hnext, hB, hT⟩
  have hM0_nn : 0 ≤ M₀ := by
    have h0 := hy_bd 0 (by have := hW.1; omega)
    have hpow : (0 : ℤ) < (8 : ℤ) ^ k := by positivity
    nlinarith [abs_nonneg (st.y.getD 0 0)]
  -- Divisibility of every edge slack by `2 ^ (T - k)`:
  have hslack_div : ∀ u < N, ∀ v < N, (2 : ℤ) ^ (T - k) ∣ slack N W st u v := by
    intro u hu v hv
    simp_rw [slack_eq]
    have hdu := hy_div u hu
    have hdv := hy_div v hv
    have hdW : (2 : ℤ) ^ (T - k) ∣ wGet N W u v :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hW.2.2.2.2.2.2 u hu v hv)
    have hdB : (2 : ℤ) ^ (T - k) ∣ blossomDualSum st.blossoms u v := by
      simp_rw [blossomDualSum_eq]
      have haux : ∀ (L : List Blossom), (∀ B ∈ L, (2 : ℤ) ^ (T - k) ∣ B.z) →
          (2 : ℤ) ^ (T - k) ∣ (L.map Blossom.z).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact dvd_add (hL a List.mem_cons_self)
            (ih fun B hBm => hL B (List.mem_cons_of_mem _ hBm))
      exact haux _ fun B hBm => hz_div B (List.mem_filter.mp hBm).1
    exact dvd_sub (dvd_add (dvd_add hdu hdv) hdB) hdW
  have h2_dvd_slack : ∀ u < N, ∀ v < N, (2 : ℤ) ∣ slack N W st u v := fun u hu v hv =>
    dvd_trans (by rw [show (2 : ℤ) = (2 : ℤ) ^ 1 by norm_num]; exact pow_dvd_pow 2 (by omega))
      (hslack_div u hu v hv)
  have h2_dvd_z : ∀ B ∈ st.blossoms, (2 : ℤ) ∣ B.z := fun B hBm =>
    dvd_trans (by rw [show (2 : ℤ) = (2 : ℤ) ^ 1 by norm_num]; exact pow_dvd_pow 2 (by omega))
      (hz_div B hBm)
  -- Name the lists in `dualStep`:
  set pairs := (List.range N).flatMap fun u => (List.range N).map fun v => (u, v)
  have hpairs_mem : ∀ e : ℕ × ℕ, e ∈ pairs ↔ e.1 < N ∧ e.2 < N := by
    intro ⟨u, v⟩
    simp [pairs, List.mem_flatMap, List.mem_map, List.mem_range]
  set d2List := (pairs.filter fun e =>
    let p := surface st.blossoms e.1
    let q := surface st.blossoms e.2
    p != q && isEven st.tree p && isEven st.tree q).map fun e =>
      div2Nonneg (slack N W st e.1 e.2)
  set d1List := (pairs.filter fun e =>
    let p := surface st.blossoms e.1
    let q := surface st.blossoms e.2
    isEven st.tree p && isUnlabeled st.tree q).map fun e =>
      slack N W st e.1 e.2
  set d3List := (st.blossoms.filter fun B => isOdd st.tree B.bid).map fun B => div2Nonneg B.z
  set allList := d2List ++ d1List ++ d3List
  set delta := listMinInt allList 0
  -- Find two distinct exposed EVEN surface pseudonodes → `d2List ≠ []` and `delta ≤ 8^k * M₀`:
  obtain ⟨p₁, p₂, hp12_ne, ⟨v₁, hv₁, hs₁⟩, ⟨v₂, hv₂, hs₂⟩, hexp₁, hexp₂⟩ :=
    hB.exists_two_exposed_surface hW.2.1 hM hnot_perf
  obtain ⟨t₁, ht₁_m, ht₁_pid, ht₁_par⟩ := (hT.2.2.1 p₁ ⟨v₁, hv₁, hs₁⟩).mp hexp₁
  obtain ⟨t₂, ht₂_m, ht₂_pid, ht₂_par⟩ := (hT.2.2.1 p₂ ⟨v₂, hv₂, hs₂⟩).mp hexp₂
  have hp1_even : isEven st.tree p₁ = true :=
    ht₁_pid ▸ isEven_of_mem hT ht₁_m (hT.2.2.2.1 t₁ ht₁_m ht₁_par).1
  have hp2_even : isEven st.tree p₂ = true :=
    ht₂_pid ▸ isEven_of_mem hT ht₂_m (hT.2.2.2.1 t₂ ht₂_m ht₂_par).1
  have hv12_in_d2 : div2Nonneg (slack N W st v₁ v₂) ∈ d2List := by
    refine List.mem_map.mpr ⟨(v₁, v₂),
      List.mem_filter.mpr ⟨(hpairs_mem (v₁, v₂)).mpr ⟨hv₁, hv₂⟩, ?_⟩, rfl⟩
    simp [hs₁, hs₂, hp12_ne, hp1_even, hp2_even]
  have hall_ne : allList ≠ [] := fun h => by
    have : div2Nonneg (slack N W st v₁ v₂) ∈ allList :=
      List.mem_append_left _ (List.mem_append_left _ hv12_in_d2)
    rw [h] at this; cases this
  obtain ⟨hdelta_mem, hdelta_le⟩ := listMinInt_spec hall_ne 0
  -- Upper bound `delta ≤ 8^k * M₀`:
  have hdelta_le_M : delta ≤ (8 : ℤ) ^ k * M₀ := by
    have h1 := hdelta_le _ (List.mem_append_left _ (List.mem_append_left _ hv12_in_d2))
    have hne12 : v₁ ≠ v₂ := fun h => hp12_ne (hs₁.symm.trans ((congrArg _ h).trans hs₂))
    have h2mul := (div2Nonneg_spec (hfeas v₁ hv₁ v₂ hv₂ hne12) (h2_dvd_slack v₁ hv₁ v₂ hv₂)).2
    have hbd_sk : slack N W st v₁ v₂ ≤ 2 * ((8 : ℤ) ^ k * M₀) := by
      simp_rw [slack_eq]
      rw [hB.blossomDualSum_eq_zero_of_surface_ne (by rw [hs₁, hs₂]; exact hp12_ne)]
      have hy1 := (abs_le.mp (hy_bd v₁ hv₁)).2
      have hy2 := (abs_le.mp (hy_bd v₂ hv₂)).2
      have hw12 := hW.2.2.2.2.2.1 v₁ hv₁ v₂ hv₂
      linarith
    linarith
  -- Nonnegativity `0 ≤ delta` AND divisibility `2 ^ (T - (k + 1)) ∣ delta`:
  have hall_prop : ∀ x ∈ allList, 0 ≤ x ∧ (2 : ℤ) ^ (T - (k + 1)) ∣ x := by
    intro x hx
    rw [List.mem_append, List.mem_append] at hx
    rcases hx with (h2 | h1) | h3
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
      obtain ⟨he_p, he_c⟩ := List.mem_filter.mp he
      obtain ⟨h1lt, h2lt⟩ := (hpairs_mem e).mp he_p
      simp only [Bool.and_eq_true, bne_iff_ne] at he_c
      have hne_e : e.1 ≠ e.2 := fun h => he_c.1.1 (congrArg _ h)
      have hnn := hfeas e.1 h1lt e.2 h2lt hne_e
      have hdvd : (2 : ℤ) ^ (T - (k + 1) + 1) ∣ slack N W st e.1 e.2 := by
        rw [show T - (k + 1) + 1 = T - k by omega]; exact hslack_div e.1 h1lt e.2 h2lt
      exact ⟨(div2Nonneg_spec hnn (h2_dvd_slack e.1 h1lt e.2 h2lt)).1, div2Nonneg_dvd hnn hdvd⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      obtain ⟨he_p, he_c⟩ := List.mem_filter.mp he
      obtain ⟨h1lt, h2lt⟩ := (hpairs_mem e).mp he_p
      simp only [Bool.and_eq_true] at he_c
      have hne_e : e.1 ≠ e.2 := fun h =>
        isEven_and_isUnlabeled_false st.tree (surface st.blossoms e.1)
          ⟨he_c.1, h ▸ he_c.2⟩
      exact ⟨hfeas e.1 h1lt e.2 h2lt hne_e,
        dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hslack_div e.1 h1lt e.2 h2lt)⟩
    · obtain ⟨B, hB_f, rfl⟩ := List.mem_map.mp h3
      have hBm := (List.mem_filter.mp hB_f).1
      have hnn := hz_nn B hBm
      have hdvd : (2 : ℤ) ^ (T - (k + 1) + 1) ∣ B.z := by
        rw [show T - (k + 1) + 1 = T - k by omega]; exact hz_div B hBm
      exact ⟨(div2Nonneg_spec hnn (h2_dvd_z B hBm)).1, div2Nonneg_dvd hnn hdvd⟩
  obtain ⟨hdelta_nn, hdelta_div⟩ := hall_prop delta hdelta_mem
  -- Characterize `st' = dualStep N W st`:
  set st' := dualStep N W st
  have hy'_len : st'.y.length = N := by
    change ((List.range N).map _).length = N; simp
  have hy'_getD : ∀ v < N,
      st'.y.getD v 0 = st.y.getD v 0 + labelDelta st.tree delta (surface st.blossoms v) := by
    intro v hv
    change ((List.range N).map _).getD v 0 = _
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, List.getElem_range]
    dsimp only [labelDelta]
    split_ifs <;> ring
  have hB'_eq : st'.blossoms = st.blossoms.map (fun B =>
      if isEven st.tree B.bid then { B with z := B.z + 2 * delta }
      else if isOdd st.tree B.bid then { B with z := B.z - 2 * delta }
      else B) := rfl
  have hB'_same : ∀ B : Blossom,
      let fB := if isEven st.tree B.bid then { B with z := B.z + 2 * delta }
        else if isOdd st.tree B.bid then { B with z := B.z - 2 * delta }
        else B
      fB.bid = B.bid ∧ fB.members = B.members ∧ fB.cycle = B.cycle ∧
      fB.cycleEdges = B.cycleEdges ∧ fB.z = B.z - 2 * labelDelta st.tree delta B.bid := by
    intro B; dsimp only [labelDelta]; split_ifs <;> refine ⟨rfl, rfl, rfl, rfl, by ring⟩
  have hsurf_eq : ∀ w, surface st'.blossoms w = surface st.blossoms w := by
    intro w; simp_rw [surface_eq, surfaceBlossom?_eq]
    rw [hB'_eq, ← List.map_reverse]
    have haux : ∀ (L : List Blossom),
        ((L.map fun B => if isEven st.tree B.bid then { B with z := B.z + 2 * delta }
          else if isOdd st.tree B.bid then { B with z := B.z - 2 * delta } else B).find?
            (fun B => decide (w ∈ B.members))).elim w Blossom.bid =
        (L.find? fun B => decide (w ∈ B.members)).elim w Blossom.bid := by
      intro L; induction L with
      | nil => rfl
      | cons B Bs ih =>
        simp only [List.map_cons, List.find?_cons, (hB'_same B).2.1]
        cases decide (w ∈ B.members)
        · exact ih
        · simp [(hB'_same B).1]
    exact haux st.blossoms.reverse
  have hmemOf_eq : ∀ c, membersOf N st'.blossoms c = membersOf N st.blossoms c := by
    intro c; simp_rw [membersOf_eq]; split_ifs
    · rfl
    · rw [hB'_eq]
      have haux : ∀ (L : List Blossom),
          ((L.map fun B => if isEven st.tree B.bid then { B with z := B.z + 2 * delta }
            else if isOdd st.tree B.bid then { B with z := B.z - 2 * delta } else B).find?
              fun B => B.bid == c).elim [] Blossom.members =
          (L.find? fun B => B.bid == c).elim [] Blossom.members := by
        intro L; induction L with
        | nil => rfl
        | cons B Bs ih =>
          simp only [List.map_cons, List.find?_cons, (hB'_same B).1]
          cases B.bid == c
          · exact ih
          · simp [(hB'_same B).2.1]
      exact haux st.blossoms
  have hmate_eq : ∀ p, surfaceMate? st'.blossoms st.matching p =
      surfaceMate? st.blossoms st.matching p := fun p => by
    simp_rw [surfaceMate?_eq]; simp only [hsurf_eq]
  -- Exact slack formulas for `st'`:
  have hslack_same : ∀ u < N, ∀ v < N, u ≠ v → surface st.blossoms u = surface st.blossoms v →
      slack N W st' u v = slack N W st u v := by
    intro u hu v hv hne hse
    simp_rw [slack_eq]
    rw [hy'_getD u hu, hy'_getD v hv, hB'_eq,
      blossomDualSum_map_dual hB hT delta hu hv hne]
    simp only [hse, ↓reduceIte]
    ring
  have hslack_diff : ∀ u < N, ∀ v < N, surface st.blossoms u ≠ surface st.blossoms v →
      slack N W st' u v = slack N W st u v +
        labelDelta st.tree delta (surface st.blossoms u) +
        labelDelta st.tree delta (surface st.blossoms v) := by
    intro u hu v hv hne_s
    have hne : u ≠ v := fun h => hne_s (congrArg _ h)
    simp_rw [slack_eq]
    rw [hy'_getD u hu, hy'_getD v hv, hB'_eq,
      blossomDualSum_map_dual hB hT delta hu hv hne]
    simp only [hne_s, ↓reduceIte, hB.blossomDualSum_eq_zero_of_surface_ne hne_s]
    ring
  -- Check feasibility `0 ≤ slack' u v` for all `u ≠ v`:
  have hfeas' : ∀ u < N, ∀ v < N, u ≠ v → 0 ≤ slack N W st' u v := by
    intro u hu v hv hne
    by_cases hse : surface st.blossoms u = surface st.blossoms v
    · rw [hslack_same u hu v hv hne hse]; exact hfeas u hu v hv hne
    · rw [hslack_diff u hu v hv hse]
      have hsk_nn := hfeas u hu v hv hne
      rcases label_cases st.tree (surface st.blossoms u) with huE | huO | huU <;>
        rcases label_cases st.tree (surface st.blossoms v) with hvE | hvO | hvU
      · -- EVEN - EVEN
        have hmem : div2Nonneg (slack N W st u v) ∈ d2List :=
          List.mem_map.mpr ⟨(u, v), List.mem_filter.mpr
            ⟨(hpairs_mem (u, v)).mpr ⟨hu, hv⟩, by simp [hse, huE, hvE]⟩, rfl⟩
        have hle := hdelta_le _ (List.mem_append_left _ (List.mem_append_left _ hmem))
        have h2mul := (div2Nonneg_spec hsk_nn (h2_dvd_slack u hu v hv)).2
        simp only [labelDelta, huE, hvE, ↓reduceIte]; linarith
      · -- EVEN - ODD
        have hnotE : isEven st.tree (surface st.blossoms v) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, hvO⟩
        simp only [labelDelta, huE, hnotE, hvO, Bool.false_eq_true, ↓reduceIte]; linarith
      · -- EVEN - UNLABELED
        have hmem : slack N W st u v ∈ d1List :=
          List.mem_map.mpr ⟨(u, v), List.mem_filter.mpr
            ⟨(hpairs_mem (u, v)).mpr ⟨hu, hv⟩, by simp [huE, hvU]⟩, rfl⟩
        have hle := hdelta_le _ (List.mem_append_left _ (List.mem_append_right _ hmem))
        have hnotE : isEven st.tree (surface st.blossoms v) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isUnlabeled_false _ _ ⟨h, hvU⟩
        have hnotO : isOdd st.tree (surface st.blossoms v) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isOdd_and_isUnlabeled_false _ _ ⟨h, hvU⟩
        simp only [labelDelta, huE, hnotE, hnotO, Bool.false_eq_true, ↓reduceIte]; linarith
      · -- ODD - EVEN
        have hnotE : isEven st.tree (surface st.blossoms u) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, huO⟩
        simp only [labelDelta, hnotE, huO, hvE, Bool.false_eq_true, ↓reduceIte]; linarith
      · -- ODD - ODD
        have hnotEu : isEven st.tree (surface st.blossoms u) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, huO⟩
        have hnotEv : isEven st.tree (surface st.blossoms v) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, hvO⟩
        simp only [labelDelta, hnotEu, huO, hnotEv, hvO, Bool.false_eq_true, ↓reduceIte]; linarith
      · -- ODD - UNLABELED
        have hnotEu : isEven st.tree (surface st.blossoms u) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, huO⟩
        have hnotEv : isEven st.tree (surface st.blossoms v) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isUnlabeled_false _ _ ⟨h, hvU⟩
        have hnotOv : isOdd st.tree (surface st.blossoms v) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isOdd_and_isUnlabeled_false _ _ ⟨h, hvU⟩
        simp only [labelDelta, hnotEu, huO, hnotEv, hnotOv, Bool.false_eq_true, ↓reduceIte]
        linarith
      · -- UNLABELED - EVEN
        have hmem : slack N W st v u ∈ d1List :=
          List.mem_map.mpr ⟨(v, u), List.mem_filter.mpr
            ⟨(hpairs_mem (v, u)).mpr ⟨hv, hu⟩, by simp [hvE, huU]⟩, rfl⟩
        have hle := hdelta_le _ (List.mem_append_left _ (List.mem_append_right _ hmem))
        rw [slack_comm hW st hv hu] at hle
        have hnotEu : isEven st.tree (surface st.blossoms u) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isUnlabeled_false _ _ ⟨h, huU⟩
        have hnotOu : isOdd st.tree (surface st.blossoms u) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isOdd_and_isUnlabeled_false _ _ ⟨h, huU⟩
        simp only [labelDelta, hnotEu, hnotOu, hvE, Bool.false_eq_true, ↓reduceIte]; linarith
      · -- UNLABELED - ODD
        have hnotEu : isEven st.tree (surface st.blossoms u) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isUnlabeled_false _ _ ⟨h, huU⟩
        have hnotOu : isOdd st.tree (surface st.blossoms u) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isOdd_and_isUnlabeled_false _ _ ⟨h, huU⟩
        have hnotEv : isEven st.tree (surface st.blossoms v) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, hvO⟩
        simp only [labelDelta, hnotEu, hnotOu, hnotEv, hvO, Bool.false_eq_true, ↓reduceIte]
        linarith
      · -- UNLABELED - UNLABELED
        have hnotEu : isEven st.tree (surface st.blossoms u) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isUnlabeled_false _ _ ⟨h, huU⟩
        have hnotOu : isOdd st.tree (surface st.blossoms u) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isOdd_and_isUnlabeled_false _ _ ⟨h, huU⟩
        have hnotEv : isEven st.tree (surface st.blossoms v) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isUnlabeled_false _ _ ⟨h, hvU⟩
        have hnotOv : isOdd st.tree (surface st.blossoms v) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isOdd_and_isUnlabeled_false _ _ ⟨h, hvU⟩
        simp only [labelDelta, hnotEu, hnotOu, hnotEv, hnotOv, Bool.false_eq_true, ↓reduceIte]
        linarith
  -- Check tightness of all matching edges `e ∈ st.matching`:
  have hM_tight' : ∀ e ∈ st.matching, slack N W st' e.1 e.2 = 0 := by
    intro e he
    have hlt := hM.1 e he
    have hsk0 := hM_tight e he
    by_cases hse : surface st.blossoms e.1 = surface st.blossoms e.2
    · rw [hslack_same e.1 (by omega) e.2 hlt.2 (Nat.ne_of_lt hlt.1) hse]; exact hsk0
    · rw [hslack_diff e.1 (by omega) e.2 hlt.2 hse, hsk0, zero_add]
      have hm12 := (hB.surfaceMate?_eq_some_iff hM ⟨e.1, by omega, rfl⟩
        (surface st.blossoms e.2) e.1 e.2).mpr
        ⟨canonEdge_eq_of_lt hlt.1 ▸ he, rfl, rfl, hse⟩
      have hm21 := (hB.surfaceMate?_eq_some_iff hM ⟨e.2, hlt.2, rfl⟩
        (surface st.blossoms e.1) e.2 e.1).mpr
        ⟨canonEdge_comm e.2 e.1 ▸ canonEdge_eq_of_lt hlt.1 ▸ he, rfl, rfl, Ne.symm hse⟩
      -- Helper: if `p` is EVEN and matched to `q`, then `q` is ODD!
      have heven_mate_odd : ∀ {p q a b : ℕ}, (∃ w < N, surface st.blossoms w = p) →
          isEven st.tree p = true →
          surfaceMate? st.blossoms st.matching p = some (q, (a, b)) →
          isOdd st.tree q = true := by
        intro p q a b hp hpE hm
        obtain ⟨tp, htp_m, htp_pid, htp_even, _⟩ := exists_of_isEven hpE
        cases hpar : tp.parent with
        | none =>
          have hexp := (hT.2.2.1 p hp).mpr ⟨tp, htp_m, htp_pid, hpar⟩
          rw [hm] at hexp; simp at hexp
        | some par =>
          obtain ⟨tpar, htpar_m, htpar_pid, htpar_odd, _, he1, he2, _, heM⟩ :=
            hT.2.2.2.2.1 tp htp_m par hpar
          have hM_par := heM htp_even
          have hpar_odd : tpar.isOdd = true := by rw [htpar_odd, htp_even]; rfl
          obtain ⟨w1, hw1, hs1⟩ := hp
          obtain ⟨w2, hw2, hs2⟩ := hT.2.1 tpar htpar_m
          have hse1 : surface st.blossoms tp.parentEdge.1 = p :=
            (hB.surface_eq_of_mem_surface hw1 (hs1.symm ▸ htp_pid.symm ▸ he1)).trans hs1
          have hse2 : surface st.blossoms tp.parentEdge.2 = par :=
            (hB.surface_eq_of_mem_surface hw2 (hs2.symm ▸ htpar_pid.symm ▸ he2)).trans
              (hs2.trans htpar_pid)
          have hne_pp : p ≠ par := fun h => by
            have := hT.eq_of_pid_eq htp_m htpar_m (htp_pid.trans (h.trans htpar_pid.symm))
            subst this; rw [htp_even] at hpar_odd; cases hpar_odd
          have hm' := (hB.surfaceMate?_eq_some_iff hM ⟨w1, hw1, hs1⟩ par
            tp.parentEdge.1 tp.parentEdge.2).mpr ⟨hM_par, hse1, hse2, hne_pp⟩
          have hq_par : q = par := congrArg Prod.fst (Option.some.inj (hm.symm.trans hm'))
          rw [hq_par, ← htpar_pid]; exact isOdd_of_mem hT htpar_m hpar_odd
      -- Helper: if `p` is ODD and matched to `q`, then `q` is EVEN!
      have hodd_mate_even : ∀ {p q a b : ℕ}, isOdd st.tree p = true →
          surfaceMate? st.blossoms st.matching p = some (q, (a, b)) →
          isEven st.tree q = true := by
        intro p q a b hpO hm
        obtain ⟨tp, htp_m, htp_pid, htp_odd, _⟩ := exists_of_isOdd hpO
        obtain ⟨r, _, _, hm', tr, htr_m, htr_pid, htr_even, _⟩ :=
          hT.2.2.2.2.2.1 tp htp_m htp_odd
        rw [htp_pid] at hm'
        have hqr : q = r := congrArg Prod.fst (Option.some.inj (hm.symm.trans hm'))
        rw [hqr, ← htr_pid]; exact isEven_of_mem hT htr_m htr_even
      rcases label_cases st.tree (surface st.blossoms e.1) with h1E | h1O | h1U
      · have h2O := heven_mate_odd ⟨e.1, by omega, rfl⟩ h1E hm12
        have hnotE2 : isEven st.tree (surface st.blossoms e.2) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, h2O⟩
        simp only [labelDelta, h1E, hnotE2, h2O, Bool.false_eq_true, ↓reduceIte]; ring
      · have h2E := hodd_mate_even h1O hm12
        have hnotE1 : isEven st.tree (surface st.blossoms e.1) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, h1O⟩
        simp only [labelDelta, hnotE1, h1O, h2E, Bool.false_eq_true, ↓reduceIte]; ring
      · have h2U : isUnlabeled st.tree (surface st.blossoms e.2) = true := by
          rcases label_cases st.tree (surface st.blossoms e.2) with h2E | h2O | h2U
          · exact absurd ⟨heven_mate_odd ⟨e.2, hlt.2, rfl⟩ h2E hm21, h1U⟩
              (isOdd_and_isUnlabeled_false _ _)
          · exact absurd ⟨hodd_mate_even h2O hm21, h1U⟩ (isEven_and_isUnlabeled_false _ _)
          · exact h2U
        have hnotE1 : isEven st.tree (surface st.blossoms e.1) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isUnlabeled_false _ _ ⟨h, h1U⟩
        have hnotO1 : isOdd st.tree (surface st.blossoms e.1) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isOdd_and_isUnlabeled_false _ _ ⟨h, h1U⟩
        have hnotE2 : isEven st.tree (surface st.blossoms e.2) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isUnlabeled_false _ _ ⟨h, h2U⟩
        have hnotO2 : isOdd st.tree (surface st.blossoms e.2) = false := by
          rw [Bool.eq_false_iff]; intro h; exact isOdd_and_isUnlabeled_false _ _ ⟨h, h2U⟩
        simp only [labelDelta, hnotE1, hnotO1, hnotE2, hnotO2, Bool.false_eq_true, ↓reduceIte]
        ring
  -- Check `BlossomInv N W st'`:
  have hB' : BlossomInv N W st' := by
    have hmap_bid : st'.blossoms.map Blossom.bid = st.blossoms.map Blossom.bid := by
      rw [hB'_eq, List.map_map]
      refine List.map_congr_left fun B _ => (hB'_same B).1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro B' hB'm
      rw [hB'_eq, List.mem_map] at hB'm
      obtain ⟨B, hBm, rfl⟩ := hB'm
      rw [(hB'_same B).1]; exact hB.1 B hBm
    · rw [hmap_bid]; exact hB.2.1
    · intro B' hB'm
      rw [hB'_eq, List.mem_map] at hB'm
      obtain ⟨B, hBm, rfl⟩ := hB'm
      rw [(hB'_same B).2.1]; exact hB.2.2.1 B hBm
    · intro idx hidx
      have hidx' : idx < st.blossoms.length := by simpa [hB'_eq] using hidx
      have hget := hB'_same (st.blossoms[idx]'hidx')
      have hcy := hB.2.2.2.1 idx hidx'
      have hB_get : st'.blossoms[idx]'hidx =
          (if isEven st.tree st.blossoms[idx].bid then
            { st.blossoms[idx] with z := st.blossoms[idx].z + 2 * delta }
          else if isOdd st.tree st.blossoms[idx].bid then
            { st.blossoms[idx] with z := st.blossoms[idx].z - 2 * delta }
          else st.blossoms[idx]) := by simp [hB'_eq]
      dsimp only
      rw [hB_get, hget.2.1, hget.2.2.1, hget.2.2.2.1]
      refine ⟨hcy.1, hcy.2.1, hcy.2.2.1, hcy.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases hcy.2.2.2.2.1 c hc with hlt | ⟨k, hki, hkb⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨k, hki, by
            simp only [hB'_eq, List.getElem_map]
            exact (hB'_same _).1.trans hkb⟩
      · intro i hi j hj hij w hw1 hw2
        rw [hmemOf_eq] at hw1 hw2; exact hcy.2.2.2.2.2.1 i hi j hj hij w hw1 hw2
      · intro w; simp only [hmemOf_eq]; exact hcy.2.2.2.2.2.2.1 w
      · intro j hj
        have he := hcy.2.2.2.2.2.2.2 j hj
        set e := st.blossoms[idx].cycleEdges.getD j (0, 0)
        have hcj1 : st.blossoms[idx].cycle.getD j 0 ∈ st.blossoms[idx].cycle := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have hcj2 : st.blossoms[idx].cycle.getD ((j + 1) % st.blossoms[idx].cycle.length) 0 ∈
            st.blossoms[idx].cycle := by
          rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
        have he1B : e.1 ∈ st.blossoms[idx].members := hB.mem_members_of_child hidx' hcj1 he.1
        have he2B : e.2 ∈ st.blossoms[idx].members := hB.mem_members_of_child hidx' hcj2 he.2.1
        have he1lt : e.1 < N := (hB.2.2.1 _ (List.getElem_mem hidx')).2.1 _ he1B
        have he2lt : e.2 < N := (hB.2.2.1 _ (List.getElem_mem hidx')).2.1 _ he2B
        have hne_idx : j ≠ (j + 1) % st.blossoms[idx].cycle.length := by
          have hL := hcy.2.1
          by_cases hl : j + 1 = st.blossoms[idx].cycle.length
          · rw [hl, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hne_e : e.1 ≠ e.2 := fun h =>
          hcy.2.2.2.2.2.1 j hj ((j + 1) % st.blossoms[idx].cycle.length)
            (Nat.mod_lt _ (by omega)) hne_idx e.1 he.1 (h ▸ he.2.1)
        have hse : surface st.blossoms e.1 = surface st.blossoms e.2 :=
          hB.surface_const_on_blossom (List.getElem_mem hidx') he1B he2B
        refine ⟨by rw [hmemOf_eq]; exact he.1, by rw [hmemOf_eq]; exact he.2.1,
          (hslack_same e.1 he1lt e.2 he2lt hne_e hse).trans he.2.2.1, he.2.2.2⟩
    · intro i hi j hj hij c hci hcj
      have hi' : i < st.blossoms.length := by simpa [hB'_eq] using hi
      have hj' : j < st.blossoms.length := by simpa [hB'_eq] using hj
      have hgi := (hB'_same (st.blossoms[i]'hi')).2.2.1
      have hgj := (hB'_same (st.blossoms[j]'hj')).2.2.1
      simp only [hB'_eq, List.getElem_map] at hci hcj
      rw [hgi] at hci; rw [hgj] at hcj
      exact hB.2.2.2.2 i hi' j hj' hij c hci hcj
  -- Check `TreeInv N W st'`:
  have hT' : TreeInv N W st' := by
    refine ⟨hT.1, fun tn htn => by simp only [hsurf_eq]; exact hT.2.1 tn htn,
      fun p hp => by
        simp only [hsurf_eq] at hp
        change (surfaceMate? st'.blossoms st.matching p).isNone = true ↔ _
        rw [hmate_eq]; exact hT.2.2.1 p hp,
      hT.2.2.2.1, fun tn htn par hpar => ?_,
      fun tn htn hodd => by
        change ∃ r a b, surfaceMate? st'.blossoms st.matching tn.pid = some (r, (a, b)) ∧ _
        rw [hmate_eq]; exact hT.2.2.2.2.2.1 tn htn hodd,
      hT.2.2.2.2.2.2⟩
    obtain ⟨tpar, htpar_m, htpar_pid, htpar_odd, htpar_root, he1, he2, hsk, heM⟩ :=
      hT.2.2.2.2.1 tn htn par hpar
    obtain ⟨w1, hw1, hs1⟩ := hT.2.1 tn htn
    obtain ⟨w2, hw2, hs2⟩ := hT.2.1 tpar htpar_m
    have hlt1 : tn.parentEdge.1 < N :=
      (hB.membersOf_nodup_and_lt (hs1 ▸ hB.surface_lt_or_mem hw1)).2.1 _ he1
    have hlt2 : tn.parentEdge.2 < N :=
      (hB.membersOf_nodup_and_lt (hs2 ▸ hB.surface_lt_or_mem hw2)).2.1 _ (htpar_pid.symm ▸ he2)
    have hse1 : surface st.blossoms tn.parentEdge.1 = tn.pid :=
      (hB.surface_eq_of_mem_surface hw1 (hs1.symm ▸ he1)).trans hs1
    have hse2 : surface st.blossoms tn.parentEdge.2 = par :=
      (hB.surface_eq_of_mem_surface hw2 (hs2.symm ▸ htpar_pid.symm ▸ he2)).trans
        (hs2.trans htpar_pid)
    have hne_s : surface st.blossoms tn.parentEdge.1 ≠ surface st.blossoms tn.parentEdge.2 := by
      rw [hse1, hse2]; intro h
      have := hT.eq_of_pid_eq htn htpar_m (h.trans htpar_pid.symm)
      subst this; cases h0 : tn.isOdd <;> simp [h0] at htpar_odd
    have hsk' : slack N W st' tn.parentEdge.1 tn.parentEdge.2 = 0 := by
      rw [hslack_diff _ hlt1 _ hlt2 hne_s, hsk, zero_add, hse1, hse2]
      cases hodd : tn.isOdd with
      | false =>
        have h1E := isEven_of_mem hT htn hodd
        have h2O : isOdd st.tree par = true :=
          htpar_pid ▸ isOdd_of_mem hT htpar_m (by simp [htpar_odd, hodd])
        have hnotE2 : isEven st.tree par = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, h2O⟩
        simp only [labelDelta, h1E, hnotE2, h2O, Bool.false_eq_true, ↓reduceIte]; ring
      | true =>
        have h1O := isOdd_of_mem hT htn hodd
        have h2E : isEven st.tree par = true :=
          htpar_pid ▸ isEven_of_mem hT htpar_m (by simp [htpar_odd, hodd])
        have hnotE1 : isEven st.tree tn.pid = false := by
          rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, h1O⟩
        simp only [labelDelta, hnotE1, h1O, h2E, Bool.false_eq_true, ↓reduceIte]; ring
    exact ⟨tpar, htpar_m, htpar_pid, htpar_odd, htpar_root,
      by rw [hmemOf_eq]; exact he1, by rw [hmemOf_eq]; exact he2, hsk', heM⟩
  -- Check `phasePotential N st' = phasePotential N st`:
  have hpot_eq : phasePotential N st' = phasePotential N st := by
    have h1 : evenVertexCount N st' = evenVertexCount N st := by
      simp_rw [evenVertexCount_eq]
      have hst'_t : st'.tree = st.tree := rfl
      rw [hst'_t]; simp only [hsurf_eq]
    have h2 : nonEvenBlossomCount st' = nonEvenBlossomCount st := by
      simp_rw [nonEvenBlossomCount_eq]
      have hst'_t : st'.tree = st.tree := rfl
      rw [hst'_t]; simp only [hsurf_eq]
      rw [hB'_eq, List.filter_map, List.length_map]
      congr 1; apply List.filter_congr; intro B _
      simp only [Function.comp_apply, (hB'_same B).2.1]
    simp_rw [phasePotential_eq]; rw [h1, h2]
  -- Check `HasStructuralStep N W st'`:
  have hstruct' : HasStructuralStep N W st' := by
    rw [List.mem_append, List.mem_append] at hdelta_mem
    rcases hdelta_mem with (h2 | h1) | h3
    · -- Case 3 attained (`delta ∈ d2List`)!
      obtain ⟨e, he, hdeq⟩ := List.mem_map.mp h2
      obtain ⟨he_p, he_c⟩ := List.mem_filter.mp he
      obtain ⟨h1lt, h2lt⟩ := (hpairs_mem e).mp he_p
      simp only [Bool.and_eq_true, bne_iff_ne] at he_c
      have hne_e : e.1 ≠ e.2 := fun h => he_c.1.1 (congrArg _ h)
      have h2mul := (div2Nonneg_spec (hfeas e.1 h1lt e.2 h2lt hne_e)
        (h2_dvd_slack e.1 h1lt e.2 h2lt)).2
      rw [hdeq] at h2mul
      right; right
      refine ⟨e.1, h1lt, e.2, h2lt, by rw [hsurf_eq, hsurf_eq]; exact he_c.1.1,
        by rw [hsurf_eq]; exact he_c.1.2, by rw [hsurf_eq]; exact he_c.2, ?_⟩
      rw [hslack_diff e.1 h1lt e.2 h2lt he_c.1.1]
      simp only [labelDelta, he_c.1.2, he_c.2, ↓reduceIte]; linarith
    · -- Case 2 attained (`delta ∈ d1List`)!
      obtain ⟨e, he, hdeq⟩ := List.mem_map.mp h1
      obtain ⟨he_p, he_c⟩ := List.mem_filter.mp he
      obtain ⟨h1lt, h2lt⟩ := (hpairs_mem e).mp he_p
      simp only [Bool.and_eq_true] at he_c
      have hse_ne : surface st.blossoms e.1 ≠ surface st.blossoms e.2 := fun h =>
        isEven_and_isUnlabeled_false st.tree (surface st.blossoms e.1) ⟨he_c.1, h ▸ he_c.2⟩
      have hnotE2 : isEven st.tree (surface st.blossoms e.2) = false := by
        rw [Bool.eq_false_iff]; intro h; exact isEven_and_isUnlabeled_false _ _ ⟨h, he_c.2⟩
      have hnotO2 : isOdd st.tree (surface st.blossoms e.2) = false := by
        rw [Bool.eq_false_iff]; intro h; exact isOdd_and_isUnlabeled_false _ _ ⟨h, he_c.2⟩
      right; left
      refine ⟨e.1, h1lt, e.2, h2lt, by rw [hsurf_eq]; exact he_c.1,
        by rw [hsurf_eq]; exact he_c.2, ?_⟩
      rw [hslack_diff e.1 h1lt e.2 h2lt hse_ne]
      simp only [labelDelta, he_c.1, hnotE2, hnotO2, Bool.false_eq_true, ↓reduceIte]; linarith
    · -- Case 1 attained (`delta ∈ d3List`)!
      obtain ⟨B, hB_f, hdeq⟩ := List.mem_map.mp h3
      obtain ⟨hBm, hBO⟩ := List.mem_filter.mp hB_f
      obtain ⟨tn, htn_m, htn_pid, htn_odd, _⟩ := exists_of_isOdd hBO
      have h2mul := (div2Nonneg_spec (hz_nn B hBm) (h2_dvd_z B hBm)).2
      rw [hdeq] at h2mul
      have hnotE : isEven st.tree B.bid = false := by
        rw [Bool.eq_false_iff]; intro h; exact isEven_and_isOdd_false _ _ ⟨h, hBO⟩
      left
      refine ⟨tn, htn_m, htn_odd, htn_pid ▸ (hB.1 B hBm).1,
        (if isEven st.tree B.bid then { B with z := B.z + 2 * delta }
          else if isOdd st.tree B.bid then { B with z := B.z - 2 * delta } else B),
        hB'_eq ▸ List.mem_map.mpr ⟨B, hBm, rfl⟩, (hB'_same B).1.trans htn_pid.symm, ?_⟩
      simp only [hnotE, hBO, Bool.false_eq_true, ↓reduceIte]; linarith
  -- Assemble `EdmondsInv N W T (k + 1) M₀ st'`:
  have hpow8 : (8 : ℤ) ^ (k + 1) * M₀ = 8 * ((8 : ℤ) ^ k * M₀) := by rw [pow_succ']; ring
  refine ⟨rfl, rfl, hpot_eq, ⟨hM, hy'_len, ?_, hfeas', hM_tight', ?_, ?_, ?_, ?_,
    by change st.nextBid ≤ N + (k + 1); omega, hB', hT'⟩, hstruct'⟩
  · -- `0 ≤ B'.z`
    intro B' hB'm
    rw [hB'_eq, List.mem_map] at hB'm
    obtain ⟨B, hBm, rfl⟩ := hB'm
    by_cases hE : isEven st.tree B.bid = true
    · simp only [hE, ↓reduceIte]; have := hz_nn B hBm; linarith
    · by_cases hO : isOdd st.tree B.bid = true
      · have hmem : div2Nonneg B.z ∈ d3List :=
          List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hBm, hO⟩, rfl⟩
        have hle := hdelta_le _ (List.mem_append_right _ hmem)
        have h2mul := (div2Nonneg_spec (hz_nn B hBm) (h2_dvd_z B hBm)).2
        have hE' : isEven st.tree B.bid = false := by
          cases h : isEven st.tree B.bid <;> simp_all
        simp only [hE', hO, Bool.false_eq_true, ↓reduceIte]; linarith
      · have hE' : isEven st.tree B.bid = false := by
          cases h : isEven st.tree B.bid <;> simp_all
        have hO' : isOdd st.tree B.bid = false := by
          cases h : isOdd st.tree B.bid <;> simp_all
        simp only [hE', hO', Bool.false_eq_true, ↓reduceIte]; exact hz_nn B hBm
  · -- `2 ^ (T - (k + 1)) ∣ st'.y.getD v 0`
    intro v hv
    rw [hy'_getD v hv]
    have hy_d : (2 : ℤ) ^ (T - (k + 1)) ∣ st.y.getD v 0 :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hy_div v hv)
    dsimp only [labelDelta]
    split_ifs
    · exact dvd_add hy_d (dvd_neg.mpr hdelta_div)
    · exact dvd_add hy_d hdelta_div
    · simpa using hy_d
  · -- `2 ^ (T - (k + 1)) ∣ B'.z`
    intro B' hB'm
    rw [hB'_eq, List.mem_map] at hB'm
    obtain ⟨B, hBm, rfl⟩ := hB'm
    have hz_d : (2 : ℤ) ^ (T - (k + 1)) ∣ B.z :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) (hz_div B hBm)
    split_ifs
    · exact dvd_add hz_d (dvd_mul_of_dvd_right hdelta_div 2)
    · exact dvd_sub hz_d (dvd_mul_of_dvd_right hdelta_div 2)
    · exact hz_d
  · -- `|st'.y.getD v 0| ≤ 8 ^ (k + 1) * M₀`
    intro v hv
    rw [hy'_getD v hv]
    have h1 := hy_bd v hv
    have hld : |labelDelta st.tree delta (surface st.blossoms v)| ≤ delta := by
      dsimp only [labelDelta]; split_ifs
      · rw [abs_neg, abs_of_nonneg hdelta_nn]
      · rw [abs_of_nonneg hdelta_nn]
      · simpa using hdelta_nn
    have htri := abs_add_le (st.y.getD v 0) (labelDelta st.tree delta (surface st.blossoms v))
    rw [hpow8]; linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 8) k) hM0_nn]
  · -- `|B'.z| ≤ 8 ^ (k + 1) * M₀`
    intro B' hB'm
    rw [hB'_eq, List.mem_map] at hB'm
    obtain ⟨B, hBm, rfl⟩ := hB'm
    have h1 := hz_bd B hBm
    have h2 : |B.z - 2 * labelDelta st.tree delta B.bid| ≤ |B.z| + 2 * delta := by
      have hld : |2 * labelDelta st.tree delta B.bid| ≤ 2 * delta := by
        dsimp only [labelDelta]; split_ifs
        · rw [mul_neg, abs_neg, abs_of_nonneg (by linarith)]
        · rw [abs_of_nonneg (by linarith)]
        · simp; linarith
      calc |B.z - 2 * labelDelta st.tree delta B.bid|
          ≤ |B.z| + |2 * labelDelta st.tree delta B.bid| := abs_sub _ _
        _ ≤ |B.z| + 2 * delta := by linarith
    rw [(hB'_same B).2.2.2.2, hpow8]
    linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 8) k) hM0_nn]

end PaperLib.Complexity.Edmonds
