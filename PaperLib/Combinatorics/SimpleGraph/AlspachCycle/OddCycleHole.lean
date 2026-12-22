module

public import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.TwoBlockStarter

import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.CirculantHamiltonian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Odd-Cycle Decompositions of `K_{x + 2km} \ K_x`

Establishes the odd hole decomposition theorem for the Alspach–Gavlas theorem: for every odd
`m ≥ 5`, every odd `x` with `m ≤ x < 3 * m` and `m ∣ x * (x - 1) / 2`, and every `k ≥ 1`, the
hole graph `K_{x + 2km} \ K_x` admits a `C_m`-decomposition.

## Main results

* `PaperLib.SimpleGraph.twoBlock_hole_decomp_of_capacity`: arithmetic capacity criterion for
  decomposing `K_{y + 2m} \ K_y` via two-block starter cycles.
* `PaperLib.SimpleGraph.twoBlock_hole_decomp_small_y`: capacity verification for `m ≤ y < 3 * m`.
* `PaperLib.SimpleGraph.twoBlock_hole_decomp_mid_y`: capacity verification for `3 * m ≤ y < 5 * m`.
* `PaperLib.SimpleGraph.hole_decomp_15_5`, `PaperLib.SimpleGraph.hole_decomp_21_11`,
  `PaperLib.SimpleGraph.hole_decomp_31_11`, `PaperLib.SimpleGraph.hole_decomp_43_15`: explicit
  cyclic starter decompositions for the four finite small holes.
* `PaperLib.SimpleGraph.odd_hole_decomp`: complete odd hole decomposition theorem.

## References

* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory
  Ser. B **81** (2001), no. 1, 77–99.
* Jehyun Lee, Melissa Keranen, *Uniformly resolvable decompositions of $K_v$ into $1$-factors
  and odd $n$-star factors*, arXiv:2504.15148 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Arithmetic Capacity Criterion and Range Verification -/

private lemma exists_le_sum_eq {g : ℕ} (cap : Fin g → ℕ) (T : ℕ)
    (hT : T ≤ ∑ i : Fin g, cap i) :
    ∃ x : Fin g → ℕ, (∀ i, x i ≤ cap i) ∧ ∑ i : Fin g, x i = T := by
  induction g generalizing T with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at hT
    subst hT; exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ g ih =>
    rw [Fin.sum_univ_succ] at hT; let x₀ := min T (cap 0)
    obtain ⟨x', hx'_le, hx'_sum⟩ := ih (fun i ↦ cap i.succ) (T - x₀) (by dsimp [x₀]; omega)
    refine ⟨Fin.cons x₀ x', fun i ↦ Fin.cases (min_le_right _ _) hx'_le i, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, hx'_sum]; dsimp [x₀]; omega

private lemma exists_parity_sum {g : ℕ} (lo hi : Fin g → ℕ) (T : ℕ)
    (hle : ∀ r, lo r ≤ hi r) (hp : ∀ r, (hi r - lo r) % 2 = 0)
    (hlo : ∑ r, lo r ≤ T) (hhi : T ≤ ∑ r, hi r) (hTp : (T - ∑ r, lo r) % 2 = 0) :
    ∃ x : Fin g → ℕ, (∀ r, lo r ≤ x r ∧ x r ≤ hi r ∧ x r % 2 = lo r % 2) ∧ ∑ r, x r = T := by
  let cap : Fin g → ℕ := fun r ↦ (hi r - lo r) / 2
  have hcap : 2 * ∑ r, cap r = ∑ r, hi r - ∑ r, lo r := by
    have h1 : ∀ r, 2 * cap r + lo r = hi r := fun r ↦ by
      have := hle r; have := hp r; dsimp [cap]; omega
    have h2 : ∑ r, (2 * cap r + lo r) = ∑ r, hi r := by simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2; omega
  obtain ⟨y, hy_le, hy_sum⟩ := exists_le_sum_eq cap ((T - ∑ r, lo r) / 2) (by omega)
  refine ⟨fun r ↦ lo r + 2 * y r, fun r ↦ ?_, ?_⟩
  · dsimp only; have h1 := hy_le r; have h2 := hle r; dsimp [cap] at h1; omega
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hy_sum]; omega

private def prefixSum {g : ℕ} (f : Fin g → ℕ) (r : Fin g) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < r), f i

private lemma prefixSum_succ {g : ℕ} (f : Fin (g + 1) → ℕ) (r : Fin g) :
    prefixSum f r.succ = f 0 + prefixSum (fun i ↦ f i.succ) r := by
  unfold prefixSum
  have hpart : Finset.univ.filter (· < r.succ) =
      insert (0 : Fin (g +
        1)) ((Finset.univ.filter (· < r)).map ⟨Fin.succ, Fin.succ_injective g⟩) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map]
    exact Fin.cases (by simp [Fin.succ_pos]) (fun j ↦ by simp [Fin.succ_lt_succ_iff]) x
  rw [hpart, Finset.sum_insert (by simp), Finset.sum_map]; rfl

private lemma prefixSum_add_le_sum {g : ℕ} (f : Fin g → ℕ) (r : Fin g) :
    prefixSum f r + f r ≤ ∑ i : Fin g, f i := by
  unfold prefixSum
  have hsum : ∑ i ∈ insert r (Finset.univ.filter (· < r)), f i =
      f r + ∑ i ∈ Finset.univ.filter (· < r), f i := Finset.sum_insert (by simp)
  have hle := Finset.sum_le_sum_of_subset (f := f)
    (Finset.subset_univ (insert r (Finset.univ.filter (· < r))))
  omega

private lemma prefixSum_interval_ne {g : ℕ} (f : Fin g → ℕ) {r₁ r₂ : Fin g} (hne : r₁ ≠ r₂)
    {i j : ℕ} (hi : i < f r₁) (hj : j < f r₂) : prefixSum f r₁ + i ≠ prefixSum f r₂ + j := by
  have hlt : ∀ {a b : Fin g}, a < b → prefixSum f a + f a ≤ prefixSum f b := fun {a b} hab ↦ by
    unfold prefixSum
    have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.elim (fun h ↦ h ▸ hab) (fun hx ↦ lt_trans hx hab)
    have hsum : ∑ x ∈ insert a (Finset.univ.filter (· < a)), f x =
        f a + ∑ x ∈ Finset.univ.filter (· < a), f x := Finset.sum_insert (by simp)
    have := Finset.sum_le_sum_of_subset (f := f) hsub; omega
  rcases lt_or_gt_of_ne hne with h | h <;> (have := hlt h; omega)

private lemma exists_prefixSum_interval {g : ℕ} (f : Fin g → ℕ) {n : ℕ}
    (hn : n < ∑ i : Fin g, f i) :
    ∃ r : Fin g, prefixSum f r ≤ n ∧ n < prefixSum f r + f r := by
  induction g generalizing n with
  | zero => simp at hn
  | succ g ih =>
    rw [Fin.sum_univ_succ] at hn; by_cases h0 : n < f 0
    · exact ⟨0, by simp [prefixSum], by simpa [prefixSum] using h0⟩
    · obtain ⟨r, hr1, hr2⟩ := ih (fun i ↦ f i.succ) (n := n - f 0) (by omega)
      exact ⟨r.succ, by rw [prefixSum_succ]; omega, by rw [prefixSum_succ]; omega⟩

private def inrFinBlockEmb (H : Type*) (K m : ℕ) (k : Fin K) :
    ZMod m ↪ H ⊕ Fin K × ZMod m :=
  ⟨fun x ↦ .inr (k, x), fun _ _ h ↦ by injection h with h; exact (Prod.mk.inj h).2⟩

private lemma cyclicOrbitGraph_diag_set_eq_map (H : Type*) {K m : ℕ} [NeZero m]
    (k : Fin K) (D : Set ℕ) (hD : ∀ d ∈ D, 1 ≤ d ∧ 2 * d < m) :
    cyclicOrbitGraph (H := H) K m
        (fun o ↦ match o with | .diag k' d => k' = k ∧ d ∈ D | _ => False) =
      (circulantGraph m D).map (inrFinBlockEmb H K m k) := by
  ext u v
  simp only [cyclicOrbitGraph_adj, map_adj, inrFinBlockEmb, circulantGraph_adj]
  constructor
  · rintro ⟨o, ho, hpo⟩; cases o with
    | diag k' d =>
      rcases hpo with ⟨rfl, hd⟩
      rcases u with _ | ⟨ku, xu⟩ <;> rcases v with _ | ⟨kv, xv⟩
      · simp at ho
      · simp at ho
      · simp at ho
      · rcases cyclicOrbitTag_diag_eq_block ho with ⟨hku, hkv⟩; subst hku hkv
        have hiff := (cyclicOrbitTag_diag_iff (hD d hd).1 (hD d hd).2 _ xu xv).1 ho
        exact ⟨xu, xv, ⟨hiff.1, d, hd, hiff.2⟩, rfl, rfl⟩
    | _ => exact False.elim hpo
  · rintro ⟨x, y, ⟨hne, d, hd, hxy⟩, rfl, rfl⟩
    exact ⟨.diag k d, (cyclicOrbitTag_diag_iff (hD d hd).1 (hD d hd).2 k x y).2 ⟨hne, hxy⟩,
      ⟨rfl, hd⟩⟩

private lemma cyclicOrbitGraph_true_eq_completeGraphHole (H : Type*) {K m : ℕ} [NeZero m] :
    cyclicOrbitGraph (H := H) K m (fun _ ↦ True) = completeGraphHole H (Fin K × ZMod m) := by
  ext u v; rcases u with _ | ⟨ku, xu⟩ <;> rcases v with _ | ⟨kv, xv⟩
  · simp [cyclicOrbitGraph_adj, completeGraphHole_adj]
  · simp [cyclicOrbitGraph_adj, completeGraphHole_adj]
  · simp [cyclicOrbitGraph_adj, completeGraphHole_adj]
  · simp only [cyclicOrbitGraph_adj, completeGraphHole_adj, and_true, ne_eq]
    rcases lt_trichotomy ku kv with hlt | rfl | hgt
    · simp [cyclicOrbitTag_inr_inr_of_lt hlt, ne_of_lt hlt]
    · by_cases hxy : xu = xv
      · subst hxy; simp
      · simp [cyclicOrbitTag_inr_inr_diag ku hxy, hxy]
    · simp [cyclicOrbitTag_inr_inr_of_gt hgt, ne_of_gt hgt]

private lemma twoBlock_div_bounds {m y : ℕ} (hm : 0 < m) :
    2 * y + m ≤ ((2 * y + 2 * m - 1) / m) * m ∧
      ((2 * y + 2 * m - 1) / m) * m ≤ 2 * y + 2 * m - 1 := by
  have hdiv := Nat.div_add_mod (2 * y + 2 * m - 1) m
  have hmod := Nat.mod_lt (2 * y + 2 * m - 1) hm
  rw [mul_comm] at hdiv; exact ⟨by omega, Nat.div_mul_le_self _ _⟩

private lemma sum_ite_lt_fin {g k' : ℕ} (hk : k' ≤ g) (a b : ℕ) :
    ∑ r : Fin g, (if r.val < k' then a else b) = k' * a + (g - k') * b := by
  have hcard : (Finset.univ.filter (fun r : Fin g ↦ r.val < k')).card = k' := by
    have heq : Finset.univ.filter (fun r : Fin g ↦ r.val < k') =
        (Finset.univ : Finset (Fin k')).map
          ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h ↦ ⟨⟨r.val, h⟩, rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hcard]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin g)))
    (fun r : Fin g ↦ r.val < k')
  rw [hcard, Finset.card_univ, Fintype.card_fin] at this
  rw [show (Finset.univ.filter (fun r : Fin g ↦ ¬ r.val < k')).card = g - k' by omega]

private lemma twoBlock_capacity_eq_hole {m y g R₀ R₁ : ℕ} [NeZero m]
    (hm_odd : Odd m) (s a b₀ b₁ : Fin g → ℕ)
    (hs_sum : ∑ r : Fin g, s r = y) (ha_sum : ∑ r : Fin g, a r = m)
    (hR₀ : R₀ + ∑ r : Fin g, b₀ r = (m - 1) / 2) (hR₁ : R₁ + ∑ r : Fin g, b₁ r = (m - 1) / 2)
    (Sr : Fin g → Finset (Fin y))
    (hSr : ∀ r (j : ℕ) (hj : j < s r),
      ⟨prefixSum s r + j, by have := prefixSum_add_le_sum s r; omega⟩ ∈ Sr r)
    (Cr : Fin g → Finset (ZMod m))
    (hCr : ∀ r (j : ℕ), j < a r → (prefixSum a r : ZMod m) + (j : ZMod m) ∈ Cr r)
    (D₀r D₁r : Fin g → Finset ℕ)
    (hD₀r : ∀ r (j : ℕ), j < b₀ r → R₀ + 1 + prefixSum b₀ r + j ∈ D₀r r)
    (hD₁r : ∀ r (j : ℕ), j < b₁ r → R₁ + 1 + prefixSum b₁ r + j ∈ D₁r r) :
    cyclicOrbitGraph 2 m (fun o ↦
      (∃ r : Fin g, match o with
        | .fixed h _ => h ∈ (Sr r : Set (Fin y))
        | .cross _ _ c => c ∈ (Cr r : Set (ZMod m))
        | .diag k d => if k = 0 then d ∈ (D₀r r : Set ℕ) else d ∈ (D₁r r : Set ℕ)) ∨
      (match o with | .diag k d => k = 0 ∧ d ∈ Set.Icc 1 R₀ | _ => False) ∨
      (match o with | .diag k d => k = 1 ∧ d ∈ Set.Icc 1 R₁ | _ => False)) =
      completeGraphHole (Fin y) (Fin 2 × ZMod m) := by
  rw [← cyclicOrbitGraph_true_eq_completeGraphHole (Fin y)]; ext u v
  simp only [cyclicOrbitGraph_adj]
  refine exists_congr fun o ↦ and_congr_right fun ho ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  cases o with
  | fixed h _ =>
    obtain ⟨r, hr1, hr2⟩ := exists_prefixSum_interval s (n := h.val) (by rw [hs_sum]; exact h.isLt)
    refine Or.inl ⟨r, ?_⟩
    have hlt : prefixSum s r + (h.val - prefixSum s r) < y := by omega
    have hmem := hSr r (h.val - prefixSum s r) (by omega)
    have heq : (⟨prefixSum s r + (h.val - prefixSum s r), hlt⟩ : Fin y) = h :=
      Fin.ext (by dsimp; omega)
    rwa [heq] at hmem
  | cross _ _ c =>
    obtain ⟨r, hr1, hr2⟩ := exists_prefixSum_interval a (n :=
      c.val) (by rw [ha_sum]; exact c.val_lt)
    refine Or.inl ⟨r, ?_⟩; have hmem := hCr r (c.val - prefixSum a r) (by omega)
    have heq : (prefixSum a r : ZMod m) + ((c.val - prefixSum a r : ℕ) : ZMod m) = c := by
      rw [← Nat.cast_add, show prefixSum a r + (c.val - prefixSum a r) = c.val by omega,
        ZMod.natCast_zmod_val]
    rwa [heq] at hmem
  | diag k d =>
    have hd_rng : 1 ≤ d ∧ d ≤ (m - 1) / 2 := cyclicOrbitTag_diag_bounds hm_odd ho
    by_cases hk0 : k = 0
    · subst hk0; by_cases hR : d ≤ R₀
      · exact Or.inr (Or.inl ⟨rfl, hd_rng.1, hR⟩)
      · obtain ⟨r, hr1, hr2⟩ := exists_prefixSum_interval b₀ (n := d - (R₀ + 1)) (by omega)
        refine Or.inl ⟨r, ?_⟩; have hmem := hD₀r r (d - (R₀ + 1) - prefixSum b₀ r) (by omega)
        rw [show R₀ + 1 + prefixSum b₀ r + (d - (R₀ + 1) - prefixSum b₀ r) = d by omega] at hmem
        change if (0 : Fin 2) = 0 then d ∈ (D₀r r : Set ℕ) else d ∈ (D₁r r : Set ℕ)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hmem
    · have hk1 : k = 1 := by fin_cases k <;> simp_all
      subst hk1; by_cases hR : d ≤ R₁
      · exact Or.inr (Or.inr ⟨rfl, hd_rng.1, hR⟩)
      · obtain ⟨r, hr1, hr2⟩ := exists_prefixSum_interval b₁ (n := d - (R₁ + 1)) (by omega)
        refine Or.inl ⟨r, ?_⟩; have hmem := hD₁r r (d - (R₁ + 1) - prefixSum b₁ r) (by omega)
        rw [show R₁ + 1 + prefixSum b₁ r + (d - (R₁ + 1) - prefixSum b₁ r) = d by omega] at hmem
        change if (1 : Fin 2) = 0 then d ∈ (D₀r r : Set ℕ) else d ∈ (D₁r r : Set ℕ)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; exact hmem

/-- **Arithmetic Capacity Criterion for Two-Block Decompositions**: for odd integers `m ≥ 7` and
`y ≥ m`, if there exists `k'` satisfying the arithmetic capacity inequalities, then
`completeGraphHole (Fin y) (Fin (2 * m))` admits a `C_m`-decomposition. -/
theorem twoBlock_hole_decomp_of_capacity {m y k' : ℕ} (hm_odd : Odd m) (hm7 : 7 ≤ m)
    (hy_odd : Odd y) (hmy : m ≤ y)
    (hk'_le : k' ≤ min (((2 * y + 2 * m - 1) / m) * m - 2 * y - m) ((2 * y + 2 * m - 1) / m - 1))
    (hpar : ((2 * y + 2 * m - 1) / m - k') % 2 = y % 2)
    (hgk_le : (2 * y + 2 * m - 1) / m - k' ≤ m)
    (hlo : 2 * k' + ((2 * y + 2 * m - 1) / m - k') ≤ y)
    (hhi : y ≤ k' * (2 * (((m - 1) / 2) / 2)) +
      ((2 * y + 2 * m - 1) / m - k') * (2 * ((((m - 1) / 2) - 1) / 2) + 1)) :
    (completeGraphHole (Fin y) (Fin (2 * m))).HasHDecomposition (cycleGraph m) := by
  have : NeZero m := ⟨by omega⟩; let g := (2 * y + 2 * m - 1) / m; let e := g * m - 2 * y - m
  let s_max := (m - 1) / 2; let s_even := 2 * (s_max / 2); let s_odd := 2 * ((s_max - 1) / 2) + 1
  have hgm_lo : 2 * y + m ≤ g * m := (twoBlock_div_bounds (by omega)).1
  have hgm_hi : g * m ≤ 2 * y + 2 * m - 1 := (twoBlock_div_bounds (by omega)).2
  have he_lt : e < m := by dsimp [e]; omega
  have hg_ge : 3 ≤ g := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hk'_e : k' ≤ e := le_trans hk'_le (min_le_left _ _)
  have hk'_g : k' ≤ g - 1 := le_trans hk'_le (min_le_right _ _)
  have hsmax2 : 2 * s_max + 1 = m := by rcases hm_odd with ⟨q, hq⟩; dsimp [s_max]; omega
  let sLo : Fin g → ℕ := fun r ↦ if r.val < k' then 2 else 1
  let sHi : Fin g → ℕ := fun r ↦ if r.val < k' then s_even else s_odd
  have hsLo_sum : ∑ r, sLo r = 2 * k' + (g - k') := by
    simpa [sLo, mul_comm] using sum_ite_lt_fin (show k' ≤ g by omega) 2 1
  have hsHi_sum : ∑ r, sHi r = k' * s_even + (g - k') * s_odd :=
    sum_ite_lt_fin (show k' ≤ g by omega) s_even s_odd
  obtain ⟨s, hs_prop, hs_sum⟩ := exists_parity_sum sLo sHi y
    (fun r ↦ by dsimp [sLo, sHi, s_even, s_odd, s_max]; split_ifs <;> omega)
    (fun r ↦ by dsimp [sLo, sHi, s_even, s_odd, s_max]; split_ifs <;> omega)
    (by rw [hsLo_sum]; exact hlo) (by rw [hsHi_sum]; exact hhi) (by rw [hsLo_sum]; omega)
  have hs_pos : ∀ r, 1 ≤ s r := fun r ↦ by
    have := (hs_prop r).1; dsimp [sLo] at this; split_ifs at this <;> omega
  have hs_le : ∀ r, s r ≤ s_max := fun r ↦ by
    have := (hs_prop r).2.1; dsimp [sHi, s_even, s_odd] at this; split_ifs at this <;> omega
  have hs_ev : ∀ r : Fin g, s r % 2 = 0 ↔ r.val < k' := fun r ↦ by
    have := (hs_prop r).2.2; dsimp [sLo] at this; split_ifs at this <;> omega
  let aLo : Fin g → ℕ := fun r ↦ s r % 2
  let aHi : Fin g → ℕ := fun r ↦ m - 2 * s r - (if s r % 2 = 0 then 1 else 0)
  have haLo_sum : ∑ r, aLo r = g - k' := by
    have h1 : ∀ r : Fin g, aLo r = if r.val < k' then 0 else 1 := fun r ↦ by
      dsimp [aLo]; by_cases hr : r.val < k'
      · simp only [hr, ↓reduceIte, (hs_ev r).2 hr]
      · simp only [hr, ↓reduceIte]; have := mt (hs_ev r).1 hr; omega
    simp_rw [h1]; simpa using sum_ite_lt_fin (show k' ≤ g by omega) 0 1
  have haHi_sum : ∑ r, aHi r = m + e - k' := by
    have h1 : ∀ r : Fin g, aHi r + 2 * s r + (if r.val < k' then 1 else 0) = m := fun r ↦ by
      have := hs_le r; dsimp [aHi] at this ⊢; by_cases hr : r.val < k'
      · simp only [hr, ↓reduceIte, (hs_ev r).2 hr]; omega
      · simp only [hr, ↓reduceIte, mt (hs_ev r).1 hr]; omega
    have h2 : ∑ r : Fin g, (aHi r + 2 * s r + (if r.val < k' then 1 else 0)) = g * m := by
      simp_rw [h1]; simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs_sum,
      sum_ite_lt_fin (by omega) 1 0] at h2; dsimp [e]; omega
  obtain ⟨a, ha_prop, ha_sum⟩ := exists_parity_sum aLo aHi m
    (fun r ↦ by have := hs_le r; dsimp [aLo, aHi]; split_ifs <;> omega)
    (fun r ↦ by have := hs_le r; dsimp [aLo, aHi]; rcases hm_odd with ⟨q, rfl⟩; split_ifs <;> omega)
    (by rw [haLo_sum]; exact hgk_le) (by rw [haHi_sum]; omega)
    (by rw [haLo_sum]; rcases hm_odd with ⟨q, hq⟩; rcases hy_odd with ⟨r, hr⟩; omega)
  have ha_le_m : ∀ r, 2 * s r + a r ≤ m := fun r ↦ by
    have h1 := (ha_prop r).2.1; have h2 := hs_le r; dsimp [aHi] at h1; split_ifs at h1 <;> omega
  let b : Fin g → ℕ := fun r ↦ m - 2 * s r - a r
  have hb_sum : ∑ r, b r = e := by
    have h1 : ∀ r, b r + (2 * s r + a r) = m := fun r ↦ by have := ha_le_m r; dsimp [b]; omega
    have h2 : ∑ r, (b r + (2 * s r + a r)) = g * m := by simp_rw [h1]; simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs_sum, ha_sum] at h2
    dsimp [e]; omega
  let e₀ := e / 2; let e₁ := e - e₀; let R₀ := s_max - e₀; let R₁ := s_max - e₁
  obtain ⟨b₀, hb₀_le, hb₀_sum⟩ := exists_le_sum_eq b e₀ (by rw [hb_sum]; dsimp [e₀]; omega)
  let b₁ : Fin g → ℕ := fun r ↦ b r - b₀ r
  have hb₁_sum : ∑ r, b₁ r = e₁ := by
    have h1 : ∀ r, b₀ r + b₁ r = b r := fun r ↦ by have := hb₀_le r; dsimp [b₁]; omega
    have h2 : ∑ r, (b₀ r + b₁ r) = e := by simp_rw [h1]; exact hb_sum
    rw [Finset.sum_add_distrib, hb₀_sum] at h2; dsimp [e₁]; omega
  let Sr : Fin g → Finset (Fin y) := fun r ↦ (Finset.range (s r)).attach.image fun j ↦
    ⟨prefixSum s r + j.val, by
      have := prefixSum_add_le_sum s r; have := Finset.mem_range.1 j.property; omega⟩
  let Cr : Fin g → Finset (ZMod m) := fun r ↦
    (Finset.univ : Finset (Fin (a r))).image fun j ↦ (prefixSum a r : ZMod m) + (j.val : ZMod m)
  let D₀r : Fin g → Finset ℕ :=
    fun r ↦ (Finset.range (b₀ r)).image fun j ↦ R₀ + 1 + prefixSum b₀ r + j
  let D₁r : Fin g → Finset ℕ :=
    fun r ↦ (Finset.range (b₁ r)).image fun j ↦ R₁ + 1 + prefixSum b₁ r + j
  have hD₀v : ∀ r, ∀ d ∈ D₀r r, 1 ≤ d ∧ 2 * d < m := fun r d hd ↦ by
    simp only [D₀r, Finset.mem_image, Finset.mem_range] at hd; rcases hd with ⟨j, hj, rfl⟩
    have := prefixSum_add_le_sum b₀ r; dsimp [R₀, e₀] at *; omega
  have hD₁v : ∀ r, ∀ d ∈ D₁r r, 1 ≤ d ∧ 2 * d < m := fun r d hd ↦ by
    simp only [D₁r, Finset.mem_image, Finset.mem_range] at hd; rcases hd with ⟨j, hj, rfl⟩
    have := prefixSum_add_le_sum b₁ r; dsimp [R₁, e₁, e₀] at *; omega
  let P_st : Fin g → CyclicOrbit (Fin y) 2 m → Prop := fun r o ↦ match o with
    | .fixed h _ => h ∈ (Sr r : Set (Fin y))
    | .cross _ _ c => c ∈ (Cr r : Set (ZMod m))
    | .diag k d => if k = 0 then d ∈ (D₀r r : Set ℕ) else d ∈ (D₁r r : Set ℕ)
  have hG_st_decomp : ∀ r : Fin g,
    (cyclicOrbitGraph 2 m (P_st r)).HasHDecomposition (cycleGraph m) :=
    fun r ↦ by
      have hSr_c : (Sr r).card = s r := by
        rw [Finset.card_image_of_injective _
          (fun ⟨_, _⟩ ⟨_, _⟩ hij ↦ Subtype.ext (by have := Fin.mk.inj hij; omega)),
          Finset.card_attach, Finset.card_range]
      have hD₀_c : (D₀r r).card = b₀ r := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
      have hD₁_c : (D₁r r).card = b₁ r := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
      have hG := twoBlockStarter_exists (a := a r) hm_odd (by omega) (hs_pos r) (Sr r) hSr_c
        (prefixSum a r : ZMod m) (D₀r r) (D₁r r) (hD₀v r) (hD₁v r)
        (by
          rw [hD₀_c, hD₁_c]; have h1 := ha_le_m r; have h2 := hb₀_le r
          dsimp [b₁, b] at h2 ⊢; omega)
        (by have := (ha_prop r).2.2; dsimp [aLo] at this; omega)
      rw [twoBlockOrbitUnion_eq_cyclicOrbitGraph _ _ _ _ (hD₀v r) (hD₁v r)] at hG
      convert hG using 1; congr 1; funext o; cases o <;> rfl
  have hG_st_pw : ((Finset.univ : Finset (Fin g)) : Set (Fin g)).PairwiseDisjoint
      (fun r ↦ cyclicOrbitGraph 2 m (P_st r)) := by
    intro r₁ _ r₂ _ hne; apply cyclicOrbitGraph_disjoint; intro o ⟨h1, h2⟩; cases o with
    | fixed _ _ =>
      simp only [P_st, Finset.mem_coe, Sr, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_range] at h1 h2
      rcases h1 with ⟨i, hi, h1⟩; rcases h2 with ⟨j, hj, h2⟩
      exact prefixSum_interval_ne s hne hi hj
        (by have := congrArg Fin.val (h1.trans h2.symm); simpa using this)
    | cross _ _ _ =>
      simp only [P_st, Finset.mem_coe, Cr, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨i, h1⟩; rcases h2 with ⟨j, h2⟩
      have ha1 := prefixSum_add_le_sum a r₁; have ha2 := prefixSum_add_le_sum a r₂
      have heq : ((prefixSum a r₁ + i.val : ℕ) : ZMod m) =
        ((prefixSum a r₂ + j.val : ℕ) : ZMod m) := by
        simpa [Nat.cast_add] using h1.trans h2.symm
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact prefixSum_interval_ne a hne i.isLt j.isLt hv
    | diag k _ =>
      fin_cases k
      · simp only [P_st, Finset.mem_coe, D₀r, Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h1 with ⟨i, hi, h1⟩; rcases h2 with ⟨j, hj, h2⟩
        exact prefixSum_interval_ne b₀ hne hi hj (by omega)
      · simp only [P_st, Finset.mem_coe, D₁r, Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h1 with ⟨i, hi, h1⟩; rcases h2 with ⟨j, hj, h2⟩
        exact prefixSum_interval_ne b₁ hne hi hj (by omega)
  have hStAll : (cyclicOrbitGraph 2 m (fun o ↦ ∃ r : Fin g, P_st r o)).HasHDecomposition
      (cycleGraph m) := by
    have hEq : cyclicOrbitGraph 2 m (fun o ↦ ∃ r : Fin g, P_st r o) =
        ⨆ r ∈ (Finset.univ : Finset (Fin g)), cyclicOrbitGraph 2 m (P_st r) := by
      ext u v; simp only [cyclicOrbitGraph_adj, iSup_adj, Finset.mem_univ, iSup_pos]
      exact ⟨fun ⟨o, ho, r, hr⟩ ↦ ⟨r, o, ho, hr⟩, fun ⟨r, o, ho, hr⟩ ↦ ⟨o, ho, r, hr⟩⟩
    rw [hEq]; exact hasHDecomposition_biSup_of_pairwiseDisjoint hG_st_pw fun r _ ↦ hG_st_decomp r
  have hrem_dec : ∀ (k : Fin 2) (R : ℕ), 2 * R < m →
      (cyclicOrbitGraph (H := Fin y) 2 m (fun o ↦ match o with
        | .diag k' d => k' = k ∧ d ∈ Set.Icc 1 R | _ => False)).HasHDecomposition (cycleGraph m) :=
    fun k R hR ↦ by
      have hE : cyclicOrbitGraph (H := Fin y) 2 m (fun o ↦ match o with
          | .diag k' d => k' = k ∧ d ∈ Set.Icc 1 R | _ => False) =
          (circulantGraph m (Set.Icc 1 R)).map (inrFinBlockEmb (Fin y) 2 m k) := by
        rw [← cyclicOrbitGraph_diag_set_eq_map (Fin y) k (Set.Icc 1 R)
          (fun _ hd ↦ ⟨hd.1, by have := hd.2; omega⟩)]
        congr 1; funext o; cases o <;> rfl
      rw [hE]
      exact hasHDecomposition_map_embedding _
        (circulant_prefix_hasHDecomposition hm_odd (by omega) hR)
  have hRem := cyclicOrbitGraph_sup_decomp (by
    intro o ⟨h1, h2⟩; cases o with
    | diag k _ => rw [h1.1] at h2; exact absurd h2.1 (by decide)
    | _ => exact h1) (hrem_dec 0 R₀ (by dsimp [R₀]; omega)) (hrem_dec 1 R₁ (by dsimp [R₁]; omega))
  have hAll := cyclicOrbitGraph_sup_decomp (by
    rintro o ⟨⟨r, h1⟩, h2 | h2⟩ <;> cases o with
    | diag k d =>
      rcases h2 with ⟨rfl, _, hd2⟩
      first
      | (simp only [P_st, Finset.mem_coe, D₀r, Finset.mem_image, Finset.mem_range] at h1;
          rcases h1 with ⟨_, _, h⟩; omega)
      | (simp only [P_st, Finset.mem_coe, D₁r, Finset.mem_image, Finset.mem_range] at h1;
          rcases h1 with ⟨_, _, h⟩; omega)
    | _ => exact h2) hStAll hRem
  have hEqHole := twoBlock_capacity_eq_hole hm_odd s a b₀ b₁ hs_sum ha_sum
    (by rw [hb₀_sum]; dsimp [R₀, e₀, s_max]; omega)
    (by rw [hb₁_sum]; dsimp [R₁, e₁, e₀, s_max]; omega)
    Sr (fun r j hj ↦ Finset.mem_image.2 ⟨⟨j, Finset.mem_range.2 hj⟩, Finset.mem_attach _ _, rfl⟩)
    Cr (fun r j hj ↦ Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
    D₀r D₁r (fun r j hj ↦ Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
    (fun r j hj ↦ Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
  have hAll' : (completeGraphHole (Fin y) (Fin 2 × ZMod m)).HasHDecomposition (cycleGraph m) := by
    rw [← hEqHole]; convert hAll using 1
  have hcard : Fintype.card (Fin 2 × ZMod m) = Fintype.card (Fin (2 * m)) := by simp
  exact hAll'.congr (completeGraphHoleCongr (Equiv.refl _) (Fintype.equivOfCardEq hcard)) Iso.refl

/-! #### Capacity Range Verification -/

private lemma twoBlock_lower_bound {m y k' : ℕ} (hm7 : 7 ≤ m) (hmy : m ≤ y)
    (hk' : k' ≤ (2 * y + 2 * m - 1) / m - 1) :
    2 * k' + ((2 * y + 2 * m - 1) / m - k') ≤ y := by
  let g := (2 * y + 2 * m - 1) / m
  have hgm_hi : g * m ≤ 2 * y + 2 * m - 1 := (twoBlock_div_bounds (by omega)).2
  have hg1 : 1 ≤ g := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h2g : m * (2 * g - 1) + m = 2 * (g * m) := by zify [(show 1 ≤ 2 * g by omega)]; ring
  have h1 : m * (2 * g - 1) ≤ 4 * y + 3 * m - 2 := by omega
  have h2 : 4 * y + 3 * m ≤ m * y :=
    le_trans (by omega : 4 * y + 3 * m ≤ 7 * y) (Nat.mul_le_mul_right y hm7)
  have : 2 * g - 1 ≤ y := Nat.le_of_mul_le_mul_left (by omega : m * (2 * g - 1) ≤ m * y) (by omega)
  dsimp [g] at *; omega

private lemma twoBlock_capacity_mod3 {m y : ℕ} (hm_odd : Odd m) (hm7 : 7 ≤ m) (hm4 : m % 4 = 3)
    (hy_odd : Odd y) (hmy : m ≤ y) (hreg : y < 3 * m ∨ (11 ≤ m ∧ y < 5 * m)) :
    (completeGraphHole (Fin y) (Fin (2 * m))).HasHDecomposition (cycleGraph m) := by
  let g := (2 * y + 2 * m - 1) / m; let e := g * m - 2 * y - m; let k' := (g + 1) % 2
  have hgm_lo : 2 * y + m ≤ g * m := (twoBlock_div_bounds (by omega)).1
  have hgm_hi : g * m ≤ 2 * y + 2 * m - 1 := (twoBlock_div_bounds (by omega)).2
  have hgm_eq : g * m = 2 * y + m + e := by dsimp [e]; omega
  have hg_ge : 3 ≤ g := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hg_par : g % 2 = (1 + e) % 2 := by
    rcases hy_odd with ⟨r, hr⟩
    have h2 : (g * m) % 2 = g % 2 := by
      rw [Nat.mul_mod, show m % 2 = 1 by omega, mul_one, Nat.mod_mod]
    have := congrArg (· % 2) hgm_eq; omega
  have hg_le : g ≤ m := by
    rcases hreg with h3 | ⟨hm11, h5⟩
    · have : g ≤ 7 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)); omega
    · have : g ≤ 11 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)); omega
  have hk'_le : k' ≤ min e (g - 1) := by
    rcases Nat.eq_zero_or_pos k' with hk0 | hk1 <;> dsimp [k'] at * <;> omega
  have hy1 : y % 2 = 1 := by rcases hy_odd with ⟨r, rfl⟩; omega
  apply twoBlock_hole_decomp_of_capacity (k' := k') hm_odd hm7 hy_odd hmy hk'_le
    (by dsimp [k']; omega) (by omega)
    (twoBlock_lower_bound hm7 hmy (le_trans hk'_le (min_le_right _ _)))
  rw [show 2 * (((m - 1) / 2) / 2) = (m - 3) / 2 by omega,
    show 2 * ((((m - 1) / 2) - 1) / 2) + 1 = (m - 1) / 2 by omega]
  have hk'_g : k' ≤ g := by dsimp [k']; omega
  have hgm1 : g * (m - 1) + g = g * m := by zify [(show 1 ≤ m by omega)]; ring
  have h2m : 2 * (k' * ((m - 3) / 2) + (g - k') * ((m - 1) / 2)) + 2 * k' = g * (m - 1) := by
    have h1 : 2 * ((m - 3) / 2) = m - 3 := by omega
    have h2 : 2 * ((m - 1) / 2) = m - 1 := by omega
    calc 2 * (k' * ((m - 3) / 2) + (g - k') * ((m - 1) / 2)) + 2 * k'
        = k' * (2 * ((m - 3) / 2)) + (g - k') * (2 * ((m - 1) / 2)) + 2 * k' := by ring
      _ = k' * (m - 3) + (g - k') * (m - 1) + 2 * k' := by rw [h1, h2]
      _ = g * (m - 1) := by zify [hk'_g, (show 3 ≤ m by omega), (show 1 ≤ m by omega)]; ring
  suffices hgoal : 2 * y + 2 * k' ≤ g * (m - 1) by
    change y ≤ k' * ((m - 3) / 2) + (g - k') * ((m - 1) / 2); omega
  have hkey : m * (g * (m - 1)) = (2 * y + m + e) * (m - 1) := by
    calc m * (g * (m - 1)) = (g * m) * (m - 1) := by ring
      _ = (2 * y + m + e) * (m - 1) := by rw [hgm_eq]
  by_cases hk0 : k' = 0
  · rw [hk0]; suffices m * (2 * y) ≤ m * (g * (m - 1)) by nlinarith
    rw [hkey]; rcases hreg with h3 | ⟨hm11, h5⟩ <;> (zify [(show 1 ≤ m by omega)] at *; nlinarith)
  · have hk1 : k' = 1 := by dsimp [k'] at hk0 ⊢; omega
    have he1 : 1 ≤ e := by have := le_trans hk'_le (min_le_left _ _); omega
    rw [hk1]; rcases hreg with h3 | ⟨hm11, h5⟩
    · have hg7 : g ≤ 7 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
      by_cases h7 : g = 7
      · have : 4 ≤ e := by rcases hy_odd with ⟨r, rfl⟩; omega
        omega
      · omega
    · have hg11 : g ≤ 11 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
      by_cases h11 : g = 11
      · have : 4 ≤ e := by rcases hy_odd with ⟨r, rfl⟩; omega
        omega
      · omega

private lemma twoBlock_capacity_mod1 {m y : ℕ} (hm_odd : Odd m) (hm9 : 9 ≤ m) (hm1 : m % 4 = 1)
    (hy_odd : Odd y) (hmy : m ≤ y)
    (hgk : (2 * y + 2 * m - 1) / m - min (((2 * y + 2 * m - 1) / m) * m - 2 * y - m)
      ((2 * y + 2 * m - 1) / m - 1) ≤ m)
    (hbranch : (((2 * y + 2 * m - 1) / m) * m - 2 * y - m ≤ (2 * y + 2 * m - 1) / m - 1 →
        3 * ((2 * y + 2 * m - 1) / m) ≤ m + 3 * (((2 * y + 2 * m - 1) / m) * m - 2 * y - m)) ∧
      ((2 * y + 2 * m - 1) / m ≤ ((2 * y + 2 * m - 1) / m) * m - 2 * y - m →
        2 * y ≤ m * (m - 3) + (((2 * y + 2 * m - 1) / m) * m - 2 * y - m) * (m - 1))) :
    (completeGraphHole (Fin y) (Fin (2 * m))).HasHDecomposition (cycleGraph m) := by
  let g := (2 * y + 2 * m - 1) / m; let e := g * m - 2 * y - m; let k' := min e (g - 1)
  have hgm_lo : 2 * y + m ≤ g * m := (twoBlock_div_bounds (by omega)).1
  have hgm_hi : g * m ≤ 2 * y + 2 * m - 1 := (twoBlock_div_bounds (by omega)).2
  have hgm_eq : g * m = 2 * y + m + e := by dsimp [e]; omega
  have hg_ge : 3 ≤ g := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hg_par : g % 2 = (1 + e) % 2 := by
    rcases hy_odd with ⟨r, hr⟩
    have h2 : (g * m) % 2 = g % 2 := by
      rw [Nat.mul_mod, show m % 2 = 1 by omega, mul_one, Nat.mod_mod]
    have := congrArg (· % 2) hgm_eq; omega
  apply twoBlock_hole_decomp_of_capacity (k' := k') hm_odd (by omega) hy_odd hmy le_rfl
    (by rcases hy_odd with ⟨r, rfl⟩; dsimp [k']
        by_cases h : e ≤ g - 1 <;> [rw [min_eq_left h]; rw [min_eq_right (by omega)]] <;> omega)
    hgk (twoBlock_lower_bound (by omega) hmy (min_le_right _ _))
  rw [show 2 * (((m - 1) / 2) / 2) = (m - 1) / 2 by omega,
    show 2 * ((((m - 1) / 2) - 1) / 2) + 1 = (m - 3) / 2 by omega]
  have hk'_g : k' ≤ g := by dsimp [k']; omega
  have h2m : 2 * (k' * ((m - 1) / 2) + (g - k') * ((m - 3) / 2)) = g * (m - 3) + 2 * k' := by
    have h1 : 2 * ((m - 1) / 2) = m - 1 := by omega
    have h2 : 2 * ((m - 3) / 2) = m - 3 := by omega
    calc 2 * (k' * ((m - 1) / 2) + (g - k') * ((m - 3) / 2))
        = k' * (2 * ((m - 1) / 2)) + (g - k') * (2 * ((m - 3) / 2)) := by ring
      _ = k' * (m - 1) + (g - k') * (m - 3) := by rw [h1, h2]
      _ = g * (m - 3) + 2 * k' := by
        zify [hk'_g, (show 3 ≤ m by omega), (show 1 ≤ m by omega)]; ring
  suffices hgoal : m * (2 * y) ≤ m * (g * (m - 3) + 2 * k') by
    change y ≤ k' * ((m - 1) / 2) + (g - k') * ((m - 3) / 2); nlinarith
  have hkey : m * (g * (m - 3) + 2 * k') = (2 * y + m + e) * (m - 3) + 2 * m * k' := by
    calc m * (g * (m - 3) + 2 * k') = (g * m) * (m - 3) + 2 * m * k' := by ring
      _ = (2 * y + m + e) * (m - 3) + 2 * m * k' := by rw [hgm_eq]
  by_cases heg : e ≤ g - 1
  · have hk'e : k' = e := min_eq_left heg; have h3g : 3 * g ≤ m + 3 * e := hbranch.1 heg
    rw [hkey, hk'e]; zify [(show 3 ≤ m by omega)] at hgm_eq h3g ⊢; nlinarith
  · have hk'g : k' = g - 1 := min_eq_right (by omega)
    have h2y : 2 * y ≤ m * (m - 3) + e * (m - 1) := hbranch.2 (by dsimp [g, e] at heg ⊢; omega)
    rw [hkey, hk'g]; zify [(show 3 ≤ m by omega), (show 1 ≤ m by omega),
      (show 1 ≤ g by omega)] at hgm_eq h2y ⊢; nlinarith

/-- **Capacity Criterion Verification (Small `y`)**: for all odd `m ≥ 7` and odd `y` with
`m ≤ y < 3 * m`, `K_{y + 2m} \ K_y` admits a `C_m`-decomposition. -/
theorem twoBlock_hole_decomp_small_y {m y : ℕ} (hm_odd : Odd m) (hm7 : 7 ≤ m)
    (hy_odd : Odd y) (hmy : m ≤ y) (hy3m : y < 3 * m) :
    (completeGraphHole (Fin y) (Fin (2 * m))).HasHDecomposition (cycleGraph m) := by
  by_cases hm4 : m % 4 = 3
  · exact twoBlock_capacity_mod3 hm_odd hm7 hm4 hy_odd hmy (Or.inl hy3m)
  · have hm9 : 9 ≤ m := by rcases hm_odd with ⟨q, rfl⟩; omega
    have hm1 : m % 4 = 1 := by rcases hm_odd with ⟨q, rfl⟩; omega
    let g := (2 * y + 2 * m - 1) / m; let e := g * m - 2 * y - m
    have hgm_lo : 2 * y + m ≤ g * m := (twoBlock_div_bounds (by omega)).1
    have hgm_eq : g * m = 2 * y + m + e := by dsimp [e]; omega
    have hg_ge : 3 ≤ g := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hg_le : g ≤ 7 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
    apply twoBlock_capacity_mod1 hm_odd hm9 hm1 hy_odd hmy (by omega)
    refine ⟨fun _ ↦ ?_, fun heg ↦ by
      zify [(show 3 ≤ m by omega), (show 1 ≤ m by omega)] at *; nlinarith⟩
    change 3 * g ≤ m + 3 * e
    have hpar4 : e % 4 = (g + 1) % 4 := by
      rcases hy_odd with ⟨r, hr⟩; have h4 := congrArg (· % 4) hgm_eq
      have hgm4 : (g * m) % 4 = g % 4 := by rw [Nat.mul_mod, hm1, mul_one, Nat.mod_mod]
      omega
    interval_cases g <;> omega

/-- **Capacity Criterion Verification (Medium `y`)**: for all odd `m ≥ 9` and odd `y` with
`3 * m ≤ y < 5 * m` such that either `19 ≤ m` or (`3 * m < y` and
`m ∣ (y - 2 * m) * (y - 2 * m - 1) / 2`), `K_{y + 2m} \ K_y` admits a `C_m`-decomposition. -/
theorem twoBlock_hole_decomp_mid_y {m y : ℕ} (hm_odd : Odd m) (hm9 : 9 ≤ m)
    (hy_odd : Odd y) (h3my : 3 * m ≤ y) (hy5m : y < 5 * m)
    (hcond : 19 ≤ m ∨ (3 * m < y ∧ m ∣ (y - 2 * m) * (y - 2 * m - 1) / 2)) :
    (completeGraphHole (Fin y) (Fin (2 * m))).HasHDecomposition (cycleGraph m) := by
  by_cases hm4 : m % 4 = 3
  · exact twoBlock_capacity_mod3 hm_odd (by omega) hm4 hy_odd (by omega) (Or.inr ⟨by omega, hy5m⟩)
  · have hm1 : m % 4 = 1 := by rcases hm_odd with ⟨q, rfl⟩; omega
    let g := (2 * y + 2 * m - 1) / m; let e := g * m - 2 * y - m
    have hgm_lo : 2 * y + m ≤ g * m := (twoBlock_div_bounds (by omega)).1
    have hgm_eq : g * m = 2 * y + m + e := by dsimp [e]; omega
    have hg_ge : 7 ≤ g := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hg_le : g ≤ 11 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
    have hsmall_y : m < 21 → y = 4 * m + 1 := fun hm21 ↦ by
      rcases hcond with h19 | ⟨hgt, hdvd⟩
      · omega
      · have hdec : ∀ (m' : Fin 18) (x : Fin 51), (m'.val = 9 ∨ m'.val = 13 ∨ m'.val = 17) →
            m'.val < x.val → x.val < 3 * m'.val → x.val % 2 = 1 →
            (x.val * (x.val - 1) / 2) % m'.val = 0 → x.val = 2 * m'.val + 1 := by decide
        have hmc : m = 9 ∨ m = 13 ∨ m = 17 := by omega
        have hd0 : ((y - 2 * m) * (y - 2 * m - 1) / 2) % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hy1 : (y - 2 * m) % 2 = 1 := by rcases hy_odd with ⟨r, rfl⟩; omega
        have hx := hdec ⟨m, by omega⟩ ⟨y - 2 * m, by omega⟩ (by dsimp; exact hmc)
          (by dsimp; omega) (by dsimp; omega) (by dsimp; exact hy1) (by dsimp; exact hd0)
        dsimp at hx; omega
    apply twoBlock_capacity_mod1 hm_odd hm9 hm1 hy_odd (by omega)
    · by_cases hm11 : 11 ≤ m
      · omega
      · have hm9' : m = 9 := by omega
        have hy37 : y = 37 := by have := hsmall_y (by omega); omega
        subst hm9' hy37; decide
    · refine ⟨fun heg ↦ ?_, fun heg ↦ ?_⟩
      · change 3 * g ≤ m + 3 * e; by_cases hm21 : 21 ≤ m
        · have hpar4 : e % 4 = (g + 1) % 4 := by
            rcases hy_odd with ⟨r, hr⟩; have h4 := congrArg (· % 4) hgm_eq
            have hgm4 : (g * m) % 4 = g % 4 := by rw [Nat.mul_mod, hm1, mul_one, Nat.mod_mod]
            omega
          interval_cases g <;> omega
        · have hy4 := hsmall_y (by omega); have hmc : m = 9 ∨ m = 13 ∨ m = 17 := by omega
          rcases hmc with rfl | rfl | rfl <;> (subst hy4; dsimp [g, e] at heg ⊢; omega)
      · by_cases hm13 : 13 ≤ m
        · zify [(show 3 ≤ m by omega), (show 1 ≤ m by omega)] at *; nlinarith
        · have hm9' : m = 9 := by omega
          have hy37 : y = 37 := by have := hsmall_y (by omega); omega
          subst hm9' hy37; decide

/-! ### Computable Cyclic Starter Verifier and Four Finite Small Holes -/

private def allCyclicOrbits (F K m : ℕ) : List (CyclicOrbit (Fin F) K m) :=
  ((List.finRange F).flatMap fun f ↦ (List.finRange K).map fun k ↦ .fixed f k) ++
  ((List.finRange K).flatMap fun k₁ ↦
    ((List.finRange K).filter fun k₂ ↦ decide (k₁ < k₂)).flatMap fun k₂ ↦
      (List.finRange m).map fun c ↦ .cross k₁ k₂ (c.val : ZMod m)) ++
  ((List.finRange K).flatMap fun k ↦ (List.range ((m - 1) / 2)).map fun i ↦ .diag k (i + 1))

private lemma mem_allCyclicOrbits {F K m : ℕ} [NeZero m] (hm_odd : Odd m)
    {u v : Fin F ⊕ Fin K × ZMod m} {o : CyclicOrbit (Fin F) K m}
    (ho : cyclicOrbitTag u v = some o) : o ∈ allCyclicOrbits F K m := by
  simp only [allCyclicOrbits, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, List.mem_range, decide_eq_true_eq, true_and]
  rcases u with f | ⟨k₁, x⟩ <;> rcases v with f' | ⟨k₂, y⟩
  · simp at ho
  · simp only [cyclicOrbitTag_inl_inr, Option.some.injEq] at ho; subst ho
    exact Or.inl (Or.inl ⟨f, k₂, rfl⟩)
  · simp only [cyclicOrbitTag_inr_inl, Option.some.injEq] at ho; subst ho
    exact Or.inl (Or.inl ⟨f', k₁, rfl⟩)
  · rcases lt_trichotomy k₁ k₂ with h1 | rfl | h2
    · rw [cyclicOrbitTag_inr_inr_of_lt h1] at ho; injection ho with ho; subst ho
      exact Or.inl (Or.inr ⟨k₁, k₂, h1, ⟨(y - x).val, (y - x).val_lt⟩, by simp⟩)
    · by_cases hxy : x = y
      · subst hxy; simp at ho
      · rw [cyclicOrbitTag_inr_inr_diag k₁ hxy] at ho; injection ho with ho; subst ho
        have hbd := cyclicOrbitTag_diag_bounds (H := Fin F) hm_odd
          (cyclicOrbitTag_inr_inr_diag k₁ hxy)
        exact Or.inr ⟨k₁, min (y - x).val (m - (y - x).val) - 1, by omega, by congr 1; omega⟩
    · rw [cyclicOrbitTag_inr_inr_of_gt h2] at ho; injection ho with ho; subst ho
      exact Or.inl (Or.inr ⟨k₂, k₁, h2, ⟨(x - y).val, (x - y).val_lt⟩, by simp⟩)

private def cycNext {m : ℕ} [NeZero m] (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩

private def checkStarters {F K m S : ℕ} [NeZero m] [NeZero K]
    (inT : CyclicOrbit (Fin F) K m → Bool) (v : Fin S → Fin m → Fin F ⊕ Fin K × ZMod m) : Bool :=
  let flat := (List.finRange S).flatMap fun s ↦
    (List.finRange m).map fun i ↦ (cyclicOrbitTag (v s i) (v s (cycNext i))).getD (.diag 0 0)
  (List.finRange S).all (fun s ↦ decide ((List.finRange m).map (v s)).Nodup) &&
  (List.finRange S).all (fun s ↦ (List.finRange m).all fun i ↦
    (cyclicOrbitTag (v s i) (v s (cycNext i))).isSome) &&
  decide flat.Nodup && flat.all inT &&
  (allCyclicOrbits F K m).all (fun o ↦ !inT o || decide (o ∈ flat))

private lemma hasHDecomposition_of_checkStarters {F K m S : ℕ} [NeZero m] [NeZero K]
    (hm_odd : Odd m) (hm3 : 3 ≤ m) (inT : CyclicOrbit (Fin F) K m → Bool)
    (v : Fin S → Fin m → Fin F ⊕ Fin K × ZMod m) (hchk : checkStarters inT v = true) :
    (cyclicOrbitGraph K m (fun o ↦ inT o = true)).HasHDecomposition (cycleGraph m) := by
  unfold checkStarters at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨hv_nd, hsome⟩, hflat_nd⟩, hflat_in⟩, hcov⟩
  let f : Fin S → Fin m → CyclicOrbit (Fin F) K m := fun s i ↦
    (cyclicOrbitTag (v s i) (v s (cycNext i))).getD (.diag 0 0)
  apply cyclicOrbitGraph_hasHDecomposition_of_fam hm_odd hm3 v ?_ f ?_ ?_ ?_ ?_
  · intro s i j hij
    exact (List.nodup_map_iff_inj_on (List.nodup_finRange m)).1 (hv_nd s)
      i (List.mem_finRange i) j (List.mem_finRange j) hij
  · intro s i; dsimp only [f]; have hs := hsome s i
    change cyclicOrbitTag (v s i) (v s (cycNext i)) = _
    cases h : cyclicOrbitTag (v s i) (v s (cycNext i)) with
    | none => rw [h] at hs; simp at hs
    | some o => rfl
  · rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ heq
    rw [List.flatMap_def] at hflat_nd
    have hpw := List.nodup_flatten.1 (show ((List.finRange S).map fun s' ↦
      (List.finRange m).map (f s')).flatten.Nodup from hflat_nd)
    by_cases hs : s₁ = s₂
    · subst hs
      have hnd := hpw.1 ((List.finRange m).map (f s₁))
        (List.mem_map.2 ⟨s₁, List.mem_finRange s₁, rfl⟩)
      exact Prod.ext rfl ((List.nodup_map_iff_inj_on (List.nodup_finRange m)).1 hnd
        i₁ (List.mem_finRange i₁) i₂ (List.mem_finRange i₂) heq)
    · exfalso
      have hdisj : List.Disjoint ((List.finRange m).map (f s₁)) ((List.finRange m).map (f s₂)) := by
        have hget : ∀ s : Fin S,
            (((List.finRange S).map fun s' ↦ (List.finRange m).map (f s'))[s.val]'(by simp)) =
              (List.finRange m).map (f s) := fun s ↦ by simp
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs) with hlt | hgt
        · simpa only [hget] using
            List.pairwise_iff_getElem.1 hpw.2 s₁.val s₂.val (by simp) (by simp) hlt
        · simpa only [hget] using
            (List.pairwise_iff_getElem.1 hpw.2 s₂.val s₁.val (by simp) (by simp) hgt).symm
      exact hdisj (List.mem_map.2 ⟨i₁, List.mem_finRange i₁, rfl⟩)
        (List.mem_map.2 ⟨i₂, List.mem_finRange i₂, heq.symm⟩)
  · intro s i
    exact hflat_in _ (List.mem_flatMap.2 ⟨s, List.mem_finRange s, List.mem_map.2 ⟨i,
      List.mem_finRange i, rfl⟩⟩)
  · intro o ⟨_, _, ho⟩ hpo
    have hm := (hcov o (mem_allCyclicOrbits hm_odd ho)).resolve_left (by simp [hpo])
    obtain ⟨s, _, hm'⟩ := List.mem_flatMap.1 hm; obtain ⟨i, _, hi⟩ := List.mem_map.1 hm'
    exact ⟨s, i, hi⟩

private lemma cyclicOrbitGraph_diag_one_decomp {F K m : ℕ} [NeZero m]
    (hm3 : 3 ≤ m) (k : Fin K) :
    (cyclicOrbitGraph (H :=
      Fin F) K m (fun o ↦ o = .diag k 1)).HasHDecomposition (cycleGraph m) := by
  have hG : cyclicOrbitGraph (H := Fin F) K m (fun o ↦ o = .diag k 1) =
      (circulantGraph m {1}).map (inrFinBlockEmb (Fin F) K m k) := by
    rw [← cyclicOrbitGraph_diag_set_eq_map (Fin F) k {1} (by simp; omega)]
    congr 1; funext o; cases o <;> simp
  rw [hG]
  exact hasHDecomposition_map_embedding _ (circulantGraph_singleton_hasHDecomposition hm3 (by simp))

private def splitOrbitPred (F K m s : ℕ) : CyclicOrbit (Fin F) K m → Prop
  | .fixed _ k => s ≤ k.val | .cross _ k₂ _ => s ≤ k₂.val | .diag k _ => s ≤ k.val

private lemma cyclicOrbitGraph_split_iso_hole {F K m s : ℕ} [NeZero m] (hs : s ≤ K) :
    Nonempty (cyclicOrbitGraph (H := Fin F) K m (splitOrbitPred F K m s) ≃g
      completeGraphHole (Fin (F + s * m)) (Fin ((K - s) * m))) := by
  let eSplit : (Fin F ⊕ Fin K × ZMod m) ≃ (Fin F ⊕ Fin s × ZMod m) ⊕ (Fin (K - s) × ZMod m) :=
    { toFun := fun
        | .inl f => .inl (.inl f)
        | .inr (k, x) => if hk : k.val < s then .inl (.inr (⟨k.val, hk⟩, x))
            else .inr (⟨k.val - s, by omega⟩, x)
      invFun := fun
        | .inl (.inl f) => .inl f
        | .inl (.inr (k, x)) => .inr (⟨k.val, by omega⟩, x)
        | .inr (k, x) => .inr (⟨k.val + s, by omega⟩, x)
      left_inv := fun u ↦ by
        rcases u with _ | ⟨k, x⟩
        · rfl
        · by_cases hk : k.val < s
          · simp [hk]
          · simp only [hk, ↓reduceDIte]; congr 2; ext; dsimp; omega
      right_inv := fun u ↦ by
        rcases u with (_ | ⟨k, x⟩) | ⟨k, x⟩
        · rfl
        · simp [k.isLt]
        · simp only [show ¬ (k.val + s < s) by omega, ↓reduceDIte]; congr 2; ext; dsimp; omega }
  refine ⟨RelIso.trans ⟨eSplit, ?_⟩
    (completeGraphHoleCongr (Fintype.equivOfCardEq (by simp)) (Fintype.equivOfCardEq (by simp)))⟩
  intro u v; rcases u with _ | ⟨k₁, x⟩ <;> rcases v with _ | ⟨k₂, y⟩
  · simp [eSplit, completeGraphHole_adj, cyclicOrbitGraph_adj]
  · by_cases hk₂ : k₂.val < s <;> simp [eSplit, hk₂, splitOrbitPred,
      show s ≤ k₂.val ↔ ¬ k₂.val < s by omega, completeGraphHole_adj, cyclicOrbitGraph_adj]
  · by_cases hk₁ : k₁.val < s <;> simp [eSplit, hk₁, splitOrbitPred,
      show s ≤ k₁.val ↔ ¬ k₁.val < s by omega, completeGraphHole_adj, cyclicOrbitGraph_adj]
  · by_cases hk₁ : k₁.val < s <;> by_cases hk₂ : k₂.val < s
    · simp only [eSplit, Equiv.coe_fn_mk, hk₁, hk₂, ↓reduceDIte, completeGraphHole_adj,
        cyclicOrbitGraph_adj, false_iff, not_exists, not_and]
      intro o ho; rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · rw [cyclicOrbitTag_inr_inr_of_lt hlt] at ho; injection ho with ho; subst ho
        dsimp [splitOrbitPred]; omega
      · by_cases hxy : x = y
        · subst hxy; simp at ho
        · rw [cyclicOrbitTag_inr_inr_diag k₁ hxy] at ho; injection ho with ho; subst ho
          dsimp [splitOrbitPred]; omega
      · rw [cyclicOrbitTag_inr_inr_of_gt hgt] at ho; injection ho with ho; subst ho
        dsimp [splitOrbitPred]; omega
    · simp only [eSplit, Equiv.coe_fn_mk, hk₁, hk₂, ↓reduceDIte, completeGraphHole_adj,
        cyclicOrbitGraph_adj, true_iff]
      have h12 : k₁ < k₂ := Fin.lt_def.2 (by omega)
      exact ⟨.cross k₁ k₂ (y - x), cyclicOrbitTag_inr_inr_of_lt h12 x y,
        by dsimp [splitOrbitPred]; omega⟩
    · simp only [eSplit, Equiv.coe_fn_mk, hk₁, hk₂, ↓reduceDIte, completeGraphHole_adj,
        cyclicOrbitGraph_adj, true_iff]
      have h21 : k₂ < k₁ := Fin.lt_def.2 (by omega)
      exact ⟨.cross k₂ k₁ (x - y), cyclicOrbitTag_inr_inr_of_gt h21 x y,
        by dsimp [splitOrbitPred]; omega⟩
    · simp only [eSplit, Equiv.coe_fn_mk, hk₁, hk₂, ↓reduceDIte, completeGraphHole_adj,
        cyclicOrbitGraph_adj, ne_eq]
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · simp only [cyclicOrbitTag_inr_inr_of_lt hlt, Option.some.injEq, exists_eq_left',
          splitOrbitPred, show s ≤ k₂.val by omega, iff_true]
        intro h; have := Fin.mk.inj (Prod.mk.inj h).1; have := Fin.lt_def.1 hlt; omega
      · by_cases hxy : x = y
        · subst hxy; simp
        · simp [cyclicOrbitTag_inr_inr_diag k₁ hxy, hxy, splitOrbitPred, show s ≤ k₁.val by omega]
      · simp only [cyclicOrbitTag_inr_inr_of_gt hgt, Option.some.injEq, exists_eq_left',
          splitOrbitPred, show s ≤ k₁.val by omega, iff_true]
        intro h; have := Fin.mk.inj (Prod.mk.inj h).1; have := Fin.lt_def.1 hgt; omega

private lemma hole_decomp_starters_fixed {F K m s S : ℕ} [NeZero m] [NeZero K]
    (hm_odd : Odd m) (hm3 : 3 ≤ m) (hs : s ≤ K) (kFix : Fin K → Bool)
    (hkFix : ∀ k, kFix k = true → s ≤ k.val) (v : Fin S → Fin m → Fin F ⊕ Fin K × ZMod m)
    (hchk : checkStarters (fun o ↦ match o with
      | .fixed _ k => decide (s ≤ k.val)
      | .cross _ k₂ _ => decide (s ≤ k₂.val)
      | .diag k d => decide (s ≤ k.val) && !(kFix k && decide (d = 1))) v = true) :
    (completeGraphHole (Fin (F + s * m)) (Fin ((K - s) * m))).HasHDecomposition (cycleGraph m) := by
  let inSt : CyclicOrbit (Fin F) K m → Bool := fun o ↦ match o with
    | .fixed _ k => decide (s ≤ k.val)
    | .cross _ k₂ _ => decide (s ≤ k₂.val)
    | .diag k d => decide (s ≤ k.val) && !(kFix k && decide (d = 1))
  have hSt := hasHDecomposition_of_checkStarters hm_odd hm3 inSt v hchk
  have hFix : (cyclicOrbitGraph (H := Fin F) K m (fun o ↦ match o with
      | .diag k d => kFix k = true ∧ d = 1 | _ => False)).HasHDecomposition (cycleGraph m) := by
    have hEq : cyclicOrbitGraph (H := Fin F) K m
        (fun o ↦ match o with | .diag k d => kFix k = true ∧ d = 1 | _ => False) =
        ⨆ k ∈ Finset.univ.filter (fun k : Fin K ↦ kFix k = true),
          cyclicOrbitGraph (H := Fin F) K m (fun o ↦ o = .diag k 1) := by
      ext u v
      simp only [cyclicOrbitGraph_adj, iSup_adj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨o, ho, hp⟩ ↦ match o, ho, hp with
        | .diag k _, ho, ⟨hk, rfl⟩ => ⟨k, hk, .diag k 1, ho, rfl⟩,
        fun ⟨k, hk, _, ho, h⟩ ↦ ⟨.diag k 1, h ▸ ho, hk, rfl⟩⟩
    rw [hEq]; exact hasHDecomposition_biSup_of_pairwiseDisjoint
      (fun _ _ _ _ hne ↦ cyclicOrbitGraph_disjoint fun _ ⟨h1, h2⟩ ↦
        hne (by rw [h1] at h2; injection h2))
      (fun k _ ↦ cyclicOrbitGraph_diag_one_decomp hm3 k)
  have hAll := cyclicOrbitGraph_sup_decomp (by
    rintro o ⟨h1, h2⟩; cases o with
    | diag k d => rcases h2 with ⟨hk, rfl⟩; simp [inSt, hk] at h1
    | _ => exact h2) hSt hFix
  obtain ⟨iso⟩ := cyclicOrbitGraph_split_iso_hole (F := F) (K := K) (m := m) (s := s) hs
  have heq : cyclicOrbitGraph (H := Fin F) K m
      (fun o ↦ inSt o = true ∨ match o with | .diag k d => kFix k = true ∧ d = 1 | _ => False) =
      cyclicOrbitGraph K m (splitOrbitPred F K m s) := by
    ext u v; simp only [cyclicOrbitGraph_adj]
    refine exists_congr fun o ↦ and_congr_right fun _ ↦ ?_
    cases o with
    | fixed _ k => simp [inSt, splitOrbitPred]
    | cross _ k₂ _ => simp [inSt, splitOrbitPred]
    | diag k d =>
      simp only [inSt, splitOrbitPred, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.eq_false_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨hk, _⟩)
        · exact h
        · exact hkFix k hk
      · intro h; by_cases hkd : kFix k = true ∧ d = 1
        · exact Or.inr hkd
        · refine Or.inl ⟨h, fun h' ↦ hkd ?_⟩
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using h'
  rw [heq] at hAll; exact hAll.congr iso Iso.refl

/-- Explicit `C_5`-decomposition of `K_{15} \ K_5` (`19` copies of `C_5`). -/
theorem hole_decomp_15_5 :
    (completeGraphHole (Fin 5) (Fin 10)).HasHDecomposition (cycleGraph 5) := by
  have : Fact (1 < 5) := ⟨by decide⟩
  let r (k : Fin 2) (x : ZMod 5) : Fin 5 ⊕ Fin 2 × ZMod 5 := .inr (k, x)
  let l (f : Fin 5) : Fin 5 ⊕ Fin 2 × ZMod 5 := .inl f
  let inRem : CyclicOrbit (Fin 5) 2 5 → Bool := fun o ↦
    decide (o = .cross 0 1 3 ∨ o = .cross 0 1 4 ∨ o = .diag 0 2)
  let inSt : CyclicOrbit (Fin 5) 2 5 → Bool := fun o ↦ !(o == .diag 1 1) && !inRem o
  let st : Fin 3 → Fin 5 → Fin 5 ⊕ Fin 2 × ZMod 5 :=
    ![ ![r 0 0, r 1 0, r 0 4, r 1 1, l 0], ![r 0 0, r 0 1, l 1, r 1 0, l 2],
       ![r 1 0, r 1 2, l 3, r 0 0, l 4] ]
  have hSt := hasHDecomposition_of_checkStarters (F := 5) (K := 2) (m := 5) (S := 3)
    ⟨2, rfl⟩ (by omega) inSt st (by decide)
  have hFix := cyclicOrbitGraph_diag_one_decomp (F := 5) (K := 2) (m := 5) (by omega) 1
  let cyc3 : Fin 3 → ZMod 5 → Fin 5 ⊕ Fin 2 × ZMod 5 := fun i x ↦
    (![ ![r 0 0, r 1 4, r 0 1, r 1 0, r 0 2], ![r 0 2, r 1 1, r 0 3, r 1 2, r 0 4],
        ![r 0 4, r 1 3, r 0 0, r 0 3, r 0 1] ] i) ⟨x.val, x.val_lt⟩
  have hRem : (cyclicOrbitGraph 2 5 (fun o ↦ inRem o = true)).HasHDecomposition (cycleGraph 5) := by
    have hinj : ∀ i : Fin 3, Function.Injective (cyc3 i) := by decide
    apply hasHDecomposition_cycleGraph_of_embeddings (by omega) (fun i ↦ ⟨cyc3 i, hinj i⟩)
    · intro i x; have h : (match cyclicOrbitTag (cyc3 i x) (cyc3 i (x + 1)) with
          | some o => inRem o | none => false) = true := by revert i x; decide
      cases ht : cyclicOrbitTag (cyc3 i x) (cyc3 i (x + 1)) with
      | none => rw [ht] at h; cases h
      | some o => rw [ht] at h; exact cyclicOrbitGraph_adj.2 ⟨o, ht, h⟩
    · intro i j hij x y heq; refine (show ∀ (i j : Fin 3), i ≠ j → ∀ (x y : ZMod 5),
          ¬ ((cyc3 i x = cyc3 j y ∧ cyc3 i (x + 1) = cyc3 j (y + 1)) ∨
             (cyc3 i x = cyc3 j (y + 1) ∧ cyc3 i (x + 1) = cyc3 j y)) by decide)
        i j hij x y (Sym2.eq_iff.1 heq)
    · rintro (f | u) (f' | v) hadj
      all_goals rcases cyclicOrbitGraph_adj.1 hadj with ⟨o, ho, hpo⟩
      · simp at ho
      · rcases v with ⟨_, _⟩; simp only [cyclicOrbitTag_inl_inr, Option.some.injEq] at ho
        subst ho; simp [inRem] at hpo
      · rcases u with ⟨_, _⟩; simp only [cyclicOrbitTag_inr_inl, Option.some.injEq] at ho
        subst ho; simp [inRem] at hpo
      · have hdec : ∀ (u v : Fin 2 × ZMod 5),
            (match cyclicOrbitTag (.inr u : Fin 5 ⊕ Fin 2 × ZMod 5) (.inr v) with
              | some o => inRem o | none => false) = true →
            ∃ (i : Fin 3) (x : ZMod 5), (.inr u = cyc3 i x ∧ .inr v = cyc3 i (x + 1)) ∨
              (.inr u = cyc3 i (x + 1) ∧ .inr v = cyc3 i x) := by decide
        obtain ⟨i, x, hx⟩ := hdec u v (by rw [ho]; exact hpo); exact ⟨i, x, Sym2.eq_iff.2 hx⟩
  have hAll := cyclicOrbitGraph_sup_decomp (by
    rintro o ⟨h1, h2⟩; rcases h2 with rfl | h2
    · simp [inSt] at h1
    · simp [inSt, h2] at h1)
    hSt (cyclicOrbitGraph_sup_decomp (by rintro o ⟨rfl, h2⟩; simp [inRem] at h2) hFix hRem)
  obtain ⟨iso⟩ := cyclicOrbitGraph_split_iso_hole (F := 5) (K := 2) (m := 5) (s := 0) (by omega)
  have heq : cyclicOrbitGraph (H := Fin 5) 2 5
      (fun o ↦ inSt o = true ∨ o = .diag 1 1 ∨ inRem o = true) =
      cyclicOrbitGraph 2 5 (splitOrbitPred 5 2 5 0) := by
    ext u v; simp only [cyclicOrbitGraph_adj]
    refine exists_congr fun o ↦ and_congr_right fun _ ↦ ?_
    cases o <;> simp [inSt, inRem, splitOrbitPred] <;> tauto
  rw [heq] at hAll; exact hAll.congr iso Iso.refl

/-- Explicit `C_5`-decomposition of `K_{21} \ K_{11}` (`31` copies of `C_5`). -/
theorem hole_decomp_21_11 :
    (completeGraphHole (Fin 11) (Fin 10)).HasHDecomposition (cycleGraph 5) :=
  let r (k : Fin 4) (x : ZMod 5) : Fin 1 ⊕ Fin 4 × ZMod 5 := .inr (k, x)
  let l (f : Fin 1) : Fin 1 ⊕ Fin 4 × ZMod 5 := .inl f
  hole_decomp_starters_fixed (F := 1) (K := 4) (m := 5) (s := 2) (S := 6) ⟨2, rfl⟩ (by omega)
    (by omega) (fun k ↦ decide (k.val = 3)) (fun k h ↦ by simp at h; omega)
    ![ ![l 0, r 2 0, r 3 0, r 2 4, r 3 1], ![r 2 0, r 2 1, r 0 1, r 3 1, r 1 0],
       ![r 2 0, r 2 2, r 0 1, r 3 2, r 1 4], ![r 3 0, r 3 2, r 0 0, r 2 2, r 1 0],
       ![r 2 0, r 3 3, r 0 0, r 2 4, r 1 1], ![r 2 0, r 3 4, r 1 2, r 3 1, r 0 2] ] (by decide)

/-- Explicit `C_5`-decomposition of `K_{31} \ K_{11}` (`82` copies of `C_5`). -/
theorem hole_decomp_31_11 :
    (completeGraphHole (Fin 11) (Fin 20)).HasHDecomposition (cycleGraph 5) :=
  let r (k : Fin 6) (x : ZMod 5) : Fin 1 ⊕ Fin 6 × ZMod 5 := .inr (k, x)
  let l (f : Fin 1) : Fin 1 ⊕ Fin 6 × ZMod 5 := .inl f
  hole_decomp_starters_fixed (F := 1) (K := 6) (m := 5) (s := 2) (S := 16) ⟨2, rfl⟩ (by omega)
    (by omega) (fun k ↦ decide (4 ≤ k.val)) (fun k h ↦ by simp at h; omega)
    ![ ![l 0, r 2 0, r 3 0, r 2 4, r 3 1], ![l 0, r 4 0, r 2 0, r 2 1, r 5 1],
       ![r 4 0, r 2 4, r 5 0, r 2 3, r 0 0], ![r 5 0, r 2 2, r 4 4, r 2 1, r 1 0],
       ![r 2 0, r 2 2, r 0 0, r 4 1, r 1 0], ![r 3 0, r 3 1, r 0 0, r 4 2, r 1 0],
       ![r 3 0, r 3 2, r 0 0, r 4 3, r 1 3], ![r 4 0, r 4 2, r 0 3, r 5 0, r 1 1],
       ![r 5 0, r 5 2, r 0 1, r 3 0, r 1 2], ![r 2 0, r 3 3, r 0 0, r 5 0, r 1 3],
       ![r 3 0, r 2 1, r 0 2, r 5 0, r 1 4], ![r 4 0, r 2 1, r 0 1, r 3 1, r 1 2],
       ![r 2 0, r 5 4, r 0 0, r 2 1, r 1 2], ![r 3 0, r 4 3, r 3 3, r 4 2, r 5 1],
       ![r 4 0, r 5 3, r 4 1, r 5 2, r 3 3], ![r 5 0, r 3 2, r 5 4, r 3 4, r 4 0] ] (by decide)

/-- Explicit `C_7`-decomposition of `K_{43} \ K_{15}` (`114` copies of `C_7`). -/
theorem hole_decomp_43_15 :
    (completeGraphHole (Fin 15) (Fin 28)).HasHDecomposition (cycleGraph 7) :=
  let r (k : Fin 4) (x : ZMod 7) : Fin 15 ⊕ Fin 4 × ZMod 7 := .inr (k, x)
  let l (f : Fin 15) : Fin 15 ⊕ Fin 4 × ZMod 7 := .inl f
  hole_decomp_starters_fixed (F := 15) (K := 4) (m := 7) (s := 0) (S := 16) ⟨3, rfl⟩ (by omega)
    (by omega) (fun k ↦ decide (2 ≤ k.val)) (fun _ _ ↦ Nat.zero_le _)
    ![ ![r 0 0, l 0, r 1 0, l 4, r 2 0, l 8, r 3 0], ![r 0 0, l 1, r 1 0, l 5, r 2 0, l 9, r 3 1],
       ![r 0 0, l 2, r 1 0, l 6, r 2 0, l 10, r 3 2], ![r 0 0, l 3, r 1 0, l 7, r 2 0, l 11, r 3 3],
       ![r 0 0, l 8, r 1 2, r 0 2, r 3 6, l 4, r 0 1], ![r 0 0, l 9, r 1 4, r 0 3, r 3 1, l 5,
         r 0 2],
       ![r 0 0, l 10, r 1 0, r 1 3, r 0 1, r 3 0, l 6], ![r 0 0, l 7, r 3 0, r 3 2, l 0, r 2 2,
         r 2 0],
       ![r 3 0, l 1, r 2 1, r 0 0, r 0 3, r 2 5, l 2], ![r 3 0, l 3, r 2 3, r 0 0, r 2 4, r 2 0,
         l 12],
       ![r 3 0, r 3 3, l 13, r 2 5, r 0 0, r 2 6, l 14], ![r 0 1, l 11, r 1 3, r 0 0, r 1 4, r 1 5,
         l 12],
       ![r 0 1, l 13, r 1 5, r 0 0, r 1 6, r 1 1, l 14], ![r 1 0, r 2 1, r 1 3, r 2 3, r 3 2, r 2 6,
         r 3 0],
       ![r 2 0, r 3 4, r 2 2, r 3 0, r 1 2, r 3 5, r 1 3], ![r 3 0, r 1 3, r 3 2, r 1 1, r 2 3,
         r 1 4, r 2 0] ]
    (by decide)

/-! ### Complete Odd Hole Decomposition Theorem -/

private lemma completeGraphHole_add {H B₁ B₂ W : Type*} {G : SimpleGraph W}
    (h₁ : (completeGraphHole H B₁).HasHDecomposition G)
    (h₂ : (completeGraphHole (H ⊕ B₁) B₂).HasHDecomposition G) :
    (completeGraphHole H (B₁ ⊕ B₂)).HasHDecomposition G := by
  let e : (H ⊕ B₁) ⊕ B₂ ≃ H ⊕ (B₁ ⊕ B₂) := Equiv.sumAssoc H B₁ B₂
  have h1 : Disjoint ((completeGraphHole H B₁).map Function.Embedding.inl)
      (completeGraphHole (H ⊕ B₁) B₂) := by
    rw [disjoint_iff_inf_le]; rintro u v ⟨hu, h2⟩
    rw [map_adj] at hu; rcases hu with ⟨u₁, v₁, _, rfl, rfl⟩
    exact not_completeGraphHole_adj_inl u₁ v₁ h2
  have h2 : (completeGraphHole H B₁).map Function.Embedding.inl ⊔
      completeGraphHole (H ⊕ B₁) B₂ = (completeGraphHole H (B₁ ⊕ B₂)).comap e := by
    ext u v; simp only [sup_adj, map_adj, comap_adj, completeGraphHole_adj,
      Function.Embedding.inl_apply]
    rcases u with (hu | hb₁) | hb₂ <;> rcases v with (hv | hb₁') | hb₂'
    · simp [e]
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ⟨.inl hu, .inr hb₁', trivial, rfl, rfl⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr trivial⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl ⟨.inr hb₁, .inl hv, trivial, rfl, rfl⟩⟩
    · simp [e]
    · exact ⟨fun _ ↦ by simp [e], fun _ ↦ Or.inr trivial⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr trivial⟩
    · exact ⟨fun _ ↦ by simp [e], fun _ ↦ Or.inr trivial⟩
    · simp [e]
  have h3 := hasHDecomposition_sup_of_disjoint h1 (hasHDecomposition_map_embedding _ h₁) h₂
  rw [h2] at h3; exact h3.congr ⟨e, by intro _ _; rfl⟩ Iso.refl

/-- **Complete Odd Hole Decomposition Theorem**: for every odd integer `m ≥ 5`, every odd integer
`x` satisfying `m ≤ x < 3 * m` and `m ∣ x * (x - 1) / 2`, and every integer `k ≥ 1`, the hole
graph `K_{x + 2km} \ K_x` admits a `C_m`-decomposition. -/
theorem odd_hole_decomp {m x k : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m)
    (hx_odd : Odd x) (hmx : m ≤ x) (hx3m : x < 3 * m)
    (hdvd : m ∣ x * (x - 1) / 2) (hk : 1 ≤ k) :
    (completeGraphHole (Fin x) (Fin (2 * k * m))).HasHDecomposition (cycleGraph m) := by
  have hx1 : x % 2 = 1 := by rcases hx_odd with ⟨r, rfl⟩; omega
  have hmod := Nat.mod_eq_zero_of_dvd hdvd
  have hdec5 : ∀ n : Fin 15, 5 ≤ n.val → n.val % 2 = 1 → (n.val * (n.val - 1) / 2) % 5 = 0 →
      n.val = 5 ∨ n.val = 11 := by decide
  have hdec7 : ∀ n : Fin 21, 7 < n.val → n.val % 2 = 1 → (n.val * (n.val - 1) / 2) % 7 = 0 →
      n.val = 15 := by decide
  apply odd_hole_decomp_of_one_two hm_odd hm5 hk
  · by_cases hm5' : m = 5
    · subst hm5'
      rcases hdec5 ⟨x, hx3m⟩ hmx hx1 hmod with rfl | rfl
      · exact hole_decomp_15_5
      · exact hole_decomp_21_11
    · exact twoBlock_hole_decomp_small_y hm_odd
        (by rcases hm_odd with ⟨q, rfl⟩; omega) hx_odd hmx hx3m
  · by_cases hxm : x = m
    · subst hxm; exact completeGraph_5m_sdiff_m_decomp hm_odd hm5 (by simp) (by simp)
    · by_cases hm5' : m = 5
      · subst hm5'; have hx11 : x = 11 := (hdec5 ⟨x, hx3m⟩ hmx hx1 hmod).resolve_left hxm
        subst hx11; exact hole_decomp_31_11
      · by_cases hm7' : m = 7
        · subst hm7'; have hx15 : x = 15 := hdec7 ⟨x, hx3m⟩ (by dsimp; omega) hx1 hmod
          subst hx15; exact hole_decomp_43_15
        · have hm9 : 9 ≤ m := by rcases hm_odd with ⟨q, rfl⟩; omega
          have h1 := twoBlock_hole_decomp_small_y hm_odd (by omega) hx_odd hmx hx3m
          have hy_odd : Odd (x + 2 * m) := by rcases hx_odd with ⟨r, rfl⟩; exact ⟨r + m, by omega⟩
          have h2' := twoBlock_hole_decomp_mid_y hm_odd hm9 hy_odd (by omega) (by omega)
            (Or.inr ⟨by omega, by simpa [Nat.add_sub_cancel] using hdvd⟩)
          have hcardH : Fintype.card (Fin (x + 2 * m)) = Fintype.card (Fin x ⊕ Fin (2 * m)) := by
            simp
          have h2 := h2'.congr (completeGraphHoleCongr (Fintype.equivOfCardEq hcardH)
            (Equiv.refl _)) Iso.refl
          have hcardB : Fintype.card (Fin (2 * m) ⊕ Fin (2 * m)) = Fintype.card (Fin (4 * m)) := by
            simp; omega
          exact (completeGraphHole_add h1 h2).congr (completeGraphHoleCongr (Equiv.refl _)
            (Fintype.equivOfCardEq hcardB)) Iso.refl

end PaperLib.SimpleGraph
