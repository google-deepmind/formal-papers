module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Dist
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Connected-Graph Peeling Decay for Square-Summable Correlations

This module proves the connected-graph peeling decay bound for square-summable correlation
functions: if `p ≥ 3`, `E` is a finite multiset of edges on `Fin p` whose underlying simple graph
is connected and in which every vertex has edge-degree at least `2`, and `ρ : ℕ → ℝ` is
nonnegative and square-summable, then
`N ^ (-(p : ℝ) / 2) * ∑ m : Fin p → Fin N, ∏ e ∈ E, ρ (Nat.dist (m e.1).1 (m e.2).1) → 0`.

## Main declarations

* `PaperLib.ProbabilityTheory.tendsto_inv_rpow_sum_prod_corr_zero`: connected-graph peeling decay
  bound for `ℓ²` correlation functions when `3 ≤ p` and every vertex has edge-degree `≥ 2`.

## References

* P. Breuer and P. Major, "Central limit theorems for non-linear functionals of Gaussian fields",
  *Journal of Multivariate Analysis* 13(3) (1983), 425–441.
  DOI: `10.1016/0047-259x(83)90019-2`.
* M. A. Arcones, "Limit theorems for nonlinear functionals of a stationary Gaussian sequence of
  vectors", *The Annals of Probability* 22(4) (1994), 2242–2274.
  DOI: `10.1214/aop/1176988503`.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics 192, Cambridge University Press, 2012.
  DOI: `10.1017/cbo9781139084659`.
-/

public section

open Filter Finset Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Connected-Graph Peeling Decay for `ℓ²` Correlations -/

private lemma sum_fin_natDist_le_two_mul_sum_range (N : ℕ) (y : Fin N) {g : ℕ → ℝ}
    (hg : ∀ k, 0 ≤ g k) :
    ∑ x : Fin N, g (Nat.dist x.val y.val) ≤ 2 * ∑ k ∈ Finset.range N, g k := by
  have hsplit : ∑ x : Fin N, g (Nat.dist x.val y.val) =
      (∑ x ∈ Finset.univ.filter fun x : Fin N ↦ x.val ≤ y.val, g (Nat.dist x.val y.val)) +
      (∑ x ∈ Finset.univ.filter fun x : Fin N ↦ ¬ (x.val ≤ y.val), g (Nat.dist x.val y.val)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N ↦ x.val ≤ y.val) _).symm
  have hleft : (∑ x ∈ Finset.univ.filter fun x : Fin N ↦ x.val ≤ y.val, g (Nat.dist x.val y.val)) ≤
      ∑ k ∈ Finset.range N, g k := by
    rw [← Finset.sum_image (f := g) (g := fun x : Fin N ↦ Nat.dist x.val y.val)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hg k)
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      rw [Nat.dist_eq_sub_of_le (Finset.mem_filter.mp hx).2]
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      rw [Nat.dist_eq_sub_of_le h1, Nat.dist_eq_sub_of_le h2] at heq
      exact Fin.ext (by omega)
  have hright : (∑ x ∈ Finset.univ.filter fun x : Fin N ↦ ¬ (x.val ≤
    y.val), g (Nat.dist x.val y.val)) ≤
      ∑ k ∈ Finset.range N, g k := by
    rw [← Finset.sum_image (f := g) (g := fun x : Fin N ↦ Nat.dist x.val y.val)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hg k)
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have hgt : y.val ≤ x.val := le_of_not_ge (Finset.mem_filter.mp hx).2
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hgt]
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      have h1 : y.val ≤ x₁.val := le_of_not_ge (Finset.mem_filter.mp hx₁).2
      have h2 : y.val ≤ x₂.val := le_of_not_ge (Finset.mem_filter.mp hx₂).2
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h1, Nat.dist_comm, Nat.dist_eq_sub_of_le h2] at heq
      exact Fin.ext (by omega)
  linarith

private lemma exists_peeling_order {p : ℕ} (hp : 1 ≤ p) (G : SimpleGraph (Fin p))
    (hconn : G.Connected) :
    ∃ e : Fin p ≃ Fin p,
      ∀ j : Fin p, j.val + 1 < p → ∃ k : Fin p, j.val < k.val ∧ G.Adj (e j) (e k) := by
  classical
  have hbuild : ∀ k : ℕ, 1 ≤ k → k ≤ p →
      ∃ w : Fin k ↪ Fin p,
        ∀ j : Fin k, 0 < j.val → ∃ i : Fin k, i.val < j.val ∧ G.Adj (w i) (w j) := by
    intro k hk1 hkp
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · refine ⟨⟨fun _ ↦ ⟨0, hp⟩, fun a b _ ↦ Fin.ext (by omega)⟩, fun j hj ↦ ?_⟩
        omega
      · obtain ⟨w, hw⟩ := ih (by omega) (by omega)
        let V : Finset (Fin p) := Finset.univ.image w
        have hVcard : V.card = m := by
          rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]
        have hVss : V ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦ by
          have := congrArg Finset.card h
          rw [hVcard, Finset.card_univ, Fintype.card_fin] at this
          omega
        obtain ⟨z, hz_notV⟩ : ∃ z : Fin p, z ∉ V := by
          by_contra hall; push Not at hall
          exact hVss.ne (Finset.eq_univ_iff_forall.mpr hall)
        have hex_edge : ∃ i₀ : Fin m, ∃ y : Fin p, y ∉ V ∧ G.Adj (w i₀) y := by
          have hwalk_exit : ∀ {a b : Fin p}, a ∈ V → b ∉ V → ∀ q : G.Walk a b,
              ∃ x ∈ V, ∃ y ∉ V, G.Adj x y := by
            intro a b ha hb q
            induction q with
            | nil => exact absurd ha hb
            | @cons u v c huv q' ihq =>
              by_cases hv : v ∈ V
              · exact ihq hv hb
              · exact ⟨u, ha, v, hv, huv⟩
          obtain ⟨q⟩ := hconn (w ⟨0, by omega⟩) z
          obtain ⟨x, hxV, y, hyV, hxy⟩ := hwalk_exit
            (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩) hz_notV q
          obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hxV
          exact ⟨i₀, y, hyV, hxy⟩
        obtain ⟨i₀, y, hyV, hadj⟩ := hex_edge
        let w' : Fin (m + 1) → Fin p := fun j ↦
          if hj : j.val < m then w ⟨j.val, hj⟩ else y
        have hw'_inj : Function.Injective w' := by
          intro j₁ j₂ heq
          by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
          · simp only [w', dite_eq_left h1, dite_eq_left h2] at heq
            exact Fin.ext (by simpa using congrArg Fin.val (w.injective heq))
          · simp only [w', dite_eq_left h1, dite_eq_right h2] at heq
            exact absurd (heq ▸ Finset.mem_image.mpr ⟨⟨j₁.val, h1⟩, Finset.mem_univ _, rfl⟩) hyV
          · simp only [w', dite_eq_right h1, dite_eq_left h2] at heq
            exact absurd (heq.symm ▸ Finset.mem_image.mpr ⟨⟨j₂.val, h2⟩, Finset.mem_univ _,
              rfl⟩) hyV
          · exact Fin.ext (by omega)
        refine ⟨⟨w', hw'_inj⟩, fun j hj ↦ ?_⟩
        by_cases hjm : j.val < m
        · obtain ⟨i, hij, hwi⟩ := hw ⟨j.val, hjm⟩ hj
          refine ⟨⟨i.val, by omega⟩, hij, ?_⟩
          simpa [w', dite_eq_left i.isLt, dite_eq_left hjm] using hwi
        · refine ⟨⟨i₀.val, by omega⟩, ?_, ?_⟩
          · have hi₀ := i₀.isLt; dsimp; omega
          · simpa [w', dite_eq_left i₀.isLt, dite_eq_right hjm] using hadj
  obtain ⟨w, hw⟩ := hbuild p hp le_rfl
  have hbij : Function.Bijective w := (Fintype.bijective_iff_injective_and_card w).mpr
    ⟨w.injective, rfl⟩
  let e₀ : Fin p ≃ Fin p := Equiv.ofBijective w hbij
  let rev : Fin p ≃ Fin p := Fin.revPerm
  refine ⟨rev.trans e₀, fun j hj ↦ ?_⟩
  have hrev_pos : 0 < (rev j).val := by simp [rev, Fin.val_rev]; omega
  obtain ⟨i, hi_lt, hadj⟩ := hw (rev j) hrev_pos
  refine ⟨rev i, ?_, ?_⟩
  · have hi_lt' : i.val < (rev j).val := hi_lt
    simp only [rev, Fin.revPerm_apply, Fin.val_rev] at hi_lt' ⊢
    omega
  · simpa [e₀, Equiv.trans_apply, rev, Fin.rev_rev] using hadj.symm

private lemma tendsto_sum_range_div_sqrt_zero {ρ : ℕ → ℝ} (hρ_nonneg : ∀ k, 0 ≤ ρ k)
    (hρ_sq : Summable fun k : ℕ ↦ (ρ k) ^ 2) :
    Tendsto (fun N : ℕ ↦ (2 * ∑ k ∈ Finset.range N, ρ k) / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_zero : Tendsto (fun K : ℕ ↦ ∑' k : ℕ, (ρ (k + K)) ^ 2) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun k ↦ (ρ k) ^ 2)
  have htail_lt : ∀ᶠ K in atTop, ∑' k : ℕ, (ρ (k + K)) ^ 2 < (ε / 4) ^ 2 :=
    (htail_zero.eventually (gt_mem_nhds (sq_pos_of_pos (by positivity)))).mono fun _ h ↦ h
  obtain ⟨K, hK⟩ := htail_lt.exists
  let C : ℝ := 2 * ∑ k ∈ Finset.range K, ρ k
  have hC_zero : Tendsto (fun N : ℕ ↦ C / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsqrt
  have hC_lt : ∀ᶠ (N : ℕ) in atTop, C / Real.sqrt (N : ℝ) < ε / 2 :=
    (hC_zero.eventually (gt_mem_nhds (by positivity))).mono fun _ h ↦ h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC_lt
  refine ⟨max (max N₀ K) 1, fun N hN ↦ ?_⟩
  have hNK : K ≤ N := (le_max_right N₀ K).trans ((le_max_left _ 1).trans hN)
  have hNN₀ : N₀ ≤ N := (le_max_left N₀ K).trans ((le_max_left _ 1).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun k _ ↦ hρ_nonneg k)) (Real.sqrt_nonneg _))]
  have hsplit : ∑ k ∈ Finset.range N, ρ k =
      (∑ k ∈ Finset.range K, ρ k) + ∑ k ∈ Finset.Ico K N, ρ k :=
    (Finset.sum_range_add_sum_Ico ρ hNK).symm
  have htail_cs : ∑ k ∈ Finset.Ico K N, ρ k ≤ Real.sqrt (N : ℝ) * (ε / 4) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ico K N) (fun _ ↦ (1 : ℝ)) ρ
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hcs
    have hcard_le : ((N - K : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N K)
    have hsq_le : ∑ k ∈ Finset.Ico K N, (ρ k) ^ 2 ≤ ∑' k : ℕ, (ρ (k + K)) ^ 2 := by
      have hshift : ∑ k ∈ Finset.Ico K N, (ρ k) ^ 2 =
          ∑ k ∈ Finset.range (N - K), (ρ (k + K)) ^ 2 := by
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
      rw [hshift]
      exact ((summable_nat_add_iff K).mpr hρ_sq).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have hsqrt_tail : Real.sqrt (∑ k ∈ Finset.Ico K N, (ρ k) ^ 2) ≤ ε / 4 := by
      calc Real.sqrt (∑ k ∈ Finset.Ico K N, (ρ k) ^ 2)
          ≤ Real.sqrt (∑' k : ℕ, (ρ (k + K)) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ ≤ Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_le_sqrt hK.le
        _ = ε / 4 := Real.sqrt_sq (by positivity)
    calc ∑ k ∈ Finset.Ico K N, ρ k
        ≤ Real.sqrt ((N - K : ℕ) : ℝ) * Real.sqrt (∑ k ∈ Finset.Ico K N, (ρ k) ^ 2) := hcs
      _ ≤ Real.sqrt (N : ℝ) * (ε / 4) :=
          mul_le_mul (Real.sqrt_le_sqrt hcard_le) hsqrt_tail (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
  rw [hsplit, mul_add, add_div]
  have h1 : C / Real.sqrt (N : ℝ) < ε / 2 := hN₀ N hNN₀
  have h2 : (2 * ∑ k ∈ Finset.Ico K N, ρ k) / Real.sqrt (N : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hsqrt_pos]
    nlinarith
  linarith

/-- **Connected-graph peeling decay for `ℓ²` correlations**: if `p ≥ 3`, `E` is a finite multiset
of edges without self-loops on `Fin p` whose underlying simple graph is connected and in which
every vertex is incident to at least `2` distinct edges, and `ρ : ℕ → [0, 1]` is square-summable,
then `N ^ (-p/2) * ∑_{n : Fin p → Fin N} ∏_{e ∈ E} ρ(|n(u_e) - n(v_e)|) → 0`. -/
theorem tendsto_inv_rpow_sum_prod_corr_zero
    {p : ℕ} (hp : 3 ≤ p) {ι : Type*} [Fintype ι]
    (u v : ι → Fin p) (hnoLoop : ∀ e : ι, u e ≠ v e)
    (hconn : ({ Adj := fun a b : Fin p ↦ a ≠ b ∧ ∃ e : ι, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)
                symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ he.symm⟩⟩
                loopless := ⟨fun _ h ↦ h.1 rfl⟩ } : SimpleGraph (Fin p)).Connected)
    (hdeg : ∀ x : Fin p, 2 ≤ (Finset.univ.filter fun e : ι ↦ u e = x ∨ v e = x).card)
    {ρ : ℕ → ℝ} (hρ_nonneg : ∀ k, 0 ≤ ρ k) (hρ_le_one : ∀ k, ρ k ≤ 1)
    (hρ_sq : Summable fun k : ℕ ↦ (ρ k) ^ 2) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ (-(p : ℝ) / 2)) *
      ∑ n : Fin p → Fin N, ∏ e : ι, ρ (Nat.dist (n (u e)).val (n (v e)).val))
      atTop (𝓝 0) := by
  classical
  let G : SimpleGraph (Fin p) :=
    { Adj := fun a b ↦ a ≠ b ∧ ∃ e : ι, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ he.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  obtain ⟨perm, hperm⟩ := exists_peeling_order (by omega) G hconn
  have hdeg0 := hdeg (perm ⟨0, by omega⟩)
  obtain ⟨e₁, he₁, e₂, he₂, he₁₂⟩ :=
    Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hdeg0)
  have hinc₁ : u e₁ = perm ⟨0, by omega⟩ ∨ v e₁ = perm ⟨0, by omega⟩ :=
    (Finset.mem_filter.mp he₁).2
  have hinc₂ : u e₂ = perm ⟨0, by omega⟩ ∨ v e₂ = perm ⟨0, by omega⟩ :=
    (Finset.mem_filter.mp he₂).2
  let other (e : ι) (x : Fin p) : Fin p := if u e = x then v e else u e
  have hother_ne : ∀ e x, (u e = x ∨ v e = x) → other e x ≠ x := fun e x hinc ↦ by
    dsimp only [other]
    by_cases hu : u e = x
    · rw [ite_eq_left hu]; exact (hu ▸ hnoLoop e).symm
    · rw [ite_eq_right hu]; exact hu
  have hother_dist : ∀ (N : ℕ) (n : Fin p → Fin N) (e : ι) (x : Fin p),
      (u e = x ∨ v e = x) →
      Nat.dist (n (u e)).val (n (v e)).val = Nat.dist (n x).val (n (other e x)).val :=
        fun N n e x hinc ↦ by
    dsimp only [other]
    rcases hinc with hu | hv
    · rw [ite_eq_left hu, hu]
    · by_cases hu : u e = x
      · rw [ite_eq_left hu, hu]
      · rw [ite_eq_right hu, hv, Nat.dist_comm]
  let k₁ : Fin p := perm.symm (other e₁ (perm ⟨0, by omega⟩))
  let k₂ : Fin p := perm.symm (other e₂ (perm ⟨0, by omega⟩))
  have hk₁_pos : 1 ≤ k₁.val := by
    by_contra h0
    have hk0 : k₁ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have : other e₁ (perm ⟨0, by omega⟩) = perm ⟨0, by omega⟩ := by
      simpa [k₁] using congrArg perm hk0
    exact hother_ne e₁ _ hinc₁ this
  have hk₂_pos : 1 ≤ k₂.val := by
    by_contra h0
    have hk0 : k₂ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have : other e₂ (perm ⟨0, by omega⟩) = perm ⟨0, by omega⟩ := by
      simpa [k₂] using congrArg perm hk0
    exact hother_ne e₂ _ hinc₂ this
  let Mid := { j : Fin p // 1 ≤ j.val ∧ j.val + 1 < p }
  have hex_mid : ∀ j : Mid, ∃ k : Fin p, ∃ e : ι,
      j.val.val < k.val ∧ ((u e = perm j.val ∧ v e = perm k) ∨ (u e = perm k ∧
        v e = perm j.val)) := by
    intro j
    obtain ⟨k, hjk, _, e, he⟩ := hperm j.val j.property.2
    exact ⟨k, e, hjk, he⟩
  let next : Mid → Fin p := fun j ↦ (hex_mid j).choose
  let fe : Mid → ι := fun j ↦ (hex_mid j).choose_spec.choose
  have hfe_spec : ∀ j : Mid, j.val.val < (next j).val ∧
      ((u (fe j) = perm j.val ∧ v (fe j) = perm (next j)) ∨
        (u (fe j) = perm (next j) ∧ v (fe j) = perm j.val)) :=
    fun j ↦ (hex_mid j).choose_spec.choose_spec
  have hmin_idx_fe : ∀ j : Mid,
      min (perm.symm (u (fe j))).val (perm.symm (v (fe j))).val = j.val.val := fun j ↦ by
    rcases (hfe_spec j).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, min_eq_left (hfe_spec j).1.le]
    · rw [hu, hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, min_eq_right (hfe_spec j).1.le]
  have hmin_idx_e₁ : min (perm.symm (u e₁)).val (perm.symm (v e₁)).val = 0 := by
    rcases hinc₁ with hu | hv
    · rw [hu, Equiv.symm_apply_apply]; simp
    · rw [hv, Equiv.symm_apply_apply]; simp
  have hmin_idx_e₂ : min (perm.symm (u e₂)).val (perm.symm (v e₂)).val = 0 := by
    rcases hinc₂ with hu | hv
    · rw [hu, Equiv.symm_apply_apply]; simp
    · rw [hv, Equiv.symm_apply_apply]; simp
  have hfe_inj : Function.Injective fe := fun j₁ j₂ h ↦ by
    have h1 := hmin_idx_fe j₁
    have h2 := hmin_idx_fe j₂
    rw [h] at h1
    exact Subtype.ext (Fin.ext (h1.symm.trans h2))
  have hfe_ne_e₁ : ∀ j : Mid, fe j ≠ e₁ := fun j h ↦ by
    have h1 := hmin_idx_fe j; rw [h, hmin_idx_e₁] at h1; have := j.property.1; omega
  have hfe_ne_e₂ : ∀ j : Mid, fe j ≠ e₂ := fun j h ↦ by
    have h2 := hmin_idx_fe j; rw [h, hmin_idx_e₂] at h2; have := j.property.1; omega
  let E₀ : Finset ι := insert e₁ (insert e₂ (Finset.univ.image fe))
  have hprod_le_selected : ∀ (N : ℕ) (n : Fin p → Fin N),
      (∏ e : ι, ρ (Nat.dist (n (u e)).val (n (v e)).val)) ≤
        ρ (Nat.dist (n (perm ⟨0, by omega⟩)).val (n (perm k₁)).val) *
        ρ (Nat.dist (n (perm ⟨0, by omega⟩)).val (n (perm k₂)).val) *
        ∏ j : Mid, ρ (Nat.dist (n (perm j.val)).val (n (perm (next j))).val) := by
    intro N n
    have hsub : ∏ e : ι, ρ (Nat.dist (n (u e)).val (n (v e)).val) ≤
        ∏ e ∈ E₀, ρ (Nat.dist (n (u e)).val (n (v e)).val) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ E₀)]
      have hrest : ∀ s : Finset ι, ∏ e ∈ s, ρ (Nat.dist (n (u e)).val (n (v e)).val) ≤ 1 :=
        fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ hρ_nonneg _)
            (hρ_le_one _)).trans ih
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun e _ ↦ hρ_nonneg _) (hrest _)
    refine hsub.trans_eq ?_
    have he₁_not : e₁ ∉ insert e₂ (Finset.univ.image fe) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨he₁₂, fun j h ↦ hfe_ne_e₁ j h⟩
    have he₂_not : e₂ ∉ Finset.univ.image fe := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j h ↦ hfe_ne_e₂ j h
    dsimp only [E₀]
    rw [Finset.prod_insert he₁_not, Finset.prod_insert he₂_not,
      Finset.prod_image (fun _ _ _ _ h ↦ hfe_inj h), ← mul_assoc]
    congr 1
    · congr 1
      · rw [hother_dist N n e₁ _ hinc₁]; simp [k₁]
      · rw [hother_dist N n e₂ _ hinc₂]; simp [k₂]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rcases (hfe_spec j).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
      · rw [hu, hv, Nat.dist_comm]
  let S : ℕ → ℝ := fun N ↦ 2 * ∑ k ∈ Finset.range N, ρ k
  let C₂ : ℝ := 2 * ∑' k : ℕ, (ρ k) ^ 2
  have hC₂_nonneg : 0 ≤ C₂ := mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hS_nonneg : ∀ N, 0 ≤ S N := fun N ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ hρ_nonneg k)
  have hpeel_bound : ∀ N : ℕ, 1 ≤ N →
      (∑ n : Fin p → Fin N, ∏ e : ι, ρ (Nat.dist (n (u e)).val (n (v e)).val)) ≤
        C₂ * (S N) ^ (p - 2) * (N : ℝ) := by
    intro N hN
    have hreidx :
        (∑ n : Fin p → Fin N,
          ρ (Nat.dist (n (perm ⟨0, by omega⟩)).val (n (perm k₁)).val) *
          ρ (Nat.dist (n (perm ⟨0, by omega⟩)).val (n (perm k₂)).val) *
          ∏ j : Mid, ρ (Nat.dist (n (perm j.val)).val (n (perm (next j))).val)) =
        ∑ m : Fin p → Fin N,
          ρ (Nat.dist (m ⟨0, by omega⟩).val (m k₁).val) *
          ρ (Nat.dist (m ⟨0, by omega⟩).val (m k₂).val) *
          ∏ j : Mid, ρ (Nat.dist (m j.val).val (m (next j)).val) :=
      Equiv.sum_comp (Equiv.arrowCongr perm.symm (Equiv.refl (Fin N)))
        (fun m : Fin p → Fin N ↦
          ρ (Nat.dist (m ⟨0, by omega⟩).val (m k₁).val) *
          ρ (Nat.dist (m ⟨0, by omega⟩).val (m k₂).val) *
          ∏ j : Mid, ρ (Nat.dist (m j.val).val (m (next j)).val))
    refine (Finset.sum_le_sum fun n _ ↦ hprod_le_selected N n).trans ?_
    rw [hreidx]
    let Tail (s : ℕ) := { i : Fin p // s ≤ i.val } → Fin N
    let MidGe (s : ℕ) := { j : Mid // s ≤ j.val.val }
    let tailSum (s : ℕ) : ℝ :=
      ∑ t : Tail s, ∏ j : MidGe s,
        ρ (Nat.dist (t ⟨j.val.val, j.property⟩).val (t ⟨next j.val,
          le_trans j.property (hfe_spec j.val).1.le⟩).val)
    -- Step 0: Peel vertex `0` via Cauchy–Schwarz.
    have hstep0 :
        (∑ m : Fin p → Fin N,
          ρ (Nat.dist (m ⟨0, by omega⟩).val (m k₁).val) *
          ρ (Nat.dist (m ⟨0, by omega⟩).val (m k₂).val) *
          ∏ j : Mid, ρ (Nat.dist (m j.val).val (m (next j)).val)) ≤ C₂ * tailSum 1 := by
      let e0 : (Fin p → Fin N) ≃ (Tail 1 × Fin N) :=
        { toFun := fun m ↦ (fun i ↦ m i.val, m ⟨0, by omega⟩)
          invFun := fun ⟨t, x⟩ i ↦ if hi : 1 ≤ i.val then t ⟨i, hi⟩ else x
          left_inv := fun m ↦ by
            funext i
            by_cases hi : 1 ≤ i.val
            · simp [hi]
            · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              simp [hi0]
          right_inv := fun ⟨t, x⟩ ↦ Prod.ext (funext fun ⟨i, hi⟩ ↦ by simp [hi]) (by simp) }
      rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
      dsimp only [tailSum]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hmid_eq : ∀ x : Fin N,
          (∏ j : Mid, ρ (Nat.dist (e0.symm (t, x) j.val).val (e0.symm (t, x) (next j)).val)) =
          ∏ j : MidGe 1,
            ρ (Nat.dist (t ⟨j.val.val, j.property⟩).val (t ⟨next j.val,
              le_trans j.property (hfe_spec j.val).1.le⟩).val) := by
        intro x
        refine Finset.prod_bij' (fun j _ ↦ ⟨j, j.property.1⟩) (fun j _ ↦ j.val)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun j _ ↦ ?_
        have hj1 : 1 ≤ j.val.val := j.property.1
        have hnj : 1 ≤ (next j).val := le_trans hj1 (hfe_spec j).1.le
        simp [e0, hj1, hnj]
      have hterm : ∀ x : Fin N,
          ρ (Nat.dist (e0.symm (t, x) ⟨0, by omega⟩).val (e0.symm (t, x) k₁).val) *
          ρ (Nat.dist (e0.symm (t, x) ⟨0, by omega⟩).val (e0.symm (t, x) k₂).val) *
          ∏ j : Mid, ρ (Nat.dist (e0.symm (t, x) j.val).val (e0.symm (t, x) (next j)).val) =
          (ρ (Nat.dist x.val (t ⟨k₁, hk₁_pos⟩).val) * ρ (Nat.dist x.val (t ⟨k₂, hk₂_pos⟩).val)) *
          ∏ j : MidGe 1,
            ρ (Nat.dist (t ⟨j.val.val, j.property⟩).val (t ⟨next j.val,
              le_trans j.property (hfe_spec j.val).1.le⟩).val) := by
        intro x
        rw [hmid_eq x]
        simp [e0, hk₁_pos, hk₂_pos]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ hρ_nonneg _)
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin N))
        (fun x ↦ ρ (Nat.dist x.val (t ⟨k₁, hk₁_pos⟩).val))
        (fun x ↦ ρ (Nat.dist x.val (t ⟨k₂, hk₂_pos⟩).val))
      have hsq_le : ∀ y : Fin N, ∑ x : Fin N, (ρ (Nat.dist x.val y.val)) ^ 2 ≤ C₂ := fun y ↦ by
        calc ∑ x : Fin N, (ρ (Nat.dist x.val y.val)) ^ 2
            ≤ 2 * ∑ k ∈ Finset.range N, (ρ k) ^ 2 :=
              sum_fin_natDist_le_two_mul_sum_range N y (fun k ↦ sq_nonneg (ρ k))
          _ ≤ 2 * ∑' k : ℕ, (ρ k) ^ 2 :=
              mul_le_mul_of_nonneg_left (hρ_sq.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (by norm_num)
      calc ∑ x : Fin N, ρ (Nat.dist x.val (t ⟨k₁, hk₁_pos⟩).val) *
              ρ (Nat.dist x.val (t ⟨k₂, hk₂_pos⟩).val)
          ≤ Real.sqrt (∑ x : Fin N, (ρ (Nat.dist x.val (t ⟨k₁, hk₁_pos⟩).val)) ^ 2) *
            Real.sqrt (∑ x : Fin N, (ρ (Nat.dist x.val (t ⟨k₂, hk₂_pos⟩).val)) ^ 2) := hcs
        _ ≤ Real.sqrt C₂ * Real.sqrt C₂ :=
            mul_le_mul (Real.sqrt_le_sqrt (hsq_le _)) (Real.sqrt_le_sqrt (hsq_le _))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = C₂ := Real.mul_self_sqrt hC₂_nonneg
    -- Step `s → s + 1`: peel vertex `s` along its forward edge `fe j_s`.
    have hstep_s : ∀ s : ℕ, 1 ≤ s → s + 1 < p → tailSum s ≤ S N * tailSum (s + 1) := by
      intro s hs1 hsp
      let js : Mid := ⟨⟨s, by omega⟩, ⟨hs1, hsp⟩⟩
      let j0 : MidGe s := ⟨js, le_rfl⟩
      have hns : s + 1 ≤ (next js).val := by
        have hlt : js.val.val < (next js).val := (hfe_spec js).1
        have hjs : js.val.val = s := rfl
        omega
      let es : Tail s ≃ (Tail (s + 1) × Fin N) :=
        { toFun := fun t ↦ (fun i ↦ t ⟨i.val, by have := i.property; omega⟩,
            t ⟨⟨s, by omega⟩, le_rfl⟩)
          invFun := fun ⟨t', x⟩ i ↦ if hi : s + 1 ≤ i.val.val then t' ⟨i.val, hi⟩ else x
          left_inv := fun t ↦ by
            funext ⟨i, hi⟩
            by_cases h1 : s + 1 ≤ i.val
            · dsimp only; rw [dite_eq_left h1]
            · have his : i = ⟨s, by omega⟩ := Fin.ext (by dsimp; omega)
              dsimp only; rw [dite_eq_right h1]
              congr 1; exact Subtype.ext his.symm
          right_inv := fun ⟨t', x⟩ ↦ Prod.ext
            (funext fun ⟨i, hi⟩ ↦ by dsimp only; rw [dite_eq_left hi])
            (by dsimp only; rw [dite_eq_right (by omega : ¬ (s + 1 ≤ s))]) }
      dsimp only [tailSum]
      rw [← Equiv.sum_comp es.symm, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun t' _ ↦ ?_
      have hprod_split : ∀ x : Fin N,
          (∏ j : MidGe s, ρ (Nat.dist (es.symm (t', x) ⟨j.val.val, j.property⟩).val
            (es.symm (t', x) ⟨next j.val, le_trans j.property (hfe_spec j.val).1.le⟩).val)) =
          ρ (Nat.dist x.val (t' ⟨next js, hns⟩).val) *
          ∏ j : MidGe (s + 1), ρ (Nat.dist (t' ⟨j.val.val, j.property⟩).val
            (t' ⟨next j.val, le_trans j.property (hfe_spec j.val).1.le⟩).val) := by
        intro x
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
        congr 1
        · dsimp only [es, j0, js, Equiv.coe_fn_symm_mk]
          rw [dite_eq_right (by omega : ¬ (s + 1 ≤ s)), dite_eq_left hns]
        · refine Finset.prod_bij'
            (fun j hj ↦ ⟨j.val, by
              have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
              have hval_ne : j.val.val.val ≠ s := fun hv ↦
                hne (Subtype.ext (Subtype.ext (Fin.ext hv)))
              have := j.property; omega⟩)
            (fun j _ ↦ ⟨j.val, by have := j.property; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j _ ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ by
                have hv := congrArg (fun z : MidGe s ↦ z.val.val.val) h
                dsimp [j0, js] at hv; have := j.property; omega,
               Finset.mem_univ _⟩)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun j hj ↦ ?_
          have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have hval_ne : j.val.val.val ≠ s := fun hv ↦
            hne (Subtype.ext (Subtype.ext (Fin.ext hv)))
          have hj_ge : s + 1 ≤ j.val.val.val := by have := j.property; omega
          have hnj_ge : s + 1 ≤ (next j.val).val := le_trans hj_ge (hfe_spec j.val).1.le
          dsimp only [es, Equiv.coe_fn_symm_mk]
          rw [dite_eq_left hj_ge, dite_eq_left hnj_ge]
      rw [Finset.sum_congr rfl fun x _ ↦ hprod_split x, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ hρ_nonneg _)
      exact sum_fin_natDist_le_two_mul_sum_range N _ hρ_nonneg
    -- Iterate `hstep_s` `p - 2` times from `s = 1` to `s = p - 1`.
    have hiter : ∀ k : ℕ, 1 + k ≤ p - 1 → tailSum 1 ≤ (S N) ^ k * tailSum (1 + k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have h1 := ihm (by omega)
        have h2 := hstep_s (1 + m) (by omega) (by omega)
        calc tailSum 1
            ≤ (S N) ^ m * tailSum (1 + m) := h1
          _ ≤ (S N) ^ m * (S N * tailSum (1 + m + 1)) :=
              mul_le_mul_of_nonneg_left h2 (pow_nonneg (hS_nonneg N) m)
          _ = (S N) ^ (m + 1) * tailSum (1 + (m + 1)) := by rw [pow_succ]; ring_nf
    -- Evaluate `tailSum (p - 1) = N`.
    have hlast : tailSum (p - 1) = (N : ℝ) := by
      have hempty : IsEmpty (MidGe (p - 1)) := ⟨fun j ↦ by
        have h1 := j.property; have h2 := j.val.property.2; omega⟩
      dsimp only [tailSum]
      have hprod1 : ∀ t : Tail (p - 1),
          (∏ j : MidGe (p - 1), ρ (Nat.dist (t ⟨j.val.val, j.property⟩).val
            (t ⟨next j.val, le_trans j.property (hfe_spec j.val).1.le⟩).val)) = 1 :=
        fun _ ↦ Finset.prod_eq_one fun j _ ↦ hempty.elim j
      simp_rw [hprod1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      let elast : Tail (p - 1) ≃ Fin N :=
        { toFun := fun t ↦ t ⟨⟨p - 1, by omega⟩, le_rfl⟩
          invFun := fun x _ ↦ x
          left_inv := fun t ↦ by
            funext ⟨i, hi⟩
            have hi_eq : (⟨i, hi⟩ : { i : Fin p // p - 1 ≤ i.val }) = ⟨⟨p - 1, by omega⟩, le_rfl⟩ :=
              Subtype.ext (Fin.ext (by dsimp; omega))
            exact congrArg t hi_eq.symm
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr elast, Fintype.card_fin]
    have htail1 : tailSum 1 ≤ (S N) ^ (p - 2) * (N : ℝ) := by
      have h := hiter (p - 2) (by omega)
      have hp1 : 1 + (p - 2) = p - 1 := by omega
      rw [hp1, hlast] at h
      exact h
    calc (∑ m : Fin p → Fin N,
            ρ (Nat.dist (m ⟨0, by omega⟩).val (m k₁).val) *
            ρ (Nat.dist (m ⟨0, by omega⟩).val (m k₂).val) *
            ∏ j : Mid, ρ (Nat.dist (m j.val).val (m (next j)).val))
        ≤ C₂ * tailSum 1 := hstep0
      _ ≤ C₂ * ((S N) ^ (p - 2) * (N : ℝ)) := mul_le_mul_of_nonneg_left htail1 hC₂_nonneg
      _ = C₂ * (S N) ^ (p - 2) * (N : ℝ) := by ring
  -- Conclude via `squeeze_zero'`.
  have hupper_lim : Tendsto (fun N : ℕ ↦ C₂ * (S N / Real.sqrt (N : ℝ)) ^ (p - 2)) atTop (𝓝 0) := by
    have hbase := tendsto_sum_range_div_sqrt_zero hρ_nonneg hρ_sq
    have hpow : Tendsto (fun N : ℕ ↦ (S N / Real.sqrt (N : ℝ)) ^ (p - 2)) atTop (𝓝 (0 ^ (p - 2))) :=
      hbase.pow (p - 2)
    rw [zero_pow (by omega : p - 2 ≠ 0)] at hpow
    simpa [mul_zero] using hpow.const_mul C₂
  refine squeeze_zero' (Eventually.of_forall fun N ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hρ_nonneg _))
    (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hupper_lim
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound := mul_le_mul_of_nonneg_left (hpeel_bound N hN)
    (Real.rpow_nonneg hNpos.le (-(p : ℝ) / 2))
  refine hbound.trans_eq ?_
  have hrpow_id : (N : ℝ) ^ (-(p : ℝ) / 2) * (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (p - 2) = 1 := by
    calc (N : ℝ) ^ (-(p : ℝ) / 2) * (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (p - 2)
        = (N : ℝ) ^ (-(p : ℝ) / 2) * (N : ℝ) ^ (1 : ℝ) *
            (N : ℝ) ^ ((1 : ℝ) / 2 * ((p - 2 : ℕ) : ℝ)) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow,
            ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) (p - 2), ← Real.rpow_mul hNpos.le]
      _ = (N : ℝ) ^ (-(p : ℝ) / 2 + 1 + 1 / 2 * ((p - 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      _ = (N : ℝ) ^ (0 : ℝ) := by
          congr 1; rw [Nat.cast_sub (by omega : 2 ≤ p)]; push_cast; ring
      _ = 1 := Real.rpow_zero _
  have hsq_ne : (Real.sqrt (N : ℝ)) ^ (p - 2) ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr hNpos).ne'
  rw [div_pow, mul_div_assoc', eq_div_iff hsq_ne]
  calc (N : ℝ) ^ (-(p : ℝ) / 2) * (C₂ * S N ^ (p - 2) * (N : ℝ)) * (Real.sqrt (N : ℝ)) ^ (p - 2)
      = C₂ * S N ^ (p - 2) *
          ((N : ℝ) ^ (-(p : ℝ) / 2) * (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (p - 2)) := by ring
    _ = C₂ * S N ^ (p - 2) := by rw [hrpow_id, mul_one]

end PaperLib.ProbabilityTheory
