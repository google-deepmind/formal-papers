module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ColorCriticalStability

/-!
# Simonovits's Color-Critical Turán Theorem

This module proves **Simonovits's 1968 exact extremal theorem** for color-critical graphs, showing
that for every finite color-critical simple graph `H` of chromatic number `χ(H) = r + 1 ≥ 2` and
every sufficiently large vertex count `n`, the Turán graph `turanGraph n r` achieves the exact
extremal number `extremalNumber n H` and is the unique extremal `H`-free graph up to isomorphism:

1. **Exact Turán step-difference identity**: for `1 ≤ r` and `n : ℕ`, adding one vertex to
   `turanGraph n r` increases its edge count by `n - n / r`
   (`SimpleGraph.card_edgeFinset_turanGraph_succ_eq_add`,
   `SimpleGraph.card_edgeFinset_turanGraph_succ_sub`).
2. **Simonovits's minimum-degree chromatic threshold theorem**: for any finite color-critical graph
   `H` with `χ(H) = r + 1` (`1 ≤ r`), there exist `η > 0` and `M₀ : ℕ` such that every `H`-free
   graph `G` on `m ≥ M₀` vertices with minimum degree at least `(1 - 1 / r - η) * m` is properly
   `r`-colorable (`SimpleGraph.IsColorCritical.exists_colorable_of_minDegree`).
3. **Simonovits's exact color-critical Turán theorem and uniqueness**: via progressive vertex
   peeling against `card_edgeFinset_turanGraph_succ_eq_add`, every sufficiently large `H`-free
   graph `G` satisfies `#G.edgeFinset ≤ #(turanGraph (Fintype.card V) r).edgeFinset`, with equality
   if and only if `G` is isomorphic to `turanGraph (Fintype.card V) r`
   (`SimpleGraph.IsColorCritical.exists_card_edgeFinset_le_turanGraph`,
   `SimpleGraph.IsColorCritical.eventually_extremalNumber_eq_turanGraph`,
   `SimpleGraph.IsColorCritical.exists_isExtremal_free_iff_nonempty_iso_turanGraph`).
4. **Concrete witnesses and sharpness**: positive exact Turán specializations for odd cycles
   `C_{2k + 3}`, the pentagon `C₅`, and generalized books `B_{r, k}`, together with a sharpness
   witness on `C₄` (`χ(C₄) = 2`, not color-critical) where `extremalNumber n (cycleGraph 4)`
   strictly exceeds `#(turanGraph n 1).edgeFinset = 0` for all `n ≥ 4`.

## Main declarations

- `SimpleGraph.card_edgeFinset_turanGraph_succ_eq_add`,
  `SimpleGraph.card_edgeFinset_turanGraph_succ_sub`.
- `SimpleGraph.IsColorCritical.exists_colorable_of_minDegree`.
- `SimpleGraph.IsColorCritical.exists_card_edgeFinset_le_turanGraph`,
  `SimpleGraph.IsColorCritical.eventually_extremalNumber_eq_turanGraph`,
  `SimpleGraph.IsColorCritical.exists_isExtremal_free_iff_nonempty_iso_turanGraph`.
- `SimpleGraph.eventually_extremalNumber_cycleGraph_odd_eq_turanGraph`,
  `SimpleGraph.eventually_extremalNumber_cycleGraph_five_eq_turanGraph`,
  `SimpleGraph.eventually_extremalNumber_genBookGraph_eq_turanGraph`,
  `SimpleGraph.card_edgeFinset_turanGraph_one_lt_extremalNumber_cycleGraph_four`,
  `SimpleGraph.cycleGraph_four_not_isColorCritical_sharpness`.

## References

* Noga Alon, Peter Frankl, *Tur\'an graphs with bounded matching number*, arXiv:2210.15076
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Exact Turán Step-Difference Identity -/

section TuranStep

private lemma card_filter_mod_eq {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    #((range n).filter (fun i ↦ i % r = n % r)) = n / r := by
  have hmod_lt : n % r < r := Nat.mod_lt n hr
  rw [← card_range (n / r)]
  symm
  refine Finset.card_bij (fun k _ ↦ k * r + n % r) ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    have hk1 : k * r + r ≤ n / r * r := by
      simpa [add_one_mul] using Nat.mul_le_mul_right r (Nat.succ_le_of_lt hk)
    have hdiv : n / r * r + n % r = n := by rw [mul_comm]; exact Nat.div_add_mod n r
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  · intro k₁ _ k₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_right_cancel h)
  · intro i hi
    obtain ⟨hi_lt, hi_mod⟩ := mem_filter.mp hi
    rw [mem_range] at hi_lt
    refine ⟨i / r, mem_range.mpr ?_, ?_⟩
    · by_contra hge
      have hmul_le : n / r * r ≤ i / r * r := Nat.mul_le_mul_right r (Nat.le_of_not_lt hge)
      have hn_eq : n / r * r + n % r = n := by rw [mul_comm]; exact Nat.div_add_mod n r
      have hi_eq : i / r * r + i % r = i := by rw [mul_comm]; exact Nat.div_add_mod i r
      omega
    · rw [← hi_mod, mul_comm]
      exact Nat.div_add_mod i r

private lemma degree_turanGraph_last {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (turanGraph (n + 1) r).degree (Fin.last n) = n - n / r := by
  rw [← card_neighborFinset_eq_degree]
  have hbij : #((turanGraph (n + 1) r).neighborFinset (Fin.last n)) =
      #((range n).filter (fun i ↦ i % r ≠ n % r)) := by
    refine Finset.card_bij (fun v _ ↦ v.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro v hv
      rw [mem_neighborFinset] at hv
      have hv_ne : v ≠ Fin.last n := (turanGraph (n + 1) r).ne_of_adj hv.symm
      have hv_lt : v.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ v.isLt) (Fin.val_ne_of_ne hv_ne)
      rw [turanGraph_adj] at hv
      exact mem_filter.mpr ⟨mem_range.mpr hv_lt, hv.symm⟩
    · intro i hi
      obtain ⟨hi_lt, hi_mod⟩ := mem_filter.mp hi
      refine ⟨⟨i, Nat.lt_succ_of_lt (mem_range.mp hi_lt)⟩, ?_, rfl⟩
      rw [mem_neighborFinset, turanGraph_adj]
      exact hi_mod.symm
  rw [hbij]
  have hpart := card_filter_add_card_filter_not (s := range n) (p := fun i ↦ i % r = n % r)
  rw [card_range, card_filter_mod_eq hr n] at hpart
  change #((range n).filter (fun i ↦ ¬ i % r = n % r)) = n - n / r
  omega

private def turanGraphInduceComplLastIso (n r : ℕ) :
    turanGraph n r ≃g (turanGraph (n + 1) r).induce ({Fin.last n}ᶜ : Set (Fin (n + 1))) where
  toFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  invFun v := v.val.castPred v.property
  left_inv _ := Fin.castPred_castSucc
  right_inv v := Subtype.ext (Fin.castSucc_castPred v.val v.property)
  map_rel_iff' := by
    intro i j
    change (turanGraph (n + 1) r).Adj i.castSucc j.castSucc ↔ (turanGraph n r).Adj i j
    simp [turanGraph_adj]

/-- **Exact Turán step-difference identity (additive form).** For `1 ≤ r` and `n : ℕ`, adding one
vertex to `turanGraph n r` adds exactly `n - n / r` edges. -/
theorem card_edgeFinset_turanGraph_succ_eq_add {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    #(turanGraph (n + 1) r).edgeFinset = #(turanGraph n r).edgeFinset + (n - n / r) := by
  have hiso := (turanGraphInduceComplLastIso n r).card_edgeFinset_eq
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet] at hiso
  have hdeg_le : (turanGraph (n + 1) r).degree (Fin.last n) ≤
      #(turanGraph (n + 1) r).edgeFinset := by
    rw [← card_incidenceFinset_eq_degree]
    exact card_le_card ((turanGraph (n + 1) r).incidenceFinset_subset (Fin.last n))
  rw [degree_turanGraph_last hr n] at hiso hdeg_le
  omega

/-- **Exact Turán step-difference identity (subtraction form).** For `1 ≤ r` and `n : ℕ`, the edge
difference between `turanGraph (n + 1) r` and `turanGraph n r` equals `n - n / r`. -/
theorem card_edgeFinset_turanGraph_succ_sub {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    #(turanGraph (n + 1) r).edgeFinset - #(turanGraph n r).edgeFinset = n - n / r := by
  rw [card_edgeFinset_turanGraph_succ_eq_add hr n, Nat.add_sub_cancel_left]

end TuranStep

/-! ### 2. Simonovits's Minimum-Degree Chromatic Threshold Theorem -/

section MinDegreeThreshold

private lemma colorable_one_of_isColorCritical_free {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} (hH : H.IsColorCritical)
    (hχ : H.chromaticNumber = ((1 + 1 : ℕ) : ℕ∞))
    (G : SimpleGraph V) (hm : Fintype.card W ≤ Fintype.card V) (hfree : H.Free G) :
    G.Colorable 1 := by
  refine ⟨Coloring.mk (fun _ ↦ 0) fun {x y} hxy ↦ (hfree ?_).elim⟩
  exact hH.isContained_of_completeMultipartite_add_edge hχ
    (A := fun _ : Fin 1 ↦ Finset.univ)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    (fun _ ↦ by simpa using hm)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
    ⟨0, x, mem_univ x, y, mem_univ y, hxy⟩

/-- **Simonovits's minimum-degree chromatic threshold theorem for color-critical graphs.** Let `H`
be a finite color-critical simple graph with chromatic number `χ(H) = r + 1` (`1 ≤ r`). There exist
`η > 0` and `M₀ : ℕ` such that every `H`-free finite simple graph `G` on at least `M₀` vertices with
minimum degree at least `(1 - 1 / r - η) * |V|` is properly `r`-colorable. -/
theorem IsColorCritical.exists_colorable_of_minDegree
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ}
    (hH : H.IsColorCritical) (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ η : ℝ, 0 < η ∧ ∃ M₀ : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      M₀ ≤ Fintype.card V → H.Free G →
      (∀ v : V, (1 - 1 / (r : ℝ) - η) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      G.Colorable r := by
  cases nonempty_fintype W
  rcases eq_or_lt_of_le hr with rfl | hr2_lt
  · refine ⟨1 / 2, by norm_num, max 1 (Fintype.card W),
      fun {V} _ G _ hm hfree ↦ imp_intro ?_⟩
    exact colorable_one_of_isColorCritical_free hH hχ G ((le_max_right _ _).trans hm) hfree
  · have hr2 : 2 ≤ r := hr2_lt
    obtain ⟨ζ, hζ_pos, N₀, hdeg_stab⟩ :=
      exists_colorable_of_isEdgeCritical_minDegree_ge H hH hr2 hχ
    let η : ℝ := min ζ (1 / 2)
    have hη_pos : 0 < η := lt_min hζ_pos (by norm_num)
    refine ⟨η, hη_pos, max N₀ 1, fun {V} _ G _ hm hfree hdeg ↦ ?_⟩
    have hm_N₀ : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hm
    have hm_pos : 0 < Fintype.card V := (le_max_right _ _).trans hm
    have : Nonempty V := Fintype.card_pos_iff.mp hm_pos
    obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
    have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hη_le_ζ : η ≤ ζ := min_le_left _ _
    have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
    have hcoeff_nn : 0 ≤ 1 - 1 / (r : ℝ) - η := by
      have : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr2_real
      linarith
    have hm1_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm_pos
      linarith
    have hmin_ge :
        (1 - 1 / (r : ℝ) - ζ) * ((Fintype.card V : ℝ) - 1) ≤ (G.minDegree : ℝ) := by
      have h1 : (1 - 1 / (r : ℝ) - ζ) * ((Fintype.card V : ℝ) - 1) ≤
          (1 - 1 / (r : ℝ) - η) * ((Fintype.card V : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hm1_nn
      have h2 : (1 - 1 / (r : ℝ) - η) * ((Fintype.card V : ℝ) - 1) ≤
          (1 - 1 / (r : ℝ) - η) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
      rw [hv₀]
      exact (h1.trans h2).trans (hdeg v₀)
    exact hdeg_stab G hm_N₀ hfree hmin_ge

end MinDegreeThreshold

/-! ### 3. Simonovits's Exact Color-Critical Turán Theorem & Uniqueness -/

section ExactTuran

/-- **Simonovits's exact color-critical Turán theorem with uniqueness.** Let `H` be a finite
color-critical simple graph with chromatic number `χ(H) = r + 1` (`1 ≤ r`). There exists `N₀ : ℕ`
such that every `H`-free finite simple graph `G` on at least `N₀` vertices satisfies
`#G.edgeFinset ≤ #(turanGraph (Fintype.card V) r).edgeFinset`, and equality holds only when `G` is
properly `r`-colorable and isomorphic to `turanGraph (Fintype.card V) r`. -/
theorem IsColorCritical.exists_card_edgeFinset_le_turanGraph
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ}
    (hH : H.IsColorCritical) (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → H.Free G →
      #G.edgeFinset ≤ #(turanGraph (Fintype.card V) r).edgeFinset ∧
        (#G.edgeFinset = #(turanGraph (Fintype.card V) r).edgeFinset →
          G.Colorable r ∧ Nonempty (G ≃g turanGraph (Fintype.card V) r)) := by
  cases nonempty_fintype W
  rcases eq_or_lt_of_le hr with rfl | hr2_lt
  · refine ⟨Fintype.card W, fun {V} _ G _ hn hfree ↦ ?_⟩
    have hcol : G.Colorable 1 := colorable_one_of_isColorCritical_free hH hχ G hn hfree
    have hbot : G = ⊥ := colorable_one_iff.mp hcol
    have htbot : turanGraph (Fintype.card V) 1 = ⊥ := turanGraph_one
    have hedge0 : #G.edgeFinset = 0 := by simp [hbot]
    have ht0 : #(turanGraph (Fintype.card V) 1).edgeFinset = 0 := by simp [htbot]
    refine ⟨by omega, fun _ ↦ ⟨hcol, ⟨?_⟩⟩⟩
    rw [hbot, htbot]
    exact ⟨Fintype.equivFin _, by simp⟩
  · have hr2 : 2 ≤ r := hr2_lt
    obtain ⟨N₀, hbound⟩ := exists_isIso_turanGraph_of_isEdgeCritical H hH hr2 hχ
    refine ⟨N₀, fun {V} _ G _ hn hfree ↦ ?_⟩
    classical
    let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.map φ.toEmbedding
    have hiso₀ : G ≃g G₀ := Iso.map φ G
    have hfree₀ : H.Free G₀ := fun hcont ↦ hfree (hcont.trans ⟨hiso₀.symm.toCopy⟩)
    obtain ⟨hle, -, hiso⟩ := hbound (Fintype.card V) hn
    refine ⟨?_, fun heq ↦ ?_⟩
    · rw [hiso₀.card_edgeFinset_eq]
      exact hle G₀ hfree₀
    · obtain ⟨ψ⟩ := hiso G₀ hfree₀ (hiso₀.card_edgeFinset_eq.symm.trans heq)
      have hisoG : G ≃g turanGraph (Fintype.card V) r := hiso₀.trans ψ
      have : NeZero r := ⟨by omega⟩
      exact ⟨(Colorable.turanGraph (Fintype.card V) r).of_hom hisoG.toHom, ⟨hisoG⟩⟩

/-- **Simonovits's exact extremal number formula for color-critical graphs.** Let `H` be a finite
color-critical simple graph with chromatic number `χ(H) = r + 1` (`1 ≤ r`). For all sufficiently
large `n`, `extremalNumber n H = #(turanGraph n r).edgeFinset`. -/
theorem IsColorCritical.eventually_extremalNumber_eq_turanGraph
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ}
    (hH : H.IsColorCritical) (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      extremalNumber n H = #(turanGraph n r).edgeFinset := by
  obtain ⟨N₀, hbound⟩ := hH.exists_card_edgeFinset_le_turanGraph hr hχ
  refine ⟨N₀, fun n hn ↦ le_antisymm ?_ ?_⟩
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree
    simpa [Fintype.card_fin] using (hbound G (by simpa using hn) hfree).1
  · have hfree_T : H.Free (turanGraph n r) :=
      (turanGraph_satisfies_erdos_simonovits_stability hr hχ n le_rfl).1
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree_T

/-- **Full extremal characterization for color-critical graphs.** Let `H` be a finite
color-critical simple graph with chromatic number `χ(H) = r + 1` (`1 ≤ r`). For all sufficiently
large finite vertex types `V`, a graph `G : SimpleGraph V` is extremal `H`-free if and only if `G`
is isomorphic to `turanGraph (Fintype.card V) r`. -/
theorem IsColorCritical.exists_isExtremal_free_iff_nonempty_iso_turanGraph
    {W : Type*} [Finite W] {H : SimpleGraph W} {r : ℕ}
    (hH : H.IsColorCritical) (hr : 1 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      (G.IsExtremal H.Free ↔ Nonempty (G ≃g turanGraph (Fintype.card V) r)) := by
  obtain ⟨N₀, hbound⟩ := hH.exists_card_edgeFinset_le_turanGraph hr hχ
  refine ⟨N₀, fun {V} _ G _ hn ↦ ?_⟩
  have hfree_T : H.Free (turanGraph (Fintype.card V) r) :=
    (turanGraph_satisfies_erdos_simonovits_stability hr hχ (Fintype.card V) le_rfl).1
  have hex_eq : extremalNumber (Fintype.card V) H =
      #(turanGraph (Fintype.card V) r).edgeFinset :=
    le_antisymm
      ((extremalNumber_le_iff H _).mpr fun G' _ hfree' ↦ (hbound G' hn hfree').1)
      (by simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree_T)
  rw [isExtremal_free_iff, hex_eq]
  exact ⟨fun ⟨hfree, heq⟩ ↦ ((hbound G hn hfree).2 heq).2,
    fun ⟨φ⟩ ↦ ⟨fun hcont ↦ hfree_T (hcont.trans ⟨φ.toCopy⟩), φ.card_edgeFinset_eq⟩⟩

end ExactTuran

/-! ### 4. Concrete Witnesses and Non-Color-Critical Sharpness -/

section Witnesses

/-- **Exact Turán number for odd cycles.** For every `k : ℕ`, the odd cycle `C_{2k + 3}` has
`extremalNumber n (cycleGraph (2 * k + 3)) = #(turanGraph n 2).edgeFinset` for all sufficiently
large `n`. -/
theorem eventually_extremalNumber_cycleGraph_odd_eq_turanGraph (k : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      extremalNumber n (cycleGraph (2 * k + 3)) = #(turanGraph n 2).edgeFinset := by
  have hcrit : (cycleGraph (2 * k + 3)).IsColorCritical := isColorCritical_cycleGraph_odd k
  have hχ : (cycleGraph (2 * k + 3)).chromaticNumber = ((2 + 1 : ℕ) : ℕ∞) :=
    chromaticNumber_cycleGraph_of_odd (2 * k + 3) (by omega) ⟨k + 1, by omega⟩
  exact hcrit.eventually_extremalNumber_eq_turanGraph (by omega) hχ

/-- **Positive concrete witness (`C₅`).** For all sufficiently large `n`,
`extremalNumber n (cycleGraph 5) = #(turanGraph n 2).edgeFinset`. -/
theorem eventually_extremalNumber_cycleGraph_five_eq_turanGraph :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      extremalNumber n (cycleGraph 5) = #(turanGraph n 2).edgeFinset :=
  eventually_extremalNumber_cycleGraph_odd_eq_turanGraph 1

/-- **Positive concrete witness (`B_{r, k}`).** For every `r ≥ 2` and `k ≥ 1`, the generalized
book graph `genBookGraph r k` satisfies
`extremalNumber n (genBookGraph r k) = #(turanGraph n r).edgeFinset` for all sufficiently large `n`.
-/
theorem eventually_extremalNumber_genBookGraph_eq_turanGraph {r k : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      extremalNumber n (genBookGraph r k) = #(turanGraph n r).edgeFinset := by
  have hcrit : (genBookGraph r k).IsColorCritical := isColorCritical_genBookGraph hr hk
  have hχ : (genBookGraph r k).chromaticNumber = ((r + 1 : ℕ) : ℕ∞) :=
    chromaticNumber_genBookGraph hk
  exact hcrit.eventually_extremalNumber_eq_turanGraph (by omega) hχ

/-- **Sharpness against dropping `IsColorCritical` (`C₄`, pointwise form).** Although
`χ(C₄) = 1 + 1 = 2`, for every `n ≥ 4` the extremal number `extremalNumber n (cycleGraph 4)` is
strictly larger than `#(turanGraph n 1).edgeFinset = 0`. -/
theorem card_edgeFinset_turanGraph_one_lt_extremalNumber_cycleGraph_four {n : ℕ} (hn : 4 ≤ n) :
    #(turanGraph n 1).edgeFinset < extremalNumber n (cycleGraph 4) := by
  classical
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨1, by omega⟩
  have hu_ne : u₀ ≠ u₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun x y ↦ x = u₀ ∧ y = u₁)
  have hfree : (cycleGraph 4).Free G := by
    rintro ⟨f⟩
    have hadj01 : G.Adj (f 0) (f 1) := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
    have hadj12 : G.Adj (f 1) (f 2) := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
    rw [fromRel_adj] at hadj01 hadj12
    have hne02 : (0 : Fin 4) ≠ 2 := by decide
    rcases hadj01.2 with ⟨hf0, hf1⟩ | ⟨hf1, hf0⟩ <;>
      rcases hadj12.2 with ⟨hf1', hf2⟩ | ⟨hf2, hf1'⟩
    · exact hu_ne.symm (hf1.symm.trans hf1')
    · exact hne02 (f.injective (hf0.trans hf2.symm))
    · exact hne02 (f.injective (hf0.trans hf2.symm))
    · exact hu_ne.symm (hf1'.symm.trans hf1)
  have hcard_pos : 0 < #G.edgeFinset := by
    rw [card_pos]
    exact ⟨s(u₀, u₁), G.mem_edgeFinset.mpr
      (G.mem_edgeSet.mpr ((fromRel_adj _ _ _).mpr ⟨hu_ne, Or.inl ⟨rfl, rfl⟩⟩))⟩
  have hex_ge : #G.edgeFinset ≤ extremalNumber n (cycleGraph 4) := by
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree
  have hturan0 : #(turanGraph n 1).edgeFinset = 0 := by simp [turanGraph_one]
  omega

/-- **Bundled hypothesis-sharpness witness (`C₄`).** The `4`-cycle `cycleGraph 4` has chromatic
number `2 = 1 + 1` (`r = 1`), fails `IsColorCritical`, satisfies
`#(turanGraph n 1).edgeFinset < extremalNumber n (cycleGraph 4)` for all `n ≥ 4`, and therefore
refutes the conclusion of `IsColorCritical.eventually_extremalNumber_eq_turanGraph` when
`IsColorCritical` is omitted. -/
theorem cycleGraph_four_not_isColorCritical_sharpness :
    ¬ (cycleGraph 4).IsColorCritical ∧
      (cycleGraph 4).chromaticNumber = ((1 + 1 : ℕ) : ℕ∞) ∧
      (∀ n : ℕ, 4 ≤ n → #(turanGraph n 1).edgeFinset < extremalNumber n (cycleGraph 4)) ∧
      ¬ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        extremalNumber n (cycleGraph 4) = #(turanGraph n 1).edgeFinset := by
  refine ⟨not_isColorCritical_cycleGraph_four,
    chromaticNumber_cycleGraph_of_even 4 (by omega) ⟨2, rfl⟩,
    fun n hn ↦ card_edgeFinset_turanGraph_one_lt_extremalNumber_cycleGraph_four hn, ?_⟩
  rintro ⟨N₀, hN₀⟩
  have hlt := card_edgeFinset_turanGraph_one_lt_extremalNumber_cycleGraph_four (le_max_left 4 N₀)
  have heq := hN₀ (max 4 N₀) (le_max_right 4 N₀)
  omega

end Witnesses

end SimpleGraph
