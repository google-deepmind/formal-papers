module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeFluctRow
public import PaperLib.Probability.RandomMatrixUniversality.EdgeFluctMom

/-!
# Expanded-Surrogate Moment Bounds (`EdgeFluctSurrogate`)

Supporting algebraic and probabilistic tools for single-leaf bounds in `EdgeFluctLeaf`:

* `edgeExp`: heavy-tail capped edge-multiplicity exponent `∑ u, min (2 * mult u) (4 + mult u)`,
  with permutation invariance, append subadditivity, `length_le_edgeExp`, and the moment bound
  `integral_prod_hermNorm_sqrt_le`.
* `prod_le_prod_add_sum_of_le_add`: telescoping product bound for splitting good/bad events.
* `integral_expanded_surrogate_le`: integral bound for `∏_{r ∈ F_exp} (P_r + E_{i_r}[P_r])`
  by binomial expansion, `rowCondExpReal_prod_hermNorm_eq`, and `integral_prod_hermNorm_sqrt_le`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open PaperLib.Probability.RandomMatrixUniversality
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

noncomputable section

/-! ### Section 1: List/Finset Helpers and Edge-Exponent Subadditivity -/

/-- Heavy-tail capped edge-multiplicity exponent `∑ u ∈ U, min (2 * mult u) (4 + mult u)`. -/
def edgeExp {N : ℕ} (L : List (Fin N × Fin N)) : ℕ :=
  ∑ u ∈ (L.map canonEdge).toFinset,
    min (2 * (L.map canonEdge).count u) (4 + (L.map canonEdge).count u)

theorem edgeExp_def {N : ℕ} (L : List (Fin N × Fin N)) :
    edgeExp L = ∑ u ∈ (L.map canonEdge).toFinset,
      min (2 * (L.map canonEdge).count u) (4 + (L.map canonEdge).count u) := by rfl

private theorem list_sum_map_toList {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (f : α → β) : (s.toList.map f).sum = ∑ x ∈ s, f x := by
  classical
  have h : s.toList.toFinset = s := by ext x; simp
  rw [← List.sum_toFinset _ s.nodup_toList, h]

private theorem list_prod_map_toList {α β : Type*} [CommMonoid β]
    (s : Finset α) (f : α → β) : (s.toList.map f).prod = ∏ x ∈ s, f x := by
  classical
  have h : s.toList.toFinset = s := by ext x; simp
  rw [← List.prod_toFinset _ s.nodup_toList, h]

private theorem edgeExp_perm {N : ℕ} {L₁ L₂ : List (Fin N × Fin N)} (h : L₁.Perm L₂) :
    edgeExp L₁ = edgeExp L₂ := by
  have hm := h.map canonEdge
  have hfin : (L₁.map canonEdge).toFinset = (L₂.map canonEdge).toFinset := by
    ext u; simp [hm.mem_iff]
  dsimp only [edgeExp]
  rw [hfin]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [hm.count_eq]

private theorem edgeExp_nil {N : ℕ} : edgeExp ([] : List (Fin N × Fin N)) = 0 := by
  simp [edgeExp]

private theorem edgeExp_append_le {N : ℕ} (L₁ L₂ : List (Fin N × Fin N)) :
    edgeExp (L₁ ++ L₂) ≤ edgeExp L₁ + edgeExp L₂ := by
  classical
  let φ (q : ℕ) : ℕ := min (2 * q) (4 + q)
  have hφ_sub (a b : ℕ) : φ (a + b) ≤ φ a + φ b := by dsimp only [φ]; omega
  set S₁ := (L₁.map canonEdge).toFinset
  set S₂ := (L₂.map canonEdge).toFinset
  have hU : ((L₁ ++ L₂).map canonEdge).toFinset = S₁ ∪ S₂ := by
    ext u; simp [S₁, S₂, List.map_append]
  have hsum_ext (M : List (Fin N × Fin N)) (T : Finset (Fin N × Fin N))
      (hsub : (M.map canonEdge).toFinset ⊆ T) :
      edgeExp M = ∑ u ∈ T, φ ((M.map canonEdge).count u) := by
    dsimp only [edgeExp, φ]
    exact Finset.sum_subset hsub fun u _ hu ↦ by
      have h0 : (M.map canonEdge).count u = 0 :=
        List.count_eq_zero.mpr fun h ↦ hu (List.mem_toFinset.mpr h)
      rw [h0]; simp
  rw [hsum_ext (L₁ ++ L₂) (S₁ ∪ S₂) (by rw [hU]),
    hsum_ext L₁ (S₁ ∪ S₂) Finset.subset_union_left,
    hsum_ext L₂ (S₁ ∪ S₂) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [List.map_append, List.count_append]
  exact hφ_sub _ _

/-- Total list length is bounded above by `edgeExp L`. -/
theorem length_le_edgeExp {N : ℕ} (L : List (Fin N × Fin N)) : L.length ≤ edgeExp L := by
  classical
  dsimp only [edgeExp]
  have hlen : L.length = ∑ u ∈ (L.map canonEdge).toFinset, (L.map canonEdge).count u := by
    rw [← List.length_map (f := canonEdge)]
    induction (L.map canonEdge) with
    | nil => simp
    | cons a tl ih =>
      simp only [List.length_cons, List.toFinset_cons]
      by_cases ha : a ∈ tl.toFinset
      · rw [Finset.insert_eq_of_mem ha, ih, ← Finset.add_sum_erase _ _ ha,
          ← Finset.add_sum_erase _ _ ha, List.count_cons_self]
        have hrest : ∑ u ∈ tl.toFinset.erase a, List.count u (a :: tl) =
            ∑ u ∈ tl.toFinset.erase a, List.count u tl :=
          Finset.sum_congr rfl fun u hu ↦
            List.count_cons_of_ne (Ne.symm (Finset.mem_erase.mp hu).1)
        rw [hrest]; omega
      · rw [Finset.sum_insert ha, List.count_cons_self,
          List.count_eq_zero.mpr (by simpa using ha), ih]
        have hrest : ∑ u ∈ tl.toFinset, List.count u (a :: tl) =
            ∑ u ∈ tl.toFinset, List.count u tl :=
          Finset.sum_congr rfl fun u hu ↦ List.count_cons_of_ne (by rintro rfl; exact ha hu)
        rw [hrest]; omega
  rw [hlen]
  exact Finset.sum_le_sum fun u _ ↦ by omega

private theorem perm_filter_not_append_filter {α : Type*} (p : α → Bool) (L : List α) :
    (L.filter (fun x ↦ !p x) ++ L.filter p).Perm L := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a
    · simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (List.perm_middle).trans (ih.cons a)

/-- Continuity of `g ↦ ‖hermOfCoord g a b‖`. -/
theorem continuous_norm_hermOfCoord {N : ℕ} (a b : Fin N) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ ‖hermOfCoord g a b‖) := by
  have heq : (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g a b) =
      if a < b then fun g ↦ (g (a, b) : ℂ) + Complex.I * (g (b, a) : ℂ)
      else if a = b then fun g ↦ (g (a, a) : ℂ)
      else fun g ↦ (g (b, a) : ℂ) - Complex.I * (g (a, b) : ℂ) := by
    funext g; rw [hermOfCoord_def]; split_ifs <;> apply Complex.ext <;> simp
  have hc : Continuous (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g a b) := by
    rw [heq]; split_ifs
    · exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _)))
    · exact Complex.continuous_ofReal.comp (continuous_apply _)
    · exact (Complex.continuous_ofReal.comp (continuous_apply _)).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _)))
  exact hc.norm

/-- On `supportEvent E`, every off-diagonal entry satisfies `‖H_{ab}‖ ≤ 3`. -/
theorem norm_hermOfCoord_le_three_of_support {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {g : Fin N × Fin N → ℝ}
    (hg : g ∈ supportEvent E) {a b : Fin N} (hab : a ≠ b) :
    ‖hermOfCoord g a b‖ ≤ 3 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast E.hN
  have h1 := norm_hermOfCoord_off_le_of_support hg hab
  have h2 : (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 := by
    rw [← Real.rpow_zero (N : ℝ)]
    have hd : 0 < stage2OffExp ε := by
      rw [stage2OffExp_def, stage2Delta_def]; have := lt_min E.hε zero_lt_one; positivity
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  linarith

private theorem integral_prod_hermNorm_sqrt_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {Ψ : ℝ} (hΨ_pos : 0 < Ψ) (hN_le : 1 / Real.sqrt N ≤ Ψ)
    (hb_sq : (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Ψ)
    (L : List (Fin N × Fin N)) (hL : ∀ p ∈ L, p.1 ≠ p.2) :
    ∫ g, (L.map fun p ↦ ‖hermOfCoord g p.1 p.2‖).prod ∂(Measure.pi E.ν) ≤
      (max 1 (max (2 * C_v) (4 * C_4))) ^ L.length * (Real.sqrt Ψ) ^ edgeExp L := by
  set C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
  set B_e : ℝ := 3 * (N : ℝ) ^ (-stage2OffExp ε)
  set U : Finset (Fin N × Fin N) := (L.map canonEdge).toFinset
  let mult (u : Fin N × Fin N) : ℕ := (L.map canonEdge).count u
  have hCH1 : 1 ≤ C_H := le_max_left _ _
  have hBe_nn : 0 ≤ B_e := by positivity
  have hBe_le : B_e ≤ Real.sqrt Ψ := by
    rw [← Real.sqrt_sq hBe_nn]; exact Real.sqrt_le_sqrt hb_sq
  have hN_nn : 0 ≤ 1 / Real.sqrt N := by positivity
  have hN_sq : 1 / Real.sqrt N ≤ (Real.sqrt Ψ) ^ 2 := by rwa [Real.sq_sqrt hΨ_pos.le]
  have hU_card : U.card ≤ L.length := (List.toFinset_card_le _).trans (by simp)
  have hbase := integral_prod_hermNorm_le E L hL
  have hCH_pow : C_H ^ U.card ≤ C_H ^ L.length := pow_le_pow_right₀ hCH1 hU_card
  have hprod_le : ∏ u ∈ U, (((1 / Real.sqrt N) ^ min (mult u) 4) *
      (B_e ^ (mult u - min (mult u) 4))) ≤ (Real.sqrt Ψ) ^ edgeExp L := by
    dsimp only [edgeExp]
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun u _ ↦ by positivity) fun u _ ↦ ?_
    have h1 : (1 / Real.sqrt N) ^ min (mult u) 4 ≤ (Real.sqrt Ψ) ^ (2 * min (mult u) 4) := by
      rw [pow_mul]; exact pow_le_pow_left₀ hN_nn hN_sq _
    have h2 : B_e ^ (mult u - min (mult u) 4) ≤ (Real.sqrt Ψ) ^ (mult u - min (mult u) 4) :=
      pow_le_pow_left₀ hBe_nn hBe_le _
    have hexp : 2 * min (mult u) 4 + (mult u - min (mult u) 4) =
        min (2 * mult u) (4 + mult u) := by omega
    calc _ ≤ (Real.sqrt Ψ) ^ (2 * min (mult u) 4) * (Real.sqrt Ψ) ^ (mult u - min (mult u) 4) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (Real.sqrt Ψ) ^ min (2 * mult u) (4 + mult u) := by rw [← pow_add, hexp]
  exact hbase.trans (mul_le_mul hCH_pow hprod_le (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (by positivity))

/-- Telescoping product bound: if `0 ≤ X r ≤ G r + Y r`, `X r ≤ B`, `G r ≤ B` for all `r ∈ s`,
then `∏ r ∈ s, X r ≤ ∏ r ∈ s, G r + B ^ (s.card - 1) * ∑ r ∈ s, Y r`. -/
theorem prod_le_prod_add_sum_of_le_add {ι : Type*} (s : Finset ι)
    (X G Y : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hX_nn : ∀ r ∈ s, 0 ≤ X r) (hG_nn : ∀ r ∈ s, 0 ≤ G r) (hY_nn : ∀ r ∈ s, 0 ≤ Y r)
    (hle : ∀ r ∈ s, X r ≤ G r + Y r) (hXB : ∀ r ∈ s, X r ≤ B) (hGB : ∀ r ∈ s, G r ≤ B) :
    ∏ r ∈ s, X r ≤ ∏ r ∈ s, G r + B ^ (s.card - 1) * ∑ r ∈ s, Y r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hsub : ∀ r ∈ t, r ∈ insert a t := fun _ h ↦ Finset.mem_insert_of_mem h
    have ha : a ∈ insert a t := Finset.mem_insert_self a t
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.sum_insert hat,
      Finset.card_insert_of_notMem hat, Nat.add_sub_cancel]
    by_cases ht : t = ∅
    · subst ht; simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, one_mul,
        Finset.sum_empty, add_zero]; exact hle a ha
    · have ht_pos : 1 ≤ t.card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp ht)
      have hih := ih (fun r hr ↦ hX_nn r (hsub r hr)) (fun r hr ↦ hG_nn r (hsub r hr))
        (fun r hr ↦ hY_nn r (hsub r hr)) (fun r hr ↦ hle r (hsub r hr))
        (fun r hr ↦ hXB r (hsub r hr)) (fun r hr ↦ hGB r (hsub r hr))
      have hXt_nn : 0 ≤ ∏ r ∈ t, X r := Finset.prod_nonneg fun r hr ↦ hX_nn r (hsub r hr)
      have hXt_B : ∏ r ∈ t, X r ≤ B ^ t.card := by
        calc ∏ r ∈ t, X r ≤ ∏ _r ∈ t, B :=
              Finset.prod_le_prod₀ (fun r hr ↦ hX_nn r (hsub r hr)) (fun r hr ↦ hXB r (hsub r hr))
          _ = B ^ t.card := Finset.prod_const B
      have hYt_nn : 0 ≤ ∑ r ∈ t, Y r := Finset.sum_nonneg fun r hr ↦ hY_nn r (hsub r hr)
      have hpow : B * B ^ (t.card - 1) = B ^ t.card := by
        rw [← pow_succ', Nat.sub_add_cancel ht_pos]
      have hG_step : G a * B ^ (t.card - 1) * ∑ r ∈ t, Y r ≤
          B * B ^ (t.card - 1) * ∑ r ∈ t, Y r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hGB a ha) (pow_nonneg hB (t.card - 1))) hYt_nn
      calc X a * ∏ r ∈ t, X r
          ≤ (G a + Y a) * ∏ r ∈ t, X r := mul_le_mul_of_nonneg_right (hle a ha) hXt_nn
        _ = G a * ∏ r ∈ t, X r + Y a * ∏ r ∈ t, X r := add_mul _ _ _
        _ ≤ G a * (∏ r ∈ t, G r + B ^ (t.card - 1) * ∑ r ∈ t, Y r) + Y a * B ^ t.card :=
            add_le_add (mul_le_mul_of_nonneg_left hih (hG_nn a ha))
              (mul_le_mul_of_nonneg_left hXt_B (hY_nn a ha))
        _ = G a * ∏ r ∈ t, G r + G a * B ^ (t.card - 1) * ∑ r ∈ t, Y r + Y a * B ^ t.card := by
            ring
        _ ≤ G a * ∏ r ∈ t, G r + B * B ^ (t.card - 1) * ∑ r ∈ t, Y r + Y a * B ^ t.card := by
            linarith [hG_step]
        _ = G a * ∏ r ∈ t, G r + B ^ t.card * (Y a + ∑ r ∈ t, Y r) := by rw [hpow]; ring

/-! ### Section 2: Expanded-Surrogate Product Integral Bound -/

/-- Integral bound for the expanded-factor product surrogate
`∏ r ∈ F_exp, (P_r r g + rowCondExpReal E (i_tup r) (P_r r) g)`. -/
theorem integral_expanded_surrogate_le {N M : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (i_tup : Fin M → Fin N) (F_exp : Finset (Fin M))
    (off : Fin M → List (Fin N × Fin N))
    (hoff_ne : ∀ r ∈ F_exp, ∀ e ∈ off r, e.1 ≠ e.2)
    {α Φ_rem Ψ : ℝ} (hΦ_pos : 0 < Φ_rem) (hα_eq : α = (M + 1 : ℝ) * Φ_rem)
    (hΦ_Ψ : Φ_rem ≤ Ψ) (hΨ_le1 : Ψ ≤ 1) (hN_Ψ : 1 / Real.sqrt N ≤ Ψ)
    (hb_sq : (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Ψ)
    {E_min : ℕ}
    (hexp_min : ∀ (slots : List (Fin M × Fin N × Fin N)),
      slots = (F_exp.attach.toList.flatMap fun r ↦ (off r.val).map fun e ↦ (r.val, e)) →
      ∀ (pick : Fin slots.length → Bool),
        let D₁ := (Finset.univ.filter fun j : Fin slots.length ↦ pick j = false).card
        let L₂ := ((List.finRange slots.length).filter fun j ↦ pick j = true).map
          fun j ↦ (slots.get j).2
        E_min ≤ 2 * D₁ + edgeExp L₂) :
    let D := ∑ r ∈ F_exp, (off r).length
    let C_H := max 1 (max (2 * C_v) (4 * C_4))
    let P_r (r : Fin M) (g : Fin N × Fin N → ℝ) : ℝ :=
      ((off r).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod
    ∫ g, (∏ r ∈ F_exp, (P_r r g + rowCondExpReal E (i_tup r) (P_r r) g)) ∂(Measure.pi E.ν) ≤
      (2 : ℝ) ^ F_exp.card * (2 * ((M : ℝ) + 1) * C_H) ^ D * (Real.sqrt Ψ) ^ E_min := by
  classical
  let _ := E.hν_prob
  dsimp only
  set D : ℕ := ∑ r ∈ F_exp, (off r).length
  set C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
  set P_r : Fin M → (Fin N × Fin N → ℝ) → ℝ := fun r g ↦
    ((off r).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le hΦ_pos hΦ_Ψ
  have hsqΨ_nn : 0 ≤ Real.sqrt Ψ := Real.sqrt_nonneg _
  have hsqΨ_le1 : Real.sqrt Ψ ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hΨ_le1
  have hα_nn : 0 ≤ α := by rw [hα_eq]; positivity
  have hCH1 : 1 ≤ C_H := le_max_left _ _
  have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hlist_expand (L : List (Fin N × Fin N)) (g : Fin N × Fin N → ℝ) :
      (L.map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod =
        ∑ T : Finset (Fin L.length),
          α ^ (L.length - T.card) *
          (((List.finRange L.length).filter fun j ↦ decide (j ∈ T)).map
            fun j ↦ ‖hermOfCoord g (L.get j).1 (L.get j).2‖).prod := by
    have h1 : (L.map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod =
        ∏ j : Fin L.length, (‖hermOfCoord g (L.get j).1 (L.get j).2‖ + α) := by
      conv_lhs => rw [← List.map_get_finRange L, List.map_map]
      rw [← List.prod_toFinset _ (List.nodup_finRange L.length)]
      simp only [List.toFinset_finRange]; exact Finset.prod_congr rfl fun j _ ↦ by simp [add_comm]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_const, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin,
      mul_comm]
    congr 1
    have hnodup : ((List.finRange L.length).filter fun j ↦ decide (j ∈ T)).Nodup :=
      (List.nodup_finRange _).filter _
    have hto : ((List.finRange L.length).filter fun j ↦ decide (j ∈ T)).toFinset = T := by
      ext j; simp
    rw [← List.prod_toFinset (fun j ↦ ‖hermOfCoord g (L.get j).1 (L.get j).2‖) hnodup, hto]
  have hP_sm (r : Fin M) : StronglyMeasurable (P_r r) := by
    dsimp only [P_r]
    have hc : Continuous fun g ↦ ((off r).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod := by
      induction (off r) with
      | nil => exact continuous_const
      | cons e tl ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (continuous_const.add (continuous_norm_hermOfCoord e.1 e.2)).mul ih
    exact hc.stronglyMeasurable
  have hP_bd (r : Fin M) (hr : r ∈ F_exp) (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
      |P_r r g| ≤ (α + 3) ^ (off r).length := by
    have hnn : 0 ≤ P_r r g := List.prod_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; positivity
    rw [abs_of_nonneg hnn]
    have hne := hoff_ne r hr
    dsimp only [P_r]
    generalize off r = L at hne ⊢
    induction L with
    | nil => simp
    | cons e tl ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      have he3 := norm_hermOfCoord_le_three_of_support E hg (hne e List.mem_cons_self)
      exact mul_le_mul (by linarith) (ih fun e' he' ↦ hne e' (List.mem_cons_of_mem _ he'))
        (List.prod_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; positivity)
        (by positivity)
  have hterm_eq (r : Fin M) (hr : r ∈ F_exp) (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
      rowCondExpReal E (i_tup r) (P_r r) g =
        ∑ T : Finset (Fin (off r).length),
          α ^ ((off r).length - T.card) *
          rowCondExpReal E (i_tup r) (fun g' ↦
            (((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)).map
              fun j ↦ ‖hermOfCoord g' ((off r).get j).1 ((off r).get j).2‖).prod) g := by
    have hfun : P_r r = fun g' ↦ ∑ T : Finset (Fin (off r).length),
        α ^ ((off r).length - T.card) *
        (((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)).map
          fun j ↦ ‖hermOfCoord g' ((off r).get j).1 ((off r).get j).2‖).prod :=
      funext fun g' ↦ hlist_expand (off r) g'
    rw [hfun]
    have hsm (T : Finset (Fin (off r).length)) :
        StronglyMeasurable (fun g' ↦ α ^ ((off r).length - T.card) *
          (((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)).map
            fun j ↦ ‖hermOfCoord g' ((off r).get j).1 ((off r).get j).2‖).prod) := by
      have hc : Continuous (fun g' ↦
          (((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)).map
            fun j ↦ ‖hermOfCoord g' ((off r).get j).1 ((off r).get j).2‖).prod) := by
        induction ((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)) with
        | nil => exact continuous_const
        | cons j tl ih =>
          simp only [List.map_cons, List.prod_cons]
          exact (continuous_norm_hermOfCoord ((off r).get j).1 ((off r).get j).2).mul ih
      exact (continuous_const.mul hc).stronglyMeasurable
    have hbd (T : Finset (Fin (off r).length)) (g' : Fin N × Fin N → ℝ)
        (hg' : g' ∈ supportEvent E) :
        |α ^ ((off r).length - T.card) *
          (((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)).map
            fun j ↦ ‖hermOfCoord g' ((off r).get j).1 ((off r).get j).2‖).prod| ≤
          (α + 3) ^ (off r).length := by
      have hnn : 0 ≤ α ^ ((off r).length - T.card) *
          (((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)).map
            fun j ↦ ‖hermOfCoord g' ((off r).get j).1 ((off r).get j).2‖).prod :=
        mul_nonneg (pow_nonneg hα_nn _) (List.prod_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact norm_nonneg _)
      rw [abs_of_nonneg hnn]
      have h1 : α ^ ((off r).length - T.card) ≤ (α + 3) ^ ((off r).length - T.card) :=
        pow_le_pow_left₀ hα_nn (by linarith) _
      have h2 : (((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)).map
          fun j ↦ ‖hermOfCoord g' ((off r).get j).1 ((off r).get j).2‖).prod ≤
          (α + 3) ^ T.card := by
        have hlen_f : ((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)).length =
            T.card := by
          have hnd : ((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)).Nodup :=
            (List.nodup_finRange _).filter _
          rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext j; simp
        rw [← hlen_f]
        have hmem_ne : ∀ j ∈ (List.finRange (off r).length).filter fun j ↦ decide (j ∈ T),
            ((off r).get j).1 ≠ ((off r).get j).2 := fun j _ ↦ hoff_ne r hr _ (List.get_mem _ _)
        generalize ((List.finRange (off r).length).filter fun j ↦ decide (j ∈ T)) = Js at hmem_ne ⊢
        induction Js with
        | nil => simp
        | cons j tl ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
          have h3 := norm_hermOfCoord_le_three_of_support E hg' (hmem_ne j List.mem_cons_self)
          exact mul_le_mul (by linarith) (ih fun j' hj' ↦ hmem_ne j' (List.mem_cons_of_mem _ hj'))
            (List.prod_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; exact norm_nonneg _)
            (by positivity)
      have hTc : T.card ≤ (off r).length := by simpa using Finset.card_le_univ T
      calc _ ≤ (α + 3) ^ ((off r).length - T.card) * (α + 3) ^ T.card :=
            mul_le_mul h1 h2 (List.prod_nonneg fun x hx ↦ by
              rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; exact norm_nonneg _) (by positivity)
        _ = (α + 3) ^ (off r).length := by rw [← pow_add, Nat.sub_add_cancel hTc]
    rw [rowCondExpReal_finset_sum E (i_tup r) Finset.univ _ ((α + 3) ^ (off r).length)
      (fun T _ ↦ hsm T) (fun T _ ↦ hbd T) hg]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [rowCondExpReal_def, rowCondExpReal_def, integral_const_mul]
  have hprod_sum (g : Fin N × Fin N → ℝ) :
      (∏ r ∈ F_exp, (P_r r g + rowCondExpReal E (i_tup r) (P_r r) g)) =
        ∑ S_cond ∈ F_exp.powerset,
          ∏ r ∈ F_exp, (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g) := by
    have hcomm : ∏ r ∈ F_exp, (P_r r g + rowCondExpReal E (i_tup r) (P_r r) g) =
        ∏ r ∈ F_exp, (rowCondExpReal E (i_tup r) (P_r r) g + P_r r g) :=
      Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun S_cond hS ↦ ?_
    have hSsub : S_cond ⊆ F_exp := Finset.mem_powerset.mp hS
    rw [← Finset.prod_filter_mul_prod_filter_not F_exp (· ∈ S_cond)]
    have h1 : F_exp.filter (· ∈ S_cond) = S_cond :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hSsub)
    have h2 : F_exp.filter (· ∉ S_cond) = F_exp \ S_cond := by ext x; simp [Finset.mem_sdiff]
    rw [h1, h2]
    congr 1
    · exact Finset.prod_congr rfl fun r hr ↦ (ite_eq_left hr).symm
    · exact Finset.prod_congr rfl fun r hr ↦ (ite_eq_right (Finset.mem_sdiff.mp hr).2).symm
  have hcond_bd (S_cond : Finset (Fin M)) :
      Integrable (fun g ↦ ∏ r ∈ F_exp,
        (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g))
        (Measure.pi E.ν) ∧
      ∫ g, (∏ r ∈ F_exp,
        (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g))
        ∂(Measure.pi E.ν) ≤ (2 * ((M : ℝ) + 1) * C_H) ^ D * (Real.sqrt Ψ) ^ E_min := by
    have hfac_sm (r : Fin M) : StronglyMeasurable (fun g ↦
        if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g) := by
      by_cases hr : r ∈ S_cond
      · simp only [ite_eq_left hr]; exact stronglyMeasurable_rowCondExpReal E (i_tup r) (hP_sm r)
      · simp only [ite_eq_right hr]; exact hP_sm r
    have hfac_bd (r : Fin M) (hr : r ∈ F_exp) (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
        ‖if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g‖ ≤
          (α + 3) ^ (off r).length := by
      by_cases hrc : r ∈ S_cond
      · simp only [ite_eq_left hrc]
        rw [Real.norm_of_nonneg (rowCondExpReal_nonneg E (i_tup r)
          (fun g' ↦ List.prod_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; positivity) g)]
        exact rowCondExpReal_le_const_of_support E (i_tup r) (by positivity)
          (hP_sm r) (hP_bd r hr) hg
      · simp only [ite_eq_right hrc, Real.norm_eq_abs]; exact hP_bd r hr g hg
    have hint_S : Integrable (fun g ↦ ∏ r ∈ F_exp,
        (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g))
        (Measure.pi E.ν) := by
      refine Integrable.of_bound
        (Finset.stronglyMeasurable_fun_prod F_exp fun r _ ↦ hfac_sm r).aestronglyMeasurable
        ((α + 3) ^ D) ((ae_supportEvent E).mono fun g hg ↦ ?_)
      rw [norm_prod]
      calc ∏ r ∈ F_exp, ‖if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g‖
          ≤ ∏ r ∈ F_exp, (α + 3) ^ (off r).length :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun r hr ↦ hfac_bd r hr g hg)
        _ = (α + 3) ^ D := by rw [Finset.prod_pow_eq_pow_sum]
    refine ⟨hint_S, ?_⟩
    let PickTy := (r : F_exp) → Finset (Fin (off r.val).length)
    let L_pick (T : PickTy) (r : F_exp) : List (Fin N × Fin N) :=
      ((List.finRange (off r.val).length).filter fun j ↦ decide (j ∈ T r)).map (off r.val).get
    let L_ext (T : PickTy) (r : F_exp) : List (Fin N × Fin N) :=
      if r.val ∈ S_cond then (L_pick T r).filter fun e ↦ !(e.1 = i_tup r.val ∨ e.2 = i_tup r.val)
      else L_pick T r
    let L_inc (T : PickTy) (r : F_exp) : List (Fin N × Fin N) :=
      if r.val ∈ S_cond then (L_pick T r).filter fun e ↦ e.1 = i_tup r.val ∨ e.2 = i_tup r.val
      else []
    let D1_fn (T : PickTy) : ℕ := ∑ r : F_exp, ((off r.val).length - (T r).card)
    let term (T : PickTy) (g : Fin N × Fin N → ℝ) : ℝ :=
      α ^ D1_fn T *
      ((F_exp.attach.toList.flatMap (L_ext T)).map fun e ↦ ‖hermOfCoord g e.1 e.2‖).prod *
      ∏ r : F_exp, ∫ g', ((L_inc T r).map fun e ↦ ‖hermOfCoord g' e.1 e.2‖).prod ∂(Measure.pi E.ν)
    have hpt_eq (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
        (∏ r ∈ F_exp, (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g)) =
          ∑ T : PickTy, term T g := by
      have hfac_eq (r : F_exp) :
          (if r.val ∈ S_cond then rowCondExpReal E (i_tup r.val) (P_r r.val) g else P_r r.val g) =
            ∑ Tr : Finset (Fin (off r.val).length),
              α ^ ((off r.val).length - Tr.card) *
              (((if r.val ∈ S_cond then
                  (((List.finRange (off r.val).length).filter fun j ↦ decide (j ∈ Tr)).map
                    (off r.val).get).filter fun e ↦ !(e.1 = i_tup r.val ∨ e.2 = i_tup r.val)
                else ((List.finRange (off r.val).length).filter fun j ↦ decide (j ∈ Tr)).map
                    (off r.val).get).map fun e ↦ ‖hermOfCoord g e.1 e.2‖).prod *
              ∫ g', ((if r.val ∈ S_cond then
                  (((List.finRange (off r.val).length).filter fun j ↦ decide (j ∈ Tr)).map
                    (off r.val).get).filter fun e ↦ e.1 = i_tup r.val ∨ e.2 = i_tup r.val
                else []).map fun e ↦ ‖hermOfCoord g' e.1 e.2‖).prod ∂(Measure.pi E.ν)) := by
        by_cases hrc : r.val ∈ S_cond
        · simp only [ite_eq_left hrc, hterm_eq r.val r.property g hg]
          refine Finset.sum_congr rfl fun Tr _ ↦ ?_
          congr 1
          have hrew : (fun g' ↦
              (((List.finRange (off r.val).length).filter fun j ↦ decide (j ∈ Tr)).map
                fun j ↦ ‖hermOfCoord g' ((off r.val).get j).1 ((off r.val).get j).2‖).prod) =
              fun g' ↦ ((((List.finRange (off r.val).length).filter fun j ↦ decide (j ∈ Tr)).map
                (off r.val).get).map fun e ↦ ‖hermOfCoord g' e.1 e.2‖).prod :=
            funext fun g' ↦ by rw [List.map_map]; rfl
          rw [hrew, rowCondExpReal_prod_hermNorm_eq]
        · simp only [ite_eq_right hrc, P_r, hlist_expand (off r.val) g, List.map_nil, List.prod_nil,
            integral_const, probReal_univ, smul_eq_mul, mul_one]
          refine Finset.sum_congr rfl fun Tr _ ↦ ?_
          rw [List.map_map]; rfl
      have hatt : (∏ r ∈ F_exp,
          (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g)) =
          ∏ r : F_exp,
            (if r.val ∈ S_cond then rowCondExpReal E (i_tup r.val)
                (P_r r.val) g else P_r r.val g) :=
        (Finset.prod_attach F_exp _).symm
      rw [hatt]
      simp_rw [hfac_eq]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      dsimp only [term, D1_fn, L_ext, L_inc, L_pick]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
      congr 1; congr 1
      have hflat : ((F_exp.attach.toList.flatMap (L_ext T)).map
          fun e ↦ ‖hermOfCoord g e.1 e.2‖).prod =
          ∏ r : F_exp, ((L_ext T r).map fun e ↦ ‖hermOfCoord g e.1 e.2‖).prod := by
        have hfl_prod : ∀ rs : List F_exp,
            ((rs.flatMap (L_ext T)).map fun e ↦ ‖hermOfCoord g e.1 e.2‖).prod =
              (rs.map fun r ↦ ((L_ext T r).map fun e ↦ ‖hermOfCoord g e.1 e.2‖).prod).prod := by
          intro rs; induction rs with
          | nil => simp
          | cons r tl ihr =>
            simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
              List.prod_cons, ihr]
        exact (hfl_prod F_exp.attach.toList).trans (list_prod_map_toList F_exp.attach _)
      exact hflat.symm
    have hterm_int (T : PickTy) : Integrable (term T) (Measure.pi E.ν) := by
      have hc : Continuous (fun g ↦ ((F_exp.attach.toList.flatMap (L_ext T)).map
          fun e ↦ ‖hermOfCoord g e.1 e.2‖).prod) := by
        induction (F_exp.attach.toList.flatMap (L_ext T)) with
        | nil => exact continuous_const
        | cons e tl ih =>
          simp only [List.map_cons, List.prod_cons]
          exact (continuous_norm_hermOfCoord e.1 e.2).mul ih
      have hne_ext : ∀ e ∈ F_exp.attach.toList.flatMap (L_ext T), e.1 ≠ e.2 := by
        intro e he
        rcases List.mem_flatMap.mp he with ⟨r, _, hre⟩
        have hlp : e ∈ L_pick T r := by
          dsimp only [L_ext] at hre; split_ifs at hre
          · exact (List.mem_filter.mp hre).1
          · exact hre
        rcases List.mem_map.mp hlp with ⟨j, _, rfl⟩
        exact hoff_ne r.val r.property _ (List.get_mem _ _)
      refine Integrable.of_bound
        ((continuous_const.mul hc).mul continuous_const).aestronglyMeasurable
        (|α ^ D1_fn T| * 3 ^ (F_exp.attach.toList.flatMap (L_ext T)).length *
          |∏ r : F_exp, ∫ g', ((L_inc T r).map fun e ↦ ‖hermOfCoord g' e.1 e.2‖).prod
            ∂(Measure.pi E.ν)|)
        ((ae_supportEvent E).mono fun g hg ↦ ?_)
      dsimp only [term]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
      rw [abs_of_nonneg (List.prod_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; exact norm_nonneg _)]
      generalize F_exp.attach.toList.flatMap (L_ext T) = L at hne_ext ⊢
      induction L with
      | nil => simp
      | cons e tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        exact mul_le_mul (norm_hermOfCoord_le_three_of_support E hg (hne_ext e List.mem_cons_self))
          (ih fun e' he' ↦ hne_ext e' (List.mem_cons_of_mem _ he'))
          (List.prod_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; exact norm_nonneg _)
          (by norm_num)
    have hsum_int : ∫ g, (∑ T : PickTy, term T g) ∂(Measure.pi E.ν) =
        ∑ T : PickTy, ∫ g, term T g ∂(Measure.pi E.ν) := by
      have hgen : ∀ s : Finset PickTy,
          Integrable (fun g ↦ ∑ T ∈ s, term T g) (Measure.pi E.ν) ∧
          ∫ g, (∑ T ∈ s, term T g) ∂(Measure.pi E.ν) =
            ∑ T ∈ s, ∫ g, term T g ∂(Measure.pi E.ν) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a t hat ih =>
          have hrew : (fun g ↦ ∑ T ∈ insert a t, term T g) =
              fun g ↦ term a g + ∑ T ∈ t, term T g := funext fun g ↦ Finset.sum_insert hat
          rw [hrew, Finset.sum_insert hat]
          exact ⟨(hterm_int a).add ih.1, by rw [integral_add (hterm_int a) ih.1, ih.2]⟩
      exact (hgen Finset.univ).2
    rw [integral_congr_ae ((ae_supportEvent E).mono fun g hg ↦ hpt_eq g hg), hsum_int]
    have hT_bd (T : PickTy) :
        ∫ g, term T g ∂(Measure.pi E.ν) ≤ (((M : ℝ) + 1) * C_H) ^ D * (Real.sqrt Ψ) ^ E_min := by
      dsimp only [term]
      rw [integral_mul_const, integral_const_mul]
      set L_out := F_exp.attach.toList.flatMap (L_ext T)
      set L_all := F_exp.attach.toList.flatMap (L_pick T)
      have hne_out : ∀ e ∈ L_out, e.1 ≠ e.2 := by
        intro e he; rcases List.mem_flatMap.mp he with ⟨r, _, hre⟩
        have hlp : e ∈ L_pick T r := by
          dsimp only [L_ext] at hre; split_ifs at hre
          · exact (List.mem_filter.mp hre).1
          · exact hre
        rcases List.mem_map.mp hlp with ⟨j, _, rfl⟩; exact hoff_ne r.val r.property _
            (List.get_mem _ _)
      have hne_inc (r : F_exp) : ∀ e ∈ L_inc T r, e.1 ≠ e.2 := by
        intro e he
        have hlp : e ∈ L_pick T r := by
          dsimp only [L_inc] at he; split_ifs at he
          · exact (List.mem_filter.mp he).1
          · exact absurd he List.not_mem_nil
        rcases List.mem_map.mp hlp with ⟨j, _, rfl⟩; exact hoff_ne r.val r.property _
            (List.get_mem _ _)
      have h_out := integral_prod_hermNorm_sqrt_le E hΨ_pos hN_Ψ hb_sq L_out hne_out
      have h_inc (r : F_exp) :=
        integral_prod_hermNorm_sqrt_le E hΨ_pos hN_Ψ hb_sq (L_inc T r) (hne_inc r)
      have hprod_inc : ∏ r : F_exp, ∫ g', ((L_inc T r).map fun e ↦ ‖hermOfCoord g' e.1 e.2‖).prod
            ∂(Measure.pi E.ν) ≤
          C_H ^ (∑ r : F_exp, (L_inc T r).length) *
            (Real.sqrt Ψ) ^ (∑ r : F_exp, edgeExp (L_inc T r)) := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀
          (fun r _ ↦ integral_nonneg fun _ ↦ List.prod_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; exact norm_nonneg _)
          fun r _ ↦ h_inc r
      have hperm_one (r : F_exp) : (L_ext T r ++ L_inc T r).Perm (L_pick T r) := by
        dsimp only [L_ext, L_inc]; split_ifs
        · exact perm_filter_not_append_filter
            (fun e : Fin N × Fin N ↦ decide (e.1 = i_tup r.val ∨ e.2 = i_tup r.val)) (L_pick T r)
        · simp
      have hperm_all : (L_out ++ F_exp.attach.toList.flatMap (L_inc T)).Perm L_all := by
        dsimp only [L_out, L_all]
        generalize F_exp.attach.toList = rs
        induction rs with
        | nil => simp
        | cons r tl ih =>
          simp only [List.flatMap_cons]
          have h1 : List.Perm
              ((L_ext T r ++ tl.flatMap (L_ext T)) ++ (L_inc T r ++ tl.flatMap (L_inc T)))
              ((L_ext T r ++ L_inc T r) ++ (tl.flatMap (L_ext T) ++ tl.flatMap (L_inc T))) := by
            simp only [List.append_assoc]
            refine List.Perm.append_left _ ?_
            exact (List.perm_append_comm).trans (by
              rw [List.append_assoc]
              exact List.Perm.append_left _ List.perm_append_comm)
          exact h1.trans ((hperm_one r).append ih)
      have hlen_sum : L_out.length + ∑ r : F_exp, (L_inc T r).length = L_all.length := by
        have h1 : (F_exp.attach.toList.flatMap (L_inc T)).length =
            ∑ r : F_exp, (L_inc T r).length := by
          rw [List.length_flatMap]; exact list_sum_map_toList F_exp.attach _
        rw [← h1, ← List.length_append, hperm_all.length_eq]
      have hedge_le : edgeExp L_all ≤ edgeExp L_out + ∑ r : F_exp, edgeExp (L_inc T r) := by
        rw [← edgeExp_perm hperm_all]
        refine (edgeExp_append_le _ _).trans (Nat.add_le_add_left ?_ _)
        have hfl_edge : ∀ L' : List F_exp,
            edgeExp (L'.flatMap (L_inc T)) ≤ (L'.map fun r ↦ edgeExp (L_inc T r)).sum := by
          intro L'; induction L' with
          | nil => simp [edgeExp_nil]
          | cons r tl ihl =>
            simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
            exact (edgeExp_append_le _ _).trans (Nat.add_le_add_left ihl _)
        exact (hfl_edge F_exp.attach.toList).trans_eq (list_sum_map_toList F_exp.attach _)
      let slots : List (Fin M × Fin N × Fin N) :=
        F_exp.attach.toList.flatMap fun r ↦ (off r.val).map fun e ↦ (r.val, e)
      have hEmin_T : E_min ≤ 2 * D1_fn T + edgeExp L_all := by
        let tagged : List (Bool × (Fin M × Fin N × Fin N)) :=
          F_exp.attach.toList.flatMap fun r ↦
            (List.finRange (off r.val).length).map fun j ↦
              (decide (j ∈ T r), (r.val, (off r.val).get j))
        have htag_snd : tagged.map Prod.snd = slots := by
          dsimp only [tagged, slots]
          rw [List.map_flatMap]
          refine congrArg List.flatten (List.map_congr_left fun r _ ↦ ?_)
          rw [List.map_map]
          conv_rhs => rw [← List.map_get_finRange (off r.val), List.map_map]
          rfl
        have hlen_tag : tagged.length = slots.length := by rw [← htag_snd, List.length_map]
        let pick : Fin slots.length → Bool := fun j ↦ (tagged.get (j.cast hlen_tag.symm)).1
        have hD1_eq : (Finset.univ.filter fun j : Fin slots.length ↦ pick j = false).card =
            D1_fn T := by
          have hcnt : (Finset.univ.filter fun j : Fin slots.length ↦ pick j = false).card =
              tagged.countP fun p ↦ decide (p.1 = false) := by
            have hfin : tagged = (List.finRange tagged.length).map tagged.get :=
              (List.map_get_finRange tagged).symm
            conv_rhs => rw [hfin, List.countP_map, List.countP_eq_length_filter]
            have hnd : ((List.finRange tagged.length).filter
                ((fun p : Bool × _ ↦ decide (p.1 = false)) ∘ tagged.get)).Nodup :=
              (List.nodup_finRange _).filter _
            rw [← List.toFinset_card_of_nodup hnd]
            refine Finset.card_bij (fun j _ ↦ j.cast hlen_tag.symm)
              (fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                simp [pick] at hj; simp [hj])
              (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun k hk ↦ ⟨k.cast hlen_tag, by
                simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                  Function.comp_apply, decide_eq_true_eq] at hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, pick, Fin.cast_cast,
                  Fin.cast_refl, id_eq]
                exact hk, by ext; simp⟩)
          rw [hcnt]; dsimp only [tagged, D1_fn]
          rw [List.countP_flatMap, list_sum_map_toList F_exp.attach]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [List.countP_map, List.countP_eq_length_filter]
          have hnd : ((List.finRange (off r.val).length).filter
              ((fun p : Bool × _ ↦ decide (p.1 = false)) ∘ fun j ↦
                (decide (j ∈ T r), (r.val, (off r.val).get j)))).Nodup :=
            (List.nodup_finRange _).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          have hset : ((List.finRange (off r.val).length).filter
              ((fun p : Bool × _ ↦ decide (p.1 = false)) ∘ fun j ↦
                (decide (j ∈ T r), (r.val, (off r.val).get j)))).toFinset = (T r)ᶜ := by
            ext j; simp
          rw [hset, Finset.card_compl, Fintype.card_fin]
        have hlist_eq : ((List.finRange slots.length).filter fun j ↦ pick j = true).map
            (fun j ↦ (slots.get j).2) = L_all := by
          have h1 : ((List.finRange slots.length).filter fun j ↦ pick j = true).map
              (fun j ↦ (slots.get j).2) =
              (tagged.filter fun p ↦ p.1 = true).map fun p ↦ p.2.2 := by
            have hfin : tagged = (List.finRange tagged.length).map tagged.get :=
              (List.map_get_finRange tagged).symm
            conv_rhs => rw [hfin, List.filter_map, List.map_map]
            have hcast : List.finRange tagged.length =
                (List.finRange slots.length).map (Fin.cast hlen_tag.symm) := by
              apply List.ext_get (by simp [hlen_tag])
              intro n h1 h2; simp
            rw [hcast, List.filter_map, List.map_map]
            have hf : (List.finRange slots.length).filter (fun j ↦ decide (pick j = true)) =
                (List.finRange slots.length).filter
                  (((fun p : Bool × _ ↦ decide (p.1 = true)) ∘ tagged.get) ∘
                    Fin.cast hlen_tag.symm) :=
              List.filter_congr fun j _ ↦ rfl
            rw [hf]; refine List.map_congr_left fun j _ ↦ ?_
            have hval : slots[j.val] =
                (tagged.map Prod.snd)[j.val]'(by rw [htag_snd]; exact j.isLt) := by
              congr 1; exact htag_snd.symm
            simp only [List.getElem_map] at hval
            simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_cast]
            exact congrArg Prod.snd hval
          rw [h1]; dsimp only [tagged, L_all, L_pick]
          rw [List.filter_flatMap, List.map_flatMap]
          refine congrArg List.flatten (List.map_congr_left fun r _ ↦ ?_)
          rw [List.filter_map, List.map_map]
          have hfc : (List.finRange (off r.val).length).filter
              ((fun p : Bool × _ ↦ decide (p.1 = true)) ∘
                fun j ↦ (decide (j ∈ T r), (r.val, (off r.val).get j))) =
              (List.finRange (off r.val).length).filter fun j ↦ decide (j ∈ T r) :=
            List.filter_congr fun j _ ↦ by simp
          rw [hfc]; rfl
        have hmin := hexp_min slots rfl pick
        rwa [hD1_eq, hlist_eq] at hmin
      have hD_split : D1_fn T + L_all.length = D := by
        have hL_all_len : L_all.length = ∑ r : F_exp, (T r).card := by
          dsimp only [L_all, L_pick]
          rw [List.length_flatMap, list_sum_map_toList F_exp.attach]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [List.length_map]
          have hnd : ((List.finRange (off r.val).length).filter fun j ↦ decide (j ∈ T r)).Nodup :=
            (List.nodup_finRange _).filter _
          rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext j; simp
        dsimp only [D1_fn, D]
        rw [hL_all_len, ← Finset.sum_add_distrib, ← Finset.sum_attach F_exp]
        refine Finset.sum_congr rfl fun r _ ↦
          Nat.sub_add_cancel (by simpa using Finset.card_le_univ (T r))
      have hα_bd : α ^ D1_fn T ≤ ((M : ℝ) + 1) ^ D1_fn T * (Real.sqrt Ψ) ^ (2 * D1_fn T) := by
        rw [hα_eq, mul_pow, pow_mul, Real.sq_sqrt hΨ_pos.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΦ_pos.le hΦ_Ψ _) (by positivity)
      have hcoef_le : ((M : ℝ) + 1) ^ D1_fn T * C_H ^ L_all.length ≤ (((M : ℝ) + 1) * C_H) ^ D := by
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_right₀ hM1 (by omega)) (pow_le_pow_right₀ hCH1 (by omega))
          (by positivity) (by positivity)
      set E_tot := 2 * D1_fn T + (edgeExp L_out + ∑ r : F_exp, edgeExp (L_inc T r))
      have hpow_le : (Real.sqrt Ψ) ^ E_tot ≤ (Real.sqrt Ψ) ^ E_min :=
        pow_le_pow_of_le_one hsqΨ_nn hsqΨ_le1 (hEmin_T.trans (Nat.add_le_add_left hedge_le _))
      have hIout_nn : 0 ≤ ∫ g, (L_out.map fun e ↦ ‖hermOfCoord g e.1 e.2‖).prod ∂(Measure.pi E.ν) :=
        integral_nonneg fun _ ↦ List.prod_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; exact norm_nonneg _
      have hIinc_nn : 0 ≤ ∏ r : F_exp,
          ∫ g', ((L_inc T r).map fun e ↦ ‖hermOfCoord g' e.1 e.2‖).prod ∂(Measure.pi E.ν) :=
        Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ List.prod_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; exact norm_nonneg _
      calc α ^ D1_fn T *
              (∫ g, (L_out.map fun e ↦ ‖hermOfCoord g e.1 e.2‖).prod ∂(Measure.pi E.ν)) *
              ∏ r : F_exp, ∫ g', ((L_inc T r).map fun e ↦ ‖hermOfCoord g' e.1 e.2‖).prod
                ∂(Measure.pi E.ν)
          ≤ (((M : ℝ) + 1) ^ D1_fn T * (Real.sqrt Ψ) ^ (2 * D1_fn T)) *
              (C_H ^ L_out.length * (Real.sqrt Ψ) ^ edgeExp L_out) *
              (C_H ^ (∑ r : F_exp, (L_inc T r).length) *
                (Real.sqrt Ψ) ^ (∑ r : F_exp, edgeExp (L_inc T r))) :=
            mul_le_mul (mul_le_mul hα_bd h_out hIout_nn (by positivity)) hprod_inc hIinc_nn
              (by positivity)
        _ = ((M : ℝ) + 1) ^ D1_fn T * C_H ^ (L_out.length + ∑ r : F_exp, (L_inc T r).length) *
              (Real.sqrt Ψ) ^ E_tot := by
            dsimp only [E_tot]; rw [pow_add, pow_add, pow_add]; ring
        _ = ((M : ℝ) + 1) ^ D1_fn T * C_H ^ L_all.length * (Real.sqrt Ψ) ^ E_tot := by
            rw [hlen_sum]
        _ ≤ (((M : ℝ) + 1) * C_H) ^ D * (Real.sqrt Ψ) ^ E_min :=
            mul_le_mul hcoef_le hpow_le (by positivity) (by positivity)
    have hcard_T : Fintype.card PickTy = 2 ^ D := by
      dsimp only [PickTy, D]
      rw [Fintype.card_pi]
      simp only [Fintype.card_finset, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
      congr 1; exact Finset.sum_attach F_exp (fun r ↦ (off r).length)
    calc ∑ T : PickTy, ∫ g, term T g ∂(Measure.pi E.ν)
        ≤ ∑ _T : PickTy, (((M : ℝ) + 1) * C_H) ^ D * (Real.sqrt Ψ) ^ E_min :=
          Finset.sum_le_sum fun T _ ↦ hT_bd T
      _ = (2 : ℝ) ^ D * (((M : ℝ) + 1) * C_H) ^ D * (Real.sqrt Ψ) ^ E_min := by
          rw [Finset.sum_const, Finset.card_univ, hcard_T, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat, mul_assoc]
      _ = (2 * ((M : ℝ) + 1) * C_H) ^ D * (Real.sqrt Ψ) ^ E_min := by
          rw [← mul_pow]; ring_nf
  rw [integral_congr_ae (.of_forall hprod_sum)]
  have hsum_S : ∫ g, (∑ S_cond ∈ F_exp.powerset, ∏ r ∈ F_exp,
      (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g)) ∂(Measure.pi E.ν) =
      ∑ S_cond ∈ F_exp.powerset, ∫ g, (∏ r ∈ F_exp,
        (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g))
          ∂(Measure.pi E.ν) := by
    have hgen : ∀ s : Finset (Finset (Fin M)),
        Integrable (fun g ↦ ∑ S_cond ∈ s, ∏ r ∈ F_exp,
          (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g)) (Measure.pi E.ν) ∧
        ∫ g, (∑ S_cond ∈ s, ∏ r ∈ F_exp,
          (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g))
            ∂(Measure.pi E.ν) =
        ∑ S_cond ∈ s, ∫ g, (∏ r ∈ F_exp,
          (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g))
            ∂(Measure.pi E.ν) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        have ha_i := (hcond_bd a).1
        have hrew : (fun g ↦ ∑ S_cond ∈ insert a t, ∏ r ∈ F_exp,
            (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g)) =
            fun g ↦ (∏ r ∈ F_exp,
              (if r ∈ a then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g)) +
              ∑ S_cond ∈ t, ∏ r ∈ F_exp,
                (if r ∈ S_cond then rowCondExpReal E (i_tup r) (P_r r) g else P_r r g) :=
          funext fun g ↦ Finset.sum_insert hat
        rw [hrew, Finset.sum_insert hat]
        exact ⟨ha_i.add ih.1, by rw [integral_add ha_i ih.1, ih.2]⟩
    exact (hgen F_exp.powerset).2
  rw [hsum_S]
  calc _ ≤ ∑ _S ∈ F_exp.powerset, (2 * ((M : ℝ) + 1) * C_H) ^ D * (Real.sqrt Ψ) ^ E_min :=
        Finset.sum_le_sum fun S_cond _ ↦ (hcond_bd S_cond).2
    _ = (2 : ℝ) ^ F_exp.card * (2 * ((M : ℝ) + 1) * C_H) ^ D * (Real.sqrt Ψ) ^ E_min := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring

end

end

end ProbabilityTheory
