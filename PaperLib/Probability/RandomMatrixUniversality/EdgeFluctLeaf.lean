module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeFluctSurrogate
public import PaperLib.Probability.RandomMatrixUniversality.EdgeFluctExpand

/-!
# Single-Leaf Integral Bounds for Fluctuation Averaging (`EdgeFluctLeaf`)

Proves the standalone single-leaf integral bound `norm_integral_leaf_le` used by `EdgeFluctAvg`:

* `integral_leaf_eq_zero_of_lonely_indep`: vanishing leaf when some lonely vertex `k ∈ L_lon`
  is syntactically independent of all other factors.
* `norm_evalBody_le_surrogate_of_good`: on the good event `Ω`, every expanded factor body is
  dominated by `(60 * z.re) * 640 ^ (off.length) * ∏ (α + ‖H_{ab}‖)`.
* `integral_good_surrogate_prod_le`: bounds `∫ ∏ G_r` in both the capped (`8p ≤ stateDeg σ`)
  and touched (`∀ k ∈ L_lon, ...`) cases via `integral_expanded_surrogate_le` and
  `handshaking_capped_bound`.
* `norm_integral_leaf_le`: combines the good-event bound and the bad-event telescoping error.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open PaperLib.Probability.RandomMatrixUniversality
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

noncomputable section

private theorem list_sum_map_toList' {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (f : α → β) : (s.toList.map f).sum = ∑ x ∈ s, f x := by
  classical
  have h : s.toList.toFinset = s := by ext x; simp
  rw [← List.sum_toFinset _ s.nodup_toList, h]

/-- Off-diagonal endpoint list of a `GueResFac`. -/
private def offPairs {N : ℕ} : GueResFac N → List (Fin N × Fin N)
  | .unexp _ => []
  | .exp o _ _ => o.map fun e ↦ (e.1, e.2.1)

private theorem offPairs_length {N : ℕ} (F : GueResFac N) : (offPairs F).length = F.deg := by
  cases F <;> simp [offPairs]

/-- Vanishing leaf lemma: if some lonely vertex `k` is independent of all other factors,
then the product integral vanishes. -/
private theorem integral_leaf_eq_zero_of_lonely_indep {N M : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hz : 0 < z.im)
    (i_tup : Fin M → Fin N) (conj : Fin M → Bool) (σ : Fin M → GueResFac N)
    (hwf : ∀ r, (σ r).WellFormed (Finset.univ.image i_tup) (i_tup r))
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hbody_bd : ∀ r, ∀ g ∈ supportEvent E, ‖(σ r).evalBody E z (i_tup r) g‖ ≤ B)
    (heval_sm : ∀ r, StronglyMeasurable ((σ r).eval E z (i_tup r) (conj r)))
    (heval_bd : ∀ r, ∀ g ∈ supportEvent E, ‖(σ r).eval E z (i_tup r) (conj r) g‖ ≤ 2 * B)
    (k : Fin N) (hk1 : (Finset.univ.filter fun r : Fin M ↦ i_tup r = k).card = 1)
    (hk_ind : ∀ r : Fin M, i_tup r ≠ k → (σ r).indepOf k) :
    ∫ g, (∏ r : Fin M, (σ r).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν) = 0 := by
  classical
  let _ := E.hν_prob
  obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hk1
  have hr₀_i : i_tup r₀ = k := by
    have : r₀ ∈ Finset.univ.filter fun r : Fin M ↦ i_tup r = k := by rw [hr₀_eq]; simp
    exact (Finset.mem_filter.mp this).2
  let H : (Fin N × Fin N → ℝ) → ℂ := fun g ↦
    ∏ r ∈ Finset.univ.erase r₀, (σ r).eval E z (i_tup r) (conj r) g
  have hH_ind : IndepOfVertex k H := by
    rw [indepOfVertex_def]; intro g g' heq
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hne : i_tup r ≠ k := fun h ↦ by
      have : r ∈ Finset.univ.filter fun r' : Fin M ↦ i_tup r' = k := by simp [h]
      rw [hr₀_eq, Finset.mem_singleton] at this
      exact (Finset.mem_erase.mp hr).1 this
    exact (indepOfVertex_def k _).mp
      (indepOfVertex_eval_of_indepOf E z (i_tup r) k (conj r) (hk_ind r hne)) g g' heq
  have hH_sm : StronglyMeasurable H :=
    Finset.stronglyMeasurable_fun_prod _ fun r _ ↦ heval_sm r
  have hH_bd (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
      ‖H g‖ ≤ (2 * B) ^ (Finset.univ.erase r₀).card := by
    dsimp only [H]; rw [norm_prod]
    calc ∏ r ∈ Finset.univ.erase r₀, ‖(σ r).eval E z (i_tup r) (conj r) g‖
        ≤ ∏ _r ∈ Finset.univ.erase r₀, (2 * B) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun r _ ↦ heval_bd r g hg)
      _ = (2 * B) ^ (Finset.univ.erase r₀).card := Finset.prod_const _
  let f : (Fin N × Fin N → ℝ) → ℂ := (σ r₀).evalBody E z k
  have hf_sm : StronglyMeasurable f :=
    (continuous_evalBody E hz (hr₀_i ▸ hwf r₀)).stronglyMeasurable
  have hf_bd (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) : ‖f g‖ ≤ B := by
    simpa only [f, ← hr₀_i] using hbody_bd r₀ g hg
  have hce_sm : StronglyMeasurable (rowCondExp E k f) := stronglyMeasurable_rowCondExp E k hf_sm
  have hce_bd (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
      ‖rowCondExp E k f g‖ ≤ B :=
    (norm_rowCondExp_le_rowCondExpReal E k f g).trans
      (rowCondExpReal_le_const_of_support E k hB_nn hf_sm.norm
        (fun g' hg' ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact hf_bd g' hg') hg)
  have hrew : (fun g ↦ ∏ r : Fin M, (σ r).eval E z (i_tup r) (conj r) g) =
      fun g ↦ (σ r₀).eval E z k (conj r₀) g * H g :=
    funext fun g ↦ by rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), hr₀_i]
  rw [hrew]
  have heval_r₀ (g : Fin N × Fin N → ℝ) :
      (σ r₀).eval E z k (conj r₀) g =
        if conj r₀ then star (rowFluct E k f g) else rowFluct E k f g :=
    GueResFac.eval_def E z k (conj r₀) (σ r₀) g
  simp_rw [heval_r₀]
  by_cases hc : conj r₀ = true
  · simp only [ite_eq_left hc]
    have hconj_int : ∫ g, (star (rowFluct E k f g) * H g) ∂(Measure.pi E.ν) =
        star (∫ g, (rowFluct E k f g * star (H g)) ∂(Measure.pi E.ν)) := by
      simp_rw [Complex.star_def]
      rw [← integral_conj]
      refine integral_congr_ae (.of_forall fun g ↦ ?_); simp
    rw [hconj_int]
    have hHstar_ind : IndepOfVertex k (fun g ↦ star (H g)) := by
      rw [indepOfVertex_def]; intro g g' heq
      exact congrArg star ((indepOfVertex_def k H).mp hH_ind g g' heq)
    have hHstar_sm : StronglyMeasurable (fun g ↦ star (H g)) :=
      Complex.conjCLE.continuous.comp_stronglyMeasurable hH_sm
    have hfH : Integrable (fun g ↦ f g * star (H g)) (Measure.pi E.ν) :=
      Integrable.of_bound (hf_sm.fun_mul hHstar_sm).aestronglyMeasurable
        (B * (2 * B) ^ (Finset.univ.erase r₀).card)
        ((ae_supportEvent E).mono fun g hg ↦ by
          rw [norm_mul, norm_star]
          exact mul_le_mul (hf_bd g hg) (hH_bd g hg) (norm_nonneg _) hB_nn)
    have hceH : Integrable (fun g ↦ rowCondExp E k f g * star (H g)) (Measure.pi E.ν) :=
      Integrable.of_bound (hce_sm.fun_mul hHstar_sm).aestronglyMeasurable
        (B * (2 * B) ^ (Finset.univ.erase r₀).card)
        ((ae_supportEvent E).mono fun g hg ↦ by
          rw [norm_mul, norm_star]
          exact mul_le_mul (hce_bd g hg) (hH_bd g hg) (norm_nonneg _) hB_nn)
    rw [integral_rowFluct_mul_eq_zero E k hfH hceH hHstar_ind]; simp
  · simp only [ite_eq_right hc]
    have hfH : Integrable (fun g ↦ f g * H g) (Measure.pi E.ν) :=
      Integrable.of_bound (hf_sm.fun_mul hH_sm).aestronglyMeasurable
        (B * (2 * B) ^ (Finset.univ.erase r₀).card)
        ((ae_supportEvent E).mono fun g hg ↦ by
          rw [norm_mul]
          exact mul_le_mul (hf_bd g hg) (hH_bd g hg) (norm_nonneg _) hB_nn)
    have hceH : Integrable (fun g ↦ rowCondExp E k f g * H g) (Measure.pi E.ν) :=
      Integrable.of_bound (hce_sm.fun_mul hH_sm).aestronglyMeasurable
        (B * (2 * B) ^ (Finset.univ.erase r₀).card)
        ((ae_supportEvent E).mono fun g hg ↦ by
          rw [norm_mul]
          exact mul_le_mul (hce_bd g hg) (hH_bd g hg) (norm_nonneg _) hB_nn)
    exact integral_rowFluct_mul_eq_zero E k hfH hceH hH_ind

/-- On the good event `Ω`, every expanded factor body is bounded by the surrogate `H_r`. -/
private theorem norm_evalBody_le_surrogate_of_good {N M : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ}
    (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    {Φ_rem : ℝ} (hΦ_nn : 0 ≤ Φ_rem)
    (hsmall : ((M : ℝ) + 1) ^ 2 * (4096 * (Φ_rem + 3 * (N : ℝ) ^ (-stage2OffExp ε))) ≤ 1 / 300)
    (hb2 : 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Φ_rem)
    {g : Fin N × Fin N → ℝ} (hg : g ∈ supportEvent E) (hB : ‖E.blockTotal g‖ ≤ 1 / 8)
    (hclose : ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50)
    (hoff : ∀ a b : Fin N, a ∉ blockVerts E.T → b ∉ blockVerts E.T → a ≠ b →
      ‖E.res g z a b‖ ≤ (16 / z.re ^ 2) * (Φ_rem + ‖hermOfCoord g a b‖))
    {S : Finset (Fin N)} (hS_sub : S ⊆ (blockVerts E.T)ᶜ) (hS_card : S.card ≤ M)
    {i : Fin N} {F : GueResFac N} (hwf : F.WellFormed S i) (hpos : 0 < F.deg) :
    ‖F.evalBody E z i g‖ ≤
      (60 * z.re) * (640 : ℝ) ^ (offPairs F).length *
        ((offPairs F).map fun e ↦ ((M : ℝ) + 1) * Φ_rem + ‖hermOfCoord g e.1 e.2‖).prod := by
  have hzre_pos : 0 < z.re := by linarith
  have hsc := minorRes_scaled_bounds E hg hB hre hz hz2 hclose hΦ_nn hoff hsmall hb2
  let α : ℝ := ((M : ℝ) + 1) * Φ_rem
  cases F with
  | unexp V => simp at hpos
  | exp o d s =>
    have hwf_r := (GueResFac.wellFormed_exp_iff S i o d s).mp hwf
    rw [GueResFac.evalBody_exp]
    dsimp only [offPairs]
    have hsgn : ‖if s then (-1 : ℂ) else 1‖ = 1 := by cases s <;> simp
    rw [norm_mul, norm_mul, hsgn, one_mul]
    have ho_bd : ‖(o.map fun e ↦ gMinRes E g z e.2.2 e.1 e.2.1).prod‖ ≤
        (16 / z.re ^ 2) ^ o.length *
          ((o.map fun e ↦ (e.1, e.2.1)).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod := by
      have ho_wf := hwf_r.2.2.1
      clear hwf hwf_r hpos
      induction o with
      | nil => simp
      | cons e tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
        have he := ho_wf e List.mem_cons_self
        have hU_sub : e.2.2 ⊆ (blockVerts E.T)ᶜ := he.2.2.2.1.trans hS_sub
        have hU_card : e.2.2.card ≤ M := (Finset.card_le_card he.2.2.2.1).trans hS_card
        have h1 := (hsc e.2.2 hU_sub hU_card).2 e.1 e.2.1
          (Finset.mem_compl.mp (hS_sub he.2.1)) (Finset.mem_compl.mp (hS_sub he.2.2.1))
          he.1 he.2.2.2.2.1 he.2.2.2.2.2
        have hle_α : ((e.2.2.card : ℝ) + 1) * Φ_rem ≤ α :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hU_card 1) hΦ_nn
        have he_le : ‖gMinRes E g z e.2.2 e.1 e.2.1‖ ≤
            (16 / z.re ^ 2) * (α + ‖hermOfCoord g e.1 e.2.1‖) :=
          h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have htl := ih fun q hq ↦ ho_wf q (List.mem_cons_of_mem _ hq)
        calc ‖gMinRes E g z e.2.2 e.1 e.2.1‖ *
              ‖(tl.map fun e ↦ gMinRes E g z e.2.2 e.1 e.2.1).prod‖
            ≤ ((16 / z.re ^ 2) * (α + ‖hermOfCoord g e.1 e.2.1‖)) *
              ((16 / z.re ^ 2) ^ tl.length *
                ((tl.map fun e ↦ (e.1, e.2.1)).map
                  fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod) :=
              mul_le_mul he_le htl (norm_nonneg _) (by positivity)
          _ = _ := by ring
    have hd_bd : ‖(d.map fun q ↦ (gMinRes E g z q.2 q.1 q.1)⁻¹).prod‖ ≤
        (60 * z.re) ^ (o.length + 1) := by
      rw [← hwf_r.2.1]
      have hd_wf := hwf_r.2.2.2.1
      clear hwf hwf_r hpos ho_bd
      induction d with
      | nil => simp
      | cons q tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
        have hq := hd_wf q List.mem_cons_self
        have hW_sub : q.2 ⊆ (blockVerts E.T)ᶜ := hq.2.1.trans hS_sub
        have hW_card : q.2.card ≤ M := (Finset.card_le_card hq.2.1).trans hS_card
        have h1 := ((hsc q.2 hW_sub hW_card).1 q.1
          (Finset.mem_compl.mp (hS_sub hq.1)) hq.2.2).2
        exact mul_le_mul h1 (ih fun q' hq' ↦ hd_wf q' (List.mem_cons_of_mem _ hq'))
          (norm_nonneg _) (by positivity)
    have hratio : (16 / z.re ^ 2) * (60 * z.re) ≤ 640 := by
      have h1 : (16 / z.re ^ 2) * (60 * z.re) = 960 / z.re := by field_simp [hzre_pos.ne']; ring
      rw [h1, div_le_iff₀ hzre_pos]; linarith
    have hpow_rat : (16 / z.re ^ 2) ^ o.length * (60 * z.re) ^ (o.length + 1) ≤
        (60 * z.re) * (640 : ℝ) ^ o.length := by
      calc (16 / z.re ^ 2) ^ o.length * (60 * z.re) ^ (o.length + 1)
          = (60 * z.re) * ((16 / z.re ^ 2) ^ o.length * (60 * z.re) ^ o.length) := by
            rw [pow_succ (60 * z.re)]; ring
        _ = (60 * z.re) * ((16 / z.re ^ 2) * (60 * z.re)) ^ o.length := by rw [← mul_pow]
        _ ≤ (60 * z.re) * (640 : ℝ) ^ o.length :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by linarith)
    have ho_prod_nn :
        0 ≤ ((o.map fun e ↦ (e.1, e.2.1)).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod :=
      List.prod_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; positivity
    simp only [List.length_map]
    calc _ ≤ ((16 / z.re ^ 2) ^ o.length *
              ((o.map fun e ↦ (e.1, e.2.1)).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod) *
            (60 * z.re) ^ (o.length + 1) :=
          mul_le_mul ho_bd hd_bd (norm_nonneg _) (mul_nonneg (by positivity) ho_prod_nn)
      _ = ((16 / z.re ^ 2) ^ o.length * (60 * z.re) ^ (o.length + 1)) *
            ((o.map fun e ↦ (e.1, e.2.1)).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod := by ring
      _ ≤ (60 * z.re) * 640 ^ o.length *
            ((o.map fun e ↦ (e.1, e.2.1)).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod :=
          mul_le_mul_of_nonneg_right hpow_rat ho_prod_nn

/-- Bounds the good-event surrogate integral `∫ ∏ G_r` in both the capped and touched cases. -/
private theorem integral_good_surrogate_prod_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ} (hre : 3 / 2 ≤ z.re)
    {p : ℕ} {Φ_rem Φ_Z : ℝ} (hΦ_pos : 0 < Φ_rem) (hΦ_le : Φ_rem ≤ Φ_Z) (hΦZ_le1 : Φ_Z ≤ 1)
    (hb2 : 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Φ_rem)
    (i_tup : Fin (2 * p) → Fin N) (L_lon : Finset (Fin N))
    (σ : Fin (2 * p) → GueResFac N)
    (hwf : ∀ r, (σ r).WellFormed (Finset.univ.image i_tup) (i_tup r))
    (hdeg : stateDeg σ ≤ 8 * p + 1)
    (hvan : ¬ ∃ k ∈ L_lon, ∀ r : Fin (2 * p), i_tup r ≠ k → (σ r).indepOf k)
    (hleaf : 8 * p ≤ stateDeg σ ∨
      ∀ k ∈ L_lon, ∀ r : Fin (2 * p), k ≠ i_tup r →
        (σ r).indepOf k ∨ 2 ≤ (σ r).incCount k) :
    let Ψ : ℝ := max Φ_Z (1 / Real.sqrt N)
    let C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
    let C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
    let C_leaf : ℝ :=
      C_U ^ (2 * p) * (60 * z.re) ^ (2 * p) * (2 : ℝ) ^ (2 * p) *
        ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))
    let F_exp : Finset (Fin (2 * p)) := Finset.univ.filter fun r ↦ 0 < (σ r).deg
    let α : ℝ := (((2 * p : ℕ) : ℝ) + 1) * Φ_rem
    let P_r (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) : ℝ :=
      ((offPairs (σ r)).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod
    let H_r (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) : ℝ :=
      (60 * z.re) * (640 : ℝ) ^ (offPairs (σ r)).length * P_r r g
    let G_r (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) : ℝ :=
      if r ∈ F_exp then H_r r g + rowCondExpReal E (i_tup r) (H_r r) g else C_U * Φ_Z
    ∫ g, (∏ r : Fin (2 * p), G_r r g) ∂(Measure.pi E.ν) ≤
      C_leaf * max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + L_lon.card)) := by
  classical
  let _ := E.hν_prob
  dsimp only
  set Ψ : ℝ := max Φ_Z (1 / Real.sqrt N)
  set C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
  set C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
  set C_leaf : ℝ :=
    C_U ^ (2 * p) * (60 * z.re) ^ (2 * p) * (2 : ℝ) ^ (2 * p) *
      ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))
  set F_exp : Finset (Fin (2 * p)) := Finset.univ.filter fun r ↦ 0 < (σ r).deg
  set α : ℝ := (((2 * p : ℕ) : ℝ) + 1) * Φ_rem
  set off : Fin (2 * p) → List (Fin N × Fin N) := fun r ↦ offPairs (σ r)
  set P_r : Fin (2 * p) → (Fin N × Fin N → ℝ) → ℝ := fun r g ↦
    ((off r).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod
  set H_r : Fin (2 * p) → (Fin N × Fin N → ℝ) → ℝ := fun r g ↦
    (60 * z.re) * (640 : ℝ) ^ (off r).length * P_r r g
  set G_r : Fin (2 * p) → (Fin N × Fin N → ℝ) → ℝ := fun r g ↦
    if r ∈ F_exp then H_r r g + rowCondExpReal E (i_tup r) (H_r r) g else C_U * Φ_Z
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast E.hN
  have hΦZ_pos : 0 < Φ_Z := lt_of_lt_of_le hΦ_pos hΦ_le
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le hΦZ_pos (le_max_left _ _)
  have hΨ_le1 : Ψ ≤ 1 :=
    max_le hΦZ_le1 (div_le_one_of_le₀ (Real.one_le_sqrt.mpr hN1) (by positivity))
  have hΦZ_Ψ : Φ_Z ≤ Ψ := le_max_left _ _
  have hΦrem_Ψ : Φ_rem ≤ Ψ := hΦ_le.trans hΦZ_Ψ
  have hN_Ψ : 1 / Real.sqrt N ≤ Ψ := le_max_right _ _
  have hb_sq : (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Ψ := by
    have : (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Φ_rem := by
      nlinarith [sq_nonneg (3 * (N : ℝ) ^ (-stage2OffExp ε))]
    exact this.trans hΦrem_Ψ
  have hCU1 : 1 ≤ C_U := by
    dsimp only [C_U]; have h1 : 0 ≤ (2 * (p : ℝ)) * (70000 + 18 * C_v) := by
      have := E.hC_v; positivity
    linarith [E.hC_M]
  have hCH1 : 1 ≤ C_H := le_max_left _ _
  have h60z : 1 ≤ 60 * z.re := by linarith
  have hD_eq : ∑ r ∈ F_exp, (off r).length = stateDeg σ := by
    simp_rw [off, offPairs_length]; rw [stateDeg_def]
    exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by
      simp only [F_exp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hr
      exact hr
  have hoff_ne : ∀ r ∈ F_exp, ∀ e ∈ off r, e.1 ≠ e.2 := by
    intro r _ e he
    cases hσ : σ r with
    | unexp V => simp [off, offPairs, hσ] at he
    | exp o d s =>
      simp only [off, offPairs, hσ, List.mem_map] at he
      rcases he with ⟨q, hq, rfl⟩
      have hwf_r := (GueResFac.wellFormed_exp_iff _ (i_tup r) o d s).mp (hσ ▸ hwf r)
      exact (hwf_r.2.2.1 q hq).1
  have hfactor_G (g : Fin N × Fin N → ℝ) :
      ∏ r : Fin (2 * p), G_r r g =
        ((C_U * Φ_Z) ^ (2 * p - F_exp.card) *
          ((60 * z.re) ^ F_exp.card * (640 : ℝ) ^ stateDeg σ)) *
        ∏ r ∈ F_exp, (P_r r g + rowCondExpReal E (i_tup r) (P_r r) g) := by
    rw [← Finset.prod_mul_prod_compl F_exp]
    have hcomp : ∏ r ∈ F_expᶜ, G_r r g = (C_U * Φ_Z) ^ (2 * p - F_exp.card) := by
      have : ∏ r ∈ F_expᶜ, G_r r g = ∏ _r ∈ F_expᶜ, (C_U * Φ_Z) :=
        Finset.prod_congr rfl fun r hr ↦ by
          dsimp only [G_r]; rw [ite_eq_right (Finset.mem_compl.mp hr)]
      rw [this, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    have hexp : ∏ r ∈ F_exp, G_r r g =
        ((60 * z.re) ^ F_exp.card * (640 : ℝ) ^ stateDeg σ) *
          ∏ r ∈ F_exp, (P_r r g + rowCondExpReal E (i_tup r) (P_r r) g) := by
      have h1 (r : Fin (2 * p)) (hr : r ∈ F_exp) :
          G_r r g = ((60 * z.re) * (640 : ℝ) ^ (off r).length) *
            (P_r r g + rowCondExpReal E (i_tup r) (P_r r) g) := by
        dsimp only [G_r, H_r]; rw [ite_eq_left hr, rowCondExpReal_def, rowCondExpReal_def,
          integral_const_mul, mul_add]
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_pow_eq_pow_sum, hD_eq]
    rw [hcomp, hexp]; ring
  change ∫ g, (∏ r : Fin (2 * p), G_r r g) ∂(Measure.pi E.ν) ≤ _
  simp_rw [hfactor_G]
  rw [integral_const_mul]
  have hcard_F : F_exp.card ≤ 2 * p := by simpa using Finset.card_le_univ F_exp
  have hpref_le : C_U ^ (2 * p - F_exp.card) * (60 * z.re) ^ F_exp.card *
      (640 : ℝ) ^ stateDeg σ * (2 : ℝ) ^ F_exp.card *
      (2 * (((2 * p : ℕ) : ℝ) + 1) * C_H) ^ stateDeg σ ≤ C_leaf := by
    have h1 : C_U ^ (2 * p - F_exp.card) ≤ C_U ^ (2 * p) :=
      pow_le_pow_right₀ hCU1 (Nat.sub_le _ _)
    have h2 : (60 * z.re) ^ F_exp.card ≤ (60 * z.re) ^ (2 * p) :=
      pow_le_pow_right₀ h60z hcard_F
    have h3 : (2 : ℝ) ^ F_exp.card ≤ (2 : ℝ) ^ (2 * p) :=
      pow_le_pow_right₀ (by norm_num) hcard_F
    have h4 : (640 : ℝ) ^ stateDeg σ * (2 * (((2 * p : ℕ) : ℝ) + 1) * C_H) ^ stateDeg σ =
        (1280 * (2 * (p : ℝ) + 1) * C_H) ^ stateDeg σ := by
      rw [← mul_pow]; congr 1; push_cast; ring
    have h5 : (1280 * (2 * (p : ℝ) + 1) * C_H) ^ stateDeg σ ≤
        (1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1) :=
      pow_le_pow_right₀ (by nlinarith [hCH1, Nat.cast_nonneg (α := ℝ) p]) hdeg
    calc _ = (C_U ^ (2 * p - F_exp.card) * (60 * z.re) ^ F_exp.card * (2 : ℝ) ^ F_exp.card) *
            ((640 : ℝ) ^ stateDeg σ * (2 * (((2 * p : ℕ) : ℝ) + 1) * C_H) ^ stateDeg σ) := by ring
      _ ≤ (C_U ^ (2 * p) * (60 * z.re) ^ (2 * p) * (2 : ℝ) ^ (2 * p)) *
            (1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1) := by
          rw [h4]
          exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)) h5 (by positivity) (by positivity)
      _ = C_leaf := rfl
  have hCleaf_nn : 0 ≤ C_leaf := by
    dsimp only [C_leaf]
    have : 0 ≤ z.re := by linarith
    have : 0 ≤ C_U := by linarith
    have : 0 ≤ C_H := by linarith
    positivity
  by_cases hcap : 8 * p ≤ stateDeg σ
  · have hsur := integral_expanded_surrogate_le E i_tup F_exp off hoff_ne
      hΦ_pos rfl hΦrem_Ψ hΨ_le1 hN_Ψ hb_sq (E_min := 8 * p) fun slots hslots pick ↦ by
        have hlen_slots : slots.length = stateDeg σ := by
          rw [hslots, List.length_flatMap, list_sum_map_toList' F_exp.attach]
          simp only [List.length_map]
          rw [Finset.sum_attach F_exp (fun r ↦ (off r).length), hD_eq]
        have hsum_len : (Finset.univ.filter fun j : Fin slots.length ↦ pick j = false).card +
            (((List.finRange slots.length).filter fun j ↦ pick j = true).map
              fun j ↦ (slots.get j).2).length = slots.length := by
          rw [List.length_map]
          have hnd : ((List.finRange slots.length).filter fun j ↦ pick j = true).Nodup :=
            (List.nodup_finRange _).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          have hdisj : Disjoint (Finset.univ.filter fun j : Fin slots.length ↦ pick j = false)
              ((List.finRange slots.length).filter fun j ↦ pick j = true).toFinset :=
            Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq] at hj2
              rw [hj1] at hj2; cases hj2
          rw [← Finset.card_union_of_disjoint hdisj]
          have hun : (Finset.univ.filter fun j : Fin slots.length ↦ pick j = false) ∪
              ((List.finRange slots.length).filter fun j ↦ pick j = true).toFinset =
              Finset.univ := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              List.mem_toFinset, List.mem_filter, List.mem_finRange, decide_eq_true_eq, iff_true]
            cases pick j <;> simp
          rw [hun, Finset.card_univ, Fintype.card_fin]
        have hle_e := length_le_edgeExp (((List.finRange slots.length).filter
          fun j ↦ pick j = true).map fun j ↦ (slots.get j).2)
        omega
    rw [hD_eq] at hsur
    have hΦ_le1 : Φ_Z ^ (2 * p - F_exp.card) ≤ 1 := pow_le_one₀ hΦZ_pos.le hΦZ_le1
    have hsq8 : (Real.sqrt Ψ) ^ (8 * p) = Ψ ^ (4 * p) := by
      rw [show 8 * p = 2 * (4 * p) by omega, pow_mul, Real.sq_sqrt hΨ_pos.le]
    rw [hsq8] at hsur
    have hprod_le : ((C_U * Φ_Z) ^ (2 * p - F_exp.card) *
        ((60 * z.re) ^ F_exp.card * 640 ^ stateDeg σ)) *
        ((2 : ℝ) ^ F_exp.card * (2 * (((2 * p : ℕ) : ℝ) + 1) * C_H) ^ stateDeg σ * Ψ ^ (4 * p)) ≤
        C_leaf * Ψ ^ (4 * p) := by
      rw [mul_pow]
      have h1 : Φ_Z ^ (2 * p - F_exp.card) *
          (C_U ^ (2 * p - F_exp.card) * (60 * z.re) ^ F_exp.card * 640 ^ stateDeg σ *
            (2 : ℝ) ^ F_exp.card * (2 * (((2 * p : ℕ) : ℝ) + 1) * C_H) ^ stateDeg σ) ≤ C_leaf := by
        calc _ ≤ 1 * C_leaf := mul_le_mul hΦ_le1 hpref_le (by positivity) zero_le_one
          _ = C_leaf := one_mul _
      calc _ = (Φ_Z ^ (2 * p - F_exp.card) *
            (C_U ^ (2 * p - F_exp.card) * (60 * z.re) ^ F_exp.card * 640 ^ stateDeg σ *
              (2 : ℝ) ^ F_exp.card * (2 * (((2 * p : ℕ) : ℝ) + 1) * C_H) ^ stateDeg σ)) *
            Ψ ^ (4 * p) := by ring
        _ ≤ C_leaf * Ψ ^ (4 * p) := mul_le_mul_of_nonneg_right h1 (by positivity)
    calc _ ≤ ((C_U * Φ_Z) ^ (2 * p - F_exp.card) *
            ((60 * z.re) ^ F_exp.card * 640 ^ stateDeg σ)) *
          ((2 : ℝ) ^ F_exp.card * (2 * (((2 * p : ℕ) : ℝ) + 1) * C_H) ^ stateDeg σ *
            Ψ ^ (4 * p)) :=
          mul_le_mul_of_nonneg_left hsur (by positivity)
      _ ≤ C_leaf * Ψ ^ (4 * p) := hprod_le
      _ ≤ C_leaf * max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + L_lon.card)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hCleaf_nn
  · have hall_k := hleaf.resolve_left hcap
    have hsur := integral_expanded_surrogate_le E i_tup F_exp off hoff_ne
      hΦ_pos rfl hΦrem_Ψ hΨ_le1 hN_Ψ hb_sq (E_min := 2 * F_exp.card + 2 * L_lon.card)
      fun slots hslots pick ↦ by
        have hslots_ne : ∀ s ∈ slots, s.2.1 ≠ s.2.2 := by
          intro s hs; rw [hslots] at hs
          rcases List.mem_flatMap.mp hs with ⟨r, _, hsr⟩
          rcases List.mem_map.mp hsr with ⟨e, he, rfl⟩
          exact hoff_ne r.val r.property e he
        have hown : ∀ r ∈ F_exp, 2 ≤ slots.countP (fun s ↦ decide (s.1 = r ∧
            (s.2.1 = i_tup r ∨ s.2.2 = i_tup r))) := by
          intro r hr
          rw [hslots, List.countP_flatMap]
          have hr_mem : (⟨r, hr⟩ : F_exp) ∈ F_exp.attach.toList :=
            Finset.mem_toList.mpr (Finset.mem_attach F_exp ⟨r, hr⟩)
          have hle_single : ((off r).map fun e ↦ (r, e)).countP
              (fun s ↦ decide (s.1 = r ∧ (s.2.1 = i_tup r ∨ s.2.2 = i_tup r))) ≤
              (F_exp.attach.toList.map fun r' ↦ ((off r'.val).map fun e ↦ (r'.val, e)).countP
                (fun s ↦ decide (s.1 = r ∧ (s.2.1 = i_tup r ∨ s.2.2 = i_tup r)))).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hr_mem)
          refine le_trans ?_ hle_single
          cases hσ : σ r with
          | unexp V =>
            exfalso; simp only [F_exp, Finset.mem_filter, Finset.mem_univ, true_and, hσ,
              GueResFac.deg_unexp] at hr; omega
          | exp o d s =>
            have hwf_r := (GueResFac.wellFormed_exp_iff _ (i_tup r) o d s).mp (hσ ▸ hwf r)
            dsimp only [off, offPairs]; rw [hσ, List.map_map, List.countP_map]
            simpa [Function.comp_def] using hwf_r.2.2.2.2.1
        have hfor : ∀ k ∈ L_lon, 2 ≤ slots.countP (fun s ↦ decide (i_tup s.1 ≠ k ∧
            (s.2.1 = k ∨ s.2.2 = k))) := by
          intro k hk
          have hex_r : ∃ r : Fin (2 * p), i_tup r ≠ k ∧ ¬ (σ r).indepOf k := by
            by_contra hno; apply hvan; refine ⟨k, hk, fun r hne ↦ ?_⟩
            by_contra hni; exact hno ⟨r, hne, hni⟩
          rcases hex_r with ⟨r, hne, hni⟩
          have hinc2 : 2 ≤ (σ r).incCount k := (hall_k k hk r hne.symm).resolve_left hni
          have hrF : r ∈ F_exp := by
            simp only [F_exp, Finset.mem_filter, Finset.mem_univ, true_and]
            cases hσ : σ r with
            | unexp V => rw [hσ, GueResFac.incCount_unexp] at hinc2; omega
            | exp o d s =>
              have hwf_r := (GueResFac.wellFormed_exp_iff _ (i_tup r) o d s).mp (hσ ▸ hwf r)
              rw [GueResFac.deg_exp]; omega
          rw [hslots, List.countP_flatMap]
          have hr_mem : (⟨r, hrF⟩ : F_exp) ∈ F_exp.attach.toList :=
            Finset.mem_toList.mpr (Finset.mem_attach F_exp ⟨r, hrF⟩)
          have hle_single : ((off r).map fun e ↦ (r, e)).countP
              (fun s ↦ decide (i_tup s.1 ≠ k ∧ (s.2.1 = k ∨ s.2.2 = k))) ≤
              (F_exp.attach.toList.map fun r' ↦ ((off r'.val).map fun e ↦ (r'.val, e)).countP
                (fun s ↦ decide (i_tup s.1 ≠ k ∧ (s.2.1 = k ∨ s.2.2 = k)))).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hr_mem)
          refine le_trans ?_ hle_single
          cases hσ : σ r with
          | unexp V => rw [hσ, GueResFac.incCount_unexp] at hinc2; omega
          | exp o d s =>
            rw [hσ, GueResFac.incCount_exp] at hinc2
            dsimp only [off, offPairs]; rw [hσ, List.map_map, List.countP_map]
            simpa [Function.comp_def, hne] using hinc2
        dsimp only; rw [edgeExp_def]
        exact handshaking_capped_bound i_tup F_exp L_lon slots hslots_ne hown hfor pick
    rw [hD_eq] at hsur
    have hsq_exp : (Real.sqrt Ψ) ^ (2 * F_exp.card + 2 * L_lon.card) =
        Ψ ^ (F_exp.card + L_lon.card) := by
      rw [show 2 * F_exp.card + 2 * L_lon.card = 2 * (F_exp.card + L_lon.card) by omega,
        pow_mul, Real.sq_sqrt hΨ_pos.le]
    rw [hsq_exp] at hsur
    have hΦ_pow : Φ_Z ^ (2 * p - F_exp.card) * Ψ ^ (F_exp.card + L_lon.card) ≤
        Ψ ^ (2 * p + L_lon.card) := by
      calc Φ_Z ^ (2 * p - F_exp.card) * Ψ ^ (F_exp.card + L_lon.card)
          ≤ Ψ ^ (2 * p - F_exp.card) * Ψ ^ (F_exp.card + L_lon.card) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΦZ_pos.le hΦZ_Ψ _) (by positivity)
        _ = Ψ ^ (2 * p - F_exp.card + (F_exp.card + L_lon.card)) := (pow_add _ _ _).symm
        _ = Ψ ^ (2 * p + L_lon.card) := by congr 1; omega
    calc _ ≤ ((C_U * Φ_Z) ^ (2 * p - F_exp.card) *
            ((60 * z.re) ^ F_exp.card * 640 ^ stateDeg σ)) *
          ((2 : ℝ) ^ F_exp.card * (2 * (((2 * p : ℕ) : ℝ) + 1) * C_H) ^ stateDeg σ *
            Ψ ^ (F_exp.card + L_lon.card)) :=
          mul_le_mul_of_nonneg_left hsur (by positivity)
      _ = (C_U ^ (2 * p - F_exp.card) * (60 * z.re) ^ F_exp.card * 640 ^ stateDeg σ *
            (2 : ℝ) ^ F_exp.card * (2 * (((2 * p : ℕ) : ℝ) + 1) * C_H) ^ stateDeg σ) *
          (Φ_Z ^ (2 * p - F_exp.card) * Ψ ^ (F_exp.card + L_lon.card)) := by
          rw [mul_pow]; ring
      _ ≤ C_leaf * Ψ ^ (2 * p + L_lon.card) :=
          mul_le_mul hpref_le hΦ_pow (by positivity) (by positivity)
      _ ≤ C_leaf * max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + L_lon.card)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hCleaf_nn

/-- Standalone single-leaf integral bound for `fluctuation_averaging_moment_le`. -/
theorem norm_integral_leaf_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ}
    (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    {p : ℕ} {Φ_rem Φ_Z : ℝ} (hΦ_pos : 0 < Φ_rem) (hΦ_le : Φ_rem ≤ Φ_Z)
    (hN_le : 1 / ((N : ℝ) * z.im) ≤ Φ_Z) (hΦZ_le1 : Φ_Z ≤ 1)
    (hsmall : (((2 * p : ℕ) : ℝ) + 1) ^ 2 *
      (4096 * (Φ_rem + 3 * (N : ℝ) ^ (-stage2OffExp ε))) ≤ 1 / 300)
    (hb2 : 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Φ_rem)
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_m : MeasurableSet Ω)
    (hΩ_B : ∀ g ∈ Ω, ‖E.blockTotal g‖ ≤ 1 / 8)
    (hΩ_close : ∀ g ∈ Ω, ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50)
    (hΩ_off : ∀ g ∈ Ω, ∀ a b : Fin N, a ∉ blockVerts E.T → b ∉ blockVerts E.T → a ≠ b →
      ‖E.res g z a b‖ ≤ (16 / z.re ^ 2) * (Φ_rem + ‖hermOfCoord g a b‖))
    (hΩ_Q0 : ∀ g ∈ Ω, ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ Φ_Z)
    (i_tup : Fin (2 * p) → Fin N) (conj : Fin (2 * p) → Bool)
    (hiB : ∀ r, i_tup r ∉ blockVerts E.T)
    (L_lon : Finset (Fin N))
    (hL_lon : ∀ k ∈ L_lon, k ∈ Finset.univ.image i_tup ∧
      (Finset.univ.filter fun r : Fin (2 * p) ↦ i_tup r = k).card = 1)
    (σ : Fin (2 * p) → GueResFac N)
    (hwf : ∀ r, (σ r).WellFormed (Finset.univ.image i_tup) (i_tup r))
    (hdeg : stateDeg σ ≤ 8 * p + 1)
    (hleaf : 8 * p ≤ stateDeg σ ∨
      ∀ k ∈ L_lon, ∀ r : Fin (2 * p), k ≠ i_tup r →
        (σ r).indepOf k ∨ 2 ≤ (σ r).incCount k) :
    let Ψ : ℝ := max Φ_Z (1 / Real.sqrt N)
    let C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
    let C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
    let C_leaf : ℝ :=
      C_U ^ (2 * p) * (60 * z.re) ^ (2 * p) * (2 : ℝ) ^ (2 * p) *
        ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))
    let M_det : ℝ := 3 * (N : ℝ) + C_B + C_M
    let B_inv : ℝ := max 1 (M_det + ‖z‖ + M_det ^ 2 / z.im)
    let B_body : ℝ := (max 1 z.im⁻¹) ^ (8 * p + 1) * B_inv ^ (8 * p + 2)
    let B_all : ℝ := max (2 * B_body)
      (max (C_U * Φ_Z) (2 * (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)))
    Integrable (fun g ↦ ∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g)
      (Measure.pi E.ν) ∧
    ‖∫ g, (∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν)‖ ≤
      C_leaf * max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + L_lon.card)) +
      (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ := by
  classical
  let _ := E.hν_prob
  dsimp only
  set Ψ : ℝ := max Φ_Z (1 / Real.sqrt N)
  set C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
  set C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
  set C_leaf : ℝ :=
    C_U ^ (2 * p) * (60 * z.re) ^ (2 * p) * (2 : ℝ) ^ (2 * p) *
      ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))
  set M_det : ℝ := 3 * (N : ℝ) + C_B + C_M
  set B_inv : ℝ := max 1 (M_det + ‖z‖ + M_det ^ 2 / z.im)
  set B_body : ℝ := (max 1 z.im⁻¹) ^ (8 * p + 1) * B_inv ^ (8 * p + 2)
  set B_all : ℝ := max (2 * B_body)
    (max (C_U * Φ_Z) (2 * (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)))
  set S := Finset.univ.image i_tup
  have hΦZ_pos : 0 < Φ_Z := lt_of_lt_of_le hΦ_pos hΦ_le
  have hCU1 : 1 ≤ C_U := by
    dsimp only [C_U]; have h1 : 0 ≤ (2 * (p : ℝ)) * (70000 + 18 * C_v) := by
      have := E.hC_v; positivity
    linarith [E.hC_M]
  have hBbody_nn : 0 ≤ B_body := by positivity
  have hBall_nn : 0 ≤ B_all := le_trans (by positivity) (le_max_left _ _)
  have hS_sub : S ⊆ (blockVerts E.T)ᶜ := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact Finset.mem_compl.mpr (hiB r)
  have hS_card : S.card ≤ 2 * p := (Finset.card_image_le).trans (by simp)
  have hbody_bd (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
      ‖(σ r).evalBody E z (i_tup r) g‖ ≤ B_body := by
    have h1 := norm_evalBody_le_of_support E hz (hwf r) hg
    have hr_deg : (σ r).deg ≤ 8 * p + 1 := by
      have hs : (σ r).deg ≤ ∑ r' : Fin (2 * p), (σ r').deg :=
        Finset.single_le_sum (f := fun r' ↦ (σ r').deg)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      rw [← stateDeg_def] at hs; exact hs.trans hdeg
    have hM_nn : 0 ≤ M_det := by
      dsimp only [M_det]; have := E.hC_B; have := E.hC_M; positivity
    have hBi_nn : 0 ≤ M_det + ‖z‖ + M_det ^ 2 / z.im := by positivity
    calc ‖(σ r).evalBody E z (i_tup r) g‖
        ≤ (z.im⁻¹) ^ (σ r).deg * (M_det + ‖z‖ + M_det ^ 2 / z.im) ^ ((σ r).deg + 1) := h1
      _ ≤ (max 1 z.im⁻¹) ^ (σ r).deg * B_inv ^ ((σ r).deg + 1) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
            (pow_le_pow_left₀ hBi_nn (le_max_right _ _) _) (by positivity) (by positivity)
      _ ≤ (max 1 z.im⁻¹) ^ (8 * p + 1) * B_inv ^ (8 * p + 2) :=
          mul_le_mul (pow_le_pow_right₀ (le_max_left _ _) hr_deg)
            (pow_le_pow_right₀ (le_max_left _ _) (by omega)) (by positivity) (by positivity)
  have heval_sm (r : Fin (2 * p)) :
      StronglyMeasurable ((σ r).eval E z (i_tup r) (conj r)) := by
    have hfl := stronglyMeasurable_rowFluct E (i_tup r)
      (continuous_evalBody E hz (hwf r)).stronglyMeasurable
    have hfun : (σ r).eval E z (i_tup r) (conj r) =
        fun g ↦ if conj r then star (rowFluct E (i_tup r) ((σ r).evalBody E z (i_tup r)) g)
        else rowFluct E (i_tup r) ((σ r).evalBody E z (i_tup r)) g :=
      funext fun g ↦ GueResFac.eval_def E z (i_tup r) (conj r) (σ r) g
    rw [hfun]; by_cases hc : conj r = true
    · simp only [ite_eq_left hc]; exact Complex.conjCLE.continuous.comp_stronglyMeasurable hfl
    · simp only [ite_eq_right hc]; exact hfl
  have heval_norm (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) :
      ‖(σ r).eval E z (i_tup r) (conj r) g‖ =
        ‖rowFluct E (i_tup r) ((σ r).evalBody E z (i_tup r)) g‖ := by
    rw [GueResFac.eval_def]; split_ifs <;> simp
  have heval_bd (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
      ‖(σ r).eval E z (i_tup r) (conj r) g‖ ≤ 2 * B_body := by
    rw [heval_norm, rowFluct_def]
    have hce : ‖rowCondExp E (i_tup r) ((σ r).evalBody E z (i_tup r)) g‖ ≤ B_body :=
      (norm_rowCondExp_le_rowCondExpReal E (i_tup r) _ g).trans
        (rowCondExpReal_le_const_of_support E (i_tup r) hBbody_nn
          (continuous_evalBody E hz (hwf r)).norm.stronglyMeasurable
          (fun g' hg' ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact hbody_bd r g' hg') hg)
    calc _ ≤ ‖(σ r).evalBody E z (i_tup r) g‖ +
            ‖rowCondExp E (i_tup r) ((σ r).evalBody E z (i_tup r)) g‖ := norm_sub_le _ _
      _ ≤ B_body + B_body := add_le_add (hbody_bd r g hg) hce
      _ = 2 * B_body := by ring
  have hint_prod : Integrable (fun g ↦ ∏ r : Fin (2 * p),
      (σ r).eval E z (i_tup r) (conj r) g) (Measure.pi E.ν) := by
    refine Integrable.of_bound
      (Finset.stronglyMeasurable_fun_prod Finset.univ fun r _ ↦ heval_sm r).aestronglyMeasurable
      ((2 * B_body) ^ (2 * p)) ((ae_supportEvent E).mono fun g hg ↦ ?_)
    rw [norm_prod]
    calc ∏ r : Fin (2 * p), ‖(σ r).eval E z (i_tup r) (conj r) g‖
        ≤ ∏ _r : Fin (2 * p), (2 * B_body) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun r _ ↦ heval_bd r g hg)
      _ = (2 * B_body) ^ (2 * p) := by simp
  refine ⟨hint_prod, ?_⟩
  by_cases hvan : ∃ k ∈ L_lon, ∀ r : Fin (2 * p), i_tup r ≠ k → (σ r).indepOf k
  · rcases hvan with ⟨k, hkL, hk_ind⟩
    rw [integral_leaf_eq_zero_of_lonely_indep E hz i_tup conj σ hwf hBbody_nn hbody_bd
      heval_sm heval_bd k (hL_lon k hkL).2 hk_ind, norm_zero]
    have hCleaf_nn : 0 ≤ C_leaf := by
      dsimp only [C_leaf]
      have : 0 ≤ z.re := by linarith
      have : 0 ≤ C_H := le_trans zero_le_one (le_max_left _ _)
      positivity
    have hΨ_nn : 0 ≤ Ψ := le_trans hΦZ_pos.le (le_max_left _ _)
    exact add_nonneg (mul_nonneg hCleaf_nn (le_trans (by positivity) (le_max_left _ _)))
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  -- Non-vanishing leaf
  let F_exp : Finset (Fin (2 * p)) := Finset.univ.filter fun r ↦ 0 < (σ r).deg
  let α : ℝ := (((2 * p : ℕ) : ℝ) + 1) * Φ_rem
  let P_r (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) : ℝ :=
    ((offPairs (σ r)).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod
  let H_r (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) : ℝ :=
    (60 * z.re) * (640 : ℝ) ^ (offPairs (σ r)).length * P_r r g
  let X_r (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) : ℝ :=
    ‖(σ r).eval E z (i_tup r) (conj r) g‖
  let G_r (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) : ℝ :=
    if r ∈ F_exp then H_r r g + rowCondExpReal E (i_tup r) (H_r r) g else C_U * Φ_Z
  let Y_r (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) : ℝ :=
    2 * B_body * (Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ) g +
      rowCondExpReal E (i_tup r) (Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ)) g)
  have hoff_ne : ∀ r ∈ F_exp, ∀ e ∈ offPairs (σ r), e.1 ≠ e.2 := by
    intro r _ e he
    cases hσ : σ r with
    | unexp V => simp [offPairs, hσ] at he
    | exp o d s =>
      simp only [offPairs, hσ, List.mem_map] at he
      rcases he with ⟨q, hq, rfl⟩
      exact ((GueResFac.wellFormed_exp_iff S (i_tup r) o d s).mp (hσ ▸ hwf r)).2.2.1 q hq |>.1
  have hP_sm (r : Fin (2 * p)) : StronglyMeasurable (P_r r) := by
    dsimp only [P_r]
    have hc : Continuous fun g ↦
        ((offPairs (σ r)).map fun e ↦ α + ‖hermOfCoord g e.1 e.2‖).prod := by
      induction (offPairs (σ r)) with
      | nil => exact continuous_const
      | cons e tl ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (continuous_const.add (continuous_norm_hermOfCoord e.1 e.2)).mul ih
    exact hc.stronglyMeasurable
  have hH_sm (r : Fin (2 * p)) : StronglyMeasurable (H_r r) :=
    (stronglyMeasurable_const (b := (60 * z.re) * (640 : ℝ) ^ (offPairs (σ r)).length)).fun_mul
      (hP_sm r)
  have hH_bd (r : Fin (2 * p)) (hr : r ∈ F_exp) (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
      0 ≤ H_r r g ∧ H_r r g ≤ (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) := by
    have hP_nn : 0 ≤ P_r r g := List.prod_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; positivity
    have h60z_nn : 0 ≤ 60 * z.re := by linarith
    refine ⟨by positivity, ?_⟩
    have hP_le : P_r r g ≤ (2 * (p : ℝ) + 4) ^ (offPairs (σ r)).length := by
      have hne := hoff_ne r hr
      have hα_le : α ≤ 2 * (p : ℝ) + 1 := by
        dsimp only [α]
        have : Φ_rem ≤ 1 := hΦ_le.trans hΦZ_le1
        have : ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
        nlinarith
      dsimp only [P_r]
      generalize offPairs (σ r) = L at hne ⊢
      induction L with
      | nil => simp
      | cons e tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        have h3 := norm_hermOfCoord_le_three_of_support E hg (hne e List.mem_cons_self)
        exact mul_le_mul (by linarith) (ih fun e' he' ↦ hne e' (List.mem_cons_of_mem _ he'))
          (List.prod_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; positivity)
          (by positivity)
    have hlen_le : (offPairs (σ r)).length ≤ 8 * p + 1 := by
      rw [offPairs_length]
      have hs : (σ r).deg ≤ ∑ r' : Fin (2 * p), (σ r').deg :=
        Finset.single_le_sum (f := fun r' ↦ (σ r').deg)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      rw [← stateDeg_def] at hs; exact hs.trans hdeg
    have h640p : (1 : ℝ) ≤ 640 * (2 * (p : ℝ) + 4) := by linarith [Nat.cast_nonneg (α := ℝ) p]
    dsimp only [H_r]
    calc (60 * z.re) * 640 ^ (offPairs (σ r)).length * P_r r g
        ≤ (60 * z.re) * (640 ^ (offPairs (σ r)).length *
            (2 * (p : ℝ) + 4) ^ (offPairs (σ r)).length) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hP_le (by positivity)) h60z_nn
      _ = (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (offPairs (σ r)).length := by rw [← mul_pow]
      _ ≤ (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h640p hlen_le) h60z_nn
  have hXY (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
      X_r r g ≤ G_r r g + Y_r r g := by
    have hind_nn (g' : Fin N × Fin N → ℝ) :
        0 ≤ Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ) g' :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hce_ind_nn (g' : Fin N × Fin N → ℝ) :
        0 ≤ rowCondExpReal E (i_tup r) (Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ)) g' :=
      rowCondExpReal_nonneg E (i_tup r) hind_nn g'
    by_cases hr : r ∈ F_exp
    · dsimp only [X_r, G_r, Y_r]; rw [ite_eq_left hr]
      have hpos : 0 < (σ r).deg := (Finset.mem_filter.mp hr).2
      have hbody_le (g' : Fin N × Fin N → ℝ) (hg' : g' ∈ supportEvent E) :
          ‖(σ r).evalBody E z (i_tup r) g'‖ ≤
            H_r r g' + B_body * Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ) g' := by
        by_cases hgΩ : g' ∈ Ω
        · rw [Set.indicator_of_notMem (by simp [hgΩ]), mul_zero, add_zero]
          exact norm_evalBody_le_surrogate_of_good E hre hz hz2 hΦ_pos.le hsmall hb2 hg'
            (hΩ_B g' hgΩ) (hΩ_close g' hgΩ) (hΩ_off g' hgΩ) hS_sub hS_card (hwf r) hpos
        · rw [Set.indicator_of_mem hgΩ, Pi.one_apply, mul_one]
          linarith [hbody_bd r g' hg', (hH_bd r hr g' hg').1]
      have hce_le : ‖rowCondExp E (i_tup r) ((σ r).evalBody E z (i_tup r)) g‖ ≤
          rowCondExpReal E (i_tup r) (H_r r) g +
            B_body * rowCondExpReal E (i_tup r) (Set.indicator Ωᶜ 1) g := by
        have h1 := norm_rowCondExp_le_rowCondExpReal E (i_tup r)
          ((σ r).evalBody E z (i_tup r)) g
        have hind_sm : StronglyMeasurable (fun g' ↦
            B_body * Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ) g') :=
          stronglyMeasurable_const.fun_mul (stronglyMeasurable_const.indicator hΩ_m.compl)
        have h2 : rowCondExpReal E (i_tup r) (fun g' ↦ ‖(σ r).evalBody E z (i_tup r) g'‖) g ≤
            rowCondExpReal E (i_tup r) (fun g' ↦
              H_r r g' + B_body * Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ) g') g :=
          rowCondExpReal_le_of_support E (i_tup r)
            (continuous_evalBody E hz (hwf r)).norm.stronglyMeasurable
            ((hH_sm r).fun_add hind_sm)
            (B := (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) + B_body)
            (fun g' hg' ↦ by
              rw [abs_of_nonneg (norm_nonneg _)]
              have hnn : 0 ≤ (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) := by
                have : 0 ≤ z.re := by linarith
                positivity
              linarith [hbody_bd r g' hg'])
            (fun g' hg' ↦ by
              have hnn : 0 ≤ H_r r g' + B_body * Set.indicator Ωᶜ 1 g' :=
                add_nonneg (hH_bd r hr g' hg').1 (mul_nonneg hBbody_nn (hind_nn g'))
              rw [abs_of_nonneg hnn]
              have hi1 : Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ) g' ≤ 1 := by
                by_cases h : g' ∈ Ωᶜ <;> simp [h]
              nlinarith [(hH_bd r hr g' hg').2, hi1, hBbody_nn])
            hbody_le hg
        have hadd_ce : rowCondExpReal E (i_tup r) (fun g' ↦
            H_r r g' + B_body * Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ) g') g =
            rowCondExpReal E (i_tup r) (H_r r) g +
              B_body * rowCondExpReal E (i_tup r) (Set.indicator Ωᶜ 1) g := by
          let e := MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : Fin N × Fin N ↦ ℝ) (· ∈ vertexCoords (i_tup r))
          let P₁ := Measure.pi fun q : {q // q ∈ vertexCoords (i_tup r)} ↦ E.ν q.val
          have hslice := ae_supportEvent_slice E (i_tup r) hg
          have hslice_m : Measurable fun g₁ ↦ e.symm (g₁, (e g).2) :=
            e.symm.measurable.comp (measurable_id.prodMk measurable_const)
          have hi1 : Integrable (fun g₁ ↦ H_r r (e.symm (g₁, (e g).2))) P₁ :=
            Integrable.of_bound
              ((hH_sm r).comp_measurable hslice_m).aestronglyMeasurable
              ((60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1))
              (hslice.mono fun g₁ hg₁ ↦ by
                rw [Real.norm_of_nonneg (hH_bd r hr _ hg₁).1]; exact (hH_bd r hr _ hg₁).2)
          have hi2 : Integrable (fun g₁ ↦ B_body * Set.indicator Ωᶜ 1 (e.symm (g₁, (e g).2))) P₁ :=
            Integrable.of_bound
              (hind_sm.comp_measurable hslice_m).aestronglyMeasurable
              B_body (.of_forall fun g₁ ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg hBbody_nn (hind_nn _))]
                by_cases h : e.symm (g₁, (e g).2) ∈ Ωᶜ
                · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
                · rw [Set.indicator_of_notMem h, mul_zero]; exact hBbody_nn)
          rw [rowCondExpReal_def, rowCondExpReal_def, rowCondExpReal_def, integral_add hi1 hi2]
          congr 1
          exact integral_const_mul B_body _
        linarith [h1, h2, hadd_ce]
      rw [heval_norm, rowFluct_def]
      have hfl_le : ‖(σ r).evalBody E z (i_tup r) g -
          rowCondExp E (i_tup r) ((σ r).evalBody E z (i_tup r)) g‖ ≤
          ‖(σ r).evalBody E z (i_tup r) g‖ +
            ‖rowCondExp E (i_tup r) ((σ r).evalBody E z (i_tup r)) g‖ := norm_sub_le _ _
      nlinarith [hfl_le, hbody_le g hg, hce_le, hind_nn g, hce_ind_nn g, hBbody_nn]
    · dsimp only [X_r, G_r, Y_r]; rw [ite_eq_right hr]
      cases hσ : σ r with
      | exp o d s =>
        exfalso; apply hr
        simp only [F_exp, Finset.mem_filter, Finset.mem_univ, true_and, hσ, GueResFac.deg_exp]
        have hwf_r := (GueResFac.wellFormed_exp_iff S (i_tup r) o d s).mp (hσ ▸ hwf r)
        omega
      | unexp V =>
        have hwf_r := (GueResFac.wellFormed_unexp_iff S (i_tup r) V).mp (hσ ▸ hwf r)
        by_cases hgΩ : g ∈ Ω
        · have hfl := norm_rowFluct_inv_minorRes_le E hg (hΩ_B g hgΩ) hre hz hz2
            (hΩ_close g hgΩ) hΦ_pos.le hΦZ_pos.le (hΩ_off g hgΩ) hsmall hb2 hΦ_le hN_le
            (hΩ_Q0 g hgΩ) (hwf_r.1.trans hS_sub) ((Finset.card_le_card hwf_r.1).trans hS_card)
            (hiB r) hwf_r.2
          have heval_eq : ‖(GueResFac.unexp V).eval E z (i_tup r) (conj r) g‖ =
              ‖rowFluct E (i_tup r) (fun g' ↦ (gMinRes E g' z V (i_tup r) (i_tup r))⁻¹) g‖ := by
            rw [GueResFac.eval_def]
            have hbe : (GueResFac.unexp V).evalBody E z (i_tup r) =
                fun g' ↦ (gMinRes E g' z V (i_tup r) (i_tup r))⁻¹ :=
              funext fun g' ↦ GueResFac.evalBody_unexp E z (i_tup r) V g'
            rw [hbe]; split_ifs <;> simp
          have hCU_eq : (1 + ((2 * p : ℕ) : ℝ) * (70000 + 18 * C_v) + 2 * C_M) = C_U := by
            dsimp only [C_U]; push_cast; ring
          rw [heval_eq]; rw [hCU_eq] at hfl
          nlinarith [hind_nn g, hce_ind_nn g, hBbody_nn]
        · have h1 : ‖(GueResFac.unexp V).eval E z (i_tup r) (conj r) g‖ ≤ 2 * B_body := by
            rw [← hσ]; exact heval_bd r g hg
          rw [Set.indicator_of_mem hgΩ, Pi.one_apply]
          have hCU_nn : 0 ≤ C_U * Φ_Z := mul_nonneg (by linarith) hΦZ_pos.le
          nlinarith [h1, hCU_nn, hce_ind_nn g, hBbody_nn]
  have hG_bd (r : Fin (2 * p)) (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
      0 ≤ G_r r g ∧ G_r r g ≤ B_all := by
    dsimp only [G_r]
    by_cases hr : r ∈ F_exp
    · rw [ite_eq_left hr]
      have hH := hH_bd r hr g hg
      have h60z_nn : 0 ≤ 60 * z.re := by linarith
      have hce_nn : 0 ≤ rowCondExpReal E (i_tup r) (H_r r) g :=
        rowCondExpReal_nonneg E (i_tup r) (fun g' ↦ by
          dsimp only [H_r, P_r]
          exact mul_nonneg (by positivity) (List.prod_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; positivity)) g
      have hce_le : rowCondExpReal E (i_tup r) (H_r r) g ≤
          (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1) :=
        rowCondExpReal_le_const_of_support E (i_tup r) (by positivity) (hH_sm r)
          (fun g' hg' ↦ by rw [abs_of_nonneg (hH_bd r hr g' hg').1]; exact (hH_bd r hr g' hg').2) hg
      refine ⟨add_nonneg hH.1 hce_nn, ?_⟩
      exact (by linarith : H_r r g + rowCondExpReal E (i_tup r) (H_r r) g ≤
        2 * (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)).trans
          (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [ite_eq_right hr]
      exact ⟨mul_nonneg (by linarith) hΦZ_pos.le,
        le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have htele (g : Fin N × Fin N → ℝ) (hg : g ∈ supportEvent E) :
      ‖∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g‖ ≤
        (∏ r : Fin (2 * p), G_r r g) + B_all ^ (2 * p - 1) * ∑ r : Fin (2 * p), Y_r r g := by
    rw [norm_prod]
    have h0 := prod_le_prod_add_sum_of_le_add Finset.univ (fun r ↦ X_r r g) (fun r ↦ G_r r g)
      (fun r ↦ Y_r r g) hBall_nn (fun _ _ ↦ norm_nonneg _) (fun r _ ↦ (hG_bd r g hg).1)
      (fun r _ ↦ mul_nonneg (by positivity)
        (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (rowCondExpReal_nonneg E (i_tup r)
            (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) _)))
      (fun r _ ↦ hXY r g hg) (fun r _ ↦ (heval_bd r g hg).trans (le_max_left _ _))
      (fun r _ ↦ (hG_bd r g hg).2)
    simpa only [Finset.card_univ, Fintype.card_fin] using h0
  have hG_sm (r : Fin (2 * p)) : StronglyMeasurable (G_r r) := by
    dsimp only [G_r]; by_cases hr : r ∈ F_exp
    · simp only [ite_eq_left hr]
      exact (hH_sm r).fun_add (stronglyMeasurable_rowCondExpReal E (i_tup r) (hH_sm r))
    · simp only [ite_eq_right hr]; exact stronglyMeasurable_const
  have hG_int : Integrable (fun g ↦ ∏ r : Fin (2 * p), G_r r g) (Measure.pi E.ν) :=
    Integrable.of_bound
      (Finset.stronglyMeasurable_fun_prod Finset.univ fun r _ ↦ hG_sm r).aestronglyMeasurable
      (B_all ^ (2 * p)) ((ae_supportEvent E).mono fun g hg ↦ by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun r _ ↦ (hG_bd r g hg).1)]
        calc ∏ r : Fin (2 * p), G_r r g ≤ ∏ _r : Fin (2 * p), B_all :=
              Finset.prod_le_prod₀ (fun r _ ↦ (hG_bd r g hg).1) (fun r _ ↦ (hG_bd r g hg).2)
          _ = B_all ^ (2 * p) := by simp)
  have hind_int : Integrable (Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ)) (Measure.pi E.ν) :=
    Integrable.of_bound (stronglyMeasurable_const.indicator hΩ_m.compl).aestronglyMeasurable 1
      (.of_forall fun g ↦ by
        by_cases h : g ∈ Ωᶜ
        · rw [Set.indicator_of_mem h, Pi.one_apply, norm_one]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one)
  have hce_ind_int (r : Fin (2 * p)) :
      Integrable (rowCondExpReal E (i_tup r) (Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ)))
        (Measure.pi E.ν) :=
    Integrable.of_bound
      (stronglyMeasurable_rowCondExpReal E (i_tup r)
        (stronglyMeasurable_const.indicator hΩ_m.compl)).aestronglyMeasurable 1
      ((ae_supportEvent E).mono fun g hg ↦ by
        have hnn : 0 ≤ rowCondExpReal E (i_tup r)
            (Set.indicator Ωᶜ (1 : (Fin N × Fin N → ℝ) → ℝ)) g :=
          rowCondExpReal_nonneg E (i_tup r)
            (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) g
        rw [Real.norm_of_nonneg hnn]
        exact rowCondExpReal_le_const_of_support E (i_tup r) zero_le_one
          (stronglyMeasurable_const.indicator hΩ_m.compl)
          (fun g' _ ↦ by
            by_cases h : g' ∈ Ωᶜ
            · rw [Set.indicator_of_mem h]; exact le_of_eq abs_one
            · rw [Set.indicator_of_notMem h, abs_zero]; exact zero_le_one) hg)
  have hY_int (r : Fin (2 * p)) : Integrable (Y_r r) (Measure.pi E.ν) :=
    (hind_int.add (hce_ind_int r)).const_mul (2 * B_body)
  have hY_sum_int : Integrable (fun g ↦ ∑ r : Fin (2 * p), Y_r r g) (Measure.pi E.ν) ∧
      ∫ g, (∑ r : Fin (2 * p), Y_r r g) ∂(Measure.pi E.ν) =
        8 * (p : ℝ) * B_body * (Measure.pi E.ν).real Ωᶜ := by
    have hY_one (r : Fin (2 * p)) :
        ∫ g, Y_r r g ∂(Measure.pi E.ν) = 4 * B_body * (Measure.pi E.ν).real Ωᶜ := by
      dsimp only [Y_r]
      rw [integral_const_mul, integral_add hind_int (hce_ind_int r),
        integral_rowCondExpReal_eq E (i_tup r) hind_int,
        integral_indicator_one hΩ_m.compl]
      ring
    have hgen : ∀ s : Finset (Fin (2 * p)),
        Integrable (fun g ↦ ∑ r ∈ s, Y_r r g) (Measure.pi E.ν) ∧
        ∫ g, (∑ r ∈ s, Y_r r g) ∂(Measure.pi E.ν) =
          (s.card : ℝ) * (4 * B_body * (Measure.pi E.ν).real Ωᶜ) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        have hrew : (fun g ↦ ∑ r ∈ insert a t, Y_r r g) =
            fun g ↦ Y_r a g + ∑ r ∈ t, Y_r r g := funext fun g ↦ Finset.sum_insert hat
        rw [hrew, Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one]
        refine ⟨(hY_int a).add ih.1, ?_⟩
        rw [integral_add (hY_int a) ih.1, hY_one a, ih.2]; ring
    obtain ⟨hi, heq⟩ := hgen Finset.univ
    refine ⟨hi, heq.trans ?_⟩
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hG_integral_le := integral_good_surrogate_prod_le E hre hΦ_pos hΦ_le hΦZ_le1 hb2
    i_tup L_lon σ hwf hdeg hvan hleaf
  calc ‖∫ g, (∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν)‖
      ≤ ∫ g, ‖∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g‖ ∂(Measure.pi E.ν) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ g, ((∏ r : Fin (2 * p), G_r r g) +
          B_all ^ (2 * p - 1) * ∑ r : Fin (2 * p), Y_r r g) ∂(Measure.pi E.ν) :=
        integral_mono_ae hint_prod.norm (hG_int.add (hY_sum_int.1.const_mul _))
          ((ae_supportEvent E).mono fun g hg ↦ htele g hg)
    _ = (∫ g, (∏ r : Fin (2 * p), G_r r g) ∂(Measure.pi E.ν)) +
          B_all ^ (2 * p - 1) * ∫ g, (∑ r : Fin (2 * p), Y_r r g) ∂(Measure.pi E.ν) := by
        rw [integral_add hG_int (hY_sum_int.1.const_mul _), integral_const_mul]
    _ ≤ C_leaf * max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + L_lon.card)) +
          (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ := by
        rw [hY_sum_int.2]
        have : B_all ^ (2 * p - 1) * (8 * (p : ℝ) * B_body * (Measure.pi E.ν).real Ωᶜ) =
            (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ := by ring
        linarith [hG_integral_le]

end

end

end ProbabilityTheory
