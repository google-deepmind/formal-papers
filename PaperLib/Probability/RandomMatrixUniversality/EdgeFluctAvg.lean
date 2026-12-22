module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeFluctLeaf

/-!
# Fluctuation Averaging for Generalized Wigner Ensembles (`EdgeFluctAvg`)

Proves the high-moment fluctuation averaging theorem for the empirical average of
`Q_i((G_{ii})⁻¹)` over non-block vertices `i ∉ blockVerts E.T`:

* `card_tuples_image_card_le`: combinatorial bound `≤ M ^ M * N ^ s` on tuples with image size `s`.
* `fluctuation_averaging_moment_le`: `2p`-th moment bound `≤ C_good * Ψ ^ (4 * p) + C_bad * P(Ωᶜ)`
  with `Ψ = max Φ_Z (1 / √N)`.
* `prob_fluctuation_averaging_gt_le`: Markov tail probability corollary for any threshold `t > 0`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open PaperLib.Probability.RandomMatrixUniversality
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

noncomputable section

/-- Number of tuples `i_tup : Fin M → Fin N` whose image has cardinality `s` is at most
`M ^ M * N ^ s` (for `s ≤ M`). -/
theorem card_tuples_image_card_le (N M s : ℕ) (hs : s ≤ M) :
    (Finset.univ.filter fun f : Fin M → Fin N ↦ (Finset.univ.image f).card = s).card ≤
      M ^ M * N ^ s := by
  classical
  let A := Finset.univ.filter fun f : Fin M → Fin N ↦ (Finset.univ.image f).card = s
  let emb (f : A) : (Fin M → Fin s) × (Fin s → Fin N) :=
    let e := (Finset.univ.image f.val).orderIsoOfFin (Finset.mem_filter.mp f.property).2
    (fun r ↦ e.symm ⟨f.val r, Finset.mem_image_of_mem f.val (Finset.mem_univ r)⟩, fun j ↦ (e j).val)
  have hinj : Function.Injective emb := by
    intro f₁ f₂ heq
    apply Subtype.ext; funext r
    have h1 := congrFun (congrArg Prod.fst heq) r
    have h2 := congrFun (congrArg Prod.snd heq)
      (((Finset.univ.image f₁.val).orderIsoOfFin (Finset.mem_filter.mp f₁.property).2).symm
        ⟨f₁.val r, Finset.mem_image_of_mem f₁.val (Finset.mem_univ r)⟩)
    dsimp only [emb] at h1 h2
    have hl : ((Finset.univ.image f₁.val).orderIsoOfFin (Finset.mem_filter.mp f₁.property).2
        (((Finset.univ.image f₁.val).orderIsoOfFin (Finset.mem_filter.mp f₁.property).2).symm
          ⟨f₁.val r, Finset.mem_image_of_mem f₁.val (Finset.mem_univ r)⟩)).val = f₁.val r := by simp
    rw [hl, h1] at h2
    simpa using h2
  calc A.card = Fintype.card A := (Fintype.card_coe A).symm
    _ ≤ Fintype.card ((Fin M → Fin s) × (Fin s → Fin N)) := Fintype.card_le_of_injective emb hinj
    _ = s ^ M * N ^ s := by simp
    _ ≤ M ^ M * N ^ s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs M)

/-- **Fluctuation averaging `2p`-th moment bound** for the empirical average of
`Q_i((G_{ii})⁻¹)` over non-block vertices `i ∉ blockVerts E.T`. -/
theorem fluctuation_averaging_moment_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ}
    (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    {p : ℕ} (hp : 1 ≤ p)
    {Φ_rem Φ_Z : ℝ} (hΦ_pos : 0 < Φ_rem) (hΦ_le : Φ_rem ≤ Φ_Z)
    (hN_le : 1 / ((N : ℝ) * z.im) ≤ Φ_Z) (hΦZ_le1 : Φ_Z ≤ 1)
    (hsmall : ((2 * (p : ℝ)) + 1) ^ 2 *
      (4096 * (Φ_rem + 3 * (N : ℝ) ^ (-stage2OffExp ε))) ≤ 1 / 300)
    (hb2 : 2560 * (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ Φ_rem)
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_m : MeasurableSet Ω)
    (hΩ_B : ∀ g ∈ Ω, ‖E.blockTotal g‖ ≤ 1 / 8)
    (hΩ_close : ∀ g ∈ Ω, ∀ a b : Fin N,
      z.re * ‖E.res g z a b - blockResolvent (E.blockTotal g) z a b‖ ≤ 1 / 50)
    (hΩ_off : ∀ g ∈ Ω, ∀ a b : Fin N, a ∉ blockVerts E.T → b ∉ blockVerts E.T → a ≠ b →
      ‖E.res g z a b‖ ≤ (16 / z.re ^ 2) * (Φ_rem + ‖hermOfCoord g a b‖))
    (hΩ_Q0 : ∀ g ∈ Ω, ∀ i : Fin N, i ∉ blockVerts E.T →
      ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ Φ_Z) :
    let Ψ : ℝ := max Φ_Z (1 / Real.sqrt N)
    let C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
    let C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
    let C_good : ℝ :=
      ((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
      ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
      (C_U ^ (2 * p)) * ((60 * z.re) ^ (2 * p)) * (2 ^ (2 * p)) *
      ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))
    let M_det : ℝ := 3 * (N : ℝ) + C_B + C_M
    let B_inv : ℝ := max 1 (M_det + ‖z‖ + M_det ^ 2 / z.im)
    let B_body : ℝ := (max 1 z.im⁻¹) ^ (8 * p + 1) * B_inv ^ (8 * p + 2)
    let B_all : ℝ := max (2 * B_body)
      (max (C_U * Φ_Z) (2 * (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)))
    let C_bad : ℝ :=
      ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1))
    ∫ g, ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ^ (2 * p) ∂(Measure.pi E.ν) ≤
      C_good * Ψ ^ (4 * p) + C_bad * (Measure.pi E.ν).real Ωᶜ := by
  classical
  let _ := E.hν_prob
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
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast E.hN
  have hΦZ_pos : 0 < Φ_Z := lt_of_lt_of_le hΦ_pos hΦ_le
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le hΦZ_pos (le_max_left _ _)
  have hΨ_le1 : Ψ ≤ 1 :=
    max_le hΦZ_le1 (div_le_one_of_le₀ (Real.one_le_sqrt.mpr hN1) (by positivity))
  have hN_Ψ : 1 / Real.sqrt N ≤ Ψ := le_max_right _ _
  have hCU_nn : 0 ≤ C_U := by
    dsimp only [C_U]; have := E.hC_v; have := E.hC_M; positivity
  have hCH_nn : 0 ≤ C_H := le_trans zero_le_one (le_max_left _ _)
  have hCleaf_nn : 0 ≤ C_leaf := by
    dsimp only [C_leaf]
    have : 0 ≤ z.re := by linarith
    positivity
  have hBbody_nn : 0 ≤ B_body := by positivity
  have hBall_nn : 0 ≤ B_all := le_trans (by positivity) (le_max_left _ _)
  have hsmall_nat : (((2 * p : ℕ) : ℝ) + 1) ^ 2 *
      (4096 * (Φ_rem + 3 * (N : ℝ) ^ (-stage2OffExp ε))) ≤ 1 / 300 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hsmall
  let conj : Fin (2 * p) → Bool := fun r ↦ decide (p ≤ r.val)
  let L_of (i_tup : Fin (2 * p) → Fin N) : Finset (Fin N) :=
    (Finset.univ.image i_tup).filter fun k ↦
      (Finset.univ.filter fun r : Fin (2 * p) ↦ i_tup r = k).card = 1
  -- Single-tuple bound via `expandStatePairs_spec` and `norm_integral_leaf_le`
  have htuple_bd : ∀ (i_tup : Fin (2 * p) → Fin N), (∀ r, i_tup r ∉ blockVerts E.T) →
      Integrable (fun g ↦ ∏ r : Fin (2 * p),
        (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g) (Measure.pi E.ν) ∧
      ‖∫ g, (∏ r : Fin (2 * p), (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g)
          ∂(Measure.pi E.ν)‖ ≤
        ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
          (C_leaf * max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + (L_of i_tup).card)) +
            (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ) := by
    intro i_tup hiB
    let L_lon := L_of i_tup
    let pairs : List (Fin N × Fin (2 * p)) :=
      L_lon.toList.flatMap fun k ↦ (List.finRange (2 * p)).map fun r ↦ (k, r)
    have hpairs_S : ∀ q ∈ pairs, q.1 ∈ Finset.univ.image i_tup := by
      intro q hq; rcases List.mem_flatMap.mp hq with ⟨k, hk, hqk⟩
      rcases List.mem_map.mp hqk with ⟨r, _, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hk)).1
    have hpairs_len : pairs.length ≤ 4 * p ^ 2 := by
      dsimp only [pairs]
      rw [List.length_flatMap]
      have hmap : (L_lon.toList.map fun k ↦
          ((List.finRange (2 * p)).map fun r ↦ (k, r)).length) =
          List.replicate L_lon.toList.length (2 * p) := by
        apply List.ext_get (by simp)
        intro n h1 h2; simp
      rw [hmap, List.sum_replicate, smul_eq_mul, Finset.length_toList]
      have hL_le : L_lon.card ≤ 2 * p :=
        (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans (by simp))
      calc L_lon.card * (2 * p) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul_right _ hL_le
        _ = 4 * p ^ 2 := by ring
    obtain ⟨hlen, hsum, hall⟩ := expandStatePairs_spec E hz (8 * p) i_tup conj pairs hpairs_S
    set leaves := expandStatePairs (8 * p) i_tup pairs [fun _ ↦ GueResFac.unexp ∅]
    have hL_spec : ∀ k ∈ L_lon, k ∈ Finset.univ.image i_tup ∧
        (Finset.univ.filter fun r : Fin (2 * p) ↦ i_tup r = k).card = 1 :=
      fun k hk ↦ Finset.mem_filter.mp hk
    have hleaf_each (σ : Fin (2 * p) → GueResFac N) (hσ : σ ∈ leaves) :
        Integrable (fun g ↦ ∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g)
          (Measure.pi E.ν) ∧
        ‖∫ g, (∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν)‖ ≤
          C_leaf * max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + L_lon.card)) +
          (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ := by
      obtain ⟨hwf, hdeg, hcase⟩ := hall σ hσ
      refine norm_integral_leaf_le E hre hz hz2 hΦ_pos hΦ_le hN_le hΦZ_le1 hsmall_nat hb2
        hΩ_m hΩ_B hΩ_close hΩ_off hΩ_Q0 i_tup conj hiB L_lon hL_spec σ hwf hdeg ?_
      rcases hcase with hcap | hall_p
      · exact Or.inl hcap
      · refine Or.inr fun k hk r hne ↦ hall_p (k, r) ?_ hne
        exact List.mem_flatMap.mpr ⟨k, Finset.mem_toList.mpr hk,
          List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩
    have hlist_int : ∀ Ls : List (Fin (2 * p) → GueResFac N),
        (∀ σ ∈ Ls, Integrable (fun g ↦ ∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g)
          (Measure.pi E.ν)) →
        Integrable (fun g ↦ (Ls.map fun σ ↦ ∏ r : Fin (2 * p),
          (σ r).eval E z (i_tup r) (conj r) g).sum) (Measure.pi E.ν) ∧
        ∫ g, (Ls.map fun σ ↦ ∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g).sum
            ∂(Measure.pi E.ν) =
          (Ls.map fun σ ↦ ∫ g, (∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g)
            ∂(Measure.pi E.ν)).sum := by
      intro Ls; induction Ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hLs
        have ha := hLs a List.mem_cons_self
        obtain ⟨htl_i, htl_eq⟩ := ih fun σ hσ ↦ hLs σ (List.mem_cons_of_mem _ hσ)
        simp only [List.map_cons, List.sum_cons]
        exact ⟨ha.add htl_i, by rw [integral_add ha htl_i, htl_eq]⟩
    obtain ⟨hsum_i, hsum_eq⟩ := hlist_int leaves fun σ hσ ↦ (hleaf_each σ hσ).1
    have hint_init : Integrable (fun g ↦ ∏ r : Fin (2 * p),
        (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g) (Measure.pi E.ν) :=
      hsum_i.congr ((ae_supportEvent E).mono fun g hg ↦ (hsum g hg).symm)
    refine ⟨hint_init, ?_⟩
    rw [integral_congr_ae ((ae_supportEvent E).mono fun g hg ↦ hsum g hg), hsum_eq]
    set B_leaf := C_leaf * max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + L_lon.card)) +
      (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ
    have hBleaf_nn : 0 ≤ B_leaf :=
      add_nonneg (mul_nonneg hCleaf_nn (le_trans (by positivity) (le_max_left _ _)))
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    have hnorm_sum : ‖(leaves.map fun σ ↦ ∫ g, (∏ r : Fin (2 * p),
        (σ r).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν)).sum‖ ≤
        (leaves.length : ℝ) * B_leaf := by
      have hgen : ∀ Ls : List (Fin (2 * p) → GueResFac N),
          (∀ σ ∈ Ls, ‖∫ g, (∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g)
            ∂(Measure.pi E.ν)‖ ≤ B_leaf) →
          ‖(Ls.map fun σ ↦ ∫ g, (∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g)
            ∂(Measure.pi E.ν)).sum‖ ≤ (Ls.length : ℝ) * B_leaf := by
        intro Ls; induction Ls with
        | nil => intro _; simp
        | cons a tl ih =>
          intro hLs
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := norm_add_le
            (∫ g, (∏ r : Fin (2 * p), (a r).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν))
            ((tl.map fun σ ↦ ∫ g, (∏ r : Fin (2 * p), (σ r).eval E z (i_tup r) (conj r) g)
              ∂(Measure.pi E.ν)).sum)
          have h2 := hLs a List.mem_cons_self
          have h3 := ih fun σ hσ ↦ hLs σ (List.mem_cons_of_mem _ hσ)
          linarith
      exact hgen leaves fun σ hσ ↦ (hleaf_each σ hσ).2
    have hlen_real : (leaves.length : ℝ) ≤ (16 * (p : ℝ) + 4) ^ (4 * p ^ 2) := by
      have h1 : leaves.length ≤ (2 * (8 * p) + 4) ^ (4 * p ^ 2) :=
        hlen.trans (Nat.pow_le_pow_right (by omega) hpairs_len)
      have h2 : ((2 * (8 * p) + 4 : ℕ) : ℝ) = 16 * (p : ℝ) + 4 := by push_cast; ring
      exact by simpa [h2] using (Nat.cast_le (α := ℝ)).mpr h1
    exact hnorm_sum.trans (mul_le_mul_of_nonneg_right hlen_real hBleaf_nn)
  -- Expand the `2p`-th moment into the sum over all tuples `i_tup : Fin (2 * p) → Fin N`
  let V_good : Finset (Fin N) := (blockVerts E.T)ᶜ
  let Tuples : Finset (Fin (2 * p) → Fin N) :=
    Finset.univ.filter fun i_tup ↦ ∀ r, i_tup r ∈ V_good
  have hmom_expand (g : Fin N × Fin N → ℝ) :
      ((‖((N : ℂ)⁻¹) * ∑ i ∈ V_good, rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ^ (2 * p) : ℝ) :
        ℂ) = ((N : ℂ)⁻¹) ^ (2 * p) *
          ∑ i_tup ∈ Tuples, ∏ r : Fin (2 * p),
            (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g := by
    set S_fl : ℂ := ∑ i ∈ V_good, rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g
    have hlhs : ((‖((N : ℂ)⁻¹) * S_fl‖ ^ (2 * p) : ℝ) : ℂ) =
        ((N : ℂ)⁻¹) ^ (2 * p) * (S_fl ^ p * (star S_fl) ^ p) := by
      have hnorm : ‖((N : ℂ)⁻¹) * S_fl‖ ^ (2 * p) =
          (((N : ℝ)⁻¹) ^ (2 * p)) * (‖S_fl‖ ^ 2) ^ p := by
        rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
        congr 1; exact pow_mul ‖S_fl‖ 2 p
      rw [hnorm, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_pow]
      congr 1
      have hsq : ((‖S_fl‖ ^ 2 : ℝ) : ℂ) = S_fl * star S_fl := by
        rw [Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [hsq, mul_pow]
    rw [hlhs]; congr 1
    have hprod_split (i_tup : Fin (2 * p) → Fin N) :
        ∏ r : Fin (2 * p), (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g =
          (∏ j : Fin p, rowFluct E (i_tup ⟨j.val, by omega⟩)
              (fun g' ↦ (E.res g' z (i_tup ⟨j.val, by omega⟩) (i_tup ⟨j.val, by omega⟩))⁻¹) g) *
          (∏ j : Fin p, star (rowFluct E (i_tup ⟨p + j.val, by omega⟩)
              (fun g' ↦ (E.res g' z (i_tup ⟨p + j.val, by omega⟩) (i_tup ⟨p + j.val, by omega⟩))⁻¹)
                g)) := by
      have hfe (r : Fin (2 * p)) :
          (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g =
            if p ≤ r.val then star (rowFluct E (i_tup r)
              (fun g' ↦ (E.res g' z (i_tup r) (i_tup r))⁻¹) g)
            else rowFluct E (i_tup r) (fun g' ↦ (E.res g' z (i_tup r) (i_tup r))⁻¹) g := by
        rw [GueResFac.eval_def]
        have hbe : (GueResFac.unexp ∅).evalBody E z (i_tup r) =
            fun g' ↦ (E.res g' z (i_tup r) (i_tup r))⁻¹ :=
          funext fun g' ↦ by rw [GueResFac.evalBody_unexp, minorRes_empty]
        rw [hbe]; dsimp only [conj]; simp
      simp_rw [hfe]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin (2 * p) ↦ r.val < p)]
      congr 1
      · refine Finset.prod_bij (fun r hr ↦ ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨⟨j.val, by omega⟩, by simp, by ext; simp⟩)
          (fun r hr ↦ by
            have hlt : r.val < p := (Finset.mem_filter.mp hr).2
            rw [ite_eq_right (not_le.mpr hlt)])
      · refine Finset.prod_bij (fun r hr ↦
            ⟨r.val - p, by have := r.isLt; have := (Finset.mem_filter.mp hr).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            have h1 : p ≤ r₁.val := not_lt.mp (Finset.mem_filter.mp hr₁).2
            have h2 : p ≤ r₂.val := not_lt.mp (Finset.mem_filter.mp hr₂).2
            have hv : r₁.val - p = r₂.val - p := congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun j _ ↦ ⟨⟨p + j.val, by omega⟩, by simp, by ext; simp⟩)
          (fun r hr ↦ by
            have hge : p ≤ r.val := not_lt.mp (Finset.mem_filter.mp hr).2
            rw [ite_eq_left hge]
            have hidx : (⟨p + (r.val - p), by omega⟩ : Fin (2 * p)) = r :=
              Fin.ext (by dsimp; omega)
            rw [hidx])
    simp_rw [hprod_split]
    let e_tup : ((Fin p → Fin N) × (Fin p → Fin N)) ≃ (Fin (2 * p) → Fin N) :=
      { toFun := fun ⟨f₁, f₂⟩ r ↦ if h : r.val < p then f₁ ⟨r.val, h⟩ else f₂ ⟨r.val - p, by omega⟩
        invFun := fun f ↦ (fun j ↦ f ⟨j.val, by omega⟩, fun j ↦ f ⟨p + j.val, by omega⟩)
        left_inv := fun ⟨f₁, f₂⟩ ↦ by
          ext j
          · simp [j.isLt]
          · have : ¬ (p + j.val < p) := by omega
            simp [this]
        right_inv := fun f ↦ by
          funext r; dsimp only; split_ifs with h
          · rfl
          · exact congrArg f (Fin.ext (by dsimp; omega)) }
    have hsum_eq : ∑ i_tup ∈ Tuples,
        ((∏ j : Fin p, rowFluct E (i_tup ⟨j.val, by omega⟩)
            (fun g' ↦ (E.res g' z (i_tup ⟨j.val, by omega⟩) (i_tup ⟨j.val, by omega⟩))⁻¹) g) *
         (∏ j : Fin p, star (rowFluct E (i_tup ⟨p + j.val, by omega⟩)
            (fun g' ↦ (E.res g' z (i_tup ⟨p + j.val, by omega⟩) (i_tup ⟨p + j.val, by omega⟩))⁻¹)
              g))) =
        (∑ f₁ ∈ Finset.univ.filter (fun f : Fin p → Fin N ↦ ∀ j, f j ∈ V_good),
          ∏ j : Fin p, rowFluct E (f₁ j) (fun g' ↦ (E.res g' z (f₁ j) (f₁ j))⁻¹) g) *
        (∑ f₂ ∈ Finset.univ.filter (fun f : Fin p → Fin N ↦ ∀ j, f j ∈ V_good),
          ∏ j : Fin p, star (rowFluct E (f₂ j) (fun g' ↦ (E.res g' z (f₂ j) (f₂ j))⁻¹) g)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine (Finset.sum_bij (fun q _ ↦ e_tup q)
        (fun q hq ↦ by
          rcases q with ⟨f₁, f₂⟩
          rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩
          dsimp only [e_tup, Equiv.coe_fn_mk]; split_ifs with h
          · exact (Finset.mem_filter.mp h1).2 _
          · exact (Finset.mem_filter.mp h2).2 _)
        (fun _ _ _ _ h ↦ e_tup.injective h)
        (fun f hf ↦ by
          have hf' : ∀ r, f r ∈ V_good := (Finset.mem_filter.mp hf).2
          exact ⟨e_tup.symm f, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hf' _⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hf' _⟩⟩,
            e_tup.apply_symm_apply f⟩)
        (fun ⟨f₁, f₂⟩ _ ↦ by
          congr 1
          · refine Finset.prod_congr rfl fun j _ ↦ ?_; simp [e_tup, j.isLt]
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            have : ¬ (p + j.val < p) := by omega
            simp [e_tup, this])).symm
    rw [hsum_eq]
    have hpow_sum (φ : Fin N → ℂ) :
        (∑ i ∈ V_good, φ i) ^ p =
          ∑ f ∈ Finset.univ.filter (fun f : Fin p → Fin N ↦ ∀ j, f j ∈ V_good),
            ∏ j : Fin p, φ (f j) := by
      have h1 : (∑ i ∈ V_good, φ i) ^ p = ∏ _j : Fin p, ∑ i ∈ V_good, φ i := by simp
      rw [h1, Finset.prod_univ_sum]
      have heq : (Fintype.piFinset fun _ : Fin p ↦ V_good) =
          Finset.univ.filter (fun f : Fin p → Fin N ↦ ∀ j, f j ∈ V_good) := by
        ext f; simp
      rw [heq]
    rw [hpow_sum, show star S_fl = ∑ i ∈ V_good, star (rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g)
      from by dsimp only [S_fl]; rw [star_sum], hpow_sum]
  have hsum_tup_int :
      ∫ g, (∑ i_tup ∈ Tuples, ∏ r : Fin (2 * p),
        (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν) =
      ∑ i_tup ∈ Tuples, ∫ g, (∏ r : Fin (2 * p),
        (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν) := by
    have hgen : ∀ s : Finset (Fin (2 * p) → Fin N), (∀ i_tup ∈ s, i_tup ∈ Tuples) →
        Integrable (fun g ↦ ∑ i_tup ∈ s, ∏ r : Fin (2 * p),
          (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g) (Measure.pi E.ν) ∧
        ∫ g, (∑ i_tup ∈ s, ∏ r : Fin (2 * p),
          (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν) =
        ∑ i_tup ∈ s, ∫ g, (∏ r : Fin (2 * p),
          (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a t hat ih =>
        intro hs
        have ha := (htuple_bd a fun r ↦ Finset.mem_compl.mp
          ((Finset.mem_filter.mp (hs a (Finset.mem_insert_self a t))).2 r)).1
        obtain ⟨ht_i, ht_eq⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
        have hrew : (fun g ↦ ∑ i_tup ∈ insert a t, ∏ r : Fin (2 * p),
            (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g) =
            fun g ↦ (∏ r : Fin (2 * p), (GueResFac.unexp ∅).eval E z (a r) (conj r) g) +
              ∑ i_tup ∈ t, ∏ r : Fin (2 * p), (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g :=
          funext fun g ↦ Finset.sum_insert hat
        rw [hrew, Finset.sum_insert hat]
        exact ⟨ha.add ht_i, by rw [integral_add ha ht_i, ht_eq]⟩
    exact (hgen Tuples fun _ h ↦ h).2
  have hreal_eq : ∫ g, ‖((N : ℂ)⁻¹) * ∑ i ∈ V_good,
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ^ (2 * p) ∂(Measure.pi E.ν) ≤
      ((N : ℝ)⁻¹) ^ (2 * p) * ∑ i_tup ∈ Tuples,
        ‖∫ g, (∏ r : Fin (2 * p), (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g)
          ∂(Measure.pi E.ν)‖ := by
    have hnn : 0 ≤ ∫ g, ‖((N : ℂ)⁻¹) * ∑ i ∈ V_good,
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ^ (2 * p) ∂(Measure.pi E.ν) :=
      integral_nonneg fun _ ↦ by positivity
    rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real]
    have hof : ((∫ g, ‖((N : ℂ)⁻¹) * ∑ i ∈ V_good,
          rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ^ (2 * p) ∂(Measure.pi E.ν) : ℝ) : ℂ) =
        ∫ g, ((‖((N : ℂ)⁻¹) * ∑ i ∈ V_good,
          rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ^ (2 * p) : ℝ) : ℂ) ∂(Measure.pi E.ν) :=
      (integral_ofReal (f := fun g ↦ ‖((N : ℂ)⁻¹) * ∑ i ∈ V_good,
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ^ (2 * p))).symm
    rw [hof]
    simp_rw [hmom_expand]
    rw [integral_const_mul, hsum_tup_int, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hsum_tuples_le :
      ((N : ℝ)⁻¹) ^ (2 * p) * ∑ i_tup ∈ Tuples,
        ‖∫ g, (∏ r : Fin (2 * p), (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g)
          ∂(Measure.pi E.ν)‖ ≤
      (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
        ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * C_leaf) * Ψ ^ (4 * p) +
      (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1))) *
        (Measure.pi E.ν).real Ωᶜ := by
    have h1 : ∑ i_tup ∈ Tuples, ‖∫ g, (∏ r : Fin (2 * p),
          (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν)‖ ≤
        ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * C_leaf *
          (∑ i_tup ∈ Tuples, max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + (L_of i_tup).card))) +
        ((Tuples.card : ℝ) * (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
          (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ)) := by
      calc _ ≤ ∑ i_tup ∈ Tuples, ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
              (C_leaf * max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + (L_of i_tup).card)) +
                (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ) :=
            Finset.sum_le_sum fun i_tup hi ↦
              (htuple_bd i_tup fun r ↦ Finset.mem_compl.mp ((Finset.mem_filter.mp hi).2 r)).2
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              nsmul_eq_mul]
            ring
    have hTcard : (Tuples.card : ℝ) ≤ (N : ℝ) ^ (2 * p) := by
      have : Tuples.card ≤ Fintype.card (Fin (2 * p) → Fin N) := Finset.card_le_univ _
      simp only [Fintype.card_fun, Fintype.card_fin] at this
      exact_mod_cast this
    have hbad_part : ((N : ℝ)⁻¹) ^ (2 * p) * ((Tuples.card : ℝ) *
        (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
          (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ)) ≤
        (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
          (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1))) * (Measure.pi E.ν).real Ωᶜ := by
      have hfac : ((N : ℝ)⁻¹) ^ (2 * p) * (Tuples.card : ℝ) ≤ 1 := by
        calc ((N : ℝ)⁻¹) ^ (2 * p) * (Tuples.card : ℝ)
            ≤ ((N : ℝ)⁻¹) ^ (2 * p) * (N : ℝ) ^ (2 * p) :=
              mul_le_mul_of_nonneg_left hTcard (by positivity)
          _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hNpos.ne')]
      have hnn : 0 ≤ ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
          (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ :=
        mul_nonneg (by positivity) ENNReal.toReal_nonneg
      calc _ = (((N : ℝ)⁻¹) ^ (2 * p) * (Tuples.card : ℝ)) *
            (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
              (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ) := by ring
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hfac hnn
        _ = _ := by ring
    have hgood_part : ((N : ℝ)⁻¹) ^ (2 * p) *
        ∑ i_tup ∈ Tuples, max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + (L_of i_tup).card)) ≤
        ((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) * Ψ ^ (4 * p) := by
      let Buck := (Finset.range (2 * p + 1)) ×ˢ (Finset.range (2 * p + 1))
      have hfib : ∑ i_tup ∈ Tuples, max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + (L_of i_tup).card)) =
          ∑ b ∈ Buck, ∑ i_tup ∈ Tuples.filter
            (fun f ↦ ((L_of f).card, (Finset.univ.image f).card) = b),
              max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + (L_of i_tup).card)) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun f ↦ ((L_of f).card, (Finset.univ.image f).card)) fun f _ ↦ ?_]
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
        · have : (L_of f).card ≤ 2 * p :=
            (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans (by simp))
          omega
        · have : (Finset.univ.image f).card ≤ 2 * p := (Finset.card_image_le).trans (by simp)
          omega
      rw [hfib, Finset.mul_sum]
      have hbuck_le (b : ℕ × ℕ) (hb : b ∈ Buck) :
          ((N : ℝ)⁻¹) ^ (2 * p) *
            ∑ i_tup ∈ Tuples.filter
              (fun f ↦ ((L_of f).card, (Finset.univ.image f).card) = b),
                max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + (L_of i_tup).card)) ≤
          ((2 * (p : ℝ)) ^ (2 * p)) * Ψ ^ (4 * p) := by
        rcases b with ⟨ℓ, s⟩
        have hℓ_le : ℓ ≤ 2 * p :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hb).1)
        have hs_le : s ≤ 2 * p :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hb).2)
        set Fb := Tuples.filter fun f ↦ ((L_of f).card, (Finset.univ.image f).card) = (ℓ, s)
        by_cases hemp : Fb = ∅
        · rw [hemp, Finset.sum_empty, mul_zero]; positivity
        · obtain ⟨f₀, hf₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
          have hf₀_eq := (Finset.mem_filter.mp hf₀).2
          have h2s : 2 * s ≤ 2 * p + ℓ := by
            have hL_eq : (L_of f₀).card = ℓ := congrArg Prod.fst hf₀_eq
            have hS_eq : (Finset.univ.image f₀).card = s := congrArg Prod.snd hf₀_eq
            set S₀ := Finset.univ.image f₀
            set R₀ := S₀.filter fun k ↦
              2 ≤ (Finset.univ.filter fun r : Fin (2 * p) ↦ f₀ r = k).card
            have hdisj : Disjoint (L_of f₀) R₀ :=
              Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
            have hun : L_of f₀ ∪ R₀ = S₀ := by
              ext k; simp only [L_of, R₀, S₀, Finset.mem_union, Finset.mem_filter]
              refine ⟨fun h ↦ h.elim And.left And.left, fun hk ↦ ?_⟩
              have hpos : 1 ≤ (Finset.univ.filter fun r : Fin (2 * p) ↦ f₀ r = k).card := by
                rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
                exact Finset.card_pos.mpr ⟨r, by simp⟩
              by_cases h1 : (Finset.univ.filter fun r : Fin (2 * p) ↦ f₀ r = k).card = 1
              · exact Or.inl ⟨hk, h1⟩
              · exact Or.inr ⟨hk, by omega⟩
            have hsum_mult : ∑ k ∈ S₀, (Finset.univ.filter fun r : Fin (2 * p) ↦ f₀ r = k).card =
                2 * p := by
              have := Finset.sum_card_fiberwise_eq_card_filter
                (Finset.univ : Finset (Fin (2 * p))) S₀ f₀
              simpa [S₀] using this
            have hge : (L_of f₀).card + 2 * R₀.card ≤ 2 * p := by
              rw [← hsum_mult, ← hun, Finset.sum_union hdisj]
              have h1 : (L_of f₀).card ≤ ∑ k ∈ L_of f₀,
                  (Finset.univ.filter fun r : Fin (2 * p) ↦ f₀ r = k).card := by
                calc (L_of f₀).card = ∑ _k ∈ L_of f₀, 1 := by simp
                  _ ≤ _ := Finset.sum_le_sum fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
              have h2 : 2 * R₀.card ≤ ∑ k ∈ R₀,
                  (Finset.univ.filter fun r : Fin (2 * p) ↦ f₀ r = k).card := by
                calc 2 * R₀.card = ∑ _k ∈ R₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
                  _ ≤ _ := Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2
              omega
            have hcard_S : S₀.card = (L_of f₀).card + R₀.card := by
              rw [← hun, Finset.card_union_of_disjoint hdisj]
            omega
          have hFb_card : (Fb.card : ℝ) ≤ ((2 * (p : ℝ)) ^ (2 * p)) * (N : ℝ) ^ s := by
            have hsub : Fb ⊆ Finset.univ.filter fun f : Fin (2 * p) → Fin N ↦
                (Finset.univ.image f).card = s := fun f hf ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact congrArg Prod.snd (Finset.mem_filter.mp hf).2
            have hnat :=
              (Finset.card_le_card hsub).trans (card_tuples_image_card_le N (2 * p) s hs_le)
            have hcast : (((2 * p) ^ (2 * p) * N ^ s : ℕ) : ℝ) =
                ((2 * (p : ℝ)) ^ (2 * p)) * (N : ℝ) ^ s := by push_cast; ring
            exact by simpa [hcast] using (Nat.cast_le (α := ℝ)).mpr hnat
          have hsum_val : ∑ i_tup ∈ Fb, max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + (L_of i_tup).card)) =
              (Fb.card : ℝ) * Ψ ^ (2 * p + ℓ) := by
            have hmax : max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + ℓ)) = Ψ ^ (2 * p + ℓ) :=
              max_eq_right (pow_le_pow_of_le_one hΨ_pos.le hΨ_le1 (by omega))
            calc _ = ∑ _i ∈ Fb, Ψ ^ (2 * p + ℓ) :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    have hi' : (L_of i).card = ℓ := congrArg Prod.fst (Finset.mem_filter.mp hi).2
                    rw [hi', hmax]
              _ = (Fb.card : ℝ) * Ψ ^ (2 * p + ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [hsum_val]
          have hN_pow : ((N : ℝ)⁻¹) ^ (2 * p) * (N : ℝ) ^ s ≤ Ψ ^ (2 * p - ℓ) := by
            have h1 : ((N : ℝ)⁻¹) ^ (2 * p) * (N : ℝ) ^ s =
                (1 / Real.sqrt N) ^ (4 * p - 2 * s) := by
              have hsq : (1 / Real.sqrt N) ^ 2 = (N : ℝ)⁻¹ := by
                rw [one_div, inv_pow, Real.sq_sqrt hNpos.le]
              conv_rhs => rw [show 4 * p - 2 * s = 2 * (2 * p - s) by omega, pow_mul, hsq]
              conv_lhs => rw [show 2 * p = (2 * p - s) + s by omega]
              rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, mul_one]
            rw [h1]
            have hle1 : 1 / Real.sqrt N ≤ 1 :=
              div_le_one_of_le₀ (Real.one_le_sqrt.mpr hN1) (by positivity)
            calc (1 / Real.sqrt N) ^ (4 * p - 2 * s)
                ≤ (1 / Real.sqrt N) ^ (2 * p - ℓ) :=
                  pow_le_pow_of_le_one (by positivity) hle1 (by omega)
              _ ≤ Ψ ^ (2 * p - ℓ) := pow_le_pow_left₀ (by positivity) hN_Ψ _
          calc ((N : ℝ)⁻¹) ^ (2 * p) * ((Fb.card : ℝ) * Ψ ^ (2 * p + ℓ))
              ≤ ((N : ℝ)⁻¹) ^ (2 * p) *
                  ((((2 * (p : ℝ)) ^ (2 * p)) * (N : ℝ) ^ s) * Ψ ^ (2 * p + ℓ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFb_card (by positivity))
                  (by positivity)
            _ = ((2 * (p : ℝ)) ^ (2 * p)) *
                  ((((N : ℝ)⁻¹) ^ (2 * p) * (N : ℝ) ^ s) * Ψ ^ (2 * p + ℓ)) := by ring
            _ ≤ ((2 * (p : ℝ)) ^ (2 * p)) * (Ψ ^ (2 * p - ℓ) * Ψ ^ (2 * p + ℓ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN_pow (by positivity))
                  (by positivity)
            _ = ((2 * (p : ℝ)) ^ (2 * p)) * Ψ ^ (4 * p) := by
                rw [← pow_add, show 2 * p - ℓ + (2 * p + ℓ) = 4 * p by omega]
      calc _ ≤ ∑ _b ∈ Buck, ((2 * (p : ℝ)) ^ (2 * p)) * Ψ ^ (4 * p) :=
            Finset.sum_le_sum fun b hb ↦ hbuck_le b hb
        _ = (Buck.card : ℝ) * (((2 * (p : ℝ)) ^ (2 * p)) * Ψ ^ (4 * p)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) * Ψ ^ (4 * p) := by
            have hBc : (Buck.card : ℝ) = (2 * (p : ℝ) + 1) ^ 2 := by
              dsimp only [Buck]; rw [Finset.card_product, Finset.card_range]
              push_cast; ring
            rw [hBc]; ring
    calc ((N : ℝ)⁻¹) ^ (2 * p) * ∑ i_tup ∈ Tuples, ‖∫ g, (∏ r : Fin (2 * p),
            (GueResFac.unexp ∅).eval E z (i_tup r) (conj r) g) ∂(Measure.pi E.ν)‖
        ≤ ((N : ℝ)⁻¹) ^ (2 * p) * (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * C_leaf *
              (∑ i_tup ∈ Tuples, max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + (L_of i_tup).card))) +
            ((Tuples.card : ℝ) * (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
              (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * C_leaf * (((N : ℝ)⁻¹) ^ (2 * p) *
            ∑ i_tup ∈ Tuples, max (Ψ ^ (4 * p)) (Ψ ^ (2 * p + (L_of i_tup).card))) +
          ((N : ℝ)⁻¹) ^ (2 * p) * ((Tuples.card : ℝ) * (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
            (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1)) * (Measure.pi E.ν).real Ωᶜ)) := by ring
      _ ≤ ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * C_leaf *
            (((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) * Ψ ^ (4 * p)) +
          (((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
            (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1))) * (Measure.pi E.ν).real Ωᶜ :=
          add_le_add (mul_le_mul_of_nonneg_left hgood_part (by positivity)) hbad_part
      _ = _ := by ring
  have _ := hp
  exact hreal_eq.trans (hsum_tuples_le.trans_eq (by dsimp only [C_leaf]; ring))

/-- **Markov tail corollary of fluctuation averaging**: for any threshold `t > 0`,
`P(|N⁻¹ ∑_{i ∉ blockVerts E.T} Q_i((G_{ii})⁻¹)| > t)` is bounded by
`(C_good * Ψ^(4p) + C_bad * P(Ωᶜ)) / t^(2p)`. -/
theorem prob_fluctuation_averaging_gt_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4) {z : ℂ}
    (hre : 3 / 2 ≤ z.re) (hz : 0 < z.im) (hz2 : z.im ≤ 2)
    {p : ℕ} (hp : 1 ≤ p)
    {Φ_rem Φ_Z : ℝ} (hΦ_pos : 0 < Φ_rem) (hΦ_le : Φ_rem ≤ Φ_Z)
    (hN_le : 1 / ((N : ℝ) * z.im) ≤ Φ_Z) (hΦZ_le1 : Φ_Z ≤ 1)
    (hsmall : ((2 * (p : ℝ)) + 1) ^ 2 *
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
    {t : ℝ} (ht : 0 < t) :
    let Ψ : ℝ := max Φ_Z (1 / Real.sqrt N)
    let C_U : ℝ := 1 + (2 * (p : ℝ)) * (70000 + 18 * C_v) + 2 * C_M
    let C_H : ℝ := max 1 (max (2 * C_v) (4 * C_4))
    let C_good : ℝ :=
      ((2 * (p : ℝ) + 1) ^ 2) * ((2 * (p : ℝ)) ^ (2 * p)) *
      ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) *
      (C_U ^ (2 * p)) * ((60 * z.re) ^ (2 * p)) * (2 ^ (2 * p)) *
      ((1280 * (2 * (p : ℝ) + 1) * C_H) ^ (8 * p + 1))
    let M_det : ℝ := 3 * (N : ℝ) + C_B + C_M
    let B_inv : ℝ := max 1 (M_det + ‖z‖ + M_det ^ 2 / z.im)
    let B_body : ℝ := (max 1 z.im⁻¹) ^ (8 * p + 1) * B_inv ^ (8 * p + 2)
    let B_all : ℝ := max (2 * B_body)
      (max (C_U * Φ_Z) (2 * (60 * z.re) * (640 * (2 * (p : ℝ) + 4)) ^ (8 * p + 1)))
    let C_bad : ℝ :=
      ((16 * (p : ℝ) + 4) ^ (4 * p ^ 2)) * (8 * (p : ℝ) * B_body * B_all ^ (2 * p - 1))
    (Measure.pi E.ν).real {g | t < ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖} ≤
      (C_good * Ψ ^ (4 * p) + C_bad * (Measure.pi E.ν).real Ωᶜ) / t ^ (2 * p) := by
  let _ := E.hν_prob
  let F : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
      rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ^ (2 * p)
  have hF_sm : StronglyMeasurable F := by
    have hsum : StronglyMeasurable (fun g ↦ ∑ i ∈ (blockVerts E.T)ᶜ,
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ by
        have hcont : Continuous (fun g' ↦ (E.res g' z i i)⁻¹) := by
          simpa only [minorRes_empty] using
            continuous_inv_minorRes E hz (Finset.notMem_empty i)
        exact stronglyMeasurable_rowFluct E i hcont.stronglyMeasurable
    exact ((stronglyMeasurable_const.fun_mul hsum).norm).pow (2 * p)
  have hF_int : Integrable F (Measure.pi E.ν) := by
    let M_det : ℝ := 3 * (N : ℝ) + C_B + C_M
    let B_inv : ℝ := M_det + ‖z‖ + M_det ^ 2 / z.im
    have hM_nn : 0 ≤ M_det := by have := E.hC_B; have := E.hC_M; positivity
    have hB_nn : 0 ≤ B_inv := by positivity
    refine Integrable.of_bound hF_sm.aestronglyMeasurable ((2 * B_inv) ^ (2 * p))
      ((ae_supportEvent E).mono fun g hg ↦ ?_)
    have hF_nn : 0 ≤ F g := by dsimp only [F]; positivity
    rw [Real.norm_of_nonneg hF_nn]
    dsimp only [F]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ (2 * p)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
    have h1 : ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
        rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤
        (N : ℝ)⁻¹ * ∑ i ∈ (blockVerts E.T)ᶜ,
          ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have hterm (i : Fin N) : ‖rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ 2 * B_inv := by
      have hpt (g' : Fin N × Fin N → ℝ) (hg' : g' ∈ supportEvent E) :
          ‖(E.res g' z i i)⁻¹‖ ≤ B_inv := by
        simpa only [minorRes_empty] using
          norm_inv_minorRes_le_of_opNorm E hM_nn (l2_opNorm_mat_le_det E hg') hz
            (Finset.notMem_empty i)
      rw [rowFluct_def]
      have hce : ‖rowCondExp E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ ≤ B_inv := by
        refine (norm_rowCondExp_le_rowCondExpReal E i _ g).trans ?_
        have hcont : Continuous (fun g' ↦ (E.res g' z i i)⁻¹) := by
          simpa only [minorRes_empty] using continuous_inv_minorRes E hz (Finset.notMem_empty i)
        exact rowCondExpReal_le_const_of_support E i hB_nn hcont.norm.stronglyMeasurable
          (fun g' hg' ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact hpt g' hg') hg
      calc _ ≤ ‖(E.res g z i i)⁻¹‖ + ‖rowCondExp E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖ :=
            norm_sub_le _ _
        _ ≤ B_inv + B_inv := add_le_add (hpt g hg) hce
        _ = 2 * B_inv := by ring
    have hcard : (((blockVerts E.T)ᶜ).card : ℝ) ≤ (N : ℝ) := by
      have : ((blockVerts E.T)ᶜ).card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
      simpa using (Nat.cast_le (α := ℝ)).mpr this
    calc _ ≤ (N : ℝ)⁻¹ * ∑ _i ∈ (blockVerts E.T)ᶜ, (2 * B_inv) :=
          h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity))
      _ = ((N : ℝ)⁻¹ * (((blockVerts E.T)ᶜ).card : ℝ)) * (2 * B_inv) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (2 * B_inv) := mul_le_mul_of_nonneg_right
          (by rw [← div_eq_inv_mul]; exact (div_le_one hNpos).mpr hcard) (by positivity)
      _ = 2 * B_inv := one_mul _
  have hsub : {g | t < ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
      rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖} ⊆ {g | t ^ (2 * p) ≤ F g} := by
    intro g hg
    exact pow_le_pow_left₀ ht.le (le_of_lt hg) (2 * p)
  have hmarkov : (Measure.pi E.ν).real {g | t ^ (2 * p) ≤ F g} ≤
      (∫ g, F g ∂(Measure.pi E.ν)) / t ^ (2 * p) := by
    rw [le_div_iff₀ (pow_pos ht (2 * p)), mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun g ↦ by dsimp only [F]; positivity)
      hF_int (t ^ (2 * p))
  have hmom := fluctuation_averaging_moment_le E hre hz hz2 hp hΦ_pos hΦ_le hN_le hΦZ_le1 hsmall hb2
    hΩ_m hΩ_B hΩ_close hΩ_off hΩ_Q0
  calc (Measure.pi E.ν).real {g | t < ‖((N : ℂ)⁻¹) * ∑ i ∈ (blockVerts E.T)ᶜ,
          rowFluct E i (fun g' ↦ (E.res g' z i i)⁻¹) g‖}
      ≤ (Measure.pi E.ν).real {g | t ^ (2 * p) ≤ F g} := measureReal_mono hsub
    _ ≤ (∫ g, F g ∂(Measure.pi E.ν)) / t ^ (2 * p) := hmarkov
    _ ≤ _ := div_le_div_of_nonneg_right hmom (by positivity)

end

end

end ProbabilityTheory
