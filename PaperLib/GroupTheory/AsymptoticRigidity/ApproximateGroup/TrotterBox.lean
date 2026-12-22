module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.Telescoping

/-!
# BCH–Trotter Box Injectivity and Span Containment

This module proves the core BCH–Trotter geometric theorems needed for the Breuillard–Green–Tao
progressive basis construction:

* `FiniteGleasonFrame.exists_eta_no_nontrivial_orderedBox_rel` and
  `FiniteGleasonFrame.exists_eta_injOn_evalOrderedBox_of_raw_upperTriangular`: injectivity of
  `evalOrderedBox` on `orderedBox k (fun i ↦ η / ν(u i n)) 2` for linearly independent rescaled
  directions with raw upper-triangular commutators.
* `FiniteGleasonFrame.mem_span_of_pow_mem_orderedBox` and
  `FiniteGleasonFrame.mem_span_of_pow_mem_noncommProgression_of_raw_upperTriangular`:
  power-representability in an upper-triangular progression forces the Lie direction into the
  linear span of the basis directions.
-/

@[expose] public section

open Filter Topology Set Subgroup
open scoped Pointwise BigOperators commutatorElement

namespace Group

section TrotterBoxCore

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

private lemma map_evalOrderedBox {G H : Type*} [Group G] [Group H] (φ : G →* H) {r : ℕ}
    (u : Fin r → G) (m : Fin r → ℤ) :
    φ (evalOrderedBox u m) = evalOrderedBox (fun i ↦ φ (u i)) m := by
  rw [evalOrderedBox_def, evalOrderedBox_def, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ map_zpow φ (u i) (m i)))

private lemma list_prod_inv_eq_reverse {G : Type*} [Group G] (L : List G) :
    L.prod⁻¹ = (L.map (·⁻¹)).reverse.prod := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.prod_cons, mul_inv_rev, ih, List.map_cons, List.reverse_cons,
      List.prod_append, List.prod_nil, mul_one]

private lemma evalOrderedBox_inv {G : Type*} [Group G] {r : ℕ} (u : Fin r → G) (m : Fin r → ℤ) :
    (evalOrderedBox u m)⁻¹ = (List.ofFn fun i : Fin r ↦ u i ^ (-m i)).reverse.prod := by
  rw [evalOrderedBox_def, list_prod_inv_eq_reverse, List.map_ofFn]
  exact congrArg List.prod (congrArg List.reverse
    (congrArg List.ofFn (funext fun i ↦ by simp [zpow_neg])))

private lemma ultraGroup_list_prod_tb :
    ∀ (gs : List M.liftSubgroup) (xs : List (∀ n, seq.G n)),
      gs.length = xs.length →
      (∀ (i : ℕ) (h₁ : i < gs.length) (h₂ : i < xs.length),
        UltraGroup.mk (xs[i]) = (gs[i]).val.val) →
      UltraGroup.mk (fun n ↦ (xs.map fun x ↦ x n).prod) = gs.prod.val.val
  | [], [], _, _ => by
    simp only [List.map_nil, List.prod_nil]
    rfl
  | g :: gs, x :: xs, hlen, hmatch => by
    have h0 : UltraGroup.mk x = g.val.val := hmatch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have htl := ultraGroup_list_prod_tb gs xs (Nat.succ.inj hlen) fun i h₁ h₂ ↦
      hmatch (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
    have hmul : (g :: gs).prod.val.val = g.val.val * gs.prod.val.val := rfl
    rw [hmul, ← h0, ← htl]
    exact Quotient.sound (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma ultraGroup_list_ofFn_prod_tb {k : ℕ} (g : Fin k → M.liftSubgroup)
    (x : Fin k → ∀ n, seq.G n) (hx : ∀ i, UltraGroup.mk (x i) = (g i).val.val) :
    UltraGroup.mk (fun n ↦ (List.ofFn fun i : Fin k ↦ x i n).prod) =
        (List.ofFn g).prod.val.val := by
  have h1 := ultraGroup_list_prod_tb (List.ofFn g) (List.ofFn x) (by simp) fun i h₁ h₂ ↦ by
    simp only [List.getElem_ofFn]; exact hx ⟨i, by simpa using h₁⟩
  simpa [List.map_ofFn, Function.comp_def] using h1

private lemma ultraGroup_list_ofFn_reverse_prod_tb {k : ℕ} (g : Fin k → M.liftSubgroup)
    (x : Fin k → ∀ n, seq.G n) (hx : ∀ i, UltraGroup.mk (x i) = (g i).val.val) :
    UltraGroup.mk (fun n ↦ (List.ofFn fun i : Fin k ↦ x i n).reverse.prod) =
      (List.ofFn g).reverse.prod.val.val := by
  have h1 := ultraGroup_list_prod_tb (List.ofFn g).reverse (List.ofFn x).reverse (by simp)
    fun i h₁ h₂ ↦ by
      simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
      exact hx ⟨k - 1 - i, by simp only [List.length_reverse, List.length_ofFn] at h₁; omega⟩
  simpa [List.map_reverse, List.map_ofFn, Function.comp_def] using h1

private lemma tendsto_floor_div_mul_ultra {R : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < R n)
    (hlim : Tendsto R (ultraFilter : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n ↦ ((⌊c / R n⌋₊ : ℕ) : ℝ) * R n) (ultraFilter : Filter ℕ) (𝓝 c) ∧
    ∀ᶠ n in (ultraFilter : Filter ℕ), ((⌊c / R n⌋₊ : ℕ) : ℝ) * R n ≤ c := by
  constructor
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hsm := (Metric.tendsto_nhds.mp hlim) ε hε
    refine (hpos.and hsm).mono fun n ⟨hpn, hsn⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hpn] at hsn
    have hle : ((⌊c / R n⌋₊ : ℕ) : ℝ) * R n ≤ c :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (le_of_lt hc) (le_of_lt hpn)))
        (le_of_lt hpn)).trans_eq (div_mul_cancel₀ _ (ne_of_gt hpn))
    have hgt : c < (((⌊c / R n⌋₊ : ℕ) : ℝ) + 1) * R n := by
      have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (c / R n)) hpn
      rwa [div_mul_cancel₀ _ (ne_of_gt hpn)] at h1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · refine hpos.mono fun n hpn ↦ ?_
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (le_of_lt hc) (le_of_lt hpn)))
      (le_of_lt hpn)).trans_eq (div_mul_cancel₀ _ (ne_of_gt hpn))

/-- **No Nontrivial Small Ordered-Box Relation**: if `u : Fin k → ∀ n, seq.G n` has infinitesimal
positive Gleason norms with linearly independent rescaled Lie directions `X : Fin k → LieSpace M.D`,
then there exists `η > 0` such that a.e. no nonzero `e : Fin k → ℤ` with
`∀ i, |(e i : ℝ)| * gleasonNorm (S.B n) (u i n) ≤ η` has zero Gleason norm for
`evalOrderedBox (fun i ↦ u i n) e`. -/
theorem FiniteGleasonFrame.exists_eta_no_nontrivial_orderedBox_rel (F : FiniteGleasonFrame S)
    {k : ℕ} {u : Fin k → ∀ n, seq.G n} {X : Fin k → LieSpace M.D}
    (hli : LinearIndependent ℝ X)
    (hu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u i n))
    (hu_lim : ∀ i, Tendsto (fun n ↦ gleasonNorm (S.B n) (u i n))
      (ultraFilter : Filter ℕ) (𝓝 0))
    (hu_X : ∀ i (t : ℝ), ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        u i n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ)⌋) =
        g.val.val ∧
      M.projL g = LieSpace.exp (t • X i)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ e : Fin k → ℤ, e ≠ 0 →
        (∀ i : Fin k, |(e i : ℝ)| * gleasonNorm (S.B n) (u i n) ≤ η) →
        0 < gleasonNorm (S.B n) (evalOrderedBox (fun i ↦ u i n) e) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, Filter.Eventually.of_forall fun _ e he ↦
      False.elim (he (funext fun i ↦ Fin.elim0 i))⟩
  by_contra hno
  push Not at hno
  have hbad : ∀ m : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ e : Fin k → ℤ, e ≠ 0 ∧
        (∀ i : Fin k, |(e i : ℝ)| * gleasonNorm (S.B n) (u i n) ≤ 1 / ((m + 1 : ℕ) : ℝ)) ∧
        gleasonNorm (S.B n) (evalOrderedBox (fun i ↦ u i n) e) = 0 := fun m ↦ by
    have hnot := hno (1 / ((m + 1 : ℕ) : ℝ)) (by positivity)
    refine hnot.mono fun n ⟨e, he_ne, he_bd, he_le⟩ ↦
      ⟨e, he_ne, he_bd, le_antisymm he_le (gleasonNorm_nonneg _ _)⟩
  obtain ⟨d, hd_top, hd_bad⟩ := exists_ultraFilter_diag hbad
  let e : ℕ → Fin k → ℤ := fun n ↦
    if h : ∃ e₀ : Fin k → ℤ, e₀ ≠ 0 ∧
        (∀ i : Fin k, |(e₀ i : ℝ)| * gleasonNorm (S.B n) (u i n) ≤ 1 / ((d n + 1 : ℕ) : ℝ)) ∧
        gleasonNorm (S.B n) (evalOrderedBox (fun i ↦ u i n) e₀) = 0
    then h.choose else 0
  have he_ev : ∀ᶠ n in (ultraFilter : Filter ℕ),
      e n ≠ 0 ∧
      (∀ i : Fin k, |(e n i : ℝ)| * gleasonNorm (S.B n) (u i n) ≤ 1 / ((d n + 1 : ℕ) : ℝ)) ∧
      gleasonNorm (S.B n) (evalOrderedBox (fun i ↦ u i n) (e n)) = 0 :=
    hd_bad.mono fun n hn ↦ by
      simpa only [e, dite_eq_left_of_eq_true (eq_true hn)] using hn.choose_spec
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let R : ℕ → ℝ := fun n ↦ Finset.univ.sup' hne (fun i : Fin k ↦
    |(e n i : ℝ)| * gleasonNorm (S.B n) (u i n))
  have hu_pos_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin k, 0 < gleasonNorm (S.B n) (u i n) :=
    Filter.eventually_all.mpr hu_pos
  have hR_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < R n := by
    refine (he_ev.and hu_pos_all).mono fun n ⟨⟨hne0, _, _⟩, hposn⟩ ↦ ?_
    have hex : ∃ i : Fin k, e n i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne0 (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hi_pos : 0 < |(e n i : ℝ)| * gleasonNorm (S.B n) (u i n) :=
      mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hi)) (hposn i)
    exact lt_of_lt_of_le hi_pos
      (Finset.le_sup' (f := fun j : Fin k ↦ |(e n j : ℝ)| * gleasonNorm (S.B n) (u j n))
        (Finset.mem_univ i))
  have hR_lim : Tendsto R (ultraFilter : Filter ℕ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    refine ((hd_top m).and (he_ev.and hR_pos)).mono fun n ⟨hdm, ⟨_, hbd, _⟩, hRp⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hRp]
    have hR_le : R n ≤ 1 / ((d n + 1 : ℕ) : ℝ) :=
      Finset.sup'_le hne _ fun i _ ↦ hbd i
    have hm_lt : (m : ℝ) < ((d n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hdm
    have hdiv : 1 / ((d n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((d n + 1 : ℕ) : ℝ))]
      have h1 : 1 < ε * (m : ℝ) := by have := (div_lt_iff₀ hε).mp hm; linarith
      nlinarith
    exact lt_of_le_of_lt hR_le hdiv
  let i_max : ℕ → Fin k := fun n ↦
    (Finset.exists_mem_eq_sup' hne (fun i : Fin k ↦
      |(e n i : ℝ)| * gleasonNorm (S.B n) (u i n))).choose
  have hi_max_eq : ∀ n, |(e n (i_max n) : ℝ)| * gleasonNorm (S.B n) (u (i_max n) n) = R n :=
    fun n ↦ (Finset.exists_mem_eq_sup' hne (fun i : Fin k ↦
      |(e n i : ℝ)| * gleasonNorm (S.B n) (u i n))).choose_spec.2.symm
  obtain ⟨i₀, -, hi₀_ev⟩ := exists_mem_finset_eventually_eq_ultra Finset.univ i_max
    (Filter.Eventually.of_forall fun _ ↦ Finset.mem_univ _)
  let b_seq : Fin k → ℕ → ℝ := fun i n ↦ (e n i : ℝ) * gleasonNorm (S.B n) (u i n) / R n
  have hb_ex : ∀ i : Fin k, ∃ b ∈ Set.Icc (-1 : ℝ) 1,
      Tendsto (b_seq i) (ultraFilter : Filter ℕ) (𝓝 b) := fun i ↦ by
    refine exists_tendsto_ultraFilter_of_isCompact isCompact_Icc ?_
    refine hR_pos.mono fun n hRp ↦ abs_le.mp ?_
    dsimp only [b_seq]
    rw [abs_div, abs_mul, abs_of_nonneg (gleasonNorm_nonneg _ _), abs_of_pos hRp,
      div_le_one hRp]
    exact Finset.le_sup' (f := fun j : Fin k ↦ |(e n j : ℝ)| * gleasonNorm (S.B n) (u j n))
      (Finset.mem_univ i)
  let b : Fin k → ℝ := fun i ↦ (hb_ex i).choose
  have hb_abs : ∀ i : Fin k, |b i| ≤ 1 := fun i ↦ abs_le.mpr (hb_ex i).choose_spec.1
  have hb_lim : ∀ i : Fin k, Tendsto (b_seq i) (ultraFilter : Filter ℕ) (𝓝 (b i)) :=
    fun i ↦ (hb_ex i).choose_spec.2
  have hbi₀_abs : |b i₀| = 1 := by
    have h1 : Tendsto (fun n ↦ |b_seq i₀ n|) (ultraFilter : Filter ℕ) (𝓝 |b i₀|) :=
      (hb_lim i₀).abs
    have h2 : Tendsto (fun n ↦ |b_seq i₀ n|) (ultraFilter : Filter ℕ) (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      refine (hi₀_ev.and hR_pos).mono fun n ⟨him, hRp⟩ ↦ ?_
      dsimp only [b_seq]
      rw [abs_div, abs_mul, abs_of_nonneg (gleasonNorm_nonneg _ _), abs_of_pos hRp, ← him,
        hi_max_eq n, div_self (ne_of_gt hRp)]
    exact tendsto_nhds_unique h1 h2
  let V : LieSpace M.D := ∑ i : Fin k, b i • X i
  have hV_ne : V ≠ 0 := fun h0 ↦ by
    have hbi0 := Fintype.linearIndependent_iff.mp hli b h0 i₀
    rw [hbi0, abs_zero] at hbi₀_abs
    norm_num at hbi₀_abs
  have hV_pos : 0 < ‖V‖ := norm_pos_iff.mpr hV_ne
  obtain ⟨rB, hrB_pos, hbch_list⟩ := LieSpace.exists_exp_list_prod_close M.D
  let SX : ℝ := (∑ i : Fin k, ‖X i‖) + 1
  have hSX_pos : 0 < SX := by
    have : 0 ≤ ∑ i : Fin k, ‖X i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    linarith
  let CB : ℝ := 4 * M.D.cConj ^ 2 * M.D.cComm / M.D.δ
  have hCB_nn : 0 ≤ CB := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt M.D.cComm_pos))
    (le_of_lt M.D.δ_pos)
  let Ctrot : ℝ := F.cConj ^ k * F.cConj * F.cComm * ((k : ℝ) * (F.δ / 2)) ^ 2 + 1
  have hCtrot_pos : 0 < Ctrot := by
    have h1 : 0 ≤ F.cConj := le_trans zero_le_one F.cConj_ge_one
    have h2 : 0 ≤ F.cComm := le_of_lt F.cComm_pos
    have h3 : 0 ≤ F.cConj ^ k * F.cConj * F.cComm * ((k : ℝ) * (F.δ / 2)) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 _) h1) h2) (sq_nonneg _)
    dsimp only [Ctrot]; linarith
  let t : ℝ := min (1 / (k : ℝ))
    (min (rB / (2 * SX))
      (min (‖V‖ / (2 * (CB * SX ^ 2 + 1)))
        (min (M.D.δ / (4 * ‖V‖))
          ((M.D.δ * F.δ * ‖V‖) / (16 * Ctrot)))))
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_pos : 0 < t := lt_min (div_pos one_pos hkR)
    (lt_min (div_pos hrB_pos (by positivity))
      (lt_min (div_pos hV_pos (by nlinarith [sq_nonneg SX]))
        (lt_min (div_pos M.D.δ_pos (by positivity))
          (div_pos (by have := M.D.δ_pos; have := F.δ_pos; positivity) (by positivity)))))
  have ht_k : t * (k : ℝ) ≤ 1 := by
    have h1 : t ≤ 1 / (k : ℝ) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hkR)
    rwa [one_div_mul_cancel (ne_of_gt hkR)] at h2
  have ht_rB : t * SX < rB := by
    have h1 : t ≤ rB / (2 * SX) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hSX_pos)
    have hsimp : rB / (2 * SX) * SX = rB / 2 := by field_simp [ne_of_gt hSX_pos]
    linarith
  have ht_bch : CB * SX ^ 2 * t ≤ ‖V‖ / 2 := by
    have h1 : t ≤ ‖V‖ / (2 * (CB * SX ^ 2 + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden : 0 < CB * SX ^ 2 + 1 := by nlinarith [sq_nonneg SX]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hden)
    have hsimp : (CB * SX ^ 2 + 1) * (‖V‖ / (2 * (CB * SX ^ 2 + 1))) = ‖V‖ / 2 := by
      field_simp [ne_of_gt hden]
    nlinarith [sq_nonneg SX]
  have ht_δ : t * ‖V‖ ≤ M.D.δ / 4 := by
    have h1 : t ≤ M.D.δ / (4 * ‖V‖) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hV_pos)
    have hsimp : M.D.δ / (4 * ‖V‖) * ‖V‖ = M.D.δ / 4 := by field_simp [ne_of_gt hV_pos]
    linarith
  have ht_contra : (2 / F.δ) * Ctrot * t < (M.D.δ / 4) * ‖V‖ := by
    have h1 : t ≤ (M.D.δ * F.δ * ‖V‖) / (16 * Ctrot) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by have := F.δ_pos; positivity : 0 ≤ (2 / F.δ) * Ctrot)
    have hsimp : (2 / F.δ) * Ctrot * ((M.D.δ * F.δ * ‖V‖) / (16 * Ctrot)) =
        (M.D.δ / 8) * ‖V‖ := by
      field_simp [ne_of_gt F.δ_pos, ne_of_gt hCtrot_pos]; ring
    have hpos_rhs : 0 < M.D.δ * ‖V‖ := mul_pos M.D.δ_pos hV_pos
    linarith
  let N : ℕ → ℕ := fun n ↦ ⌊t * (F.δ / 2) / R n⌋₊
  obtain ⟨hNR_lim, hNR_le⟩ :=
    tendsto_floor_div_mul_ultra (mul_pos ht_pos (half_pos F.δ_pos)) hR_pos hR_lim
  let Mu : Fin k → ℕ → ℕ := fun i n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊
  have hMu_top : ∀ i, Tendsto (fun n ↦ (Mu i n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    fun i ↦ (F.exists_oneParam_of_gleasonNorm_tendsto_zero (hu_pos i) (hu_lim i)).choose_spec.2.1
  have hMu_prod_lim := fun i ↦ tendsto_rescale_prod_ultra F (hu_pos i) (hu_lim i)
  have hMu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mu i n : ℝ) :=
    fun i ↦ (tendsto_atTop.mp (hMu_top i) 1).mono fun _ h ↦ by linarith
  have hgu_ex : ∀ i : Fin k, ∃ gu : M.liftSubgroup,
      UltraGroup.mk (fun n ↦ (u i n ^ e n i) ^ N n) = gu.val.val ∧
      M.projL gu = LieSpace.exp ((t * b i) • X i) := fun i ↦ by
    have hratio : Tendsto (fun n ↦ (((e n i * (N n : ℤ) : ℤ) : ℝ)) / (Mu i n : ℝ))
        (ultraFilter : Filter ℕ) (𝓝 (t * b i)) := by
      have h1 := ((hb_lim i).mul hNR_lim).div (hMu_prod_lim i) (by linarith [F.δ_pos])
      have hlim_eq : b i * (t * (F.δ / 2)) / (F.δ / 2) = t * b i := by
        field_simp [ne_of_gt F.δ_pos]
      rw [hlim_eq] at h1
      refine h1.congr' ?_
      refine (hR_pos.and ((hu_pos i).and (hMu_pos i))).mono fun n ⟨hRp, hup, hMup⟩ ↦ ?_
      have hMup' : (⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℝ) ≠ 0 := ne_of_gt hMup
      dsimp only [b_seq, N, Mu, Pi.div_apply]
      push_cast
      field_simp [ne_of_gt hRp, ne_of_gt hup, hMup']
    obtain ⟨gu, hgu_eq, hgu_proj⟩ :=
      F.projL_zpow_of_tendsto_ratio (hu_pos i) (hMu_top i) (hu_X i (t * b i)) hratio
    refine ⟨gu, ?_, hgu_proj⟩
    rw [← hgu_eq]
    refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [← zpow_natCast, ← zpow_mul]
  let gu : Fin k → M.liftSubgroup := fun i ↦ (hgu_ex i).choose
  have hgu_eq : ∀ i, UltraGroup.mk (fun n ↦ (u i n ^ e n i) ^ N n) = (gu i).val.val :=
    fun i ↦ (hgu_ex i).choose_spec.1
  have hgu_proj : ∀ i, M.projL (gu i) = LieSpace.exp ((t * b i) • X i) :=
    fun i ↦ (hgu_ex i).choose_spec.2
  let gz : M.liftSubgroup := (List.ofFn gu).prod
  let L : ∀ n, List (seq.G n) := fun n ↦ List.ofFn fun i : Fin k ↦ u i n ^ e n i
  let z : ∀ n, seq.G n := fun n ↦ ((L n).map (· ^ N n)).prod
  have hgz_eq : UltraGroup.mk z = gz.val.val := by
    have h1 := ultraGroup_list_ofFn_prod_tb gu (fun i n ↦ (u i n ^ e n i) ^ N n) hgu_eq
    convert h1 using 2; funext n; simp [z, L, List.map_ofFn, Function.comp_def]
  let xs : List (LieSpace M.D) := List.ofFn fun i : Fin k ↦ (t * b i) • X i
  have hgz_proj : M.projL gz = (xs.map LieSpace.exp).prod := by
    dsimp only [gz, xs]
    rw [map_list_prod, List.map_ofFn, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext hgu_proj))
  have hxs_sum : xs.sum = t • V := by
    dsimp only [xs, V]
    rw [List.sum_ofFn, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  have hxs_norm : (xs.map (‖·‖)).sum ≤ t * SX := by
    dsimp only [xs, SX]
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    have h1 : (∑ i : Fin k, ‖(t * b i) • X i‖) ≤ t * ∑ i : Fin k, ‖X i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb_abs i) (norm_nonneg (X i)))
        (le_of_lt ht_pos)
      linarith
    linarith
  obtain ⟨Z, hZ_exp, hZ_err⟩ := hbch_list xs (lt_of_le_of_lt hxs_norm ht_rB)
  have hZ_diff : ‖Z - t • V‖ ≤ CB * SX ^ 2 * t ^ 2 := by
    rw [← hxs_sum]
    have hnn : 0 ≤ (xs.map (‖·‖)).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg y
    have hsq := pow_le_pow_left₀ hnn hxs_norm 2
    have h1 := mul_le_mul_of_nonneg_left hsq hCB_nn
    have h2 : CB * (t * SX) ^ 2 = CB * SX ^ 2 * t ^ 2 := by ring
    linarith
  have hZ_lo : (t * ‖V‖) / 2 ≤ ‖Z‖ := by
    have htri : ‖t • V‖ ≤ ‖Z‖ + ‖Z - t • V‖ := by
      have : t • V = Z - (Z - t • V) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at htri
    have hsq : CB * SX ^ 2 * t ^ 2 ≤ (t * ‖V‖) / 2 := by
      have := mul_le_mul_of_nonneg_right ht_bch (le_of_lt ht_pos)
      linarith
    linarith
  have hZ_hi : ‖Z‖ ≤ M.D.δ / 2 := by
    have htri : ‖Z‖ ≤ ‖t • V‖ + ‖Z - t • V‖ := by
      have : Z = t • V + (Z - t • V) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at htri
    have hsq : CB * SX ^ 2 * t ^ 2 ≤ (t * ‖V‖) / 2 := by
      have := mul_le_mul_of_nonneg_right ht_bch (le_of_lt ht_pos)
      linarith
    linarith
  have hlo_lie : (M.D.δ / 4) * ‖V‖ * t ≤ gleasonNorm M.D.U₀ (M.projL gz) := by
    rw [hgz_proj, hZ_exp]
    have hge := LieSpace.gleasonNorm_exp_ge hZ_hi
    have h1 := mul_le_mul_of_nonneg_left hZ_lo (by linarith [M.D.δ_pos] : 0 ≤ M.D.δ / 2)
    linarith
  have hz_le : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (z n) ≤ Ctrot * t ^ 2 := by
    refine (S.B_props.and (F.escape_sum.and (F.conj_le.and (F.comm_le.and
        (he_ev.and hNR_le))))).mono
      fun n ⟨⟨_, _, hBinv⟩, hδn, hconjn, hcommn, ⟨_, _, hw0⟩, hNR⟩ ↦ ?_
    have hL_sum : ((L n).map (gleasonNorm (S.B n))).sum ≤ (k : ℝ) * R n := by
      dsimp only [L]
      rw [List.map_ofFn, List.sum_ofFn]
      have h1 : (∑ i : Fin k, gleasonNorm (S.B n) (u i n ^ e n i)) ≤ ∑ _i : Fin k, R n :=
        Finset.sum_le_sum fun i _ ↦ (gleasonNorm_zpow_le hBinv _ _).trans
          (Finset.le_sup' (f := fun j : Fin k ↦ |(e n j : ℝ)| * gleasonNorm (S.B n) (u j n))
            (Finset.mem_univ i))
      simpa using h1
    have hL_nn : 0 ≤ ((L n).map (gleasonNorm (S.B n))).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact gleasonNorm_nonneg _ a
    have hNL_le : (N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum ≤
        t * (k : ℝ) * (F.δ / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hL_sum (Nat.cast_nonneg (N n))
      have h2 := mul_le_mul_of_nonneg_left hNR (Nat.cast_nonneg k)
      linarith
    have hNL_lt : (N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum < F.δ := by
      have h1 : t * (k : ℝ) * (F.δ / 2) ≤ 1 * (F.δ / 2) :=
        mul_le_mul_of_nonneg_right ht_k (by linarith [F.δ_pos])
      linarith [F.δ_pos]
    have htr := gleasonNorm_list_prod_pow_mul_inv_le F.cConj_ge_one (le_of_lt F.cComm_pos)
      hδn hconjn hcommn hNL_lt
    have hlen : (L n).length = k := by simp [L]
    rw [hlen] at htr
    have hpow0 : gleasonNorm (S.B n) ((L n).prod ^ N n) = 0 := by
      have hle0 : gleasonNorm (S.B n) ((L n).prod ^ N n) ≤
          (N n : ℝ) * gleasonNorm (S.B n) (L n).prod := gleasonNorm_pow_le _ _ _
      have hprod_eq : (L n).prod = evalOrderedBox (fun i ↦ u i n) (e n) := rfl
      rw [hprod_eq, hw0, mul_zero] at hle0
      exact le_antisymm hle0 (gleasonNorm_nonneg _ _)
    have hz_eq : gleasonNorm (S.B n) (z n) ≤
        gleasonNorm (S.B n) ((L n).prod ^ N n * (z n)⁻¹) := by
      rw [← gleasonNorm_inv hBinv (z n)]
      have hmul : (z n)⁻¹ = ((L n).prod ^ N n)⁻¹ * ((L n).prod ^ N n * (z n)⁻¹) := by group
      conv_lhs => rw [hmul]
      have htri := gleasonNorm_mul_le (S.B n) ((L n).prod ^ N n)⁻¹ ((L n).prod ^ N n * (z n)⁻¹)
      rw [gleasonNorm_inv hBinv, hpow0, zero_add] at htri
      exact htri
    have hsq_le : ((N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum) ^ 2 ≤
        (t * (k : ℝ) * (F.δ / 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hL_nn) hNL_le 2
    have hfac_nn : 0 ≤ F.cConj ^ k * F.cConj * F.cComm :=
      mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one F.cConj_ge_one) _)
        (le_trans zero_le_one F.cConj_ge_one)) (le_of_lt F.cComm_pos)
    have htr' : gleasonNorm (S.B n) ((L n).prod ^ N n * (z n)⁻¹) ≤ Ctrot * t ^ 2 := by
      calc gleasonNorm (S.B n) ((L n).prod ^ N n * (z n)⁻¹)
          ≤ F.cConj ^ k * (N n : ℝ) ^ 2 * F.cConj * F.cComm *
              (((L n).map (gleasonNorm (S.B n))).sum) ^ 2 := htr
        _ = (F.cConj ^ k * F.cConj * F.cComm) *
              ((N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum) ^ 2 := by ring
        _ ≤ (F.cConj ^ k * F.cConj * F.cComm) * (t * (k : ℝ) * (F.δ / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le hfac_nn
        _ = (F.cConj ^ k * F.cConj * F.cComm * ((k : ℝ) * (F.δ / 2)) ^ 2) * t ^ 2 := by ring
        _ ≤ Ctrot * t ^ 2 :=
            mul_le_mul_of_nonneg_right (by dsimp only [Ctrot]; linarith) (sq_nonneg t)
    exact hz_eq.trans htr'
  have hhi_lie := F.gleasonNorm_projL_le_of_eventually_le hgz_eq
    (mul_nonneg (le_of_lt hCtrot_pos) (sq_nonneg t)) hz_le
  have hfin : (M.D.δ / 4) * ‖V‖ * t ≤ (2 / F.δ) * Ctrot * t * t := by
    have := hlo_lie.trans hhi_lie; linarith
  have hcancel := le_of_mul_le_mul_right hfin ht_pos
  linarith

/-- **Ordered-Box Injectivity from Linear Independence and Raw Upper-Triangularity**: there exists
`η₀ > 0` such that a.e., for every `0 < η ≤ η₀`, `evalOrderedBox` on the quotient generators is
injective on `orderedBox k (fun i ↦ η / gleasonNorm (S.B n) (u i n)) 2`. -/
theorem FiniteGleasonFrame.exists_eta_injOn_evalOrderedBox_of_raw_upperTriangular
    (F : FiniteGleasonFrame S) {k : ℕ} {u : Fin k → ∀ n, seq.G n} {X : Fin k → LieSpace M.D}
    (hli : LinearIndependent ℝ X)
    (hu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u i n))
    (hu_lim : ∀ i, Tendsto (fun n ↦ gleasonNorm (S.B n) (u i n))
      (ultraFilter : Filter ℕ) (𝓝 0))
    (hu_X : ∀ i (t : ℝ), ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        u i n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ)⌋) =
        g.val.val ∧
      M.projL g = LieSpace.exp (t • X i))
    {ρ C_raw : ℝ} (hC_raw : 0 ≤ C_raw)
    (hraw : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_mem : ∀ i : Fin k, u i n ∈ gleasonBallSubgroup (S.B n) ρ),
        ∀ i j : Fin k, i < j → ∀ b₁ b₂ : Bool,
          ⁅signedGen (QuotientGroup.mk ⟨u i n, hu_mem i⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₁,
            signedGen (QuotientGroup.mk ⟨u j n, hu_mem j⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₂⁆ ∈
            noncommProgression
              (tailGen (fun l ↦ (QuotientGroup.mk ⟨u l n, hu_mem l⟩ :
                gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j)
              (fun m ↦ C_raw * gleasonNorm (S.B n) (u i n) * gleasonNorm (S.B n) (u j n) /
                gleasonNorm (S.B n) (u (tailIdx j m) n))) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_mem : ∀ i : Fin k, u i n ∈ gleasonBallSubgroup (S.B n) ρ),
        ∀ η : ℝ, 0 < η → η ≤ η₀ →
          Set.InjOn
            (evalOrderedBox (fun i ↦ (QuotientGroup.mk ⟨u i n, hu_mem i⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)))
            (orderedBox k (fun i ↦ η / gleasonNorm (S.B n) (u i n)) 2) := by
  obtain ⟨η₁, hη₁_pos, hnorel⟩ :=
    F.exists_eta_no_nontrivial_orderedBox_rel hli hu_pos hu_lim hu_X
  let B_hc : ℝ := hallCollectBound k 1
  have hB1 : 1 ≤ B_hc := one_le_hallCollectBound k zero_le_one
  have hB_pos : 0 < B_hc := lt_of_lt_of_le zero_lt_one hB1
  let η₀ : ℝ := min (1 / (C_raw + 1)) (η₁ / B_hc)
  have hη₀_pos : 0 < η₀ := lt_min (div_pos one_pos (by linarith)) (div_pos hη₁_pos hB_pos)
  refine ⟨η₀, hη₀_pos, ?_⟩
  have hu_pos_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin k, 0 < gleasonNorm (S.B n) (u i n) :=
    Filter.eventually_all.mpr hu_pos
  refine (hnorel.and (hraw.and hu_pos_all)).mono
    fun n ⟨hnoreln, hrawn, hposn⟩ hBinv _ hu_mem η hη_pos hη_le m₁ hm₁ m₂ hm₂ heq ↦ ?_
  by_contra hne
  let qmk : gleasonBallSubgroup (S.B n) ρ →*
      gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ :=
    QuotientGroup.mk' _
  let uq : Fin k → gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ :=
    fun i ↦ qmk ⟨u i n, hu_mem i⟩
  let P₀ : Nilprogression (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) k :=
    ⟨uq, fun i ↦ η / gleasonNorm (S.B n) (u i n)⟩
  have hut : P₀.IsUpperTriangular (C_raw * η) :=
    Nilprogression.isUpperTriangular_of_raw uq (fun i ↦ gleasonNorm (S.B n) (u i n)) hposn hη_pos
      (hrawn hBinv hu_mem)
  obtain ⟨e, he_ne, he_one, he_bd⟩ := exists_evalOrderedBox_eq_one_of_eq P₀
    (mul_nonneg hC_raw (le_of_lt hη_pos))
    (fun i ↦ div_pos hη_pos (hposn i)) hut hm₁ hm₂ hne heq
  have hCη_le : C_raw * η ≤ 1 := by
    have h1 : η ≤ 1 / (C_raw + 1) := hη_le.trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hC_raw
    have h3 : C_raw * (1 / (C_raw + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]; linarith
    exact h2.trans h3
  have he_norm_bd : ∀ i : Fin k, |(e i : ℝ)| * gleasonNorm (S.B n) (u i n) ≤ η₁ := fun i ↦ by
    have h1 := mul_le_mul_of_nonneg_right (he_bd i) (le_of_lt (hposn i))
    dsimp only [P₀] at h1
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt (hposn i))] at h1
    have hmono : hallCollectBound k (C_raw * η) ≤ B_hc :=
      hallCollectBound_mono_rank_const le_rfl (mul_nonneg hC_raw (le_of_lt hη_pos)) hCη_le
    have h2 : hallCollectBound k (C_raw * η) * η ≤ B_hc * η₀ :=
      mul_le_mul hmono hη_le (le_of_lt hη_pos) (le_of_lt hB_pos)
    have h3 : B_hc * η₀ ≤ η₁ := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 / (C_raw + 1)) (η₁ / B_hc))
        (le_of_lt hB_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hB_pos)] at this
    exact h1.trans (h2.trans h3)
  have hpos_eval := hnoreln e he_ne he_norm_bd
  let g_sub : gleasonBallSubgroup (S.B n) ρ :=
    evalOrderedBox (fun i : Fin k ↦ (⟨u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ)) e
  have hg_val : g_sub.val = evalOrderedBox (fun i ↦ u i n) e :=
    map_evalOrderedBox (gleasonBallSubgroup (S.B n) ρ).subtype _ e
  have hq_eval : qmk g_sub = evalOrderedBox uq e := map_evalOrderedBox qmk _ e
  have hzero : gleasonNorm (S.B n) (evalOrderedBox (fun i ↦ u i n) e) = 0 := by
    rw [← hg_val, ← quotGleasonNorm_mk (hBinv := hBinv) (ρ := ρ) g_sub]
    change quotGleasonNorm (S.B n) hBinv ρ (qmk g_sub) = 0
    rw [hq_eval, he_one, quotGleasonNorm_one]
  linarith

/-- **Span Containment from Ordered-Box Power Representation**: if `v n ^ E` agrees modulo
Gleason-zero elements with an ordered product `evalOrderedBox (fun i ↦ u i n) (m n)` whose
exponents satisfy `|(m n i : ℝ)| * ν(u i n) ≤ C * ν(v n)` a.e., then the rescaled Lie direction `Y`
of `v` lies in `Submodule.span ℝ (Set.range X)`. -/
theorem FiniteGleasonFrame.mem_span_of_pow_mem_orderedBox (F : FiniteGleasonFrame S) {k : ℕ}
    {u : Fin k → ∀ n, seq.G n} {X : Fin k → LieSpace M.D}
    {v : ∀ n, seq.G n} {Y : LieSpace M.D}
    (hu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u i n))
    (hu_lim : ∀ i, Tendsto (fun n ↦ gleasonNorm (S.B n) (u i n))
      (ultraFilter : Filter ℕ) (𝓝 0))
    (hu_X : ∀ i (t : ℝ), ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        u i n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ)⌋) =
        g.val.val ∧
      M.projL g = LieSpace.exp (t • X i))
    (hv_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (v n))
    (hv_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (v n)) (ultraFilter : Filter ℕ) (𝓝 0))
    (hv_Y : ∀ t : ℝ, ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        v n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℕ) : ℝ)⌋) = g.val.val ∧
      M.projL g = LieSpace.exp (t • Y))
    {E : ℕ} (hE : 1 ≤ E) {C : ℝ} (hC : 0 ≤ C) (m : ℕ → Fin k → ℤ)
    (hm_bd : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin k, |(m n i : ℝ)| * gleasonNorm (S.B n) (u i n) ≤ C * gleasonNorm (S.B n) (v n))
    (hrel : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (v n ^ E * (evalOrderedBox (fun i ↦ u i n) (m n))⁻¹) = 0) :
    Y ∈ Submodule.span ℝ (Set.range X) := by
  by_contra hYnot
  let a_seq : Fin k → ℕ → ℝ := fun i n ↦
    (m n i : ℝ) * gleasonNorm (S.B n) (u i n) / gleasonNorm (S.B n) (v n)
  have ha_ex : ∀ i : Fin k, ∃ a ∈ Set.Icc (-C) C,
      Tendsto (a_seq i) (ultraFilter : Filter ℕ) (𝓝 a) := fun i ↦ by
    refine exists_tendsto_ultraFilter_of_isCompact isCompact_Icc ?_
    refine (hm_bd.and hv_pos).mono fun n ⟨hbd, hvp⟩ ↦ abs_le.mp ?_
    dsimp only [a_seq]
    rw [abs_div, abs_mul, abs_of_nonneg (gleasonNorm_nonneg _ _), abs_of_pos hvp,
      div_le_iff₀ hvp]
    exact hbd i
  let a : Fin k → ℝ := fun i ↦ (ha_ex i).choose
  have ha_abs : ∀ i : Fin k, |a i| ≤ C := fun i ↦ abs_le.mpr (ha_ex i).choose_spec.1
  have ha_lim : ∀ i : Fin k, Tendsto (a_seq i) (ultraFilter : Filter ℕ) (𝓝 (a i)) :=
    fun i ↦ (ha_ex i).choose_spec.2
  let W : LieSpace M.D := (E : ℝ) • Y - ∑ i : Fin k, a i • X i
  have hW_ne : W ≠ 0 := fun h0 ↦ hYnot <| by
    have hsum_mem : ∑ i : Fin k, a i • X i ∈ Submodule.span ℝ (Set.range X) :=
      Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩)
    have hEY : (E : ℝ) • Y ∈ Submodule.span ℝ (Set.range X) := by
      rwa [sub_eq_zero.mp h0]
    have hEne : (E : ℝ) ≠ 0 := by exact_mod_cast (by omega : E ≠ 0)
    have h1 := Submodule.smul_mem _ (E : ℝ)⁻¹ hEY
    rwa [smul_smul, inv_mul_cancel₀ hEne, one_smul] at h1
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
  obtain ⟨rB, hrB_pos, hbch_list⟩ := LieSpace.exists_exp_list_prod_close M.D
  let Abd : ℝ := (E : ℝ) + (k : ℝ) * C
  have hAbd_pos : 0 < Abd := by
    have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
    have : 0 ≤ (k : ℝ) * C := mul_nonneg (Nat.cast_nonneg k) hC
    linarith
  let BX : ℝ := (E : ℝ) * ‖Y‖ + C * (∑ i : Fin k, ‖X i‖) + 1
  have hBX_pos : 0 < BX := by
    have h1 : 0 ≤ (E : ℝ) * ‖Y‖ := mul_nonneg (Nat.cast_nonneg E) (norm_nonneg Y)
    have h2 : 0 ≤ C * ∑ i : Fin k, ‖X i‖ :=
      mul_nonneg hC (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
    linarith
  let CB : ℝ := 4 * M.D.cConj ^ 2 * M.D.cComm / M.D.δ
  have hCB_nn : 0 ≤ CB := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt M.D.cComm_pos))
    (le_of_lt M.D.δ_pos)
  let Ctrot : ℝ := F.cConj ^ (k + 1) * F.cConj * F.cComm * (Abd * (F.δ / 2)) ^ 2 + 1
  have hCtrot_pos : 0 < Ctrot := by
    have h1 : 0 ≤ F.cConj := le_trans zero_le_one F.cConj_ge_one
    have h2 : 0 ≤ F.cComm := le_of_lt F.cComm_pos
    have h3 : 0 ≤ F.cConj ^ (k + 1) * F.cConj * F.cComm * (Abd * (F.δ / 2)) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 _) h1) h2) (sq_nonneg _)
    dsimp only [Ctrot]; linarith
  let t : ℝ := min (1 / Abd)
    (min (rB / (2 * BX))
      (min (‖W‖ / (2 * (CB * BX ^ 2 + 1)))
        (min (M.D.δ / (4 * ‖W‖))
          ((M.D.δ * F.δ * ‖W‖) / (16 * Ctrot)))))
  have ht_pos : 0 < t := lt_min (div_pos one_pos hAbd_pos)
    (lt_min (div_pos hrB_pos (by positivity))
      (lt_min (div_pos hW_pos (by nlinarith [sq_nonneg BX]))
        (lt_min (div_pos M.D.δ_pos (by positivity))
          (div_pos (by have := M.D.δ_pos; have := F.δ_pos; positivity) (by positivity)))))
  have ht_Abd : t * Abd ≤ 1 := by
    have h1 : t ≤ 1 / Abd := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hAbd_pos)
    rwa [one_div_mul_cancel (ne_of_gt hAbd_pos)] at h2
  have ht_rB : t * BX < rB := by
    have h1 : t ≤ rB / (2 * BX) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hBX_pos)
    have hsimp : rB / (2 * BX) * BX = rB / 2 := by field_simp [ne_of_gt hBX_pos]
    linarith
  have ht_bch : CB * BX ^ 2 * t ≤ ‖W‖ / 2 := by
    have h1 : t ≤ ‖W‖ / (2 * (CB * BX ^ 2 + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden : 0 < CB * BX ^ 2 + 1 := by nlinarith [sq_nonneg BX]
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hden)
    have hsimp : (CB * BX ^ 2 + 1) * (‖W‖ / (2 * (CB * BX ^ 2 + 1))) = ‖W‖ / 2 := by
      field_simp [ne_of_gt hden]
    nlinarith [sq_nonneg BX]
  have ht_δ : t * ‖W‖ ≤ M.D.δ / 4 := by
    have h1 : t ≤ M.D.δ / (4 * ‖W‖) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hW_pos)
    have hsimp : M.D.δ / (4 * ‖W‖) * ‖W‖ = M.D.δ / 4 := by field_simp [ne_of_gt hW_pos]
    linarith
  have ht_contra : (2 / F.δ) * Ctrot * t < (M.D.δ / 4) * ‖W‖ := by
    have h1 : t ≤ (M.D.δ * F.δ * ‖W‖) / (16 * Ctrot) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left h1 (by have := F.δ_pos; positivity : 0 ≤ (2 / F.δ) * Ctrot)
    have hsimp : (2 / F.δ) * Ctrot * ((M.D.δ * F.δ * ‖W‖) / (16 * Ctrot)) =
        (M.D.δ / 8) * ‖W‖ := by
      field_simp [ne_of_gt F.δ_pos, ne_of_gt hCtrot_pos]; ring
    have hpos_rhs : 0 < M.D.δ * ‖W‖ := mul_pos M.D.δ_pos hW_pos
    linarith
  let Mv : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊
  let Mu : Fin k → ℕ → ℕ := fun i n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊
  have hMv_top : Tendsto (fun n ↦ (Mv n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    (F.exists_oneParam_of_gleasonNorm_tendsto_zero hv_pos hv_lim).choose_spec.2.1
  have hMu_top : ∀ i, Tendsto (fun n ↦ (Mu i n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    fun i ↦ (F.exists_oneParam_of_gleasonNorm_tendsto_zero (hu_pos i) (hu_lim i)).choose_spec.2.1
  have hMv_prod_lim := tendsto_rescale_prod_ultra F hv_pos hv_lim
  have hMu_prod_lim := fun i ↦ tendsto_rescale_prod_ultra F (hu_pos i) (hu_lim i)
  have hMv_prod := rescale_prod_bounds_ultra F hv_pos hv_lim
  have hMv_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mv n : ℝ) :=
    (tendsto_atTop.mp hMv_top 1).mono fun _ h ↦ by linarith
  have hMu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mu i n : ℝ) :=
    fun i ↦ (tendsto_atTop.mp (hMu_top i) 1).mono fun _ h ↦ by linarith
  let N : ℕ → ℕ := fun n ↦ ⌊t * (Mv n : ℝ)⌋₊
  obtain ⟨hN_ratio, hN_bounds⟩ := tendsto_natFloor_mul_div_ultra ht_pos hMv_top
  have hgv_ex : ∃ gv : M.liftSubgroup,
      UltraGroup.mk (fun n ↦ (v n ^ E) ^ N n) = gv.val.val ∧
      M.projL gv = LieSpace.exp ((t * (E : ℝ)) • Y) := by
    have hratio : Tendsto (fun n ↦ (((E * N n : ℕ) : ℤ) : ℝ) / (Mv n : ℝ))
        (ultraFilter : Filter ℕ) (𝓝 (t * (E : ℝ))) := by
      have hmul := (tendsto_const_nhds (x := (E : ℝ))).mul hN_ratio
      rw [mul_comm (E : ℝ) t] at hmul
      exact hmul.congr fun n ↦ by push_cast; ring
    obtain ⟨gv, hgv_eq, hgv_proj⟩ :=
      F.projL_zpow_of_tendsto_ratio hv_pos hMv_top (hv_Y (t * (E : ℝ))) hratio
    refine ⟨gv, ?_, hgv_proj⟩
    rw [← hgv_eq]
    refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [zpow_natCast, pow_mul]
  obtain ⟨gv, hgv_eq, hgv_proj⟩ := hgv_ex
  have hgu_ex : ∀ i : Fin k, ∃ gu : M.liftSubgroup,
      UltraGroup.mk (fun n ↦ (u i n ^ (-m n i)) ^ N n) = gu.val.val ∧
      M.projL gu = LieSpace.exp ((-(t * a i)) • X i) := fun i ↦ by
    have hratio : Tendsto (fun n ↦ (((-m n i * (N n : ℤ) : ℤ) : ℝ)) / (Mu i n : ℝ))
        (ultraFilter : Filter ℕ) (𝓝 (-(t * a i))) := by
      have h1 := (((ha_lim i).neg.mul hN_ratio).mul hMv_prod_lim).div (hMu_prod_lim i)
        (by linarith [F.δ_pos])
      have hlim_eq : (-a i * t * (F.δ / 2)) / (F.δ / 2) = -(t * a i) := by
        field_simp [ne_of_gt F.δ_pos]
      rw [hlim_eq] at h1
      refine h1.congr' ?_
      refine (hv_pos.and ((hu_pos i).and (hMv_pos.and (hMu_pos i)))).mono
        fun n ⟨hvp, hup, hMvp, hMup⟩ ↦ ?_
      dsimp only [a_seq, N, Mv, Mu, Pi.div_apply]
      set mv : ℝ := (⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℝ)
      set mu : ℝ := (⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℝ)
      have hmv_ne : mv ≠ 0 := ne_of_gt hMvp
      have hmu_ne : mu ≠ 0 := ne_of_gt hMup
      push_cast
      field_simp [ne_of_gt hvp, ne_of_gt hup, hmv_ne, hmu_ne]
    obtain ⟨gu, hgu_eq, hgu_proj⟩ :=
      F.projL_zpow_of_tendsto_ratio (hu_pos i) (hMu_top i) (hu_X i (-(t * a i))) hratio
    refine ⟨gu, ?_, hgu_proj⟩
    rw [← hgu_eq]
    refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [← zpow_natCast, ← zpow_mul]
  let gu : Fin k → M.liftSubgroup := fun i ↦ (hgu_ex i).choose
  have hgu_eq : ∀ i, UltraGroup.mk (fun n ↦ (u i n ^ (-m n i)) ^ N n) = (gu i).val.val :=
    fun i ↦ (hgu_ex i).choose_spec.1
  have hgu_proj : ∀ i, M.projL (gu i) = LieSpace.exp ((-(t * a i)) • X i) :=
    fun i ↦ (hgu_ex i).choose_spec.2
  let gz : M.liftSubgroup := gv * (List.ofFn gu).reverse.prod
  let L : ∀ n, List (seq.G n) := fun n ↦
    (v n ^ E) :: (List.ofFn fun i : Fin k ↦ u i n ^ (-m n i)).reverse
  let z : ∀ n, seq.G n := fun n ↦ ((L n).map (· ^ N n)).prod
  have hgz_eq : UltraGroup.mk z = gz.val.val := by
    have htail := ultraGroup_list_ofFn_reverse_prod_tb gu
      (fun i n ↦ (u i n ^ (-m n i)) ^ N n) hgu_eq
    have hval : gz.val.val = gv.val.val * (List.ofFn gu).reverse.prod.val.val := rfl
    rw [hval, ← hgv_eq, ← htail]
    refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [z, L]
    rw [List.map_cons, List.prod_cons, List.map_reverse, List.map_ofFn]
    rfl
  let xs : List (LieSpace M.D) :=
    ((t * (E : ℝ)) • Y) :: (List.ofFn fun i : Fin k ↦ (-(t * a i)) • X i).reverse
  have hgz_proj : M.projL gz = (xs.map LieSpace.exp).prod := by
    dsimp only [gz, xs]
    rw [map_mul, map_list_prod, hgv_proj, List.map_cons, List.prod_cons,
      List.map_reverse, List.map_reverse, List.map_ofFn, List.map_ofFn]
    congr 3; exact congrArg List.ofFn (funext hgu_proj)
  have hxs_sum : xs.sum = t • W := by
    dsimp only [xs, W]
    rw [List.sum_cons, List.sum_reverse, List.sum_ofFn, smul_sub, smul_smul, Finset.smul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, neg_smul]
  have hxs_norm : (xs.map (‖·‖)).sum ≤ t * BX := by
    dsimp only [xs, BX]
    rw [List.map_cons, List.sum_cons, List.map_reverse, List.sum_reverse, List.map_ofFn,
      List.sum_ofFn]
    simp only [Function.comp_def]
    have h1 : ‖(t * (E : ℝ)) • Y‖ = t * ((E : ℝ) * ‖Y‖) := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (Nat.cast_nonneg E))]; ring
    have h2 : (∑ i : Fin k, ‖(-(t * a i)) • X i‖) ≤ t * (C * ∑ i : Fin k, ‖X i‖) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos ht_pos]
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ha_abs i) (norm_nonneg (X i))) (le_of_lt ht_pos)
      linarith
    linarith
  obtain ⟨Z, hZ_exp, hZ_err⟩ := hbch_list xs (lt_of_le_of_lt hxs_norm ht_rB)
  have hZ_diff : ‖Z - t • W‖ ≤ CB * BX ^ 2 * t ^ 2 := by
    rw [← hxs_sum]
    have hnn : 0 ≤ (xs.map (‖·‖)).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg y
    have hsq := pow_le_pow_left₀ hnn hxs_norm 2
    have h1 := mul_le_mul_of_nonneg_left hsq hCB_nn
    have h2 : CB * (t * BX) ^ 2 = CB * BX ^ 2 * t ^ 2 := by ring
    linarith
  have hZ_lo : (t * ‖W‖) / 2 ≤ ‖Z‖ := by
    have htri : ‖t • W‖ ≤ ‖Z‖ + ‖Z - t • W‖ := by
      have : t • W = Z - (Z - t • W) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at htri
    have hsq : CB * BX ^ 2 * t ^ 2 ≤ (t * ‖W‖) / 2 := by
      have := mul_le_mul_of_nonneg_right ht_bch (le_of_lt ht_pos); linarith
    linarith
  have hZ_hi : ‖Z‖ ≤ M.D.δ / 2 := by
    have htri : ‖Z‖ ≤ ‖t • W‖ + ‖Z - t • W‖ := by
      have : Z = t • W + (Z - t • W) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at htri
    have hsq : CB * BX ^ 2 * t ^ 2 ≤ (t * ‖W‖) / 2 := by
      have := mul_le_mul_of_nonneg_right ht_bch (le_of_lt ht_pos); linarith
    linarith
  have hlo_lie : (M.D.δ / 4) * ‖W‖ * t ≤ gleasonNorm M.D.U₀ (M.projL gz) := by
    rw [hgz_proj, hZ_exp]
    have hge := LieSpace.gleasonNorm_exp_ge hZ_hi
    have h1 := mul_le_mul_of_nonneg_left hZ_lo (by linarith [M.D.δ_pos] : 0 ≤ M.D.δ / 2)
    linarith
  have hz_le : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (z n) ≤ Ctrot * t ^ 2 := by
    refine (S.B_props.and (F.escape_sum.and (F.conj_le.and (F.comm_le.and
        (hMv_prod.and (hN_bounds.and (hm_bd.and hrel))))))).mono
      fun n ⟨⟨_, _, hBinv⟩, hδn, hconjn, hcommn, ⟨_, hMv_hi⟩, ⟨_, hN_hi⟩, hbdn, hreln⟩ ↦ ?_
    have hL_sum : ((L n).map (gleasonNorm (S.B n))).sum ≤ Abd * gleasonNorm (S.B n) (v n) := by
      dsimp only [L, Abd]
      rw [List.map_cons, List.sum_cons, List.map_reverse, List.sum_reverse, List.map_ofFn,
        List.sum_ofFn]
      simp only [Function.comp_def]
      have hv_pow := gleasonNorm_pow_le (S.B n) (v n) E
      have hu_sum : (∑ i : Fin k, gleasonNorm (S.B n) (u i n ^ (-m n i))) ≤
          (k : ℝ) * C * gleasonNorm (S.B n) (v n) := by
        have h1 : (∑ i : Fin k, gleasonNorm (S.B n) (u i n ^ (-m n i))) ≤
            ∑ _i : Fin k, C * gleasonNorm (S.B n) (v n) := Finset.sum_le_sum fun i _ ↦ by
          have h2 := gleasonNorm_zpow_le hBinv (u i n) (-m n i)
          simp only [Int.cast_neg, abs_neg] at h2
          exact h2.trans (hbdn i)
        simpa [mul_assoc] using h1
      linarith
    have hL_nn : 0 ≤ ((L n).map (gleasonNorm (S.B n))).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr; exact gleasonNorm_nonneg _ b
    have hNL_le : (N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum ≤
        t * Abd * (F.δ / 2) := by
      calc (N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum
          ≤ (t * (Mv n : ℝ)) * (Abd * gleasonNorm (S.B n) (v n)) :=
            mul_le_mul hN_hi hL_sum hL_nn (mul_nonneg (le_of_lt ht_pos) (Nat.cast_nonneg _))
        _ = t * Abd * ((Mv n : ℝ) * gleasonNorm (S.B n) (v n)) := by ring
        _ ≤ t * Abd * (F.δ / 2) :=
            mul_le_mul_of_nonneg_left hMv_hi (mul_nonneg (le_of_lt ht_pos) (le_of_lt hAbd_pos))
    have hNL_lt : (N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum < F.δ := by
      have h1 : t * Abd * (F.δ / 2) ≤ 1 * (F.δ / 2) :=
        mul_le_mul_of_nonneg_right ht_Abd (by linarith [F.δ_pos])
      linarith [F.δ_pos]
    have htr := gleasonNorm_list_prod_pow_mul_inv_le F.cConj_ge_one (le_of_lt F.cComm_pos)
      hδn hconjn hcommn hNL_lt
    have hlen : (L n).length = k + 1 := by simp [L]
    rw [hlen] at htr
    have hL_prod : (L n).prod = v n ^ E * (evalOrderedBox (fun i ↦ u i n) (m n))⁻¹ := by
      dsimp only [L]; rw [List.prod_cons, evalOrderedBox_inv]
    have hpow0 : gleasonNorm (S.B n) ((L n).prod ^ N n) = 0 := by
      have h0 : gleasonNorm (S.B n) (L n).prod = 0 := by rw [hL_prod]; exact hreln
      have hle0 := gleasonNorm_pow_le (S.B n) (L n).prod (N n)
      rw [h0, mul_zero] at hle0
      exact le_antisymm hle0 (gleasonNorm_nonneg _ _)
    have hz_eq : gleasonNorm (S.B n) (z n) ≤
        gleasonNorm (S.B n) ((L n).prod ^ N n * (z n)⁻¹) := by
      rw [← gleasonNorm_inv hBinv (z n)]
      have hmul : (z n)⁻¹ = ((L n).prod ^ N n)⁻¹ * ((L n).prod ^ N n * (z n)⁻¹) := by group
      conv_lhs => rw [hmul]
      have htri := gleasonNorm_mul_le (S.B n) ((L n).prod ^ N n)⁻¹ ((L n).prod ^ N n * (z n)⁻¹)
      rw [gleasonNorm_inv hBinv, hpow0, zero_add] at htri
      exact htri
    have hsq_le : ((N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum) ^ 2 ≤
        (t * Abd * (F.δ / 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hL_nn) hNL_le 2
    have hfac_nn : 0 ≤ F.cConj ^ (k + 1) * F.cConj * F.cComm :=
      mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one F.cConj_ge_one) _)
        (le_trans zero_le_one F.cConj_ge_one)) (le_of_lt F.cComm_pos)
    have htr' : gleasonNorm (S.B n) ((L n).prod ^ N n * (z n)⁻¹) ≤ Ctrot * t ^ 2 := by
      calc gleasonNorm (S.B n) ((L n).prod ^ N n * (z n)⁻¹)
          ≤ F.cConj ^ (k + 1) * (N n : ℝ) ^ 2 * F.cConj * F.cComm *
              (((L n).map (gleasonNorm (S.B n))).sum) ^ 2 := htr
        _ = (F.cConj ^ (k + 1) * F.cConj * F.cComm) *
              ((N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum) ^ 2 := by ring
        _ ≤ (F.cConj ^ (k + 1) * F.cConj * F.cComm) * (t * Abd * (F.δ / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le hfac_nn
        _ = (F.cConj ^ (k + 1) * F.cConj * F.cComm * (Abd * (F.δ / 2)) ^ 2) * t ^ 2 := by ring
        _ ≤ Ctrot * t ^ 2 :=
            mul_le_mul_of_nonneg_right (by dsimp only [Ctrot]; linarith) (sq_nonneg t)
    exact hz_eq.trans htr'
  have hhi_lie := F.gleasonNorm_projL_le_of_eventually_le hgz_eq
    (mul_nonneg (le_of_lt hCtrot_pos) (sq_nonneg t)) hz_le
  have hfin : (M.D.δ / 4) * ‖W‖ * t ≤ (2 / F.δ) * Ctrot * t * t := by
    have := hlo_lie.trans hhi_lie; linarith
  have hcancel := le_of_mul_le_mul_right hfin ht_pos
  linarith

/-- **Span Containment from Noncommutative Progression Power Representation**: if `u` is raw
`C_raw`-upper-triangular in the quotient `Q_n` and `v n ^ E` lies in the noncommutative
progression of `u` at scales `C_rep * ν(v n) / ν(u i n)` a.e., then `Y ∈ span(X)`. -/
theorem FiniteGleasonFrame.mem_span_of_pow_mem_noncommProgression_of_raw_upperTriangular
    (F : FiniteGleasonFrame S) {k : ℕ}
    {u : Fin k → ∀ n, seq.G n} {X : Fin k → LieSpace M.D}
    {v : ∀ n, seq.G n} {Y : LieSpace M.D}
    (hu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u i n))
    (hu_lim : ∀ i, Tendsto (fun n ↦ gleasonNorm (S.B n) (u i n))
      (ultraFilter : Filter ℕ) (𝓝 0))
    (hu_X : ∀ i (t : ℝ), ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        u i n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ)⌋) =
        g.val.val ∧
      M.projL g = LieSpace.exp (t • X i))
    (hv_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (v n))
    (hv_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (v n)) (ultraFilter : Filter ℕ) (𝓝 0))
    (hv_Y : ∀ t : ℝ, ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        v n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℕ) : ℝ)⌋) = g.val.val ∧
      M.projL g = LieSpace.exp (t • Y))
    {ρ C_raw C_rep : ℝ} (hC_raw : 0 ≤ C_raw) (hC_rep : 0 < C_rep)
    {E : ℕ} (hE : 1 ≤ E)
    (hraw : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal]
        (hu_mem : ∀ i : Fin k, u i n ∈ gleasonBallSubgroup (S.B n) ρ),
        ∀ i j : Fin k, i < j → ∀ b₁ b₂ : Bool,
          ⁅signedGen (QuotientGroup.mk ⟨u i n, hu_mem i⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₁,
            signedGen (QuotientGroup.mk ⟨u j n, hu_mem j⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) b₂⁆ ∈
            noncommProgression
              (tailGen (fun l ↦ (QuotientGroup.mk ⟨u l n, hu_mem l⟩ :
                gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)) j)
              (fun m ↦ C_raw * gleasonNorm (S.B n) (u i n) * gleasonNorm (S.B n) (u j n) /
                gleasonNorm (S.B n) (u (tailIdx j m) n)))
    (hnorm : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ (hBinv : (S.B n)⁻¹ = S.B n) (_ : (gleasonCoreIn (S.B n) hBinv ρ).Normal)
        (hu_mem : ∀ i : Fin k, u i n ∈ gleasonBallSubgroup (S.B n) ρ)
        (hv_mem : v n ∈ gleasonBallSubgroup (S.B n) ρ),
        (QuotientGroup.mk ⟨v n, hv_mem⟩ :
          gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) ^ E ∈
          noncommProgression
            (fun i ↦ (QuotientGroup.mk ⟨u i n, hu_mem i⟩ :
              gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ))
            (fun i ↦ C_rep * gleasonNorm (S.B n) (v n) / gleasonNorm (S.B n) (u i n))) :
    Y ∈ Submodule.span ℝ (Set.range X) := by
  classical
  have hu_pos_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin k, 0 < gleasonNorm (S.B n) (u i n) :=
    Filter.eventually_all.mpr hu_pos
  have hv_small : ∀ᶠ n in (ultraFilter : Filter ℕ),
      C_raw * (C_rep * gleasonNorm (S.B n) (v n)) ≤ 1 := by
    have hlt := (Metric.tendsto_nhds.mp hv_lim) (1 / ((C_raw + 1) * C_rep)) (by positivity)
    refine hlt.mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hn)
      (by positivity : 0 ≤ (C_raw + 1) * C_rep)
    rw [mul_one_div_cancel (by positivity)] at h1
    nlinarith [gleasonNorm_nonneg (S.B n) (v n)]
  let B_hc : ℝ := hallCollectBound k 1
  have hB_nn : 0 ≤ B_hc := le_trans zero_le_one (one_le_hallCollectBound k zero_le_one)
  have hex_m : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ m : Fin k → ℤ,
        (∀ i : Fin k, |(m i : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
          (B_hc * C_rep) * gleasonNorm (S.B n) (v n)) ∧
        gleasonNorm (S.B n) (v n ^ E * (evalOrderedBox (fun i ↦ u i n) m)⁻¹) = 0 := by
    refine (hraw.and (hnorm.and (hu_pos_all.and (hv_pos.and hv_small)))).mono
      fun n ⟨hrawn, ⟨hBinv, hinst, hu_mem, hv_mem, hpow_mem⟩, hupos, hvpos, hvsm⟩ ↦ ?_
    let _ := hinst
    let qmk : gleasonBallSubgroup (S.B n) ρ →*
        gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ :=
      QuotientGroup.mk' _
    let uq : Fin k → gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ :=
      fun i ↦ qmk ⟨u i n, hu_mem i⟩
    let α : ℝ := C_rep * gleasonNorm (S.B n) (v n)
    have hα_pos : 0 < α := mul_pos hC_rep hvpos
    let P₀ : Nilprogression (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) k :=
      ⟨uq, fun i ↦ α / gleasonNorm (S.B n) (u i n)⟩
    have hut_raw : P₀.IsUpperTriangular (C_raw * α) :=
      Nilprogression.isUpperTriangular_of_raw uq (fun i ↦ gleasonNorm (S.B n) (u i n))
        hupos hα_pos (hrawn hBinv hu_mem)
    have hut1 : P₀.IsUpperTriangular 1 := fun i j hij b₁ b₂ ↦
      noncommProgression_mono_scale (tailGen P₀.gen j) (fun l ↦ by
        simp only [tailScale_apply]
        dsimp only [P₀]
        have hpos_den : 0 < (α / gleasonNorm (S.B n) (u i n)) *
            (α / gleasonNorm (S.B n) (u j n)) :=
          mul_pos (div_pos hα_pos (hupos i)) (div_pos hα_pos (hupos j))
        have hpos_num : 0 ≤ α / gleasonNorm (S.B n) (u (tailIdx j l) n) :=
          le_of_lt (div_pos hα_pos (hupos _))
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hvsm hpos_num) (le_of_lt hpos_den))
        (hut_raw i j hij b₁ b₂)
    obtain ⟨m, hm_eval, hm_bd⟩ := P₀.exists_evalOrderedBox_of_isUpperTriangular zero_le_one
      (fun i ↦ div_pos hα_pos (hupos i)) hut1 hpow_mem
    refine ⟨m, fun i ↦ ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right (hm_bd i) (le_of_lt (hupos i))
      dsimp only [P₀, α] at h1
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt (hupos i))] at h1
      linarith
    · let g_sub : gleasonBallSubgroup (S.B n) ρ :=
        ⟨v n, hv_mem⟩ ^ E *
          (evalOrderedBox (fun i : Fin k ↦ (⟨u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ))
            m)⁻¹
      have hsub_val :
          (evalOrderedBox (fun i : Fin k ↦ (⟨u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ))
            m).val = evalOrderedBox (fun i ↦ u i n) m :=
        map_evalOrderedBox (gleasonBallSubgroup (S.B n) ρ).subtype _ m
      have hg_val : g_sub.val = v n ^ E * (evalOrderedBox (fun i ↦ u i n) m)⁻¹ := by
        change (⟨v n, hv_mem⟩ ^ E : gleasonBallSubgroup (S.B n) ρ).val *
            ((evalOrderedBox (fun i : Fin k ↦ (⟨u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ))
              m)⁻¹).val = _
        rw [Subgroup.coe_pow, Subgroup.coe_inv, hsub_val]
      rw [← hg_val, ← quotGleasonNorm_mk (hBinv := hBinv) (ρ := ρ) g_sub]
      change quotGleasonNorm (S.B n) hBinv ρ (qmk g_sub) = 0
      have hq : qmk g_sub = 1 := by
        dsimp only [g_sub]
        rw [map_mul, map_pow, map_inv, map_evalOrderedBox qmk _ m, hm_eval]
        exact mul_inv_cancel _
      rw [hq, quotGleasonNorm_one]
  let m : ℕ → Fin k → ℤ := fun n ↦
    if h : ∃ m₀ : Fin k → ℤ,
        (∀ i : Fin k, |(m₀ i : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
          (B_hc * C_rep) * gleasonNorm (S.B n) (v n)) ∧
        gleasonNorm (S.B n) (v n ^ E * (evalOrderedBox (fun i ↦ u i n) m₀)⁻¹) = 0
    then h.choose else 0
  have hm_ev : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (∀ i : Fin k, |(m n i : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
        (B_hc * C_rep) * gleasonNorm (S.B n) (v n)) ∧
      gleasonNorm (S.B n) (v n ^ E * (evalOrderedBox (fun i ↦ u i n) (m n))⁻¹) = 0 :=
    hex_m.mono fun n hn ↦ by
      simpa only [m, dite_eq_left_of_eq_true (eq_true hn)] using hn.choose_spec
  exact F.mem_span_of_pow_mem_orderedBox hu_pos hu_lim hu_X hv_pos hv_lim hv_Y hE
    (mul_nonneg hB_nn (le_of_lt hC_rep)) m (hm_ev.mono fun _ h ↦ h.1) (hm_ev.mono fun _ h ↦ h.2)

end TrotterBoxCore

end Group
