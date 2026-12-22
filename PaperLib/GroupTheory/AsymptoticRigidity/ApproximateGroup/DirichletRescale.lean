module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.FiniteGleason

/-!
# Dirichlet Simultaneous Approximation, Finite-to-Lie Rescaling, and Linear Dependence

This module establishes the finite-to-Lie rescaling machinery and the Dirichlet–Trotter–BCH
linear dependence lemma over a `Group.FiniteGleasonFrame`:

* `Group.exists_dirichlet_approx`: Dirichlet's simultaneous Diophantine approximation theorem via
  the pigeonhole principle.
* `Group.escapeNorm_le_of_gleasonNorm`, `Group.gleasonNorm_list_prod_pow_mul_inv_le`, and
  `Group.LieSpace.exists_exp_list_prod_close`: quantitative bridges between `escapeNorm` and
  `gleasonNorm`, `k`-factor finite Trotter product-power bounds, and `k`-factor quantitative BCH
  in `LieSpace D`.
* `Group.FiniteGleasonFrame.tendsto_gleasonNorm_zero_iff_projL_eq_one`,
  `Group.LieSandwich.exists_gleasonNorm_le_of_projL_eq_exp`,
  `Group.FiniteGleasonFrame.exists_oneParam_of_gleasonNorm_tendsto_zero`, and
  `Group.FiniteGleasonFrame.projL_zpow_of_tendsto_ratio`: rescaling infinitesimal finite group
  elements into nonzero one-parameter directions in `LieSpace M.D`.
* `Group.FiniteGleasonFrame.exists_small_word_of_linearDep`: given finitely many infinitesimal
  sequences whose rescaled Lie directions satisfy a linear relation, produces a bounded positive
  power and integer exponents yielding a word with arbitrarily small relative Gleason norm.
-/

@[expose] public section

open Filter Topology Set
open scoped Pointwise BigOperators

namespace Group

/-! ### Dirichlet Simultaneous Approximation -/

section Dirichlet

/-- **Dirichlet's Simultaneous Approximation Theorem**: for any `θ : Fin k → ℝ` and `Q > 0`,
there exist `1 ≤ p ≤ Q ^ k` and `q : Fin k → ℤ` with `|p * θ i - q i| ≤ 1 / Q`. -/
theorem exists_dirichlet_approx {k : ℕ} (θ : Fin k → ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ (p : ℕ) (q : Fin k → ℤ), 1 ≤ p ∧ p ≤ Q ^ k ∧
      ∀ i : Fin k, |(p : ℝ) * θ i - (q i : ℝ)| ≤ (1 : ℝ) / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let cell : Fin (Q ^ k + 1) → (Fin k → Fin Q) := fun m i ↦
    ⟨⌊(Q : ℝ) * Int.fract ((m.val : ℝ) * θ i)⌋₊,
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _))).mpr
        (by nlinarith [Int.fract_lt_one ((m.val : ℝ) * θ i)])⟩
  have hcard : Fintype.card (Fin k → Fin Q) < Fintype.card (Fin (Q ^ k + 1)) := by
    simp
  obtain ⟨a, b, hab, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
  have hord : ∃ m₁ m₂ : Fin (Q ^ k + 1), m₁.val < m₂.val ∧ cell m₁ = cell m₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a, b, hlt, hcell⟩
    · exact ⟨b, a, hgt, hcell.symm⟩
  obtain ⟨m₁, m₂, hm_lt, hm_eq⟩ := hord
  refine ⟨m₂.val - m₁.val, fun i ↦ ⌊(m₂.val : ℝ) * θ i⌋ - ⌊(m₁.val : ℝ) * θ i⌋,
    by omega, by omega, fun i ↦ ?_⟩
  have hfl : ⌊(Q : ℝ) * Int.fract ((m₁.val : ℝ) * θ i)⌋₊ =
      ⌊(Q : ℝ) * Int.fract ((m₂.val : ℝ) * θ i)⌋₊ :=
    congrArg Fin.val (congrFun hm_eq i)
  set c : ℕ := ⌊(Q : ℝ) * Int.fract ((m₁.val : ℝ) * θ i)⌋₊
  have h1lo : (c : ℝ) ≤ (Q : ℝ) * Int.fract ((m₁.val : ℝ) * θ i) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _))
  have h1hi : (Q : ℝ) * Int.fract ((m₁.val : ℝ) * θ i) < (c : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2lo : (c : ℝ) ≤ (Q : ℝ) * Int.fract ((m₂.val : ℝ) * θ i) := by
    rw [hfl]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _))
  have h2hi : (Q : ℝ) * Int.fract ((m₂.val : ℝ) * θ i) < (c : ℝ) + 1 := by
    rw [hfl]; exact Nat.lt_floor_add_one _
  have hdiff : ((m₂.val - m₁.val : ℕ) : ℝ) * θ i -
      ((⌊(m₂.val : ℝ) * θ i⌋ - ⌊(m₁.val : ℝ) * θ i⌋ : ℤ) : ℝ) =
      Int.fract ((m₂.val : ℝ) * θ i) - Int.fract ((m₁.val : ℝ) * θ i) := by
    rw [Nat.cast_sub (le_of_lt hm_lt), Int.cast_sub]
    simp only [Int.fract]
    ring
  rw [hdiff, le_div_iff₀ hQpos, ← abs_of_pos hQpos, ← abs_mul, abs_le]
  constructor <;> nlinarith

end Dirichlet

/-! ### Algebraic Escape-Gleason Bridge and Multi-Factor Product-Power / BCH Bounds -/

section MultiFactorBounds

/-- Quantitative upper bound `escapeNorm B g ≤ (2 / δ) * gleasonNorm B g` when
`gleasonNorm B g < δ / 2`. -/
theorem escapeNorm_le_of_gleasonNorm {G : Type*} [Group G] {B : Set G} (h1B : (1 : G) ∈ B)
    {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B)
    {g : G} (hg : gleasonNorm B g < δ / 2) :
    escapeNorm B g ≤ (2 / δ) * gleasonNorm B g := by
  by_cases h0 : gleasonNorm B g = 0
  · have hall : ∀ k : ℕ, g ^ k ∈ B := fun k ↦
      mem_of_gleasonNorm_lt hδ
        ((gleasonNorm_pow_le B g k).trans_lt (by rw [h0, mul_zero]; exact hδpos))
    rw [(escapeNorm_eq_zero_iff h1B g).mpr hall, h0, mul_zero]
  · have hgpos : 0 < gleasonNorm B g :=
      lt_of_le_of_ne (gleasonNorm_nonneg B g) (Ne.symm h0)
    let k : ℕ := ⌊δ / (2 * gleasonNorm B g)⌋₊
    have hmem : ∀ j : ℕ, j < k + 1 → g ^ j ∈ B := fun j hj ↦ by
      refine mem_of_gleasonNorm_lt hδ ?_
      have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hj
      have hk_le : (k : ℝ) ≤ δ / (2 * gleasonNorm B g) :=
        Nat.floor_le (by positivity)
      calc gleasonNorm B (g ^ j)
          ≤ (j : ℝ) * gleasonNorm B g := gleasonNorm_pow_le B g j
        _ ≤ (k : ℝ) * gleasonNorm B g :=
            mul_le_mul_of_nonneg_right hjk (le_of_lt hgpos)
        _ ≤ (δ / (2 * gleasonNorm B g)) * gleasonNorm B g :=
            mul_le_mul_of_nonneg_right hk_le (le_of_lt hgpos)
        _ = δ / 2 := by field_simp [ne_of_gt hgpos]
        _ < δ := by linarith
    have hesc : escapeNorm B g ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
      escapeNorm_le_inv_of_forall_lt (Nat.succ_pos k) hmem
    have hlt : δ / (2 * gleasonNorm B g) < ((k + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (δ / (2 * gleasonNorm B g))
    have hinv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (2 / δ) * gleasonNorm B g := by
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hkpos]
      have h1 : (1 : ℝ) < ((2 / δ) * gleasonNorm B g) * ((k + 1 : ℕ) : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (2 / δ) * gleasonNorm B g)
        have hsimp : (2 / δ) * gleasonNorm B g * (δ / (2 * gleasonNorm B g)) = 1 := by
          field_simp [ne_of_gt hδpos, ne_of_gt hgpos]
        linarith
      linarith
    exact hesc.trans hinv

/-- Algebraic `k`-factor product-power Trotter error bound. -/
theorem gleasonNorm_list_prod_pow_mul_inv_le {G : Type*} [Group G] {B : Set G}
    {δ cConj cComm : ℝ} (hcConj1 : 1 ≤ cConj) (hcComm : 0 ≤ cComm)
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B)
    (hconj : ∀ k ∈ B, ∀ g : G, gleasonNorm B (k * g * k⁻¹) ≤ cConj * gleasonNorm B g)
    (hcomm : ∀ g ∈ B, ∀ h ∈ B,
      gleasonNorm B (g * h * g⁻¹ * h⁻¹) ≤ cComm * gleasonNorm B g * gleasonNorm B h)
    {L : List G} {M : ℕ}
    (hsmall : (M : ℝ) * (L.map (gleasonNorm B)).sum < δ) :
    gleasonNorm B (L.prod ^ M * (L.map (· ^ M)).prod⁻¹) ≤
      cConj ^ L.length * (M : ℝ) ^ 2 * cConj * cComm * ((L.map (gleasonNorm B)).sum) ^ 2 := by
  induction L with
  | nil =>
    simp only [List.prod_nil, one_pow, List.map_nil, inv_one, mul_one, gleasonNorm_one,
      List.length_nil, pow_zero, List.sum_nil, sq, mul_zero, le_refl]
  | cons x xs ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, List.length_cons] at hsmall ⊢
    set Sx : ℝ := gleasonNorm B x
    set St : ℝ := (xs.map (gleasonNorm B)).sum
    have hSx_nn : 0 ≤ Sx := gleasonNorm_nonneg B x
    have hSt_nn : 0 ≤ St := List.sum_nonneg fun r hr ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact gleasonNorm_nonneg B a
    have hsmall_x : (M : ℝ) * Sx < δ := by
      have : (M : ℝ) * Sx ≤ (M : ℝ) * (Sx + St) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
      linarith
    have hsmall_t : (M : ℝ) * St < δ := by
      have : (M : ℝ) * St ≤ (M : ℝ) * (Sx + St) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
      linarith
    have hxB : ∀ j : ℕ, j ≤ M → x ^ j ∈ B := fun j hj ↦
      mem_of_gleasonNorm_lt hδ ((gleasonNorm_pow_le B x j).trans_lt
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hSx_nn).trans_lt hsmall_x))
    have hxsB : ∀ j : ℕ, j ≤ M → xs.prod ^ j ∈ B := fun j hj ↦
      mem_of_gleasonNorm_lt hδ ((gleasonNorm_pow_le B xs.prod j).trans_lt
        ((mul_le_mul (by exact_mod_cast hj) (gleasonNorm_list_prod_le B xs)
          (gleasonNorm_nonneg B _) (Nat.cast_nonneg M)).trans_lt hsmall_t))
    have hid : (x * xs.prod) ^ M * (x ^ M * (List.map (· ^ M) xs).prod)⁻¹ =
        ((x * xs.prod) ^ M * (x ^ M * xs.prod ^ M)⁻¹) *
        (x ^ M * (xs.prod ^ M * (List.map (· ^ M) xs).prod⁻¹) * (x ^ M)⁻¹) := by group
    rw [hid]
    have htri := gleasonNorm_mul_le B
      ((x * xs.prod) ^ M * (x ^ M * xs.prod ^ M)⁻¹)
      (x ^ M * (xs.prod ^ M * (List.map (· ^ M) xs).prod⁻¹) * (x ^ M)⁻¹)
    have h1 := gleasonNorm_mul_pow_mul_inv_pow_mul_pow_le (by linarith) hcComm hconj hcomm hxB hxsB
    have h1' : gleasonNorm B ((x * xs.prod) ^ M * (x ^ M * xs.prod ^ M)⁻¹) ≤
        (M : ℝ) ^ 2 * cConj * cComm * Sx * St := by
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_left (gleasonNorm_list_prod_le B xs)
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hcComm) hSx_nn)
    have h2 : gleasonNorm B
        (x ^ M * (xs.prod ^ M * (List.map (· ^ M) xs).prod⁻¹) * (x ^ M)⁻¹) ≤
        cConj * (cConj ^ xs.length * (M : ℝ) ^ 2 * cConj * cComm * St ^ 2) :=
      (hconj (x ^ M) (hxB M le_rfl) _).trans
        (mul_le_mul_of_nonneg_left (ih hsmall_t) (by linarith))
    have hpow_ge : (1 : ℝ) ≤ cConj ^ (xs.length + 1) := one_le_pow₀ hcConj1
    have hcoeff_nn : 0 ≤ (M : ℝ) ^ 2 * cConj * cComm :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hcComm
    have h1'' : (M : ℝ) ^ 2 * cConj * cComm * Sx * St ≤
        cConj ^ (xs.length + 1) * (M : ℝ) ^ 2 * cConj * cComm * (Sx * St) := by
      have : 1 * ((M : ℝ) ^ 2 * cConj * cComm * (Sx * St)) ≤
          cConj ^ (xs.length + 1) * ((M : ℝ) ^ 2 * cConj * cComm * (Sx * St)) :=
        mul_le_mul_of_nonneg_right hpow_ge (mul_nonneg hcoeff_nn (mul_nonneg hSx_nn hSt_nn))
      linarith
    have h2' : cConj * (cConj ^ xs.length * (M : ℝ) ^ 2 * cConj * cComm * St ^ 2) =
        cConj ^ (xs.length + 1) * (M : ℝ) ^ 2 * cConj * cComm * St ^ 2 := by
      rw [pow_succ]; ring
    have hsum_sq : Sx * St + St ^ 2 ≤ (Sx + St) ^ 2 := by nlinarith
    have hcomb : cConj ^ (xs.length + 1) * (M : ℝ) ^ 2 * cConj * cComm * (Sx * St) +
        cConj ^ (xs.length + 1) * (M : ℝ) ^ 2 * cConj * cComm * St ^ 2 ≤
        cConj ^ (xs.length + 1) * (M : ℝ) ^ 2 * cConj * cComm * (Sx + St) ^ 2 := by
      have hcConj_nn : 0 ≤ cConj := le_trans zero_le_one hcConj1
      have hfac_nn : 0 ≤ cConj ^ (xs.length + 1) * (M : ℝ) ^ 2 * cConj * cComm := by positivity
      calc _ = cConj ^ (xs.length + 1) * (M : ℝ) ^ 2 * cConj * cComm * (Sx * St + St ^ 2) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_sq hfac_nn
    linarith

/-- Triangle inequality for list sums in a normed additive commutative group. -/
theorem norm_list_sum_le {E : Type*} [SeminormedAddCommGroup E] (xs : List E) :
    ‖xs.sum‖ ≤ (xs.map (‖·‖)).sum := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    simp only [List.sum_cons, List.map_cons]
    linarith [norm_add_le x t.sum]

/-- Multi-factor quantitative Baker–Campbell–Hausdorff estimate in `LieSpace D`. -/
theorem LieSpace.exists_exp_list_prod_close {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [FirstCountableTopology G] (D : GleasonFrame G) :
    ∃ rB : ℝ, 0 < rB ∧
      ∀ xs : List (LieSpace D), (xs.map (‖·‖)).sum < rB →
        ∃ Z : LieSpace D, (xs.map LieSpace.exp).prod = LieSpace.exp Z ∧
          ‖Z - xs.sum‖ ≤
            (4 * D.cConj ^ 2 * D.cComm / D.δ) * ((xs.map (‖·‖)).sum) ^ 2 := by
  obtain ⟨r₁, log, hr₁_pos, -, -, -, -, -, -, hexp_log, -, hbch⟩ :=
    LieSpace.exists_exp_localHomeomorph D
  set CB : ℝ := 4 * D.cConj ^ 2 * D.cComm / D.δ
  have hCB_nn : 0 ≤ CB := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt D.cComm_pos)) (le_of_lt D.δ_pos)
  refine ⟨min (r₁ / 6) (1 / (CB + 1)),
    lt_min (by linarith) (div_pos one_pos (by linarith)), ?_⟩
  intro xs hxs
  induction xs with
  | nil =>
    refine ⟨0, by simp [LieSpace.exp_zero], by simp⟩
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hxs ⊢
    set Sx : ℝ := ‖x‖
    set St : ℝ := (t.map (‖·‖)).sum
    have hSx_nn : 0 ≤ Sx := norm_nonneg x
    have hSt_nn : 0 ≤ St := List.sum_nonneg fun r hr ↦ by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg y
    have hlt_r1 : Sx + St < r₁ / 6 := lt_of_lt_of_le hxs (min_le_left _ _)
    have hlt_CB : Sx + St < 1 / (CB + 1) := lt_of_lt_of_le hxs (min_le_right _ _)
    have ht_lt : St < min (r₁ / 6) (1 / (CB + 1)) := by linarith
    obtain ⟨W, hW_exp, hW_err⟩ := ih ht_lt
    have hCB_St : CB * St ≤ 1 := by
      have h1 : (CB + 1) * St < 1 := by
        have := (lt_div_iff₀ (by linarith : 0 < CB + 1)).mp (by linarith : St < 1 / (CB + 1))
        linarith
      nlinarith
    have hW_norm : ‖W‖ ≤ 2 * St := by
      have htri : ‖W‖ ≤ ‖W - t.sum‖ + ‖t.sum‖ := by
        simpa [sub_add_cancel] using norm_add_le (W - t.sum) t.sum
      have htsum : ‖t.sum‖ ≤ St := norm_list_sum_le t
      have hsq : CB * St ^ 2 ≤ St := by nlinarith
      linarith
    have hx_small : ‖x‖ < r₁ / 3 := by linarith
    have hW_small : ‖W‖ < r₁ / 3 := by linarith
    obtain ⟨hmem_ball, hlog_err⟩ := hbch x W hx_small hW_small
    refine ⟨log (LieSpace.exp x * LieSpace.exp W), ?_, ?_⟩
    · rw [hW_exp]
      exact (hexp_log _ (Set.image_mono Metric.ball_subset_closedBall hmem_ball)).symm
    · have hdecomp : log (LieSpace.exp x * LieSpace.exp W) - (x + t.sum) =
          (log (LieSpace.exp x * LieSpace.exp W) - (x + W)) + (W - t.sum) := by abel
      rw [hdecomp]
      have htri := norm_add_le (log (LieSpace.exp x * LieSpace.exp W) - (x + W)) (W - t.sum)
      have h1 : CB * ‖x‖ * ‖W‖ ≤ 2 * CB * Sx * St := by
        have := mul_le_mul_of_nonneg_left hW_norm (mul_nonneg hCB_nn hSx_nn)
        linarith
      have hsum_sq : 2 * Sx * St + St ^ 2 ≤ (Sx + St) ^ 2 := by nlinarith
      have hcomb : 2 * CB * Sx * St + CB * St ^ 2 ≤ CB * (Sx + St) ^ 2 := by
        calc 2 * CB * Sx * St + CB * St ^ 2 = CB * (2 * Sx * St + St ^ 2) := by ring
          _ ≤ CB * (Sx + St) ^ 2 := mul_le_mul_of_nonneg_left hsum_sq hCB_nn
      linarith

end MultiFactorBounds

/-! ### Finite-to-Lie Rescaling and Infinitesimal Projection Bridge -/

section Rescaling

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

private lemma ultraGroup_mk_pow {x : ∀ n, seq.G n} {g : M.liftSubgroup}
    (hxg : UltraGroup.mk x = g.val.val) (j : ℕ) :
    UltraGroup.mk (fun n ↦ x n ^ j) = (g ^ j).val.val := by
  induction j with
  | zero => exact Quotient.sound (Filter.Eventually.of_forall fun _ ↦ pow_zero _)
  | succ m ih =>
    have h1 : (g ^ (m + 1)).val.val = (g ^ m).val.val * g.val.val := by simp [pow_succ]
    rw [h1, ← ih, ← hxg]
    exact Quotient.sound (Filter.Eventually.of_forall fun _ ↦ pow_succ _ m)

private lemma abs_floor_mul_le (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    |(⌊t * r⌋ : ℝ)| ≤ |t| * r + 1 := by
  have h1 : (⌊t * r⌋ : ℝ) ≤ t * r := Int.floor_le _
  have h2 : t * r - 1 < (⌊t * r⌋ : ℝ) := by linarith [Int.lt_floor_add_one (t * r)]
  have hlo := neg_abs_le t
  have hhi := le_abs_self t
  rw [abs_le]
  constructor <;> nlinarith

/-- Along `ultraFilter`, `gleasonNorm (S.B n) (x n) → 0` iff `x` lifts into `M.liftSubgroup`
and projects to `1 ∈ M.L`. -/
theorem FiniteGleasonFrame.tendsto_gleasonNorm_zero_iff_projL_eq_one (F : FiniteGleasonFrame S)
    {x : ∀ n, seq.G n} :
    Tendsto (fun n ↦ gleasonNorm (S.B n) (x n)) (ultraFilter : Filter ℕ) (𝓝 0) ↔
      ∃ g : M.liftSubgroup, UltraGroup.mk x = g.val.val ∧ M.projL g = 1 := by
  constructor
  · intro hlim
    have hesc : Tendsto (fun n ↦ escapeNorm (S.B n) (x n))
        (ultraFilter : Filter ℕ) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hη_pos : 0 < min (F.δ / 2) (ε * F.δ / 2) :=
        lt_min (by linarith [F.δ_pos]) (by have := F.δ_pos; positivity)
      have hlt := (Metric.tendsto_nhds.mp hlim) _ hη_pos
      refine (S.B_props.and (F.escape_sum.and hlt)).mono
        fun n ⟨⟨_, h1B, _⟩, hδn, hgn⟩ ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hgn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (escapeNorm_nonneg _ _)]
      have hle := escapeNorm_le_of_gleasonNorm h1B F.δ_pos hδn
        (lt_of_lt_of_le hgn (min_le_left _ _))
      have h2 : (2 / F.δ) * gleasonNorm (S.B n) (x n) < ε := by
        have hlt2 : gleasonNorm (S.B n) (x n) < ε * F.δ / 2 :=
          lt_of_lt_of_le hgn (min_le_right _ _)
        have hmul := mul_lt_mul_of_pos_left hlt2 (by have := F.δ_pos; positivity : 0 < 2 / F.δ)
        have hsimp : (2 / F.δ) * (ε * F.δ / 2) = ε := by field_simp [ne_of_gt F.δ_pos]
        linarith
      exact lt_of_le_of_lt hle h2
    exact S.projL_eq_one_of_tendsto_escapeNorm hesc
  · rintro ⟨g, hxg, hg1⟩
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hpow : ∀ j : Fin (k + 1), ∀ᶠ n in (ultraFilter : Filter ℕ), x n ^ j.val ∈ S.B n :=
      fun j ↦ by
        have h1 : M.projL (g ^ j.val) ∈ S.Uin := by
          rw [map_pow, hg1, one_pow]; exact mem_of_mem_nhds S.Uin_mem_nhds
        have hmem := S.mem_ultraSet_B_of_mem_Uin (g ^ j.val) h1
        rw [← ultraGroup_mk_pow hxg j.val] at hmem
        exact hmem
    have hall : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ j < k + 1, x n ^ j ∈ S.B n :=
      (Filter.eventually_all.mpr hpow).mono fun n hn j hj ↦ hn ⟨j, hj⟩
    refine hall.mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)]
    have hle1 : gleasonNorm (S.B n) (x n) ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
      (gleasonNorm_le_escapeNorm _ _).trans (escapeNorm_le_inv_of_forall_lt (Nat.succ_pos k) hn)
    have hlt2 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε := by
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hkpos]
      have h1 : 1 < ε * (k : ℝ) := by have := (div_lt_iff₀ hε).mp hk; linarith
      have h2 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith
    exact lt_of_le_of_lt hle1 hlt2

/-- Upper bound on the finite Gleason norm from a small exponential image in `M.L`. -/
theorem LieSandwich.exists_gleasonNorm_le_of_projL_eq_exp (S : LieSandwich M) :
    ∃ rIn : ℝ, 0 < rIn ∧
      ∀ (y : M.liftSubgroup) (xy : ∀ n, seq.G n), UltraGroup.mk xy = y.val.val →
        ∀ (Z : LieSpace M.D), M.projL y = LieSpace.exp Z →
          ∀ (R : ℝ), 0 < R → ‖Z‖ < R →
            ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (xy n) ≤ R / rIn := by
  have hpre : IsOpen ((LieSpace.exp : LieSpace M.D → M.L) ⁻¹' interior S.Uin) :=
    isOpen_interior.preimage (LieSpace.continuous_exp M.D)
  have h0 : (0 : LieSpace M.D) ∈ (LieSpace.exp : LieSpace M.D → M.L) ⁻¹' interior S.Uin := by
    change LieSpace.exp (0 : LieSpace M.D) ∈ interior S.Uin
    rw [LieSpace.exp_zero]
    exact mem_interior_iff_mem_nhds.mpr S.Uin_mem_nhds
  obtain ⟨rIn, hrIn_pos, hrIn_sub⟩ := Metric.isOpen_iff.mp hpre 0 h0
  refine ⟨rIn, hrIn_pos, fun y xy hxy Z hZ R hR hZR ↦ ?_⟩
  let m : ℕ := ⌊rIn / R⌋₊
  have hpow : ∀ j : Fin (m + 1), ∀ᶠ n in (ultraFilter : Filter ℕ), xy n ^ j.val ∈ S.B n :=
    fun j ↦ by
      have hnorm : ‖(j.val : ℝ) • Z‖ < rIn := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg j.val)]
        have hj_le : (j.val : ℝ) ≤ rIn / R :=
          (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt : (j.val : ℝ) ≤ (m : ℝ)).trans
            (Nat.floor_le (by positivity))
        by_cases hj0 : j.val = 0
        · rw [hj0]; simpa using hrIn_pos
        · have hjpos : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
          calc (j.val : ℝ) * ‖Z‖ < (j.val : ℝ) * R := mul_lt_mul_of_pos_left hZR hjpos
            _ ≤ (rIn / R) * R := mul_le_mul_of_nonneg_right hj_le (le_of_lt hR)
            _ = rIn := div_mul_cancel₀ rIn (ne_of_gt hR)
      have hUin : M.projL (y ^ j.val) ∈ S.Uin := by
        rw [map_pow, hZ, ← LieSpace.exp_nsmul_pow]
        exact interior_subset (hrIn_sub (by simpa [Metric.mem_ball, dist_zero_right] using hnorm))
      have hmem := S.mem_ultraSet_B_of_mem_Uin (y ^ j.val) hUin
      rw [← ultraGroup_mk_pow hxy j.val] at hmem
      exact hmem
  have hall : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ j < m + 1, xy n ^ j ∈ S.B n :=
    (Filter.eventually_all.mpr hpow).mono fun n hn j hj ↦ hn ⟨j, hj⟩
  refine hall.mono fun n hn ↦ ?_
  have hle : gleasonNorm (S.B n) (xy n) ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) :=
    (gleasonNorm_le_escapeNorm _ _).trans (escapeNorm_le_inv_of_forall_lt (Nat.succ_pos m) hn)
  have hm_gt : rIn / R < ((m + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (rIn / R)
  have hinv : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ R / rIn := by
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hmpos hrIn_pos, one_mul]
    have h1 := (div_lt_iff₀ hR).mp hm_gt
    linarith
  exact hle.trans hinv

/-- Helper: integer powers of small elements with bounded `|k n| * gleasonNorm (S.B n) (u n)` lift
into `M.liftSubgroup`. -/
private lemma lift_zpow_of_gleasonNorm_le (F : FiniteGleasonFrame S) {u : ∀ n, seq.G n}
    {k : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (u n) < F.δ / 2)
    (hbd : ∀ᶠ n in (ultraFilter : Filter ℕ),
      |(k n : ℝ)| * gleasonNorm (S.B n) (u n) ≤ C) :
    ∃ g : M.liftSubgroup, UltraGroup.mk (fun n ↦ u n ^ k n) = g.val.val := by
  let N : ℕ := ⌊C / (F.δ / 2)⌋₊ + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hCN : C < (N : ℝ) * (F.δ / 2) := by
    have hlt := Nat.lt_floor_add_one (C / (F.δ / 2))
    have h1 : C / (F.δ / 2) < (N : ℝ) := by simpa [N, Nat.cast_add, Nat.cast_one] using hlt
    exact (div_lt_iff₀ (by linarith [F.δ_pos])).mp h1
  have hpow : UltraGroup.mk (fun n ↦ u n ^ k n) ∈ ultraSet (fun n ↦ S.B n ^ (2 * N)) := by
    refine (S.B_props.and (F.escape_sum.and (hu.and hbd))).mono
      fun n ⟨⟨_, h1B, hBinv⟩, hδn, hun, hkn⟩ ↦ ?_
    let a : ℕ := (k n).natAbs
    let q : ℕ := a / N
    let r : ℕ := a % N
    have hdiv : q * N + r = a := by rw [mul_comm]; exact Nat.div_add_mod a N
    have hr_le : r ≤ N := le_of_lt (Nat.mod_lt a hNpos)
    let s : seq.G n := if 0 ≤ k n then u n else (u n)⁻¹
    have hs_norm : gleasonNorm (S.B n) s = gleasonNorm (S.B n) (u n) := by
      dsimp only [s]; split_ifs
      · rfl
      · exact gleasonNorm_inv hBinv (u n)
    have hpow_s : u n ^ k n = (s ^ q) ^ N * s ^ r := by
      rw [← pow_mul, ← pow_add, hdiv]
      dsimp only [s, a]
      split_ifs with h0
      · rw [← zpow_natCast, Int.natAbs_of_nonneg h0]
      · push Not at h0
        have heq : k n = -((k n).natAbs : ℤ) := by omega
        conv_lhs => rw [heq, zpow_neg, zpow_natCast, ← inv_pow]
    have hsq_B : s ^ q ∈ S.B n := by
      refine mem_of_gleasonNorm_lt hδn ((gleasonNorm_pow_le (S.B n) s q).trans_lt ?_)
      have hqN : (q : ℝ) * (N : ℝ) ≤ |(k n : ℝ)| := by
        have h1 : q * N ≤ a := by omega
        have h2 : ((q * N : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
        have h3 : (a : ℝ) = |(k n : ℝ)| := by
          dsimp only [a]
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        simpa [Nat.cast_mul] using h2.trans_eq h3
      have hmul : (N : ℝ) * ((q : ℝ) * gleasonNorm (S.B n) s) ≤ C := by
        calc (N : ℝ) * ((q : ℝ) * gleasonNorm (S.B n) s)
            = ((q : ℝ) * (N : ℝ)) * gleasonNorm (S.B n) (u n) := by rw [hs_norm]; ring
          _ ≤ |(k n : ℝ)| * gleasonNorm (S.B n) (u n) :=
              mul_le_mul_of_nonneg_right hqN (gleasonNorm_nonneg _ _)
          _ ≤ C := hkn
      have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      nlinarith [F.δ_pos]
    have hs_B : s ∈ S.B n := mem_of_gleasonNorm_lt hδn (by rw [hs_norm]; linarith [F.δ_pos])
    have h1 : (s ^ q) ^ N ∈ S.B n ^ N := Set.pow_mem_pow (n := N) hsq_B
    have h2 : s ^ r ∈ S.B n ^ N :=
      Set.pow_subset_pow_right h1B hr_le (Set.pow_mem_pow (n := r) hs_B)
    dsimp only
    rw [hpow_s, two_mul, pow_add]
    exact Set.mul_mem_mul h1 h2
  obtain ⟨hbd', hG₀', -⟩ := S.mem_Uout_pow_of_mem_ultraSet_B_pow (2 * N) _ hpow
  exact ⟨⟨⟨UltraGroup.mk (fun n ↦ u n ^ k n), hbd'⟩, hG₀'⟩, rfl⟩

/-- **Rescaling Lemma**: any sequence `u` with `0 < gleasonNorm (S.B n) (u n) → 0` rescales at
step `M n = ⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊` to a nonzero Lie algebra direction
`X ∈ LieSpace M.D \ {0}`. -/
theorem FiniteGleasonFrame.exists_oneParam_of_gleasonNorm_tendsto_zero (F : FiniteGleasonFrame S)
    {u : ∀ n, seq.G n}
    (hpos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u n))
    (hlim : Tendsto (fun n ↦ gleasonNorm (S.B n) (u n)) (ultraFilter : Filter ℕ) (𝓝 0)) :
    ∃ X : LieSpace M.D, X ≠ 0 ∧
      Tendsto (fun n ↦ ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ))
        (ultraFilter : Filter ℕ) atTop ∧
      ∀ t : ℝ, ∃ g : M.liftSubgroup,
        UltraGroup.mk (fun n ↦
          u n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ)⌋) =
          g.val.val ∧
        M.projL g = LieSpace.exp (t • X) := by
  let Mu : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊
  have hu_small : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (u n) < F.δ / 2 :=
    ((Metric.tendsto_nhds.mp hlim) (F.δ / 2) (by linarith [F.δ_pos])).mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  have hMu_prod_le : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (Mu n : ℝ) * gleasonNorm (S.B n) (u n) ≤ F.δ / 2 :=
    hpos.mono fun n hpn ↦ by
      have hle : (Mu n : ℝ) ≤ (F.δ / 2) / gleasonNorm (S.B n) (u n) :=
        Nat.floor_le (div_nonneg (by linarith [F.δ_pos]) (le_of_lt hpn))
      exact (mul_le_mul_of_nonneg_right hle (le_of_lt hpn)).trans_eq
        (div_mul_cancel₀ _ (ne_of_gt hpn))
  have hMu_prod_gt : ∀ᶠ n in (ultraFilter : Filter ℕ),
      F.δ / 2 - gleasonNorm (S.B n) (u n) < (Mu n : ℝ) * gleasonNorm (S.B n) (u n) :=
    hpos.mono fun n hpn ↦ by
      have hgt : (F.δ / 2) / gleasonNorm (S.B n) (u n) < (Mu n : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hmul := mul_lt_mul_of_pos_right hgt hpn
      rw [div_mul_cancel₀ _ (ne_of_gt hpn)] at hmul
      linarith
  have hMu_top : Tendsto (fun n ↦ (Mu n : ℝ)) (ultraFilter : Filter ℕ) atTop := by
    refine tendsto_atTop.mpr fun R ↦ ?_
    have hη : 0 < (F.δ / 2) / (max R 0 + 1) := div_pos (by linarith [F.δ_pos]) (by positivity)
    have hlt := (Metric.tendsto_nhds.mp hlim) _ hη
    refine (hpos.and hlt).mono fun n ⟨hpn, hgn⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hgn
    have h1 : max R 0 + 1 < (F.δ / 2) / gleasonNorm (S.B n) (u n) := by
      rw [lt_div_iff₀ hpn]
      have h2 := (lt_div_iff₀ (by positivity : 0 < max R 0 + 1)).mp hgn
      linarith
    have h3 := Nat.lt_floor_add_one ((F.δ / 2) / gleasonNorm (S.B n) (u n))
    have h4 : R ≤ max R 0 := le_max_left R 0
    linarith
  have hlift : ∀ t : ℝ, ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦ u n ^ ⌊t * (Mu n : ℝ)⌋) = g.val.val := fun t ↦ by
    refine lift_zpow_of_gleasonNorm_le F (C := (|t| + 1) * (F.δ / 2))
      (by have := F.δ_pos; positivity) hu_small ?_
    refine (hu_small.and hMu_prod_le).mono fun n ⟨hsm, hmp⟩ ↦ ?_
    have habs : |(⌊t * (Mu n : ℝ)⌋ : ℝ)| ≤ |t| * (Mu n : ℝ) + 1 :=
      abs_floor_mul_le t (Nat.cast_nonneg _)
    have hgnn : 0 ≤ gleasonNorm (S.B n) (u n) := gleasonNorm_nonneg _ _
    calc |(⌊t * (Mu n : ℝ)⌋ : ℝ)| * gleasonNorm (S.B n) (u n)
        ≤ (|t| * (Mu n : ℝ) + 1) * gleasonNorm (S.B n) (u n) :=
          mul_le_mul_of_nonneg_right habs hgnn
      _ = |t| * ((Mu n : ℝ) * gleasonNorm (S.B n) (u n)) + gleasonNorm (S.B n) (u n) := by ring
      _ ≤ |t| * (F.δ / 2) + (F.δ / 2) := by nlinarith [abs_nonneg t]
      _ = (|t| + 1) * (F.δ / 2) := by ring
  let γfun : ℝ → M.L := fun t ↦ M.projL (hlift t).choose
  have hγ_add : ∀ s t : ℝ, γfun (s + t) = γfun s * γfun t := fun s t ↦ by
    let d : ℕ → ℤ := fun n ↦
      ⌊(s + t) * (Mu n : ℝ)⌋ - (⌊s * (Mu n : ℝ)⌋ + ⌊t * (Mu n : ℝ)⌋)
    have hd_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (u n ^ d n))
        (ultraFilter : Filter ℕ) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hlt := (Metric.tendsto_nhds.mp hlim) ε hε
      refine (S.B_props.and hlt).mono fun n ⟨⟨_, _, hBinv⟩, hgn⟩ ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hgn ⊢
      have hd_bd : |(d n : ℝ)| ≤ 1 := by
        dsimp only [d]
        rw [Int.cast_sub, Int.cast_add, abs_le]
        have h1 : (⌊(s + t) * (Mu n : ℝ)⌋ : ℝ) ≤ (s + t) * (Mu n : ℝ) := Int.floor_le _
        have h2 : (s + t) * (Mu n : ℝ) - 1 < (⌊(s + t) * (Mu n : ℝ)⌋ : ℝ) := by
          linarith [Int.lt_floor_add_one ((s + t) * (Mu n : ℝ))]
        have h3 : (⌊s * (Mu n : ℝ)⌋ : ℝ) ≤ s * (Mu n : ℝ) := Int.floor_le _
        have h4 : s * (Mu n : ℝ) - 1 < (⌊s * (Mu n : ℝ)⌋ : ℝ) := by
          linarith [Int.lt_floor_add_one (s * (Mu n : ℝ))]
        have h5 : (⌊t * (Mu n : ℝ)⌋ : ℝ) ≤ t * (Mu n : ℝ) := Int.floor_le _
        have h6 : t * (Mu n : ℝ) - 1 < (⌊t * (Mu n : ℝ)⌋ : ℝ) := by
          linarith [Int.lt_floor_add_one (t * (Mu n : ℝ))]
        have hlo : (⌊s * (Mu n : ℝ)⌋ : ℤ) + ⌊t * (Mu n : ℝ)⌋ ≤
            ⌊(s + t) * (Mu n : ℝ)⌋ := by
          rw [Int.le_floor, Int.cast_add]; linarith
        have hloR : (⌊s * (Mu n : ℝ)⌋ : ℝ) + (⌊t * (Mu n : ℝ)⌋ : ℝ) ≤
            (⌊(s + t) * (Mu n : ℝ)⌋ : ℝ) := by exact_mod_cast hlo
        have hhi : (⌊(s + t) * (Mu n : ℝ)⌋ : ℤ) ≤
            ⌊s * (Mu n : ℝ)⌋ + ⌊t * (Mu n : ℝ)⌋ + 1 := by
          have : (⌊(s + t) * (Mu n : ℝ)⌋ : ℝ) <
              ((⌊s * (Mu n : ℝ)⌋ + ⌊t * (Mu n : ℝ)⌋ + 2 : ℤ) : ℝ) := by
            push_cast; linarith
          have hltZ : ⌊(s + t) * (Mu n : ℝ)⌋ <
              ⌊s * (Mu n : ℝ)⌋ + ⌊t * (Mu n : ℝ)⌋ + 2 := by
            exact_mod_cast this
          omega
        have hhiR : (⌊(s + t) * (Mu n : ℝ)⌋ : ℝ) ≤
            (⌊s * (Mu n : ℝ)⌋ : ℝ) + (⌊t * (Mu n : ℝ)⌋ : ℝ) + 1 := by
          exact_mod_cast hhi
        constructor <;> linarith
      calc gleasonNorm (S.B n) (u n ^ d n)
          ≤ |(d n : ℝ)| * gleasonNorm (S.B n) (u n) := gleasonNorm_zpow_le hBinv (u n) (d n)
        _ ≤ 1 * gleasonNorm (S.B n) (u n) :=
            mul_le_mul_of_nonneg_right hd_bd (gleasonNorm_nonneg _ _)
        _ < ε := by linarith
    obtain ⟨hd, hdeq, hd1⟩ := F.tendsto_gleasonNorm_zero_iff_projL_eq_one.mp hd_lim
    have hmul_eq : (hlift (s + t)).choose = (hlift s).choose * (hlift t).choose * hd := by
      apply Subtype.ext; apply Subtype.ext
      change (hlift (s + t)).choose.val.val =
        (hlift s).choose.val.val * (hlift t).choose.val.val * hd.val.val
      rw [← (hlift (s + t)).choose_spec, ← (hlift s).choose_spec,
        ← (hlift t).choose_spec, ← hdeq]
      refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only
      rw [← zpow_add, ← zpow_add]
      congr 1; dsimp only [d]; omega
    dsimp only [γfun]
    rw [hmul_eq, map_mul, map_mul, hd1, mul_one]
  have hγ_cont : Continuous γfun := by
    have h0 : Tendsto γfun (𝓝 0) (𝓝 1) := by
      rw [tendsto_nhds]
      intro W hWo h1W
      obtain ⟨C₀, hC₀c, hC₀nhds, -, hC₀sub⟩ :=
        exists_compact_symm_nhds_one_subset (hWo.mem_nhds h1W)
      obtain ⟨Z, -, hZin, hZout⟩ := M.exists_internal_nhd_sandwich hC₀c hWo hC₀sub
      obtain ⟨η, hηpos, hηZ⟩ := S.exists_escapeNorm_lt_imp_mem hC₀nhds hZin
      let ε : ℝ := min (1 / 4) (η / 4)
      have hεpos : 0 < ε := lt_min (by norm_num) (by linarith)
      refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hεpos) fun t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hsmall_g : ∀ᶠ n in (ultraFilter : Filter ℕ),
          gleasonNorm (S.B n) (u n ^ ⌊t * (Mu n : ℝ)⌋) < min (F.δ / 2) (η * F.δ / 2) := by
        have hlt_u := (Metric.tendsto_nhds.mp hlim) (min (F.δ / 4) (η * F.δ / 4))
          (lt_min (by linarith [F.δ_pos]) (by have := F.δ_pos; positivity))
        refine (S.B_props.and (hMu_prod_le.and hlt_u)).mono
          fun n ⟨⟨_, _, hBinv⟩, hmp, hgn⟩ ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hgn
        have habs : |(⌊t * (Mu n : ℝ)⌋ : ℝ)| ≤ |t| * (Mu n : ℝ) + 1 :=
          abs_floor_mul_le t (Nat.cast_nonneg _)
        have hle := (gleasonNorm_zpow_le hBinv (u n) ⌊t * (Mu n : ℝ)⌋).trans
          (mul_le_mul_of_nonneg_right habs (gleasonNorm_nonneg _ _))
        have hsplit : (|t| * (Mu n : ℝ) + 1) * gleasonNorm (S.B n) (u n) =
            |t| * ((Mu n : ℝ) * gleasonNorm (S.B n) (u n)) + gleasonNorm (S.B n) (u n) := by ring
        rw [hsplit] at hle
        have ht1 : |t| < 1 / 4 := lt_of_lt_of_le ht (min_le_left _ _)
        have ht2 : |t| < η / 4 := lt_of_lt_of_le ht (min_le_right _ _)
        have hgn1 : gleasonNorm (S.B n) (u n) < F.δ / 4 := lt_of_lt_of_le hgn (min_le_left _ _)
        have hgn2 : gleasonNorm (S.B n) (u n) < η * F.δ / 4 :=
          lt_of_lt_of_le hgn (min_le_right _ _)
        refine lt_min ?_ ?_
        · have : |t| * ((Mu n : ℝ) * gleasonNorm (S.B n) (u n)) ≤ (1 / 4) * (F.δ / 2) :=
            mul_le_mul (le_of_lt ht1) hmp
              (mul_nonneg (Nat.cast_nonneg _) (gleasonNorm_nonneg _ _)) (by norm_num)
          linarith [F.δ_pos]
        · have : |t| * ((Mu n : ℝ) * gleasonNorm (S.B n) (u n)) ≤ (η / 4) * (F.δ / 2) :=
            mul_le_mul (le_of_lt ht2) hmp
              (mul_nonneg (Nat.cast_nonneg _) (gleasonNorm_nonneg _ _)) (by linarith)
          nlinarith [F.δ_pos, hηpos]
      have hinZ : (hlift t).choose.val.val ∈ ultraSet Z := by
        rw [← (hlift t).choose_spec]
        refine (S.B_props.and (F.escape_sum.and (hηZ.and hsmall_g))).mono
          fun n ⟨⟨_, h1B, _⟩, hδn, hZn, hgn⟩ ↦ ?_
        refine hZn _ ?_
        have hesc := escapeNorm_le_of_gleasonNorm h1B F.δ_pos hδn
          (lt_of_lt_of_le hgn (min_le_left _ _))
        have h2 : (2 / F.δ) * gleasonNorm (S.B n) (u n ^ ⌊t * (Mu n : ℝ)⌋) < η := by
          have hlt2 := lt_of_lt_of_le hgn (min_le_right _ _)
          have hmul := mul_lt_mul_of_pos_left hlt2 (by have := F.δ_pos; positivity : 0 < 2 / F.δ)
          have hsimp : (2 / F.δ) * (η * F.δ / 2) = η := by field_simp [ne_of_gt F.δ_pos]
          linarith
        exact lt_of_le_of_lt hesc h2
      obtain ⟨hbd', hG₀', hWmem⟩ := hZout _ hinZ
      have heq : (⟨⟨(hlift t).choose.val.val, hbd'⟩, hG₀'⟩ : M.liftSubgroup) =
          (hlift t).choose :=
        Subtype.ext (Subtype.ext rfl)
      rwa [heq] at hWmem
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    have hshift : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
      simpa [sub_self] using (continuous_sub_right t₀).continuousAt (x := t₀).tendsto
    have hmul : Tendsto (fun t : ℝ ↦ γfun t₀ * γfun (t - t₀))
        (𝓝 t₀) (𝓝 (γfun t₀ * 1)) :=
      tendsto_const_nhds.mul (h0.comp hshift)
    rw [mul_one] at hmul
    refine hmul.congr fun t ↦ ?_
    rw [← hγ_add, add_sub_cancel]
  let X : LieSpace M.D := ⟨⟨γfun, hγ_add, hγ_cont⟩⟩
  have hX_ne : X ≠ 0 := by
    intro hX0
    have hγ1 : γfun 1 = 1 := by
      have h1 : LieSpace.exp ((1 : ℝ) • X) = 1 := by
        rw [hX0, smul_zero, LieSpace.exp_zero]
      rw [LieSpace.exp_smul] at h1
      exact h1
    have h1_lim : Tendsto (fun n ↦ gleasonNorm (S.B n) (u n ^ ⌊(1 : ℝ) * (Mu n : ℝ)⌋))
        (ultraFilter : Filter ℕ) (𝓝 0) :=
      F.tendsto_gleasonNorm_zero_iff_projL_eq_one.mpr
        ⟨(hlift 1).choose, (hlift 1).choose_spec, hγ1⟩
    have hge : ∀ᶠ n in (ultraFilter : Filter ℕ),
        (F.δ / 2) * (F.δ / 4) ≤ gleasonNorm (S.B n) (u n ^ ⌊(1 : ℝ) * (Mu n : ℝ)⌋) := by
      have hlt_u := (Metric.tendsto_nhds.mp hlim) (F.δ / 4) (by linarith [F.δ_pos])
      refine (S.B_props.and (F.escape_sum.and
          (hMu_prod_le.and (hMu_prod_gt.and hlt_u)))).mono
        fun n ⟨⟨_, h1B, _⟩, hδn, hle, hgt, hgn⟩ ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hgn
      have heq : ⌊(1 : ℝ) * (Mu n : ℝ)⌋ = (Mu n : ℤ) := by
        rw [one_mul]; exact Int.floor_natCast _
      rw [heq, zpow_natCast]
      have hpow_ge := gleasonNorm_pow_ge_of_escape_sum h1B hδn hle
      have hmid : F.δ / 4 ≤ (Mu n : ℝ) * gleasonNorm (S.B n) (u n) := by linarith
      calc (F.δ / 2) * (F.δ / 4)
          ≤ (F.δ / 2) * ((Mu n : ℝ) * gleasonNorm (S.B n) (u n)) :=
            mul_le_mul_of_nonneg_left hmid (by linarith [F.δ_pos])
        _ = (F.δ / 2) * (Mu n : ℝ) * gleasonNorm (S.B n) (u n) := by ring
        _ ≤ gleasonNorm (S.B n) (u n ^ Mu n) := hpow_ge
    have h0_ge := ge_of_tendsto h1_lim hge
    nlinarith [F.δ_pos]
  refine ⟨X, hX_ne, hMu_top, fun t ↦ ⟨(hlift t).choose, (hlift t).choose_spec, ?_⟩⟩
  rw [LieSpace.exp_smul]; rfl

/-- If `u` rescales to `X` at step `M_u n = ⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊` and
`(k n : ℝ) / (M_u n : ℝ) → t` along `ultraFilter`, then `u n ^ k n` lifts and projects to
`LieSpace.exp (t • X)`. -/
theorem FiniteGleasonFrame.projL_zpow_of_tendsto_ratio (F : FiniteGleasonFrame S)
    {u : ∀ n, seq.G n} {X : LieSpace M.D} {k : ℕ → ℤ} {t : ℝ}
    (hpos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u n))
    (hM_top : Tendsto (fun n ↦ ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ))
      (ultraFilter : Filter ℕ) atTop)
    (hX : ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        u n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ)⌋) = g.val.val ∧
      M.projL g = LieSpace.exp (t • X))
    (hk : Tendsto (fun n ↦
        (k n : ℝ) / ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ))
      (ultraFilter : Filter ℕ) (𝓝 t)) :
    ∃ g : M.liftSubgroup, UltraGroup.mk (fun n ↦ u n ^ k n) = g.val.val ∧
      M.projL g = LieSpace.exp (t • X) := by
  let Mu : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊
  let d : ℕ → ℤ := fun n ↦ k n - ⌊t * (Mu n : ℝ)⌋
  have hMu_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mu n : ℝ) :=
    (tendsto_atTop.mp hM_top 1).mono fun _ h ↦ by linarith
  have hMu_prod_le : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (Mu n : ℝ) * gleasonNorm (S.B n) (u n) ≤ F.δ / 2 :=
    hpos.mono fun n hpn ↦ by
      have hle : (Mu n : ℝ) ≤ (F.δ / 2) / gleasonNorm (S.B n) (u n) :=
        Nat.floor_le (div_nonneg (by linarith [F.δ_pos]) (le_of_lt hpn))
      exact (mul_le_mul_of_nonneg_right hle (le_of_lt hpn)).trans_eq
        (div_mul_cancel₀ _ (ne_of_gt hpn))
  have hfl_ratio : Tendsto (fun n ↦ (⌊t * (Mu n : ℝ)⌋ : ℝ) / (Mu n : ℝ))
      (ultraFilter : Filter ℕ) (𝓝 t) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hbig := tendsto_atTop.mp hM_top (2 / ε)
    refine (hMu_pos.and hbig).mono fun n ⟨hMp, hMb⟩ ↦ ?_
    rw [Real.dist_eq, abs_lt]
    have h1 : (⌊t * (Mu n : ℝ)⌋ : ℝ) ≤ t * (Mu n : ℝ) := Int.floor_le _
    have h2 : t * (Mu n : ℝ) - 1 < (⌊t * (Mu n : ℝ)⌋ : ℝ) := by
      linarith [Int.lt_floor_add_one (t * (Mu n : ℝ))]
    have h3 : (⌊t * (Mu n : ℝ)⌋ : ℝ) / (Mu n : ℝ) ≤ t := (div_le_iff₀ hMp).mpr h1
    have h4 : t - 1 / (Mu n : ℝ) < (⌊t * (Mu n : ℝ)⌋ : ℝ) / (Mu n : ℝ) := by
      rw [lt_div_iff₀ hMp]
      have : (t - 1 / (Mu n : ℝ)) * (Mu n : ℝ) = t * (Mu n : ℝ) - 1 := by
        field_simp [ne_of_gt hMp]
      linarith
    have h5 : 1 / (Mu n : ℝ) < ε := by
      rw [div_lt_iff₀ hMp]
      have : 2 ≤ ε * (Mu n : ℝ) := by have := (div_le_iff₀ hε).mp hMb; linarith
      linarith
    constructor <;> linarith
  have hd_ratio : Tendsto (fun n ↦ (d n : ℝ) / (Mu n : ℝ))
      (ultraFilter : Filter ℕ) (𝓝 0) := by
    have hsub := hk.sub hfl_ratio
    rw [sub_self] at hsub
    exact hsub.congr fun n ↦ by dsimp only [d]; rw [Int.cast_sub, sub_div]
  have hd_norm : Tendsto (fun n ↦ gleasonNorm (S.B n) (u n ^ d n))
      (ultraFilter : Filter ℕ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hlt := (Metric.tendsto_nhds.mp hd_ratio) (ε / F.δ) (div_pos hε F.δ_pos)
    refine (S.B_props.and (hMu_pos.and (hMu_prod_le.and hlt))).mono
      fun n ⟨⟨_, _, hBinv⟩, hMp, hmp, hdn⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero] at hdn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)]
    have habs_div : |(d n : ℝ)| / (Mu n : ℝ) < ε / F.δ := by
      rwa [abs_div, abs_of_pos hMp] at hdn
    have hle := gleasonNorm_zpow_le hBinv (u n) (d n)
    calc gleasonNorm (S.B n) (u n ^ d n)
        ≤ |(d n : ℝ)| * gleasonNorm (S.B n) (u n) := hle
      _ = (|(d n : ℝ)| / (Mu n : ℝ)) * ((Mu n : ℝ) * gleasonNorm (S.B n) (u n)) := by
          field_simp [ne_of_gt hMp]
      _ ≤ (ε / F.δ) * (F.δ / 2) :=
          mul_le_mul (le_of_lt habs_div) hmp
            (mul_nonneg (Nat.cast_nonneg _) (gleasonNorm_nonneg _ _))
            (div_nonneg (le_of_lt hε) (le_of_lt F.δ_pos))
      _ = ε / 2 := by field_simp [ne_of_gt F.δ_pos]
      _ < ε := by linarith
  obtain ⟨gt, hgt_eq, hgt_proj⟩ := hX
  obtain ⟨gd, hgd_eq, hgd_1⟩ := F.tendsto_gleasonNorm_zero_iff_projL_eq_one.mp hd_norm
  refine ⟨gt * gd, ?_, by rw [map_mul, hgt_proj, hgd_1, mul_one]⟩
  change UltraGroup.mk (fun n ↦ u n ^ k n) = gt.val.val * gd.val.val
  rw [← hgt_eq, ← hgd_eq]
  refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← zpow_add]
  congr 1; dsimp only [d, Mu]; ring

end Rescaling

/-! ### Dirichlet–Trotter–BCH Linear Dependence Theorem -/

section LinearDep

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

/-- Helper: product of a `List.ofFn` in `M.liftSubgroup` matches the pointwise ultragroup
product. -/
private lemma ultraGroup_list_ofFn_prod {k : ℕ} (g : Fin k → M.liftSubgroup)
    (x : Fin k → ∀ n, seq.G n) (hx : ∀ i, UltraGroup.mk (x i) = (g i).val.val) :
    UltraGroup.mk (fun n ↦ (List.ofFn fun i ↦ x i n).prod) =
      ((List.ofFn g).prod : M.liftSubgroup).val.val := by
  induction k with
  | zero =>
    exact Quotient.sound (Filter.Eventually.of_forall fun _ ↦ rfl)
  | succ k ih =>
    have htail := ih (fun i ↦ g i.succ) (fun i ↦ x i.succ) (fun i ↦ hx i.succ)
    have hprod_g : ((List.ofFn g).prod : M.liftSubgroup).val.val =
        (g 0).val.val * ((List.ofFn fun i : Fin k ↦ g i.succ).prod : M.liftSubgroup).val.val := by
      rw [List.ofFn_succ, List.prod_cons]; rfl
    rw [hprod_g, ← hx 0, ← htail]
    refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [List.ofFn_succ, List.prod_cons]

/-- Helper: map `M.projL` through `List.ofFn` product. -/
private lemma map_list_ofFn_prod {G H : Type*} [Group G] [Group H] (f : G →* H) {k : ℕ}
    (g : Fin k → G) : f (List.ofFn g).prod = (List.ofFn fun i ↦ f (g i)).prod := by
  rw [map_list_prod, List.map_ofFn]; rfl

/-- Helper: a sequence taking values in a `Finset` is eventually constant along `ultraFilter`. -/
private lemma exists_mem_finset_eventually_eq {α : Type*}
    (s : Finset α) (f : ℕ → α) (hf : ∀ᶠ n in (ultraFilter : Filter ℕ), f n ∈ s) :
    ∃ a ∈ s, ∀ᶠ n in (ultraFilter : Filter ℕ), f n = a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    have hemp : (∅ : Set ℕ) ∈ (ultraFilter : Filter ℕ) :=
      Filter.mem_of_superset hf fun n hn ↦ by simp at hn
    exact Filter.empty_notMem _ hemp
  | @insert a s has ih =>
    have hunion : ({n : ℕ | f n = a} ∪ {n : ℕ | f n ∈ s}) ∈ (ultraFilter : Filter ℕ) :=
      Filter.mem_of_superset hf fun n hn ↦ by simpa [Finset.mem_insert] using hn
    rcases (Ultrafilter.union_mem_iff (f := ultraFilter)).mp hunion with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨b, hbs, hbe⟩ := ih hs
      exact ⟨b, Finset.mem_insert_of_mem hbs, hbe⟩

/-- Helper: floor scaling product bounds for an infinitesimal sequence. -/
private lemma rescale_prod_bounds (F : FiniteGleasonFrame S) {u : ∀ n, seq.G n}
    (hpos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u n))
    (hlim : Tendsto (fun n ↦ gleasonNorm (S.B n) (u n)) (ultraFilter : Filter ℕ) (𝓝 0)) :
    ∀ᶠ n in (ultraFilter : Filter ℕ),
      F.δ / 4 ≤ ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) *
          gleasonNorm (S.B n) (u n) ∧
      ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) *
          gleasonNorm (S.B n) (u n) ≤ F.δ / 2 := by
  have hlt := (Metric.tendsto_nhds.mp hlim) (F.δ / 4) (by linarith [F.δ_pos])
  refine (hpos.and hlt).mono fun n ⟨hpn, hgn⟩ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hgn
  have hle : ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) ≤
      (F.δ / 2) / gleasonNorm (S.B n) (u n) :=
    Nat.floor_le (div_nonneg (by linarith [F.δ_pos]) (le_of_lt hpn))
  have hgt : (F.δ / 2) / gleasonNorm (S.B n) (u n) <
      ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u n)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 := (mul_le_mul_of_nonneg_right hle (le_of_lt hpn)).trans_eq
    (div_mul_cancel₀ _ (ne_of_gt hpn))
  have h2 := mul_lt_mul_of_pos_right hgt hpn
  rw [div_mul_cancel₀ _ (ne_of_gt hpn)] at h2
  exact ⟨by linarith, h1⟩

/-- Helper: floor ratio `(⌊t * M n⌋₊ : ℝ) / M n → t` when `M n → ∞`. -/
private lemma tendsto_natFloor_mul_div {Mseq : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (hM_top : Tendsto (fun n ↦ (Mseq n : ℝ)) (ultraFilter : Filter ℕ) atTop) :
    Tendsto (fun n ↦ ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) / (Mseq n : ℝ))
      (ultraFilter : Filter ℕ) (𝓝 t) ∧
    ∀ᶠ n in (ultraFilter : Filter ℕ),
      (t / 2) * (Mseq n : ℝ) ≤ ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) ∧
      ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) ≤ t * (Mseq n : ℝ) := by
  have hM_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mseq n : ℝ) :=
    (tendsto_atTop.mp hM_top 1).mono fun _ h ↦ by linarith
  constructor
  · refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    have hbig := tendsto_atTop.mp hM_top (2 / η)
    refine (hM_pos.and hbig).mono fun n ⟨hMp, hMb⟩ ↦ ?_
    rw [Real.dist_eq, abs_lt]
    have h1 : ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) ≤ t * (Mseq n : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt ht) (Nat.cast_nonneg _))
    have h2 : t * (Mseq n : ℝ) - 1 < ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) := by
      linarith [Nat.lt_floor_add_one (t * (Mseq n : ℝ))]
    have h3 : ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) / (Mseq n : ℝ) ≤ t :=
      (div_le_iff₀ hMp).mpr h1
    have h4 : t - 1 / (Mseq n : ℝ) <
        ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) / (Mseq n : ℝ) := by
      rw [lt_div_iff₀ hMp]
      have : (t - 1 / (Mseq n : ℝ)) * (Mseq n : ℝ) = t * (Mseq n : ℝ) - 1 := by
        field_simp [ne_of_gt hMp]
      linarith
    have h5 : 1 / (Mseq n : ℝ) < η := by
      rw [div_lt_iff₀ hMp]
      have : 2 ≤ η * (Mseq n : ℝ) := by have := (div_le_iff₀ hη).mp hMb; linarith
      linarith
    constructor <;> linarith
  · refine (tendsto_atTop.mp hM_top (2 / t)).mono fun n hMb ↦ ?_
    have h1 : ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) ≤ t * (Mseq n : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt ht) (Nat.cast_nonneg _))
    have h2 : t * (Mseq n : ℝ) - 1 < ((⌊t * (Mseq n : ℝ)⌋₊ : ℕ) : ℝ) := by
      linarith [Nat.lt_floor_add_one (t * (Mseq n : ℝ))]
    have h3 : 2 ≤ t * (Mseq n : ℝ) := by have := (div_le_iff₀ ht).mp hMb; linarith
    exact ⟨by linarith, h1⟩

/-- Trotter + BCH core step for `exists_small_word_of_linearDep` once `p`, `q`, `ρ`, `Q`
are pinned. -/
theorem FiniteGleasonFrame.small_word_trotter_bch (F : FiniteGleasonFrame S) {k : ℕ}
    {u : Fin k → ∀ n, seq.G n} {v : ∀ n, seq.G n}
    {X : Fin k → LieSpace M.D} {Y : LieSpace M.D} {c ρ : Fin k → ℝ}
    {Cord ε rIn rB : ℝ} {Q p : ℕ} {q : Fin k → ℕ → ℤ}
    (hCord : 0 < Cord) (hε : 0 < ε) (hrIn_pos : 0 < rIn) (hrB_pos : 0 < rB)
    (hQpos : 0 < Q) (hp1 : 1 ≤ p)
    (hu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (u i n))
    (hu_X : ∀ i (t : ℝ), ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        u i n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ)⌋) =
        g.val.val ∧
      M.projL g = LieSpace.exp (t • X i))
    (hv_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (v n))
    (hv_Y : ∀ t : ℝ, ∃ g : M.liftSubgroup,
      UltraGroup.mk (fun n ↦
        v n ^ ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℕ) : ℝ)⌋) = g.val.val ∧
      M.projL g = LieSpace.exp (t • Y))
    (hMu_top : ∀ i, Tendsto
      (fun n ↦ ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ))
      (ultraFilter : Filter ℕ) atTop)
    (hMv_top : Tendsto
      (fun n ↦ ((⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℕ) : ℝ))
      (ultraFilter : Filter ℕ) atTop)
    (hMv_prod : ∀ᶠ n in (ultraFilter : Filter ℕ),
      F.δ / 4 ≤ ((⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℕ) : ℝ) *
          gleasonNorm (S.B n) (v n) ∧
      ((⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℕ) : ℝ) *
          gleasonNorm (S.B n) (v n) ≤ F.δ / 2)
    (hdep : Y = ∑ i : Fin k, c i • X i)
    (hgle_exp : ∀ (y : M.liftSubgroup) (xy : ∀ n, seq.G n), UltraGroup.mk xy = y.val.val →
      ∀ (Z : LieSpace M.D), M.projL y = LieSpace.exp Z →
        ∀ (R : ℝ), 0 < R → ‖Z‖ < R →
          ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (xy n) ≤ R / rIn)
    (hbch_list : ∀ xs : List (LieSpace M.D), (xs.map (‖·‖)).sum < rB →
      ∃ Z : LieSpace M.D, (xs.map LieSpace.exp).prod = LieSpace.exp Z ∧
        ‖Z - xs.sum‖ ≤
          (4 * M.D.cConj ^ 2 * M.D.cComm / M.D.δ) * ((xs.map (‖·‖)).sum) ^ 2)
    (hq_size : ∀ i : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
      |(q i n : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
        (2 * (p : ℝ) * |c i| + Cord) * gleasonNorm (S.B n) (v n))
    (hρ_abs : ∀ i : Fin k, |ρ i| ≤ 2 * Cord / (Q : ℝ))
    (hρ_lim : ∀ i : Fin k, Tendsto
      (fun n ↦ ((q i n : ℝ) - (p : ℝ) * (c i *
        (((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ) /
         ((⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℕ) : ℝ)))) *
        (((⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊ : ℕ) : ℝ) /
         ((⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊ : ℕ) : ℝ)))
      (ultraFilter : Filter ℕ) (𝓝 (ρ i)))
    (hQ_small : (2 * Cord * ((∑ i : Fin k, ‖X i‖) + 1) / (Q : ℝ)) / rIn <
      (F.δ * F.δ / 64) * ε) :
    ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (v n ^ p * (List.ofFn fun i ↦ u i n ^ (-q i n)).prod) <
        ε * gleasonNorm (S.B n) (v n) := by
  let Mu : Fin k → ℕ → ℕ := fun i n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊
  let Mv : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hQ1 : (1 : ℝ) / (Q : ℝ) ≤ 1 := by
    rw [div_le_one hQposR]; exact_mod_cast Nat.succ_le_of_lt hQpos
  have hMv_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mv n : ℝ) :=
    (tendsto_atTop.mp hMv_top 1).mono fun _ h ↦ by linarith
  have hMu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mu i n : ℝ) :=
    fun i ↦ (tendsto_atTop.mp (hMu_top i) 1).mono fun _ h ↦ by linarith
  let SX : ℝ := (∑ i : Fin k, ‖X i‖) + 1
  have hSX_pos : 0 < SX := by
    have : 0 ≤ ∑ i : Fin k, ‖X i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (X i)
    linarith
  let Abd : ℝ := (p : ℝ) + ∑ i : Fin k, (2 * (p : ℝ) * |c i| + Cord)
  have hAbd_pos : 0 < Abd := by
    have hsum : 0 ≤ ∑ i : Fin k, (2 * (p : ℝ) * |c i| + Cord) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    linarith
  let BX : ℝ :=
    (p : ℝ) * ‖Y‖ + ∑ i : Fin k, ((p : ℝ) * |c i| + 2 * Cord) * ‖X i‖ + 1
  have hBX_pos : 0 < BX := by
    have hsum : 0 ≤ ∑ i : Fin k, ((p : ℝ) * |c i| + 2 * Cord) * ‖X i‖ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (norm_nonneg _)
    have h1 : 0 ≤ (p : ℝ) * ‖Y‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    linarith
  let CB : ℝ := 4 * M.D.cConj ^ 2 * M.D.cComm / M.D.δ
  have hCB_nn : 0 ≤ CB := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt M.D.cComm_pos))
    (le_of_lt M.D.δ_pos)
  let Ctrot : ℝ := F.cConj ^ (k + 1) * F.cConj * F.cComm * (Abd * (F.δ / 2)) ^ 2
  have hCtrot_nn : 0 ≤ Ctrot := by
    have h1 : 0 ≤ F.cConj := le_trans zero_le_one F.cConj_ge_one
    have h2 : 0 ≤ F.cComm := le_of_lt F.cComm_pos
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 _) h1) h2) (sq_nonneg _)
  let Cquad : ℝ := Ctrot + (CB * BX ^ 2 + 1) / rIn
  have hCquad_pos : 0 < Cquad := by
    have hnum : 0 < CB * BX ^ 2 + 1 := by nlinarith [sq_nonneg BX]
    have hdiv : 0 < (CB * BX ^ 2 + 1) / rIn := div_pos hnum hrIn_pos
    linarith
  let gap : ℝ := (F.δ * F.δ / 64) * ε - (2 * Cord * SX / (Q : ℝ)) / rIn
  have hgap_pos : 0 < gap := sub_pos.mpr hQ_small
  let t : ℝ := min (1 / (2 * Abd)) (min (rB / (2 * BX)) (gap / (2 * Cquad)))
  have ht_pos : 0 < t := lt_min
    (div_pos one_pos (by linarith))
    (lt_min (div_pos hrB_pos (by linarith)) (div_pos hgap_pos (by linarith)))
  have ht_Abd : t * Abd ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (2 * Abd) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hAbd_pos)
    have hsimp : 1 / (2 * Abd) * Abd = 1 / 2 := by field_simp [ne_of_gt hAbd_pos]
    linarith
  have ht_BX : t * BX < rB := by
    have h1 : t ≤ rB / (2 * BX) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hBX_pos)
    have hsimp : rB / (2 * BX) * BX = rB / 2 := by field_simp [ne_of_gt hBX_pos]
    linarith
  have ht_quad : (2 * Cord * SX / (Q : ℝ)) / rIn + Cquad * t < (F.δ * F.δ / 64) * ε := by
    have h1 : t ≤ gap / (2 * Cquad) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hCquad_pos)
    have hsimp : Cquad * (gap / (2 * Cquad)) = gap / 2 := by field_simp [ne_of_gt hCquad_pos]
    dsimp only [gap] at hsimp hgap_pos
    linarith
  let N : ℕ → ℕ := fun n ↦ ⌊t * (Mv n : ℝ)⌋₊
  obtain ⟨hN_ratio, hN_bounds⟩ := tendsto_natFloor_mul_div ht_pos hMv_top
  let L : ∀ n, List (seq.G n) := fun n ↦
    (v n ^ p) :: List.ofFn (fun i : Fin k ↦ u i n ^ (-q i n))
  let w : ∀ n, seq.G n := fun n ↦ (L n).prod
  let z : ∀ n, seq.G n := fun n ↦ ((L n).map (· ^ N n)).prod
  have hL_sum : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ((L n).map (gleasonNorm (S.B n))).sum ≤ Abd * gleasonNorm (S.B n) (v n) := by
    have hq_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ i : Fin k, |(q i n : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
          (2 * (p : ℝ) * |c i| + Cord) * gleasonNorm (S.B n) (v n) :=
      Filter.eventually_all.mpr hq_size
    refine (S.B_props.and hq_all).mono fun n ⟨⟨_, _, hBinv⟩, hqn⟩ ↦ ?_
    dsimp only [L, Abd]
    rw [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply]
    have hv_pow : gleasonNorm (S.B n) (v n ^ p) ≤ (p : ℝ) * gleasonNorm (S.B n) (v n) :=
      gleasonNorm_pow_le (S.B n) (v n) p
    have hu_sum : (∑ i : Fin k, gleasonNorm (S.B n) (u i n ^ (-q i n))) ≤
        (∑ i : Fin k, (2 * (p : ℝ) * |c i| + Cord)) * gleasonNorm (S.B n) (v n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := gleasonNorm_zpow_le hBinv (u i n) (-q i n)
      simp only [Int.cast_neg, abs_neg] at h1
      exact h1.trans (hqn i)
    linarith
  have htrot_and_lo : ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (w n ^ N n * (z n)⁻¹) ≤ Ctrot * t ^ 2 ∧
      (F.δ * F.δ / 16) * t * gleasonNorm (S.B n) (w n) ≤
        gleasonNorm (S.B n) (w n ^ N n) * gleasonNorm (S.B n) (v n) := by
    refine (S.B_props.and (F.escape_sum.and (F.conj_le.and (F.comm_le.and
        (hMv_prod.and (hN_bounds.and hL_sum)))))).mono
      fun n ⟨⟨_, h1B, _⟩, hδn, hconjn, hcommn,
        ⟨hMv_lo, hMv_hi⟩, ⟨hN_lo, hN_hi⟩, hLs⟩ ↦ ?_
    have hL_nn : 0 ≤ ((L n).map (gleasonNorm (S.B n))).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr; exact gleasonNorm_nonneg _ a
    have hN_Ls : (N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum ≤ t * Abd * (F.δ / 2) := by
      calc (N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum
          ≤ (t * (Mv n : ℝ)) * (Abd * gleasonNorm (S.B n) (v n)) :=
            mul_le_mul hN_hi hLs hL_nn (mul_nonneg (le_of_lt ht_pos) (Nat.cast_nonneg _))
        _ = t * Abd * ((Mv n : ℝ) * gleasonNorm (S.B n) (v n)) := by ring
        _ ≤ t * Abd * (F.δ / 2) :=
            mul_le_mul_of_nonneg_left hMv_hi (mul_nonneg (le_of_lt ht_pos) (le_of_lt hAbd_pos))
    have hN_lt_δ : (N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum < F.δ := by
      have : t * Abd * (F.δ / 2) ≤ (1 / 2) * (F.δ / 2) :=
        mul_le_mul_of_nonneg_right ht_Abd (by linarith [F.δ_pos])
      linarith [F.δ_pos]
    have htr := gleasonNorm_list_prod_pow_mul_inv_le F.cConj_ge_one
      (le_of_lt F.cComm_pos) hδn hconjn hcommn hN_lt_δ
    have hlen : (L n).length = k + 1 := by simp [L]
    rw [hlen] at htr
    have hsq_le : ((N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum) ^ 2 ≤
        (t * Abd * (F.δ / 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hL_nn) hN_Ls 2
    have htr' : gleasonNorm (S.B n) (w n ^ N n * (z n)⁻¹) ≤ Ctrot * t ^ 2 := by
      have h1 : 0 ≤ F.cConj := le_trans zero_le_one F.cConj_ge_one
      have h2 : 0 ≤ F.cComm := le_of_lt F.cComm_pos
      have hfac_nn : 0 ≤ F.cConj ^ (k + 1) * F.cConj * F.cComm :=
        mul_nonneg (mul_nonneg (pow_nonneg h1 _) h1) h2
      calc gleasonNorm (S.B n) (w n ^ N n * (z n)⁻¹)
          ≤ F.cConj ^ (k + 1) * (N n : ℝ) ^ 2 * F.cConj * F.cComm *
              (((L n).map (gleasonNorm (S.B n))).sum) ^ 2 := htr
        _ = (F.cConj ^ (k + 1) * F.cConj * F.cComm) *
              ((N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum) ^ 2 := by ring
        _ ≤ (F.cConj ^ (k + 1) * F.cConj * F.cComm) * (t * Abd * (F.δ / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le hfac_nn
        _ = Ctrot * t ^ 2 := by dsimp only [Ctrot]; ring
    have hNw_le : (N n : ℝ) * gleasonNorm (S.B n) (w n) ≤ F.δ / 2 := by
      have h1 : (N n : ℝ) * gleasonNorm (S.B n) (w n) ≤
          (N n : ℝ) * ((L n).map (gleasonNorm (S.B n))).sum :=
        mul_le_mul_of_nonneg_left (gleasonNorm_list_prod_le (S.B n) (L n)) (Nat.cast_nonneg _)
      have h2 : t * Abd * (F.δ / 2) ≤ (1 / 2) * (F.δ / 2) :=
        mul_le_mul_of_nonneg_right ht_Abd (by linarith [F.δ_pos])
      linarith [F.δ_pos]
    have hpow_ge := gleasonNorm_pow_ge_of_escape_sum h1B hδn hNw_le
    have hNv_ge : (F.δ / 8) * t ≤ (N n : ℝ) * gleasonNorm (S.B n) (v n) := by
      have h1 : (t / 2) * ((Mv n : ℝ) * gleasonNorm (S.B n) (v n)) ≤
          (N n : ℝ) * gleasonNorm (S.B n) (v n) := by
        have := mul_le_mul_of_nonneg_right hN_lo (gleasonNorm_nonneg (S.B n) (v n))
        linarith
      have h2 : (t / 2) * (F.δ / 4) ≤ (t / 2) * ((Mv n : ℝ) * gleasonNorm (S.B n) (v n)) :=
        mul_le_mul_of_nonneg_left hMv_lo (by linarith)
      linarith
    have hlo : (F.δ * F.δ / 16) * t * gleasonNorm (S.B n) (w n) ≤
        gleasonNorm (S.B n) (w n ^ N n) * gleasonNorm (S.B n) (v n) := by
      have hwnn : 0 ≤ gleasonNorm (S.B n) (w n) := gleasonNorm_nonneg _ _
      have hvnn : 0 ≤ gleasonNorm (S.B n) (v n) := gleasonNorm_nonneg _ _
      calc (F.δ * F.δ / 16) * t * gleasonNorm (S.B n) (w n)
          = (F.δ / 2) * ((F.δ / 8) * t) * gleasonNorm (S.B n) (w n) := by ring
        _ ≤ (F.δ / 2) * ((N n : ℝ) * gleasonNorm (S.B n) (v n)) *
              gleasonNorm (S.B n) (w n) := by
            have := mul_le_mul_of_nonneg_left hNv_ge (by linarith [F.δ_pos] : 0 ≤ F.δ / 2)
            exact mul_le_mul_of_nonneg_right this hwnn
        _ = ((F.δ / 2) * (N n : ℝ) * gleasonNorm (S.B n) (w n)) *
              gleasonNorm (S.B n) (v n) := by ring
        _ ≤ gleasonNorm (S.B n) (w n ^ N n) * gleasonNorm (S.B n) (v n) :=
            mul_le_mul_of_nonneg_right hpow_ge hvnn
    exact ⟨htr', hlo⟩
  have hgv_ex : ∃ gv : M.liftSubgroup,
      UltraGroup.mk (fun n ↦ (v n ^ p) ^ N n) = gv.val.val ∧
      M.projL gv = LieSpace.exp ((t * (p : ℝ)) • Y) := by
    have hratio : Tendsto (fun n ↦ (((p * N n : ℕ) : ℤ) : ℝ) / (Mv n : ℝ))
        (ultraFilter : Filter ℕ) (𝓝 (t * (p : ℝ))) := by
      have hmul := (tendsto_const_nhds (x := (p : ℝ))).mul hN_ratio
      rw [mul_comm (p : ℝ) t] at hmul
      exact hmul.congr fun n ↦ by push_cast; ring
    obtain ⟨gv, hgv_eq, hgv_proj⟩ :=
      F.projL_zpow_of_tendsto_ratio hv_pos hMv_top (hv_Y (t * (p : ℝ))) hratio
    refine ⟨gv, ?_, hgv_proj⟩
    rw [← hgv_eq]
    refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [zpow_natCast, pow_mul]
  obtain ⟨gv, hgv_eq, hgv_proj⟩ := hgv_ex
  have hgu_ex : ∀ i : Fin k, ∃ gu : M.liftSubgroup,
      UltraGroup.mk (fun n ↦ (u i n ^ (-q i n)) ^ N n) = gu.val.val ∧
      M.projL gu = LieSpace.exp ((-(t * ((p : ℝ) * c i + ρ i))) • X i) := fun i ↦ by
    have hratio : Tendsto (fun n ↦ ((-q i n * (N n : ℤ) : ℤ) : ℝ) / (Mu i n : ℝ))
        (ultraFilter : Filter ℕ) (𝓝 (-(t * ((p : ℝ) * c i + ρ i)))) := by
      have hsum := ((tendsto_const_nhds (x := (p : ℝ) * c i)).add (hρ_lim i)).mul hN_ratio
      have hneg := hsum.neg
      have htarget : -(((p : ℝ) * c i + ρ i) * t) = -(t * ((p : ℝ) * c i + ρ i)) := by ring
      rw [htarget] at hneg
      refine hneg.congr' ?_
      refine (hMv_pos.and (hMu_pos i)).mono fun n ⟨hMvp, hMup⟩ ↦ ?_
      dsimp only [Mu, Mv, N] at hMvp hMup ⊢
      set a : ℝ := (⌊F.δ / 2 / gleasonNorm (S.B n) (v n)⌋₊ : ℝ)
      set b : ℝ := (⌊F.δ / 2 / gleasonNorm (S.B n) (u i n)⌋₊ : ℝ)
      push_cast
      field_simp [ne_of_gt hMvp, ne_of_gt hMup]
      ring
    obtain ⟨gu, hgu_eq, hgu_proj⟩ :=
      F.projL_zpow_of_tendsto_ratio (hu_pos i) (hMu_top i)
        (hu_X i (-(t * ((p : ℝ) * c i + ρ i)))) hratio
    refine ⟨gu, ?_, hgu_proj⟩
    rw [← hgu_eq]
    refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [← zpow_natCast, ← zpow_mul]
  let gu : Fin k → M.liftSubgroup := fun i ↦ (hgu_ex i).choose
  have hgu_eq : ∀ i, UltraGroup.mk (fun n ↦ (u i n ^ (-q i n)) ^ N n) = (gu i).val.val := fun i ↦
    (hgu_ex i).choose_spec.1
  have hgu_proj : ∀ i,
      M.projL (gu i) = LieSpace.exp ((-(t * ((p : ℝ) * c i + ρ i))) • X i) := fun i ↦
    (hgu_ex i).choose_spec.2
  let gz : M.liftSubgroup := gv * (List.ofFn gu).prod
  have hgz_eq : UltraGroup.mk z = gz.val.val := by
    have htail := ultraGroup_list_ofFn_prod gu (fun i n ↦ (u i n ^ (-q i n)) ^ N n) hgu_eq
    have hgz_val : gz.val.val = gv.val.val * ((List.ofFn gu).prod : M.liftSubgroup).val.val := rfl
    rw [hgz_val, ← hgv_eq, ← htail]
    refine Quotient.sound (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [z, L]
    rw [List.map_cons, List.prod_cons, List.map_ofFn]
    rfl
  let xs : List (LieSpace M.D) :=
    ((t * (p : ℝ)) • Y) ::
      List.ofFn (fun i : Fin k ↦ (-(t * ((p : ℝ) * c i + ρ i))) • X i)
  have hgz_proj : M.projL gz = (xs.map LieSpace.exp).prod := by
    dsimp only [gz, xs]
    rw [map_mul, map_list_ofFn_prod, hgv_proj, List.map_cons, List.prod_cons, List.map_ofFn]
    exact congrArg (_ * ·) (congrArg List.prod (congrArg List.ofFn (funext hgu_proj)))
  have hxs_norm : (xs.map (‖·‖)).sum ≤ t * BX := by
    dsimp only [xs, BX]
    rw [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply]
    have h1 : ‖(t * (p : ℝ)) • Y‖ = t * ((p : ℝ) * ‖Y‖) := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (Nat.cast_nonneg p))]
      ring
    have h2 : (∑ i : Fin k, ‖(-(t * ((p : ℝ) * c i + ρ i))) • X i‖) ≤
        t * ∑ i : Fin k, ((p : ℝ) * |c i| + 2 * Cord) * ‖X i‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos ht_pos]
      have habs : |(p : ℝ) * c i + ρ i| ≤ (p : ℝ) * |c i| + 2 * Cord := by
        have htri := abs_add_le ((p : ℝ) * c i) (ρ i)
        rw [abs_mul, abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p)] at htri
        have hρ2 : |ρ i| ≤ 2 * Cord := (hρ_abs i).trans (by
          have : 2 * Cord / (Q : ℝ) = (2 * Cord) * ((1 : ℝ) / (Q : ℝ)) := by ring
          rw [this]
          exact (mul_le_mul_of_nonneg_left hQ1 (by linarith)).trans (by linarith))
        linarith
      have hmul := mul_le_mul_of_nonneg_right habs (norm_nonneg (X i))
      have hmul' := mul_le_mul_of_nonneg_left hmul (le_of_lt ht_pos)
      linarith
    linarith
  obtain ⟨Z, hZ_exp, hZ_err⟩ := hbch_list xs (lt_of_le_of_lt hxs_norm ht_BX)
  have hxs_sum : xs.sum = ∑ i : Fin k, (-(t * ρ i)) • X i := by
    dsimp only [xs]
    rw [List.sum_cons, List.sum_ofFn, hdep, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  have hZ_norm_le : ‖Z‖ ≤ t * (2 * Cord * SX / (Q : ℝ)) + CB * BX ^ 2 * t ^ 2 := by
    have htri : ‖Z‖ ≤ ‖Z - xs.sum‖ + ‖xs.sum‖ := by
      simpa [sub_add_cancel] using norm_add_le (Z - xs.sum) xs.sum
    have hsum_le : ‖xs.sum‖ ≤ t * (2 * Cord * SX / (Q : ℝ)) := by
      rw [hxs_sum]
      have hcoeff_nn : 0 ≤ t * (2 * Cord / (Q : ℝ)) :=
        mul_nonneg (le_of_lt ht_pos) (div_nonneg (by linarith) (le_of_lt hQposR))
      calc ‖∑ i : Fin k, (-(t * ρ i)) • X i‖
          ≤ ∑ i : Fin k, ‖(-(t * ρ i)) • X i‖ := norm_sum_le _ _
        _ = ∑ i : Fin k, t * |ρ i| * ‖X i‖ := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos ht_pos]
        _ ≤ ∑ i : Fin k, t * (2 * Cord / (Q : ℝ)) * ‖X i‖ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hρ_abs i) (le_of_lt ht_pos)) (norm_nonneg _)
        _ = t * (2 * Cord / (Q : ℝ)) * ∑ i : Fin k, ‖X i‖ := by rw [← Finset.mul_sum]
        _ ≤ t * (2 * Cord / (Q : ℝ)) * SX :=
            mul_le_mul_of_nonneg_left (by change ∑ i : Fin k, ‖X i‖ ≤ _; linarith) hcoeff_nn
        _ = t * (2 * Cord * SX / (Q : ℝ)) := by ring
    have hsq : CB * ((xs.map (‖·‖)).sum) ^ 2 ≤ CB * BX ^ 2 * t ^ 2 := by
      have hnn : 0 ≤ (xs.map (‖·‖)).sum := List.sum_nonneg fun r hr ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr; exact norm_nonneg y
      have h1 : ((xs.map (‖·‖)).sum) ^ 2 ≤ (t * BX) ^ 2 := pow_le_pow_left₀ hnn hxs_norm 2
      have h2 := mul_le_mul_of_nonneg_left h1 hCB_nn
      linarith
    linarith
  let Rt : ℝ := t * (2 * Cord * SX / (Q : ℝ)) + (CB * BX ^ 2 + 1) * t ^ 2
  have hRt_pos : 0 < Rt := by
    have h1 : 0 ≤ t * (2 * Cord * SX / (Q : ℝ)) :=
      mul_nonneg (le_of_lt ht_pos) (div_nonneg (mul_nonneg (by linarith) (le_of_lt hSX_pos))
        (le_of_lt hQposR))
    have h2 : 0 < (CB * BX ^ 2 + 1) * t ^ 2 :=
      mul_pos (by nlinarith [sq_nonneg BX]) (sq_pos_of_pos ht_pos)
    linarith
  have hZ_lt_Rt : ‖Z‖ < Rt := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    change ‖Z‖ < t * (2 * Cord * SX / (Q : ℝ)) + (CB * BX ^ 2 + 1) * t ^ 2
    linarith
  have hz_norm : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (z n) ≤ Rt / rIn :=
    hgle_exp gz z hgz_eq Z (hgz_proj.trans hZ_exp) Rt hRt_pos hZ_lt_Rt
  refine (hv_pos.and (htrot_and_lo.and hz_norm)).mono fun n ⟨hvp, ⟨htr, hlo⟩, hzn⟩ ↦ ?_
  have hw_pow_le : gleasonNorm (S.B n) (w n ^ N n) ≤
      ((2 * Cord * SX / (Q : ℝ)) / rIn + Cquad * t) * t := by
    have hmul : w n ^ N n = (w n ^ N n * (z n)⁻¹) * z n := (inv_mul_cancel_right _ _).symm
    have htri : gleasonNorm (S.B n) (w n ^ N n) ≤
        gleasonNorm (S.B n) (w n ^ N n * (z n)⁻¹) + gleasonNorm (S.B n) (z n) := by
      conv_lhs => rw [hmul]
      exact gleasonNorm_mul_le (S.B n) _ _
    have heq : Ctrot * t ^ 2 + Rt / rIn =
        ((2 * Cord * SX / (Q : ℝ)) / rIn + Cquad * t) * t := by
      change Ctrot * t ^ 2 +
          (t * (2 * Cord * SX / (Q : ℝ)) + (CB * BX ^ 2 + 1) * t ^ 2) / rIn =
        ((2 * Cord * SX / (Q : ℝ)) / rIn + (Ctrot + (CB * BX ^ 2 + 1) / rIn) * t) * t
      field_simp [ne_of_gt hrIn_pos]
      ring
    linarith
  have hw_pow_lt : gleasonNorm (S.B n) (w n ^ N n) < ((F.δ * F.δ / 64) * ε) * t :=
    lt_of_le_of_lt hw_pow_le (mul_lt_mul_of_pos_right ht_quad ht_pos)
  have hfinal : (F.δ * F.δ / 16) * t * gleasonNorm (S.B n) (w n) <
      (F.δ * F.δ / 16) * t * (ε * gleasonNorm (S.B n) (v n)) := by
    have h1 := mul_lt_mul_of_pos_right hw_pow_lt hvp
    have h2 : ((F.δ * F.δ / 64) * ε) * t * gleasonNorm (S.B n) (v n) <
        (F.δ * F.δ / 16) * t * (ε * gleasonNorm (S.B n) (v n)) := by
      have hpos_fac : 0 < F.δ * F.δ * ε * t * gleasonNorm (S.B n) (v n) :=
        mul_pos (mul_pos (mul_pos (mul_pos F.δ_pos F.δ_pos) hε) ht_pos) hvp
      linarith
    linarith
  have hfac_pos : 0 < (F.δ * F.δ / 16) * t :=
    mul_pos (div_pos (mul_pos F.δ_pos F.δ_pos) (by norm_num)) ht_pos
  exact lt_of_mul_lt_mul_left hfinal (le_of_lt hfac_pos)

/-- **Dirichlet–Trotter–BCH Linear Dependence Lemma**: given `k` infinitesimal sequences `u i`
dominated in Gleason norm by an infinitesimal sequence `v`, if the rescaled Lie direction `Y` of
`v` lies in the linear span of the rescaled Lie directions `X i` of `u i`, then for every `ε > 0`
there exist a constant positive integer `p ≥ 1` and integer sequences `q i` (with bounded relative
size) such that `v n ^ p * ∏_i u i n ^ (-q i n)` has Gleason norm
`< ε * gleasonNorm (S.B n) (v n)` almost everywhere along `ultraFilter`. -/
theorem FiniteGleasonFrame.exists_small_word_of_linearDep (F : FiniteGleasonFrame S) {k : ℕ}
    {u : Fin k → ∀ n, seq.G n} {v : ∀ n, seq.G n}
    {X : Fin k → LieSpace M.D} {Y : LieSpace M.D} {c : Fin k → ℝ}
    {Cord : ℝ} (hCord : 0 < Cord)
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
    (hord : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (u i n) ≤ Cord * gleasonNorm (S.B n) (v n))
    (hdep : Y = ∑ i : Fin k, c i • X i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (q : Fin k → ℕ → ℤ), 1 ≤ p ∧
      (∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ),
        |(q i n : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
          (2 * (p : ℝ) * |c i| + Cord) * gleasonNorm (S.B n) (v n)) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ),
        gleasonNorm (S.B n) (v n ^ p * (List.ofFn fun i ↦ u i n ^ (-q i n)).prod) <
          ε * gleasonNorm (S.B n) (v n)) := by
  let Mu : Fin k → ℕ → ℕ := fun i n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (u i n)⌋₊
  let Mv : ℕ → ℕ := fun n ↦ ⌊(F.δ / 2) / gleasonNorm (S.B n) (v n)⌋₊
  have hMu_top : ∀ i, Tendsto (fun n ↦ (Mu i n : ℝ)) (ultraFilter : Filter ℕ) atTop :=
    fun i ↦ by
      obtain ⟨_, _, htop, _⟩ :=
        F.exists_oneParam_of_gleasonNorm_tendsto_zero (hu_pos i) (hu_lim i)
      exact htop
  have hMv_top : Tendsto (fun n ↦ (Mv n : ℝ)) (ultraFilter : Filter ℕ) atTop := by
    obtain ⟨_, _, htop, _⟩ := F.exists_oneParam_of_gleasonNorm_tendsto_zero hv_pos hv_lim
    exact htop
  have hMu_prod := fun i ↦ rescale_prod_bounds F (hu_pos i) (hu_lim i)
  have hMv_prod := rescale_prod_bounds F hv_pos hv_lim
  obtain ⟨rIn, hrIn_pos, hgle_exp⟩ := S.exists_gleasonNorm_le_of_projL_eq_exp
  obtain ⟨rB, hrB_pos, hbch_list⟩ := LieSpace.exists_exp_list_prod_close M.D
  let SX : ℝ := (∑ i : Fin k, ‖X i‖) + 1
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt ((2 * Cord * SX / rIn) / ((F.δ * F.δ / 64) * ε))
  let Q : ℕ := Q₀ + 1
  have hQpos : 0 < Q := Nat.succ_pos Q₀
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hQ1 : (1 : ℝ) / (Q : ℝ) ≤ 1 := by
    rw [div_le_one hQposR]; exact_mod_cast Nat.succ_le_of_lt hQpos
  have hQ_small : (2 * Cord * SX / (Q : ℝ)) / rIn < (F.δ * F.δ / 64) * ε := by
    have hQgt : (2 * Cord * SX / rIn) / ((F.δ * F.δ / 64) * ε) < (Q : ℝ) :=
      lt_of_lt_of_le hQ₀ (by exact_mod_cast Nat.le_succ Q₀)
    have hden_pos : 0 < (F.δ * F.δ / 64) * ε :=
      mul_pos (div_pos (mul_pos F.δ_pos F.δ_pos) (by norm_num)) hε
    have h1 := (div_lt_iff₀ hden_pos).mp hQgt
    rw [div_lt_iff₀ hrIn_pos, div_lt_iff₀ hQposR]
    have h2 : 2 * Cord * SX < ((F.δ * F.δ / 64) * ε) * (Q : ℝ) * rIn := by
      have hmul := mul_lt_mul_of_pos_right h1 hrIn_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hrIn_pos)] at hmul
      linarith
    linarith
  let θ : ℕ → Fin k → ℝ := fun n i ↦ c i * ((Mu i n : ℝ) / (Mv n : ℝ))
  have hdir : ∀ n, ∃ (p : ℕ) (q : Fin k → ℤ), 1 ≤ p ∧ p ≤ Q ^ k ∧
      ∀ i : Fin k, |(p : ℝ) * θ n i - (q i : ℝ)| ≤ (1 : ℝ) / (Q : ℝ) :=
    fun n ↦ exists_dirichlet_approx (θ n) hQpos
  let pn : ℕ → ℕ := fun n ↦ (hdir n).choose
  let q : Fin k → ℕ → ℤ := fun i n ↦ (hdir n).choose_spec.choose i
  have hpn_mem : ∀ n, pn n ∈ Finset.Icc 1 (Q ^ k) := fun n ↦ Finset.mem_Icc.mpr
    ⟨(hdir n).choose_spec.choose_spec.1, (hdir n).choose_spec.choose_spec.2.1⟩
  obtain ⟨p, hpIcc, hp_ev⟩ := exists_mem_finset_eventually_eq (Finset.Icc 1 (Q ^ k)) pn
    (Filter.Eventually.of_forall hpn_mem)
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hpIcc).1
  have hq_err : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin k, |(p : ℝ) * θ n i - (q i n : ℝ)| ≤ (1 : ℝ) / (Q : ℝ) :=
    hp_ev.mono fun n hpn i ↦ by rw [← hpn]; exact (hdir n).choose_spec.choose_spec.2.2 i
  have hMv_pos : ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mv n : ℝ) :=
    (tendsto_atTop.mp hMv_top 1).mono fun _ h ↦ by linarith
  have hMu_pos : ∀ i, ∀ᶠ n in (ultraFilter : Filter ℕ), (0 : ℝ) < (Mu i n : ℝ) :=
    fun i ↦ (tendsto_atTop.mp (hMu_top i) 1).mono fun _ h ↦ by linarith
  have hq_size : ∀ i : Fin k, ∀ᶠ n in (ultraFilter : Filter ℕ),
      |(q i n : ℝ)| * gleasonNorm (S.B n) (u i n) ≤
        (2 * (p : ℝ) * |c i| + Cord) * gleasonNorm (S.B n) (v n) := fun i ↦ by
    refine (hq_err.and ((hMu_prod i).and (hMv_prod.and ((hord i).and hMv_pos)))).mono
      fun n ⟨herr, ⟨_, hMu_hi⟩, ⟨hMv_lo, _⟩, hordi, hMvp⟩ ↦ ?_
    have h1 : |(q i n : ℝ)| ≤ (p : ℝ) * |θ n i| + (1 : ℝ) / (Q : ℝ) := by
      have htri := abs_sub_abs_le_abs_sub ((q i n : ℝ)) ((p : ℝ) * θ n i)
      rw [abs_sub_comm, abs_mul, abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p)] at htri
      linarith [herr i]
    have hθ_mul : |θ n i| * gleasonNorm (S.B n) (u i n) ≤
        2 * |c i| * gleasonNorm (S.B n) (v n) := by
      dsimp only [θ]
      rw [abs_mul, abs_div, abs_of_nonneg (a := (Mu i n : ℝ)) (Nat.cast_nonneg _),
        abs_of_pos hMvp]
      have hnum : (Mu i n : ℝ) * gleasonNorm (S.B n) (u i n) ≤
          2 * ((Mv n : ℝ) * gleasonNorm (S.B n) (v n)) := by linarith
      have hdiv : ((Mu i n : ℝ) / (Mv n : ℝ)) * gleasonNorm (S.B n) (u i n) ≤
          2 * gleasonNorm (S.B n) (v n) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hMvp]; linarith
      have := mul_le_mul_of_nonneg_left hdiv (abs_nonneg (c i))
      linarith
    have hgn_nn : 0 ≤ gleasonNorm (S.B n) (u i n) := gleasonNorm_nonneg _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hgn_nn
    have h3 : (1 : ℝ) / (Q : ℝ) * gleasonNorm (S.B n) (u i n) ≤
        Cord * gleasonNorm (S.B n) (v n) :=
      (mul_le_mul_of_nonneg_right hQ1 hgn_nn).trans (by linarith)
    have h4 : (p : ℝ) * (|θ n i| * gleasonNorm (S.B n) (u i n)) ≤
        (p : ℝ) * (2 * |c i| * gleasonNorm (S.B n) (v n)) :=
      mul_le_mul_of_nonneg_left hθ_mul (Nat.cast_nonneg p)
    linarith
  let rseq : Fin k → ℕ → ℝ := fun i n ↦
    ((q i n : ℝ) - (p : ℝ) * θ n i) * ((Mv n : ℝ) / (Mu i n : ℝ))
  have hr_lim_ex : ∀ i : Fin k,
      ∃ ρ ∈ Set.Icc (-(2 * Cord / (Q : ℝ))) (2 * Cord / (Q : ℝ)),
        Tendsto (rseq i) (ultraFilter : Filter ℕ) (𝓝 ρ) := fun i ↦ by
    refine exists_tendsto_ultraFilter_of_isCompact isCompact_Icc ?_
    refine (hq_err.and ((hMu_prod i).and (hMv_prod.and
        ((hord i).and (hv_pos.and (hMu_pos i)))))).mono
      fun n ⟨herr, ⟨hMu_lo, _⟩, ⟨_, hMv_hi⟩, hordi, hvp, hMup⟩ ↦ ?_
    have hratio : (Mv n : ℝ) / (Mu i n : ℝ) ≤ 2 * Cord := by
      rw [div_le_iff₀ hMup]
      have hmul : (Mv n : ℝ) * gleasonNorm (S.B n) (v n) ≤
          2 * Cord * (Mu i n : ℝ) * gleasonNorm (S.B n) (v n) := by
        have h1 : 2 * (Mu i n : ℝ) * gleasonNorm (S.B n) (u i n) ≤
            2 * (Mu i n : ℝ) * (Cord * gleasonNorm (S.B n) (v n)) :=
          mul_le_mul_of_nonneg_left hordi (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        linarith
      exact le_of_mul_le_mul_right hmul hvp
    have habs_r : |rseq i n| ≤ 2 * Cord / (Q : ℝ) := by
      dsimp only [rseq]
      rw [abs_mul, abs_sub_comm, abs_div,
        abs_of_nonneg (a := (Mv n : ℝ)) (Nat.cast_nonneg _), abs_of_pos hMup]
      calc |(p : ℝ) * θ n i - (q i n : ℝ)| * ((Mv n : ℝ) / (Mu i n : ℝ))
          ≤ ((1 : ℝ) / (Q : ℝ)) * (2 * Cord) :=
            mul_le_mul (herr i) hratio (div_nonneg (Nat.cast_nonneg _) (le_of_lt hMup))
              (div_nonneg zero_le_one (le_of_lt hQposR))
        _ = 2 * Cord / (Q : ℝ) := by ring
    exact abs_le.mp habs_r
  let ρ : Fin k → ℝ := fun i ↦ (hr_lim_ex i).choose
  have hρ_abs : ∀ i : Fin k, |ρ i| ≤ 2 * Cord / (Q : ℝ) := fun i ↦
    abs_le.mpr (hr_lim_ex i).choose_spec.1
  have hρ_lim : ∀ i : Fin k, Tendsto (rseq i) (ultraFilter : Filter ℕ) (𝓝 (ρ i)) :=
    fun i ↦ (hr_lim_ex i).choose_spec.2
  refine ⟨p, q, hp1, hq_size, ?_⟩
  exact F.small_word_trotter_bch hCord hε hrIn_pos hrB_pos hQpos hp1
    hu_pos hu_X hv_pos hv_Y hMu_top hMv_top hMv_prod hdep hgle_exp hbch_list
    hq_size hρ_abs hρ_lim hQ_small

end LinearDep

end Group

