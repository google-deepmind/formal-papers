module

public import PaperLib.Probability.SpinGlassConformalKPZ.TriangularDoubling

/-!
# Hexagonal Annulus Blocking and Uniform Polynomial One-Arm Decay

This module constructs six-strip hexagonal annulus blocking circuits via `hexRect_duality` and
derives uniform polynomial one-arm decay in Euclidean balls on the critical triangular lattice.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace ProbabilityTheory

/-! ### Section 2: Six-Strip Hexagonal Annulus Blocking via `hexRect_duality` -/

section HexAnnulusBlocking

/-- Hexagonal (Eisenstein $\ell^\infty$) norm on $\mathbb{Z} \times \mathbb{Z}$. -/
def hexNorm (p : ℤ × ℤ) : ℕ :=
  max (max p.1.natAbs p.2.natAbs) (p.1 - p.2).natAbs

theorem hexNorm_le_iff {p : ℤ × ℤ} {n : ℕ} :
    hexNorm p ≤ n ↔ -(n : ℤ) ≤ p.1 ∧ p.1 ≤ n ∧ -(n : ℤ) ≤ p.2 ∧ p.2 ≤ n ∧
      -(n : ℤ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ n := by
  simp only [hexNorm, max_le_iff]; omega

theorem hexNorm_zero : hexNorm (0, 0) = 0 := by
  simp [hexNorm]

theorem hexNorm_neg (p : ℤ × ℤ) : hexNorm (-p) = hexNorm p := by
  simp only [hexNorm, Prod.fst_neg, Prod.snd_neg]; omega

theorem hexNorm_add_le (p q : ℤ × ℤ) : hexNorm (p + q) ≤ hexNorm p + hexNorm q := by
  rw [hexNorm_le_iff]
  have hp := (hexNorm_le_iff (p := p) (n := hexNorm p)).mp le_rfl
  have hq := (hexNorm_le_iff (p := q) (n := hexNorm q)).mp le_rfl
  simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]
  omega

theorem hexNorm_triangularRot60 (p : ℤ × ℤ) : hexNorm (triangularRot60 p) = hexNorm p := by
  simp only [hexNorm, triangularRot60_def]; omega

theorem hexNorm_triangularRot60_iterate (k : ℕ) (p : ℤ × ℤ) :
    hexNorm (triangularRot60^[k] p) = hexNorm p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', hexNorm_triangularRot60, ih]

theorem snd_triangularRot60_iterate_le (k : ℕ) (p : ℤ × ℤ) :
    (triangularRot60^[k] p).2 ≤ (hexNorm p : ℤ) := by
  have h := (hexNorm_le_iff (n := hexNorm p)).mp (hexNorm_triangularRot60_iterate k p).le
  omega

theorem exists_fin6_snd_triangularRot60_eq (p : ℤ × ℤ) :
    ∃ k : Fin 6, (triangularRot60^[k.val] p).2 = (hexNorm p : ℤ) := by
  rcases p with ⟨a, b⟩
  by_cases h0 : b = (hexNorm (a, b) : ℤ)
  · exact ⟨0, h0⟩
  by_cases h1 : a = (hexNorm (a, b) : ℤ)
  · refine ⟨1, ?_⟩
    change (triangularRot60^[1] (a, b)).2 = (hexNorm (a, b) : ℤ)
    simpa only [Function.iterate_one, triangularRot60_def] using h1
  by_cases h2 : a - b = (hexNorm (a, b) : ℤ)
  · refine ⟨2, ?_⟩
    change (triangularRot60^[2] (a, b)).2 = (hexNorm (a, b) : ℤ)
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
      triangularRot60_def] using h2
  by_cases h3 : -b = (hexNorm (a, b) : ℤ)
  · refine ⟨3, ?_⟩
    change (triangularRot60^[3] (a, b)).2 = (hexNorm (a, b) : ℤ)
    have : (triangularRot60^[3] (a, b)).2 = -b := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, triangularRot60_def]
      omega
    rw [this, h3]
  by_cases h4 : -a = (hexNorm (a, b) : ℤ)
  · refine ⟨4, ?_⟩
    change (triangularRot60^[4] (a, b)).2 = (hexNorm (a, b) : ℤ)
    have : (triangularRot60^[4] (a, b)).2 = -a := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, triangularRot60_def]
      omega
    rw [this, h4]
  · refine ⟨5, ?_⟩
    change (triangularRot60^[5] (a, b)).2 = (hexNorm (a, b) : ℤ)
    have h5 : (triangularRot60^[5] (a, b)).2 = b - a := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, triangularRot60_def]
      omega
    rw [h5]
    simp only [hexNorm] at h0 h1 h2 h3 h4 ⊢
    omega

/-- Exact quadratic form for `‖triangularEmbed p - triangularEmbed q‖ ^ 2`. -/
theorem norm_sq_triangularEmbed_sub (p q : ℤ × ℤ) :
    ‖triangularEmbed p - triangularEmbed q‖ ^ 2 =
      ((p.1 - q.1 : ℤ) : ℝ) ^ 2 - ((p.1 - q.1 : ℤ) : ℝ) * ((p.2 - q.2 : ℤ) : ℝ) +
        ((p.2 - q.2 : ℤ) : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, triangularEmbed_def, Int.cast_sub]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Bi-Lipschitz equivalence between Euclidean distance on `triangularEmbed` and `hexNorm`. -/
theorem hexNorm_bilipschitz (p q : ℤ × ℤ) :
    (1 / 2 : ℝ) * (hexNorm (p - q) : ℝ) ≤ ‖triangularEmbed p - triangularEmbed q‖ ∧
      ‖triangularEmbed p - triangularEmbed q‖ ≤ (hexNorm (p - q) : ℝ) := by
  let a : ℝ := ((p.1 - q.1 : ℤ) : ℝ)
  let b : ℝ := ((p.2 - q.2 : ℤ) : ℝ)
  let H : ℝ := (hexNorm (p - q) : ℝ)
  have hsq : ‖triangularEmbed p - triangularEmbed q‖ ^ 2 = a ^ 2 - a * b + b ^ 2 :=
    norm_sq_triangularEmbed_sub p q
  have hle_int := (hexNorm_le_iff (p := p - q) (n := hexNorm (p - q))).mp le_rfl
  simp only [Prod.fst_sub, Prod.snd_sub] at hle_int
  have hle_a : -H ≤ a ∧ a ≤ H := by
    dsimp only [H, a]; exact ⟨by exact_mod_cast hle_int.1, by exact_mod_cast hle_int.2.1⟩
  have hle_b : -H ≤ b ∧ b ≤ H := by
    dsimp only [H, b]; exact ⟨by exact_mod_cast hle_int.2.2.1, by exact_mod_cast hle_int.2.2.2.1⟩
  have hle_ab : -H ≤ a - b ∧ a - b ≤ H := by
    dsimp only [H, a, b]
    exact ⟨by exact_mod_cast hle_int.2.2.2.2.1, by exact_mod_cast hle_int.2.2.2.2.2⟩
  have hH_nn : 0 ≤ H := Nat.cast_nonneg _
  have hnorm_nn : 0 ≤ ‖triangularEmbed p - triangularEmbed q‖ := norm_nonneg _
  constructor
  · have hlower_sq : ((1 / 2 : ℝ) * H) ^ 2 ≤ a ^ 2 - a * b + b ^ 2 := by
      have ha_sq : a ^ 2 ≤ 4 * (a ^ 2 - a * b + b ^ 2) := by nlinarith [sq_nonneg (a - 2 * b)]
      have hb_sq : b ^ 2 ≤ 4 * (a ^ 2 - a * b + b ^ 2) := by nlinarith [sq_nonneg (2 * a - b)]
      have hab_sq : (a - b) ^ 2 ≤ 4 * (a ^ 2 - a * b + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
      have hH_cases : H = a ∨ H = -a ∨ H = b ∨ H = -b ∨ H = a - b ∨ H = b - a := by
        have hint : (hexNorm (p - q) : ℤ) = (p.1 - q.1) ∨ (hexNorm (p - q) : ℤ) = -(p.1 - q.1) ∨
            (hexNorm (p - q) : ℤ) = (p.2 - q.2) ∨ (hexNorm (p - q) : ℤ) = -(p.2 - q.2) ∨
            (hexNorm (p - q) : ℤ) = (p.1 - q.1) - (p.2 - q.2) ∨
            (hexNorm (p - q) : ℤ) = (p.2 - q.2) - (p.1 - q.1) := by
          simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]; omega
        dsimp only [H, a, b]
        rcases hint with h | h | h | h | h | h
        · left; exact_mod_cast h
        · right; left; exact_mod_cast h
        · right; right; left; exact_mod_cast h
        · right; right; right; left; exact_mod_cast h
        · right; right; right; right; left; exact_mod_cast h
        · right; right; right; right; right; exact_mod_cast h
      rcases hH_cases with h | h | h | h | h | h <;> nlinarith
    nlinarith
  · have hupper_sq : a ^ 2 - a * b + b ^ 2 ≤ H ^ 2 := by
      by_cases hab : a * b ≤ 0
      · nlinarith [sq_nonneg (H - (a - b)), sq_nonneg (H + (a - b))]
      · push Not at hab
        by_cases hcmp : a ^ 2 ≤ b ^ 2
        · have hab_ge : a ^ 2 ≤ a * b := by
            have h1 : (a * b) ^ 2 ≥ (a ^ 2) ^ 2 := by nlinarith
            nlinarith
          nlinarith [sq_nonneg (H - b), sq_nonneg (H + b)]
        · have hab_ge : b ^ 2 ≤ a * b := by
            have h1 : (a * b) ^ 2 ≥ (b ^ 2) ^ 2 := by nlinarith
            nlinarith
          nlinarith [sq_nonneg (H - a), sq_nonneg (H + a)]
    nlinarith

/-- Adjacent vertices in `triangularLatticeGraph` have `hexNorm` difference `1`. -/
theorem hexNorm_sub_eq_one_of_adj {p q : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj p q) :
    hexNorm (q - p) = 1 := by
  have hd : ‖triangularEmbed q - triangularEmbed p‖ = 1 := by
    rw [norm_sub_rev, ← Complex.dist_eq]
    exact (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one p q).mp hadj
  have hsq := norm_sq_triangularEmbed_sub q p
  rw [hd, one_pow] at hsq
  have hint : (q.1 - p.1) ^ 2 - (q.1 - p.1) * (q.2 - p.2) + (q.2 - p.2) ^ 2 = 1 := by
    exact_mod_cast hsq.symm
  have h2 : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 + ((q.1 - p.1) - (q.2 - p.2)) ^ 2 = 2 := by
    linarith
  have ha : -1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ 1 := abs_le.mp <| by
    nlinarith [sq_nonneg (q.2 - p.2), sq_nonneg ((q.1 - p.1) - (q.2 - p.2)), sq_abs (q.1 - p.1)]
  have hb : -1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ 1 := abs_le.mp <| by
    nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg ((q.1 - p.1) - (q.2 - p.2)), sq_abs (q.2 - p.2)]
  have hab : -1 ≤ (q.1 - p.1) - (q.2 - p.2) ∧ (q.1 - p.1) - (q.2 - p.2) ≤ 1 := abs_le.mp <| by
    nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2), sq_abs ((q.1 - p.1) - (q.2 - p.2))]
  have hne : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
    by_contra h0; push Not at h0; rw [h0.1, h0.2] at hint; norm_num at hint
  simp only [hexNorm, Prod.fst_sub, Prod.snd_sub]
  omega

/-- Adjacent vertices differ by at most `1` in `hexNorm` from any center `c`. -/
theorem hexNorm_sub_le_succ_of_adj (c : ℤ × ℤ) {p q : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj p q) :
    hexNorm (q - c) ≤ hexNorm (p - c) + 1 := by
  have h := hexNorm_add_le (p - c) (q - p)
  rw [show (p - c) + (q - p) = q - c by ext <;> dsimp <;> omega,
    hexNorm_sub_eq_one_of_adj hadj] at h
  exact h

/-- Translation graph automorphism of `SimpleGraph.triangularLatticeGraph`. -/
def triangularTransIso (t : ℤ × ℤ) :
    SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph where
  toFun p := p + t
  invFun p := p - t
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega
  map_rel_iff' := by
    intro p q
    simp only [Equiv.coe_fn_mk, triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one,
      triangularEmbed_add, Complex.dist_eq, add_sub_add_right_eq_sub]

/-- `k`-fold composition of `triangularRot60Iso`. -/
def rot60IsoPow : ℕ →
    (SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph)
  | 0 => RelIso.refl _
  | k + 1 => (rot60IsoPow k).trans triangularRot60Iso

theorem rot60IsoPow_apply (k : ℕ) (p : ℤ × ℤ) :
    rot60IsoPow k p = triangularRot60^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change triangularRot60Iso (rot60IsoPow k p) = _
    rw [triangularRot60Iso_apply, ih, Function.iterate_succ_apply']

/-- Graph isomorphism mapping the `k`-th oriented strip around `c` at scale `m` onto
`hexRect (8 * m) m`. -/
def stripIso (c : ℤ × ℤ) (m : ℕ) (k : Fin 6) :
    SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph :=
  ((triangularTransIso (-c)).trans (rot60IsoPow k.val)).trans
    (triangularTransIso (3 * (m : ℤ), -2 * (m : ℤ)))

theorem stripIso_apply (c : ℤ × ℤ) (m : ℕ) (k : Fin 6) (p : ℤ × ℤ) :
    stripIso c m k p =
      ((triangularRot60^[k.val] (p - c)).1 + 3 * (m : ℤ),
        (triangularRot60^[k.val] (p - c)).2 - 2 * (m : ℤ)) := by
  change (rot60IsoPow k.val (p + -c)) + (3 * (m : ℤ), -2 * (m : ℤ)) = _
  rw [rot60IsoPow_apply, show p + -c = p - c by ext <;> dsimp <;> omega]
  ext <;> dsimp; omega

theorem stripIso_toHom_apply (c : ℤ × ℤ) (m : ℕ) (k : Fin 6) (p : ℤ × ℤ) :
    (stripIso c m k).toHom p = stripIso c m k p := rfl

/-- Closed hexagonal ball of `hexNorm` radius `R` around `c`. -/
def hexBall (c : ℤ × ℤ) (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (c.1 - (R : ℤ)) (c.1 + (R : ℤ)) ×ˢ
    Finset.Icc (c.2 - (R : ℤ)) (c.2 + (R : ℤ))).filter fun p ↦ hexNorm (p - c) ≤ R

@[simp] theorem mem_hexBall_iff {c p : ℤ × ℤ} {R : ℕ} :
    p ∈ hexBall c R ↔ hexNorm (p - c) ≤ R := by
  simp only [hexBall, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  have hle := (hexNorm_le_iff.mp h)
  simp only [Prod.fst_sub, Prod.snd_sub] at hle
  omega

/-- Closed hexagonal annulus `{p | r ≤ hexNorm (p - c) ≤ R}`. -/
def hexAnnulus (c : ℤ × ℤ) (r R : ℕ) : Finset (ℤ × ℤ) :=
  (hexBall c R).filter fun p ↦ r ≤ hexNorm (p - c)

@[simp] theorem mem_hexAnnulus_iff {c p : ℤ × ℤ} {r R : ℕ} :
    p ∈ hexAnnulus c r R ↔ r ≤ hexNorm (p - c) ∧ hexNorm (p - c) ≤ R := by
  simp only [hexAnnulus, Finset.mem_filter, mem_hexBall_iff, and_comm]

/-- Hexagonal sphere `{p | hexNorm (p - c) = R}`. -/
def hexSphere (c : ℤ × ℤ) (R : ℕ) : Finset (ℤ × ℤ) :=
  (hexBall c R).filter fun p ↦ hexNorm (p - c) = R

@[simp] theorem mem_hexSphere_iff {c p : ℤ × ℤ} {R : ℕ} :
    p ∈ hexSphere c R ↔ hexNorm (p - c) = R := by
  simp only [hexSphere, Finset.mem_filter, mem_hexBall_iff, and_iff_right_iff_imp]
  intro h; exact h.le

/-- Any vertex mapped into `hexRect (8 * m) m` by `stripIso c m k` lies in
`hexAnnulus c (2 * m) (6 * m)`. -/
theorem stripIso_symm_mem_hexAnnulus (c : ℤ × ℤ) (m : ℕ) (k : Fin 6) {q : ℤ × ℤ}
    (hq : q ∈ hexRect (8 * m) m) :
    (stripIso c m k).symm q ∈ hexAnnulus c (2 * m) (6 * m) := by
  set p := (stripIso c m k).symm q
  have hqp : stripIso c m k p = q := (stripIso c m k).apply_symm_apply q
  rw [stripIso_apply] at hqp
  set r := triangularRot60^[k.val] (p - c)
  have hr1 : r.1 + 3 * (m : ℤ) = q.1 := congrArg Prod.fst hqp
  have hr2 : r.2 - 2 * (m : ℤ) = q.2 := congrArg Prod.snd hqp
  have hq_rect := mem_hexRect_iff.mp hq
  have hr_norm : hexNorm (p - c) = hexNorm r := (hexNorm_triangularRot60_iterate k.val (p - c)).symm
  rw [mem_hexAnnulus_iff, hr_norm]
  constructor
  · have hle := (hexNorm_le_iff (p := r) (n := hexNorm r)).mp le_rfl
    omega
  · rw [hexNorm_le_iff]
    push_cast at hq_rect ⊢
    omega

/-- Conversely, every `p` with `hexNorm (p - c) ≤ 4 * m` and `2 * m ≤ (rot^k (p - c)).2 ≤ 4 * m`
maps into `hexRect (8 * m) m` under `stripIso c m k`. -/
theorem stripIso_mem_hexRect (c : ℤ × ℤ) (m : ℕ) (k : Fin 6) {p : ℤ × ℤ}
    (hp : hexNorm (p - c) ≤ 4 * m)
    (hlo : 2 * (m : ℤ) ≤ (triangularRot60^[k.val] (p - c)).2)
    (hhi : (triangularRot60^[k.val] (p - c)).2 ≤ 4 * (m : ℤ)) :
    stripIso c m k p ∈ hexRect (8 * m) m := by
  rw [stripIso_apply, mem_hexRect_iff]
  have hr : hexNorm (triangularRot60^[k.val] (p - c)) ≤ 4 * m := by
    rwa [hexNorm_triangularRot60_iterate]
  have hle := hexNorm_le_iff.mp hr
  push_cast at hle ⊢
  omega

/-- Event that the `k`-th strip around `c` at scale `m` has an open (`true`) crossing along its
long (`8 * m`) direction. -/
def stripEvent (c : ℤ × ℤ) (m : ℕ) (k : Fin 6) : Set ((ℤ × ℤ) → Bool) :=
  {σ | (σ ∘ (stripIso c m k).symm) ∈
    walkEvent (hexRect (8 * m) m) (rectLeft (8 * m) m) (rectRight (8 * m) m) true}

theorem isUpperSet_stripEvent (c : ℤ × ℤ) (m : ℕ) (k : Fin 6) :
    IsUpperSet (stripEvent c m k) := by
  intro σ₁ σ₂ hle h1
  exact isUpperSet_walkEvent_true _ _ _ (fun q ↦ hle ((stripIso c m k).symm q)) h1

theorem dependsOnlyOn_stripEvent (c : ℤ × ℤ) (m : ℕ) (k : Fin 6) :
    DependsOnlyOn (hexAnnulus c (2 * m) (6 * m)) (stripEvent c m k) := by
  intro σ₁ σ₂ heq
  exact dependsOnlyOn_walkEvent (hexRect (8 * m) m) (rectLeft (8 * m) m) (rectRight (8 * m) m) true
    (σ₁ ∘ (stripIso c m k).symm) (σ₂ ∘ (stripIso c m k).symm) fun q hq ↦
      heq _ (stripIso_symm_mem_hexAnnulus c m k hq)

theorem measurableSet_stripEvent (c : ℤ × ℤ) (m : ℕ) (k : Fin 6) :
    MeasurableSet (stripEvent c m k) :=
  measurableSet_of_dependsOnlyOn (dependsOnlyOn_stripEvent c m k)

theorem critProb_stripEvent_ge (c : ℤ × ℤ) {m : ℕ} (hm : 1 ≤ m) (k : Fin 6) :
    (1 / 4194304 : ℝ) ≤ critProb (stripEvent c m k) := by
  have heq : critProb (stripEvent c m k) =
      critProb (walkEvent (hexRect (8 * m) m) (rectLeft (8 * m) m) (rectRight (8 * m) m) true) :=
    critProb_precomp_eq (stripIso c m k).symm.injective (measurableSet_walkEvent _ _ _ _)
  rw [heq]
  exact critProb_hexRect_eight_ge hm

/-- Six-strip open circuit event inside `hexAnnulus c (2 * m) (6 * m)`. -/
def annulusCircuitEvent (c : ℤ × ℤ) (m : ℕ) : Set ((ℤ × ℤ) → Bool) :=
  stripEvent c m 0 ∩ (stripEvent c m 1 ∩ (stripEvent c m 2 ∩
    (stripEvent c m 3 ∩ (stripEvent c m 4 ∩ stripEvent c m 5))))

/-- Universal positive lower bound `(1 / 4194304)^6` on the six-strip circuit probability. -/
noncomputable def annulusProbLB : ℝ := (1 / 4194304 : ℝ) ^ 6

theorem annulusProbLB_pos : 0 < annulusProbLB := by
  unfold annulusProbLB; positivity

theorem annulusProbLB_lt_one : annulusProbLB < 1 := by
  unfold annulusProbLB; norm_num

theorem dependsOnlyOn_annulusCircuitEvent (c : ℤ × ℤ) (m : ℕ) :
    DependsOnlyOn (hexAnnulus c (2 * m) (6 * m)) (annulusCircuitEvent c m) := by
  have h := fun k ↦ dependsOnlyOn_stripEvent c m k
  have h5 := dependsOnlyOn_inter (h 4) (h 5)
  have h4 := dependsOnlyOn_inter (h 3) h5
  have h3 := dependsOnlyOn_inter (h 2) h4
  have h2 := dependsOnlyOn_inter (h 1) h3
  have h1 := dependsOnlyOn_inter (h 0) h2
  exact dependsOnlyOn_mono (by simp only [Finset.union_self]; exact Finset.Subset.rfl) h1

theorem measurableSet_annulusCircuitEvent (c : ℤ × ℤ) (m : ℕ) :
    MeasurableSet (annulusCircuitEvent c m) :=
  measurableSet_of_dependsOnlyOn (dependsOnlyOn_annulusCircuitEvent c m)

theorem mem_stripEvent_of_annulusCircuitEvent {c : ℤ × ℤ} {m : ℕ} {σ : (ℤ × ℤ) → Bool}
    (h : σ ∈ annulusCircuitEvent c m) (k : Fin 6) :
    σ ∈ stripEvent c m k := by
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

/-- Uniform lower bound on the probability of `annulusCircuitEvent c m` via 6-fold Harris–FKG. -/
theorem critProb_annulusCircuitEvent_ge (c : ℤ × ℤ) {m : ℕ} (hm : 1 ≤ m) :
    annulusProbLB ≤ critProb (annulusCircuitEvent c m) := by
  have hup := fun k ↦ isUpperSet_stripEvent c m k
  have hm_s := fun k ↦ measurableSet_stripEvent c m k
  have hge := fun k ↦ critProb_stripEvent_ge c hm k
  have hstep : ∀ {E F : Set ((ℤ × ℤ) → Bool)} {a b : ℝ},
      0 ≤ a → 0 ≤ b → IsUpperSet E → IsUpperSet F → MeasurableSet E → MeasurableSet F →
      a ≤ critProb E → b ≤ critProb F → a * b ≤ critProb (E ∩ F) := by
    intro E F a b ha hb hE hF hmE hmF hEa hFb
    calc a * b ≤ critProb E * critProb F := mul_le_mul hEa hFb hb (le_trans ha hEa)
      _ ≤ critProb (E ∩ F) := critProb_mul_le_inter_of_isUpperSet hE hF hmE hmF
  have h45 := hstep (by positivity) (by positivity) (hup 4) (hup 5) (hm_s 4) (hm_s 5)
    (hge 4) (hge 5)
  have h35 := hstep (by positivity) (by positivity) (hup 3) ((hup 4).inter (hup 5))
    (hm_s 3) ((hm_s 4).inter (hm_s 5)) (hge 3) h45
  have h25 := hstep (by positivity) (by positivity) (hup 2)
    ((hup 3).inter ((hup 4).inter (hup 5)))
    (hm_s 2) ((hm_s 3).inter ((hm_s 4).inter (hm_s 5))) (hge 2) h35
  have h15 := hstep (by positivity) (by positivity) (hup 1)
    ((hup 2).inter ((hup 3).inter ((hup 4).inter (hup 5))))
    (hm_s 1) ((hm_s 2).inter ((hm_s 3).inter ((hm_s 4).inter (hm_s 5)))) (hge 1) h25
  have h05 := hstep (by positivity) (by positivity) (hup 0)
    ((hup 1).inter ((hup 2).inter ((hup 3).inter ((hup 4).inter (hup 5)))))
    (hm_s 0) ((hm_s 1).inter ((hm_s 2).inter ((hm_s 3).inter ((hm_s 4).inter (hm_s 5)))))
    (hge 0) h15
  have heq : annulusProbLB =
      (1 / 4194304 : ℝ) * ((1 / 4194304 : ℝ) * ((1 / 4194304 : ℝ) *
        ((1 / 4194304 : ℝ) * ((1 / 4194304 : ℝ) * (1 / 4194304 : ℝ))))) := by
    unfold annulusProbLB; ring
  rw [heq]; exact h05

/-- **Six-Strip Blocking Lemma**: if `σ ∈ annulusCircuitEvent c m` (`m ≥ 1`), then `σ` contains no
`false`-monochromatic walk from `{u | hexNorm (u - c) ≤ 2 * m}` to
`{v | 4 * m ≤ hexNorm (v - c)}`. -/
theorem not_false_arm_of_annulusCircuitEvent {c : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    {σ : (ℤ × ℤ) → Bool} (hσ : σ ∈ annulusCircuitEvent c m)
    {u v : ℤ × ℤ} (hu : hexNorm (u - c) ≤ 2 * m) (hv : 4 * m ≤ hexNorm (v - c))
    (w : SimpleGraph.triangularLatticeGraph.Walk u v)
    (hw : ∀ p ∈ w.support, σ p = false) : False := by
  classical
  have hlen : 0 < w.support.length :=
    List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w)
  have hL0 : w.support[0]'hlen = u := walk_support_zero w
  have hLlast : w.support[w.support.length - 1]'(by omega) = v := by
    rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil w)]
    exact SimpleGraph.Walk.getLast_support w
  have hexEnd : ∃ j : ℕ, ∃ hj : j < w.support.length, 4 * m ≤ hexNorm (w.support[j]'hj - c) :=
    ⟨w.support.length - 1, by omega, hLlast.symm ▸ hv⟩
  let j₂ := Nat.find hexEnd
  have hj₂_lt : j₂ < w.support.length := (Nat.find_spec hexEnd).1
  have hj₂_ge : 4 * m ≤ hexNorm (w.support[j₂]'hj₂_lt - c) := (Nat.find_spec hexEnd).2
  have hj₂_min : ∀ t < j₂, ∀ ht : t < w.support.length, hexNorm (w.support[t]'ht - c) < 4 * m :=
    fun t ht htl ↦ by
      by_contra hge
      exact Nat.find_min hexEnd ht ⟨htl, not_lt.mp hge⟩
  have hj₂_pos : 0 < j₂ := by
    by_contra h0
    have h0' : j₂ = 0 := by omega
    have hge0 := hj₂_ge
    simp only [h0', hL0] at hge0
    omega
  have hj₂_eq : hexNorm (w.support[j₂]'hj₂_lt - c) = 4 * m := by
    have hprev := hj₂_min (j₂ - 1) (by omega) (by omega)
    have hadj : SimpleGraph.triangularLatticeGraph.Adj
        (w.support[j₂ - 1]'(by omega)) (w.support[j₂]'hj₂_lt) := by
      have h := walk_support_adj w (j₂ - 1) (by omega)
      simpa only [Nat.sub_add_cancel hj₂_pos] using h
    have hstep := hexNorm_sub_le_succ_of_adj c hadj
    omega
  have hle_j₂ : ∀ t ≤ j₂, ∀ ht : t < w.support.length, hexNorm (w.support[t]'ht - c) ≤ 4 * m := by
    intro t ht htl
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact (hj₂_min t hlt htl).le
    · exact hj₂_eq.le
  obtain ⟨k, hk_eq⟩ := exists_fin6_snd_triangularRot60_eq (w.support[j₂]'hj₂_lt - c)
  rw [hj₂_eq] at hk_eq
  let b : ℤ × ℤ → ℤ := fun p ↦ (triangularRot60^[k.val] (p - c)).2
  have hb_step : ∀ {p q : ℤ × ℤ}, SimpleGraph.triangularLatticeGraph.Adj p q →
      |b q - b p| ≤ 1 := by
    intro p q hadj
    have hrot : SimpleGraph.triangularLatticeGraph.Adj
        (triangularRot60^[k.val] (p - c)) (triangularRot60^[k.val] (q - c)) := by
      rw [← rot60IsoPow_apply, ← rot60IsoPow_apply]
      have hadj' : SimpleGraph.triangularLatticeGraph.Adj (p - c) (q - c) := by
        have h := (triangularTransIso (-c)).map_rel_iff'.mpr hadj
        simpa only [triangularTransIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk,
          show p + -c = p - c by ext <;> dsimp <;> omega,
          show q + -c = q - c by ext <;> dsimp <;> omega] using h
      exact (rot60IsoPow k.val).map_rel_iff'.mpr hadj'
    have hn := hexNorm_sub_eq_one_of_adj hrot
    have hle := hexNorm_le_iff.mp hn.le
    simp only [Prod.snd_sub] at hle
    exact abs_le.mpr ⟨hle.2.2.1, hle.2.2.2.1⟩
  let S : Finset ℕ := (Finset.range (j₂ + 1)).filter fun t ↦
    ∃ ht : t < w.support.length, b (w.support[t]'ht) ≤ 2 * (m : ℤ)
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hlen, ?_⟩
    rw [hL0]
    change (triangularRot60^[k.val] (u - c)).2 ≤ 2 * (m : ℤ)
    have := snd_triangularRot60_iterate_le k.val (u - c)
    omega
  let j₁ := S.max' ⟨0, h0S⟩
  have hj₁S : j₁ ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hj₁_le : j₁ ≤ j₂ := by
    have := (Finset.mem_filter.mp hj₁S).1
    rw [Finset.mem_range] at this; omega
  have hj₁_lt_len : j₁ < w.support.length := by omega
  have hj₁_ble : b (w.support[j₁]'hj₁_lt_len) ≤ 2 * (m : ℤ) := by
    obtain ⟨_, h⟩ := (Finset.mem_filter.mp hj₁S).2
    exact h
  have hj₁_lt : j₁ < j₂ := by
    rcases lt_or_eq_of_le hj₁_le with hlt | heq
    · exact hlt
    · exfalso
      have : b (w.support[j₂]'hj₂_lt) ≤ 2 * (m : ℤ) := by
        simpa only [heq] using hj₁_ble
      change (triangularRot60^[k.val] (w.support[j₂]'hj₂_lt - c)).2 ≤ 2 * (m : ℤ) at this
      rw [hk_eq] at this
      push_cast at this; omega
  have hb_gt : ∀ t, j₁ < t → t ≤ j₂ → ∀ ht : t < w.support.length,
      2 * (m : ℤ) < b (w.support[t]'ht) := by
    intro t ht1 ht2 htl
    by_contra hle
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htl, not_lt.mp hle⟩
    have := Finset.le_max' S t htS
    omega
  have hj₁_eq : b (w.support[j₁]'hj₁_lt_len) = 2 * (m : ℤ) := by
    have hgt := hb_gt (j₁ + 1) (by omega) (by omega) (by omega)
    have hst := abs_le.mp (hb_step (walk_support_adj w j₁ (by omega)))
    omega
  obtain ⟨w', hw'⟩ := exists_subwalk_of_support w hj₁_le hj₂_lt
  set f := stripIso c m k
  set τ : (ℤ × ℤ) → Bool := σ ∘ f.symm
  have hfalse_vert : HasPrimalWalk (hexRect (8 * m) m) τ false
      (rectBottom (8 * m) m) (rectTop (8 * m) m) := by
    refine ⟨f (w.support[j₁]'hj₁_lt_len), ?_, f (w.support[j₂]'hj₂_lt), ?_,
      w'.map f.toHom, fun q hq ↦ ?_⟩
    · have hmem : f (w.support[j₁]'hj₁_lt_len) ∈ hexRect (8 * m) m :=
        stripIso_mem_hexRect c m k (hle_j₂ j₁ hj₁_le hj₁_lt_len)
          (by exact hj₁_eq.ge) (by change b _ ≤ _; omega)
      have hsnd : (f (w.support[j₁]'hj₁_lt_len)).2 = 0 := by
        dsimp only [f]; rw [stripIso_apply]; change b _ - 2 * (m : ℤ) = 0; omega
      have hr := mem_hexRect_iff.mp hmem
      simp only [mem_rectBottom_iff]
      omega
    · have hmem : f (w.support[j₂]'hj₂_lt) ∈ hexRect (8 * m) m :=
        stripIso_mem_hexRect c m k (hle_j₂ j₂ le_rfl hj₂_lt)
          (by rw [hk_eq]; push_cast; omega) (by rw [hk_eq]; push_cast; omega)
      have hsnd : (f (w.support[j₂]'hj₂_lt)).2 = 2 * (m : ℤ) := by
        dsimp only [f]; rw [stripIso_apply, hk_eq]; push_cast; omega
      have hr := mem_hexRect_iff.mp hmem
      simp only [mem_rectTop_iff]
      omega
    · rw [SimpleGraph.Walk.support_map, List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨t, ht1, ht2, htl, rfl⟩ := hw' p hp
      have hb_lo : 2 * (m : ℤ) ≤ b (w.support[t]'htl) := by
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · exact hj₁_eq.ge
        · exact (hb_gt t hlt ht2 htl).le
      have hb_hi : b (w.support[t]'htl) ≤ 4 * (m : ℤ) := by
        have h1 := snd_triangularRot60_iterate_le k.val (w.support[t]'htl - c)
        have h2 := hle_j₂ t ht2 htl
        exact le_trans h1 (by exact_mod_cast h2)
      refine ⟨stripIso_mem_hexRect c m k (hle_j₂ t ht2 htl) hb_lo hb_hi, ?_⟩
      change σ (f.symm (f (w.support[t]'htl))) = false
      rw [f.symm_apply_apply]
      exact hw _ (List.getElem_mem htl)
  have hflip_vert : HasPrimalWalk (hexRect (8 * m) m) (flipConfig τ) true
      (rectBottom (8 * m) m) (rectTop (8 * m) m) := by
    obtain ⟨a, ha, d, hd, wf, hwf⟩ := hfalse_vert
    exact ⟨a, ha, d, hd, wf, fun q hq ↦ ⟨(hwf q hq).1, by
      change (!τ q) = true; rw [(hwf q hq).2]; rfl⟩⟩
  have hno_horiz := (hexRect_duality (w := 8 * m) (by omega) m (flipConfig τ)).mp hflip_vert
  have hhoriz : HasPrimalWalk (hexRect (8 * m) m) τ true
      (rectLeft (8 * m) m) (rectRight (8 * m) m) :=
    mem_stripEvent_of_annulusCircuitEvent hσ k
  apply hno_horiz
  obtain ⟨a, ha, d, hd, wh, hwh⟩ := hhoriz
  refine ⟨d, hd, a, ha, wh.reverse, fun q hq ↦ ?_⟩
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq
  exact ⟨(hwh q hq).1, by change (!τ q) = false; rw [(hwh q hq).2]; rfl⟩

end HexAnnulusBlocking

/-! ### Section 3: Multiscale Independent Blocking and Euclidean Polynomial One-Arm Decay -/

section OneArmDecay

/-- Discrete one-arm event from `hexBall c r` to `hexSphere c R` inside `hexBall c R`. -/
def hexArmEvent (c : ℤ × ℤ) (r R : ℕ) (col : Bool) : Set ((ℤ × ℤ) → Bool) :=
  walkEvent (hexBall c R) (hexBall c r) (hexSphere c R) col

/-- Multiscale exponential decay of `hexArmEvent` across `K` disjoint concentric annuli. -/
theorem critProb_hexArmEvent_pow_le (c : ℤ × ℤ) {r R m₀ K : ℕ} (hm₀ : 1 ≤ m₀)
    (hr : r ≤ 2 * m₀) (hR : 4 ^ K * m₀ ≤ R) (col : Bool) :
    critProb (hexArmEvent c r R col) ≤ (1 - annulusProbLB) ^ K := by
  have hcol : critProb (hexArmEvent c r R col) = critProb (hexArmEvent c r R false) := by
    cases col
    · rfl
    · exact (critProb_walkEvent_false _ _ _).symm
  rw [hcol]
  let E : ℕ → Set ((ℤ × ℤ) → Bool) := fun k ↦ (annulusCircuitEvent c (4 ^ k * m₀))ᶜ
  have hrec : ∀ n : ℕ, ∃ S : Finset (ℤ × ℤ),
      (∀ p ∈ S, hexNorm (p - c) < 2 * (4 ^ n * m₀)) ∧
      DependsOnlyOn S (⋂ k ∈ Finset.range n, E k) ∧
      critProb (⋂ k ∈ Finset.range n, E k) ≤ (1 - annulusProbLB) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅, by simp, ?_, ?_⟩
      · intro _ _ _; simp
      · simp only [Finset.range_zero, Finset.notMem_empty, Set.iInter_of_empty,
          Set.iInter_univ, pow_zero]
        exact critProb_le_one _
    | succ n ih =>
      obtain ⟨S, hS_lt, hS_dep, hS_prob⟩ := ih
      let A := hexAnnulus c (2 * (4 ^ n * m₀)) (6 * (4 ^ n * m₀))
      have hdisj : Disjoint S A := Finset.disjoint_left.mpr fun p hpS hpA ↦ by
        have h1 := hS_lt p hpS
        have h2 := (mem_hexAnnulus_iff.mp hpA).1
        omega
      have hEq : (⋂ k ∈ Finset.range (n + 1), E k) = (⋂ k ∈ Finset.range n, E k) ∩ E n := by
        ext σ; simp only [Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq,
          Set.mem_inter_iff]
        refine ⟨fun h ↦ ⟨fun k hk ↦ h k (Or.inl hk), h n (Or.inr rfl)⟩, fun ⟨h1, h2⟩ k hk ↦ ?_⟩
        rcases hk with hk | rfl
        · exact h1 k hk
        · exact h2
      have hEn_dep : DependsOnlyOn A (E n) :=
        dependsOnlyOn_compl (dependsOnlyOn_annulusCircuitEvent c (4 ^ n * m₀))
      have hEn_prob : critProb (E n) ≤ 1 - annulusProbLB := by
        rw [show E n = (annulusCircuitEvent c (4 ^ n * m₀))ᶜ from rfl,
          critProb_compl (measurableSet_annulusCircuitEvent c (4 ^ n * m₀))]
        have hge := critProb_annulusCircuitEvent_ge c (m := 4 ^ n * m₀)
          (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
        linarith
      refine ⟨S ∪ A, fun p hp ↦ ?_, ?_, ?_⟩
      · have hscale : 4 ^ (n + 1) * m₀ = 4 * (4 ^ n * m₀) := by rw [pow_succ]; ring
        have hf : 1 ≤ 4 ^ n * m₀ := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
        rw [hscale]
        rcases Finset.mem_union.mp hp with hpS | hpA
        · have h1 := hS_lt p hpS; omega
        · have h2 := (mem_hexAnnulus_iff.mp hpA).2; omega
      · rw [hEq]; exact dependsOnlyOn_inter hS_dep hEn_dep
      · rw [hEq, critProb_inter_eq_mul_of_disjoint hdisj hS_dep hEn_dep, pow_succ]
        have hnn1 : 0 ≤ critProb (⋂ k ∈ Finset.range n, E k) := critProb_nonneg _
        have hnn2 : 0 ≤ 1 - annulusProbLB := by linarith [annulusProbLB_lt_one]
        exact mul_le_mul hS_prob hEn_prob (critProb_nonneg _) (pow_nonneg hnn2 n)
  obtain ⟨_, _, _, hprob⟩ := hrec K
  refine (critProb_mono ?_).trans hprob
  intro σ hσ
  simp only [Set.mem_iInter, Finset.mem_range]
  intro k hk hcirc
  obtain ⟨u, hu, v, hv, w, hw⟩ := hσ
  have hm_pos : 1 ≤ 4 ^ k * m₀ := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hpow_ge : 1 ≤ 4 ^ k := Nat.pow_pos (by decide)
  have h4k_le : 4 * (4 ^ k * m₀) ≤ 4 ^ K * m₀ := by
    have hpow : 4 ^ (k + 1) ≤ 4 ^ K := Nat.pow_le_pow_right (by decide) hk
    calc 4 * (4 ^ k * m₀) = 4 ^ (k + 1) * m₀ := by rw [pow_succ]; ring
      _ ≤ 4 ^ K * m₀ := Nat.mul_le_mul_right m₀ hpow
  exact not_false_arm_of_annulusCircuitEvent hm_pos hcirc
    (le_trans (mem_hexBall_iff.mp hu) (by nlinarith))
    (le_trans h4k_le (le_trans hR (mem_hexSphere_iff.mp hv).ge))
    w (fun p hp ↦ (hw p hp).2)

/-- Euclidean one-arm event at mesh `δ` around `z`: there exists a `col`-monochromatic walk from a
vertex within `r` of `z` to a vertex at distance at least `R` from `z`. -/
def euclideanArmEvent (δ : ℝ) (z : ℂ) (r R : ℝ) (col : Bool) : Set ((ℤ × ℤ) → Bool) :=
  {σ | ∃ u v : ℤ × ℤ,
    ‖(δ : ℂ) * triangularEmbed u - z‖ ≤ r ∧
    R ≤ ‖(δ : ℂ) * triangularEmbed v - z‖ ∧
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v, ∀ p ∈ w.support, σ p = col}

/-- Universal one-arm decay exponent `η = -log(1 - c₀) / log 4 > 0`. -/
noncomputable def armExp : ℝ := -Real.log (1 - annulusProbLB) / Real.log 4

/-- Universal one-arm prefactor `(1 - c₀)⁻² > 0`. -/
noncomputable def armConst : ℝ := (1 - annulusProbLB)⁻¹ ^ 2

theorem armExp_pos : 0 < armExp := by
  unfold armExp
  have hq_pos : 0 < 1 - annulusProbLB := by linarith [annulusProbLB_lt_one]
  have hq_lt : 1 - annulusProbLB < 1 := by linarith [annulusProbLB_pos]
  exact div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt)) (Real.log_pos (by norm_num))

theorem armConst_pos : 0 < armConst := by
  unfold armConst
  have hq_pos : 0 < 1 - annulusProbLB := by linarith [annulusProbLB_lt_one]
  positivity

/-- **Uniform Polynomial One-Arm Decay**: for every mesh `δ > 0`, center `z : ℂ`, radii `0 ≤ r`
and `0 < R`, and color `col : Bool`, the critical one-arm probability decays as
`armConst * ((r + 4 * δ) / R) ^ armExp`. -/
theorem critProb_euclideanArmEvent_le {δ : ℝ} (hδ : 0 < δ) (z : ℂ) {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (col : Bool) :
    critProb (euclideanArmEvent δ z r R col) ≤ armConst * ((r + 4 * δ) / R) ^ armExp := by
  classical
  set q : ℝ := 1 - annulusProbLB
  have hq_pos : 0 < q := by linarith [annulusProbLB_lt_one]
  have hq_lt : q < 1 := by linarith [annulusProbLB_pos]
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt
  have h4_rpow : (4 : ℝ) ^ armExp = q⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hmul : Real.log 4 * armExp = -Real.log q := by
      dsimp only [q]; unfold armExp; field_simp [hlog4_pos.ne']
    rw [hmul, Real.exp_neg, Real.exp_log hq_pos]
  have hratio_pos : 0 < (r + 4 * δ) / R := div_pos (by linarith) hR
  set t : ℝ := R / (2 * (r + 4 * δ))
  by_cases ht : t < 4
  · have hge_eig : (1 / 8 : ℝ) ≤ (r + 4 * δ) / R := by
      have h1 : R < 8 * (r + 4 * δ) := by
        have hpos : 0 < 2 * (r + 4 * δ) := by linarith
        have := (div_lt_iff₀ hpos).mp ht
        linarith
      rw [div_le_div_iff₀ (by norm_num) hR]; linarith
    have hpow_ge : (1 / 8 : ℝ) ^ armExp ≤ ((r + 4 * δ) / R) ^ armExp :=
      Real.rpow_le_rpow (by norm_num) hge_eig armExp_pos.le
    have h16_eq : (16 : ℝ) ^ armExp = armConst := by
      have h16 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), h4_rpow, Real.rpow_natCast]; rfl
    have hprod_ge : (1 : ℝ) ≤ armConst * (1 / 8 : ℝ) ^ armExp := by
      rw [← h16_eq, ← Real.mul_rpow (by norm_num) (by norm_num)]
      have : (1 : ℝ) = (1 : ℝ) ^ armExp := (Real.one_rpow armExp).symm
      rw [this]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) armExp_pos.le
    calc critProb (euclideanArmEvent δ z r R col) ≤ 1 := critProb_le_one _
      _ ≤ armConst * (1 / 8 : ℝ) ^ armExp := hprod_ge
      _ ≤ armConst * ((r + 4 * δ) / R) ^ armExp :=
        mul_le_mul_of_nonneg_left hpow_ge armConst_pos.le
  · push Not at ht
    have hR_ge_2δ : 2 * δ ≤ R := by
      have hpos : 0 < 2 * (r + 4 * δ) := by linarith
      have := (le_div_iff₀ hpos).mp ht
      linarith
    obtain ⟨c, hc⟩ : ∃ c : ℤ × ℤ, ‖(δ : ℂ) * triangularEmbed c - z‖ ≤ δ := by
      have hmem : z ∈ ⋃ v : ℤ × ℤ, triangularVoronoiCell δ v := by
        rw [iUnion_triangularVoronoiCell hδ]; trivial
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hmem
      have hd := dist_le_of_mem_triangularVoronoiCell hδ hc
      rw [Complex.dist_eq, norm_sub_rev] at hd
      exact ⟨c, hd⟩
    let m₀ : ℕ := Nat.ceil ((r + δ) / δ)
    have hm₀_pos : 1 ≤ m₀ := Nat.one_le_iff_ne_zero.mpr <|
      (Nat.ceil_pos.mpr (div_pos (by linarith) hδ)).ne'
    have hm₀_le : (m₀ : ℝ) ≤ (r + 4 * δ) / δ := by
      have hceil : (m₀ : ℝ) < (r + δ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have : (r + δ) / δ + 1 ≤ (r + 4 * δ) / δ := by
        rw [div_add_one hδ.ne', div_le_div_iff_of_pos_right hδ]; linarith
      linarith
    let K : ℕ := Nat.floor (Real.log t / Real.log 4)
    have ht_pos : 0 < t := by positivity
    have hK_ge1 : 1 ≤ K := by
      have hge1 : ((1 : ℕ) : ℝ) ≤ Real.log t / Real.log 4 := by
        rw [Nat.cast_one, le_div_iff₀ hlog4_pos, one_mul]
        exact Real.log_le_log (by norm_num) ht
      exact Nat.le_floor hge1
    have h4K_le_t : (4 : ℝ) ^ K ≤ t := by
      have hK_le : (K : ℝ) ≤ Real.log t / Real.log 4 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog4_pos.le)
      have h1 : (K : ℝ) * Real.log 4 ≤ Real.log t := (le_div_iff₀ hlog4_pos).mp hK_le
      calc (4 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 4) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
        _ ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr h1
        _ = t := Real.exp_log ht_pos
    have hRhex_le : ((4 ^ K * m₀ : ℕ) : ℝ) ≤ (R - δ) / δ := by
      have hhalf : R / (2 * δ) ≤ (R - δ) / δ := by
        rw [div_le_div_iff₀ (by linarith) hδ]; nlinarith
      have ht_eq : t * ((r + 4 * δ) / δ) = R / (2 * δ) := by
        dsimp only [t]; field_simp [hδ.ne', (show r + 4 * δ ≠ 0 by linarith)]
      calc ((4 ^ K * m₀ : ℕ) : ℝ) = (4 : ℝ) ^ K * (m₀ : ℝ) := by push_cast; rfl
        _ ≤ t * ((r + 4 * δ) / δ) := mul_le_mul h4K_le_t hm₀_le (Nat.cast_nonneg _) ht_pos.le
        _ = R / (2 * δ) := ht_eq
        _ ≤ (R - δ) / δ := hhalf
    have hsub : euclideanArmEvent δ z r R col ⊆ hexArmEvent c (2 * m₀) (4 ^ K * m₀) col := by
      rintro σ ⟨u, v, hu, hv, w, hw⟩
      have hu_norm : hexNorm (u - c) ≤ 2 * m₀ := by
        have htri : ‖(δ : ℂ) * (triangularEmbed u - triangularEmbed c)‖ ≤ r + δ := by
          have h1 := norm_sub_le ((δ : ℂ) * triangularEmbed u - z) ((δ : ℂ) * triangularEmbed c - z)
          rw [show ((δ : ℂ) * triangularEmbed u - z) - ((δ : ℂ) * triangularEmbed c - z) =
            (δ : ℂ) * (triangularEmbed u - triangularEmbed c) by ring] at h1
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at htri
        have hbilip := (hexNorm_bilipschitz u c).1
        have hceil := Nat.le_ceil ((r + δ) / δ)
        have hreal : (hexNorm (u - c) : ℝ) ≤ (2 * m₀ : ℕ) := by
          push_cast; rw [div_le_iff₀ hδ] at hceil; nlinarith
        exact_mod_cast hreal
      have hv_norm : 4 ^ K * m₀ ≤ hexNorm (v - c) := by
        have htri : R - δ ≤ ‖(δ : ℂ) * (triangularEmbed v - triangularEmbed c)‖ := by
          have h1 := norm_add_le ((δ : ℂ) * (triangularEmbed v - triangularEmbed c))
            ((δ : ℂ) * triangularEmbed c - z)
          rw [show (δ : ℂ) * (triangularEmbed v - triangularEmbed c) +
            ((δ : ℂ) * triangularEmbed c - z) = (δ : ℂ) * triangularEmbed v - z by ring] at h1
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at htri
        have hbilip := (hexNorm_bilipschitz v c).2
        have hreal : ((4 ^ K * m₀ : ℕ) : ℝ) ≤ (hexNorm (v - c) : ℝ) := by
          have h1 : (R - δ) / δ ≤ (hexNorm (v - c) : ℝ) := by
            rw [div_le_iff₀ hδ]; nlinarith
          exact le_trans hRhex_le h1
        exact_mod_cast hreal
      have hlen : 0 < w.support.length :=
        List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w)
      have hL0 : w.support[0]'hlen = u := walk_support_zero w
      have hLlast : w.support[w.support.length - 1]'(by omega) = v := by
        rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil w)]
        exact SimpleGraph.Walk.getLast_support w
      have hexJ : ∃ j : ℕ, ∃ hj : j < w.support.length,
          4 ^ K * m₀ ≤ hexNorm (w.support[j]'hj - c) :=
        ⟨w.support.length - 1, by omega, hLlast.symm ▸ hv_norm⟩
      let j := Nat.find hexJ
      have hj_lt : j < w.support.length := (Nat.find_spec hexJ).1
      have hj_ge : 4 ^ K * m₀ ≤ hexNorm (w.support[j]'hj_lt - c) := (Nat.find_spec hexJ).2
      have hj_min : ∀ i < j, ∀ hi : i < w.support.length,
          hexNorm (w.support[i]'hi - c) < 4 ^ K * m₀ := fun i hi hil ↦ by
        by_contra hge; exact Nat.find_min hexJ hi ⟨hil, not_lt.mp hge⟩
      have h4K_ge : 4 ≤ 4 ^ K := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ K := Nat.pow_le_pow_right (by decide) hK_ge1
      have hj_pos : 0 < j := by
        by_contra h0
        have h0' : j = 0 := by omega
        have hge0 := hj_ge
        simp only [h0', hL0] at hge0
        nlinarith
      have hj_eq : hexNorm (w.support[j]'hj_lt - c) = 4 ^ K * m₀ := by
        have hprev := hj_min (j - 1) (by omega) (by omega)
        have hadj : SimpleGraph.triangularLatticeGraph.Adj
            (w.support[j - 1]'(by omega)) (w.support[j]'hj_lt) := by
          simpa only [Nat.sub_add_cancel hj_pos] using walk_support_adj w (j - 1) (by omega)
        have hstep := hexNorm_sub_le_succ_of_adj c hadj
        omega
      obtain ⟨w', hw'⟩ := exists_subwalk_of_support w (Nat.zero_le j) hj_lt
      refine ⟨w.support[0]'hlen, mem_hexBall_iff.mpr (hL0.symm ▸ hu_norm),
        w.support[j]'hj_lt, mem_hexSphere_iff.mpr hj_eq, w', fun p hp ↦ ?_⟩
      obtain ⟨i, _, hij, hil, rfl⟩ := hw' p hp
      refine ⟨mem_hexBall_iff.mpr ?_, hw _ (List.getElem_mem hil)⟩
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact (hj_min i hlt hil).le
      · exact hj_eq.le
    have hprob_qK : critProb (euclideanArmEvent δ z r R col) ≤ q ^ K :=
      (critProb_mono hsub).trans (critProb_hexArmEvent_pow_le c hm₀_pos le_rfl le_rfl col)
    have hK_gt : Real.log t / Real.log 4 - 1 < (K : ℝ) :=
      Nat.sub_one_lt_floor (Real.log t / Real.log 4)
    have hqK_le : q ^ K ≤ q⁻¹ * t ^ (-armExp) := by
      have hexp : (Real.log t / Real.log 4 - 1) * Real.log q =
          -Real.log q + Real.log t * (-armExp) := by
        dsimp only [q]; unfold armExp; field_simp [hlog4_pos.ne']; ring
      calc q ^ K = Real.exp ((K : ℝ) * Real.log q) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, mul_comm]
        _ ≤ Real.exp ((Real.log t / Real.log 4 - 1) * Real.log q) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (-Real.log q) * Real.exp (Real.log t * (-armExp)) := by
            rw [hexp, Real.exp_add]
        _ = q⁻¹ * t ^ (-armExp) := by
            rw [Real.exp_neg, Real.exp_log hq_pos, Real.rpow_def_of_pos ht_pos]
    have ht_inv : t ^ (-armExp) = (2 : ℝ) ^ armExp * ((r + 4 * δ) / R) ^ armExp := by
      rw [Real.rpow_neg ht_pos.le, ← Real.inv_rpow ht_pos.le]
      have hinv : t⁻¹ = 2 * ((r + 4 * δ) / R) := by
        dsimp only [t]; field_simp [hR.ne', (show r + 4 * δ ≠ 0 by linarith)]
      rw [hinv, Real.mul_rpow (by norm_num) hratio_pos.le]
    have h2_le_qinv : (2 : ℝ) ^ armExp ≤ q⁻¹ := by
      rw [← h4_rpow]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) armExp_pos.le
    have hfinal : q⁻¹ * t ^ (-armExp) ≤ armConst * ((r + 4 * δ) / R) ^ armExp := by
      rw [ht_inv, ← mul_assoc]
      have hcoeff : q⁻¹ * (2 : ℝ) ^ armExp ≤ armConst := by
        calc q⁻¹ * (2 : ℝ) ^ armExp ≤ q⁻¹ * q⁻¹ :=
              mul_le_mul_of_nonneg_left h2_le_qinv (inv_nonneg.mpr hq_pos.le)
          _ = armConst := by unfold armConst; ring
      exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hratio_pos.le _)
    exact hprob_qK.trans (hqK_le.trans hfinal)

end OneArmDecay

end ProbabilityTheory
