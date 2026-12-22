module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.DirichletRescale
public import PaperLib.GroupTheory.AsymptoticRigidity.Nilprogression
public import Mathlib.GroupTheory.Nilpotent

/-!
# Finite-Step Nilpotency of Gleason Ball Quotients and Lie Models

This module proves that small Gleason ball quotients of an approximate-subgroup sequence and the
associated connected Lie quotient model `M.L` are nilpotent of step at most
`d = Module.finrank ℝ (LieSpace M.D)`:

* `Group.isNilpotentOfStep_iff_upperCentralSeries_eq_top`: equivalence between
  `IsNilpotentOfStep G s` and `Subgroup.upperCentralSeries G s = ⊤`.
* `Group.mem_upperCentralSeries_succ_iff_of_closure`: testing membership in
  `Subgroup.upperCentralSeries Q (j + 1)` on a generating set of `Q`.
* `Group.mem_upperCentralSeries_of_pow_mem_ball`: purely algebraic torsion-freeness modulo
  `Subgroup.upperCentralSeries Q j` on small balls of a group with commutator contraction and
  linear power growth.
* `Group.FiniteGleasonFrame.exists_nilpotent_ballQuotient`: there exists a uniform radius
  `0 < ρ ≤ F.δ` such that `gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ` is
  nilpotent of step at most `Module.finrank ℝ (LieSpace M.D)` almost everywhere along
  `ultraFilter`.
* `Group.FiniteGleasonFrame.isNilpotentOfStep_L`: the connected Lie model `M.L` is nilpotent of
  step at most `Module.finrank ℝ (LieSpace M.D)`.
-/

@[expose] public section

open Filter Topology Set Subgroup
open scoped Pointwise BigOperators commutatorElement

namespace Group

/-! ### Algebraic Upper-Central-Series and Small-Ball Torsion-Freeness Lemmas -/

section UpperCentralAlgebra

/-- Equivalence between `IsNilpotentOfStep G s` and `upperCentralSeries G s = ⊤`. -/
theorem isNilpotentOfStep_iff_upperCentralSeries_eq_top (G : Type*) [Group G] (s : ℕ) :
    IsNilpotentOfStep G s ↔ upperCentralSeries G s = ⊤ := by
  rw [isNilpotentOfStep_iff_lowerCentralSeries_eq_bot,
    lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top]

variable {G : Type*} [Group G]

/-- Testing membership in `upperCentralSeries G (j + 1)` on any generating set `T` of `G`. -/
theorem mem_upperCentralSeries_succ_iff_of_closure {T : Set G} (hgen : Subgroup.closure T = ⊤)
    {j : ℕ} {q : G} :
    q ∈ upperCentralSeries G (j + 1) ↔ ∀ g ∈ T, ⁅q, g⁆ ∈ upperCentralSeries G j := by
  rw [mem_upperCentralSeries_succ_iff]
  constructor
  · intro h g _; exact h g
  · intro h y
    have hy : y ∈ Subgroup.closure T := by rw [hgen]; trivial
    refine Subgroup.closure_induction (p := fun y _ ↦ ⁅q, y⁆ ∈ upperCentralSeries G j)
      (fun g hg ↦ h g hg) ?_ ?_ ?_ hy
    · simp
    · intro a b _ _ ha hb
      have hid : ⁅q, a * b⁆ = ⁅q, a⁆ * (a * ⁅q, b⁆ * a⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [hid]
      exact (upperCentralSeries G j).mul_mem ha
        ((inferInstance : (upperCentralSeries G j).Normal).conj_mem _ hb a)
    · intro a _ ha
      have hid : ⁅q, a⁻¹⁆ = a⁻¹ * ⁅q, a⁆⁻¹ * a := by
        simp only [commutatorElement_def]; group
      rw [hid]
      have hinv : ⁅q, a⁆⁻¹ ∈ upperCentralSeries G j := (upperCentralSeries G j).inv_mem ha
      simpa [inv_inv] using
        (inferInstance : (upperCentralSeries G j).Normal).conj_mem _ hinv a⁻¹

/-- If `⁅a, b⁆` is central in `G`, then `⁅a ^ p, b⁆ = ⁅a, b⁆ ^ p` for all `p : ℕ`. -/
theorem commutatorElement_pow_left_of_mem_center {a b : G}
    (hc : ⁅a, b⁆ ∈ Subgroup.center G) (p : ℕ) :
    ⁅a ^ p, b⁆ = ⁅a, b⁆ ^ p := by
  have hconj : ∀ m : ℕ, a ^ m * b * (a ^ m)⁻¹ = ⁅a, b⁆ ^ m * b := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : a * b * a⁻¹ = ⁅a, b⁆ * b := by
        simp only [commutatorElement_def]; group
      have hcent : a * ⁅a, b⁆ ^ m = ⁅a, b⁆ ^ m * a :=
        Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc m) a
      calc a ^ (m + 1) * b * (a ^ (m + 1))⁻¹
          = a * (a ^ m * b * (a ^ m)⁻¹) * a⁻¹ := by
              rw [pow_succ', mul_inv_rev]; group
        _ = a * (⁅a, b⁆ ^ m * b) * a⁻¹ := by rw [ih]
        _ = (a * ⁅a, b⁆ ^ m) * (b * a⁻¹) := by group
        _ = (⁅a, b⁆ ^ m * a) * (b * a⁻¹) := by rw [hcent]
        _ = ⁅a, b⁆ ^ m * (a * b * a⁻¹) := by group
        _ = ⁅a, b⁆ ^ m * (⁅a, b⁆ * b) := by rw [hstep]
        _ = ⁅a, b⁆ ^ (m + 1) * b := by rw [pow_succ]; group
  rw [commutatorElement_def, hconj p, mul_inv_cancel_right]

/-- Modulo `upperCentralSeries G j`, if `q ∈ upperCentralSeries G (j + 2)` and
`q ^ p ∈ upperCentralSeries G (j + 1)`, then `⁅q, g⁆ ^ p ∈ upperCentralSeries G j`. -/
theorem commutatorElement_pow_mem_upperCentralSeries {j p : ℕ} {q g : G}
    (hq : q ∈ upperCentralSeries G (j + 2))
    (hqp : q ^ p ∈ upperCentralSeries G (j + 1)) :
    ⁅q, g⁆ ^ p ∈ upperCentralSeries G j := by
  let N : Subgroup G := upperCentralSeries G j
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hcomm_cent : ⁅π q, π g⁆ ∈ Subgroup.center (G ⧸ N) := by
    have hmem : ⁅q, g⁆ ∈ upperCentralSeries G (j + 1) :=
      mem_upperCentralSeries_succ_iff.mp hq g
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N y
    have h1 : ⁅⁅q, g⁆, h⁆ ∈ N := mem_upperCentralSeries_succ_iff.mp hmem h
    have h2 : π ⁅⁅q, g⁆, h⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h1
    simp only [commutatorElement_def, map_mul, map_inv] at h2 ⊢
    calc π h * (π q * π g * (π q)⁻¹ * (π g)⁻¹)
        = (π q * π g * (π q)⁻¹ * (π g)⁻¹ * π h *
            (π q * π g * (π q)⁻¹ * (π g)⁻¹)⁻¹ * (π h)⁻¹)⁻¹ *
          (π q * π g * (π q)⁻¹ * (π g)⁻¹ * π h) := by group
      _ = 1⁻¹ * (π q * π g * (π q)⁻¹ * (π g)⁻¹ * π h) := by rw [h2]
      _ = π q * π g * (π q)⁻¹ * (π g)⁻¹ * π h := by simp
  have hqp_cent : π q ^ p ∈ Subgroup.center (G ⧸ N) := by
    rw [← map_pow, Subgroup.mem_center_iff]
    intro y
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N y
    have h1 : ⁅q ^ p, h⁆ ∈ N := mem_upperCentralSeries_succ_iff.mp hqp h
    have h2 : π ⁅q ^ p, h⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h1
    simp only [commutatorElement_def, map_mul, map_inv] at h2 ⊢
    calc π h * π (q ^ p)
        = (π (q ^ p) * π h * (π (q ^ p))⁻¹ * (π h)⁻¹)⁻¹ *
            (π (q ^ p) * π h) := by group
      _ = 1⁻¹ * (π (q ^ p) * π h) := by rw [h2]
      _ = π (q ^ p) * π h := by simp
  have htriv : ⁅π q ^ p, π g⁆ = 1 := by
    rw [commutatorElement_def, ← Subgroup.mem_center_iff.mp hqp_cent (π g)]
    group
  have hpow : π (⁅q, g⁆ ^ p) = 1 := by
    rw [map_pow, map_commutatorElement, ← commutatorElement_pow_left_of_mem_center hcomm_cent p,
      htriv]
  exact (QuotientGroup.eq_one_iff _).mp hpow

/-- **Small-Ball Torsion-Freeness Modulo `upperCentralSeries`**: in any group `Q` generated by `T`
equipped with a faithful subadditive norm `ν` satisfying commutator contraction and linear lower
growth on small powers, if `p ≥ 1`, `p * ρ ≤ δ / 2`, `cComm * ρ ≤ 1`, and `ν g < ρ` for `g ∈ T`,
then any `q ∈ upperCentralSeries Q (j + 1)` with `ν q < ρ` and `q ^ p ∈ upperCentralSeries Q j`
already lies in `upperCentralSeries Q j`. -/
theorem mem_upperCentralSeries_of_pow_mem_ball {Q : Type*} [Group Q]
    {T : Set Q} (hgen : Subgroup.closure T = ⊤)
    (ν : Q → ℝ) {δ cComm ρ : ℝ} (hδpos : 0 < δ) (hcComm : 0 ≤ cComm)
    (hν_nn : ∀ q, 0 ≤ ν q)
    (hν_zero : ∀ q, ν q = 0 ↔ q = 1)
    (hν_comm : ∀ q g, ν q < ρ → ν g < ρ → ν ⁅q, g⁆ ≤ cComm * ν q * ν g)
    (hν_pow : ∀ (q : Q) (k : ℕ),
      (k : ℝ) * ν q ≤ δ / 2 → (δ / 2) * (k : ℝ) * ν q ≤ ν (q ^ k))
    (hT : ∀ g ∈ T, ν g < ρ)
    {p : ℕ} (hp : 1 ≤ p) (hpρ : (p : ℝ) * ρ ≤ δ / 2) (hcρ : cComm * ρ ≤ 1) :
    ∀ j : ℕ, ∀ q ∈ upperCentralSeries Q (j + 1), ν q < ρ →
      q ^ p ∈ upperCentralSeries Q j → q ∈ upperCentralSeries Q j := by
  intro j
  induction j with
  | zero =>
    intro q _ hqρ hqp
    rw [upperCentralSeries_zero, Subgroup.mem_bot] at hqp ⊢
    have hmul : (p : ℝ) * ν q ≤ δ / 2 := by
      have h1 : (p : ℝ) * ν q ≤ (p : ℝ) * ρ :=
        mul_le_mul_of_nonneg_left (le_of_lt hqρ) (Nat.cast_nonneg p)
      linarith
    have hlo := hν_pow q p hmul
    rw [hqp, (hν_zero 1).mpr rfl] at hlo
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hprod_pos : 0 < (δ / 2) * (p : ℝ) := mul_pos (by linarith) hppos
    have hν0 : ν q = 0 := le_antisymm (by nlinarith) (hν_nn q)
    exact (hν_zero q).mp hν0
  | succ j ih =>
    intro q hq hqρ hqp
    rw [mem_upperCentralSeries_succ_iff_of_closure hgen]
    intro g hgT
    have hgρ : ν g < ρ := hT g hgT
    have hcomm_mem : ⁅q, g⁆ ∈ upperCentralSeries Q (j + 1) :=
      mem_upperCentralSeries_succ_iff.mp hq g
    have hcomm_pow : ⁅q, g⁆ ^ p ∈ upperCentralSeries Q j :=
      commutatorElement_pow_mem_upperCentralSeries hq hqp
    have hcomm_norm : ν ⁅q, g⁆ < ρ := by
      have h1 := hν_comm q g hqρ hgρ
      have h2 : cComm * ν q * ν g ≤ (cComm * ρ) * ν g := by
        have hle := mul_le_mul_of_nonneg_left (le_of_lt hqρ) hcComm
        exact mul_le_mul_of_nonneg_right hle (hν_nn g)
      have h3 : (cComm * ρ) * ν g ≤ 1 * ν g :=
        mul_le_mul_of_nonneg_right hcρ (hν_nn g)
      linarith
    exact ih ⁅q, g⁆ hcomm_mem hcomm_norm hcomm_pow

end UpperCentralAlgebra

/-! ### Finite-Step Nilpotency of Small Gleason Ball Quotients -/

section BallQuotientNilpotency

variable {seq : ApproxSeq} {M : LieQuotient seq} {S : LieSandwich M}

/-- Helper: in any `d`-dimensional vector space, any family of `d + 1` vectors has an index `k`
lying in the span of the strictly earlier vectors. -/
private lemma exists_mem_span_prev_of_finrank_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (X : Fin (d + 1) → E) :
    ∃ (k : Fin (d + 1)) (c : Fin k.val → ℝ),
      X k = ∑ i : Fin k.val, c i • X ⟨i.val, lt_trans i.isLt k.isLt⟩ := by
  by_contra hnone
  push Not at hnone
  have hind : ∀ m : ℕ, (hm : m ≤ d + 1) →
      LinearIndependent ℝ (fun i : Fin m ↦ X ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact linearIndependent_empty_type
    | succ m ih =>
      intro hm
      have hm' : m ≤ d + 1 := Nat.le_of_succ_le hm
      have hprev := ih hm'
      have hnotmem : X ⟨m, hm⟩ ∉
          Submodule.span ℝ (Set.range fun i : Fin m ↦ X ⟨i.val, lt_of_lt_of_le i.isLt hm'⟩) := by
        intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        exact hnone ⟨m, hm⟩ c hc.symm
      rw [linearIndependent_finSucc']
      exact ⟨hprev, hnotmem⟩
  have hli := hind (d + 1) le_rfl
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, hd] at hcard
  omega

/-- Helper: in `gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ`, the subset of elements with
quotient norm `< δ` is finite whenever `B` is finite and `hδ` holds. -/
private lemma finite_quotGleasonNorm_lt {G : Type*} [Group G] {B : Set G}
    (hBfin : B.Finite) (hBinv : B⁻¹ = B) {δ ρ : ℝ}
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B) :
    {q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ |
      quotGleasonNorm B hBinv ρ q < δ}.Finite := by
  let Ssub : Set (gleasonBallSubgroup B ρ) :=
    (Subtype.val : gleasonBallSubgroup B ρ → G) ⁻¹' B
  have hSfin : Ssub.Finite := hBfin.preimage Subtype.val_injective.injOn
  refine (hSfin.image (QuotientGroup.mk : gleasonBallSubgroup B ρ → _)).subset ?_
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨g, ?_, rfl⟩
  change gleasonNorm B g.val < δ at hq
  exact mem_of_gleasonNorm_lt hδ hq

/-- Helper: `gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ` is generated by the image of the
open ball `{g | gleasonNorm B g < ρ}`. -/
private lemma closure_quot_ball_eq_top {G : Type*} [Group G] {B : Set G}
    (hBinv : B⁻¹ = B) (ρ : ℝ) [(gleasonCoreIn B hBinv ρ).Normal] :
    Subgroup.closure
      {q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ |
        quotGleasonNorm B hBinv ρ q < ρ} = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hsub : Subgroup.closure (gleasonBall B ρ) ≤
      Subgroup.map (gleasonBallSubgroup B ρ).subtype
        ((Subgroup.closure {q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ |
          quotGleasonNorm B hBinv ρ q < ρ}).comap
          (QuotientGroup.mk' (gleasonCoreIn B hBinv ρ))) := by
    rw [Subgroup.closure_le]
    intro x hx
    refine ⟨⟨x, Subgroup.subset_closure hx⟩, ?_, rfl⟩
    exact Subgroup.subset_closure hx
  obtain ⟨y, hy, hyx⟩ := hsub g.property
  have hgy : y = g := Subtype.ext hyx
  rwa [← hgy]

/-- Helper: if `upperCentralSeries Q d ≠ ⊤` in the ball quotient `Q`, then there exist
minimal-norm witnesses `u : Fin (d + 1) → Q` with `u j ∈ Z_{j+1} \ Z_j` and monotone positive
norms `< ρ`. -/
private lemma exists_min_witnesses_of_not_nilpotent {G : Type*} [Group G] {B : Set G}
    (hBfin : B.Finite) (hBinv : B⁻¹ = B) {δ cComm ρ : ℝ}
    (hρδ : ρ ≤ δ) (hcρ : cComm * ρ < 1)
    [(gleasonCoreIn B hBinv ρ).Normal]
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B)
    (hcomm : ∀ g ∈ B, ∀ h ∈ B,
      gleasonNorm B (g * h * g⁻¹ * h⁻¹) ≤ cComm * gleasonNorm B g * gleasonNorm B h)
    {d : ℕ}
    (hnot : upperCentralSeries (gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) d ≠ ⊤) :
    ∃ u : Fin (d + 1) → (gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ),
      (∀ j, 0 < quotGleasonNorm B hBinv ρ (u j)) ∧
      (∀ j, quotGleasonNorm B hBinv ρ (u j) < ρ) ∧
      (∀ j, u j ∉ upperCentralSeries _ j.val) ∧
      (∀ j, u j ∈ upperCentralSeries _ (j.val + 1)) ∧
      (∀ i j : Fin (d + 1), i.val ≤ j.val →
        quotGleasonNorm B hBinv ρ (u i) ≤ quotGleasonNorm B hBinv ρ (u j)) ∧
      (∀ j : Fin (d + 1), ∀ q,
        quotGleasonNorm B hBinv ρ q < quotGleasonNorm B hBinv ρ (u j) →
        q ∈ upperCentralSeries _ j.val) := by
  let Q := gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ
  let ν : Q → ℝ := quotGleasonNorm B hBinv ρ
  let T : Set Q := {q : Q | ν q < ρ}
  have hgen : Subgroup.closure T = ⊤ := closure_quot_ball_eq_top hBinv ρ
  have hex_gen : ∃ s ∈ T, s ∉ upperCentralSeries Q d := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    exact hall
  obtain ⟨s₀, hs₀T, hs₀_not⟩ := hex_gen
  let W : Fin (d + 1) → Set Q := fun j ↦
    {q : Q | ν q < δ} \ (upperCentralSeries Q j.val : Set Q)
  have hW_fin : ∀ j, (W j).Finite := fun j ↦
    (finite_quotGleasonNorm_lt hBfin hBinv hδ).sdiff
  have hW_ne : ∀ j, (W j).Nonempty := fun j ↦ by
    refine ⟨s₀, lt_of_lt_of_le hs₀T hρδ, fun hmem ↦ hs₀_not ?_⟩
    exact upperCentralSeries_mono Q (Nat.le_of_lt_succ j.isLt) hmem
  have hmin : ∀ j, ∃ u ∈ W j, ∀ q ∈ W j, ν u ≤ ν q := fun j ↦
    Set.exists_min_image (W j) ν (hW_fin j) (hW_ne j)
  let u : Fin (d + 1) → Q := fun j ↦ (hmin j).choose
  have hu_mem : ∀ j, u j ∈ W j := fun j ↦ (hmin j).choose_spec.1
  have hu_min : ∀ j, ∀ q ∈ W j, ν (u j) ≤ ν q := fun j ↦ (hmin j).choose_spec.2
  have hu_lt_ρ : ∀ j, ν (u j) < ρ := fun j ↦ by
    have hs₀W : s₀ ∈ W j := ⟨lt_of_lt_of_le hs₀T hρδ, fun hmem ↦
      hs₀_not (upperCentralSeries_mono Q (Nat.le_of_lt_succ j.isLt) hmem)⟩
    exact lt_of_le_of_lt (hu_min j s₀ hs₀W) hs₀T
  have hu_pos : ∀ j, 0 < ν (u j) := fun j ↦ by
    refine lt_of_le_of_ne (quotGleasonNorm_nonneg _) (Ne.symm ?_)
    intro h0
    have h1 : u j = 1 := (quotGleasonNorm_eq_zero_iff (u j)).mp h0
    exact (hu_mem j).2 (h1 ▸ (upperCentralSeries Q j.val).one_mem)
  have hu_min_lt : ∀ j : Fin (d + 1), ∀ q : Q, ν q < ν (u j) →
      q ∈ upperCentralSeries Q j.val := fun j q hq ↦ by
    by_contra hnotmem
    have hqW : q ∈ W j := ⟨lt_trans hq (hu_mem j).1, hnotmem⟩
    linarith [hu_min j q hqW]
  have hu_succ : ∀ j, u j ∈ upperCentralSeries Q (j.val + 1) := fun j ↦ by
    rw [mem_upperCentralSeries_succ_iff_of_closure hgen]
    intro g hgT
    refine hu_min_lt j ⁅u j, g⁆ ?_
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (u j)
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective g
    have hpos_a : 0 < ν (QuotientGroup.mk a) := ha ▸ hu_pos j
    have hlt_a : ν (QuotientGroup.mk a) < ρ := ha ▸ hu_lt_ρ j
    have hlt_b : ν (QuotientGroup.mk b) < ρ := hb ▸ hgT
    rw [← ha, ← hb]
    have ha_lt : gleasonNorm B a.val < ρ := by
      simpa only [ν, quotGleasonNorm_mk] using hlt_a
    have hb_lt : gleasonNorm B b.val < ρ := by
      simpa only [ν, quotGleasonNorm_mk] using hlt_b
    have haB : a.val ∈ B := mem_of_gleasonNorm_lt hδ (lt_of_lt_of_le ha_lt hρδ)
    have hbB : b.val ∈ B := mem_of_gleasonNorm_lt hδ (lt_of_lt_of_le hb_lt hρδ)
    have hcomm_q : ν ⁅(QuotientGroup.mk a : Q), (QuotientGroup.mk b : Q)⁆ ≤
        cComm * ν (QuotientGroup.mk a) * ν (QuotientGroup.mk b) := by
      have heq : ⁅(QuotientGroup.mk a : Q), (QuotientGroup.mk b : Q)⁆ =
          QuotientGroup.mk ⁅a, b⁆ := rfl
      rw [heq]
      dsimp only [ν]
      rw [quotGleasonNorm_mk, quotGleasonNorm_mk, quotGleasonNorm_mk]
      exact hcomm a.val haB b.val hbB
    have h1 : cComm * ν (QuotientGroup.mk a) * ν (QuotientGroup.mk b) ≤
        cComm * ν (QuotientGroup.mk a) * ρ := by
      have hc_nn : 0 ≤ cComm := by
        by_contra hcneg
        push Not at hcneg
        have hle := hcomm a.val haB a.val haB
        have hcomm_aa : a.val * a.val * a.val⁻¹ * a.val⁻¹ = 1 := by group
        rw [hcomm_aa, gleasonNorm_one] at hle
        have hpos_ga : 0 < gleasonNorm B a.val := by
          simpa only [ν, quotGleasonNorm_mk] using hpos_a
        nlinarith [mul_pos hpos_ga hpos_ga]
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt_b)
        (mul_nonneg hc_nn (quotGleasonNorm_nonneg _))
    have h2 : cComm * ν (QuotientGroup.mk a) * ρ < ν (QuotientGroup.mk a) := by
      nlinarith
    linarith
  have hu_mono : ∀ i j : Fin (d + 1), i.val ≤ j.val → ν (u i) ≤ ν (u j) := fun i j hij ↦ by
    refine hu_min i (u j) ⟨(hu_mem j).1, fun hmem ↦ (hu_mem j).2 ?_⟩
    exact upperCentralSeries_mono Q hij hmem
  exact ⟨u, hu_pos, hu_lt_ρ, fun j ↦ (hu_mem j).2, hu_succ, hu_mono, hu_min_lt⟩

/-- **Finite-Step Nilpotency of Small Gleason Ball Quotients**: there exists a uniform radius
`0 < ρ ≤ F.δ` such that almost everywhere along `ultraFilter`, the quotient
`gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ` is nilpotent of step at most
`Module.finrank ℝ (LieSpace M.D)`. -/
theorem FiniteGleasonFrame.exists_nilpotent_ballQuotient (F : FiniteGleasonFrame S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ F.δ ∧
      ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal],
          IsNilpotentOfStep
            (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)
            (Module.finrank ℝ (LieSpace M.D)) := by
  set d : ℕ := Module.finrank ℝ (LieSpace M.D)
  by_contra hnone
  push Not at hnone
  let rad : ℕ → ℝ := fun k ↦ min (F.δ / 2) (1 / ((k + 1 : ℕ) : ℝ))
  have hrad_pos : ∀ k, 0 < rad k := fun k ↦
    lt_min (by linarith [F.δ_pos]) (by positivity)
  have hrad_le : ∀ k, rad k ≤ F.δ := fun k ↦
    le_trans (min_le_left _ _) (by linarith [F.δ_pos])
  let P : ℕ → ℕ → Prop := fun k n ↦
    ∃ (hBinv : (S.B n)⁻¹ = S.B n) (hN : (gleasonCoreIn (S.B n) hBinv (rad k)).Normal),
      let _ := hN
      ¬ IsNilpotentOfStep
          (gleasonBallSubgroup (S.B n) (rad k) ⧸ gleasonCoreIn (S.B n) hBinv (rad k)) d
  have hP : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), P k n :=
    fun k ↦ hnone (rad k) (hrad_pos k) (hrad_le k)
  obtain ⟨idx, hidx_ge, hidx_P⟩ := exists_ultraFilter_diag hP
  let ρn : ℕ → ℝ := fun n ↦ rad (idx n)
  have hρn_lim : Tendsto ρn (ultraFilter : Filter ℕ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine (hidx_ge k).mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (hrad_pos _)]
    have h1 : ρn n ≤ 1 / ((idx n + 1 : ℕ) : ℝ) := min_le_right _ _
    have h2 : (1 : ℝ) / ((idx n + 1 : ℕ) : ℝ) < ε := by
      have hpos1 : (0 : ℝ) < ((idx n + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos1]
      have h3 : 1 < ε * (k : ℝ) := (div_lt_iff₀ hε).mp hk |>.trans_eq (mul_comm _ _)
      have h4 : (k : ℝ) ≤ ((idx n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hn
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hgood : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (S.B n).Finite ∧ (1 : seq.G n) ∈ S.B n ∧ (S.B n)⁻¹ = S.B n ∧
      (∀ L : List (seq.G n), (L.map (escapeNorm (S.B n))).sum < F.δ → L.prod ∈ S.B n) ∧
      (∀ g ∈ S.B n, ∀ h ∈ S.B n,
        gleasonNorm (S.B n) (g * h * g⁻¹ * h⁻¹) ≤
          F.cComm * gleasonNorm (S.B n) g * gleasonNorm (S.B n) h) ∧
      F.cComm * ρn n < 1 ∧ P (idx n) n := by
    have hc_small : ∀ᶠ n in (ultraFilter : Filter ℕ), F.cComm * ρn n < 1 := by
      have hlt := (Metric.tendsto_nhds.mp hρn_lim) (1 / F.cComm) (div_pos one_pos F.cComm_pos)
      refine hlt.mono fun n hn ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos (hrad_pos _)] at hn
      have hmul := mul_lt_mul_of_pos_left hn F.cComm_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt F.cComm_pos)] at hmul
    exact (S.B_props.and (F.escape_sum.and (F.comm_le.and (hc_small.and hidx_P)))).mono
      fun n ⟨⟨hfin, h1B, hinv⟩, hδn, hcommn, hcn, hPn⟩ ↦
        ⟨hfin, h1B, hinv, hδn, hcommn, hcn, hPn⟩
  -- Extract minimal witnesses `u j` and lifts `x j n ∈ gleasonBallSubgroup (S.B n) (ρn n)` a.e.
  have hwit : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ (hBinv : (S.B n)⁻¹ = S.B n) (hN : (gleasonCoreIn (S.B n) hBinv (ρn n)).Normal),
      ∃ (x : Fin (d + 1) → gleasonBallSubgroup (S.B n) (ρn n)),
        (∀ j, 0 < gleasonNorm (S.B n) (x j).val) ∧
        (∀ j, gleasonNorm (S.B n) (x j).val < ρn n) ∧
        (∀ j, (QuotientGroup.mk (x j) :
            gleasonBallSubgroup (S.B n) (ρn n) ⧸ gleasonCoreIn (S.B n) hBinv (ρn n)) ∉
            upperCentralSeries _ j.val) ∧
        (∀ j, (QuotientGroup.mk (x j) :
            gleasonBallSubgroup (S.B n) (ρn n) ⧸ gleasonCoreIn (S.B n) hBinv (ρn n)) ∈
            upperCentralSeries _ (j.val + 1)) ∧
        (∀ i j : Fin (d + 1), i.val ≤ j.val →
          gleasonNorm (S.B n) (x i).val ≤ gleasonNorm (S.B n) (x j).val) ∧
        (∀ j : Fin (d + 1), ∀ q :
            gleasonBallSubgroup (S.B n) (ρn n) ⧸ gleasonCoreIn (S.B n) hBinv (ρn n),
          quotGleasonNorm (S.B n) hBinv (ρn n) q < gleasonNorm (S.B n) (x j).val →
          q ∈ upperCentralSeries _ j.val) := by
    refine hgood.mono fun n ⟨hfin, _, _, hδn, hcommn, hcn, hBinv, hN, hnot⟩ ↦ ?_
    let _ := hN
    have hnot_uc : upperCentralSeries
        (gleasonBallSubgroup (S.B n) (ρn n) ⧸
          gleasonCoreIn (S.B n) hBinv (ρn n)) d ≠ ⊤ := by
      intro htop
      exact hnot ((isNilpotentOfStep_iff_upperCentralSeries_eq_top _ d).mpr htop)
    obtain ⟨u, hpos, hlt, hnotmem, hsucc, hmono, hmin⟩ :=
      exists_min_witnesses_of_not_nilpotent hfin hBinv (hrad_le (idx n)) hcn hδn hcommn hnot_uc
    let x : Fin (d + 1) → gleasonBallSubgroup (S.B n) (ρn n) :=
      fun j ↦ (QuotientGroup.mk_surjective (u j)).choose
    have hx_mk : ∀ j, QuotientGroup.mk (x j) = u j :=
      fun j ↦ (QuotientGroup.mk_surjective (u j)).choose_spec
    refine ⟨hBinv, hN, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; rw [← quotGleasonNorm_mk (B := S.B n) (hBinv := hBinv) (ρ := ρn n), hx_mk j]
      exact hpos j
    · intro j; rw [← quotGleasonNorm_mk (B := S.B n) (hBinv := hBinv) (ρ := ρn n), hx_mk j]
      exact hlt j
    · intro j; rw [hx_mk j]; exact hnotmem j
    · intro j; rw [hx_mk j]; exact hsucc j
    · intro i j hij
      rw [← quotGleasonNorm_mk (B := S.B n) (hBinv := hBinv) (ρ := ρn n),
        ← quotGleasonNorm_mk (B := S.B n) (hBinv := hBinv) (ρ := ρn n), hx_mk i, hx_mk j]
      exact hmono i j hij
    · intro j q hq
      rw [← quotGleasonNorm_mk (B := S.B n) (hBinv := hBinv) (ρ := ρn n), hx_mk j] at hq
      exact hmin j q hq
  classical
  let xseq : Fin (d + 1) → ∀ n, seq.G n := fun j n ↦
    if h : ∃ (hBinv : (S.B n)⁻¹ = S.B n) (hN : (gleasonCoreIn (S.B n) hBinv (ρn n)).Normal),
      ∃ (x : Fin (d + 1) → gleasonBallSubgroup (S.B n) (ρn n)),
        (∀ j, 0 < gleasonNorm (S.B n) (x j).val) ∧
        (∀ j, gleasonNorm (S.B n) (x j).val < ρn n) ∧
        (∀ j, (QuotientGroup.mk (x j) :
            gleasonBallSubgroup (S.B n) (ρn n) ⧸ gleasonCoreIn (S.B n) hBinv (ρn n)) ∉
            upperCentralSeries _ j.val) ∧
        (∀ j, (QuotientGroup.mk (x j) :
            gleasonBallSubgroup (S.B n) (ρn n) ⧸ gleasonCoreIn (S.B n) hBinv (ρn n)) ∈
            upperCentralSeries _ (j.val + 1)) ∧
        (∀ i j : Fin (d + 1), i.val ≤ j.val →
          gleasonNorm (S.B n) (x i).val ≤ gleasonNorm (S.B n) (x j).val) ∧
        (∀ j : Fin (d + 1), ∀ q :
            gleasonBallSubgroup (S.B n) (ρn n) ⧸ gleasonCoreIn (S.B n) hBinv (ρn n),
          quotGleasonNorm (S.B n) hBinv (ρn n) q < gleasonNorm (S.B n) (x j).val →
          q ∈ upperCentralSeries _ j.val)
    then (h.choose_spec.choose_spec.choose j).val
    else 1
  have hx_pos : ∀ j, ∀ᶠ n in (ultraFilter : Filter ℕ), 0 < gleasonNorm (S.B n) (xseq j n) :=
    fun j ↦ hwit.mono fun n hn ↦ by
      simp only [xseq, dite_eq_left hn]
      exact hn.choose_spec.choose_spec.choose_spec.1 j
  have hx_lim : ∀ j, Tendsto (fun n ↦ gleasonNorm (S.B n) (xseq j n))
      (ultraFilter : Filter ℕ) (𝓝 0) := fun j ↦ by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hlt := (Metric.tendsto_nhds.mp hρn_lim) ε hε
    refine (hwit.and hlt).mono fun n ⟨hn, hρlt⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (hrad_pos _)] at hρlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)]
    simp only [xseq, dite_eq_left hn]
    exact lt_trans (hn.choose_spec.choose_spec.choose_spec.2.1 j) hρlt
  have hx_ord : ∀ i j : Fin (d + 1), i.val ≤ j.val → ∀ᶠ n in (ultraFilter : Filter ℕ),
      gleasonNorm (S.B n) (xseq i n) ≤ 1 * gleasonNorm (S.B n) (xseq j n) := fun i j hij ↦
    hwit.mono fun n hn ↦ by
      simp only [xseq, dite_eq_left hn, one_mul]
      exact hn.choose_spec.choose_spec.choose_spec.2.2.2.2.1 i j hij
  -- Rescale the `d + 1` infinitesimal witnesses to nonzero vectors in `LieSpace M.D`.
  have hres : ∀ j : Fin (d + 1), ∃ X : LieSpace M.D, X ≠ 0 ∧
      Tendsto (fun n ↦ ((⌊(F.δ / 2) / gleasonNorm (S.B n) (xseq j n)⌋₊ : ℕ) : ℝ))
        (ultraFilter : Filter ℕ) atTop ∧
      ∀ t : ℝ, ∃ g : M.liftSubgroup,
        UltraGroup.mk (fun n ↦
          xseq j n ^
            ⌊t * ((⌊(F.δ / 2) / gleasonNorm (S.B n) (xseq j n)⌋₊ : ℕ) : ℝ)⌋) =
          g.val.val ∧
        M.projL g = LieSpace.exp (t • X) := fun j ↦
    F.exists_oneParam_of_gleasonNorm_tendsto_zero (hx_pos j) (hx_lim j)
  let X : Fin (d + 1) → LieSpace M.D := fun j ↦ (hres j).choose
  obtain ⟨k, c, hdep⟩ := exists_mem_span_prev_of_finrank_lt (d := d) rfl X
  let uSub : Fin k.val → ∀ n, seq.G n := fun i ↦ xseq ⟨i.val, lt_trans i.isLt k.isLt⟩
  let XSub : Fin k.val → LieSpace M.D := fun i ↦ X ⟨i.val, lt_trans i.isLt k.isLt⟩
  obtain ⟨p, q, hp1, -, hsmall⟩ := F.exists_small_word_of_linearDep (u := uSub) (v := xseq k)
    (X := XSub) (Y := X k) (c := c) (Cord := 1) zero_lt_one
    (fun i ↦ hx_pos ⟨i.val, lt_trans i.isLt k.isLt⟩)
    (fun i ↦ hx_lim ⟨i.val, lt_trans i.isLt k.isLt⟩)
    (fun i ↦ (hres ⟨i.val, lt_trans i.isLt k.isLt⟩).choose_spec.2.2)
    (hx_pos k) (hx_lim k) (hres k).choose_spec.2.2
    (fun i ↦ hx_ord ⟨i.val, lt_trans i.isLt k.isLt⟩ k (le_of_lt i.isLt))
    hdep (ε := 1 / 2) (by norm_num)
  -- For large `n` where `p * ρn n ≤ F.δ / 2`, the small word forces `xseq k n ∈ Z_k`.
  have hp_small : ∀ᶠ n in (ultraFilter : Filter ℕ), (p : ℝ) * ρn n ≤ F.δ / 2 := by
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    have hlt := (Metric.tendsto_nhds.mp hρn_lim) ((F.δ / 2) / (p : ℝ))
      (div_pos (by linarith [F.δ_pos]) hppos)
    refine hlt.mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (hrad_pos _)] at hn
    have hmul := mul_lt_mul_of_pos_left hn hppos
    rw [mul_div_cancel₀ _ (ne_of_gt hppos)] at hmul
    exact le_of_lt hmul
  have hcontra : ∀ᶠ n in (ultraFilter : Filter ℕ), False := by
    refine (hgood.and (hwit.and (hsmall.and hp_small))).mono
      fun n ⟨⟨_, h1B, _, hδn, hcommn, hcn, _⟩, hn, hsm, hpρn⟩ ↦ ?_
    let hBinv := hn.choose
    let hN := hn.choose_spec.choose
    let _ := hN
    let x := hn.choose_spec.choose_spec.choose
    have hx_spec := hn.choose_spec.choose_spec.choose_spec
    let Q := gleasonBallSubgroup (S.B n) (ρn n) ⧸ gleasonCoreIn (S.B n) hBinv (ρn n)
    let uq : Fin (d + 1) → Q := fun j ↦ QuotientGroup.mk (x j)
    let prodG : gleasonBallSubgroup (S.B n) (ρn n) :=
      (List.ofFn fun i : Fin k.val ↦ x ⟨i.val, lt_trans i.isLt k.isLt⟩ ^ (-q i n)).prod
    let wordG : gleasonBallSubgroup (S.B n) (ρn n) := x k ^ p * prodG
    have hword_val : wordG.val =
        xseq k n ^ p * (List.ofFn fun i : Fin k.val ↦ uSub i n ^ (-q i n)).prod := by
      have hx_eq : ∀ j, xseq j n = (x j).val := fun j ↦ by
        simp only [xseq, dite_eq_left hn]; rfl
      have hprod_val : prodG.val =
          (List.ofFn fun i : Fin k.val ↦ (x ⟨i.val, lt_trans i.isLt k.isLt⟩).val ^
          (-q i n)).prod := by
        dsimp only [prodG]
        simp [Function.comp_def]
      change (x k ^ p).val * prodG.val = _
      rw [Subgroup.coe_pow, hprod_val, hx_eq k]
      refine congrArg (_ * ·) (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_)))
      dsimp only [uSub]
      rw [hx_eq]
    have hword_lt : quotGleasonNorm (S.B n) hBinv (ρn n) (QuotientGroup.mk wordG) <
        gleasonNorm (S.B n) (x k).val := by
      rw [quotGleasonNorm_mk, hword_val]
      have hx_eq_k : xseq k n = (x k).val := by simp only [xseq, dite_eq_left hn]; rfl
      rw [hx_eq_k] at hsm ⊢
      linarith [hx_spec.1 k]
    have hword_mem : QuotientGroup.mk wordG ∈ upperCentralSeries Q k.val :=
      hx_spec.2.2.2.2.2 k (QuotientGroup.mk wordG) hword_lt
    have hprod_mem : QuotientGroup.mk prodG ∈ upperCentralSeries Q k.val := by
      have hmk : QuotientGroup.mk prodG =
          (List.ofFn fun i : Fin k.val ↦ uq ⟨i.val, lt_trans i.isLt k.isLt⟩ ^ (-q i n)).prod := by
        dsimp only [prodG, uq]
        have hmap := map_list_prod (QuotientGroup.mk' (gleasonCoreIn (S.B n) hBinv (ρn n)))
          (List.ofFn fun i : Fin k.val ↦ x ⟨i.val, lt_trans i.isLt k.isLt⟩ ^ (-q i n))
        rw [List.map_ofFn] at hmap
        simpa [Function.comp_def] using hmap
      rw [hmk]
      refine (upperCentralSeries Q k.val).list_prod_mem fun y hy ↦ ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      have hui : uq ⟨i.val, lt_trans i.isLt k.isLt⟩ ∈ upperCentralSeries Q k.val :=
        upperCentralSeries_mono Q (Nat.succ_le_of_lt i.isLt)
          (hx_spec.2.2.2.1 ⟨i.val, lt_trans i.isLt k.isLt⟩)
      exact (upperCentralSeries Q k.val).zpow_mem hui (-q i n)
    have hpow_mem : uq k ^ p ∈ upperCentralSeries Q k.val := by
      have hmul_eq : QuotientGroup.mk wordG = uq k ^ p * QuotientGroup.mk prodG := by
        change QuotientGroup.mk (x k ^ p * prodG) = _
        rfl
      have heq : uq k ^ p = QuotientGroup.mk wordG * (QuotientGroup.mk prodG)⁻¹ := by
        rw [hmul_eq, mul_inv_cancel_right]
      rw [heq]
      exact (upperCentralSeries Q k.val).mul_mem hword_mem
        ((upperCentralSeries Q k.val).inv_mem hprod_mem)
    have huk_mem : uq k ∈ upperCentralSeries Q k.val := by
      refine mem_upperCentralSeries_of_pow_mem_ball
        (closure_quot_ball_eq_top hBinv (ρn n))
        (quotGleasonNorm (S.B n) hBinv (ρn n))
        F.δ_pos (le_of_lt F.cComm_pos)
        quotGleasonNorm_nonneg quotGleasonNorm_eq_zero_iff
        (fun q₁ q₂ hq₁ hq₂ ↦ by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
          have haB : a.val ∈ S.B n :=
            mem_of_gleasonNorm_lt hδn (lt_of_lt_of_le hq₁ (hrad_le (idx n)))
          have hbB : b.val ∈ S.B n :=
            mem_of_gleasonNorm_lt hδn (lt_of_lt_of_le hq₂ (hrad_le (idx n)))
          exact hcommn a.val haB b.val hbB)
        (fun q₁ m hm ↦ by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
          change (F.δ / 2) * (m : ℝ) * gleasonNorm (S.B n) a.val ≤ gleasonNorm (S.B n) (a.val ^ m)
          exact gleasonNorm_pow_ge_of_escape_sum h1B hδn hm)
        (fun _ hg ↦ hg) hp1 hpρn (le_of_lt hcn) k.val (uq k)
        (hx_spec.2.2.2.1 k) (hx_spec.2.1 k) hpow_mem
    exact hx_spec.2.2.1 k huk_mem
  have hemp : (∅ : Set ℕ) ∈ (ultraFilter : Filter ℕ) :=
    Filter.mem_of_superset hcontra fun _ h ↦ h.elim
  exact Filter.empty_notMem _ hemp

/-- Equivalent formulation without `hBinv`/`Normal`: for a uniform `0 < ρ ≤ F.δ`, every
element of `lowerCentralSeriesOne (gleasonBallSubgroup (S.B n) ρ) (d + 1)` has zero Gleason
norm a.e. -/
theorem FiniteGleasonFrame.exists_lowerCentralSeriesOne_gleasonNorm_eq_zero
    (F : FiniteGleasonFrame S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ F.δ ∧
      ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ g ∈ lowerCentralSeriesOne (gleasonBallSubgroup (S.B n) ρ)
          (Module.finrank ℝ (LieSpace M.D) + 1),
          gleasonNorm (S.B n) g.val = 0 := by
  obtain ⟨ρ, hρpos, hρδ, hnil⟩ := F.exists_nilpotent_ballQuotient
  refine ⟨ρ, hρpos, hρδ, ?_⟩
  refine (S.B_props.and (F.escape_sum.and (F.conj_le.and hnil))).mono
    fun n ⟨⟨_, _, hBinv⟩, hδn, hconjn, hniln⟩ ↦ ?_
  let _ : (gleasonCoreIn (S.B n) hBinv ρ).Normal :=
    normal_gleasonCoreIn hρδ hδn hconjn
  have hstep := hniln hBinv
  rw [isNilpotentOfStep_iff] at hstep
  intro g hg
  have hmap := map_lowerCentralSeriesOne_eq_of_surjective
    (QuotientGroup.mk'_surjective (gleasonCoreIn (S.B n) hBinv ρ))
    (Module.finrank ℝ (LieSpace M.D) + 1)
  have h1 : QuotientGroup.mk' (gleasonCoreIn (S.B n) hBinv ρ) g = 1 := by
    have hmem : QuotientGroup.mk' (gleasonCoreIn (S.B n) hBinv ρ) g ∈
        lowerCentralSeriesOne
          (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ)
          (Module.finrank ℝ (LieSpace M.D) + 1) := by
      rw [← hmap]; exact ⟨g, hg, rfl⟩
    rw [hstep, Subgroup.mem_bot] at hmem
    exact hmem
  exact (QuotientGroup.eq_one_iff g).mp h1

/-! ### Nilpotency of the Connected Lie Model `M.L` -/

/-- **Nilpotency of the Connected Lie Model**: `M.L` is nilpotent of step at most
`Module.finrank ℝ (LieSpace M.D)`. -/
theorem FiniteGleasonFrame.isNilpotentOfStep_L (F : FiniteGleasonFrame S) :
    IsNilpotentOfStep M.L (Module.finrank ℝ (LieSpace M.D)) := by
  set d : ℕ := Module.finrank ℝ (LieSpace M.D)
  obtain ⟨ρ, hρpos, _, hzero⟩ := F.exists_lowerCentralSeriesOne_gleasonNorm_eq_zero
  obtain ⟨rIn, hrIn_pos, hgle_exp⟩ := S.exists_gleasonNorm_le_of_projL_eq_exp
  -- Elements of `M.L` admitting a lift inside `gleasonBall (S.B n) ρ` form a neighborhood of `1`.
  let W₀ : Set M.L := {y : M.L |
    ∃ (g : M.liftSubgroup) (x : ∀ n, seq.G n),
      UltraGroup.mk x = g.val.val ∧ M.projL g = y ∧
      ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (x n) < ρ}
  have hW₀_nhds : W₀ ∈ 𝓝 (1 : M.L) := by
    obtain ⟨r₁, logL, hr₁_pos, -, -, -, -, -, hlog_exp, -, -, -⟩ :=
      LieSpace.exists_exp_localHomeomorph M.D
    let R : ℝ := min r₁ ((ρ / 2) * rIn)
    have hRpos : 0 < R := lt_min hr₁_pos (mul_pos (by linarith) hrIn_pos)
    have hR_le : R / 2 ≤ r₁ := by
      have h1 : R ≤ r₁ := min_le_left _ _
      linarith
    have hR_inj : Set.InjOn (LieSpace.exp : LieSpace M.D → M.L)
        (Metric.closedBall (0 : LieSpace M.D) (R / 2)) := by
      intro x hx y hy hxy
      have hx1 : x ∈ Metric.closedBall (0 : LieSpace M.D) r₁ :=
        Metric.closedBall_subset_closedBall hR_le hx
      have hy1 : y ∈ Metric.closedBall (0 : LieSpace M.D) r₁ :=
        Metric.closedBall_subset_closedBall hR_le hy
      rw [← hlog_exp x hx1, ← hlog_exp y hy1, hxy]
    refine Filter.mem_of_superset (LieSpace.exp_closedBall_mem_nhds M.D (r := R / 2)
      (by linarith) hR_inj) ?_
    rintro y ⟨Z, hZball, rfl⟩
    have hZlt : ‖Z‖ < R := by
      rw [Metric.mem_closedBall, dist_zero_right] at hZball; linarith
    obtain ⟨g, hg⟩ := M.projL_surjective (LieSpace.exp Z)
    obtain ⟨x, hx⟩ := Quotient.exists_rep g.val.val
    have hgle := hgle_exp g x hx Z hg R hRpos hZlt
    refine ⟨g, x, hx, hg, hgle.mono fun n hn ↦ ?_⟩
    have hRle : R / rIn ≤ ρ / 2 := by
      rw [div_le_iff₀ hrIn_pos]
      exact min_le_right _ _
    linarith
  -- Since `M.L` is connected, `W₀` generates `M.L`.
  have hgen : Subgroup.closure W₀ = ⊤ := by
    have hopen : IsOpen (Subgroup.closure W₀ : Set M.L) :=
      Subgroup.isOpen_of_mem_nhds (Subgroup.closure W₀)
        (Filter.mem_of_superset hW₀_nhds Subgroup.subset_closure)
    have hclopen : IsClopen (Subgroup.closure W₀ : Set M.L) :=
      ⟨Subgroup.isClosed_of_isOpen (Subgroup.closure W₀) hopen, hopen⟩
    have huniv := isClopen_iff.mp hclopen
    rcases huniv with hemp | hall
    · exfalso
      have h1 : (1 : M.L) ∈ (Subgroup.closure W₀ : Set M.L) := (Subgroup.closure W₀).one_mem
      rw [hemp] at h1
      exact h1
    · rw [eq_top_iff]
      intro y _
      change y ∈ (Subgroup.closure W₀ : Set M.L)
      rw [hall]
      trivial
  -- Every `y ∈ M.L` lifts into `gleasonBallSubgroup (S.B n) ρ` a.e.
  have hlift_all : ∀ y : M.L, ∃ (g : M.liftSubgroup) (x : ∀ n, seq.G n),
      UltraGroup.mk x = g.val.val ∧ M.projL g = y ∧
      ∀ᶠ n in (ultraFilter : Filter ℕ), x n ∈ gleasonBallSubgroup (S.B n) ρ := by
    intro y
    have hy : y ∈ Subgroup.closure W₀ := by rw [hgen]; trivial
    refine Subgroup.closure_induction
      (p := fun y _ ↦ ∃ (g : M.liftSubgroup) (x : ∀ n, seq.G n),
        UltraGroup.mk x = g.val.val ∧ M.projL g = y ∧
        ∀ᶠ n in (ultraFilter : Filter ℕ), x n ∈ gleasonBallSubgroup (S.B n) ρ)
      ?_ ?_ ?_ ?_ hy
    · rintro y ⟨g, x, hxg, hgy, hxn⟩
      exact ⟨g, x, hxg, hgy, hxn.mono fun n hn ↦ Subgroup.subset_closure hn⟩
    · refine ⟨1, fun _ ↦ 1, rfl, map_one M.projL,
        Filter.Eventually.of_forall fun _ ↦ (gleasonBallSubgroup _ _).one_mem⟩
    · rintro a b _ _ ⟨ga, xa, hxa, hga, hna⟩ ⟨gb, xb, hxb, hgb, hnb⟩
      refine ⟨ga * gb, fun n ↦ xa n * xb n, ?_, by rw [map_mul, hga, hgb],
        (hna.and hnb).mono fun n ⟨h1, h2⟩ ↦ (gleasonBallSubgroup _ _).mul_mem h1 h2⟩
      change UltraGroup.mk (fun n ↦ xa n * xb n) = ga.val.val * gb.val.val
      rw [← hxa, ← hxb]; rfl
    · rintro a _ ⟨ga, xa, hxa, hga, hna⟩
      refine ⟨ga⁻¹, fun n ↦ (xa n)⁻¹, ?_, by rw [map_inv, hga],
        hna.mono fun n h1 ↦ (gleasonBallSubgroup _ _).inv_mem h1⟩
      change UltraGroup.mk (fun n ↦ (xa n)⁻¹) = ga.val.val⁻¹
      rw [← hxa]; rfl
  -- By induction on `k ≥ 1`, every element of `lowerCentralSeriesOne M.L k` lifts into
  -- `lowerCentralSeriesOne (gleasonBallSubgroup (S.B n) ρ) k` a.e.
  have hlift_lcs : ∀ k : ℕ, 1 ≤ k → ∀ y ∈ lowerCentralSeriesOne M.L k,
      ∃ (g : M.liftSubgroup) (x : ∀ n, seq.G n),
        UltraGroup.mk x = g.val.val ∧ M.projL g = y ∧
        ∀ᶠ n in (ultraFilter : Filter ℕ),
          ∃ h ∈ lowerCentralSeriesOne (gleasonBallSubgroup (S.B n) ρ) k, h.val = x n := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      rcases k with _ | k
      · intro y _
        obtain ⟨g, x, hxg, hgy, hxn⟩ := hlift_all y
        refine ⟨g, x, hxg, hgy, hxn.mono fun n hn ↦ ?_⟩
        exact ⟨⟨x n, hn⟩, mem_lowerCentralSeriesOne_one _, rfl⟩
      · intro y hy
        rw [lowerCentralSeriesOne_succ_eq_commutator M.L (Nat.succ_pos k)] at hy
        rw [Subgroup.commutator_def] at hy
        refine Subgroup.closure_induction
          (p := fun y _ ↦ ∃ (g : M.liftSubgroup) (x : ∀ n, seq.G n),
            UltraGroup.mk x = g.val.val ∧ M.projL g = y ∧
            ∀ᶠ n in (ultraFilter : Filter ℕ),
              ∃ h ∈ lowerCentralSeriesOne (gleasonBallSubgroup (S.B n) ρ) (k + 2), h.val = x n)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨a, ha, b, -, rfl⟩
          obtain ⟨ga, xa, hxa, hga, hna⟩ := ih (Nat.succ_pos k) a ha
          obtain ⟨gb, xb, hxb, hgb, hnb⟩ := hlift_all b
          refine ⟨⁅ga, gb⁆, fun n ↦ ⁅xa n, xb n⁆, ?_,
            by rw [map_commutatorElement, hga, hgb], ?_⟩
          · change UltraGroup.mk (fun n ↦ xa n * xb n * (xa n)⁻¹ * (xb n)⁻¹) =
              ga.val.val * gb.val.val * ga.val.val⁻¹ * gb.val.val⁻¹
            rw [← hxa, ← hxb]; rfl
          · refine (hna.and hnb).mono fun n ⟨⟨ha', hha', hha_eq⟩, hbn⟩ ↦ ?_
            refine ⟨⁅ha', ⟨xb n, hbn⟩⁆, ?_, by
              simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, hha_eq]⟩
            rw [lowerCentralSeriesOne_succ_eq_commutator _ (Nat.succ_pos k)]
            exact Subgroup.commutator_mem_commutator hha' (Subgroup.mem_top _)
        · refine ⟨1, fun _ ↦ 1, rfl, map_one M.projL, Filter.Eventually.of_forall fun _ ↦
            ⟨1, (lowerCentralSeriesOne _ _).one_mem, rfl⟩⟩
        · rintro a b _ _ ⟨ga, xa, hxa, hga, hna⟩ ⟨gb, xb, hxb, hgb, hnb⟩
          refine ⟨ga * gb, fun n ↦ xa n * xb n, ?_, by rw [map_mul, hga, hgb],
            (hna.and hnb).mono fun n ⟨⟨ha', hha', hea⟩, ⟨hb', hhb', heb⟩⟩ ↦
              ⟨ha' * hb', (lowerCentralSeriesOne _ _).mul_mem hha' hhb', by simp [hea, heb]⟩⟩
          change UltraGroup.mk (fun n ↦ xa n * xb n) = ga.val.val * gb.val.val
          rw [← hxa, ← hxb]; rfl
        · rintro a _ ⟨ga, xa, hxa, hga, hna⟩
          refine ⟨ga⁻¹, fun n ↦ (xa n)⁻¹, ?_, by rw [map_inv, hga],
            hna.mono fun n ⟨ha', hha', hea⟩ ↦
              ⟨ha'⁻¹, (lowerCentralSeriesOne _ _).inv_mem hha', by simp [hea]⟩⟩
          change UltraGroup.mk (fun n ↦ (xa n)⁻¹) = ga.val.val⁻¹
          rw [← hxa]; rfl
  -- Conclude `lowerCentralSeriesOne M.L (d + 1) = ⊥`.
  rw [isNilpotentOfStep_iff, Subgroup.eq_bot_iff_forall]
  intro y hy
  obtain ⟨g, x, hxg, hgy, hxn⟩ := hlift_lcs (d + 1) (Nat.succ_pos d) y hy
  have hgn0 : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S.B n) (x n) = 0 :=
    (hzero.and hxn).mono fun n ⟨hzn, h, hh, hheq⟩ ↦ hheq ▸ hzn h hh
  have hlim0 : Tendsto (fun n ↦ gleasonNorm (S.B n) (x n)) (ultraFilter : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.congr' (hgn0.mono fun _ hn ↦ hn.symm)
  obtain ⟨g', hxg', hg'1⟩ := F.tendsto_gleasonNorm_zero_iff_projL_eq_one.mp hlim0
  have hgg' : g = g' := Subtype.ext (Subtype.ext (hxg.symm.trans hxg'))
  rw [← hgy, hgg', hg'1]

end BallQuotientNilpotency

end Group
