module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.AverageQuantumState
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct

/-!
# Quantum Walks and Perfect State Transfer on Cartesian Products, Powers, and Hypercubes

This module develops continuous-time quantum walk factorization and perfect state transfer (PST) on
Cartesian box products `G □ H`, indexed box products `SimpleGraph.piBoxProd`, `d`-fold box powers
`SimpleGraph.boxPower d G`, binary hypercubes `SimpleGraph.hypercubeGraph d`, and the three-vertex
path `pathGraph 3` under standard Lean axioms.

## Main declarations

- **Odd multiples & binary box products**: `SimpleGraph.HasPerfectStateTransferAt.odd_mul`,
  `SimpleGraph.HasPerfectStateTransferAt.boxProd`,
  `SimpleGraph.HasPerfectStateTransferAt.boxProd_left`,
  `SimpleGraph.HasPerfectStateTransferAt.boxProd_right`,
  `SimpleGraph.HasPerfectStateTransfer.boxProd_of_same_time`,
  `SimpleGraph.hasPerfectStateTransferAt_boxProd_iff`,
  `SimpleGraph.hasPerfectStateTransferAt_boxProd_iff_of_ne`.
- **Indexed box products & box powers**: `SimpleGraph.piBoxProdFinSuccIso`,
  `SimpleGraph.quantumWalk_piBoxProd_fin_apply`, `SimpleGraph.quantumWalk_piBoxProd_apply`,
  `SimpleGraph.boxPowerSuccIsoBoxProd`, `SimpleGraph.quantumWalk_boxPower_apply`,
  `SimpleGraph.dist_boxPower_of_reachable`, `SimpleGraph.dist_boxPower_apply`,
  `SimpleGraph.dist_boxPower_const`, `SimpleGraph.HasPerfectStateTransferAt.boxPower`,
  `SimpleGraph.HasPerfectStateTransfer.boxPower`.
- **Hypercube graphs**: `SimpleGraph.quantumWalk_hypercubeGraph_apply`,
  `SimpleGraph.hasPerfectStateTransferAt_hypercubeGraph`,
  `SimpleGraph.hasPerfectStateTransferAt_hypercubeGraph_antipodal`.
- **Three-vertex path**: `SimpleGraph.quantumWalk_pathGraph_three_zero_zero`,
  `SimpleGraph.quantumWalk_pathGraph_three_zero_two`,
  `SimpleGraph.hasPerfectStateTransferAt_pathGraph_three_zero_two`.

## References

* Bikash Bhattacharjya, Hermie Monterde, Hiranmoy Pal, *Quantum walks on blow-up graphs*,
  arXiv:2308.13887 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Odd Multiples of PST Times and Binary Cartesian Box Products -/

section BoxProdPST

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- If `G` exhibits PST between `u` and `v` at time `τ`, then it also exhibits PST between `u` and
`v` at every odd multiple `(2 * k + 1) * τ` (`k : ℕ`). -/
theorem HasPerfectStateTransferAt.odd_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {τ : ℝ} (h : G.HasPerfectStateTransferAt u v τ) (k : ℕ) :
    G.HasPerfectStateTransferAt u v (((2 * k + 1 : ℕ) : ℝ) * τ) := by
  rw [hasPerfectStateTransferAt_def] at h
  obtain ⟨hne, hτ, γ, hγ, hmul_u⟩ := h
  obtain ⟨huv, _⟩ := (G.quantumWalk_mulVec_single_eq_smul_iff τ u v γ).mp hmul_u
  have hmul_v : G.quantumWalk τ *ᵥ Pi.single v 1 = γ • Pi.single u 1 :=
    (G.quantumWalk_mulVec_single_eq_smul_iff τ v u γ).mpr
      ⟨by rwa [G.quantumWalk_apply_comm τ v u], hγ⟩
  have htwo : G.quantumWalk (2 * τ) *ᵥ Pi.single u 1 = γ ^ 2 • Pi.single u 1 := by
    rw [two_mul, G.quantumWalk_add, ← Matrix.mulVec_mulVec, hmul_u, Matrix.mulVec_smul, hmul_v,
      smul_smul, sq]
  induction k with
  | zero => simpa using (G.hasPerfectStateTransferAt_def u v τ).mpr ⟨hne, hτ, γ, hγ, hmul_u⟩
  | succ k ih =>
    rw [hasPerfectStateTransferAt_def] at ih
    obtain ⟨_, _, γk, hγk, hmul_k⟩ := ih
    have hk_pos : 0 < ((2 * (k + 1) + 1 : ℕ) : ℝ) * τ := by positivity
    refine (G.hasPerfectStateTransferAt_def u v _).mpr
      ⟨hne, hk_pos, γk * γ ^ 2, by simp [hγ, hγk], ?_⟩
    have htime : (((2 * (k + 1) + 1 : ℕ) : ℝ) * τ) =
        ((2 * k + 1 : ℕ) : ℝ) * τ + 2 * τ := by
      push_cast; ring
    rw [htime, G.quantumWalk_add, ← Matrix.mulVec_mulVec, htwo, Matrix.mulVec_smul, hmul_k,
      smul_smul, mul_comm]

/-- If `G` has PST from `u₁` to `v₁` at time `τ` and `H` has PST from `u₂` to `v₂` at the same
time `τ`, then `G □ H` has PST from `(u₁, u₂)` to `(v₁, v₂)` at time `τ`. -/
theorem HasPerfectStateTransferAt.boxProd {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {u₁ v₁ : V} {u₂ v₂ : W} {τ : ℝ}
    (hG : G.HasPerfectStateTransferAt u₁ v₁ τ) (hH : H.HasPerfectStateTransferAt u₂ v₂ τ) :
    (G □ H).HasPerfectStateTransferAt (u₁, u₂) (v₁, v₂) τ := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one] at hG hH ⊢
  refine ⟨fun heq ↦ hG.1 (congrArg Prod.fst heq), hG.2.1, ?_⟩
  rw [quantumWalk_boxProd_apply, norm_mul, hG.2.2, hH.2.2, mul_one]

/-- If `G` has PST from `u₁` to `v₁` at time `τ` and `H` is periodic at `u₂` with period `τ`,
then `G □ H` has PST from `(u₁, u₂)` to `(v₁, u₂)` at time `τ`. -/
theorem HasPerfectStateTransferAt.boxProd_left {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {u₁ v₁ : V} {u₂ : W} {τ : ℝ}
    (hG : G.HasPerfectStateTransferAt u₁ v₁ τ) (hH : H.IsPeriodicAt u₂ τ) :
    (G □ H).HasPerfectStateTransferAt (u₁, u₂) (v₁, u₂) τ := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one] at hG ⊢
  rw [isPeriodicAt_iff_norm_eq_one] at hH
  refine ⟨fun heq ↦ hG.1 (congrArg Prod.fst heq), hG.2.1, ?_⟩
  rw [quantumWalk_boxProd_apply, norm_mul, hG.2.2, hH.2, mul_one]

/-- If `G` is periodic at `u₁` with period `τ` and `H` has PST from `u₂` to `v₂` at time `τ`,
then `G □ H` has PST from `(u₁, u₂)` to `(u₁, v₂)` at time `τ`. -/
theorem HasPerfectStateTransferAt.boxProd_right {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {u₁ : V} {u₂ v₂ : W} {τ : ℝ}
    (hG : G.IsPeriodicAt u₁ τ) (hH : H.HasPerfectStateTransferAt u₂ v₂ τ) :
    (G □ H).HasPerfectStateTransferAt (u₁, u₂) (u₁, v₂) τ := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one] at hH ⊢
  rw [isPeriodicAt_iff_norm_eq_one] at hG
  refine ⟨fun heq ↦ hH.1 (congrArg Prod.snd heq), hH.2.1, ?_⟩
  rw [quantumWalk_boxProd_apply, norm_mul, hG.2, hH.2.2, one_mul]

/-- Existence of common-time PST on `G` and `H` yields PST on `G □ H`. -/
theorem HasPerfectStateTransfer.boxProd_of_same_time {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {u₁ v₁ : V} {u₂ v₂ : W} {τ : ℝ}
    (hG : G.HasPerfectStateTransferAt u₁ v₁ τ) (hH : H.HasPerfectStateTransferAt u₂ v₂ τ) :
    (G □ H).HasPerfectStateTransfer (u₁, u₂) (v₁, v₂) := by
  rw [hasPerfectStateTransfer_def]
  exact ⟨τ, hG.boxProd hH⟩

/-- Characterization of PST at time `τ` in `G □ H` in terms of entry moduli in `G` and `H`. -/
theorem hasPerfectStateTransferAt_boxProd_iff (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (u₁ v₁ : V) (u₂ v₂ : W) (τ : ℝ) :
    (G □ H).HasPerfectStateTransferAt (u₁, u₂) (v₁, v₂) τ ↔
      (u₁, u₂) ≠ (v₁, v₂) ∧ 0 < τ ∧
        ‖G.quantumWalk τ u₁ v₁‖ = 1 ∧ ‖H.quantumWalk τ u₂ v₂‖ = 1 := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one, quantumWalk_boxProd_apply, norm_mul]
  constructor
  · rintro ⟨hne, hτ, hmul⟩
    have ha0 : 0 ≤ ‖G.quantumWalk τ u₁ v₁‖ := norm_nonneg _
    have hb0 : 0 ≤ ‖H.quantumWalk τ u₂ v₂‖ := norm_nonneg _
    have ha1 : ‖G.quantumWalk τ u₁ v₁‖ ≤ 1 := G.norm_quantumWalk_apply_le_one τ u₁ v₁
    have hb1 : ‖H.quantumWalk τ u₂ v₂‖ ≤ 1 := H.norm_quantumWalk_apply_le_one τ u₂ v₂
    refine ⟨hne, hτ, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hne, hτ, ha, hb⟩
    exact ⟨hne, hτ, by rw [ha, hb, mul_one]⟩

/-- When `u₁ ≠ v₁` and `u₂ ≠ v₂`, PST at time `τ` in `G □ H` holds iff both factors admit PST at
time `τ`. -/
theorem hasPerfectStateTransferAt_boxProd_iff_of_ne (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {u₁ v₁ : V} {u₂ v₂ : W}
    (hu₁ : u₁ ≠ v₁) (hu₂ : u₂ ≠ v₂) (τ : ℝ) :
    (G □ H).HasPerfectStateTransferAt (u₁, u₂) (v₁, v₂) τ ↔
      G.HasPerfectStateTransferAt u₁ v₁ τ ∧ H.HasPerfectStateTransferAt u₂ v₂ τ := by
  rw [hasPerfectStateTransferAt_boxProd_iff, hasPerfectStateTransferAt_iff_norm_eq_one,
    hasPerfectStateTransferAt_iff_norm_eq_one]
  have hp : ((u₁, u₂) : V × W) ≠ (v₁, v₂) := fun h ↦ hu₁ (congrArg Prod.fst h)
  tauto

end BoxProdPST

/-! ### 2. Indexed Box Products and `d`-Fold Box Powers -/

section BoxPowerWalks

private lemma quantumWalk_apply_of_subsingleton {U : Type*} [Fintype U] [DecidableEq U]
    [Subsingleton U] (G : SimpleGraph U) [DecidableRel G.Adj] (t : ℝ) (x y : U) :
    G.quantumWalk t x y = 1 := by
  have hadj : G.adjMatrix ℂ = 0 := by
    ext u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp [adjMatrix_apply]
  rw [G.quantumWalk_def, hadj, smul_zero, NormedSpace.exp_zero, Subsingleton.elim x y]
  simp

private lemma reachable_dist_boxProd {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    {x y : U × W} (h₁ : G.Reachable x.1 y.1) (h₂ : H.Reachable x.2 y.2) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have hreach : (G □ H).Reachable x y := reachable_boxProd.mpr ⟨h₁, h₂⟩
  exact ENat.natCast_inj.mp <| by
    rw [hreach.coe_dist_eq_edist, edist_boxProd, Nat.cast_add,
      h₁.coe_dist_eq_edist, h₂.coe_dist_eq_edist]

private def piBoxProdCongrLeft {ι₁ ι₂ : Type*} {V : ι₂ → Type*} (e : ι₁ ≃ ι₂)
    (G : ∀ j, SimpleGraph (V j)) :
    piBoxProd (fun i ↦ G (e i)) ≃g piBoxProd G where
  toEquiv := Equiv.piCongrLeft V e
  map_rel_iff' {x y} := by
    simp only [piBoxProd_adj]
    constructor
    · rintro ⟨j, hadj, heq⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      refine ⟨i, ?_, fun i' hi' ↦ ?_⟩
      · simpa only [Equiv.piCongrLeft_apply_apply] using hadj
      · have hei : e i' ≠ e i := fun h ↦ hi' (e.injective h)
        have hxy := heq (e i') hei
        rwa [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply] at hxy
    · rintro ⟨i, hadj, heq⟩
      refine ⟨e i, ?_, fun j hj ↦ ?_⟩
      · simpa only [Equiv.piCongrLeft_apply_apply] using hadj
      · obtain ⟨i', rfl⟩ := e.surjective j
        have hii' : i' ≠ i := fun h ↦ hj (congrArg e h)
        simpa only [Equiv.piCongrLeft_apply_apply] using heq i' hii'

/-- Canonical graph isomorphism splitting an indexed box product over `Fin (n + 1)` at coordinate
`0`: `piBoxProd G ≃g G 0 □ piBoxProd (fun i : Fin n ↦ G i.succ)`. -/
@[expose] def piBoxProdFinSuccIso {n : ℕ} {V : Fin (n + 1) → Type*}
    (G : ∀ i : Fin (n + 1), SimpleGraph (V i)) :
    piBoxProd G ≃g G 0 □ piBoxProd (fun i : Fin n ↦ G i.succ) where
  toEquiv := (Fin.consEquiv V).symm
  map_rel_iff' {x y} := by
    simp only [Fin.consEquiv_symm_apply, boxProd_adj, piBoxProd_adj]
    constructor
    · rintro (⟨h0, htail⟩ | ⟨⟨i, hi, heq⟩, h0⟩)
      · refine ⟨0, h0, fun j hj ↦ ?_⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · exact (hj rfl).elim
        · exact congrFun htail k
      · refine ⟨i.succ, hi, fun j hj ↦ ?_⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · exact h0
        · exact heq k (fun h ↦ hj (congrArg Fin.succ h))
    · rintro ⟨i, hi, heq⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · exact Or.inl ⟨hi, funext fun k ↦ heq k.succ (Fin.succ_ne_zero k)⟩
      · exact Or.inr ⟨⟨k, hi, fun j hj ↦ heq j.succ (fun h ↦ hj (Fin.succ_injective _ h))⟩,
          heq 0 (Fin.succ_ne_zero k).symm⟩

/-- Forward evaluation of `SimpleGraph.piBoxProdFinSuccIso`. -/
@[simp, grind =]
theorem piBoxProdFinSuccIso_apply {n : ℕ} {V : Fin (n + 1) → Type*}
    (G : ∀ i : Fin (n + 1), SimpleGraph (V i)) (x : ∀ i : Fin (n + 1), V i) :
    piBoxProdFinSuccIso G x = (x 0, Fin.tail x) :=
  rfl

/-- Inverse evaluation of `SimpleGraph.piBoxProdFinSuccIso`. -/
@[simp, grind =]
theorem piBoxProdFinSuccIso_symm_apply {n : ℕ} {V : Fin (n + 1) → Type*}
    (G : ∀ i : Fin (n + 1), SimpleGraph (V i)) (p : V 0 × ∀ i : Fin n, V i.succ) :
    (piBoxProdFinSuccIso G).symm p = Fin.cons p.1 p.2 :=
  rfl

/-- Entrywise product formula for the quantum walk on a finite `Fin n`-indexed box product
`piBoxProd G`. -/
theorem quantumWalk_piBoxProd_fin_apply (n : ℕ) {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i : Fin n, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (t : ℝ) (x y : ∀ i, V i) :
    (piBoxProd G).quantumWalk t x y = ∏ i : Fin n, (G i).quantumWalk t (x i) (y i) := by
  induction n with
  | zero =>
    have : Subsingleton (∀ i : Fin 0, V i) :=
      ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
    rw [quantumWalk_apply_of_subsingleton, Fin.prod_univ_zero]
  | succ n ih =>
    have hwalk := (piBoxProdFinSuccIso G).quantumWalk_apply t x y
    rw [← hwalk, piBoxProdFinSuccIso_apply, piBoxProdFinSuccIso_apply, quantumWalk_boxProd_apply,
      ih (fun i ↦ G i.succ) (Fin.tail x) (Fin.tail y), Fin.prod_univ_succ]
    rfl

/-- Entrywise product formula for the quantum walk on any finite indexed box product
`piBoxProd G`. -/
theorem quantumWalk_piBoxProd_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (t : ℝ) (x y : ∀ i, V i) :
    (piBoxProd G).quantumWalk t x y = ∏ i : ι, (G i).quantumWalk t (x i) (y i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let hiso := piBoxProdCongrLeft e G
  have hwalk := hiso.quantumWalk_apply t (hiso.symm x) (hiso.symm y)
  simp only [hiso.apply_symm_apply] at hwalk
  rw [hwalk, quantumWalk_piBoxProd_fin_apply]
  refine Fintype.prod_equiv e _ _ fun k ↦ ?_
  rfl

/-- Canonical graph isomorphism splitting `boxPower (d + 1) G` as `boxPower d G □ G` at the last
coordinate `Fin.last d`. -/
@[expose] def boxPowerSuccIsoBoxProd (d : ℕ) {V : Type*} (G : SimpleGraph V) :
    boxPower (d + 1) G ≃g boxPower d G □ G where
  toEquiv :=
    { toFun := fun x ↦ (Fin.init x, x (Fin.last d))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := Fin.snoc_init_self
      right_inv := fun p ↦ Prod.ext (Fin.init_snoc (α := fun _ ↦ V) p.2 p.1)
        (Fin.snoc_last (α := fun _ ↦ V) p.2 p.1) }
  map_rel_iff' {x y} := by
    change (boxPower d G □ G).Adj (Fin.init x, x (Fin.last d)) (Fin.init y, y (Fin.last d)) ↔
      (boxPower (d + 1) G).Adj x y
    simp only [boxProd_adj, boxPower_adj]
    constructor
    · rintro (⟨⟨i, hi, heq⟩, hlast⟩ | ⟨hlast, hinit⟩)
      · refine ⟨i.castSucc, hi, fun j hj ↦ ?_⟩
        by_cases hj_last : j = Fin.last d
        · rw [hj_last]; exact hlast
        · have hj_lt : j.val < d := by
            have := j.isLt
            have hne : j.val ≠ d := fun h ↦ hj_last (Fin.ext h)
            omega
          let k : Fin d := ⟨j.val, hj_lt⟩
          have hjk : j = k.castSucc := Fin.ext rfl
          rw [hjk]
          exact heq k fun hk ↦ hj (congrArg Fin.castSucc hk)
      · refine ⟨Fin.last d, hlast, fun j hj ↦ ?_⟩
        have hj_lt : j.val < d := by
          have := j.isLt
          have hne : j.val ≠ d := fun h ↦ hj (Fin.ext h)
          omega
        let k : Fin d := ⟨j.val, hj_lt⟩
        exact congrFun hinit k
    · rintro ⟨i, hi, heq⟩
      by_cases hi_last : i = Fin.last d
      · subst hi_last
        exact Or.inr ⟨hi, funext fun k ↦ heq k.castSucc (Fin.castSucc_lt_last k).ne⟩
      · have hi_lt : i.val < d := by
          have := i.isLt
          have hne : i.val ≠ d := fun h ↦ hi_last (Fin.ext h)
          omega
        let k : Fin d := ⟨i.val, hi_lt⟩
        have hik : i = k.castSucc := Fin.ext rfl
        rw [hik] at hi heq
        exact Or.inl ⟨⟨k, hi, fun j hj ↦ heq j.castSucc fun h ↦ hj (Fin.castSucc_injective _ h)⟩,
          heq (Fin.last d) (Fin.castSucc_lt_last k).ne'⟩

/-- Forward evaluation of `SimpleGraph.boxPowerSuccIsoBoxProd`. -/
@[simp, grind =]
theorem boxPowerSuccIsoBoxProd_apply (d : ℕ) {V : Type*} (G : SimpleGraph V)
    (x : Fin (d + 1) → V) :
    boxPowerSuccIsoBoxProd d G x = (Fin.init x, x (Fin.last d)) :=
  rfl

/-- Inverse evaluation of `SimpleGraph.boxPowerSuccIsoBoxProd`. -/
@[simp, grind =]
theorem boxPowerSuccIsoBoxProd_symm_apply (d : ℕ) {V : Type*} (G : SimpleGraph V)
    (p : (Fin d → V) × V) :
    (boxPowerSuccIsoBoxProd d G).symm p = Fin.snoc p.1 p.2 :=
  rfl

/-- Entrywise product formula for the quantum walk on a `d`-fold Cartesian box power
`boxPower d G`. -/
theorem quantumWalk_boxPower_apply (d : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) (x y : Fin d → V) :
    (boxPower d G).quantumWalk t x y = ∏ i : Fin d, G.quantumWalk t (x i) (y i) :=
  quantumWalk_piBoxProd_fin_apply d (fun _ ↦ G) t x y

private lemma reachable_and_dist_boxPower {V : Type*} {G : SimpleGraph V} :
    ∀ (d : ℕ) (x y : Fin d → V), (∀ i : Fin d, G.Reachable (x i) (y i)) →
      (boxPower d G).Reachable x y ∧ (boxPower d G).dist x y = ∑ i : Fin d, G.dist (x i) (y i)
  | 0, x, y, _ => by
    have hxy : x = y := funext fun i ↦ Fin.elim0 i
    subst hxy
    simp
  | d + 1, x, y, hreach => by
    obtain ⟨hrec_init, hdist_init⟩ :=
      reachable_and_dist_boxPower d (Fin.init x) (Fin.init y) fun i ↦ hreach i.castSucc
    have hlast : G.Reachable (x (Fin.last d)) (y (Fin.last d)) := hreach (Fin.last d)
    have hbox_reach : (boxPower d G □ G).Reachable
        (boxPowerSuccIsoBoxProd d G x) (boxPowerSuccIsoBoxProd d G y) :=
      reachable_boxProd.mpr ⟨hrec_init, hlast⟩
    refine ⟨((boxPowerSuccIsoBoxProd d G).reachable_iff).mp hbox_reach, ?_⟩
    rw [← (boxPowerSuccIsoBoxProd d G).dist_eq, boxPowerSuccIsoBoxProd_apply,
      boxPowerSuccIsoBoxProd_apply, reachable_dist_boxProd hrec_init hlast, hdist_init,
      Fin.sum_univ_castSucc]
    rfl

/-- Shortest-path distance on `boxPower d G` for coordinatewise reachable vertices. -/
theorem dist_boxPower_of_reachable {d : ℕ} {V : Type*} {G : SimpleGraph V} {x y : Fin d → V}
    (hreach : ∀ i : Fin d, G.Reachable (x i) (y i)) :
    (boxPower d G).dist x y = ∑ i : Fin d, G.dist (x i) (y i) :=
  (reachable_and_dist_boxPower d x y hreach).2

/-- Shortest-path distance on `boxPower d G` when `G` is connected. -/
theorem dist_boxPower_apply {d : ℕ} {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (x y : Fin d → V) :
    (boxPower d G).dist x y = ∑ i : Fin d, G.dist (x i) (y i) :=
  dist_boxPower_of_reachable fun i ↦ hG (x i) (y i)

/-- Shortest-path distance between constant tuples in `boxPower d G` when `G` is connected. -/
theorem dist_boxPower_const {d : ℕ} {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) :
    (boxPower d G).dist (fun _ ↦ u) (fun _ ↦ v) = d * G.dist u v := by
  rw [dist_boxPower_apply hG]
  simp

/-- If `1 ≤ d` and `G` exhibits PST between `u` and `v` at time `τ`, then `boxPower d G` exhibits
PST between the constant tuples `fun _ ↦ u` and `fun _ ↦ v` at time `τ`. -/
theorem HasPerfectStateTransferAt.boxPower {d : ℕ} (hd : 1 ≤ d) {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {τ : ℝ}
    (h : G.HasPerfectStateTransferAt u v τ) :
    (boxPower d G).HasPerfectStateTransferAt (fun _ ↦ u) (fun _ ↦ v) τ := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one] at h ⊢
  refine ⟨fun heq ↦ h.1 (congrFun heq ⟨0, hd⟩), h.2.1, ?_⟩
  rw [quantumWalk_boxPower_apply]
  simp [h.2.2]

/-- If `1 ≤ d` and `G` exhibits PST between `u` and `v`, then `boxPower d G` exhibits PST between
the constant tuples `fun _ ↦ u` and `fun _ ↦ v`. -/
theorem HasPerfectStateTransfer.boxPower {d : ℕ} (hd : 1 ≤ d) {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.HasPerfectStateTransfer u v) :
    (boxPower d G).HasPerfectStateTransfer (fun _ ↦ u) (fun _ ↦ v) := by
  rw [hasPerfectStateTransfer_def] at h ⊢
  obtain ⟨τ, hτ⟩ := h
  exact ⟨τ, hτ.boxPower hd⟩

end BoxPowerWalks

/-! ### 3. Continuous-Time Quantum Walks and PST on Hypercubes `Q_d` -/

section HypercubeWalks

private def hypercubeOneIsoPathTwo : hypercubeGraph 1 ≃g pathGraph 2 where
  toEquiv :=
    { toFun := fun x ↦ if x 0 then 1 else 0
      invFun := fun a _ ↦ decide (a = 1)
      left_inv := fun x ↦ funext fun i ↦ by
        rw [Fin.eq_zero i]
        cases hx : x 0 <;> simp [hx]
      right_inv := fun a ↦ by fin_cases a <;> rfl }
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, pathGraph_adj, hypercubeGraph_adj]
    constructor
    · intro h
      refine ⟨0, ?_, fun j hj ↦ (hj (Fin.eq_zero j)).elim⟩
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all
    · rintro ⟨i, hne, _⟩
      rw [Fin.eq_zero i] at hne
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all

private def pathGraphTwoFlip : pathGraph 2 ≃g pathGraph 2 where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

private lemma quantumWalk_pathGraph_two_one_one (t : ℝ) :
    (pathGraph 2).quantumWalk t 1 1 = Complex.cos t := by
  have h := pathGraphTwoFlip.quantumWalk_apply t 0 0
  simpa [pathGraphTwoFlip, quantumWalk_pathGraph_two_zero_zero] using h

private lemma quantumWalk_hypercubeGraph_one_apply (t : ℝ) (x y : Fin 1 → Bool) :
    (hypercubeGraph 1).quantumWalk t x y =
      if x 0 = y 0 then Complex.cos t else Complex.I * Complex.sin t := by
  rw [← hypercubeOneIsoPathTwo.quantumWalk_apply t x y]
  change (pathGraph 2).quantumWalk t (if x 0 then 1 else 0) (if y 0 then 1 else 0) = _
  cases hx : x 0 <;> cases hy : y 0
  · simp [quantumWalk_pathGraph_two_zero_zero]
  · simp [quantumWalk_pathGraph_two_zero_one]
  · simp [quantumWalk_apply_comm, quantumWalk_pathGraph_two_zero_one]
  · simp [quantumWalk_pathGraph_two_one_one]

/-- Exact entrywise formula for the continuous-time quantum walk on the `d`-dimensional hypercube
`hypercubeGraph d`: `(hypercubeGraph d).quantumWalk t x y = (cos t)^(d - h) * (i sin t)^h`, where
`h = hammingDist x y`. -/
theorem quantumWalk_hypercubeGraph_apply (d : ℕ) (t : ℝ) (x y : Fin d → Bool) :
    (hypercubeGraph d).quantumWalk t x y =
      Complex.cos t ^ (d - hammingDist x y) * (Complex.I * Complex.sin t) ^ hammingDist x y := by
  induction d with
  | zero =>
    have : Subsingleton (Fin 0 → Bool) := ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp [quantumWalk_apply_of_subsingleton]
  | succ d ih =>
    let x' : Fin d → Bool := fun i ↦ x (Fin.castAdd 1 i)
    let y' : Fin d → Bool := fun i ↦ y (Fin.castAdd 1 i)
    let x1 : Fin 1 → Bool := fun j ↦ x (Fin.natAdd d j)
    let y1 : Fin 1 → Bool := fun j ↦ y (Fin.natAdd d j)
    have hwalk := (hypercubeGraphAddIsoBoxProd d 1).quantumWalk_apply t x y
    rw [← hwalk, hypercubeGraphAddIsoBoxProd_apply, hypercubeGraphAddIsoBoxProd_apply,
      quantumWalk_boxProd_apply]
    change (hypercubeGraph d).quantumWalk t x' y' * (hypercubeGraph 1).quantumWalk t x1 y1 = _
    rw [ih x' y', quantumWalk_hypercubeGraph_one_apply]
    have hdist_sum : hammingDist x y =
        hammingDist x' y' + (if x1 0 = y1 0 then 0 else 1) := by
      rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      have h1 : (∑ i : Fin d, if x i.castSucc ≠ y i.castSucc then 1 else 0) =
          ∑ i : Fin d, if x' i ≠ y' i then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcast : Fin.castAdd 1 i = i.castSucc := rfl
        simp only [x', y', hcast]
      have h2 : (if x (Fin.last d) ≠ y (Fin.last d) then 1 else 0) =
          if x1 0 = y1 0 then 0 else 1 := by
        have hlast : Fin.natAdd d 0 = Fin.last d := Fin.ext (Nat.add_zero d)
        simp only [x1, y1, hlast]
        by_cases h : x (Fin.last d) = y (Fin.last d) <;> simp [h]
      rw [h1, h2]
    have hle : hammingDist x' y' ≤ d := by
      simpa using (hammingDist_le_card_fintype (x := x') (y := y'))
    by_cases hlast : x1 0 = y1 0
    · have hd : hammingDist x y = hammingDist x' y' := by rw [hdist_sum]; simp [hlast]
      have hsub : d + 1 - hammingDist x' y' = (d - hammingDist x' y') + 1 := by omega
      simp only [hlast, ↓reduceIte]
      rw [hd, hsub, pow_succ]
      ring
    · have hd : hammingDist x y = hammingDist x' y' + 1 := by rw [hdist_sum]; simp [hlast]
      have hsub : d + 1 - (hammingDist x' y' + 1) = d - hammingDist x' y' := by omega
      simp only [hlast, ↓reduceIte]
      rw [hd, hsub, pow_succ]
      ring

/-- Every `d`-dimensional hypercube (`1 ≤ d`) admits PST at `τ = π / 2` between any pair of
antipodal vertices (at distance `d`). -/
theorem hasPerfectStateTransferAt_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) {x y : Fin d → Bool}
    (hxy : (hypercubeGraph d).dist x y = d) :
    (hypercubeGraph d).HasPerfectStateTransferAt x y (Real.pi / 2) := by
  rw [dist_hypercubeGraph] at hxy
  have hne : x ≠ y := by
    intro h
    subst h
    simp at hxy
    omega
  rw [hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨hne, by positivity, ?_⟩
  rw [quantumWalk_hypercubeGraph_apply, hxy, Nat.sub_self, pow_zero, one_mul,
    ← Complex.ofReal_sin, Real.sin_pi_div_two]
  simp

/-- For `1 ≤ d`, `hypercubeGraph d` admits PST at `π / 2` between `x` and `fun i ↦ !x i`. -/
theorem hasPerfectStateTransferAt_hypercubeGraph_antipodal {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → Bool) :
    (hypercubeGraph d).HasPerfectStateTransferAt x (fun i ↦ !x i) (Real.pi / 2) := by
  refine hasPerfectStateTransferAt_hypercubeGraph hd ?_
  rw [dist_hypercubeGraph]
  have h := hammingDist_add_hammingDist_not x (fun i ↦ !x i)
  simp only [hammingDist_self, add_zero, Fintype.card_fin] at h
  exact h

end HypercubeWalks

/-! ### 4. Quantum Walk Entry and PST on `pathGraph 3` -/

section PathGraphThree

private lemma dotProduct_eq_zero_of_eigenvector_ne_path3 {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂)
    {v₁ v₂ : Fin 3 → ℝ} (hv₁ : (pathGraph 3).adjMatrix ℝ *ᵥ v₁ = lam₁ • v₁)
    (hv₂ : (pathGraph 3).adjMatrix ℝ *ᵥ v₂ = lam₂ • v₂) :
    v₁ ⬝ᵥ v₂ = 0 := by
  have h1 : lam₁ * (v₁ ⬝ᵥ v₂) = ((pathGraph 3).adjMatrix ℝ *ᵥ v₁) ⬝ᵥ v₂ := by
    rw [hv₁, smul_dotProduct, smul_eq_mul]
  have h2 : ((pathGraph 3).adjMatrix ℝ *ᵥ v₁) ⬝ᵥ v₂ = lam₂ * (v₁ ⬝ᵥ v₂) := by
    calc ((pathGraph 3).adjMatrix ℝ *ᵥ v₁) ⬝ᵥ v₂
        = v₁ ⬝ᵥ ((pathGraph 3).adjMatrix ℝ *ᵥ v₂) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [adjMatrix_apply, (pathGraph 3).adj_comm]
          ring
      _ = lam₂ * (v₁ ⬝ᵥ v₂) := by rw [hv₂, dotProduct_smul, smul_eq_mul]
  have hdiff : (lam₁ - lam₂) * (v₁ ⬝ᵥ v₂) = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

private lemma pathGraph_three_eigenvector_decomp :
    let vp : Fin 3 → ℝ := ![1 / 4, Real.sqrt 2 / 4, 1 / 4]
    let vm : Fin 3 → ℝ := ![1 / 4, -(Real.sqrt 2 / 4), 1 / 4]
    let v0 : Fin 3 → ℝ := ![1 / 2, 0, -(1 / 2)]
    (pathGraph 3).adjMatrix ℝ *ᵥ vp = Real.sqrt 2 • vp ∧
      (pathGraph 3).adjMatrix ℝ *ᵥ vm = (-(Real.sqrt 2)) • vm ∧
      (pathGraph 3).adjMatrix ℝ *ᵥ v0 = (0 : ℝ) • v0 ∧
      vp + vm + v0 = Pi.single 0 1 := by
  intro vp vm v0
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      · simp only [vp, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply,
          pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
        linarith
  · ext i
    fin_cases i <;>
      · simp only [vm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply,
          pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
        linarith
  · ext i
    fin_cases i <;>
      simp [v0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj]
  · ext i
    fin_cases i <;>
      · simp only [vp, vm, v0, Pi.add_apply, Pi.single_apply]
        norm_num

private lemma spectralProj_pathGraph_three_entries :
    (pathGraph 3).spectralProj (Real.sqrt 2) 0 0 = 1 / 4 ∧
      (pathGraph 3).spectralProj (Real.sqrt 2) 0 2 = 1 / 4 ∧
      (pathGraph 3).spectralProj (-(Real.sqrt 2)) 0 0 = 1 / 4 ∧
      (pathGraph 3).spectralProj (-(Real.sqrt 2)) 0 2 = 1 / 4 ∧
      (pathGraph 3).spectralProj 0 0 0 = 1 / 2 ∧
      (pathGraph 3).spectralProj 0 0 2 = -(1 / 2) ∧
      (pathGraph 3).eigenvalueSupport 0 = {Real.sqrt 2, -(Real.sqrt 2), 0} := by
  let vp : Fin 3 → ℝ := ![1 / 4, Real.sqrt 2 / 4, 1 / 4]
  let vm : Fin 3 → ℝ := ![1 / 4, -(Real.sqrt 2 / 4), 1 / 4]
  let v0 : Fin 3 → ℝ := ![1 / 2, 0, -(1 / 2)]
  obtain ⟨hp, hm, h0, hsum⟩ := pathGraph_three_eigenvector_decomp
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hproj_p : (pathGraph 3).spectralProj (Real.sqrt 2) *ᵥ Pi.single 0 1 = vp := by
    refine (pathGraph 3).spectralProj_mulVec_eq_of_eigenvector hp fun z hz ↦ ?_
    have hsub : Pi.single (0 : Fin 3) (1 : ℝ) - vp = vm + v0 := by rw [← hsum]; ring
    rw [hsub, add_dotProduct,
      dotProduct_eq_zero_of_eigenvector_ne_path3 (by linarith) hm hz,
      dotProduct_eq_zero_of_eigenvector_ne_path3 (by linarith) h0 hz, add_zero]
  have hproj_m : (pathGraph 3).spectralProj (-(Real.sqrt 2)) *ᵥ Pi.single 0 1 = vm := by
    refine (pathGraph 3).spectralProj_mulVec_eq_of_eigenvector hm fun z hz ↦ ?_
    have hsub : Pi.single (0 : Fin 3) (1 : ℝ) - vm = vp + v0 := by rw [← hsum]; ring
    rw [hsub, add_dotProduct,
      dotProduct_eq_zero_of_eigenvector_ne_path3 (by linarith) hp hz,
      dotProduct_eq_zero_of_eigenvector_ne_path3 (by linarith) h0 hz, add_zero]
  have hproj_0 : (pathGraph 3).spectralProj 0 *ᵥ Pi.single 0 1 = v0 := by
    refine (pathGraph 3).spectralProj_mulVec_eq_of_eigenvector h0 fun z hz ↦ ?_
    have hsub : Pi.single (0 : Fin 3) (1 : ℝ) - v0 = vp + vm := by rw [← hsum]; ring
    rw [hsub, add_dotProduct,
      dotProduct_eq_zero_of_eigenvector_ne_path3 (by linarith) hp hz,
      dotProduct_eq_zero_of_eigenvector_ne_path3 (by linarith) hm hz, add_zero]
  have hproj_ne : ∀ θ : ℝ, θ ≠ Real.sqrt 2 → θ ≠ -(Real.sqrt 2) → θ ≠ 0 →
      (pathGraph 3).spectralProj θ 0 0 = 0 := by
    intro θ h1 h2 h3
    have hproj : (pathGraph 3).spectralProj θ *ᵥ Pi.single 0 1 = 0 := by
      refine (pathGraph 3).spectralProj_mulVec_eq_of_eigenvector (by simp) fun z hz ↦ ?_
      rw [sub_zero, ← hsum, add_dotProduct, add_dotProduct,
        dotProduct_eq_zero_of_eigenvector_ne_path3 h1.symm hp hz,
        dotProduct_eq_zero_of_eigenvector_ne_path3 h2.symm hm hz,
        dotProduct_eq_zero_of_eigenvector_ne_path3 h3.symm h0 hz, add_zero, add_zero]
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hproj 0
  have hp00 : (pathGraph 3).spectralProj (Real.sqrt 2) 0 0 = 1 / 4 := by
    simpa [vp, Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hproj_p 0
  have hp20 : (pathGraph 3).spectralProj (Real.sqrt 2) 0 2 = 1 / 4 := by
    have ht := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2)
      ((pathGraph 3).spectralProj_transpose (Real.sqrt 2))
    rw [Matrix.transpose_apply] at ht
    rw [← ht]
    simpa [vp, Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hproj_p 2
  have hm00 : (pathGraph 3).spectralProj (-(Real.sqrt 2)) 0 0 = 1 / 4 := by
    simpa [vm, Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hproj_m 0
  have hm20 : (pathGraph 3).spectralProj (-(Real.sqrt 2)) 0 2 = 1 / 4 := by
    have ht := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2)
      ((pathGraph 3).spectralProj_transpose (-(Real.sqrt 2)))
    rw [Matrix.transpose_apply] at ht
    rw [← ht]
    simpa [vm, Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hproj_m 2
  have h000 : (pathGraph 3).spectralProj 0 0 0 = 1 / 2 := by
    simpa [v0, Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hproj_0 0
  have h020 : (pathGraph 3).spectralProj 0 0 2 = -(1 / 2) := by
    have ht := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2)
      ((pathGraph 3).spectralProj_transpose 0)
    rw [Matrix.transpose_apply] at ht
    rw [← ht]
    simpa [v0, Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hproj_0 2
  have hsupp : (pathGraph 3).eigenvalueSupport 0 = {Real.sqrt 2, -(Real.sqrt 2), 0} := by
    ext θ
    rw [(pathGraph 3).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      exact hne (hproj_ne θ hnot.1 hnot.2.1 hnot.2.2)
    · rintro (rfl | rfl | rfl)
      · rw [hp00]; norm_num
      · rw [hm00]; norm_num
      · rw [h000]; norm_num
  exact ⟨hp00, hp20, hm00, hm20, h000, h020, hsupp⟩

/-- Explicit entry `(pathGraph 3).quantumWalk t 0 0 = (cos (√2 t) + 1) / 2`. -/
theorem quantumWalk_pathGraph_three_zero_zero (t : ℝ) :
    (pathGraph 3).quantumWalk t 0 0 = (Complex.cos (Real.sqrt 2 * t) + 1) / 2 := by
  obtain ⟨hp00, _, hm00, _, h000, _, hsupp⟩ := spectralProj_pathGraph_three_entries
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hnotmem : Real.sqrt 2 ∉ ({-(Real.sqrt 2), 0} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith⟩
  rw [(pathGraph 3).quantumWalk_apply_eq_sum_eigenvalueSupport, hsupp, Finset.sum_insert hnotmem,
    Finset.sum_pair (by linarith : -(Real.sqrt 2) ≠ 0), hp00, hm00, h000]
  have hcos : Complex.cos (Real.sqrt 2 * t) =
      (Complex.exp (Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ)) +
        Complex.exp (Complex.I * (t : ℂ) * (-(Real.sqrt 2 : ℝ) : ℂ))) / 2 := by
    rw [Complex.cos]
    congr 1
    ring_nf
  rw [hcos]
  push_cast
  norm_num
  ring

/-- Explicit entry `(pathGraph 3).quantumWalk t 0 2 = (cos (√2 t) - 1) / 2`. -/
theorem quantumWalk_pathGraph_three_zero_two (t : ℝ) :
    (pathGraph 3).quantumWalk t 0 2 = (Complex.cos (Real.sqrt 2 * t) - 1) / 2 := by
  obtain ⟨_, hp02, _, hm02, _, h002, hsupp⟩ := spectralProj_pathGraph_three_entries
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hnotmem : Real.sqrt 2 ∉ ({-(Real.sqrt 2), 0} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith⟩
  rw [(pathGraph 3).quantumWalk_apply_eq_sum_eigenvalueSupport, hsupp, Finset.sum_insert hnotmem,
    Finset.sum_pair (by linarith : -(Real.sqrt 2) ≠ 0), hp02, hm02, h002]
  have hcos : Complex.cos (Real.sqrt 2 * t) =
      (Complex.exp (Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ)) +
        Complex.exp (Complex.I * (t : ℂ) * (-(Real.sqrt 2 : ℝ) : ℂ))) / 2 := by
    rw [Complex.cos]
    congr 1
    ring_nf
  rw [hcos]
  push_cast
  norm_num
  ring

/-- `pathGraph 3` admits PST between its endpoints `0` and `2` at time `π / √2`. -/
theorem hasPerfectStateTransferAt_pathGraph_three_zero_two :
    (pathGraph 3).HasPerfectStateTransferAt 0 2 (Real.pi / Real.sqrt 2) := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨by decide, by positivity, ?_⟩
  rw [quantumWalk_pathGraph_three_zero_two, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
    mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0), Real.cos_pi]
  norm_num

end PathGraphThree

end SimpleGraph
