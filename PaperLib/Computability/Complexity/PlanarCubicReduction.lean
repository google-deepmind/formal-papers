module

public import PaperLib.Computability.Complexity.PlanarCubicGrid

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Soundness, Completeness, and Polynomial-Time Synthesis of the Planar Cubic Grid

Establishes exact Karp language equivalence
(`Computability.pvcGridInstance_mem_vertexCoverLanguage_iff`)
and multi-stack polynomial-time computability (`Computability.computableInPolyTime_pvcGridInstance`)
for the 2D planar cubic 2-connected tile-grid map `Computability.pvcGridInstance` from
`PaperLib.Computability.Complexity.PlanarCubicGrid` under standard Lean axioms.

## Main declarations

- `Computability.pvcGridInstance_mem_vertexCoverLanguage_iff`: exact equivalence between
  membership of `pvcGridInstance Φ` in `vertexCoverLanguage` and satisfiability of `Φ` in
  `threeSATLanguage`, proved via Gallai complementation, tight tile independent-set budgets,
  alternating variable-loop parity propagation, crossover parity forwarding, and 3-literal
  clause fan-in.
- `Computability.computableInPolyTime_pvcGridInstance`: polynomial-time computability of
  `pvcGridInstance` from `encodeThreeSAT` to `encodeIndependentSet` using bounded unary
  iteration and finite-alphabet list builders.
-/

public section

namespace Computability

private lemma pvcRows_def (Φ : ThreeSATInstance) : pvcRows Φ = 3 * Φ.clauses.length + 2 := rfl

private lemma pvcCols_def (Φ : ThreeSATInstance) : pvcCols Φ = 2 * Φ.numVars + 1 := rfl

private lemma pvcLitVar_def (Φ : ThreeSATInstance) (j t : ℕ) :
    pvcLitVar Φ j t =
      if t = 0 then clauseLit1Var Φ j
      else if t = 1 then clauseLit2Var Φ j
      else clauseLit3Var Φ j := rfl

private lemma pvcLitPol_def (Φ : ThreeSATInstance) (j t : ℕ) :
    pvcLitPol Φ j t =
      if t = 0 then clauseLit1Pol Φ j
      else if t = 1 then clauseLit2Pol Φ j
      else clauseLit3Pol Φ j := rfl

private lemma pvcTileKindNat_def (Φ : ThreeSATInstance) (r c : ℕ) :
    pvcTileKindNat Φ r c =
      let R := pvcRows Φ
      let V := Φ.numVars
      if r = 0 then
        if c < 2 * V then (if c % 2 = 0 then 2 else 5) else 0
      else if r = R - 1 then
        if c < 2 * V then (if c % 2 = 0 then 3 else 4) else 0
      else
        let j := (r - 1) / 3
        let t := (r - 1) % 3
        let v := pvcLitVar Φ j t
        let pol := pvcLitPol Φ j t
        if c < 2 * V then
          if c ≤ 2 * v then 1
          else if c = 2 * v + 1 then (if pol then 6 else 7)
          else 8
        else
          if t = 0 then 5 else if t = 1 then 9 else 4 := rfl

private lemma pvcTileKind_def (Φ : ThreeSATInstance) (r c : ℕ) :
    pvcTileKind Φ r c =
      ⟨pvcTileKindNat Φ r c, by dsimp only [pvcTileKindNat_def]; split_ifs <;> omega⟩ := rfl

private lemma pvcTileAdjNat_def (tk su sv : ℕ) :
    pvcTileAdjNat tk su sv =
      if h : tk < 10 ∧ su < 66 ∧ sv < 66 then
        pvcTileAdjBool ⟨tk, h.1⟩ ⟨su, h.2.1⟩ ⟨sv, h.2.2⟩
      else false := rfl

private lemma pvcDirAdj_def (Φ : ThreeSATInstance) (u v : ℕ) :
    pvcDirAdj Φ u v =
      let R := pvcRows Φ; let C := pvcCols Φ; let N := R * C * 66
      let ru := (u / 66) / C; let cu := (u / 66) % C; let su := u % 66
      let rv := (v / 66) / C; let cv := (v / 66) % C; let sv := v % 66
      (decide (u < N) && decide (v < N) &&
        ((decide (ru = rv) && decide (cu = cv) &&
            (pvcTileAdjNat (pvcTileKindNat Φ ru cu) su sv ||
             (decide (ru = 0) && decide (su = 0) && decide (sv = 1)) ||
             (decide (ru = R - 1) && decide (su = 2) && decide (sv = 3)) ||
             (decide (cu = 0) && decide (su = 4) && decide (sv = 5)) ||
             (decide (cu = C - 1) && decide (su = 6) && decide (sv = 7)))) ||
         (decide (rv = ru + 1) && decide (cv = cu) &&
           ((decide (su = 2) && decide (sv = 0)) || (decide (su = 3) && decide (sv = 1)))) ||
         (decide (rv = ru) && decide (cv = cu + 1) &&
           ((decide (su = 6) && decide (sv = 4)) || (decide (su = 7) && decide (sv = 5)))))) := rfl

private lemma pvcGridAdjBool_def (Φ : ThreeSATInstance) (u v : ℕ) :
    pvcGridAdjBool Φ u v = (!decide (u = v) && (pvcDirAdj Φ u v || pvcDirAdj Φ v u)) := rfl

private lemma pvcNonemptyFinGraph_def (Φ : ThreeSATInstance) :
    pvcNonemptyFinGraph Φ = ⟨pvcRows Φ * pvcCols Φ * 66, pvcNonemptyGraph Φ⟩ := rfl

private lemma pvcTotalBudget_def (Φ : ThreeSATInstance) :
    pvcTotalBudget Φ =
      ∑ r : Fin (pvcRows Φ), ∑ c : Fin (pvcCols Φ), pvcTileBudget (pvcTileKind Φ r.val c.val) := rfl

private lemma pvcNonemptyTarget_def (Φ : ThreeSATInstance) :
    pvcNonemptyTarget Φ = pvcRows Φ * pvcCols Φ * 66 - pvcTotalBudget Φ := rfl

private lemma pvcGridInstance_def (Φ : ThreeSATInstance) :
    pvcGridInstance Φ =
      if Φ.clauses.length = 0 then
        (⟨4, SimpleGraph.completeGraph (Fin 4)⟩, 3)
      else
        (pvcNonemptyFinGraph Φ, pvcNonemptyTarget Φ) := rfl

/-! ### Section 1: Vertex Cover / 3-SAT Language Equivalence -/

section LanguageEquivalence

private lemma pvcTotalBudget_bounds (Φ : ThreeSATInstance) :
    25 * (pvcRows Φ * pvcCols Φ) ≤ pvcTotalBudget Φ ∧
      pvcTotalBudget Φ ≤ 26 * (pvcRows Φ * pvcCols Φ) := by
  have hlo : ∀ (r : Fin (pvcRows Φ)) (c : Fin (pvcCols Φ)),
      25 ≤ pvcTileBudget (pvcTileKind Φ r.val c.val) := fun r c ↦ by
    rw [pvcTileBudget_def]; split_ifs <;> omega
  have hhi : ∀ (r : Fin (pvcRows Φ)) (c : Fin (pvcCols Φ)),
      pvcTileBudget (pvcTileKind Φ r.val c.val) ≤ 26 := fun r c ↦ by
    rw [pvcTileBudget_def]; split_ifs <;> omega
  constructor
  · calc 25 * (pvcRows Φ * pvcCols Φ)
        = ∑ _r : Fin (pvcRows Φ), ∑ _c : Fin (pvcCols Φ), 25 := by
            simp [Finset.sum_const]; ring
      _ ≤ pvcTotalBudget Φ :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ hlo r c
  · calc pvcTotalBudget Φ
        ≤ ∑ _r : Fin (pvcRows Φ), ∑ _c : Fin (pvcCols Φ), 26 :=
            Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ hhi r c
      _ = 26 * (pvcRows Φ * pvcCols Φ) := by
          simp [Finset.sum_const]; ring

private def localIndepSet (Φ : ThreeSATInstance)
    (S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66)))
    (r : Fin (pvcRows Φ)) (c : Fin (pvcCols Φ)) : Finset (Fin 66) :=
  Finset.univ.filter fun s ↦ pvcVid Φ r.isLt c.isLt s ∈ S

private lemma mem_localIndepSet_iff {Φ : ThreeSATInstance}
    {S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66))}
    {r : Fin (pvcRows Φ)} {c : Fin (pvcCols Φ)} {s : Fin 66} :
    s ∈ localIndepSet Φ S r c ↔ pvcVid Φ r.isLt c.isLt s ∈ S := by
  simp [localIndepSet]

private lemma card_eq_sum_localIndepSet (Φ : ThreeSATInstance)
    (S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66))) :
    S.card = ∑ r : Fin (pvcRows Φ), ∑ c : Fin (pvcCols Φ), (localIndepSet Φ S r c).card := by
  let sig := (Finset.univ : Finset (Fin (pvcRows Φ) × Fin (pvcCols Φ))).sigma
    fun rc ↦ localIndepSet Φ S rc.1 rc.2
  have hsum : (∑ r : Fin (pvcRows Φ), ∑ c : Fin (pvcCols Φ), (localIndepSet Φ S r c).card) =
      sig.card := by
    rw [Finset.card_sigma, ← Fintype.sum_prod_type']
  rw [hsum]; symm
  refine Finset.card_bij (fun p _ ↦ pvcVid Φ p.1.1.isLt p.1.2.isLt p.2) ?_ ?_ ?_
  · intro p hp
    simp only [sig, Finset.mem_sigma, Finset.mem_univ, true_and, mem_localIndepSet_iff] at hp
    exact hp
  · intro p₁ _ p₂ _ heq
    obtain ⟨hr, hc, hs⟩ := pvcVid_inj heq
    exact Sigma.ext (Prod.ext (Fin.ext hr) (Fin.ext hc)) (heq_of_eq hs)
  · intro u hu
    refine ⟨⟨(⟨pvcRow Φ u, pvcRow_lt Φ u⟩, ⟨pvcCol Φ u, pvcCol_lt Φ u⟩), pvcSlot Φ u⟩, ?_,
      pvcVid_row_col_slot Φ u⟩
    simp only [sig, Finset.mem_sigma, Finset.mem_univ, true_and, mem_localIndepSet_iff]
    rwa [pvcVid_row_col_slot Φ u]

private lemma isIndepSet_localIndepSet {Φ : ThreeSATInstance}
    {S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66))}
    (hS : (pvcNonemptyGraph Φ).IsIndepSet (S : Set _))
    (r : Fin (pvcRows Φ)) (c : Fin (pvcCols Φ)) :
    (pvcTileGraph (pvcTileKind Φ r.val c.val)).IsIndepSet
      (localIndepSet Φ S r c : Set (Fin 66)) := by
  intro s₁ hs₁ s₂ hs₂ hne hadj
  simp only [Finset.mem_coe, mem_localIndepSet_iff] at hs₁ hs₂
  have hne_v : pvcVid Φ r.isLt c.isLt s₁ ≠ pvcVid Φ r.isLt c.isLt s₂ :=
    fun h ↦ hne (pvcVid_inj h).2.2
  exact hS hs₁ hs₂ hne_v ((pvcAdj_same_cell_iff r.isLt c.isLt s₁ s₂).mpr (Or.inl hadj))

private lemma tight_all_of_budget_le {Φ : ThreeSATInstance}
    {S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66))}
    (hS : (pvcNonemptyGraph Φ).IsIndepSet (S : Set _)) (hbud : pvcTotalBudget Φ ≤ S.card)
    (r : Fin (pvcRows Φ)) (c : Fin (pvcCols Φ)) :
    pvcTightPortSound (pvcTileKind Φ r.val c.val) (localIndepSet Φ S r c) := by
  have hle : ∀ (r' : Fin (pvcRows Φ)) (c' : Fin (pvcCols Φ)),
      (localIndepSet Φ S r' c').card ≤ pvcTileBudget (pvcTileKind Φ r'.val c'.val) :=
    fun r' c' ↦ pvcTileGraph_indep_card_le _ _ (isIndepSet_localIndepSet hS r' c')
  have hsum_le : S.card ≤ pvcTotalBudget Φ := by
    rw [card_eq_sum_localIndepSet Φ S]
    exact Finset.sum_le_sum fun r' _ ↦ Finset.sum_le_sum fun c' _ ↦ hle r' c'
  have hsum_eq : (∑ r' : Fin (pvcRows Φ), ∑ c' : Fin (pvcCols Φ),
      (localIndepSet Φ S r' c').card) = pvcTotalBudget Φ := by
    rw [← card_eq_sum_localIndepSet Φ S]; omega
  have hrow_eq := (Finset.sum_eq_sum_iff_of_le
    (fun r' _ ↦ Finset.sum_le_sum fun c' _ ↦ hle r' c')).mp hsum_eq r (Finset.mem_univ r)
  have hcell_eq := (Finset.sum_eq_sum_iff_of_le (fun c' _ ↦ hle r c')).mp
    hrow_eq c (Finset.mem_univ c)
  exact pvcTileGraph_tight_port_sound (isIndepSet_localIndepSet hS r c) hcell_eq

private lemma not_vert_both {Φ : ThreeSATInstance}
    {S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66))}
    (hS : (pvcNonemptyGraph Φ).IsIndepSet (S : Set _))
    {r c : ℕ} (hr : r < pvcRows Φ) (hr1 : r + 1 < pvcRows Φ) (hc : c < pvcCols Φ)
    (h2 : (2 : Fin 66) ∈ localIndepSet Φ S ⟨r, hr⟩ ⟨c, hc⟩) :
    (0 : Fin 66) ∉ localIndepSet Φ S ⟨r + 1, hr1⟩ ⟨c, hc⟩ := by
  intro h0
  rw [mem_localIndepSet_iff] at h2 h0
  have hadj := pvcAdj_vert_link hr hr1 hc (s₁ := 2) (s₂ := 0) (Or.inl ⟨rfl, rfl⟩)
  exact hS h2 h0 hadj.ne hadj

private lemma not_horiz_both {Φ : ThreeSATInstance}
    {S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66))}
    (hS : (pvcNonemptyGraph Φ).IsIndepSet (S : Set _))
    {r c : ℕ} (hr : r < pvcRows Φ) (hc : c < pvcCols Φ) (hc1 : c + 1 < pvcCols Φ)
    (h6 : (6 : Fin 66) ∈ localIndepSet Φ S ⟨r, hr⟩ ⟨c, hc⟩) :
    (4 : Fin 66) ∉ localIndepSet Φ S ⟨r, hr⟩ ⟨c + 1, hc1⟩ := by
  intro h4
  rw [mem_localIndepSet_iff] at h6 h4
  have hadj := pvcAdj_horiz_link hr hc hc1 (s₁ := 6) (s₂ := 4) (Or.inl ⟨rfl, rfl⟩)
  exact hS h6 h4 hadj.ne hadj

private lemma tight_vert_interior {Φ : ThreeSATInstance}
    {S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66))}
    (hS : (pvcNonemptyGraph Φ).IsIndepSet (S : Set _)) (hbud : pvcTotalBudget Φ ≤ S.card)
    {r c : ℕ} (hr1 : 1 ≤ r) (hrM : r ≤ 3 * Φ.clauses.length) (hcV : c < 2 * Φ.numVars) :
    let hr : r < pvcRows Φ := by dsimp only [pvcRows_def]; omega
    let hc : c < pvcCols Φ := by dsimp only [pvcCols_def]; omega
    (0 : Fin 66) ∈ localIndepSet Φ S ⟨r, hr⟩ ⟨c, hc⟩ ∨
      (2 : Fin 66) ∈ localIndepSet Φ S ⟨r, hr⟩ ⟨c, hc⟩ := by
  have hr : r < pvcRows Φ := by dsimp only [pvcRows_def]; omega
  have hc : c < pvcCols Φ := by dsimp only [pvcCols_def]; omega
  have hts := tight_all_of_budget_le hS hbud ⟨r, hr⟩ ⟨c, hc⟩
  have hr0 : r ≠ 0 := by omega
  have hrR : r ≠ pvcRows Φ - 1 := by dsimp only [pvcRows_def]; omega
  have htk_cases : pvcTileKind Φ r c = 1 ∨ pvcTileKind Φ r c = 6 ∨
      pvcTileKind Φ r c = 7 ∨ pvcTileKind Φ r c = 8 := by
    simp only [Fin.ext_iff, pvcTileKind_def, pvcTileKindNat_def, hr0, hrR, hcV, ↓reduceIte]
    change (if c ≤ _ then 1 else if c = _ then if _ then 6 else 7 else 8) = 1 ∨ _
    split_ifs <;> simp
  rcases htk_cases with htk | htk | htk | htk <;> rw [htk] at hts
  · exact hts
  · exact hts.1
  · exact hts.1
  · exact hts.1

private lemma soundness_pvcNonempty {Φ : ThreeSATInstance} (hM : 1 ≤ Φ.clauses.length)
    {S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66))}
    (hS : (pvcNonemptyGraph Φ).IsIndepSet (S : Set _)) (hbud : pvcTotalBudget Φ ≤ S.card) :
    Φ ∈ threeSATLanguage := by
  have hR5 := pvcRows_ge_five hM
  let V := Φ.numVars; let M := Φ.clauses.length
  have h0R : 0 < pvcRows Φ := by omega
  have h2i_lt : ∀ i : Fin V, 2 * i.val < pvcCols Φ := fun i ↦ by
    have := i.isLt; dsimp only [pvcCols_def]; omega
  have h2i1_lt : ∀ i : Fin V, 2 * i.val + 1 < pvcCols Φ := fun i ↦ by
    have := i.isLt; dsimp only [pvcCols_def]; omega
  let τ : Fin V → Bool := fun i ↦
    decide ((2 : Fin 66) ∈ localIndepSet Φ S ⟨0, h0R⟩ ⟨2 * i.val, h2i_lt i⟩)
  -- Upward propagation along odd column 2*i + 1:
  have hodd_up : ∀ (i : Fin V) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r₂) (hr₂ : r₂ < pvcRows Φ),
      (0 : Fin 66) ∉ localIndepSet Φ S ⟨r₁, by omega⟩ ⟨2 * i.val + 1, h2i1_lt i⟩ →
      (0 : Fin 66) ∉ localIndepSet Φ S ⟨r₂, hr₂⟩ ⟨2 * i.val + 1, h2i1_lt i⟩ := by
    intro i r₁ r₂ hr₁ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro hk1 hnot0
      have hk_lt : r₁ + k < pvcRows Φ := by omega
      have ihk := ih (Nat.le_add_right r₁ k) hk_lt hnot0
      have hkM : r₁ + k ≤ 3 * M := by dsimp only [pvcRows_def] at hk1; omega
      have h2 := (tight_vert_interior hS hbud (by omega) hkM
        (by have := i.isLt; omega : 2 * i.val + 1 < 2 * V)).resolve_left ihk
      exact not_vert_both hS hk_lt hk1 (h2i1_lt i) h2
  -- Downward propagation along even column 2*i:
  have heven_down : ∀ (i : Fin V) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ 3 * M),
      (2 : Fin 66) ∉ localIndepSet Φ S ⟨r₂, by dsimp only [pvcRows_def]; omega⟩
        ⟨2 * i.val, h2i_lt i⟩ →
      (2 : Fin 66) ∉ localIndepSet Φ S ⟨r₁, by dsimp only [pvcRows_def]; omega⟩
        ⟨2 * i.val, h2i_lt i⟩ := by
    intro i r₁ r₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro hk1M hnot2
      have h0_in := (tight_vert_interior hS hbud (by omega : 1 ≤ r₁ + k + 1) hk1M
        (by have := i.isLt; omega : 2 * i.val < 2 * V)).resolve_right hnot2
      have hrk : r₁ + k < pvcRows Φ := by dsimp only [pvcRows_def]; omega
      have hrk1 : r₁ + k + 1 < pvcRows Φ := by dsimp only [pvcRows_def]; omega
      have hnot2_prev := fun h2 ↦ not_vert_both hS hrk hrk1 (h2i_lt i) h2 h0_in
      exact ih (Nat.le_add_right r₁ k) (by omega) hnot2_prev
  -- Top turn (R-1, 2i+1) -> (R-1, 2i) -> (3M, 2i) -> (0, 2i):
  have htop_to_bot : ∀ (i : Fin V),
      (0 : Fin 66) ∉ localIndepSet Φ S ⟨pvcRows Φ - 1, by omega⟩ ⟨2 * i.val + 1, h2i1_lt i⟩ →
      (2 : Fin 66) ∉ localIndepSet Φ S ⟨0, h0R⟩ ⟨2 * i.val, h2i_lt i⟩ := by
    intro i hnot0
    have htk_tr : pvcTileKind Φ (pvcRows Φ - 1) (2 * i.val + 1) = 4 := by
      apply Fin.ext
      have hi : 2 * i.val + 1 < 2 * Φ.numVars := by have := i.isLt; omega
      have hnz : pvcRows Φ - 1 ≠ 0 := by omega
      simp [pvcTileKind_def, pvcTileKindNat_def, hnz, hi, show (2 * i.val + 1) % 2 = 1 by omega]
    have hts_tr := tight_all_of_budget_le hS hbud ⟨pvcRows Φ - 1, by omega⟩
      ⟨2 * i.val + 1, h2i1_lt i⟩
    rw [htk_tr] at hts_tr
    have h4_in : (4 : Fin 66) ∈ localIndepSet Φ S ⟨pvcRows Φ - 1, by omega⟩
        ⟨2 * i.val + 1, h2i1_lt i⟩ := hts_tr.resolve_left hnot0
    have h6_out : (6 : Fin 66) ∉ localIndepSet Φ S ⟨pvcRows Φ - 1, by omega⟩
        ⟨2 * i.val, h2i_lt i⟩ :=
      fun h6 ↦ not_horiz_both hS (by omega) (h2i_lt i) (h2i1_lt i) h6 h4_in
    have htk_tl : pvcTileKind Φ (pvcRows Φ - 1) (2 * i.val) = 3 := by
      apply Fin.ext
      have hi : i.val < Φ.numVars := i.isLt
      have hnz : pvcRows Φ - 1 ≠ 0 := by omega
      simp [pvcTileKind_def, pvcTileKindNat_def, hnz, hi]
    have hts_tl := tight_all_of_budget_le hS hbud ⟨pvcRows Φ - 1, by omega⟩ ⟨2 * i.val, h2i_lt i⟩
    rw [htk_tl] at hts_tl
    have h0_tl : (0 : Fin 66) ∈ localIndepSet Φ S ⟨pvcRows Φ - 1, by omega⟩
        ⟨2 * i.val, h2i_lt i⟩ := hts_tl.resolve_left h6_out
    have h2_3M : (2 : Fin 66) ∉ localIndepSet Φ S
        ⟨3 * M, by dsimp only [pvcRows_def]; omega⟩ ⟨2 * i.val, h2i_lt i⟩ := by
      intro h2
      have h0_out := not_vert_both hS (by dsimp only [pvcRows_def]; omega : 3 * M < pvcRows Φ)
        (by dsimp only [pvcRows_def]; omega : 3 * M + 1 < pvcRows Φ) (h2i_lt i) h2
      have hR_eq : pvcRows Φ - 1 = 3 * M + 1 := by dsimp only [pvcRows_def]; omega
      exact h0_out (by convert h0_tl using 2; exact Fin.ext hR_eq.symm)
    exact heven_down i (Nat.zero_le _) (le_refl _) h2_3M
  -- Bottom turn (0, 2i) -> (0, 2i+1) -> (1, 2i+1):
  have hbot_to_1 : ∀ (i : Fin V),
      (2 : Fin 66) ∉ localIndepSet Φ S ⟨0, h0R⟩ ⟨2 * i.val, h2i_lt i⟩ →
      (0 : Fin 66) ∉ localIndepSet Φ S ⟨1, by omega⟩ ⟨2 * i.val + 1, h2i1_lt i⟩ := by
    intro i hnot2
    have htk_bl : pvcTileKind Φ 0 (2 * i.val) = 2 := by
      apply Fin.ext; have hi : i.val < Φ.numVars := i.isLt
      simp [pvcTileKind_def, pvcTileKindNat_def, hi]
    have hts_bl := tight_all_of_budget_le hS hbud ⟨0, h0R⟩ ⟨2 * i.val, h2i_lt i⟩
    rw [htk_bl] at hts_bl
    have h6_bl := hts_bl.resolve_left hnot2
    have h4_br := not_horiz_both hS h0R (h2i_lt i) (h2i1_lt i) h6_bl
    have htk_br : pvcTileKind Φ 0 (2 * i.val + 1) = 5 := by
      apply Fin.ext; have hi : 2 * i.val + 1 < 2 * Φ.numVars := by have := i.isLt; omega
      simp [pvcTileKind_def, pvcTileKindNat_def, hi, show (2 * i.val + 1) % 2 = 1 by omega]
    have hts_br := tight_all_of_budget_le hS hbud ⟨0, h0R⟩ ⟨2 * i.val + 1, h2i1_lt i⟩
    rw [htk_br] at hts_br
    exact not_vert_both hS h0R (by omega : 1 < pvcRows Φ) (h2i1_lt i) (hts_br.resolve_left h4_br)
  -- The two variable-signal invariants on (r, 2*i + 1) for 1 ≤ r ≤ 3*M:
  have hsig_false : ∀ (i : Fin V) {r : ℕ} (hr1 : 1 ≤ r) (hrM : r ≤ 3 * M),
      τ i = false →
      (0 : Fin 66) ∉ localIndepSet Φ S ⟨r, by dsimp only [pvcRows_def]; omega⟩
        ⟨2 * i.val + 1, h2i1_lt i⟩ := by
    intro i r hr1 hrM hτf
    have hnot2 : (2 : Fin 66) ∉ localIndepSet Φ S ⟨0, h0R⟩ ⟨2 * i.val, h2i_lt i⟩ := by
      simpa [τ] using hτf
    exact hodd_up i (le_refl 1) hr1 _ (hbot_to_1 i hnot2)
  have hsig_true : ∀ (i : Fin V) {r : ℕ} (hr1 : 1 ≤ r) (hrM : r ≤ 3 * M),
      τ i = true →
      (2 : Fin 66) ∉ localIndepSet Φ S ⟨r, by dsimp only [pvcRows_def]; omega⟩
        ⟨2 * i.val + 1, h2i1_lt i⟩ := by
    intro i r hr1 hrM hτt h2_in
    have h2_0 : (2 : Fin 66) ∈ localIndepSet Φ S ⟨0, h0R⟩ ⟨2 * i.val, h2i_lt i⟩ := by
      simpa [τ] using hτt
    have hr_lt : r < pvcRows Φ := by dsimp only [pvcRows_def]; omega
    have hr1_lt : r + 1 < pvcRows Φ := by dsimp only [pvcRows_def]; omega
    have h0_next := not_vert_both hS hr_lt hr1_lt (h2i1_lt i) h2_in
    have h0_top := hodd_up i (by omega : 1 ≤ r + 1)
      (by dsimp only [pvcRows_def]; omega : r + 1 ≤ pvcRows Φ - 1) (by omega) h0_next
    exact htop_to_bot i (by convert h0_top using 2) h2_0
  -- False literal forces port 4 out at column 2*V:
  have h2V_lt : 2 * V < pvcCols Φ := by dsimp only [pvcCols_def]; omega
  have hfalse_lit_blocks_4 : ∀ {j : ℕ} (hj : j < M) {t : ℕ} (ht : t < 3),
      τ ⟨pvcLitVar Φ j t, pvcLitVar_lt_numVars hj t⟩ ≠ pvcLitPol Φ j t →
      (4 : Fin 66) ∉ localIndepSet Φ S
        ⟨3 * j + t + 1, by dsimp only [pvcRows_def]; omega⟩ ⟨2 * V, h2V_lt⟩ := by
    intro j hj t ht hneq
    let r := 3 * j + t + 1
    have hr1 : 1 ≤ r := by omega
    have hrM : r ≤ 3 * M := by omega
    have hr_lt : r < pvcRows Φ := by dsimp only [pvcRows_def]; omega
    have hr0 : r ≠ 0 := by omega
    have hrR : r ≠ pvcRows Φ - 1 := by dsimp only [pvcRows_def]; omega
    have hdiv : (r - 1) / 3 = j := by dsimp only [r]; omega
    have hmod : (r - 1) % 3 = t := by dsimp only [r]; omega
    let v : Fin V := ⟨pvcLitVar Φ j t, pvcLitVar_lt_numVars hj t⟩
    have h6_tap : (6 : Fin 66) ∈ localIndepSet Φ S ⟨r, hr_lt⟩ ⟨2 * v.val + 1, h2i1_lt v⟩ := by
      have hts := tight_all_of_budget_le hS hbud ⟨r, hr_lt⟩ ⟨2 * v.val + 1, h2i1_lt v⟩
      have hv_lt : 2 * pvcLitVar Φ j t + 1 < 2 * Φ.numVars := by
        have := pvcLitVar_lt_numVars hj t; omega
      cases hpol : pvcLitPol Φ j t
      · have hτt : τ v = true := by cases h : τ v <;> [exact (hneq (h.trans hpol.symm)).elim; rfl]
        have htk7 : pvcTileKind Φ r (2 * v.val + 1) = 7 := by
          apply Fin.ext
          simp [pvcTileKind_def, pvcTileKindNat_def, hr0, hrR, hdiv, hmod, v, hv_lt, hpol]
        rw [htk7] at hts
        exact hts.2.resolve_left (hsig_true v hr1 hrM hτt)
      · have hτf : τ v = false := by
          cases h : τ v <;> [rfl; exact (hneq (h.trans hpol.symm)).elim]
        have htk6 : pvcTileKind Φ r (2 * v.val + 1) = 6 := by
          apply Fin.ext
          simp [pvcTileKind_def, pvcTileKindNat_def, hr0, hrR, hdiv, hmod, v, hv_lt, hpol]
        rw [htk6] at hts
        exact hts.2.resolve_left (hsig_false v hr1 hrM hτf)
    have h6_cross : ∀ (d : ℕ) (hd : 2 * v.val + 1 + d < 2 * V),
        (6 : Fin 66) ∈ localIndepSet Φ S ⟨r, hr_lt⟩
          ⟨2 * v.val + 1 + d, by dsimp only [pvcCols_def]; omega⟩ := by
      intro d
      induction d with
      | zero => intro _; exact h6_tap
      | succ k ih =>
        intro hk1
        have h6_prev := ih (by omega)
        have h4_out := not_horiz_both hS hr_lt
          (by dsimp only [pvcCols_def]; omega : 2 * v.val + 1 + k < pvcCols Φ)
          (by dsimp only [pvcCols_def]; omega : 2 * v.val + 1 + k + 1 < pvcCols Φ) h6_prev
        have htk8 : pvcTileKind Φ r (2 * v.val + 1 + k + 1) = 8 := by
          apply Fin.ext
          have hk1' : 2 * v.val + 1 + k + 1 < 2 * Φ.numVars := by omega
          have hle_no : ¬ 2 * v.val + 1 + k + 1 ≤ 2 * pvcLitVar Φ j t := by dsimp only [v]; omega
          have heq_no : 2 * v.val + 1 + k + 1 ≠ 2 * pvcLitVar Φ j t + 1 := by dsimp only [v]; omega
          simp only [pvcTileKind_def, pvcTileKindNat_def, hr0, hrR, hdiv, hmod, hk1', hle_no,
            heq_no, ↓reduceIte]
          rfl
        have hts8 := tight_all_of_budget_le hS hbud ⟨r, hr_lt⟩
          ⟨2 * v.val + 1 + k + 1, by dsimp only [pvcCols_def]; omega⟩
        rw [htk8] at hts8
        exact hts8.2.resolve_left h4_out
    have hlast_eq : 2 * v.val + 1 + (2 * V - 1 - (2 * v.val + 1)) = 2 * V - 1 := by
      have := v.isLt; omega
    have h2Vm1_lt : 2 * V - 1 < 2 * V := by have := pvc_numVars_pos_of_clauses_pos hM; omega
    have h6_end : (6 : Fin 66) ∈ localIndepSet Φ S ⟨r, hr_lt⟩
        ⟨2 * V - 1, by dsimp only [pvcCols_def]; omega⟩ := by
      have hc := h6_cross (2 * V - 1 - (2 * v.val + 1)) (by omega)
      convert hc using 2; exact Fin.ext hlast_eq.symm
    have h4_end := not_horiz_both hS hr_lt
      (by dsimp only [pvcCols_def]; omega : 2 * V - 1 < pvcCols Φ)
      (by dsimp only [pvcCols_def]; omega : (2 * V - 1) + 1 < pvcCols Φ) h6_end
    have hcol_eq : (⟨2 * V, h2V_lt⟩ : Fin (pvcCols Φ)) =
        ⟨(2 * V - 1) + 1, by dsimp only [pvcCols_def]; omega⟩ :=
      Fin.ext (by have := pvc_numVars_pos_of_clauses_pos hM; dsimp only; omega)
    rwa [hcol_eq]
  -- Conclude τ satisfies every clause of Φ:
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  refine ⟨τ, fun cl hcl ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
  rw [ThreeSATClause.satisfies_iff]
  by_contra hunsat; push Not at hunsat
  rcases hunsat with ⟨hn0, hn1, hn2⟩
  have hb0 := hfalse_lit_blocks_4 hj (t := 0) (by decide) (by
    simpa [pvcLitVar_def, pvcLitPol_def, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj] using hn0)
  have hb1 := hfalse_lit_blocks_4 hj (t := 1) (by decide) (by
    simpa [pvcLitVar_def, pvcLitPol_def, clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj] using hn1)
  have hb2 := hfalse_lit_blocks_4 hj (t := 2) (by decide) (by
    simpa [pvcLitVar_def, pvcLitPol_def, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj] using hn2)
  have h2V_nlt : ¬ 2 * V < 2 * Φ.numVars := by omega
  have htk_t0 : pvcTileKind Φ (3 * j + 1) (2 * V) = 5 := by
    apply Fin.ext
    have h2 : 3 * j + 1 ≠ pvcRows Φ - 1 := by dsimp only [pvcRows_def]; omega
    simp [pvcTileKind_def, pvcTileKindNat_def, h2, h2V_nlt, show (3 * j) % 3 = 0 by omega]
  have htk_t1 : pvcTileKind Φ (3 * j + 2) (2 * V) = 9 := by
    apply Fin.ext
    have h2 : 3 * j + 2 ≠ pvcRows Φ - 1 := by dsimp only [pvcRows_def]; omega
    simp [pvcTileKind_def, pvcTileKindNat_def, h2, h2V_nlt, show (3 * j + 1) % 3 = 1 by omega]
  have htk_t2 : pvcTileKind Φ (3 * j + 3) (2 * V) = 4 := by
    apply Fin.ext
    have h2 : 3 * j + 3 ≠ pvcRows Φ - 1 := by dsimp only [pvcRows_def]; omega
    simp [pvcTileKind_def, pvcTileKindNat_def, h2, h2V_nlt, show (3 * j + 2) % 3 = 2 by omega]
  have hts0 := tight_all_of_budget_le hS hbud
    ⟨3 * j + 1, by dsimp only [pvcRows_def]; omega⟩ ⟨2 * V, h2V_lt⟩
  rw [htk_t0] at hts0
  have h0_out := not_vert_both hS (by dsimp only [pvcRows_def]; omega : 3 * j + 1 < pvcRows Φ)
    (by dsimp only [pvcRows_def]; omega : 3 * j + 2 < pvcRows Φ) h2V_lt (hts0.resolve_left hb0)
  have hts2 := tight_all_of_budget_le hS hbud
    ⟨3 * j + 3, by dsimp only [pvcRows_def]; omega⟩ ⟨2 * V, h2V_lt⟩
  rw [htk_t2] at hts2
  have h2_out : (2 : Fin 66) ∉ localIndepSet Φ S
      ⟨3 * j + 2, by dsimp only [pvcRows_def]; omega⟩ ⟨2 * V, h2V_lt⟩ :=
    fun h2 ↦ not_vert_both hS (by dsimp only [pvcRows_def]; omega)
      (by dsimp only [pvcRows_def]; omega : 3 * j + 3 < pvcRows Φ) h2V_lt h2
      (hts2.resolve_right hb2)
  have hts1 := tight_all_of_budget_le hS hbud
    ⟨3 * j + 2, by dsimp only [pvcRows_def]; omega⟩ ⟨2 * V, h2V_lt⟩
  rw [htk_t1] at hts1
  exact hts1.elim h0_out fun h ↦ h.elim h2_out hb1

private def litTrue (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (j t : ℕ) : Bool :=
  if h : pvcLitVar Φ j t < Φ.numVars then τ ⟨pvcLitVar Φ j t, h⟩ == pvcLitPol Φ j t else false

private def winLit (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (j : ℕ) : ℕ :=
  if litTrue Φ τ j 0 then 0 else if litTrue Φ τ j 1 then 1 else 2

private lemma litTrue_winLit {Φ : ThreeSATInstance} {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ cl ∈ Φ.clauses, cl.Satisfies τ) {j : ℕ} (hj : j < Φ.clauses.length) :
    litTrue Φ τ j (winLit Φ τ j) = true := by
  have hsat := ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j]'hj) (List.getElem_mem hj))
  dsimp only [winLit]
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · rcases hsat with hs0 | hs1 | hs2
    · exfalso; apply h0
      simp [litTrue, pvcLitVar_def, pvcLitPol_def, clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj,
        hs0]
    · exfalso; apply h1
      simp [litTrue, pvcLitVar_def, pvcLitPol_def, clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj,
        hs1]
    · simp [litTrue, pvcLitVar_def, pvcLitPol_def, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj,
        hs2]

private def targetPorts (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (r c : ℕ) :
    Bool × Bool × Bool × Bool :=
  let R := pvcRows Φ; let V := Φ.numVars
  let valVar : ℕ → Bool := fun i ↦ if hi : i < V then τ ⟨i, hi⟩ else false
  if r = 0 then
    if c < 2 * V then
      let x := valVar (c / 2)
      if c % 2 = 0 then (false, x, false, !x) else (false, !x, x, false)
    else (false, false, false, false)
  else if r = R - 1 then
    if c < 2 * V then
      let x := valVar (c / 2)
      if c % 2 = 0 then (!x, false, false, x) else (x, false, !x, false)
    else (false, false, false, false)
  else
    let j := (r - 1) / 3; let t := (r - 1) % 3
    let lv := litTrue Φ τ j t
    if c < 2 * V then
      let x := valVar (c / 2)
      let sS0 := if c % 2 = 0 then !x else x
      let sN0 := if c % 2 = 0 then x else !x
      if c ≤ 2 * pvcLitVar Φ j t then (sS0, sN0, false, false)
      else if c = 2 * pvcLitVar Φ j t + 1 then (sS0, sN0, false, !lv)
      else (sS0, sN0, lv, !lv)
    else
      if t = 0 then (false, !lv, lv, false)
      else if t = 1 then
        let tw := winLit Φ τ j
        if tw = 0 then (true, false, false, false)
        else if tw = 1 then (false, false, true, false)
        else (false, true, false, false)
      else (!lv, false, lv, false)

private lemma targetPorts_valid {Φ : ThreeSATInstance} {τ : Fin Φ.numVars → Bool}
    {r c : ℕ} (hr : r < pvcRows Φ) (_hc : c < pvcCols Φ) :
    let p := targetPorts Φ τ r c
    pvcPortSpecValid (pvcTileKind Φ r c) p.1 p.2.1 p.2.2.1 p.2.2.2 = true := by
  dsimp only
  by_cases hr0 : r = 0
  · subst hr0
    simp only [targetPorts, pvcTileKind_def, pvcTileKindNat_def, ↓reduceIte]
    generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
    split_ifs <;> cases x <;> rfl
  by_cases hrR : r = pvcRows Φ - 1
  · simp only [targetPorts, pvcTileKind_def, pvcTileKindNat_def, hr0, ↓reduceIte]
    simp only [hrR, ↓reduceIte]
    generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
    split_ifs <;> cases x <;> rfl
  · have hj : (r - 1) / 3 < Φ.clauses.length := by dsimp only [pvcRows_def] at hr hrR; omega
    simp only [targetPorts, pvcTileKind_def, pvcTileKindNat_def, hr0, hrR, ↓reduceIte]
    by_cases hcV : c < 2 * Φ.numVars
    · simp only [hcV, ↓reduceIte]
      by_cases hle : c ≤ 2 * pvcLitVar Φ ((r - 1) / 3) ((r - 1) % 3)
      · simp only [hle, ↓reduceIte]
        generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
        by_cases hpar : c % 2 = 0 <;> simp only [hpar, ↓reduceIte] <;> cases x <;> rfl
      · simp only [hle, ↓reduceIte]
        by_cases heq : c = 2 * pvcLitVar Φ ((r - 1) / 3) ((r - 1) % 3) + 1
        · simp only [heq, ↓reduceIte]
          have hmod1 : (2 * pvcLitVar Φ ((r - 1) / 3) ((r - 1) % 3) + 1) % 2 = 1 := by omega
          have hdiv_v : (2 * pvcLitVar Φ ((r - 1) / 3) ((r - 1) % 3) + 1) / 2 =
              pvcLitVar Φ ((r - 1) / 3) ((r - 1) % 3) := by omega
          have hv_lt := pvcLitVar_lt_numVars hj ((r - 1) % 3)
          simp only [hmod1, one_ne_zero, ↓reduceIte, hdiv_v, hv_lt, ↓reduceDIte, litTrue]
          by_cases hp : pvcLitPol Φ ((r - 1) / 3) ((r - 1) % 3) = true
          · simp only [hp, ↓reduceIte]
            by_cases hτv : τ ⟨pvcLitVar Φ ((r - 1) / 3) ((r - 1) % 3), hv_lt⟩ = true
            · rw [hτv]; rfl
            · rw [Bool.not_eq_true] at hτv; rw [hτv]; rfl
          · rw [Bool.not_eq_true] at hp
            simp only [hp, Bool.false_eq_true, ↓reduceIte]
            by_cases hτv : τ ⟨pvcLitVar Φ ((r - 1) / 3) ((r - 1) % 3), hv_lt⟩ = true
            · rw [hτv]; rfl
            · rw [Bool.not_eq_true] at hτv; rw [hτv]; rfl
        · simp only [heq, ↓reduceIte]
          generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
          generalize litTrue Φ τ ((r - 1) / 3) ((r - 1) % 3) = lv
          by_cases hpar : c % 2 = 0 <;> simp only [hpar, ↓reduceIte] <;>
            cases x <;> cases lv <;> rfl
    · simp only [hcV, ↓reduceIte]
      generalize litTrue Φ τ ((r - 1) / 3) ((r - 1) % 3) = lv
      by_cases ht0 : (r - 1) % 3 = 0
      · simp only [ht0, ↓reduceIte]; cases lv <;> rfl
      by_cases ht1 : (r - 1) % 3 = 1
      · simp only [ht1, ↓reduceIte]
        by_cases hw0 : winLit Φ τ ((r - 1) / 3) = 0
        · simp only [hw0, ↓reduceIte]; rfl
        by_cases hw1 : winLit Φ τ ((r - 1) / 3) = 1
        · simp only [hw1, ↓reduceIte]; rfl
        · simp only [hw0, hw1, ↓reduceIte]; rfl
      · simp only [ht0, ht1, ↓reduceIte]; cases lv <;> rfl

private lemma targetPorts_vert_compat {Φ : ThreeSATInstance} {τ : Fin Φ.numVars → Bool}
    (hM : 1 ≤ Φ.clauses.length) (hτ : ∀ cl ∈ Φ.clauses, cl.Satisfies τ)
    {r c : ℕ} (hr1 : r + 1 < pvcRows Φ) (_hc : c < pvcCols Φ) :
    ¬ ((targetPorts Φ τ r c).2.1 = true ∧ (targetPorts Φ τ (r + 1) c).1 = true) := by
  have hR5 := pvcRows_ge_five hM
  have hr_ne_R : r ≠ pvcRows Φ - 1 := by omega
  have hr1_ne_0 : r + 1 ≠ 0 := by omega
  have hR_ne_0 : pvcRows Φ - 1 ≠ 0 := by omega
  by_cases hcV : c < 2 * Φ.numVars
  · have hN0 : (targetPorts Φ τ r c).2.1 =
        (if c % 2 = 0 then (if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false)
         else !(if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false)) := by
      dsimp only [targetPorts]
      by_cases hr0 : r = 0
      · simp only [hr0, hcV, ↓reduceIte]
        generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
        split_ifs <;> rfl
      · simp only [hr0, hr_ne_R, hcV, ↓reduceIte]
        generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
        split_ifs <;> rfl
    have hS0 : (targetPorts Φ τ (r + 1) c).1 =
        (if c % 2 = 0 then !(if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false)
         else (if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false)) := by
      dsimp only [targetPorts]
      by_cases hr1R : r + 1 = pvcRows Φ - 1
      · simp only [hr1R, hR_ne_0, hcV, ↓reduceIte]
        generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
        split_ifs <;> rfl
      · simp only [hr1_ne_0, hr1R, hcV, ↓reduceIte]
        generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
        split_ifs <;> rfl
    rw [hN0, hS0]
    generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
    split_ifs <;> cases x <;> decide
  · by_cases hr0 : r = 0
    · subst hr0; simp [targetPorts, hcV]
    by_cases hr1R : r + 1 = pvcRows Φ - 1
    · simp [targetPorts, hr1R, hR_ne_0, hcV]
    · have hj : (r - 1) / 3 < Φ.clauses.length := by dsimp only [pvcRows_def] at hr1 hr1R; omega
      have hlw := litTrue_winLit hτ hj
      have ht_cases : (r - 1) % 3 = 0 ∨ (r - 1) % 3 = 1 ∨ (r - 1) % 3 = 2 := by omega
      rcases ht_cases with ht0 | ht1 | ht2
      · have hj' : r / 3 = (r - 1) / 3 := by omega
        have ht' : r % 3 = 1 := by omega
        dsimp only [targetPorts]
        simp only [Nat.add_sub_cancel, hr0, hr_ne_R, hr1_ne_0, hr1R, hcV, ht0, hj', ht',
          one_ne_zero, ↓reduceIte]
        by_cases hw0 : winLit Φ τ ((r - 1) / 3) = 0
        · rw [hw0] at hlw; rw [hlw]; simp
        · by_cases hw1 : winLit Φ τ ((r - 1) / 3) = 1 <;> simp [hw0, hw1]
      · have hj' : r / 3 = (r - 1) / 3 := by omega
        have ht' : r % 3 = 2 := by omega
        have h20 : (2 : ℕ) ≠ 0 := by decide
        have h21 : (2 : ℕ) ≠ 1 := by decide
        dsimp only [targetPorts]
        simp only [Nat.add_sub_cancel, hr0, hr_ne_R, hr1_ne_0, hr1R, hcV, ht1, hj', ht',
          one_ne_zero, h20, h21, ↓reduceIte]
        by_cases hw0 : winLit Φ τ ((r - 1) / 3) = 0
        · simp [hw0]
        by_cases hw1 : winLit Φ τ ((r - 1) / 3) = 1
        · simp [hw1]
        · have hw2 : winLit Φ τ ((r - 1) / 3) = 2 := by
            unfold winLit at hw0 hw1 ⊢; split_ifs at hw0 hw1 ⊢ <;> omega
          rw [hw2] at hlw; rw [hlw]; simp
      · dsimp only [targetPorts]
        simp only [hr0, hr_ne_R, hr1_ne_0, hr1R, hcV, ht2, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        simp

private lemma targetPorts_horiz_compat {Φ : ThreeSATInstance} {τ : Fin Φ.numVars → Bool}
    (hM : 1 ≤ Φ.clauses.length) (hτ : ∀ cl ∈ Φ.clauses, cl.Satisfies τ)
    {r c : ℕ} (hr : r < pvcRows Φ) (hc1 : c + 1 < pvcCols Φ) :
    ¬ ((targetPorts Φ τ r c).2.2.2 = true ∧ (targetPorts Φ τ r (c + 1)).2.2.1 = true) := by
  have hR5 := pvcRows_ge_five hM
  have hR_ne_0 : pvcRows Φ - 1 ≠ 0 := by omega
  have hcV : c < 2 * Φ.numVars := by dsimp only [pvcCols_def] at hc1; omega
  by_cases hr0 : r = 0
  · subst hr0
    dsimp only [targetPorts]; simp only [hcV, ↓reduceIte]
    by_cases hpar : c % 2 = 0
    · have hc1V : c + 1 < 2 * Φ.numVars := by omega
      have hdiv_eq : (c + 1) / 2 = c / 2 := by omega
      have hpar1 : (c + 1) % 2 ≠ 0 := by omega
      simp only [hpar, hc1V, hpar1, ↓reduceIte, hdiv_eq]
      generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
      cases x <;> decide
    · simp [hpar]
  by_cases hrR : r = pvcRows Φ - 1
  · dsimp only [targetPorts]; simp only [hrR, hR_ne_0, hcV, ↓reduceIte]
    by_cases hpar : c % 2 = 0
    · have hc1V : c + 1 < 2 * Φ.numVars := by omega
      have hdiv_eq : (c + 1) / 2 = c / 2 := by omega
      have hpar1 : (c + 1) % 2 ≠ 0 := by omega
      simp only [hpar, hc1V, hpar1, ↓reduceIte, hdiv_eq]
      generalize (if hi : c / 2 < Φ.numVars then τ ⟨c / 2, hi⟩ else false) = x
      cases x <;> decide
    · simp [hpar]
  · have hj : (r - 1) / 3 < Φ.clauses.length := by dsimp only [pvcRows_def] at hr hrR; omega
    have hlw := litTrue_winLit hτ hj
    dsimp only [targetPorts]; simp only [hr0, hrR, hcV, ↓reduceIte]
    set j := (r - 1) / 3
    set t := (r - 1) % 3
    by_cases hle : c ≤ 2 * pvcLitVar Φ j t
    · simp only [hle, ↓reduceIte]; simp
    · simp only [hle, ↓reduceIte]
      have hE0 : (if c = 2 * pvcLitVar Φ j t + 1 then
          (if c % 2 = 0 then !(if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false)
           else if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false,
           if c % 2 = 0 then if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false
           else !(if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false),
           false, !litTrue Φ τ j t)
        else
          (if c % 2 = 0 then !(if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false)
           else if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false,
           if c % 2 = 0 then if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false
           else !(if hi : c / 2 < Φ.numVars then τ ⟨_, hi⟩ else false),
           litTrue Φ τ j t, !litTrue Φ τ j t)).2.2.2 = !litTrue Φ τ j t := by
        split_ifs <;> rfl
      rw [hE0]
      by_cases hc1V : c + 1 < 2 * Φ.numVars
      · have hgt1 : ¬ c + 1 ≤ 2 * pvcLitVar Φ j t := by omega
        have hne1 : c + 1 ≠ 2 * pvcLitVar Φ j t + 1 := by omega
        simp only [hc1V, hgt1, hne1, ↓reduceIte]
        cases litTrue Φ τ j t <;> simp
      · simp only [hc1V, ↓reduceIte]
        by_cases ht0 : t = 0
        · simp only [ht0, ↓reduceIte]; cases litTrue Φ τ j 0 <;> simp
        by_cases ht1 : t = 1
        · simp only [ht1, ↓reduceIte]
          by_cases hw0 : winLit Φ τ j = 0
          · simp [hw0]
          by_cases hw1 : winLit Φ τ j = 1
          · rw [hw1] at hlw; rw [hlw]; simp
          · simp [hw0, hw1]
        · simp only [ht0, ht1, ↓reduceIte]; cases litTrue Φ τ j t <;> simp

private lemma completeness_pvcNonempty {Φ : ThreeSATInstance} (hM : 1 ≤ Φ.clauses.length)
    (hsat : Φ ∈ threeSATLanguage) :
    ∃ S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66)),
      (pvcNonemptyGraph Φ).IsIndepSet (S : Set _) ∧ pvcTotalBudget Φ ≤ S.card := by
  obtain ⟨τ, hτ⟩ := (mem_threeSATLanguage_iff.mp hsat)
  let pickTile : ∀ (r : Fin (pvcRows Φ)) (c : Fin (pvcCols Φ)), Finset (Fin 66) :=
    fun r c ↦ (exists_tight_indepSet_pvcTileGraph (targetPorts_valid (τ := τ) r.isLt c.isLt)).choose
  have hpick_spec : ∀ (r : Fin (pvcRows Φ)) (c : Fin (pvcCols Φ)),
      let S_rc := pickTile r c
      let p := targetPorts Φ τ r.val c.val
      (pvcTileGraph (pvcTileKind Φ r.val c.val)).IsIndepSet (S_rc : Set (Fin 66)) ∧
      S_rc.card = pvcTileBudget (pvcTileKind Φ r.val c.val) ∧
      decide ((0 : Fin 66) ∈ S_rc) = p.1 ∧
      decide ((2 : Fin 66) ∈ S_rc) = p.2.1 ∧
      decide ((4 : Fin 66) ∈ S_rc) = p.2.2.1 ∧
      decide ((6 : Fin 66) ∈ S_rc) = p.2.2.2 ∧
      (1 : Fin 66) ∉ S_rc ∧ (3 : Fin 66) ∉ S_rc ∧ (5 : Fin 66) ∉ S_rc ∧ (7 : Fin 66) ∉ S_rc :=
    fun r c ↦ (exists_tight_indepSet_pvcTileGraph (targetPorts_valid (τ :=
        τ) r.isLt c.isLt)).choose_spec
  let S : Finset (Fin (pvcRows Φ * pvcCols Φ * 66)) :=
    Finset.univ.filter fun u ↦
      pvcSlot Φ u ∈ pickTile ⟨pvcRow Φ u, pvcRow_lt Φ u⟩ ⟨pvcCol Φ u, pvcCol_lt Φ u⟩
  have hlocal_eq : ∀ (r : Fin (pvcRows Φ)) (c : Fin (pvcCols Φ)),
      localIndepSet Φ S r c = pickTile r c := fun r c ↦ by
    ext s; simp only [mem_localIndepSet_iff, S, Finset.mem_filter, Finset.mem_univ, true_and,
      pvcSlot_pvcVid]
    have hr_eq : (⟨pvcRow Φ (pvcVid Φ r.isLt c.isLt s), pvcRow_lt Φ _⟩ : Fin (pvcRows Φ)) = r :=
      Fin.ext (pvcRow_pvcVid Φ r.isLt c.isLt s)
    have hc_eq : (⟨pvcCol Φ (pvcVid Φ r.isLt c.isLt s), pvcCol_lt Φ _⟩ : Fin (pvcCols Φ)) = c :=
      Fin.ext (pvcCol_pvcVid Φ r.isLt c.isLt s)
    rw [hr_eq, hc_eq]
  have hcard : S.card = pvcTotalBudget Φ := by
    rw [card_eq_sum_localIndepSet Φ S]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hlocal_eq r c, (hpick_spec r c).2.1]
  refine ⟨S, ?_, hcard.ge⟩
  intro u hu v hv _ hadj
  simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hdir_false : ∀ {a b : Fin (pvcRows Φ * pvcCols Φ * 66)},
      pvcSlot Φ a ∈ pickTile ⟨pvcRow Φ a, pvcRow_lt Φ a⟩ ⟨pvcCol Φ a, pvcCol_lt Φ a⟩ →
      pvcSlot Φ b ∈ pickTile ⟨pvcRow Φ b, pvcRow_lt Φ b⟩ ⟨pvcCol Φ b, pvcCol_lt Φ b⟩ →
      pvcDirAdj Φ a.val b.val = true → False := by
    intro a b ha hb hdir
    let ra : Fin (pvcRows Φ) := ⟨pvcRow Φ a, pvcRow_lt Φ a⟩
    let ca : Fin (pvcCols Φ) := ⟨pvcCol Φ a, pvcCol_lt Φ a⟩
    let rb : Fin (pvcRows Φ) := ⟨pvcRow Φ b, pvcRow_lt Φ b⟩
    let cb : Fin (pvcCols Φ) := ⟨pvcCol Φ b, pvcCol_lt Φ b⟩
    change pvcSlot Φ a ∈ pickTile ra ca at ha
    change pvcSlot Φ b ∈ pickTile rb cb at hb
    have hsa := hpick_spec ra ca; have hsb := hpick_spec rb cb
    rcases (pvcDirAdj_iff Φ a b).mp hdir with
      ⟨hr_eq, hc_eq, ht | hb0 | hb1 | hb2 | hb3⟩ | ⟨hr_eq, hc_eq, hv_lk⟩ | ⟨hr_eq, hc_eq, hh_lk⟩
    · have hrb : rb = ra := Fin.ext hr_eq.symm
      have hcb : cb = ca := Fin.ext hc_eq.symm
      have hb' : pvcSlot Φ b ∈ pickTile ra ca := by rwa [hrb, hcb] at hb
      exact hsa.1 ha hb' ht.ne ht
    · have hrb : rb = ra := Fin.ext hr_eq.symm; have hcb : cb = ca := Fin.ext hc_eq.symm
      have hb' : (1 : Fin 66) ∈ pickTile ra ca := by
        rw [← show pvcSlot Φ b = 1 from Fin.ext hb0.2.2, ← hrb, ← hcb]; exact hb
      exact hsa.2.2.2.2.2.2.1 hb'
    · have hrb : rb = ra := Fin.ext hr_eq.symm; have hcb : cb = ca := Fin.ext hc_eq.symm
      have hb' : (3 : Fin 66) ∈ pickTile ra ca := by
        rw [← show pvcSlot Φ b = 3 from Fin.ext hb1.2.2, ← hrb, ← hcb]; exact hb
      exact hsa.2.2.2.2.2.2.2.1 hb'
    · have hrb : rb = ra := Fin.ext hr_eq.symm; have hcb : cb = ca := Fin.ext hc_eq.symm
      have hb' : (5 : Fin 66) ∈ pickTile ra ca := by
        rw [← show pvcSlot Φ b = 5 from Fin.ext hb2.2.2, ← hrb, ← hcb]; exact hb
      exact hsa.2.2.2.2.2.2.2.2.1 hb'
    · have hrb : rb = ra := Fin.ext hr_eq.symm; have hcb : cb = ca := Fin.ext hc_eq.symm
      have hb' : (7 : Fin 66) ∈ pickTile ra ca := by
        rw [← show pvcSlot Φ b = 7 from Fin.ext hb3.2.2, ← hrb, ← hcb]; exact hb
      exact hsa.2.2.2.2.2.2.2.2.2 hb'
    · rcases hv_lk with ⟨ha2, hb0⟩ | ⟨_, hb1⟩
      · have hN0_t : (targetPorts Φ τ ra.val ca.val).2.1 = true := by
          rw [← hsa.2.2.2.1, decide_eq_true_eq, ← show pvcSlot Φ a = 2 from Fin.ext ha2]; exact ha
        have hS0_t : (targetPorts Φ τ (ra.val + 1) ca.val).1 = true := by
          have hb_eq : (targetPorts Φ τ rb.val cb.val).1 = true := by
            rw [← hsb.2.2.1, decide_eq_true_eq, ← show pvcSlot Φ b = 0 from Fin.ext hb0]; exact hb
          rwa [show rb.val = ra.val + 1 from hr_eq, show cb.val = ca.val from hc_eq] at hb_eq
        exact targetPorts_vert_compat hM hτ (hr_eq ▸ rb.isLt) ca.isLt ⟨hN0_t, hS0_t⟩
      · exact hsb.2.2.2.2.2.2.1 (by rwa [← show pvcSlot Φ b = 1 from Fin.ext hb1])
    · rcases hh_lk with ⟨ha6, hb4⟩ | ⟨_, hb5⟩
      · have hE0_t : (targetPorts Φ τ ra.val ca.val).2.2.2 = true := by
          rw [← hsa.2.2.2.2.2.1, decide_eq_true_eq, ← show pvcSlot Φ a = 6 from Fin.ext ha6]
          exact ha
        have hW0_t : (targetPorts Φ τ ra.val (ca.val + 1)).2.2.1 = true := by
          have hb_eq : (targetPorts Φ τ rb.val cb.val).2.2.1 = true := by
            rw [← hsb.2.2.2.2.1, decide_eq_true_eq, ← show pvcSlot Φ b = 4 from Fin.ext hb4]
            exact hb
          rwa [show rb.val = ra.val from hr_eq, show cb.val = ca.val + 1 from hc_eq] at hb_eq
        exact targetPorts_horiz_compat hM hτ ra.isLt (hc_eq ▸ cb.isLt) ⟨hE0_t, hW0_t⟩
      · exact hsb.2.2.2.2.2.2.2.2.1 (by rwa [← show pvcSlot Φ b = 5 from Fin.ext hb5])
  change pvcGridAdjBool Φ u.val v.val = true at hadj
  simp only [pvcGridAdjBool_def, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true] at hadj
  exact hadj.2.elim (hdir_false hu hv) (hdir_false hv hu)

/-- Exact Karp language equivalence: `pvcGridInstance Φ ∈ vertexCoverLanguage` if and only if
`Φ ∈ threeSATLanguage`. -/
theorem pvcGridInstance_mem_vertexCoverLanguage_iff (Φ : ThreeSATInstance) :
    pvcGridInstance Φ ∈ vertexCoverLanguage ↔ Φ ∈ threeSATLanguage := by
  dsimp only [pvcGridInstance_def]
  split_ifs with hM
  · have hvc : ((⟨4, SimpleGraph.completeGraph (Fin 4)⟩ : SimpleGraph.FinGraph), 3) ∈
        vertexCoverLanguage := by
      rw [mem_vertexCoverLanguage_iff_vertexCoverNum_le]
      change (SimpleGraph.completeGraph (Fin 4)).vertexCoverNum ≤ 3
      rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      decide
    have hsat : Φ ∈ threeSATLanguage := by
      rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
      refine ⟨fun _ ↦ false, fun c hc ↦ ?_⟩
      have hnil : Φ.clauses = [] := List.eq_nil_of_length_eq_zero hM
      rw [hnil] at hc; nomatch hc
    exact iff_of_true hvc hsat
  · have hM1 : 1 ≤ Φ.clauses.length := by omega
    have hR5 := pvcRows_ge_five hM1; have hC3 := pvcCols_ge_three hM1
    obtain ⟨hblo, hbhi⟩ := pvcTotalBudget_bounds Φ
    have hB_pos : 1 ≤ pvcTotalBudget Φ := by nlinarith
    have hB_lt : pvcTotalBudget Φ < pvcRows Φ * pvcCols Φ * 66 := by nlinarith
    have hnot_le : ¬ pvcRows Φ * pvcCols Φ * 66 ≤ pvcNonemptyTarget Φ := by
      dsimp only [pvcNonemptyTarget_def]; omega
    have hsub_eq : pvcRows Φ * pvcCols Φ * 66 - pvcNonemptyTarget Φ = pvcTotalBudget Φ := by
      dsimp only [pvcNonemptyTarget_def]; omega
    rw [mem_vertexCoverLanguage_iff_independentSet]
    dsimp only [pvcNonemptyFinGraph_def]
    simp only [hnot_le, false_or, hsub_eq, mem_independentSetLanguage_iff_exists_isIndepSet_le]
    exact ⟨fun ⟨S, hS, hbud⟩ ↦ soundness_pvcNonempty hM1 hS hbud, completeness_pvcNonempty hM1⟩

end LanguageEquivalence

/-! ### Section 2: Polynomial-Time Computability (`computableInPolyTime_pvcGridInstance`) -/

section PolyTime

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma of_encode_eq_id {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private def flatPvcTileTable : List Bool :=
  (List.range (10 * 4356)).map fun idx ↦
    pvcTileAdjNat (idx / 4356) ((idx % 4356) / 66) (idx % 66)

private lemma pvcTileAdjNat_eq_flatTable_getD (tk s₁ s₂ : ℕ) :
    pvcTileAdjNat tk s₁ s₂ =
      (decide (tk < 10) && decide (s₁ < 66) && decide (s₂ < 66) &&
        flatPvcTileTable.getD (tk * 4356 + s₁ * 66 + s₂) false) := by
  by_cases h : tk < 10 ∧ s₁ < 66 ∧ s₂ < 66
  · rcases h with ⟨htk, hs₁, hs₂⟩
    let idx := tk * 4356 + s₁ * 66 + s₂
    have hidx : idx < flatPvcTileTable.length := by simp [flatPvcTileTable, idx]; omega
    simp only [htk, hs₁, hs₂, decide_true, Bool.true_and]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    simp only [flatPvcTileTable, List.getElem_map, List.getElem_range]
    congr 1 <;> (dsimp only [idx]; omega)
  · have hfalse : (decide (tk < 10) && decide (s₁ < 66) && decide (s₂ < 66)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [pvcTileAdjNat_def, h, hfalse]

private lemma ppvcTileAdjNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {ftk fs₁ fs₂ : α → ℕ}
    (htk : ComputableInPolyTime ea unaryUnit ftk)
    (hs₁ : ComputableInPolyTime ea unaryUnit fs₁)
    (hs₂ : ComputableInPolyTime ea unaryUnit fs₂) :
    ComputableInPolyTime ea encodeBool (fun a ↦ pvcTileAdjNat (ftk a) (fs₁ a) (fs₂ a)) := by
  refine ((((plt htk (pconst 10)).and (plt hs₁ (pconst 66))).and (plt hs₂ (pconst 66))).and
      (pgetD (pconst (eb := (id : List Bool → List Bool)) flatPvcTileTable)
        (padd (padd (pmul htk (pconst 4356)) (pmul hs₁ (pconst 66))) hs₂))).of_eq fun a ↦ ?_
  exact (pvcTileAdjNat_eq_flatTable_getD (ftk a) (fs₁ a) (fs₂ a)).symm

private lemma computableInPolyTime_pvcRows :
    ComputableInPolyTime encodeThreeSAT unaryUnit pvcRows :=
  padd (pmul (pconst 3) computableInPolyTime_numClauses_threeSAT) (pconst 2)

private lemma computableInPolyTime_pvcCols :
    ComputableInPolyTime encodeThreeSAT unaryUnit pvcCols :=
  padd (pmul (pconst 2) computableInPolyTime_numVars_threeSAT) (pconst 1)

private lemma computableInPolyTime_pvcTileKindNat :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ pvcTileKindNat q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q ↦ q.1) := pfst
  have hr : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1) := psnd.comp pfst
  have hc : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.2) := psnd.comp psnd
  have hR := hΦ.comp computableInPolyTime_pvcRows
  have hV := hΦ.comp computableInPolyTime_numVars_threeSAT
  have h2V := pmul (pconst 2) hV
  have hj := pdiv (psub hr (pconst 1)) (pconst 3)
  have ht := pmod (psub hr (pconst 1)) (pconst 3)
  have hΦj := hΦ.prodMk hj
  have hv1 := hΦj.comp computableInPolyTime_clauseLit1Var
  have hv2 := hΦj.comp computableInPolyTime_clauseLit2Var
  have hv3 := hΦj.comp computableInPolyTime_clauseLit3Var
  have hp1 := hΦj.comp computableInPolyTime_clauseLit1Pol
  have hp2 := hΦj.comp computableInPolyTime_clauseLit2Pol
  have hp3 := hΦj.comp computableInPolyTime_clauseLit3Pol
  have hv := ComputableInPolyTime.ite (peq ht (pconst 0)) hv1
    (ComputableInPolyTime.ite (peq ht (pconst 1)) hv2 hv3)
  have hpol := ComputableInPolyTime.ite (peq ht (pconst 0)) hp1
    (ComputableInPolyTime.ite (peq ht (pconst 1)) hp2 hp3)
  have h2v := pmul (pconst 2) hv
  have heven := peq (pmod hc (pconst 2)) (pconst 0)
  have hrow0 : ComputableInPolyTime enc unaryUnit _ := ComputableInPolyTime.ite (plt hc h2V)
    (ComputableInPolyTime.ite heven (pconst 2) (pconst 5)) (pconst 0)
  have hrowTop : ComputableInPolyTime enc unaryUnit _ := ComputableInPolyTime.ite (plt hc h2V)
    (ComputableInPolyTime.ite heven (pconst 3) (pconst 4)) (pconst 0)
  have hrowMid : ComputableInPolyTime enc unaryUnit _ := ComputableInPolyTime.ite (plt hc h2V)
    (ComputableInPolyTime.ite (ple hc h2v) (pconst 1)
      (ComputableInPolyTime.ite (peq hc (padd h2v (pconst 1)))
        (ComputableInPolyTime.ite hpol (pconst 6) (pconst 7))
        (pconst 8)))
    (ComputableInPolyTime.ite (peq ht (pconst 0)) (pconst 5)
      (ComputableInPolyTime.ite (peq ht (pconst 1)) (pconst 9) (pconst 4)))
  refine (ComputableInPolyTime.ite (peq hr (pconst 0)) hrow0
    (ComputableInPolyTime.ite (peq hr (psub hR (pconst 1))) hrowTop hrowMid)).of_eq
    fun ⟨Φ, r, c⟩ ↦ ?_
  dsimp only [pvcTileKindNat_def, pvcLitVar_def, pvcLitPol_def, Function.comp_apply]
  simp only [decide_eq_true_eq]

private lemma computableInPolyTime_pvcDirAdj :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ pvcDirAdj q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q ↦ q.1) := pfst
  have hu : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1) := psnd.comp pfst
  have hv : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.2) := psnd.comp psnd
  have hR := hΦ.comp computableInPolyTime_pvcRows
  have hC := hΦ.comp computableInPolyTime_pvcCols
  have hN := pmul (pmul hR hC) (pconst 66)
  have hru := pdiv (pdiv hu (pconst 66)) hC
  have hcu := pmod (pdiv hu (pconst 66)) hC
  have hsu := pmod hu (pconst 66)
  have hrv := pdiv (pdiv hv (pconst 66)) hC
  have hcv := pmod (pdiv hv (pconst 66)) hC
  have hsv := pmod hv (pconst 66)
  have htk := (hΦ.prodMk (hru.prodMk hcu)).comp computableInPolyTime_pvcTileKindNat
  have hsame := (peq hru hrv).and (peq hcu hcv)
  have hc0 := ((peq hru (pconst 0)).and (peq hsu (pconst 0))).and (peq hsv (pconst 1))
  have hc1 := ((peq hru (psub hR (pconst 1))).and (peq hsu (pconst 2))).and (peq hsv (pconst 3))
  have hc2 := ((peq hcu (pconst 0)).and (peq hsu (pconst 4))).and (peq hsv (pconst 5))
  have hc3 := ((peq hcu (psub hC (pconst 1))).and (peq hsu (pconst 6))).and (peq hsv (pconst 7))
  have hintra := hsame.and
    (((((ppvcTileAdjNat htk hsu hsv).or hc0).or hc1).or hc2).or hc3)
  have hvlink := ((peq hrv (padd hru (pconst 1))).and (peq hcv hcu)).and
    (((peq hsu (pconst 2)).and (peq hsv (pconst 0))).or
     ((peq hsu (pconst 3)).and (peq hsv (pconst 1))))
  have hhlink := ((peq hrv hru).and (peq hcv (padd hcu (pconst 1)))).and
    (((peq hsu (pconst 6)).and (peq hsv (pconst 4))).or
     ((peq hsu (pconst 7)).and (peq hsv (pconst 5))))
  refine (((plt hu hN).and (plt hv hN)).and ((hintra.or hvlink).or hhlink)).of_eq
    fun ⟨Φ, u, v⟩ ↦ ?_
  dsimp only [pvcDirAdj_def, Function.comp_apply]

private lemma getElem?_flatMap_const' {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) :
    ∀ (L : List α) (k j : ℕ), j < m →
      (L.flatMap f)[k * m + j]? = L[k]?.bind fun a ↦ (f a)[j]?
  | [], _, _, _ => rfl
  | _ :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const' hf as k j hj

private lemma computableInPolyTime_pvcNonemptyFinGraph :
    ComputableInPolyTime encodeThreeSAT SimpleGraph.encodeFinGraph pvcNonemptyFinGraph := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ ↦ q.1) := pfst
  have hk : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.2) := psnd
  have hN0 := pmul (pmul computableInPolyTime_pvcRows computableInPolyTime_pvcCols) (pconst 66)
  have hN := hΦ.comp hN0
  have hu := pdiv hk hN
  have hv := pmod hk hN
  have hdirUV := (hΦ.prodMk (hu.prodMk hv)).comp computableInPolyTime_pvcDirAdj
  have hdirVU := (hΦ.prodMk (hv.prodMk hu)).comp computableInPolyTime_pvcDirAdj
  have hentry := (peq hu hv).not.and (hdirUV.or hdirVU)
  refine of_encode_eq_id ((pmul hN0 hN0).build_bool_list hentry) fun Φ ↦ ?_
  let J := pvcNonemptyFinGraph Φ
  have hpos : 0 < J.1 := pvcNumVerts_pos Φ
  refine List.ext_getElem
      (by simp only [SimpleGraph.length_encodeFinGraph, List.length_map, List.length_range]; rfl)
      fun k hk1 hk2 ↦ ?_
  rw [SimpleGraph.length_encodeFinGraph] at hk1
  let u : Fin J.1 := ⟨k / J.1, Nat.div_lt_of_lt_mul hk1⟩
  let v : Fin J.1 := ⟨k % J.1, Nat.mod_lt k hpos⟩
  have hmul : u.val * J.1 + v.val = k := by
    dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k J.1
  have hget : (SimpleGraph.encodeFinGraph J)[k]? =
      some (let _ := Classical.decRel J.2.Adj; decide (J.2.Adj u v)) := by
    rw [SimpleGraph.encodeFinGraph_def, ← hmul,
      getElem?_flatMap_const' (m := J.1) (fun _ ↦ by simp) _ u.val v.val v.isLt]
    simp [u.isLt, v.isLt]
  have hkJ : k < (SimpleGraph.encodeFinGraph J).length := by
    rw [SimpleGraph.length_encodeFinGraph]; exact hk1
  have hval : (SimpleGraph.encodeFinGraph J)[k]'hkJ =
      (let _ := Classical.decRel J.2.Adj; decide (J.2.Adj u v)) :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hget)
  rw [hval]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, Function.comp_apply]
  change pvcGridAdjBool Φ u.val v.val = true ↔ _
  simp only [pvcGridAdjBool_def, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, u, v, J, pvcNonemptyFinGraph_def]

private lemma length_filter_range_eq_sum_fin (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((List.range n).filter fun k ↦ decide (P k)).length =
      ∑ i : Fin n, if P i.val then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Fin.sum_univ_castSucc]
    by_cases h : P n <;> simp [h]

private lemma pvcTotalBudget_eq_count_crossovers (Φ : ThreeSATInstance) :
    pvcTotalBudget Φ =
      25 * (pvcRows Φ * pvcCols Φ) +
        ((List.range (pvcRows Φ * pvcCols Φ)).filter fun cell ↦
          decide (pvcTileKindNat Φ (cell / pvcCols Φ) (cell % pvcCols Φ) = 8)).length := by
  let R := pvcRows Φ; let C := pvcCols Φ
  have hCpos := pvcCols_pos Φ
  have hsplit : pvcTotalBudget Φ =
      25 * (R * C) + ∑ r : Fin R, ∑ c : Fin C,
        if pvcTileKindNat Φ r.val c.val = 8 then 1 else 0 := by
    dsimp only [pvcTotalBudget_def]
    have hterm : ∀ (r : Fin R) (c : Fin C),
        pvcTileBudget (pvcTileKind Φ r.val c.val) =
          25 + if pvcTileKindNat Φ r.val c.val = 8 then 1 else 0 := fun r c ↦ by
      rw [pvcTileBudget_eq_twentyFive_add]
      congr 1; simp [Fin.ext_iff, pvcTileKind_def]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hsplit]; congr 1
  rw [length_filter_range_eq_sum_fin (R * C)
      (fun cell ↦ pvcTileKindNat Φ (cell / C) (cell % C) = 8),
    ← Fintype.sum_prod_type']
  let e : Fin R × Fin C ≃ Fin (R * C) :=
    { toFun := fun ⟨r, c⟩ ↦ ⟨r.val * C + c.val, by
        have hr1 : r.val + 1 ≤ R := r.isLt; have hc1 : c.val < C := c.isLt; nlinarith⟩
      invFun := fun i ↦ (⟨i.val / C, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩,
        ⟨i.val % C, Nat.mod_lt _ hCpos⟩)
      left_inv := fun ⟨r, c⟩ ↦ by
        ext <;> dsimp only
        · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hCpos,
            Nat.div_eq_of_lt c.isLt, zero_add]
        · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
      right_inv := fun i ↦ Fin.ext
          (by dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod i.val C) }
  refine Fintype.sum_equiv e _ _ fun ⟨r, c⟩ ↦ ?_
  have hl := e.left_inv (r, c)
  have hr_eq : (e (r, c)).val / C = r.val := congrArg (fun p : Fin R × Fin C ↦ p.1.val) hl
  have hc_eq : (e (r, c)).val % C = c.val := congrArg (fun p : Fin R × Fin C ↦ p.2.val) hl
  rw [hr_eq, hc_eq]

private lemma computableInPolyTime_pvcTotalBudget :
    ComputableInPolyTime encodeThreeSAT unaryUnit pvcTotalBudget := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ ↦ q.1) := pfst
  have hcell : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.2) := psnd
  have hRC := pmul computableInPolyTime_pvcRows computableInPolyTime_pvcCols
  have hC := hΦ.comp computableInPolyTime_pvcCols
  have hr := pdiv hcell hC
  have hc := pmod hcell hC
  have htk := (hΦ.prodMk (hr.prodMk hc)).comp computableInPolyTime_pvcTileKindNat
  have hcross := hRC.count_lt (peq htk (pconst 8))
  refine (padd (pmul (pconst 25) hRC) hcross).of_eq fun Φ ↦ ?_
  exact (pvcTotalBudget_eq_count_crossovers Φ).symm

private lemma computableInPolyTime_pvcNonemptyTarget :
    ComputableInPolyTime encodeThreeSAT unaryUnit pvcNonemptyTarget :=
  psub (pmul (pmul computableInPolyTime_pvcRows computableInPolyTime_pvcCols) (pconst 66))
    computableInPolyTime_pvcTotalBudget

/-- `pvcGridInstance` is computable in polynomial time from `encodeThreeSAT` to
`encodeIndependentSet`. -/
theorem computableInPolyTime_pvcGridInstance :
    ComputableInPolyTime encodeThreeSAT encodeIndependentSet pvcGridInstance := by
  have hcond := peq computableInPolyTime_numClauses_threeSAT (pconst 0)
  have hthen : ComputableInPolyTime encodeThreeSAT encodeIndependentSet
      (fun _ ↦ ((⟨4, SimpleGraph.completeGraph (Fin 4)⟩ : SimpleGraph.FinGraph), 3)) :=
    pconst ((⟨4, SimpleGraph.completeGraph (Fin 4)⟩ : SimpleGraph.FinGraph), 3)
  have helse : ComputableInPolyTime encodeThreeSAT encodeIndependentSet
      (fun Φ ↦ (pvcNonemptyFinGraph Φ, pvcNonemptyTarget Φ)) :=
    computableInPolyTime_pvcNonemptyFinGraph.prodMk computableInPolyTime_pvcNonemptyTarget
  refine (ComputableInPolyTime.ite hcond hthen helse).of_eq fun Φ ↦ ?_
  simp [pvcGridInstance_def]

end PolyTime

end Computability

end
