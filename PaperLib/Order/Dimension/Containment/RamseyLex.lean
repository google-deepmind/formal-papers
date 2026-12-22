module

public import PaperLib.Order.Dimension.Containment.Defs

import PaperLib.Order.Dimension.Containment.Basic
import PaperLib.Combinatorics.Ramsey.ProductHypergraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lexicographic Radius Normalization for Sphere Containment Orders

This module establishes the $(2, 2, 2)$ product hypergraph Ramsey coordinate normalization for
Euclidean closed-ball inclusion representations of finite three-dimensional chain products
`Fin M × Fin M × Fin M`, proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Order.IsLexRad`: predicate asserting that a radius function on `Fin M × Fin M × Fin M`
  is strictly monotone along the product order and strictly ordered lexicographically by the third
  coordinate `k`, then the second coordinate `j`.

## Main results

- `PaperLib.Order.strictMono_radius_of_inclusionRep`: strict poset monotonicity of radii in any
  closed-ball inclusion representation of a partial order in `ℝ^k` (`k ≥ 1`).
- `PaperLib.Order.exists_lex_subgrid`: Ramsey normalization extracting, for every `M ≥ 4`, a
  sufficiently large `N` such that any positive-radius closed-ball inclusion representation of
  `Fin N × Fin N × Fin N` in `ℝ^k` (`k ≥ 1`) contains an order-embedded subgrid of side `M` whose
  radii satisfy `PaperLib.Order.IsLexRad`.

## References

* S. Felsner, P. C. Fishburn, and W. T. Trotter, *Finite three dimensional partial orders which are
  not sphere orders*, Discrete Mathematics 201 (1999), no. 1–3, 101–132,
  doi:10.1016/S0012-365X(98)00314-8.
* Kira Adaricheva, Arav Agarwal, Na'ama Nevo, *Representation of convex geometries of convex
  dimension 3 by spheres*, arXiv:2308.07384 (2023) (source licensed under CC BY 4.0).
-/

public section

open Metric Order

namespace PaperLib.Order

private def permIso0 (M : ℕ) : Fin M × Fin M × Fin M ≃o Fin M × Fin M × Fin M :=
  OrderIso.refl _

private def permIso1 (M : ℕ) : Fin M × Fin M × Fin M ≃o Fin M × Fin M × Fin M where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv p := by rcases p with ⟨_, _, _⟩; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl
  map_rel_iff' := @fun p q ↦ by
    rcases p with ⟨a₁, b₁, c₁⟩
    rcases q with ⟨a₂, b₂, c₂⟩
    change (b₁ ≤ b₂ ∧ a₁ ≤ a₂ ∧ c₁ ≤ c₂) ↔ (a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂)
    tauto

private def permIso2 (M : ℕ) : Fin M × Fin M × Fin M ≃o Fin M × Fin M × Fin M where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, p.2.1)
  left_inv p := by rcases p with ⟨_, _, _⟩; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl
  map_rel_iff' := @fun p q ↦ by
    rcases p with ⟨a₁, b₁, c₁⟩
    rcases q with ⟨a₂, b₂, c₂⟩
    change (a₁ ≤ a₂ ∧ c₁ ≤ c₂ ∧ b₁ ≤ b₂) ↔ (a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂)
    tauto

private def permIso3 (M : ℕ) : Fin M × Fin M × Fin M ≃o Fin M × Fin M × Fin M where
  toFun p := (p.2.2, p.2.1, p.1)
  invFun p := (p.2.2, p.2.1, p.1)
  left_inv p := by rcases p with ⟨_, _, _⟩; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl
  map_rel_iff' := @fun p q ↦ by
    rcases p with ⟨a₁, b₁, c₁⟩
    rcases q with ⟨a₂, b₂, c₂⟩
    change (c₁ ≤ c₂ ∧ b₁ ≤ b₂ ∧ a₁ ≤ a₂) ↔ (a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂)
    tauto

private def permIso4 (M : ℕ) : Fin M × Fin M × Fin M ≃o Fin M × Fin M × Fin M where
  toFun p := (p.2.1, p.2.2, p.1)
  invFun p := (p.2.2, p.1, p.2.1)
  left_inv p := by rcases p with ⟨_, _, _⟩; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl
  map_rel_iff' := @fun p q ↦ by
    rcases p with ⟨a₁, b₁, c₁⟩
    rcases q with ⟨a₂, b₂, c₂⟩
    change (b₁ ≤ b₂ ∧ c₁ ≤ c₂ ∧ a₁ ≤ a₂) ↔ (a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂)
    tauto

private def permIso5 (M : ℕ) : Fin M × Fin M × Fin M ≃o Fin M × Fin M × Fin M where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv p := by rcases p with ⟨_, _, _⟩; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl
  map_rel_iff' := @fun p q ↦ by
    rcases p with ⟨a₁, b₁, c₁⟩
    rcases q with ⟨a₂, b₂, c₂⟩
    change (c₁ ≤ c₂ ∧ a₁ ≤ a₂ ∧ b₁ ≤ b₂) ↔ (a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂)
    tauto

/-- In any Euclidean closed-ball inclusion representation of a partial order `P` in `ℝ^k`
(`k ≥ 1`) with nonnegative radii, strict order `p < q` implies strict radius increase
`r p < r q`. -/
theorem strictMono_radius_of_inclusionRep {k : ℕ} (hk : 1 ≤ k) {P : Type*} [PartialOrder P]
    {c : P → EuclideanSpace ℝ (Fin k)} {r : P → ℝ} (hr0 : ∀ p, 0 ≤ r p)
    (hrep : IsInclusionRep (fun p ↦ closedBall (c p) (r p))) {p q : P} (hpq : p < q) :
    r p < r q := by
  have hsub : closedBall (c p) (r p) ⊆ closedBall (c q) (r q) := hrep.subset_of_le hpq.le
  rw [PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk (hr0 p)] at hsub
  have hle : r p ≤ r q := by linarith [dist_nonneg (x := c p) (y := c q)]
  refine lt_of_le_of_ne hle fun heq ↦ hpq.not_ge ?_
  have hd0 : dist (c p) (c q) = 0 := by linarith [dist_nonneg (x := c p) (y := c q)]
  have hcpq : c p = c q := dist_eq_zero.mp hd0
  refine hrep.le_of_subset ?_
  rw [PaperLib.EuclideanSpace.closedBall_subset_closedBall_iff hk (hr0 q), hcpq, dist_self,
    heq, zero_add]

private lemma pair_orderEmb_zero_one {M : ℕ} {x y : Fin M} (hxy : x < y) :
    ({x, y} : Finset (Fin M)).orderEmbOfFin (Finset.card_pair hxy.ne) 0 = x ∧
      ({x, y} : Finset (Fin M)).orderEmbOfFin (Finset.card_pair hxy.ne) 1 = y := by
  let f : Fin 2 ↪o Fin M :=
    { toFun := fun i ↦ if i = 0 then x else y
      inj' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [hxy.ne, hxy.ne']
      map_rel_iff' := @fun i j ↦ by
        fin_cases i <;> fin_cases j
        · change x ≤ x ↔ (0 : Fin 2) ≤ 0; exact iff_of_true le_rfl le_rfl
        · change x ≤ y ↔ (0 : Fin 2) ≤ 1; exact iff_of_true hxy.le (by decide)
        · change y ≤ x ↔ (1 : Fin 2) ≤ 0; exact iff_of_false hxy.not_ge (by decide)
        · change y ≤ y ↔ (1 : Fin 2) ≤ 1; exact iff_of_true le_rfl le_rfl }
  have hfs : ∀ i : Fin 2, f i ∈ ({x, y} : Finset (Fin M)) := fun i ↦ by
    fin_cases i
    · change x ∈ ({x, y} : Finset (Fin M)); simp
    · change y ∈ ({x, y} : Finset (Fin M)); simp
  have huniq : f = ({x, y} : Finset (Fin M)).orderEmbOfFin (Finset.card_pair hxy.ne) :=
    Finset.orderEmbOfFin_unique' (Finset.card_pair hxy.ne) hfs
  have hf0 : f 0 = x := by change (if (0 : Fin 2) = 0 then x else y) = x; exact ite_eq_left rfl
  have hf1 : f 1 = y := by
    change (if (1 : Fin 2) = 0 then x else y) = y; exact ite_eq_right (by decide)
  constructor
  · exact (congrArg (fun g : Fin 2 ↪o Fin M ↦ g 0) huniq).symm.trans hf0
  · exact (congrArg (fun g : Fin 2 ↪o Fin M ↦ g 1) huniq).symm.trans hf1

/-- A radius function `r` on `Fin M × Fin M × Fin M` is lexicographically ordered if it is
strictly monotone along the product poset, strictly ordered across distinct third coordinates
`k₁ < k₂`, and (for equal `k`) strictly ordered across distinct second coordinates `j₁ < j₂`. -/
structure IsLexRad {M : ℕ} (r : Fin M × Fin M × Fin M → ℝ) : Prop where
  mono_poset : ∀ x y : Fin M × Fin M × Fin M, x < y → r x < r y
  k_lt : ∀ i₁ j₁ i₂ j₂ k₁ k₂ : Fin M, k₁ < k₂ → r (i₁, j₁, k₁) < r (i₂, j₂, k₂)
  j_lt : ∀ i₁ i₂ j₁ j₂ k : Fin M, j₁ < j₂ → r (i₁, j₁, k) < r (i₂, j₂, k)

/-- **Ramsey Lexicographic Subgrid Lemma**: for every `M ≥ 4`, there exists `N : ℕ` such that
every positive-radius closed-ball inclusion representation of `Fin N × Fin N × Fin N` in `ℝ^k`
(`k ≥ 1`) restricts along an order embedding (and coordinate permutation) to a positive-radius
representation of `Fin M × Fin M × Fin M` whose radii satisfy `PaperLib.Order.IsLexRad`. -/
theorem exists_lex_subgrid (M : ℕ) (hM : 4 ≤ M) :
    ∃ N : ℕ, ∀ {k : ℕ}, 1 ≤ k →
      ∀ (c : Fin N × Fin N × Fin N → EuclideanSpace ℝ (Fin k))
      (r : Fin N × Fin N × Fin N → ℝ), (∀ x, 0 < r x) →
      IsInclusionRep (fun x ↦ closedBall (c x) (r x)) →
      ∃ (c' : Fin M × Fin M × Fin M → EuclideanSpace ℝ (Fin k))
        (r' : Fin M × Fin M × Fin M → ℝ),
        (∀ x, 0 < r' x) ∧ IsInclusionRep (fun x ↦ closedBall (c' x) (r' x)) ∧ IsLexRad r' := by
  classical
  let κ := Fin 9 → Bool
  obtain ⟨N₁, N₂, N₃, hR⟩ := PaperLib.Finset.exists_isProdHypergraphRamsey₃ 2 2 2
    (fun _ : κ ↦ M + 1) (fun _ : κ ↦ M + 1) (fun _ : κ ↦ M + 1)
  let N := max N₁ (max N₂ N₃)
  have hRN : PaperLib.Finset.IsProdHypergraphRamsey₃ 2 2 2 (Fin N) (Fin N) (Fin N)
      (fun _ : κ ↦ M + 1) (fun _ : κ ↦ M + 1) (fun _ : κ ↦ M + 1) :=
    hR.of_embedding (Fin.castLEEmb (le_max_left _ _))
      (Fin.castLEEmb ((le_max_left _ _).trans (le_max_right _ _)))
      (Fin.castLEEmb ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨N, fun {k} hk c r hrpos hrep ↦ ?_⟩
  let col : {e₁ : Finset (Fin N) // e₁.card = 2} × {e₂ : Finset (Fin N) // e₂.card = 2} ×
      {e₃ : Finset (Fin N) // e₃.card = 2} → κ := fun p t ↦
    let e₁ := p.1.val.orderEmbOfFin p.1.property
    let e₂ := p.2.1.val.orderEmbOfFin p.2.1.property
    let e₃ := p.2.2.val.orderEmbOfFin p.2.2.property
    let i₀ := e₁ 0; let i₁ := e₁ 1
    let j₀ := e₂ 0; let j₁ := e₂ 1
    let k₀ := e₃ 0; let k₁ := e₃ 1
    match t with
    | 0 => decide (r (i₁, j₀, k₀) < r (i₀, j₁, k₀))
    | 1 => decide (r (i₀, j₁, k₀) < r (i₁, j₀, k₀))
    | 2 => decide (r (i₀, j₁, k₀) < r (i₀, j₀, k₁))
    | 3 => decide (r (i₀, j₀, k₁) < r (i₀, j₁, k₀))
    | 4 => decide (r (i₁, j₀, k₀) < r (i₀, j₀, k₁))
    | 5 => decide (r (i₀, j₀, k₁) < r (i₁, j₀, k₀))
    | 6 => decide (r (i₁, j₁, k₀) < r (i₀, j₀, k₁))
    | 7 => decide (r (i₁, j₀, k₁) < r (i₀, j₁, k₀))
    | 8 => decide (r (i₀, j₁, k₁) < r (i₁, j₀, k₀))
  obtain ⟨col₀, g₁, g₂, g₃, hmono⟩ := hRN.exists_orderEmb col
  let gEmb : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) ↪o Fin N × Fin N × Fin N :=
    { toFun := fun x ↦ (g₁ x.1, g₂ x.2.1, g₃ x.2.2)
      inj' := fun a b hab ↦ by
        rcases a with ⟨a₁, a₂, a₃⟩; rcases b with ⟨b₁, b₂, b₃⟩
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext (g₁.injective hab.1)
          (Prod.ext (g₂.injective hab.2.1) (g₃.injective hab.2.2))
      map_rel_iff' := @fun a b ↦ by
        rcases a with ⟨a₁, a₂, a₃⟩; rcases b with ⟨b₁, b₂, b₃⟩
        change (g₁ a₁ ≤ g₁ b₁ ∧ g₂ a₂ ≤ g₂ b₂ ∧ g₃ a₃ ≤ g₃ b₃) ↔
          (a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ a₃ ≤ b₃)
        simp }
  let r₀ : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) → ℝ := fun x ↦ r (gEmb x)
  have hr₀_pos : ∀ x, 0 < r₀ x := fun x ↦ hrpos _
  have hr₀_rep : IsInclusionRep (fun x ↦ closedBall (c (gEmb x)) (r₀ x)) :=
    hrep.comp_orderEmbedding gEmb
  have hr₀_mono : ∀ x y, x < y → r₀ x < r₀ y := fun x y hxy ↦
    strictMono_radius_of_inclusionRep hk (fun z ↦ (hr₀_pos z).le) hr₀_rep hxy
  have hcol_eval : ∀ {i₀ i₁ j₀ j₁ k₀ k₁ : Fin (M + 1)},
      i₀ < i₁ → j₀ < j₁ → k₀ < k₁ →
      (decide (r₀ (i₁, j₀, k₀) < r₀ (i₀, j₁, k₀)) = col₀ 0 ∧
       decide (r₀ (i₀, j₁, k₀) < r₀ (i₁, j₀, k₀)) = col₀ 1 ∧
       decide (r₀ (i₀, j₁, k₀) < r₀ (i₀, j₀, k₁)) = col₀ 2 ∧
       decide (r₀ (i₀, j₀, k₁) < r₀ (i₀, j₁, k₀)) = col₀ 3 ∧
       decide (r₀ (i₁, j₀, k₀) < r₀ (i₀, j₀, k₁)) = col₀ 4 ∧
       decide (r₀ (i₀, j₀, k₁) < r₀ (i₁, j₀, k₀)) = col₀ 5 ∧
       decide (r₀ (i₁, j₁, k₀) < r₀ (i₀, j₀, k₁)) = col₀ 6 ∧
       decide (r₀ (i₁, j₀, k₁) < r₀ (i₀, j₁, k₀)) = col₀ 7 ∧
       decide (r₀ (i₀, j₁, k₁) < r₀ (i₁, j₀, k₀)) = col₀ 8) := by
    intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
    have hg := hmono {i₀, i₁} (Finset.card_pair hi.ne) {j₀, j₁} (Finset.card_pair hj.ne)
      {k₀, k₁} (Finset.card_pair hk'.ne)
    have hpi : ({g₁ i₀, g₁ i₁} : Finset (Fin N)) =
      ({i₀, i₁} : Finset (Fin (M + 1))).map g₁.toEmbedding := by
      ext z; simp
    have hpj : ({g₂ j₀, g₂ j₁} : Finset (Fin N)) =
      ({j₀, j₁} : Finset (Fin (M + 1))).map g₂.toEmbedding := by
      ext z; simp
    have hpk : ({g₃ k₀, g₃ k₁} : Finset (Fin N)) =
      ({k₀, k₁} : Finset (Fin (M + 1))).map g₃.toEmbedding := by
      ext z; simp
    have hi_emb := pair_orderEmb_zero_one (g₁.strictMono hi)
    have hj_emb := pair_orderEmb_zero_one (g₂.strictMono hj)
    have hk_emb := pair_orderEmb_zero_one (g₃.strictMono hk')
    have h0 : col _ 0 = col₀ 0 := congrFun hg 0
    have h1 : col _ 1 = col₀ 1 := congrFun hg 1
    have h2 : col _ 2 = col₀ 2 := congrFun hg 2
    have h3 : col _ 3 = col₀ 3 := congrFun hg 3
    have h4 : col _ 4 = col₀ 4 := congrFun hg 4
    have h5 : col _ 5 = col₀ 5 := congrFun hg 5
    have h6 : col _ 6 = col₀ 6 := congrFun hg 6
    have h7 : col _ 7 = col₀ 7 := congrFun hg 7
    have h8 : col _ 8 = col₀ 8 := congrFun hg 8
    simp only [col, hpi.symm, hpj.symm, hpk.symm, hi_emb.1, hi_emb.2, hj_emb.1, hj_emb.2,
      hk_emb.1, hk_emb.2] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have h01 : (0 : Fin (M + 1)) < 1 := by
    change (0 : ℕ) < 1 % (M + 1); rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h02 : (0 : Fin (M + 1)) < 2 := by
    change (0 : ℕ) < 2 % (M + 1); rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h03 : (0 : Fin (M + 1)) < 3 := by
    change (0 : ℕ) < 3 % (M + 1); rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h23 : (2 : Fin (M + 1)) < 3 := by
    change 2 % (M + 1) < 3 % (M + 1)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h12 : (1 : Fin (M + 1)) < 2 := by
    change 1 % (M + 1) < 2 % (M + 1)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hne12 : col₀ 0 = true ∨ col₀ 1 = true := by
    by_contra h
    simp only [not_or, Bool.not_eq_true] at h
    have ha := hcol_eval h01 h01 h01
    have hb := hcol_eval h01 h02 h01
    rw [h.1, decide_eq_false_iff_not] at ha hb
    rw [h.2, decide_eq_false_iff_not] at ha hb
    have hlt : r₀ (0, 1, 0) < r₀ (0, 2, 0) := by
      refine hr₀_mono _ _ ?_
      rw [lt_iff_le_not_ge]
      exact ⟨⟨le_rfl, h12.le, le_rfl⟩, fun hx ↦ h12.not_ge hx.2.1⟩
    linarith
  have hne23 : col₀ 2 = true ∨ col₀ 3 = true := by
    by_contra h
    simp only [not_or, Bool.not_eq_true] at h
    have ha := hcol_eval h01 h01 h01
    have hb := hcol_eval h01 h01 h02
    rw [h.1, decide_eq_false_iff_not] at ha hb
    rw [h.2, decide_eq_false_iff_not] at ha hb
    have hlt : r₀ (0, 0, 1) < r₀ (0, 0, 2) := by
      refine hr₀_mono _ _ ?_
      rw [lt_iff_le_not_ge]
      exact ⟨⟨le_rfl, le_rfl, h12.le⟩, fun hx ↦ h12.not_ge hx.2.2⟩
    linarith
  have hne13 : col₀ 4 = true ∨ col₀ 5 = true := by
    by_contra h
    simp only [not_or, Bool.not_eq_true] at h
    have ha := hcol_eval h01 h01 h01
    have hb := hcol_eval h01 h01 h02
    rw [h.1, decide_eq_false_iff_not] at ha hb
    rw [h.2, decide_eq_false_iff_not] at ha hb
    have hlt : r₀ (0, 0, 1) < r₀ (0, 0, 2) := by
      refine hr₀_mono _ _ ?_
      rw [lt_iff_le_not_ge]
      exact ⟨⟨le_rfl, le_rfl, h12.le⟩, fun hx ↦ h12.not_ge hx.2.2⟩
    linarith
  have hperm : ∃ π : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) ≃o
      Fin (M + 1) × Fin (M + 1) × Fin (M + 1),
      (∀ {i₀ i₁ j₀ j₁ k₀ k₁}, i₀ < i₁ → j₀ < j₁ → k₀ < k₁ →
        r₀ (π (i₁, j₀, k₀)) < r₀ (π (i₀, j₁, k₀))) ∧
      (∀ {i₀ i₁ j₀ j₁ k₀ k₁}, i₀ < i₁ → j₀ < j₁ → k₀ < k₁ →
        r₀ (π (i₀, j₁, k₀)) < r₀ (π (i₀, j₀, k₁))) ∧
      (∀ {i₀ i₁ j₀ j₁ k₀ k₁}, i₀ < i₁ → j₀ < j₁ → k₀ < k₁ →
        r₀ (π (i₁, j₀, k₀)) < r₀ (π (i₀, j₀, k₁))) ∧
      (∀ {i₀ i₁ j₀ j₁ k₀ k₁}, i₀ < i₁ → j₀ < j₁ → k₀ < k₁ →
        r₀ (π (i₁, j₁, k₀)) < r₀ (π (i₀, j₀, k₁))) := by
    have hbase := hcol_eval h01 h01 h01
    have hstep4 : ∀ (π : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) ≃o
        Fin (M + 1) × Fin (M + 1) × Fin (M + 1)) (b : Bool),
        (∀ {i₀ i₁ j₀ j₁ k₀ k₁}, i₀ < i₁ → j₀ < j₁ → k₀ < k₁ →
          r₀ (π (i₁, j₀, k₀)) < r₀ (π (i₀, j₁, k₀))) →
        (∀ {i₀ i₁ j₀ j₁ k₀ k₁}, i₀ < i₁ → j₀ < j₁ → k₀ < k₁ →
          r₀ (π (i₀, j₁, k₀)) < r₀ (π (i₀, j₀, k₁))) →
        (∀ {i₀ i₁ j₀ j₁ k₀ k₁}, i₀ < i₁ → j₀ < j₁ → k₀ < k₁ →
          decide (r₀ (π (i₁, j₁, k₀)) < r₀ (π (i₀, j₀, k₁))) = b) →
        (∀ {i₀ i₁ j₀ j₁ k₀ k₁}, i₀ < i₁ → j₀ < j₁ → k₀ < k₁ →
          r₀ (π (i₁, j₁, k₀)) < r₀ (π (i₀, j₀, k₁))) := by
      intro π b hA hB hb
      cases b
      · exfalso
        have hbad := hb h01 h01 h01
        simp only [decide_eq_false_iff_not, not_lt] at hbad
        have h1 : r₀ (π (1, 1, 0)) < r₀ (π (1, 2, 0)) := by
          refine hr₀_mono _ _ (π.strictMono ?_)
          rw [lt_iff_le_not_ge]
          exact ⟨⟨le_rfl, h12.le, le_rfl⟩, fun hx ↦ h12.not_ge hx.2.1⟩
        have h2 : r₀ (π (1, 2, 0)) < r₀ (π (0, 3, 0)) := hA h01 h23 h01
        have h3 : r₀ (π (0, 3, 0)) < r₀ (π (0, 0, 1)) := hB h01 h03 h01
        linarith
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true (hb hi hj hk')
    rcases hne12 with h12' | h21' <;> rcases hne23 with h23' | h32' <;>
      rcases hne13 with h13' | h31'
    · refine ⟨permIso0 (M + 1), ?_, ?_, ?_, hstep4 (permIso0 (M + 1)) (col₀ 6) ?_ ?_ ?_⟩
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hi hj hk').1.trans h12')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hi hj hk').2.2.1.trans h23')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hi hj hk').2.2.2.2.1.trans h13')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hi hj hk').1.trans h12')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hi hj hk').2.2.1.trans h23')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact (hcol_eval hi hj hk').2.2.2.2.2.2.1
    · exfalso
      have ha := of_decide_eq_true (hbase.1.trans h12')
      have hb := of_decide_eq_true (hbase.2.2.1.trans h23')
      have hc := of_decide_eq_true (hbase.2.2.2.2.2.1.trans h31')
      linarith
    · refine ⟨permIso2 (M + 1), ?_, ?_, ?_, hstep4 (permIso2 (M + 1)) (col₀ 7) ?_ ?_ ?_⟩
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hi hk' hj).2.2.2.2.1.trans h13')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hi hk' hj).2.2.2.1.trans h32')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hi hk' hj).1.trans h12')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hi hk' hj).2.2.2.2.1.trans h13')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hi hk' hj).2.2.2.1.trans h32')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact (hcol_eval hi hk' hj).2.2.2.2.2.2.2.1
    · refine ⟨permIso4 (M + 1), ?_, ?_, ?_, hstep4 (permIso4 (M + 1)) (col₀ 7) ?_ ?_ ?_⟩
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hj hk' hi).2.2.2.2.2.1.trans h31')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hj hk' hi).1.trans h12')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hj hk' hi).2.2.2.1.trans h32')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hj hk' hi).2.2.2.2.2.1.trans h31')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hj hk' hi).1.trans h12')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact (hcol_eval hj hk' hi).2.2.2.2.2.2.2.1
    · refine ⟨permIso1 (M + 1), ?_, ?_, ?_, hstep4 (permIso1 (M + 1)) (col₀ 6) ?_ ?_ ?_⟩
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hj hi hk').2.1.trans h21')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hj hi hk').2.2.2.2.1.trans h13')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hj hi hk').2.2.1.trans h23')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hj hi hk').2.1.trans h21')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hj hi hk').2.2.2.2.1.trans h13')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact (hcol_eval hj hi hk').2.2.2.2.2.2.1
    · refine ⟨permIso5 (M + 1), ?_, ?_, ?_, hstep4 (permIso5 (M + 1)) (col₀ 8) ?_ ?_ ?_⟩
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hk' hi hj).2.2.1.trans h23')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hk' hi hj).2.2.2.2.2.1.trans h31')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hk' hi hj).2.1.trans h21')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hk' hi hj).2.2.1.trans h23')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hk' hi hj).2.2.2.2.2.1.trans h31')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact (hcol_eval hk' hi hj).2.2.2.2.2.2.2.2
    · exfalso
      have ha := of_decide_eq_true (hbase.2.1.trans h21')
      have hb := of_decide_eq_true (hbase.2.2.2.1.trans h32')
      have hc := of_decide_eq_true (hbase.2.2.2.2.1.trans h13')
      linarith
    · refine ⟨permIso3 (M + 1), ?_, ?_, ?_, hstep4 (permIso3 (M + 1)) (col₀ 8) ?_ ?_ ?_⟩
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hk' hj hi).2.2.2.1.trans h32')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hk' hj hi).2.1.trans h21')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hk' hj hi).2.2.2.2.2.1.trans h31')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hk' hj hi).2.2.2.1.trans h32')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact of_decide_eq_true ((hcol_eval hk' hj hi).2.1.trans h21')
      · intro i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk'
        exact (hcol_eval hk' hj hi).2.2.2.2.2.2.2.2
  obtain ⟨π, hA, hB, hC, hD⟩ := hperm
  let castEmb : Fin M × Fin M × Fin M ↪o Fin (M + 1) × Fin (M + 1) × Fin (M + 1) :=
    { toFun := fun x ↦ (x.1.castSucc, x.2.1.castSucc, x.2.2.castSucc)
      inj' := fun a b hab ↦ by
        rcases a with ⟨a₁, a₂, a₃⟩; rcases b with ⟨b₁, b₂, b₃⟩
        simp only [Prod.mk.injEq, Fin.castSucc_inj] at hab
        exact Prod.ext hab.1 (Prod.ext hab.2.1 hab.2.2)
      map_rel_iff' := @fun a b ↦ by
        rcases a with ⟨a₁, a₂, a₃⟩; rcases b with ⟨b₁, b₂, b₃⟩
        change (a₁.castSucc ≤ b₁.castSucc ∧ a₂.castSucc ≤ b₂.castSucc ∧
            a₃.castSucc ≤ b₃.castSucc) ↔ (a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ a₃ ≤ b₃)
        simp }
  let castPi : Fin M × Fin M × Fin M ↪o Fin (M + 1) × Fin (M + 1) × Fin (M + 1) :=
    castEmb.trans π.toOrderEmbedding
  let fullEmb : Fin M × Fin M × Fin M ↪o Fin N × Fin N × Fin N :=
    castPi.trans gEmb
  refine ⟨fun x ↦ c (fullEmb x), fun x ↦ r (fullEmb x), fun x ↦ hrpos _,
    hrep.comp_orderEmbedding fullEmb, ?_⟩
  have hmono' : ∀ x y : Fin M × Fin M × Fin M, x < y → r (fullEmb x) < r (fullEmb y) :=
    fun x y hxy ↦ hr₀_mono _ _ (castPi.strictMono hxy)
  have hj_lt : ∀ i₁ i₂ j₁ j₂ k : Fin M, j₁ < j₂ →
      r (fullEmb (i₁, j₁, k)) < r (fullEmb (i₂, j₂, k)) := by
    intro i₁ i₂ j₁ j₂ k hj
    rcases le_or_gt i₁ i₂ with hi | hi
    · refine hmono' _ _ ?_
      rw [lt_iff_le_not_ge]
      exact ⟨⟨hi, hj.le, le_rfl⟩, fun hx ↦ hj.not_ge hx.2.1⟩
    · exact hA (Fin.castSucc_lt_castSucc_iff.mpr hi)
        (Fin.castSucc_lt_castSucc_iff.mpr hj) (Fin.castSucc_lt_last k)
  have hk_lt : ∀ i₁ j₁ i₂ j₂ k₁ k₂ : Fin M, k₁ < k₂ →
      r (fullEmb (i₁, j₁, k₁)) < r (fullEmb (i₂, j₂, k₂)) := by
    intro i₁ j₁ i₂ j₂ k₁ k₂ hk'
    rcases le_or_gt i₁ i₂ with hi | hi <;> rcases le_or_gt j₁ j₂ with hj | hj
    · refine hmono' _ _ ?_
      rw [lt_iff_le_not_ge]
      exact ⟨⟨hi, hj, hk'.le⟩, fun hx ↦ hk'.not_ge hx.2.2⟩
    · rcases eq_or_lt_of_le hi with rfl | hi'
      · exact hB (Fin.castSucc_lt_last i₁)
          (Fin.castSucc_lt_castSucc_iff.mpr hj) (Fin.castSucc_lt_castSucc_iff.mpr hk')
      · refine lt_trans (hmono' (i₁, j₁, k₁) (i₂, j₁, k₁) ?_) ?_
        · rw [lt_iff_le_not_ge]
          exact ⟨⟨hi'.le, le_rfl, le_rfl⟩, fun hx ↦ hi'.not_ge hx.1⟩
        · exact hB (Fin.castSucc_lt_last i₂)
            (Fin.castSucc_lt_castSucc_iff.mpr hj) (Fin.castSucc_lt_castSucc_iff.mpr hk')
    · rcases eq_or_lt_of_le hj with rfl | hj'
      · exact hC (Fin.castSucc_lt_castSucc_iff.mpr hi)
          (Fin.castSucc_lt_last j₁) (Fin.castSucc_lt_castSucc_iff.mpr hk')
      · refine lt_trans (hmono' (i₁, j₁, k₁) (i₁, j₂, k₁) ?_) ?_
        · rw [lt_iff_le_not_ge]
          exact ⟨⟨le_rfl, hj'.le, le_rfl⟩, fun hx ↦ hj'.not_ge hx.2.1⟩
        · exact hC (Fin.castSucc_lt_castSucc_iff.mpr hi)
            (Fin.castSucc_lt_last j₂) (Fin.castSucc_lt_castSucc_iff.mpr hk')
    · exact hD (Fin.castSucc_lt_castSucc_iff.mpr hi)
        (Fin.castSucc_lt_castSucc_iff.mpr hj) (Fin.castSucc_lt_castSucc_iff.mpr hk')
  exact ⟨hmono', hk_lt, hj_lt⟩

end PaperLib.Order
