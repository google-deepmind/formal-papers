/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Zykov Addition--Contraction and Whitney Clique-Overlap Factorization

This module builds on `PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial` to establish
Zykov's addition--contraction form for non-adjacent vertices and Whitney's separating-clique
overlap factorization on finite simple graphs, together with a nontrivial clique-gluing benchmark on
the $3$-vertex path $P_3$.

## Main declarations

* `SimpleGraph.chromaticPolynomial_eq_sup_edge_add_contractEdge`: Zykov's addition--contraction
  identity $P(H; X) = P(H + uv; X) + P(H / uv; X)$ for distinct non-adjacent vertices `u ≠ v`.
* `SimpleGraph.chromaticPolynomial_mul_complete_of_clique_sep`: Whitney's clique-overlap
  factorization $P(H; X) P(\top_{V_1 \cap V_2}; X) = P(H[V_1]; X) P(H[V_2]; X)$.
* `SimpleGraph.chromaticPolynomial_path_fin_three_of_clique_sep`: concrete $1$-clique overlap
  computation on the $3$-vertex path on `Fin 3` yielding $P(P_3; X) = X(X - 1)^2$.

## References

* Graham Farr, Kerri Morgan, *Graph polynomials: some questions on the edge*, arXiv:2406.15746
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Function

universe u

namespace SimpleGraph

section CliqueGluing

/-- **Zykov's Addition--Contraction Recurrence**: for distinct non-adjacent vertices `u ≠ v` in
a simple graph `H` on a finite vertex type `V`,
$P(H; X) = P(H + uv; X) + P(H / uv; X)$. -/
theorem chromaticPolynomial_eq_sup_edge_add_contractEdge {V : Type*} [Finite V]
    {H : SimpleGraph V} {u v : V} (hne : u ≠ v) (hnadj : ¬ H.Adj u v) :
    (PaperLib.Combinatorics.chromaticPolynomial H) =
      (PaperLib.Combinatorics.chromaticPolynomial (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)})) +
        (PaperLib.Combinatorics.chromaticPolynomial (H.contractEdge s(u, v))) := by
  rw [chromaticPolynomial_sup_fromEdgeSet_singleton hne hnadj, sub_add_cancel]

private def topColoringEquivEmbedding (X : Type*) (C : Type*) :
    (⊤ : SimpleGraph X).Coloring C ≃ (X ↪ C) where
  toFun c := ⟨c, fun x y hxy ↦ by_contra fun hne ↦ c.valid hne hxy⟩
  invFun f := Coloring.mk f fun hne ↦ f.injective.ne hne
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private lemma exists_perm_comp_embedding {S : Type*} [Finite S] {q : ℕ}
    (φ₁ φ₂ : S ↪ Fin q) : ∃ σ : Equiv.Perm (Fin q), ∀ x : S, σ (φ₁ x) = φ₂ x := by
  classical
  cases nonempty_fintype S
  let eOn : Set.range φ₁ ≃ Set.range φ₂ :=
    (Equiv.ofInjective φ₁ φ₁.injective).symm.trans (Equiv.ofInjective φ₂ φ₂.injective)
  have hcardOn : Fintype.card (Set.range φ₁) = Fintype.card (Set.range φ₂) :=
    Fintype.card_congr eOn
  have hcardOff : Fintype.card ↑(Set.range φ₁)ᶜ = Fintype.card ↑(Set.range φ₂)ᶜ := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, hcardOn]
  let eOff : ↑(Set.range φ₁)ᶜ ≃ ↑(Set.range φ₂)ᶜ := Fintype.equivOfCardEq hcardOff
  let σ : Equiv.Perm (Fin q) :=
    (Equiv.Set.sumCompl (Set.range φ₁)).symm.trans
      ((Equiv.sumCongr eOn eOff).trans (Equiv.Set.sumCompl (Set.range φ₂)))
  refine ⟨σ, fun x ↦ ?_⟩
  have hx : φ₁ x ∈ Set.range φ₁ := ⟨x, rfl⟩
  have hon : eOn ⟨φ₁ x, hx⟩ = ⟨φ₂ x, ⟨x, rfl⟩⟩ := by
    simp [eOn, Equiv.ofInjective_symm_apply]
  simp [σ, Equiv.Set.sumCompl_symm_apply_of_mem hx, hon]

private lemma natCard_coloring_eq_mul_fiber {X S : Type*} [Finite S]
    {q : ℕ} (K : SimpleGraph X) (iot : S → X)
    (hclq : ∀ ⦃x y : S⦄, x ≠ y → K.Adj (iot x) (iot y)) (φ₀ : S ↪ Fin q) :
    Nat.card (K.Coloring (Fin q)) =
      Nat.card (S ↪ Fin q) *
        Nat.card {c : K.Coloring (Fin q) // ∀ x : S, c (iot x) = φ₀ x} := by
  classical
  let res : K.Coloring (Fin q) → (S ↪ Fin q) := fun c ↦
    ⟨fun x ↦ c (iot x), fun x y hxy ↦ by_contra fun hne ↦ c.valid (hclq hne) hxy⟩
  have hfib : ∀ φ : S ↪ Fin q,
      Nonempty ({c : K.Coloring (Fin q) // res c = φ} ≃
        {c : K.Coloring (Fin q) // res c = φ₀}) := by
    intro φ
    obtain ⟨σ, hσ⟩ := exists_perm_comp_embedding φ₀ φ
    refine ⟨{
      toFun := fun ⟨c, hc⟩ ↦
        ⟨K.recolorOfEquiv σ.symm c, by
          ext x
          have hcx : c (iot x) = φ x := DFunLike.congr_fun hc x
          simp [res, hcx, ← hσ x]⟩
      invFun := fun ⟨c, hc⟩ ↦
        ⟨K.recolorOfEquiv σ c, by
          ext x
          have hcx : c (iot x) = φ₀ x := DFunLike.congr_fun hc x
          simp [res, hcx, hσ x]⟩
      left_inv := fun ⟨c, _⟩ ↦
        Subtype.ext (DFunLike.ext _ _ fun v ↦ σ.apply_symm_apply (c v))
      right_inv := fun ⟨c, _⟩ ↦
        Subtype.ext (DFunLike.ext _ _ fun v ↦ σ.symm_apply_apply (c v)) }⟩
  let eFib (φ : S ↪ Fin q) := (hfib φ).some
  let totalEquiv : K.Coloring (Fin q) ≃
      (S ↪ Fin q) × {c : K.Coloring (Fin q) // ∀ x : S, c (iot x) = φ₀ x} :=
    (Equiv.sigmaFiberEquiv res).symm.trans <|
      (Equiv.sigmaCongrRight eFib).trans <|
        (Equiv.sigmaEquivProd (S ↪ Fin q) {c : K.Coloring (Fin q) // res c = φ₀}).trans <|
          Equiv.prodCongr (Equiv.refl _)
            (Equiv.subtypeEquivRight fun _ ↦ DFunLike.ext_iff)
  rw [Nat.card_congr totalEquiv, Nat.card_prod]

/-- **Whitney's Clique-Overlap Factorization**: if a simple graph `H` on a finite vertex type `V`
is covered by `V₁ ∪ V₂ = Set.univ` with clique intersection `V₁ ∩ V₂` and every edge of `H` lies
inside `V₁` or inside `V₂`, then
$P(H; X) P(\top_{V_1 \cap V_2}; X) = P(H[V_1]; X) P(H[V_2]; X)$. -/
theorem chromaticPolynomial_mul_complete_of_clique_sep {V : Type u} {H : SimpleGraph V}
    [Finite V] {V₁ V₂ : Set V} (hcov : V₁ ∪ V₂ = Set.univ) (hclq : H.IsClique (V₁ ∩ V₂))
    (hedges : ∀ ⦃x y : V⦄, H.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂)) :
    (PaperLib.Combinatorics.chromaticPolynomial H) * (PaperLib.Combinatorics.chromaticPolynomial
      (⊤ : SimpleGraph ↑(V₁ ∩ V₂))) =
      (PaperLib.Combinatorics.chromaticPolynomial (H.induce V₁)) *
        (PaperLib.Combinatorics.chromaticPolynomial (H.induce V₂)) := by
  classical
  cases nonempty_fintype V
  let S : Set V := V₁ ∩ V₂
  cases nonempty_fintype ↑S
  cases nonempty_fintype ↑V₁
  cases nonempty_fintype ↑V₂
  let r : ℕ := Fintype.card ↑S
  have hinj : Function.Injective (fun n : ℕ ↦ ((n + r : ℕ) : ℤ)) :=
    fun _ _ h ↦ Nat.add_right_cancel (Int.ofNat.inj h)
  refine Polynomial.eq_of_infinite_eval_eq _ _ <|
    (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  let q : ℕ := n + r
  change
    ((PaperLib.Combinatorics.chromaticPolynomial H) * (PaperLib.Combinatorics.chromaticPolynomial
    (⊤ : SimpleGraph ↑S))).eval (q : ℤ) =
    ((PaperLib.Combinatorics.chromaticPolynomial (H.induce V₁)) *
      (PaperLib.Combinatorics.chromaticPolynomial (H.induce V₂))).eval (q : ℤ)
  rw [Polynomial.eval_mul, Polynomial.eval_mul,
    H.eval_chromaticPolynomial_natCast_eq_natCard q,
    (⊤ : SimpleGraph ↑S).eval_chromaticPolynomial_natCast_eq_natCard q,
    (H.induce V₁).eval_chromaticPolynomial_natCast_eq_natCard q,
    (H.induce V₂).eval_chromaticPolynomial_natCast_eq_natCard q,
    ← Nat.cast_mul, ← Nat.cast_mul]
  refine congr_arg Nat.cast ?_
  let φ₀ : ↑S ↪ Fin q :=
    (Fintype.equivFin ↑S).toEmbedding.trans (Fin.castLEEmb (by omega : r ≤ q))
  have hcH := natCard_coloring_eq_mul_fiber H (fun x : ↑S ↦ x.val)
    (fun x y hne ↦ hclq x.property y.property (Subtype.coe_ne_coe.mpr hne)) φ₀
  have hc₁ := natCard_coloring_eq_mul_fiber (H.induce V₁) (fun x : ↑S ↦ ⟨x.val, x.property.1⟩)
    (fun x y hne ↦ hclq x.property y.property (Subtype.coe_ne_coe.mpr hne)) φ₀
  have hc₂ := natCard_coloring_eq_mul_fiber (H.induce V₂) (fun x : ↑S ↦ ⟨x.val, x.property.2⟩)
    (fun x y hne ↦ hclq x.property y.property (Subtype.coe_ne_coe.mpr hne)) φ₀
  have hcTop : Nat.card ((⊤ : SimpleGraph ↑S).Coloring (Fin q)) = Nat.card (↑S ↪ Fin q) :=
    Nat.card_congr (topColoringEquivEmbedding (↑S) (Fin q))
  have hglue :
      Nat.card {c : H.Coloring (Fin q) // ∀ x : ↑S, c x.val = φ₀ x} =
        Nat.card {c₁ : (H.induce V₁).Coloring (Fin q) // ∀ x : ↑S, c₁ ⟨x.val, x.property.1⟩ =
            φ₀ x} *
          Nat.card {c₂ : (H.induce V₂).Coloring (Fin q) // ∀ x : ↑S, c₂ ⟨x.val, x.property.2⟩ =
              φ₀ x} := by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun ⟨c, hc⟩ ↦
          (⟨Coloring.mk (fun x ↦ c x.val) fun hadj ↦ c.valid hadj, hc⟩,
           ⟨Coloring.mk (fun x ↦ c x.val) fun hadj ↦ c.valid hadj, hc⟩)
        invFun := fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦
          let fn : V → Fin q := fun v ↦
            if hv₁ : v ∈ V₁ then c₁ ⟨v, hv₁⟩
            else c₂ ⟨v, ((Set.mem_union v V₁ V₂).mp (hcov ▸ Set.mem_univ v)).resolve_left hv₁⟩
          have hfn₁ : ∀ (v : V) (hv₁ : v ∈ V₁), fn v = c₁ ⟨v, hv₁⟩ := fun v hv₁ ↦ by
            simp [fn, hv₁]
          have hfn₂ : ∀ (v : V) (hv₂ : v ∈ V₂), fn v = c₂ ⟨v, hv₂⟩ := fun v hv₂ ↦ by
            by_cases hv₁ : v ∈ V₁
            · simp only [fn, hv₁, ↓reduceDIte]
              exact (hc₁ ⟨v, hv₁, hv₂⟩).trans (hc₂ ⟨v, hv₁, hv₂⟩).symm
            · simp [fn, hv₁]
          ⟨Coloring.mk fn fun {x y} hadj ↦ by
             rcases hedges hadj with ⟨hx₁, hy₁⟩ | ⟨hx₂, hy₂⟩
             · rw [hfn₁ x hx₁, hfn₁ y hy₁]
               exact c₁.valid hadj
             · rw [hfn₂ x hx₂, hfn₂ y hy₂]
               exact c₂.valid hadj,
           fun x ↦ (hfn₁ x.val x.property.1).trans (hc₁ x)⟩
        left_inv := fun ⟨c, _⟩ ↦
          Subtype.ext <| DFunLike.ext _ _ fun v ↦ by
            change (if _ : v ∈ V₁ then c v else c v) = c v
            split_ifs <;> rfl
        right_inv := fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦ by
          refine Prod.ext (Subtype.ext (DFunLike.ext _ _ fun ⟨v, hv₁⟩ ↦ ?_))
            (Subtype.ext (DFunLike.ext _ _ fun ⟨v, hv₂⟩ ↦ ?_))
          · change (if h : v ∈ V₁ then c₁ ⟨v, h⟩ else c₂ ⟨v, _⟩) = c₁ ⟨v, hv₁⟩
            exact dite_eq_left hv₁
          · change (if h : v ∈ V₁ then c₁ ⟨v, h⟩ else c₂ ⟨v, _⟩) = c₂ ⟨v, hv₂⟩
            by_cases hv₁ : v ∈ V₁
            · rw [dite_eq_left hv₁]
              exact (hc₁ ⟨v, hv₁, hv₂⟩).trans (hc₂ ⟨v, hv₁, hv₂⟩).symm
            · exact dite_eq_right hv₁ }
  rw [hcH, hcTop, hc₁, hc₂, hglue]
  ring

/-- Nontrivial Whitney clique-overlap benchmark on the $3$-vertex path $P_3$ on `Fin 3` with edges
`{0, 1}` and `{1, 2}` glued across the $1$-clique `{1}`:
$P(P_3; X) = X(X - 1)^2$. -/
theorem chromaticPolynomial_path_fin_three_of_clique_sep :
    let H : SimpleGraph (Fin 3) :=
      SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s((1 : Fin 3), 2)}
    let V₁ : Set (Fin 3) := {0, 1}
    let V₂ : Set (Fin 3) := {1, 2}
    V₁ ∪ V₂ = Set.univ ∧ H.IsClique (V₁ ∩ V₂) ∧
      (∀ ⦃x y : Fin 3⦄, H.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂)) ∧
      (PaperLib.Combinatorics.chromaticPolynomial H) = Polynomial.X * (Polynomial.X - 1) ^ 2 := by
  intro H V₁ V₂
  have hcov : V₁ ∪ V₂ = Set.univ := by
    ext x; fin_cases x <;> simp [V₁, V₂]
  have hclq : H.IsClique (V₁ ∩ V₂) := by
    intro x hx y hy hne
    have hx1 : x = 1 := by fin_cases x <;> simp_all [V₁, V₂]
    have hy1 : y = 1 := by fin_cases y <;> simp_all [V₁, V₂]
    exact (hne (hx1.trans hy1.symm)).elim
  have hedges : ∀ ⦃x y : Fin 3⦄, H.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
    intro x y hadj
    fin_cases x <;> fin_cases y <;> simp_all [H, V₁, V₂]
  have hwhitney := chromaticPolynomial_mul_complete_of_clique_sep (H := H) hcov hclq hedges
  have hS : Nat.card ↑(V₁ ∩ V₂) = 1 := by
    have hEq : V₁ ∩ V₂ = ({1} : Set (Fin 3)) := by ext x; fin_cases x <;> simp [V₁, V₂]
    rw [hEq, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hind₁ : H.induce V₁ = ⊤ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [H, Subtype.ext_iff]
  have hind₂ : H.induce V₂ = ⊤ := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [H, Subtype.ext_iff]
  have hc₁ : Nat.card ↑V₁ = 2 := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)
  have hc₂ : Nat.card ↑V₂ = 2 := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)
  rw [chromaticPolynomial_top_natCard, hS, descPochhammer_one, hind₁, hind₂,
    chromaticPolynomial_top_natCard, chromaticPolynomial_top_natCard, hc₁, hc₂,
    descPochhammer_succ_right, descPochhammer_one] at hwhitney
  push_cast at hwhitney
  have hmul :
      ((PaperLib.Combinatorics.chromaticPolynomial H) - Polynomial.X * (Polynomial.X - 1) ^ 2)
        * Polynomial.X = 0 := by
    linear_combination hwhitney
  have hX : (Polynomial.X : Polynomial ℤ) ≠ 0 := Polynomial.X_ne_zero
  refine ⟨hcov, hclq, hedges, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hX)⟩

end CliqueGluing

end SimpleGraph
