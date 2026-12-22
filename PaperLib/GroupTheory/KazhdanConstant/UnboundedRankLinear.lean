module

public import PaperLib.GroupTheory.KazhdanConstant.PolynomialRelativeKazhdan
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import PaperLib.GroupTheory.KazhdanConstant.CayleyGap
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Uniform Kazhdan Bounds for Elementary, Block-Linear, and Affine Product Groups

This module derives uniform quantitative Kazhdan bounds for boundedly generated `3 × 3` elementary
groups over `k`-generated finite characteristic-two rings, arbitrary finite products of special
linear groups `∏ᵢ SL(Fin 3 × Fin (r i), ZMod 2)`, and their affine extensions
`∏ᵢ ((Fin 3 × Fin (r i) → ZMod 2) ⋊ SL(Fin 3 × Fin (r i), ZMod 2))` (Pillar 2 of Kassabov's
expansion theory).

## Main declarations

* `Group.elementaryWordTwoFinset`, `Group.card_elementaryWordTwoFinset_le`,
  `Group.elementaryThreeKazhdanBound`, `Group.elementaryThreeKazhdanBound_pos`: explicit `O(k²)`
  root-word generating set (`card ≤ 6 * (1 + k + k²)`) and Kazhdan lower bound
  `√2 / (2 * max B 1 * (8 k² + 2 k + 2))`.
* `Group.kazhdanConstant_elementaryWordTwoFinset_ge`,
  `Group.kazhdanConstant_elementaryWordTwoFinset_ge_of_charP_two`: uniform Kazhdan constant and
  group-generation theorem for `B`-boundedly generated `3 × 3` Steinberg root systems over finite
  characteristic-two rings.
* `Group.one_le_kazhdanConstant_pi_nowhereZero`: uniform Kazhdan bound `≥ 1` on nowhere-zero
  translation tuples `(W \ {0})^ι` for finite abelian groups with `|W i| ≥ 3`.
* `Matrix.SpecialLinearGroup.blockTransvection`, `Matrix.SpecialLinearGroup.piBlockTransvection`,
  `Matrix.SpecialLinearGroup.mulVecAut`, `Matrix.SpecialLinearGroup.piMulVecAut`: off-diagonal
  `3 × 3` block transvections and natural vector-space actions over `ZMod 2`.
* `Matrix.SpecialLinearGroup.kazhdanConstant_pi_fin_three_zmod_two_ge`,
  `Matrix.SpecialLinearGroup.kazhdanConstant_pi_fin_three_zmod_two_ge_of_pointwise`: uniform
  Kazhdan expansion of `∏ᵢ SL(Fin 3 × Fin (r i), ZMod 2)` under product or pointwise bounded
  block-transvection generation.
* `SemidirectProduct.piMulEquiv`, `SemidirectProduct.affineBlockFinset`,
  `SemidirectProduct.card_affineBlockFinset_le`,
  `SemidirectProduct.kazhdanConstant_pi_affine_fin_three_zmod_two_ge`,
  `SemidirectProduct.kazhdanConstant_pi_affine_fin_three_zmod_two_ge_of_pointwise`: uniform
  Kazhdan expansion of the affine product `∏ᵢ ASL(Fin 3 × Fin (r i), ZMod 2)` on at most
  `1 + 6 * (1 + k + k²)` generators.

## References

* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

universe u v

/-! ### 1. Uniform Kazhdan bound for `3 × 3` Steinberg root systems over characteristic-two rings -/

namespace Group

/-- Finite generating subset of `G` formed by evaluating the six `3 × 3` off-diagonal root maps
`e α β h` (`α ≠ β : Fin 3`) on generator words of length at most `2` in `gen : Fin k → R`. -/
def elementaryWordTwoFinset {G R : Type*} [DecidableEq G] [Semiring R] {k : ℕ}
    (gen : Fin k → R) (e : ∀ α β : Fin 3, α ≠ β → R → G) : Finset G :=
  (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 ≠ p.2}).biUnion fun p ↦
    insert (e p.val.1 p.val.2 p.property 1)
      (Finset.univ.image (fun i : Fin k ↦ e p.val.1 p.val.2 p.property (gen i)) ∪
        (Finset.univ ×ˢ Finset.univ).image
          (fun q : Fin k × Fin k ↦ e p.val.1 p.val.2 p.property (gen q.1 * gen q.2)))

/-- Definitional unfolding of `Group.elementaryWordTwoFinset`. -/
theorem elementaryWordTwoFinset_def {G R : Type*} [DecidableEq G] [Semiring R] {k : ℕ}
    (gen : Fin k → R) (e : ∀ α β : Fin 3, α ≠ β → R → G) :
    elementaryWordTwoFinset gen e =
      (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 ≠ p.2}).biUnion fun p ↦
        insert (e p.val.1 p.val.2 p.property 1)
          (Finset.univ.image (fun i : Fin k ↦ e p.val.1 p.val.2 p.property (gen i)) ∪
            (Finset.univ ×ˢ Finset.univ).image
              (fun q : Fin k × Fin k ↦ e p.val.1 p.val.2 p.property (gen q.1 * gen q.2))) := rfl

private theorem card_offDiag_fin_three :
    (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 ≠ p.2}).card = 6 := by decide

/-- `Group.elementaryWordTwoFinset gen e` has cardinality at most `6 * (1 + k + k ^ 2)`. -/
theorem card_elementaryWordTwoFinset_le {G R : Type*} [DecidableEq G] [Semiring R] {k : ℕ}
    (gen : Fin k → R) (e : ∀ α β : Fin 3, α ≠ β → R → G) :
    (elementaryWordTwoFinset gen e).card ≤ 6 * (1 + k + k ^ 2) := by
  rw [elementaryWordTwoFinset_def]
  have hroot (p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) :
      (insert (e p.val.1 p.val.2 p.property 1)
        (Finset.univ.image (fun i : Fin k ↦ e p.val.1 p.val.2 p.property (gen i)) ∪
          (Finset.univ ×ˢ Finset.univ).image
            (fun q : Fin k × Fin k ↦ e p.val.1 p.val.2 p.property (gen q.1 * gen q.2)))).card ≤
        1 + k + k ^ 2 := by
    have h1 : (Finset.univ.image (fun i : Fin k ↦ e p.val.1 p.val.2 p.property (gen i))).card ≤ k :=
      Finset.card_image_le.trans (by simp)
    have h2 : ((Finset.univ ×ˢ Finset.univ).image
        (fun q : Fin k × Fin k ↦ e p.val.1 p.val.2 p.property (gen q.1 * gen q.2))).card ≤ k ^ 2 :=
      Finset.card_image_le.trans (by simp [sq])
    have hu := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    exact (Finset.card_insert_le _ _).trans (by omega)
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun p _ ↦ hroot p).trans ?_
  rw [Finset.sum_const, card_offDiag_fin_three, smul_eq_mul]

/-- Explicit Kazhdan lower bound `√2 / (2 * max B 1 * (8 * k^2 + 2 * k + 2))` for a `3 × 3`
elementary group boundedly generated in `≤ B` root steps over a `k`-generated ring of
characteristic `2`. -/
noncomputable def elementaryThreeKazhdanBound (k B : ℕ) : ℝ :=
  √2 / (2 * (max B 1 : ℕ) * (8 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 2))

/-- Definitional unfolding of `Group.elementaryThreeKazhdanBound`. -/
theorem elementaryThreeKazhdanBound_def (k B : ℕ) :
    elementaryThreeKazhdanBound k B =
      √2 / (2 * (max B 1 : ℕ) * (8 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 2)) := rfl

/-- `Group.elementaryThreeKazhdanBound k B` is strictly positive for all `k, B : ℕ`. -/
theorem elementaryThreeKazhdanBound_pos (k B : ℕ) : 0 < elementaryThreeKazhdanBound k B := by
  rw [elementaryThreeKazhdanBound_def]
  have hmax : (0 : ℝ) < (max B 1 : ℕ) := Nat.cast_pos.mpr (Nat.le_max_right B 1)
  positivity

private theorem exists_third_fin_three (α β : Fin 3) : ∃ γ : Fin 3, γ ≠ α ∧ γ ≠ β := by
  fin_cases α
  · fin_cases β
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  · fin_cases β
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  · fin_cases β
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩

private theorem root_map_zero {G R : Type*} [Group G] [Ring R]
    (e : ∀ α β : Fin 3, α ≠ β → R → G)
    (he_add : ∀ (α β : Fin 3) (h : α ≠ β) (u v : R), e α β h (u + v) = e α β h u * e α β h v)
    (α β : Fin 3) (h : α ≠ β) : e α β h 0 = 1 :=
  mul_left_cancel (by rw [← he_add α β h 0 0, add_zero, mul_one])

private theorem conj_col_pair {G R : Type*} [Group G] [Ring R]
    (e : ∀ α β : Fin 3, α ≠ β → R → G)
    (he_add : ∀ (α β : Fin 3) (h : α ≠ β) (u v : R), e α β h (u + v) = e α β h u * e α β h v)
    (he_comm : ∀ (α₁ β₁ α₂ β₂ : Fin 3) (h₁ : α₁ ≠ β₁) (h₂ : α₂ ≠ β₂),
      β₁ ≠ α₂ → α₁ ≠ β₂ → ∀ u v : R, e α₁ β₁ h₁ u * e α₂ β₂ h₂ v = e α₂ β₂ h₂ v * e α₁ β₁ h₁ u)
    (he_steinberg : ∀ (α β γ : Fin 3) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (u v : R),
      e α β hαβ u * e β γ hβγ v * (e α β hαβ u)⁻¹ = e α γ hαγ (u * v) * e β γ hβγ v)
    {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (w u v : R) :
    e i₀ i₁ h01 w * (e i₀ i₂ h02 u * e i₁ i₂ h12 v) * (e i₀ i₁ h01 w)⁻¹ =
      e i₀ i₂ h02 (u + w * v) * e i₁ i₂ h12 v := by
  have hsplit : e i₀ i₁ h01 w * (e i₀ i₂ h02 u * e i₁ i₂ h12 v) * (e i₀ i₁ h01 w)⁻¹ =
      (e i₀ i₁ h01 w * e i₀ i₂ h02 u * (e i₀ i₁ h01 w)⁻¹) *
        (e i₀ i₁ h01 w * e i₁ i₂ h12 v * (e i₀ i₁ h01 w)⁻¹) := by group
  have hc1 : e i₀ i₁ h01 w * e i₀ i₂ h02 u * (e i₀ i₁ h01 w)⁻¹ = e i₀ i₂ h02 u := by
    rw [he_comm i₀ i₁ i₀ i₂ h01 h02 h01.symm h02 w u, mul_inv_cancel_right]
  rw [hsplit, hc1, he_steinberg i₀ i₁ i₂ h01 h12 h02 w v, ← mul_assoc, ← he_add]

private theorem mem_elementaryWordTwoFinset_one {G R : Type*} [DecidableEq G] [Semiring R] {k : ℕ}
    (gen : Fin k → R) (e : ∀ α β : Fin 3, α ≠ β → R → G) (α β : Fin 3) (h : α ≠ β) :
    e α β h 1 ∈ elementaryWordTwoFinset gen e := by
  rw [elementaryWordTwoFinset_def]
  exact Finset.mem_biUnion.mpr ⟨⟨(α, β), h⟩, Finset.mem_univ _, Finset.mem_insert_self _ _⟩

private theorem mem_elementaryWordTwoFinset_gen {G R : Type*} [DecidableEq G] [Semiring R] {k : ℕ}
    (gen : Fin k → R) (e : ∀ α β : Fin 3, α ≠ β → R → G) (α β : Fin 3) (h : α ≠ β) (i : Fin k) :
    e α β h (gen i) ∈ elementaryWordTwoFinset gen e := by
  rw [elementaryWordTwoFinset_def]
  exact Finset.mem_biUnion.mpr ⟨⟨(α, β), h⟩, Finset.mem_univ _,
    Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

private theorem mem_elementaryWordTwoFinset_mul {G R : Type*} [DecidableEq G] [Semiring R] {k : ℕ}
    (gen : Fin k → R) (e : ∀ α β : Fin 3, α ≠ β → R → G) (α β : Fin 3) (h : α ≠ β)
    (i j : Fin k) : e α β h (gen i * gen j) ∈ elementaryWordTwoFinset gen e := by
  rw [elementaryWordTwoFinset_def]
  exact Finset.mem_biUnion.mpr ⟨⟨(α, β), h⟩, Finset.mem_univ _,
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))⟩

private theorem norm_list_prod_sub_le {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} (hπ : π.IsUnitary) (ξ : V)
    {M : ℝ} (l : List G) (hl : ∀ x ∈ l, ‖π x ξ - ξ‖ ≤ M) :
    ‖π l.prod ξ - ξ‖ ≤ (l.length : ℝ) * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons]
    have htri : ‖π (a * l.prod) ξ - ξ‖ ≤ ‖π l.prod ξ - ξ‖ + ‖π a ξ - ξ‖ := by
      rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ← sub_add_sub_cancel (π a (π l.prod ξ)) (π a ξ) ξ]
      exact (norm_add_le _ _).trans_eq (by rw [← map_sub, hπ.norm_map])
    have ha : ‖π a ξ - ξ‖ ≤ M := hl a List.mem_cons_self
    have htail : ‖π l.prod ξ - ξ‖ ≤ (l.length : ℝ) * M :=
      ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    push_cast
    linarith

/-- **Uniform Kazhdan constant for boundedly generated `3 × 3` elementary groups over
characteristic-`2` rings.** Let `R` be a finite associative unital ring with `∀ r : R, r + r = 0`
generated as a unital ring by `gen : Fin k → R`, and let `G` be a nontrivial finite group equipped
with six additive root maps `e α β h : R → G` (`α ≠ β : Fin 3`) obeying the `3 × 3` Steinberg
commutator relations and boundedly generating `G` in at most `B` steps. Then
`Group.elementaryWordTwoFinset gen e` generates `G` and achieves Kazhdan constant at least
`Group.elementaryThreeKazhdanBound k B`. -/
theorem kazhdanConstant_elementaryWordTwoFinset_ge
    {G : Type u} {R : Type v} [Group G] [DecidableEq G] [Finite G] [Nontrivial G]
    [Ring R] [Finite R] (hchar : ∀ r : R, r + r = 0)
    {k : ℕ} (gen : Fin k → R) (hgen : Subring.closure (insert (1 : R) (Set.range gen)) = ⊤)
    (e : ∀ α β : Fin 3, α ≠ β → R → G)
    (he_add : ∀ (α β : Fin 3) (h : α ≠ β) (u v : R), e α β h (u + v) = e α β h u * e α β h v)
    (he_comm : ∀ (α₁ β₁ α₂ β₂ : Fin 3) (h₁ : α₁ ≠ β₁) (h₂ : α₂ ≠ β₂),
      β₁ ≠ α₂ → α₁ ≠ β₂ → ∀ u v : R, e α₁ β₁ h₁ u * e α₂ β₂ h₂ v = e α₂ β₂ h₂ v * e α₁ β₁ h₁ u)
    (he_steinberg : ∀ (α β γ : Fin 3) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (u v : R),
      e α β hαβ u * e β γ hβγ v * (e α β hαβ u)⁻¹ = e α γ hαγ (u * v) * e β γ hβγ v)
    {B : ℕ} (hbdd : ∀ g : G, ∃ l : List G, l.length ≤ B ∧
      (∀ x ∈ l, x ∈ ⋃ (α : Fin 3) (β : Fin 3) (h : α ≠ β), Set.range (e α β h)) ∧ l.prod = g) :
    elementaryThreeKazhdanBound k B ≤
        kazhdanConstant G (elementaryWordTwoFinset gen e : Set G) ∧
      Subgroup.closure (elementaryWordTwoFinset gen e : Set G) = ⊤ := by
  have hkaz : elementaryThreeKazhdanBound k B ≤
      kazhdanConstant G (elementaryWordTwoFinset gen e : Set G) := by
    refine kazhdanConstant_ge_of_isKazhdanPair ?_
    rw [Subgroup.isKazhdanPair_def]
    rintro H _ _ _ π hπ ⟨ξ, hξ1, hF⟩
    rw [ContRepresentation.invariants_restrict_top]
    by_contra hnot
    have hbot : π.invariants = ⊥ := eq_bot_iff.mpr fun v hv ↦
      Classical.not_not.mp fun hv0 ↦ hnot ⟨v, hv0, hv⟩
    let F := elementaryWordTwoFinset gen e
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hF_ne : F.Nonempty := ⟨e 0 1 h01 1, mem_elementaryWordTwoFinset_one gen e 0 1 h01⟩
    let ε : ℝ := F.sup' hF_ne fun g ↦ ‖π g ξ - ξ‖
    have hε_nn : 0 ≤ ε := (norm_nonneg (π (e 0 1 h01 1) ξ - ξ)).trans
      (Finset.le_sup' (fun g ↦ ‖π g ξ - ξ‖) (mem_elementaryWordTwoFinset_one gen e 0 1 h01))
    have hε_lt : ε < elementaryThreeKazhdanBound k B := (Finset.sup'_lt_iff hF_ne).mpr hF
    set D : ℝ := 8 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 2
    have hroot_disp (α β : Fin 3) (hαβ : α ≠ β) (r : R) :
        ‖π (e α β hαβ r) ξ - ξ‖ ≤ 2 * D * ε := by
      obtain ⟨γ, hγα, hγβ⟩ := exists_third_fin_three α β
      let ν : R → R → G := fun u v ↦ e α β hαβ u * e γ β hγβ v
      let e₁ : R → G := e α γ hγα.symm
      let e₂ : R → G := e γ α hγα
      have hν (u₁ v₁ u₂ v₂ : R) : ν (u₁ + u₂) (v₁ + v₂) = ν u₁ v₁ * ν u₂ v₂ := by
        dsimp only [ν]
        rw [he_add, he_add, mul_assoc, mul_assoc]
        congr 1
        rw [← mul_assoc, he_comm α β γ β hαβ hγβ hγβ.symm hαβ u₂ v₁, mul_assoc]
      have he₁_conj (w u v : R) : e₁ w * ν u v * (e₁ w)⁻¹ = ν (u + w * v) v :=
        conj_col_pair e he_add he_comm he_steinberg hγα.symm hαβ hγβ w u v
      have he₂_conj (w u v : R) : e₂ w * ν u v * (e₂ w)⁻¹ = ν u (v + w * u) := by
        dsimp only [ν, e₂]
        rw [he_comm α β γ β hαβ hγβ hγβ.symm hαβ u v,
          conj_col_pair e he_add he_comm he_steinberg hγα hγβ hαβ w v u,
          he_comm γ β α β hγβ hαβ hαβ.symm hγβ (v + w * u) u]
      have hsub : charTwoRelKazhdanFinset gen ν e₁ e₂ ⊆ F := by
        intro s hs
        rw [charTwoRelKazhdanFinset_def] at hs
        have hν10 : ν 1 0 = e α β hαβ 1 := by
          dsimp only [ν]
          rw [root_map_zero e he_add, mul_one]
        have hν01 : ν 0 1 = e γ β hγβ 1 := by
          dsimp only [ν]
          rw [root_map_zero e he_add, one_mul]
        rcases Finset.mem_insert.mp hs with rfl | hs
        · rw [hν10]
          exact mem_elementaryWordTwoFinset_one gen e α β hαβ
        rcases Finset.mem_insert.mp hs with rfl | hs
        · rw [hν01]
          exact mem_elementaryWordTwoFinset_one gen e γ β hγβ
        rcases Finset.mem_union.mp hs with hs | hs
        · rcases Finset.mem_union.mp hs with hs | hs
          · rcases Finset.mem_union.mp hs with hs | hs
            · rcases Finset.mem_union.mp hs with hs | hs
              · rcases Finset.mem_union.mp hs with hs | hs
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
                  dsimp only [ν]
                  rw [root_map_zero e he_add, mul_one]
                  exact mem_elementaryWordTwoFinset_gen gen e α β hαβ i
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
                  dsimp only [ν]
                  rw [root_map_zero e he_add, one_mul]
                  exact mem_elementaryWordTwoFinset_gen gen e γ β hγβ i
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
                exact mem_elementaryWordTwoFinset_gen gen e α γ hγα.symm i
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
              exact mem_elementaryWordTwoFinset_gen gen e γ α hγα i
          · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
            exact mem_elementaryWordTwoFinset_mul gen e α γ hγα.symm p.1 p.2
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
          exact mem_elementaryWordTwoFinset_mul gen e γ α hγα p.1 p.2
      have hrel := (ContRepresentation.exists_invariant_norm_sub_le_of_charTwo_transvections
        hchar gen hgen ν hν e₁ e₂ he₁_conj he₂_conj hπ hε_nn ξ
        (fun s hs ↦ Finset.le_sup' (fun g ↦ ‖π g ξ - ξ‖) (hsub hs))).2 r 0
      have hνr0 : ν r 0 = e α β hαβ r := by
        dsimp only [ν]
        rw [root_map_zero e he_add, mul_one]
      rwa [hνr0] at hrel
    have hall_disp (g : G) : ‖π g ξ - ξ‖ ≤ 2 * (max B 1 : ℕ) * D * ε := by
      obtain ⟨l, hlen, hl_mem, rfl⟩ := hbdd g
      have hl_bound : ∀ x ∈ l, ‖π x ξ - ξ‖ ≤ 2 * D * ε := by
        intro x hx
        have hx' := hl_mem x hx
        simp only [Set.mem_iUnion, Set.mem_range] at hx'
        obtain ⟨α, β, hαβ, r, rfl⟩ := hx'
        exact hroot_disp α β hαβ r
      have hprod := norm_list_prod_sub_le hπ ξ l hl_bound
      have hM_nn : 0 ≤ 2 * D * ε := by
        dsimp only [D]
        positivity
      have hlen_le : (l.length : ℝ) ≤ (max B 1 : ℕ) := by
        exact_mod_cast hlen.trans (Nat.le_max_left B 1)
      calc
        ‖π l.prod ξ - ξ‖ ≤ (l.length : ℝ) * (2 * D * ε) := hprod
        _ ≤ (max B 1 : ℕ) * (2 * D * ε) := mul_le_mul_of_nonneg_right hlen_le hM_nn
        _ = 2 * (max B 1 : ℕ) * D * ε := by ring
    obtain ⟨g₀, _, hg₀⟩ :=
      exists_mem_kazhdanConstant_mul_norm_le_of_finite Set.univ_nonempty π hπ hbot ξ
    have hsqrt2 : √2 ≤ ‖π g₀ ξ - ξ‖ := by
      have h1 := sqrt_two_le_kazhdanConstant_univ G
      rw [hξ1, mul_one] at hg₀
      exact h1.trans hg₀
    have hden_pos : (0 : ℝ) < 2 * (max B 1 : ℕ) * D := by
      have hmax : (0 : ℝ) < (max B 1 : ℕ) := Nat.cast_pos.mpr (Nat.le_max_right B 1)
      dsimp only [D]
      positivity
    have hlt_sqrt2 : 2 * (max B 1 : ℕ) * D * ε < √2 :=
      (lt_div_iff₀' hden_pos).mp (elementaryThreeKazhdanBound_def k B ▸ hε_lt)
    linarith [hall_disp g₀]
  exact ⟨hkaz, Subgroup.closure_eq_top_of_kazhdanConstant_pos
    ((elementaryThreeKazhdanBound_pos k B).trans_le hkaz)⟩

/-- `[CharP R 2]` specialization of `Group.kazhdanConstant_elementaryWordTwoFinset_ge`. -/
theorem kazhdanConstant_elementaryWordTwoFinset_ge_of_charP_two
    {G : Type u} {R : Type v} [Group G] [DecidableEq G] [Finite G] [Nontrivial G]
    [Ring R] [CharP R 2] [Finite R]
    {k : ℕ} (gen : Fin k → R) (hgen : Subring.closure (insert (1 : R) (Set.range gen)) = ⊤)
    (e : ∀ α β : Fin 3, α ≠ β → R → G)
    (he_add : ∀ (α β : Fin 3) (h : α ≠ β) (u v : R), e α β h (u + v) = e α β h u * e α β h v)
    (he_comm : ∀ (α₁ β₁ α₂ β₂ : Fin 3) (h₁ : α₁ ≠ β₁) (h₂ : α₂ ≠ β₂),
      β₁ ≠ α₂ → α₁ ≠ β₂ → ∀ u v : R, e α₁ β₁ h₁ u * e α₂ β₂ h₂ v = e α₂ β₂ h₂ v * e α₁ β₁ h₁ u)
    (he_steinberg : ∀ (α β γ : Fin 3) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (u v : R),
      e α β hαβ u * e β γ hβγ v * (e α β hαβ u)⁻¹ = e α γ hαγ (u * v) * e β γ hβγ v)
    {B : ℕ} (hbdd : ∀ g : G, ∃ l : List G, l.length ≤ B ∧
      (∀ x ∈ l, x ∈ ⋃ (α : Fin 3) (β : Fin 3) (h : α ≠ β), Set.range (e α β h)) ∧ l.prod = g) :
    elementaryThreeKazhdanBound k B ≤
        kazhdanConstant G (elementaryWordTwoFinset gen e : Set G) ∧
      Subgroup.closure (elementaryWordTwoFinset gen e : Set G) = ⊤ :=
  kazhdanConstant_elementaryWordTwoFinset_ge CharTwo.add_self_eq_zero gen hgen e he_add he_comm
    he_steinberg hbdd

/-! ### 2. Nowhere-zero translation tuples on products of finite abelian groups -/

private theorem addChar_map_sum {ι A : Type*} [AddCommGroup A] (ψ : AddChar A ℂ) (s : Finset ι)
    (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, ψ.map_add_eq_mul, ih]

private theorem addChar_norm_eq_one {A : Type*} [AddCommGroup A] [Finite A] (ψ : AddChar A ℂ)
    (a : A) : ‖ψ a‖ = 1 := by
  let _ := Fintype.ofFinite A
  have hpow : (ψ a) ^ Fintype.card A = 1 := by
    rw [← ψ.map_nsmul_eq_pow, card_nsmul_eq_zero, ψ.map_zero_eq_one]
  have hnorm_pow : ‖ψ a‖ ^ Fintype.card A = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm_pow

private theorem sum_erase_zero_addChar {W : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
    (φ : AddChar W ℂ) :
    ∑ x ∈ (Finset.univ : Finset W).erase 0, φ x =
      if φ = 0 then ((Fintype.card W - 1 : ℕ) : ℂ) else -1 := by
  have htot := AddChar.sum_eq_ite φ
  rw [← Finset.add_sum_erase Finset.univ φ (Finset.mem_univ 0), φ.map_zero_eq_one] at htot
  split_ifs with hφ
  · subst hφ
    simp [Finset.card_erase_of_mem]
  · rw [ite_eq_right hφ] at htot
    exact eq_neg_of_add_eq_zero_right htot

/-- **Kazhdan constant of nowhere-zero translation tuples.** For any nonempty finite index type `ι`
and finite additive commutative groups `W i` with `3 ≤ Fintype.card (W i)` for all `i : ι`, the set
of nowhere-zero tuples `{x | ∀ i, toAdd x i ≠ 0}` has Kazhdan constant at least `1` in
`Multiplicative (∀ i : ι, W i)`. -/
theorem one_le_kazhdanConstant_pi_nowhereZero
    {ι : Type*} [Finite ι] [Nonempty ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Fintype (W i)] (hcard : ∀ i : ι, 3 ≤ Fintype.card (W i)) :
    1 ≤ kazhdanConstant (Multiplicative (∀ i : ι, W i))
      {x : Multiplicative (∀ i : ι, W i) | ∀ i : ι, Multiplicative.toAdd x i ≠ 0} := by
  classical
  let _ := Fintype.ofFinite ι
  let A := ∀ i : ι, W i
  let G := Multiplicative A
  obtain ⟨i_wit⟩ := ‹Nonempty ι›
  have hntW : ∀ i : ι, Nontrivial (W i) := fun i ↦
    Fintype.one_lt_card_iff_nontrivial.mp (Nat.lt_of_lt_of_le (by decide : 1 < 3) (hcard i))
  have : Nontrivial G := by
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W i_wit)
    refine ⟨Multiplicative.ofAdd (Pi.single i_wit w₀), 1, fun h ↦ hw₀ ?_⟩
    have h0 := congrArg (fun x : G ↦ Multiplicative.toAdd x i_wit) h
    change (Pi.single i_wit w₀ : A) i_wit = (0 : A) i_wit at h0
    rwa [Pi.single_eq_same, Pi.zero_apply] at h0
  let S_add : Finset A := Fintype.piFinset fun i ↦ (Finset.univ : Finset (W i)).erase 0
  let S : Finset G := S_add.map Multiplicative.ofAdd.toEmbedding
  have hS_coe : (S : Set G) = {x : G | ∀ i : ι, Multiplicative.toAdd x i ≠ 0} := by
    ext x
    simp only [S, Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨a, ha, hx⟩ ↦ hx ▸ fun i ↦ (Finset.mem_erase.mp (Fintype.mem_piFinset.mp ha i)).1,
      fun hx ↦ ⟨Multiplicative.toAdd x, Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_erase.mpr ⟨hx i, Finset.mem_univ _⟩, rfl⟩⟩
  have hS_ne : S.Nonempty := by
    have hall : ∀ i : ι, ((Finset.univ : Finset (W i)).erase 0).Nonempty := fun i ↦ by
      obtain ⟨w, hw⟩ := exists_ne (0 : W i)
      exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩
    exact (Fintype.piFinset_nonempty.mpr hall).map
  have hScard_eq : S.card = ∏ i : ι, (Fintype.card (W i) - 1) := by
    rw [Finset.card_map, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.card_erase_of_mem (Finset.mem_univ (0 : W i))
  let χ : AddChar A ℂ → G →* ℂ := fun ψ ↦
    { toFun g := ψ (Multiplicative.toAdd g)
      map_one' := ψ.map_zero_eq_one
      map_mul' x y := ψ.map_add_eq_mul (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  have hcard_char : Fintype.card (AddChar A ℂ) = Fintype.card G :=
    AddChar.card_eq.trans (Fintype.card_congr Multiplicative.ofAdd)
  have hnorm_char (ψ : AddChar A ℂ) (g : G) : ‖χ ψ g‖ = 1 :=
    addChar_norm_eq_one ψ (Multiplicative.toAdd g)
  have horth_char (ψ₁ ψ₂ : AddChar A ℂ) (hne : ψ₁ ≠ ψ₂) :
      ∑ g : G, χ ψ₁ g * star (χ ψ₂ g) = 0 := by
    have hstep (g : G) : χ ψ₁ g * star (χ ψ₂ g) = (ψ₁ - ψ₂) (Multiplicative.toAdd g) := by
      change ψ₁ (Multiplicative.toAdd g) * (starRingEnd ℂ) (ψ₂ (Multiplicative.toAdd g)) = _
      rw [← AddChar.inv_apply_eq_conj, ← ψ₂.map_neg_eq_inv, AddChar.sub_apply]
    simp_rw [hstep]
    have hsum : ∑ g : G, (ψ₁ - ψ₂) (Multiplicative.toAdd g) = ∑ a : A, (ψ₁ - ψ₂) a :=
      Equiv.sum_comp Multiplicative.toAdd (fun a ↦ (ψ₁ - ψ₂) a)
    rw [hsum, AddChar.sum_eq_ite, ite_eq_right (sub_ne_zero.mpr hne)]
  have hgap_eq := cayleySpectralGap_eq_one_sub_sup_of_characters hS_ne hcard_char χ hnorm_char
    horth_char 0 (fun _ ↦ rfl)
  have hchar_bound (ψ : AddChar A ℂ) (hψ : ψ ≠ 0) :
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, (χ ψ s).re ≤ 1 / 2 := by
    let compChar (i : ι) : AddChar (W i) ℂ :=
      { toFun x := ψ (Pi.single i x)
        map_zero_eq_one' := by simp [Pi.single_zero]
        map_add_eq_mul' x y := by rw [Pi.single_add, ψ.map_add_eq_mul] }
    have hfactor (a : A) : ψ a = ∏ i : ι, compChar i (a i) := by
      conv_lhs => rw [← Finset.univ_sum_single a]
      exact addChar_map_sum ψ Finset.univ fun i ↦ Pi.single i (a i)
    have hex_ne : ∃ i₀ : ι, compChar i₀ ≠ 0 := by
      by_contra! hall0
      apply hψ
      ext a
      rw [hfactor a]
      simp [hall0]
    obtain ⟨i₀, hi₀⟩ := hex_ne
    have hsum_eq : ∑ s ∈ S, χ ψ s =
        ∏ i : ι, (if compChar i = 0 then ((Fintype.card (W i) - 1 : ℕ) : ℂ) else -1) := by
      rw [Finset.sum_map]
      change ∑ a ∈ S_add, ψ a = _
      simp_rw [hfactor]
      rw [← Finset.prod_univ_sum]
      exact Finset.prod_congr rfl fun i _ ↦ sum_erase_zero_addChar (compChar i)
    have hnorm_sum : ‖∑ s ∈ S, χ ψ s‖ ≤ (1 / 2) * (S.card : ℝ) := by
      rw [hsum_eq, norm_prod, hScard_eq, Nat.cast_prod]
      let f : ι → ℝ := fun i ↦
        ‖(if compChar i = 0 then ((Fintype.card (W i) - 1 : ℕ) : ℂ) else -1)‖
      let g : ι → ℝ := fun i ↦ ((Fintype.card (W i) - 1 : ℕ) : ℝ)
      rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i₀),
        ← Finset.prod_erase_mul Finset.univ g (Finset.mem_univ i₀)]
      have hf_i0 : f i₀ = 1 := by simp [f, hi₀]
      have hg_ge2 : (2 : ℝ) ≤ g i₀ := by
        dsimp only [g]
        have h3 := hcard i₀
        have h2 : 2 ≤ Fintype.card (W i₀) - 1 := by omega
        exact_mod_cast h2
      have hfg_le (i : ι) : f i ≤ g i := by
        dsimp only [f, g]
        split_ifs
        · simp
        · simp only [norm_neg, norm_one]
          have h3 := hcard i
          have h1 : 1 ≤ Fintype.card (W i) - 1 := by omega
          exact_mod_cast h1
      have hprod_le : ∏ i ∈ Finset.univ.erase i₀, f i ≤ ∏ i ∈ Finset.univ.erase i₀, g i := by
        let s_er := Finset.univ.erase i₀
        change ∏ i ∈ s_er, f i ≤ ∏ i ∈ s_er, g i
        induction s_er using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (hfg_le a) ih
            (Finset.prod_nonneg fun j _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
      have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, g i :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ 2)]
    have hre_le : (∑ s ∈ S, (χ ψ s).re) ≤ (1 / 2) * (S.card : ℝ) := by
      rw [← Complex.re_sum]
      exact (Complex.re_le_norm _).trans hnorm_sum
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
    rw [inv_mul_le_iff₀ hScard_pos]
    linarith
  have hsup_le : (Finset.univ.erase (0 : AddChar A ℂ)).sup'
      (univ_erase_nonempty_of_card_eq hcard_char 0)
      (fun ψ ↦ (S.card : ℝ)⁻¹ * ∑ s ∈ S, (χ ψ s).re) ≤ 1 / 2 :=
    (Finset.sup'_le_iff _ _).mpr fun ψ hψ ↦ hchar_bound ψ (Finset.mem_erase.mp hψ).1
  have hgap_ge : 1 / 2 ≤ cayleySpectralGap G (S : Set G) := by linarith [hgap_eq]
  have hdhrv := cayleySpectralGap_le_kazhdanConstant_sq_div_two (Finset.coe_nonempty.mpr hS_ne)
  have hsq : 1 ≤ kazhdanConstant G (S : Set G) ^ 2 := by linarith
  have hnn := kazhdanConstant_nonneg G (S : Set G)
  rw [← hS_coe]
  nlinarith

end Group

/-! ### 3. Products of `SL(Fin 3 × Fin r, ZMod 2)` and affine extensions -/

namespace Matrix.SpecialLinearGroup

private theorem matrix_zmod_two_add_self {m : Type*} (A : Matrix m m (ZMod 2)) : A + A = 0 :=
  Matrix.ext fun i j ↦ CharTwo.add_self_eq_zero (A i j)

private theorem zmod_two_eq_one_of_mul_self : ∀ d : ZMod 2, d * d = 1 → d = 1 := by decide

private theorem zmod_two_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private theorem offDiagBlock_mul {n R : Type*} [Fintype n] [Semiring R]
    (α₁ β₁ α₂ β₂ : Fin 3) (M₁ M₂ : Matrix n n R) :
    Matrix.of (fun p q : Fin 3 × n ↦ if p.1 = α₁ ∧ q.1 = β₁ then M₁ p.2 q.2 else 0) *
      Matrix.of (fun p q : Fin 3 × n ↦ if p.1 = α₂ ∧ q.1 = β₂ then M₂ p.2 q.2 else 0) =
      if β₁ = α₂ then
        Matrix.of (fun p q : Fin 3 × n ↦ if p.1 = α₁ ∧ q.1 = β₂ then (M₁ * M₂) p.2 q.2 else 0)
      else 0 := by
  refine Matrix.ext fun ⟨x, i⟩ ⟨z, l⟩ ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  by_cases hβα : β₁ = α₂
  · subst hβα
    rw [ite_eq_left rfl, Matrix.of_apply, Finset.sum_eq_single β₁
      (fun y _ hy ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [ite_eq_right (fun h : x = α₁ ∧ y = β₁ ↦ hy h.2), zero_mul])
      (fun h ↦ False.elim (h (Finset.mem_univ β₁)))]
    by_cases hxz : x = α₁ ∧ z = β₂
    · rcases hxz with ⟨rfl, rfl⟩
      simp [Matrix.mul_apply]
    · rw [ite_eq_right hxz]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hx : x = α₁
      · have hz : z ≠ β₂ := fun hz ↦ hxz ⟨hx, hz⟩
        simp [hx, hz]
      · simp [hx]
  · rw [ite_eq_right hβα, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hy : y = β₁
    · subst hy
      have hnot : ¬ (y = α₂ ∧ z = β₂) := fun h ↦ hβα h.1
      rw [ite_eq_right hnot, mul_zero]
    · have hnot : ¬ (x = α₁ ∧ y = β₁) := fun h ↦ hy h.2
      rw [ite_eq_right hnot, zero_mul]

/-- Off-diagonal `3 × 3` block transvection `I + E_{α, β}(M)` (`α ≠ β : Fin 3`) in
`Matrix.SpecialLinearGroup (Fin 3 × n) (ZMod 2)`. -/
def blockTransvection {n : Type*} [Fintype n] [DecidableEq n] (α β : Fin 3) (h : α ≠ β)
    (M : Matrix n n (ZMod 2)) : Matrix.SpecialLinearGroup (Fin 3 × n) (ZMod 2) :=
  ⟨1 + Matrix.of (fun p q : Fin 3 × n ↦ if p.1 = α ∧ q.1 = β then M p.2 q.2 else 0), by
    let N : Matrix (Fin 3 × n) (Fin 3 × n) (ZMod 2) :=
      Matrix.of fun p q ↦ if p.1 = α ∧ q.1 = β then M p.2 q.2 else 0
    have hsq : (1 + N) * (1 + N) = 1 := by
      have hN2 : N * N = 0 := by
        simpa [N, h.symm] using offDiagBlock_mul α β α β M M
      have hadd : N + N = 0 := matrix_zmod_two_add_self N
      calc
        (1 + N) * (1 + N) = 1 + (N + N) + N * N := by noncomm_ring
        _ = 1 := by rw [hadd, hN2, add_zero, add_zero]
    have hdet : (1 + N).det * (1 + N).det = 1 := by
      rw [← Matrix.det_mul, hsq, Matrix.det_one]
    exact zmod_two_eq_one_of_mul_self _ hdet⟩

/-- Definitional matrix coercion of `Matrix.SpecialLinearGroup.blockTransvection`. -/
theorem coe_blockTransvection {n : Type*} [Fintype n] [DecidableEq n] (α β : Fin 3) (h : α ≠ β)
    (M : Matrix n n (ZMod 2)) :
    ((blockTransvection α β h M : Matrix.SpecialLinearGroup (Fin 3 × n) (ZMod 2)) :
      Matrix (Fin 3 × n) (Fin 3 × n) (ZMod 2)) =
      1 + Matrix.of (fun p q : Fin 3 × n ↦ if p.1 = α ∧ q.1 = β then M p.2 q.2 else 0) := rfl

private theorem blockTransvection_zero {n : Type*} [Fintype n] [DecidableEq n] (α β : Fin 3)
    (h : α ≠ β) : blockTransvection α β h (0 : Matrix n n (ZMod 2)) = 1 := by
  refine Subtype.ext (Matrix.ext fun p q ↦ ?_)
  rw [coe_blockTransvection, coe_one]
  simp

private theorem blockTransvection_add {n : Type*} [Fintype n] [DecidableEq n] (α β : Fin 3)
    (h : α ≠ β) (M₁ M₂ : Matrix n n (ZMod 2)) :
    blockTransvection α β h (M₁ + M₂) =
      blockTransvection α β h M₁ * blockTransvection α β h M₂ := by
  refine Subtype.ext ?_
  rw [coe_mul, coe_blockTransvection, coe_blockTransvection, coe_blockTransvection]
  let N₁ : Matrix (Fin 3 × n) (Fin 3 × n) (ZMod 2) :=
    Matrix.of fun p q ↦ if p.1 = α ∧ q.1 = β then M₁ p.2 q.2 else 0
  let N₂ : Matrix (Fin 3 × n) (Fin 3 × n) (ZMod 2) :=
    Matrix.of fun p q ↦ if p.1 = α ∧ q.1 = β then M₂ p.2 q.2 else 0
  have hsum : Matrix.of (fun p q : Fin 3 × n ↦
      if p.1 = α ∧ q.1 = β then (M₁ + M₂) p.2 q.2 else 0) = N₁ + N₂ :=
    Matrix.ext fun p q ↦ by
      simp only [N₁, N₂, Matrix.of_apply, Matrix.add_apply]
      split_ifs
      · rfl
      · simp
  have hmul0 : N₁ * N₂ = 0 := by simpa [N₁, N₂, h.symm] using offDiagBlock_mul α β α β M₁ M₂
  change 1 + _ = (1 + N₁) * (1 + N₂)
  rw [hsum]
  calc
    1 + (N₁ + N₂) = 1 + N₁ + N₂ + N₁ * N₂ := by rw [hmul0, add_zero, add_assoc]
    _ = (1 + N₁) * (1 + N₂) := by noncomm_ring

private theorem blockTransvection_inv {n : Type*} [Fintype n] [DecidableEq n] (α β : Fin 3)
    (h : α ≠ β) (M : Matrix n n (ZMod 2)) :
    (blockTransvection α β h M)⁻¹ = blockTransvection α β h M :=
  inv_eq_of_mul_eq_one_right <| by
    rw [← blockTransvection_add, matrix_zmod_two_add_self, blockTransvection_zero]

private theorem blockTransvection_comm {n : Type*} [Fintype n] [DecidableEq n]
    (α₁ β₁ α₂ β₂ : Fin 3) (h₁ : α₁ ≠ β₁) (h₂ : α₂ ≠ β₂) (hβα : β₁ ≠ α₂) (hαβ : α₁ ≠ β₂)
    (M₁ M₂ : Matrix n n (ZMod 2)) :
    blockTransvection α₁ β₁ h₁ M₁ * blockTransvection α₂ β₂ h₂ M₂ =
      blockTransvection α₂ β₂ h₂ M₂ * blockTransvection α₁ β₁ h₁ M₁ := by
  refine Subtype.ext ?_
  rw [coe_mul, coe_mul, coe_blockTransvection, coe_blockTransvection]
  let N₁ : Matrix (Fin 3 × n) (Fin 3 × n) (ZMod 2) :=
    Matrix.of fun p q ↦ if p.1 = α₁ ∧ q.1 = β₁ then M₁ p.2 q.2 else 0
  let N₂ : Matrix (Fin 3 × n) (Fin 3 × n) (ZMod 2) :=
    Matrix.of fun p q ↦ if p.1 = α₂ ∧ q.1 = β₂ then M₂ p.2 q.2 else 0
  have hm1 : N₁ * N₂ = 0 := by simpa [N₁, N₂, hβα] using offDiagBlock_mul α₁ β₁ α₂ β₂ M₁ M₂
  have hm2 : N₂ * N₁ = 0 := by simpa [N₁, N₂, hαβ.symm] using offDiagBlock_mul α₂ β₂ α₁ β₁ M₂ M₁
  change (1 + N₁) * (1 + N₂) = (1 + N₂) * (1 + N₁)
  calc
    (1 + N₁) * (1 + N₂) = 1 + N₁ + N₂ + N₁ * N₂ := by noncomm_ring
    _ = 1 + N₂ + N₁ + N₂ * N₁ := by
        rw [hm1, hm2]
        abel
    _ = (1 + N₂) * (1 + N₁) := by noncomm_ring

private theorem blockTransvection_steinberg {n : Type*} [Fintype n] [DecidableEq n]
    (α β γ : Fin 3) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (M₁ M₂ : Matrix n n (ZMod 2)) :
    blockTransvection α β hαβ M₁ * blockTransvection β γ hβγ M₂ *
        (blockTransvection α β hαβ M₁)⁻¹ =
      blockTransvection α γ hαγ (M₁ * M₂) * blockTransvection β γ hβγ M₂ := by
  rw [blockTransvection_inv]
  refine Subtype.ext ?_
  rw [coe_mul, coe_mul, coe_mul, coe_blockTransvection, coe_blockTransvection,
    coe_blockTransvection]
  let N₁ : Matrix (Fin 3 × n) (Fin 3 × n) (ZMod 2) :=
    Matrix.of fun p q ↦ if p.1 = α ∧ q.1 = β then M₁ p.2 q.2 else 0
  let N₂ : Matrix (Fin 3 × n) (Fin 3 × n) (ZMod 2) :=
    Matrix.of fun p q ↦ if p.1 = β ∧ q.1 = γ then M₂ p.2 q.2 else 0
  let N₃ : Matrix (Fin 3 × n) (Fin 3 × n) (ZMod 2) :=
    Matrix.of fun p q ↦ if p.1 = α ∧ q.1 = γ then (M₁ * M₂) p.2 q.2 else 0
  have h11 : N₁ * N₁ = 0 := by simpa [N₁, hαβ.symm] using offDiagBlock_mul α β α β M₁ M₁
  have h12 : N₁ * N₂ = N₃ := by simpa [N₁, N₂, N₃] using offDiagBlock_mul α β β γ M₁ M₂
  have h21 : N₂ * N₁ = 0 := by simpa [N₁, N₂, hαγ.symm] using offDiagBlock_mul β γ α β M₂ M₁
  have h31 : N₃ * N₁ = 0 := by
    simpa [N₁, N₃, hαγ.symm] using offDiagBlock_mul α γ α β (M₁ * M₂) M₁
  have h32 : N₃ * N₂ = 0 := by
    simpa [N₂, N₃, hβγ.symm] using offDiagBlock_mul α γ β γ (M₁ * M₂) M₂
  have hadd1 : N₁ + N₁ = 0 := matrix_zmod_two_add_self N₁
  change (1 + N₁) * (1 + N₂) * (1 + N₁) = (1 + N₃) * (1 + N₂)
  have hlhs : (1 + N₁) * (1 + N₂) * (1 + N₁) = 1 + N₂ + N₃ := by
    calc
      (1 + N₁) * (1 + N₂) * (1 + N₁)
          = (1 + N₁ + N₂ + N₁ * N₂) * (1 + N₁) := by noncomm_ring
      _ = (1 + N₁ + N₂ + N₃) * (1 + N₁) := by rw [h12]
      _ = 1 + (N₁ + N₁) + N₂ + N₃ + N₁ * N₁ + N₂ * N₁ + N₃ * N₁ := by noncomm_ring
      _ = 1 + N₂ + N₃ := by
          rw [hadd1, h11, h21, h31]
          abel
  have hrhs : (1 + N₃) * (1 + N₂) = 1 + N₂ + N₃ := by
    calc
      (1 + N₃) * (1 + N₂) = 1 + N₃ + N₂ + N₃ * N₂ := by noncomm_ring
      _ = 1 + N₂ + N₃ := by
          rw [h32]
          abel
  exact hlhs.trans hrhs.symm

/-- Coordinatewise `3 × 3` block transvection on the product group
`∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)` over the product matrix ring
`∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)`. -/
def piBlockTransvection {ι : Type*} {r : ι → ℕ} (α β : Fin 3) (h : α ≠ β)
    (M : ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)) :
    ∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2) :=
  fun i ↦ blockTransvection α β h (M i)

@[simp]
theorem piBlockTransvection_apply {ι : Type*} {r : ι → ℕ} (α β : Fin 3) (h : α ≠ β)
    (M : ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)) (i : ι) :
    piBlockTransvection α β h M i = blockTransvection α β h (M i) := rfl

/-- **Uniform Kazhdan expansion of `∏ᵢ SL(Fin 3 × Fin (r i), ZMod 2)` (product bounded-generation
form).** If `gen : Fin k → ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)` generates the product
matrix ring as a unital subring and `∏ᵢ SL(Fin 3 × Fin (r i), ZMod 2)` is boundedly generated in
at most `B` steps by `piBlockTransvection`s, then the `≤ 6 * (1 + k + k^2)`-element set
`Group.elementaryWordTwoFinset gen piBlockTransvection` generates the product group and has Kazhdan
constant at least `Group.elementaryThreeKazhdanBound k B`. -/
theorem kazhdanConstant_pi_fin_three_zmod_two_ge
    {ι : Type u} [Fintype ι] [Nonempty ι]
    {r : ι → ℕ} (hr : ∀ i : ι, 1 ≤ r i)
    {k : ℕ} (gen : Fin k → ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2))
    (hgen : Subring.closure
      (insert (1 : ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)) (Set.range gen)) = ⊤)
    {B : ℕ} (hbdd : ∀ g : ∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2),
      ∃ l : List (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)),
        l.length ≤ B ∧
        (∀ x ∈ l, x ∈ ⋃ (α : Fin 3) (β : Fin 3) (h : α ≠ β),
          Set.range (piBlockTransvection (r := r) α β h)) ∧ l.prod = g) :
    Group.elementaryThreeKazhdanBound k B ≤
        Group.kazhdanConstant (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))
          (Group.elementaryWordTwoFinset gen (piBlockTransvection (r := r)) :
            Set (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))) ∧
      Subgroup.closure
        (Group.elementaryWordTwoFinset gen (piBlockTransvection (r := r)) :
          Set (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))) = ⊤ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hnt : Nontrivial (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)) := by
    let j₀ : Fin (r i₀) := ⟨0, hr i₀⟩
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    refine ⟨piBlockTransvection 0 1 h01 (fun _ ↦ 1), 1, fun heq ↦ ?_⟩
    have hent := congrArg (fun g : ∀ i, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2) ↦
      ((g i₀ : Matrix.SpecialLinearGroup (Fin 3 × Fin (r i₀)) (ZMod 2)) :
        Matrix (Fin 3 × Fin (r i₀)) (Fin 3 × Fin (r i₀)) (ZMod 2)) ((0 : Fin 3), j₀)
        ((1 : Fin 3), j₀)) heq
    simp [piBlockTransvection, coe_blockTransvection] at hent
  exact Group.kazhdanConstant_elementaryWordTwoFinset_ge
    (fun M ↦ funext fun i ↦ matrix_zmod_two_add_self (M i)) gen hgen
    (piBlockTransvection (r := r))
    (fun α β h u v ↦ funext fun i ↦ blockTransvection_add α β h (u i) (v i))
    (fun α₁ β₁ α₂ β₂ h₁ h₂ hβα hαβ u v ↦
      funext fun i ↦ blockTransvection_comm α₁ β₁ α₂ β₂ h₁ h₂ hβα hαβ (u i) (v i))
    (fun α β γ hαβ hβγ hαγ u v ↦
      funext fun i ↦ blockTransvection_steinberg α β γ hαβ hβγ hαγ (u i) (v i))
    hbdd

private def offDiagSchedule : List {p : Fin 3 × Fin 3 // p.1 ≠ p.2} :=
  [⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 0), by decide⟩,
   ⟨(1, 2), by decide⟩, ⟨(2, 0), by decide⟩, ⟨(2, 1), by decide⟩]

private theorem prod_offDiagSchedule_blockTransvection {n : Type*} [Fintype n] [DecidableEq n]
    (q₀ : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}) (M : Matrix n n (ZMod 2)) :
    (offDiagSchedule.map fun q ↦
      blockTransvection q.val.1 q.val.2 q.property (if q = q₀ then M else 0)).prod =
      blockTransvection q₀.val.1 q₀.val.2 q₀.property M := by
  rcases q₀ with ⟨⟨a, b⟩, h⟩
  fin_cases a
  · fin_cases b
    · exact False.elim (h rfl)
    · simp [offDiagSchedule, blockTransvection_zero]
    · simp [offDiagSchedule, blockTransvection_zero]
  · fin_cases b
    · simp [offDiagSchedule, blockTransvection_zero]
    · exact False.elim (h rfl)
    · simp [offDiagSchedule, blockTransvection_zero]
  · fin_cases b
    · simp [offDiagSchedule, blockTransvection_zero]
    · simp [offDiagSchedule, blockTransvection_zero]
    · exact False.elim (h rfl)

private theorem sync_pointwise_bounded_gen {ι : Type*} {r : ι → ℕ} {B : ℕ} :
    ∀ g : ∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2),
      (∀ i : ι, ∃ l : List (Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)),
        l.length ≤ B ∧
        (∀ x ∈ l, x ∈ ⋃ (α : Fin 3) (β : Fin 3) (h : α ≠ β),
          Set.range (blockTransvection (n := Fin (r i)) α β h)) ∧ l.prod = g i) →
      ∃ l : List (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)),
        l.length ≤ 6 * B ∧
        (∀ x ∈ l, x ∈ ⋃ (α : Fin 3) (β : Fin 3) (h : α ≠ β),
          Set.range (piBlockTransvection (r := r) α β h)) ∧ l.prod = g := by
  induction B with
  | zero =>
    intro g hg
    refine ⟨[], by simp, by simp, funext fun i ↦ ?_⟩
    obtain ⟨l, hlen, _, hprod⟩ := hg i
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)] at hprod
    exact hprod
  | succ B ih =>
    intro g hg
    have hex_split (i : ι) : ∃ (q : {p : Fin 3 × Fin 3 // p.1 ≠ p.2})
        (M : Matrix (Fin (r i)) (Fin (r i)) (ZMod 2))
        (l' : List (Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))),
        l'.length ≤ B ∧
        (∀ x ∈ l', x ∈ ⋃ (α : Fin 3) (β : Fin 3) (h : α ≠ β),
          Set.range (blockTransvection (n := Fin (r i)) α β h)) ∧
        blockTransvection q.val.1 q.val.2 q.property M * l'.prod = g i := by
      obtain ⟨l, hlen, hl_mem, hprod⟩ := hg i
      rcases l with _ | ⟨x₀, l'⟩
      · refine ⟨⟨(0, 1), by decide⟩, 0, [], Nat.zero_le B, by simp, ?_⟩
        rw [blockTransvection_zero, one_mul]
        exact hprod
      · have hx₀ := hl_mem x₀ List.mem_cons_self
        simp only [Set.mem_iUnion, Set.mem_range] at hx₀
        obtain ⟨α, β, hαβ, M, rfl⟩ := hx₀
        refine ⟨⟨(α, β), hαβ⟩, M, l', Nat.le_of_succ_le_succ hlen,
          fun x hx ↦ hl_mem x (List.mem_cons_of_mem _ hx), ?_⟩
        rwa [List.prod_cons] at hprod
    choose q M l' hlen' hl_mem' hmul' using hex_split
    obtain ⟨L_tail, hL_len, hL_mem, hL_prod⟩ :=
      ih (fun i ↦ (l' i).prod) (fun i ↦ ⟨l' i, hlen' i, hl_mem' i, rfl⟩)
    let L_head : List (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)) :=
      offDiagSchedule.map fun q₀ ↦
        piBlockTransvection q₀.val.1 q₀.val.2 q₀.property fun i ↦ if q₀ = q i then M i else 0
    refine ⟨L_head ++ L_tail, ?_, ?_, ?_⟩
    · have hhead_len : L_head.length = 6 := by simp [L_head, offDiagSchedule]
      rw [List.length_append, hhead_len]
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · simp only [L_head, List.mem_map] at hx
        obtain ⟨q₀, _, rfl⟩ := hx
        simp only [Set.mem_iUnion, Set.mem_range]
        exact ⟨q₀.val.1, q₀.val.2, q₀.property, _, rfl⟩
      · exact hL_mem x hx
    · rw [List.prod_append, hL_prod]
      funext i
      have hpi_prod :
          ∀ l : List (∀ j : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r j)) (ZMod 2)),
            l.prod i = (l.map fun f ↦ f i).prod := fun l ↦ by
        induction l with
        | nil => rfl
        | cons a l ih_l => simp [ih_l]
      have hhead_i : L_head.prod i =
          blockTransvection (q i).val.1 (q i).val.2 (q i).property (M i) := by
        rw [hpi_prod L_head]
        simp only [L_head, List.map_map, Function.comp_def, piBlockTransvection_apply]
        exact prod_offDiagSchedule_blockTransvection (q i) (M i)
      change L_head.prod i * (l' i).prod = g i
      rw [hhead_i, hmul' i]

/-- **Pointwise bounded-generation form of
`Matrix.SpecialLinearGroup.kazhdanConstant_pi_fin_three_zmod_two_ge`.** Synchronizes pointwise
`≤ B`-step block-transvection generation of each factor `SL(Fin 3 × Fin (r i), ZMod 2)` into
`6 * B` product steps. -/
theorem kazhdanConstant_pi_fin_three_zmod_two_ge_of_pointwise
    {ι : Type u} [Fintype ι] [Nonempty ι]
    {r : ι → ℕ} (hr : ∀ i : ι, 1 ≤ r i)
    {k : ℕ} (gen : Fin k → ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2))
    (hgen : Subring.closure
      (insert (1 : ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)) (Set.range gen)) = ⊤)
    {B : ℕ} (hbdd_pt : ∀ (i : ι) (g : Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)),
      ∃ l : List (Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)),
        l.length ≤ B ∧
        (∀ x ∈ l, x ∈ ⋃ (α : Fin 3) (β : Fin 3) (h : α ≠ β),
          Set.range (blockTransvection (n := Fin (r i)) α β h)) ∧ l.prod = g) :
    Group.elementaryThreeKazhdanBound k (6 * B) ≤
        Group.kazhdanConstant (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))
          (Group.elementaryWordTwoFinset gen (piBlockTransvection (r := r)) :
            Set (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))) ∧
      Subgroup.closure
        (Group.elementaryWordTwoFinset gen (piBlockTransvection (r := r)) :
          Set (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))) = ⊤ :=
  kazhdanConstant_pi_fin_three_zmod_two_ge hr gen hgen
    (fun g ↦ sync_pointwise_bounded_gen g fun i ↦ hbdd_pt i (g i))

/-- Natural action of `Matrix.SpecialLinearGroup n R` by `Matrix.mulVec` on the additive group
`Multiplicative (n → R)`. -/
def mulVecAut {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    Matrix.SpecialLinearGroup n R →* MulAut (Multiplicative (n → R)) where
  toFun A :=
    { toFun v := Multiplicative.ofAdd ((A : Matrix n n R) *ᵥ Multiplicative.toAdd v)
      invFun v := Multiplicative.ofAdd (((A⁻¹ : Matrix.SpecialLinearGroup n R) : Matrix n n R) *ᵥ
        Multiplicative.toAdd v)
      left_inv v := by
        change Multiplicative.ofAdd (_ *ᵥ (_ *ᵥ Multiplicative.toAdd v)) = v
        rw [Matrix.mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, Matrix.one_mulVec,
          ofAdd_toAdd]
      right_inv v := by
        change Multiplicative.ofAdd (_ *ᵥ (_ *ᵥ Multiplicative.toAdd v)) = v
        rw [Matrix.mulVec_mulVec, ← coe_mul, mul_inv_cancel, coe_one, Matrix.one_mulVec,
          ofAdd_toAdd]
      map_mul' u v := by
        change Multiplicative.ofAdd ((A : Matrix n n R) *ᵥ
          (Multiplicative.toAdd u + Multiplicative.toAdd v)) = _
        rw [Matrix.mulVec_add, ofAdd_add] }
  map_one' := MulEquiv.ext fun v ↦ by simp
  map_mul' A B := MulEquiv.ext fun v ↦ by simp [Matrix.mulVec_mulVec]

@[simp]
theorem toAdd_mulVecAut_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix.SpecialLinearGroup n R) (v : Multiplicative (n → R)) :
    Multiplicative.toAdd (mulVecAut A v) = (A : Matrix n n R) *ᵥ Multiplicative.toAdd v := rfl

/-- Coordinatewise `Matrix.mulVec` action of `∀ i : ι, Matrix.SpecialLinearGroup (n i) R` on
`Multiplicative (∀ i : ι, n i → R)`. -/
def piMulVecAut {ι R : Type*} [CommRing R] {n : ι → Type*} [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)] :
    (∀ i : ι, Matrix.SpecialLinearGroup (n i) R) →*
      MulAut (Multiplicative (∀ i : ι, n i → R)) where
  toFun g :=
    { toFun v := Multiplicative.ofAdd fun i ↦ (g i : Matrix (n i) (n i) R) *ᵥ
        Multiplicative.toAdd v i
      invFun v := Multiplicative.ofAdd fun i ↦
        (((g i)⁻¹ : Matrix.SpecialLinearGroup (n i) R) : Matrix (n i) (n i) R) *ᵥ
          Multiplicative.toAdd v i
      left_inv v := by
        have hstep (i : ι) :
            (((g i)⁻¹ : Matrix.SpecialLinearGroup (n i) R) : Matrix (n i) (n i) R) *ᵥ
              ((g i : Matrix (n i) (n i) R) *ᵥ Multiplicative.toAdd v i) =
            Multiplicative.toAdd v i := by
          rw [Matrix.mulVec_mulVec, ← coe_mul, inv_mul_cancel, coe_one, Matrix.one_mulVec]
        change Multiplicative.ofAdd (fun i ↦ _) = v
        simp only [toAdd_ofAdd, hstep]
        exact ofAdd_toAdd v
      right_inv v := by
        have hstep (i : ι) :
            (g i : Matrix (n i) (n i) R) *ᵥ
              ((((g i)⁻¹ : Matrix.SpecialLinearGroup (n i) R) : Matrix (n i) (n i) R) *ᵥ
                Multiplicative.toAdd v i) = Multiplicative.toAdd v i := by
          rw [Matrix.mulVec_mulVec, ← coe_mul, mul_inv_cancel, coe_one, Matrix.one_mulVec]
        change Multiplicative.ofAdd (fun i ↦ _) = v
        simp only [toAdd_ofAdd, hstep]
        exact ofAdd_toAdd v
      map_mul' u v := by
        change Multiplicative.ofAdd (fun i ↦ (g i : Matrix (n i) (n i) R) *ᵥ
          (Multiplicative.toAdd u i + Multiplicative.toAdd v i)) = _
        simp only [Matrix.mulVec_add]
        rfl }
  map_one' := MulEquiv.ext fun v ↦ by
    change Multiplicative.ofAdd (fun i ↦ ((1 : Matrix.SpecialLinearGroup (n i) R) :
      Matrix (n i) (n i) R) *ᵥ Multiplicative.toAdd v i) = v
    simp
  map_mul' g₁ g₂ := MulEquiv.ext fun v ↦ by
    change Multiplicative.ofAdd (fun i ↦
      ((g₁ i * g₂ i : Matrix.SpecialLinearGroup (n i) R) : Matrix (n i) (n i) R) *ᵥ
        Multiplicative.toAdd v i) = _
    simp [Matrix.mulVec_mulVec]

private theorem mulVec_blockTransvection {n : Type*} [Fintype n] [DecidableEq n]
    (α β : Fin 3) (h : α ≠ β) (M : Matrix n n (ZMod 2)) (v : Fin 3 × n → ZMod 2)
    (γ : Fin 3) (j : n) :
    ((blockTransvection α β h M : Matrix (Fin 3 × n) (Fin 3 × n) (ZMod 2)) *ᵥ v) (γ, j) =
      v (γ, j) + if γ = α then (M *ᵥ fun l ↦ v (β, l)) j else 0 := by
  rw [coe_blockTransvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.of_apply]
  by_cases hγ : γ = α
  · subst hγ
    rw [ite_eq_left rfl, Finset.sum_eq_single β
      (fun δ _ hδ ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hδ])
      (fun hb ↦ False.elim (hb (Finset.mem_univ β)))]
    simp [Matrix.mulVec, dotProduct]
  · rw [ite_eq_right hγ]
    exact Finset.sum_eq_zero fun δ _ ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hγ]

private theorem exists_sl_mulVec_eq_of_ne_zero {r : ℕ} (hr : 1 ≤ r)
    {v : Fin 3 × Fin r → ZMod 2} (hv : v ≠ 0) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2),
      (g : Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)) *ᵥ
        (fun p : Fin 3 × Fin r ↦ if p.1 = 0 ∧ p.2.val = 0 then (1 : ZMod 2) else 0) = v := by
  let M3 := Matrix (Fin 3 × Fin r) (Fin 3 × Fin r) (ZMod 2)
  let j₀ : Fin r := ⟨0, hr⟩
  let e₀ : Fin 3 × Fin r → ZMod 2 := fun p ↦ if p.1 = 0 ∧ p.2.val = 0 then 1 else 0
  have he₀_0 (j : Fin r) : e₀ (0, j) = if j = j₀ then 1 else 0 := by
    by_cases hj : j = j₀
    · subst hj
      rfl
    · have hjv : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      change (if (0 : Fin 3) = 0 ∧ j.val = 0 then (1 : ZMod 2) else 0) = if j = j₀ then 1 else 0
      simp [hj, hjv]
  have he₀_1 (j : Fin r) : e₀ (1, j) = 0 := by simp [e₀]
  have he₀_2 (j : Fin r) : e₀ (2, j) = 0 := by simp [e₀]
  let colMat (c : Fin r) (u : Fin r → ZMod 2) : Matrix (Fin r) (Fin r) (ZMod 2) :=
    Matrix.of fun i j ↦ if j = c then u i else 0
  have hcol_mulVec (c : Fin r) (u w : Fin r → ZMod 2) (i : Fin r) :
      (colMat c u *ᵥ w) i = u i * w c := by
    simp [colMat, Matrix.mulVec, dotProduct]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hv_nz : ∃ p : Fin 3 × Fin r, v p = 1 := by
    by_contra! hall
    apply hv
    funext p
    exact (zmod_two_eq_zero_or_one (v p)).resolve_right (hall p)
  have hf3 (δ : Fin 3) : δ = 0 ∨ δ = 1 ∨ δ = 2 := by
    fin_cases δ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hmul3 (g₃ g₂ g₁ : Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) (p : Fin 3 × Fin r) :
      (((g₃ * (g₂ * g₁) : Matrix.SpecialLinearGroup (Fin 3 × Fin r) (ZMod 2)) : M3) *ᵥ
        (fun q : Fin 3 × Fin r ↦ if q.1 = 0 ∧ q.2.val = 0 then (1 : ZMod 2) else 0)) p =
      ((g₃ : M3) *ᵥ ((g₂ : M3) *ᵥ ((g₁ : M3) *ᵥ e₀))) p := by
    refine congrFun ?_ p
    simp only [coe_mul, ← Matrix.mulVec_mulVec]
    rfl
  by_cases hv1 : ∃ j₁ : Fin r, v (1, j₁) = 1
  · obtain ⟨j₁, hj₁⟩ := hv1
    let g₁ := blockTransvection 1 0 h10 (colMat j₀ fun i ↦ v (1, i))
    let g₂ := blockTransvection 2 0 h20 (colMat j₀ fun i ↦ v (2, i))
    let g₃ := blockTransvection 0 1 h01 (colMat j₁ fun i ↦ v (0, i) + e₀ (0, i))
    refine ⟨g₃ * (g₂ * g₁), funext fun ⟨γ, j⟩ ↦ ?_⟩
    rw [hmul3 g₃ g₂ g₁ (γ, j)]
    have hw₁ (δ : Fin 3) (l : Fin r) :
        ((g₁ : M3) *ᵥ e₀) (δ, l) =
          if δ = 0 then e₀ (0, l) else if δ = 1 then v (1, l) else 0 := by
      rw [mulVec_blockTransvection, hcol_mulVec, he₀_0 j₀, ite_eq_left rfl, mul_one]
      rcases hf3 δ with rfl | rfl | rfl
      · simp
      · simp [he₀_1]
      · simp [he₀_2]
    have hw₂ (δ : Fin 3) (l : Fin r) :
        ((g₂ : M3) *ᵥ ((g₁ : M3) *ᵥ e₀)) (δ, l) =
          if δ = 0 then e₀ (0, l) else v (δ, l) := by
      rw [mulVec_blockTransvection, hcol_mulVec, hw₁ 0 j₀, ite_eq_left rfl, he₀_0 j₀,
        ite_eq_left rfl, mul_one]
      rcases hf3 δ with rfl | rfl | rfl
      · simp [hw₁ 0 l]
      · simp [hw₁ 1 l]
      · simp [hw₁ 2 l]
    rw [mulVec_blockTransvection, hcol_mulVec, hw₂ 1 j₁]
    have h1ne0 : (1 : Fin 3) ≠ 0 := by decide
    rw [ite_eq_right h1ne0, hj₁, mul_one]
    rcases hf3 γ with rfl | rfl | rfl
    · rw [hw₂ 0 j, ite_eq_left rfl, ite_eq_left rfl]
      have hchar := CharTwo.add_self_eq_zero (e₀ (0, j))
      calc
        e₀ (0, j) + (v (0, j) + e₀ (0, j)) = v (0, j) + (e₀ (0, j) + e₀ (0, j)) := by abel
        _ = v (0, j) := by rw [hchar, add_zero]
    · simp [hw₂ 1 j]
    · simp [hw₂ 2 j]
  · by_cases hv2 : ∃ j₂ : Fin r, v (2, j₂) = 1
    · obtain ⟨j₂, hj₂⟩ := hv2
      let g₁ := blockTransvection 1 0 h10 (colMat j₀ fun i ↦ v (1, i))
      let g₂ := blockTransvection 2 0 h20 (colMat j₀ fun i ↦ v (2, i))
      let g₃ := blockTransvection 0 2 h02 (colMat j₂ fun i ↦ v (0, i) + e₀ (0, i))
      refine ⟨g₃ * (g₂ * g₁), funext fun ⟨γ, j⟩ ↦ ?_⟩
      rw [hmul3 g₃ g₂ g₁ (γ, j)]
      have hw₁ (δ : Fin 3) (l : Fin r) :
          ((g₁ : M3) *ᵥ e₀) (δ, l) =
            if δ = 0 then e₀ (0, l) else if δ = 1 then v (1, l) else 0 := by
        rw [mulVec_blockTransvection, hcol_mulVec, he₀_0 j₀, ite_eq_left rfl, mul_one]
        rcases hf3 δ with rfl | rfl | rfl
        · simp
        · simp [he₀_1]
        · simp [he₀_2]
      have hw₂ (δ : Fin 3) (l : Fin r) :
          ((g₂ : M3) *ᵥ ((g₁ : M3) *ᵥ e₀)) (δ, l) =
            if δ = 0 then e₀ (0, l) else v (δ, l) := by
        rw [mulVec_blockTransvection, hcol_mulVec, hw₁ 0 j₀, ite_eq_left rfl, he₀_0 j₀,
          ite_eq_left rfl, mul_one]
        rcases hf3 δ with rfl | rfl | rfl
        · simp [hw₁ 0 l]
        · simp [hw₁ 1 l]
        · simp [hw₁ 2 l]
      rw [mulVec_blockTransvection, hcol_mulVec, hw₂ 2 j₂]
      have h2ne0 : (2 : Fin 3) ≠ 0 := by decide
      rw [ite_eq_right h2ne0, hj₂, mul_one]
      rcases hf3 γ with rfl | rfl | rfl
      · rw [hw₂ 0 j, ite_eq_left rfl, ite_eq_left rfl]
        have hchar := CharTwo.add_self_eq_zero (e₀ (0, j))
        calc
          e₀ (0, j) + (v (0, j) + e₀ (0, j)) = v (0, j) + (e₀ (0, j) + e₀ (0, j)) := by abel
          _ = v (0, j) := by rw [hchar, add_zero]
      · simp [hw₂ 1 j]
      · simp [hw₂ 2 j]
    · push Not at hv1 hv2
      have hv1_0 (j : Fin r) : v (1, j) = 0 :=
        (zmod_two_eq_zero_or_one (v (1, j))).resolve_right (hv1 j)
      have hv2_0 (j : Fin r) : v (2, j) = 0 :=
        (zmod_two_eq_zero_or_one (v (2, j))).resolve_right (hv2 j)
      obtain ⟨⟨α₀, j₁⟩, hj₁⟩ := hv_nz
      have hα₀ : α₀ = 0 := by
        rcases hf3 α₀ with rfl | rfl | rfl
        · rfl
        · exact absurd hj₁ (by simp [hv1_0])
        · exact absurd hj₁ (by simp [hv2_0])
      subst hα₀
      let g₁ := blockTransvection 1 0 h10 (colMat j₀ fun i ↦ e₀ (0, i))
      let g₂ := blockTransvection 0 1 h01 (colMat j₀ fun i ↦ v (0, i) + e₀ (0, i))
      let g₃ := blockTransvection 1 0 h10 (colMat j₁ fun i ↦ e₀ (0, i))
      refine ⟨g₃ * (g₂ * g₁), funext fun ⟨γ, j⟩ ↦ ?_⟩
      rw [hmul3 g₃ g₂ g₁ (γ, j)]
      have hw₁ (δ : Fin 3) (l : Fin r) :
          ((g₁ : M3) *ᵥ e₀) (δ, l) =
            if δ = 0 ∨ δ = 1 then e₀ (0, l) else 0 := by
        rw [mulVec_blockTransvection, hcol_mulVec, he₀_0 j₀, ite_eq_left rfl, mul_one]
        rcases hf3 δ with rfl | rfl | rfl
        · simp
        · simp [he₀_1]
        · simp [he₀_2]
      have hw₂ (δ : Fin 3) (l : Fin r) :
          ((g₂ : M3) *ᵥ ((g₁ : M3) *ᵥ e₀)) (δ, l) =
            if δ = 0 then v (0, l) else if δ = 1 then e₀ (0, l) else 0 := by
        rw [mulVec_blockTransvection, hcol_mulVec, hw₁ 1 j₀]
        have h1or : ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 1) := Or.inr rfl
        rw [ite_eq_left h1or, he₀_0 j₀, ite_eq_left rfl, mul_one]
        rcases hf3 δ with rfl | rfl | rfl
        · rw [hw₁ 0 l, ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_left rfl]
          have hchar := CharTwo.add_self_eq_zero (e₀ (0, l))
          calc
            e₀ (0, l) + (v (0, l) + e₀ (0, l)) = v (0, l) + (e₀ (0, l) + e₀ (0, l)) := by abel
            _ = v (0, l) := by rw [hchar, add_zero]
        · simp [hw₁ 1 l]
        · simp [hw₁ 2 l]
      rw [mulVec_blockTransvection, hcol_mulVec, hw₂ 0 j₁, ite_eq_left rfl, hj₁, mul_one]
      rcases hf3 γ with rfl | rfl | rfl
      · simp [hw₂ 0 j]
      · simp [hw₂ 1 j, CharTwo.add_self_eq_zero, hv1_0]
      · simp [hw₂ 2 j, hv2_0]

end Matrix.SpecialLinearGroup

namespace SemidirectProduct

/-- Canonical multiplicative isomorphism `(∀ i, N i) ⋊ (∀ i, H i) ≃* ∀ i, (N i ⋊ H i)` commuting
products with semidirect products. -/
def piMulEquiv {ι : Type*} {N H : ι → Type*} [∀ i, Group (N i)] [∀ i, Group (H i)]
    (φ : ∀ i, H i →* MulAut (N i)) :
    ((∀ i : ι, N i) ⋊[
      { toFun := fun h ↦
          { toFun := fun n i ↦ φ i (h i) (n i)
            invFun := fun n i ↦ (φ i (h i)).symm (n i)
            left_inv := fun n ↦ funext fun i ↦ (φ i (h i)).symm_apply_apply (n i)
            right_inv := fun n ↦ funext fun i ↦ (φ i (h i)).apply_symm_apply (n i)
            map_mul' := fun n₁ n₂ ↦ funext fun i ↦ map_mul (φ i (h i)) (n₁ i) (n₂ i) }
        map_one' := MulEquiv.ext fun n ↦ funext fun i ↦ by simp
        map_mul' := fun h₁ h₂ ↦ MulEquiv.ext fun n ↦ funext fun i ↦ by simp }] (∀ i : ι, H i)) ≃*
      (∀ i : ι, N i ⋊[φ i] H i) where
  toFun x i := ⟨x.left i, x.right i⟩
  invFun f := ⟨fun i ↦ (f i).left, fun i ↦ (f i).right⟩
  left_inv _ := SemidirectProduct.ext rfl rfl
  right_inv _ := funext fun _ ↦ SemidirectProduct.ext rfl rfl
  map_mul' _ _ := funext fun _ ↦ SemidirectProduct.ext rfl rfl

/-- Explicit finite generating set of cardinality at most `1 + 6 * (1 + k + k^2)` for the affine
product `∀ i : ι, Multiplicative (Fin 3 × Fin (r i) → ZMod 2) ⋊ SL(Fin 3 × Fin (r i), ZMod 2)`,
consisting of one nowhere-zero coordinatewise basis translation together with the `≤ 6(1 + k + k^2)`
elementary block transvections at generator words of length at most `2`. -/
def affineBlockFinset {ι : Type*} [Fintype ι] {r : ι → ℕ} {k : ℕ}
    (gen : Fin k → ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)) :
    Finset (∀ i : ι,
      Multiplicative (Fin 3 × Fin (r i) → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
        Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)) :=
  let G_aff := ∀ i : ι,
    Multiplicative (Fin 3 × Fin (r i) → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
      Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)
  let piBT := Matrix.SpecialLinearGroup.piBlockTransvection (r := r)
  insert
    (fun i ↦ SemidirectProduct.inl
      (Multiplicative.ofAdd fun p : Fin 3 × Fin (r i) ↦ if p.1 = 0 ∧ p.2.val = 0 then 1 else 0) :
      G_aff)
    ((Group.elementaryWordTwoFinset gen piBT).image fun g ↦
      (fun i ↦ SemidirectProduct.inr (g i) : G_aff))

/-- `SemidirectProduct.affineBlockFinset gen` has cardinality at most `1 + 6 * (1 + k + k ^ 2)`. -/
theorem card_affineBlockFinset_le {ι : Type*} [Fintype ι] {r : ι → ℕ} {k : ℕ}
    (gen : Fin k → ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)) :
    (affineBlockFinset gen).card ≤ 1 + 6 * (1 + k + k ^ 2) := by
  rw [Nat.add_comm 1]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans
    (Group.card_elementaryWordTwoFinset_le gen
      (Matrix.SpecialLinearGroup.piBlockTransvection (r := r)))))

/-- **Uniform Kazhdan expansion of the affine product
`∏ᵢ ((Fin 3 × Fin (r i) → ZMod 2) ⋊ SL(Fin 3 × Fin (r i), ZMod 2))` (product bounded-generation
form).** Combines `Matrix.SpecialLinearGroup.kazhdanConstant_pi_fin_three_zmod_two_ge`,
`Group.one_le_kazhdanConstant_pi_nowhereZero`, transitivity of `SL(Fin 3 × Fin (r i), ZMod 2)` on
nonzero vectors, and `SemidirectProduct.kazhdanConstant_union_ge`. -/
theorem kazhdanConstant_pi_affine_fin_three_zmod_two_ge
    {ι : Type u} [Fintype ι] [Nonempty ι]
    {r : ι → ℕ} (hr : ∀ i : ι, 1 ≤ r i)
    {k : ℕ} (gen : Fin k → ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2))
    (hgen : Subring.closure
      (insert (1 : ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)) (Set.range gen)) = ⊤)
    {B : ℕ} (hbdd : ∀ g : ∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2),
      ∃ l : List (∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)),
        l.length ≤ B ∧
        (∀ x ∈ l, x ∈ ⋃ (α : Fin 3) (β : Fin 3) (h : α ≠ β),
          Set.range (Matrix.SpecialLinearGroup.piBlockTransvection (r := r) α β h)) ∧ l.prod = g) :
    (√2 / 48) * Group.elementaryThreeKazhdanBound k B ≤
        Group.kazhdanConstant
          (∀ i : ι,
            Multiplicative (Fin 3 × Fin (r i) → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
              Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))
          (affineBlockFinset gen : Set (∀ i : ι,
            Multiplicative (Fin 3 × Fin (r i) → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
              Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))) ∧
      Subgroup.closure
        (affineBlockFinset gen : Set (∀ i : ι,
          Multiplicative (Fin 3 × Fin (r i) → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
            Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))) = ⊤ := by
  let V := fun i : ι ↦ Fin 3 × Fin (r i) → ZMod 2
  let N := Multiplicative (∀ i : ι, V i)
  let H := ∀ i : ι, Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)
  let φ := Matrix.SpecialLinearGroup.piMulVecAut (ι := ι) (R := ZMod 2)
    (n := fun i ↦ Fin 3 × Fin (r i))
  let s₀ : N := Multiplicative.ofAdd fun i p ↦ if p.1 = 0 ∧ p.2.val = 0 then 1 else 0
  let piBT := Matrix.SpecialLinearGroup.piBlockTransvection (r := r)
  let T_fin := Group.elementaryWordTwoFinset gen piBT
  have hcardV (i : ι) : 3 ≤ Fintype.card (V i) := by
    have hr_i := hr i
    have hpow : 2 ^ 3 ≤ 2 ^ (3 * r i) := Nat.pow_le_pow_right (by omega) (by omega)
    have hfc : Fintype.card (V i) = 2 ^ (3 * r i) := by simp [V, ZMod.card]
    omega
  have horbit_sub : {y : N | ∀ i : ι, Multiplicative.toAdd y i ≠ 0} ⊆
      {y : N | ∃ s ∈ ({s₀} : Set N), ∃ h : H, y = φ h s} := by
    intro y hy
    have hex_i : ∀ i : ι, ∃ g : Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2),
        (g : Matrix _ _ _) *ᵥ (Multiplicative.toAdd s₀ i) = Multiplicative.toAdd y i :=
      fun i ↦ Matrix.SpecialLinearGroup.exists_sl_mulVec_eq_of_ne_zero (hr i) (hy i)
    choose h hh using hex_i
    refine ⟨s₀, Set.mem_singleton s₀, h, ?_⟩
    ext i p
    exact (congrFun (hh i) p).symm
  have hκN : 1 ≤ Group.kazhdanConstant N {y : N | ∃ s ∈ ({s₀} : Set N), ∃ h : H, y = φ h s} :=
    (Group.one_le_kazhdanConstant_pi_nowhereZero hcardV).trans
      (Group.kazhdanConstant_mono horbit_sub)
  have hκH : Group.elementaryThreeKazhdanBound k B ≤ Group.kazhdanConstant H (T_fin : Set H) :=
    (Matrix.SpecialLinearGroup.kazhdanConstant_pi_fin_three_zmod_two_ge hr gen hgen hbdd).1
  have hsemi := SemidirectProduct.kazhdanConstant_union_ge φ ({s₀} : Set N) (T_fin : Set H)
  have hprod_bound : (√2 / 48) * Group.elementaryThreeKazhdanBound k B ≤
      Group.kazhdanConstant (N ⋊[φ] H)
        (SemidirectProduct.inl '' ({s₀} : Set N) ∪ SemidirectProduct.inr '' (T_fin : Set H)) := by
    have hm1 : 1 * Group.elementaryThreeKazhdanBound k B ≤
        Group.kazhdanConstant N {y : N | ∃ s ∈ ({s₀} : Set N), ∃ h : H, y = φ h s} *
          Group.kazhdanConstant H (T_fin : Set H) :=
      mul_le_mul hκN hκH (Group.elementaryThreeKazhdanBound_pos k B).le (by linarith)
    have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ √2 / 48)
    linarith
  let iso : (N ⋊[φ] H) ≃*
      (∀ i : ι, Multiplicative (V i) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
        Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)) :=
    { toFun := fun x i ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd x.left i), x.right i⟩
      invFun := fun f ↦
        ⟨Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd (f i).left, fun i ↦ (f i).right⟩
      left_inv := fun _ ↦ SemidirectProduct.ext rfl rfl
      right_inv := fun _ ↦ funext fun _ ↦ SemidirectProduct.ext rfl rfl
      map_mul' := fun _ _ ↦ funext fun _ ↦ SemidirectProduct.ext rfl rfl }
  have himg_eq : iso '' (SemidirectProduct.inl '' ({s₀} : Set N) ∪
      SemidirectProduct.inr '' (T_fin : Set H)) =
      (affineBlockFinset gen : Set (∀ i : ι,
        Multiplicative (V i) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
          Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))) := by
    ext f
    simp only [affineBlockFinset, Finset.coe_insert, Finset.coe_image, Set.image_union,
      Set.image_singleton, Set.image_image, Set.mem_union, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨g, hg, rfl⟩)
      · exact Or.inl (funext fun _ ↦ SemidirectProduct.ext rfl rfl)
      · exact Or.inr ⟨g, hg, funext fun _ ↦ SemidirectProduct.ext rfl rfl⟩
    · rintro (rfl | ⟨g, hg, rfl⟩)
      · exact Or.inl (funext fun _ ↦ SemidirectProduct.ext rfl rfl)
      · exact Or.inr ⟨g, hg, funext fun _ ↦ SemidirectProduct.ext rfl rfl⟩
  have : Finite (N ⋊[φ] H) := Finite.of_equiv (N × H) SemidirectProduct.equivProd.symm
  have : ∀ i : ι, Finite
      (Multiplicative (V i) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
        Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)) :=
    fun _ ↦ Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hkaz : (√2 / 48) * Group.elementaryThreeKazhdanBound k B ≤
      Group.kazhdanConstant
        (∀ i : ι, Multiplicative (V i) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
          Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))
        (affineBlockFinset gen : Set (∀ i : ι,
          Multiplicative (V i) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
            Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))) := by
    rw [← himg_eq, MulEquiv.kazhdanConstant_image_of_finite]
    exact hprod_bound
  have hpos : 0 < (√2 / 48) * Group.elementaryThreeKazhdanBound k B :=
    mul_pos (by positivity) (Group.elementaryThreeKazhdanBound_pos k B)
  exact ⟨hkaz, Subgroup.closure_eq_top_of_kazhdanConstant_pos (hpos.trans_le hkaz)⟩

/-- **Pointwise bounded-generation form of
`SemidirectProduct.kazhdanConstant_pi_affine_fin_three_zmod_two_ge`.** -/
theorem kazhdanConstant_pi_affine_fin_three_zmod_two_ge_of_pointwise
    {ι : Type u} [Fintype ι] [Nonempty ι]
    {r : ι → ℕ} (hr : ∀ i : ι, 1 ≤ r i)
    {k : ℕ} (gen : Fin k → ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2))
    (hgen : Subring.closure
      (insert (1 : ∀ i : ι, Matrix (Fin (r i)) (Fin (r i)) (ZMod 2)) (Set.range gen)) = ⊤)
    {B : ℕ} (hbdd_pt : ∀ (i : ι) (g : Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)),
      ∃ l : List (Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2)),
        l.length ≤ B ∧
        (∀ x ∈ l, x ∈ ⋃ (α : Fin 3) (β : Fin 3) (h : α ≠ β),
          Set.range (Matrix.SpecialLinearGroup.blockTransvection (n := Fin (r i)) α β h)) ∧
        l.prod = g) :
    (√2 / 48) * Group.elementaryThreeKazhdanBound k (6 * B) ≤
        Group.kazhdanConstant
          (∀ i : ι,
            Multiplicative (Fin 3 × Fin (r i) → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
              Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))
          (affineBlockFinset gen : Set (∀ i : ι,
            Multiplicative (Fin 3 × Fin (r i) → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
              Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))) ∧
      Subgroup.closure
        (affineBlockFinset gen : Set (∀ i : ι,
          Multiplicative (Fin 3 × Fin (r i) → ZMod 2) ⋊[Matrix.SpecialLinearGroup.mulVecAut]
            Matrix.SpecialLinearGroup (Fin 3 × Fin (r i)) (ZMod 2))) = ⊤ :=
  kazhdanConstant_pi_affine_fin_three_zmod_two_ge hr gen hgen
    (fun g ↦ Matrix.SpecialLinearGroup.sync_pointwise_bounded_gen g fun i ↦ hbdd_pt i (g i))

end SemidirectProduct

end
