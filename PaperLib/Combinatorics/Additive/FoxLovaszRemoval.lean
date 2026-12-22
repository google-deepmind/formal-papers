module

public import PaperLib.Combinatorics.Additive.SliceRank

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Fox–Lovász Tight Arithmetic Triangle Removal Lemma

This module proves the Fox–Lovász tight arithmetic triangle removal lemma in finite vector spaces
`Fin n → ZMod p` (Fox and Lovász 2017, Theorem 1) unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with unconditional base cases and sharpness
witnesses.

1. **Unconditional zero-triangle and empty-set removal base cases**: whenever
   `#((X ×ˢ Y ×ˢ Z).filter (fun t ↦ t.1 + t.2.1 = t.2.2)) ≤ δ * p ^ (2 * n)` with
   `δ * p ^ (2 * n) < 1` (in particular for `n = 0` and `δ < 1`), or whenever one of `X, Y, Z` is
   empty, taking `X' = X`, `Y' = Y`, `Z' = Z` removes zero elements and achieves zero solutions.
2. **Minimum-removal sharpness witness in `Fin 1 → ZMod 2`**: taking
   `X = Y = Z = Finset.univ : Finset (Fin 1 → ZMod 2)` yields `4` additive triples `x + y = z`,
   and any triangle-free subcollection `(X', Y', Z')` requires removing at least `2` elements
   (tight at `X' = ∅, Y' = Z' = Finset.univ`).
3. **Fox–Lovász tight arithmetic triangle removal lemma**: for every prime `p` and `η > 0`,
   there exists `δ₀ > 0` such that for all `n : ℕ`, `0 < δ < δ₀`, and subsets
   `X, Y, Z ⊆ Fin n → ZMod p` with at most `δ * p ^ (2 * n)` triples `(x, y, z)` solving
   `x + y = z`, all solutions can be destroyed by removing at most
   `δ ^ (1 / ZMod.arithmeticRemovalExponent p - η) * p ^ n` elements. The proof establishes the
   stronger quantitative bound `A(p) * (T / p ^ (2 * n)) ^ (1 / C_p) * p ^ n` by strong induction
   on the triangle count `T`, combining Hahn–Banach bounded-capacity fractional matching duality,
   second-moment affine subspace sampling into `Fin d → ZMod p`, degree-capped independent set
   extraction, and the slice-rank tricolored sum-free upper bound `ZMod.card_tricolored_sumFree_le`.

## Main results

* `PaperLib.ZMod.exists_arithmetic_removal_of_lt_one`: unconditional base case when
  `δ * p ^ (2 * n) < 1` (covering `n = 0` for `δ < 1`).
* `PaperLib.ZMod.exists_arithmetic_removal_of_empty`: unconditional empty-set base case.
* `PaperLib.ZMod.not_arithmetic_removal_zmod2_dim1`: unconditional sharpness witness in
  `Fin 1 → ZMod 2`.
* `PaperLib.ZMod.fox_lovasz_arithmetic_triangle_removal`: Fox–Lovász tight arithmetic triangle
  removal lemma proved unconditionally under standard Lean axioms.

## References

* J. Fox and L. M. Lovász, "A tight bound for Green's arithmetic triangle removal lemma in vector
  spaces", *Adv. Math.* **321** (2017), 287–297, Theorem 1.
* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

public section

open ZMod
open scoped BigOperators Finset

namespace PaperLib.ZMod

section UnconditionalBaseCasesAndSharpness

/-- **Unconditional sub-threshold triangle removal base case**: when `δ > 0`, `p ≥ 1`, and
`δ * p ^ (2 * n) < 1` (in particular for `n = 0` and `δ < 1`), any triple of subsets
`X, Y, Z ⊆ Fin n → ZMod p` with at most `δ * p ^ (2 * n)` solutions to `x + y = z` already has
zero solutions and needs zero removals. -/
theorem exists_arithmetic_removal_of_lt_one {p n : ℕ} (hp : 1 ≤ p) {δ η : ℝ} (hδ : 0 < δ)
    (hsub : δ * (p : ℝ) ^ (2 * n) < 1) (X Y Z : Finset (Fin n → ZMod p))
    (htri : (#((X ×ˢ Y ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) : ℝ) ≤
      δ * (p : ℝ) ^ (2 * n)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ Z' ⊆ Z,
      (∀ x ∈ X', ∀ y ∈ Y', ∀ z ∈ Z', x + y ≠ z) ∧
      (#(X \ X') : ℝ) + (#(Y \ Y') : ℝ) + (#(Z \ Z') : ℝ) ≤
        δ ^ ((1 : ℝ) / arithmeticRemovalExponent p - η) * (p : ℝ) ^ n := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hzero_nat : #((X ×ˢ Y ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) = 0 := by
    have hlt : (#((X ×ˢ Y ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) : ℝ) < 1 :=
      htri.trans_lt hsub
    have hlt_nat : #((X ×ˢ Y ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) < 1 := by
      exact_mod_cast hlt
    omega
  have hfilt_empty : (X ×ˢ Y ×ˢ Z).filter (fun t ↦ t.1 + t.2.1 = t.2.2) = ∅ :=
    Finset.card_eq_zero.mp hzero_nat
  refine ⟨X, Finset.Subset.rfl, Y, Finset.Subset.rfl, Z, Finset.Subset.rfl, ?_, ?_⟩
  · intro x hx y hy z hz hsum
    have hmem : (x, y, z) ∈ (X ×ˢ Y ×ˢ Z).filter (fun t ↦ t.1 + t.2.1 = t.2.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩, hsum⟩
    rw [hfilt_empty] at hmem
    exact Finset.notMem_empty _ hmem
  · simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero]
    exact mul_nonneg (Real.rpow_nonneg hδ.le _) (pow_nonneg hp_pos.le n)

/-- **Unconditional empty-set removal base case**: if any of `X, Y, Z ⊆ Fin n → ZMod p` is
empty, removing zero elements from the nonempty factors and keeping the empty factor eliminates all
solutions to `x + y = z`. -/
theorem exists_arithmetic_removal_of_empty {p n : ℕ} (hp : 1 ≤ p) {δ η : ℝ} (hδ : 0 < δ)
    {X Y Z : Finset (Fin n → ZMod p)} (hemp : X = ∅ ∨ Y = ∅ ∨ Z = ∅) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ Z' ⊆ Z,
      (∀ x ∈ X', ∀ y ∈ Y', ∀ z ∈ Z', x + y ≠ z) ∧
      (#(X \ X') : ℝ) + (#(Y \ Y') : ℝ) + (#(Z \ Z') : ℝ) ≤
        δ ^ ((1 : ℝ) / arithmeticRemovalExponent p - η) * (p : ℝ) ^ n := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  refine ⟨X, Finset.Subset.rfl, Y, Finset.Subset.rfl, Z, Finset.Subset.rfl, ?_, ?_⟩
  · intro x hx y hy z hz _
    rcases hemp with rfl | rfl | rfl
    · exact Finset.notMem_empty x hx
    · exact Finset.notMem_empty y hy
    · exact Finset.notMem_empty z hz
  · simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero]
    exact mul_nonneg (Real.rpow_nonneg hδ.le _) (pow_nonneg hp_pos.le n)

/-- **Minimum-removal sharpness witness in `𝔽₂¹`**: taking `X = Y = Z = Finset.univ` in
`Fin 1 → ZMod 2` gives `4` triples `(x, y, z)` with `x + y = z`, and any solution-free
subfamilies `X' ⊆ X`, `Y' ⊆ Y`, `Z' ⊆ Z` require removing at least `2` elements in total. -/
theorem not_arithmetic_removal_zmod2_dim1 :
    let U : Finset (Fin 1 → ZMod 2) := Finset.univ
    #((U ×ˢ U ×ˢ U).filter fun t ↦ t.1 + t.2.1 = t.2.2) = 4 ∧
      ∀ X' ⊆ U, ∀ Y' ⊆ U, ∀ Z' ⊆ U,
        (∀ x ∈ X', ∀ y ∈ Y', ∀ z ∈ Z', x + y ≠ z) →
        2 ≤ #(U \ X') + #(U \ Y') + #(U \ Z') := by
  decide

end UnconditionalBaseCasesAndSharpness

section FoxLovaszProof

/-! ### 1. Bounded-Capacity Fractional Matching Duality via Hahn–Banach -/

private def tripleCoord {G : Type*} (k : Fin 3) (q : G × G × G) : G :=
  match k with
  | ⟨0, _⟩ => q.1
  | ⟨1, _⟩ => q.2.1
  | ⟨2, _⟩ => q.2.2

private lemma exists_bounded_matching_or_dual_cover
    {G : Type*} [Fintype G] [DecidableEq G]
    (T : Finset (G × G × G)) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 < M) :
    (∃ w : (G × G × G) → ℝ, (∀ q, q ∉ T → w q = 0) ∧ (∀ q, 0 ≤ w q ∧ w q ≤ B) ∧
      (∀ x : G, ∑ q ∈ T.filter (fun q ↦ q.1 = x), w q ≤ 1) ∧
      (∀ y : G, ∑ q ∈ T.filter (fun q ↦ q.2.1 = y), w q ≤ 1) ∧
      (∀ z : G, ∑ q ∈ T.filter (fun q ↦ q.2.2 = z), w q ≤ 1) ∧ M ≤ ∑ q ∈ T, w q) ∨
    (∃ (α₁ α₂ α₃ : G → ℝ) (lam : (G × G × G) → ℝ),
      (∀ x, 0 ≤ α₁ x) ∧ (∀ y, 0 ≤ α₂ y) ∧ (∀ z, 0 ≤ α₃ z) ∧ (∀ q, 0 ≤ lam q) ∧
      (∀ q ∈ T, 1 ≤ α₁ q.1 + α₂ q.2.1 + α₃ q.2.2 + lam q) ∧
      (∑ x : G, α₁ x) + (∑ y : G, α₂ y) + (∑ z : G, α₃ z) + B * ∑ q ∈ T, lam q < M) := by
  classical
  let E := ((Fin 3 × G) → ℝ) × ℝ
  let cube : Set (T → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) B
  let L : (T → ℝ) →ₗ[ℝ] E :=
    { toFun := fun w ↦
        (fun i ↦ ∑ q : T, if tripleCoord i.1 q.val = i.2 then w q else 0, ∑ q : T, w q)
      map_add' := fun w₁ w₂ ↦ Prod.ext (funext fun i ↦ by
        change (∑ q : T, if tripleCoord i.1 q.val = i.2 then w₁ q + w₂ q else 0) =
          (∑ q : T, if tripleCoord i.1 q.val = i.2 then w₁ q else 0) +
          (∑ q : T, if tripleCoord i.1 q.val = i.2 then w₂ q else 0)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring) Finset.sum_add_distrib
      map_smul' := fun r w ↦ Prod.ext (funext fun i ↦ by
        change (∑ q : T, if tripleCoord i.1 q.val = i.2 then r * w q else 0) =
          r * ∑ q : T, if tripleCoord i.1 q.val = i.2 then w q else 0
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring)
        (Finset.mul_sum _ _ _).symm }
  let K₀ : Set E := L '' cube
  let S : Set E := {p : E | (∀ i : Fin 3 × G, p.1 i ≤ 1) ∧ M ≤ p.2}
  by_cases hdisj : Disjoint K₀ S
  · right
    have hK_conv : Convex ℝ K₀ := (convex_pi fun _ _ ↦ convex_Icc 0 B).linear_image L
    have hK_comp : IsCompact K₀ :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).image L.continuous_of_finiteDimensional
    have hS_conv : Convex ℝ S := fun ⟨a₁, s₁⟩ ⟨ha₁, hs₁⟩ ⟨a₂, s₂⟩ ⟨ha₂, hs₂⟩ t₁ t₂ ht₁ ht₂ ht12 ↦
      ⟨fun i ↦ by change t₁ * a₁ i + t₂ * a₂ i ≤ 1; nlinarith [ha₁ i, ha₂ i],
       by change M ≤ t₁ * s₁ + t₂ * s₂; nlinarith⟩
    have hS_cl : IsClosed S := by
      have heq : {p : E | ∀ i : Fin 3 × G, p.1 i ≤ 1} =
          ⋂ i : Fin 3 × G, {p : E | p.1 i ≤ 1} := by ext p; simp
      exact (heq ▸ isClosed_iInter fun i ↦
        isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const).inter
        (isClosed_le continuous_const continuous_snd)
    obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hS_conv hS_cl hdisj
    let ψ : Fin 3 × G → ℝ := fun i ↦ f (Pi.single i (1 : ℝ), (0 : ℝ))
    let μ : ℝ := f ((0 : (Fin 3 × G) → ℝ), (1 : ℝ))
    have hf_eq : ∀ p : E, f p = (∑ i : Fin 3 × G, p.1 i * ψ i) + p.2 * μ := fun ⟨a, s⟩ ↦ by
      have hdecomp : (a, s) = (∑ i : Fin 3 × G, a i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
          s • ((0 : (Fin 3 × G) → ℝ), (1 : ℝ)) :=
        Prod.ext (funext fun i ↦ by simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
          (by simp [Prod.snd_sum])
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_smul]; simp only [map_smul, ψ, μ, smul_eq_mul]
    have hψ_nonpos : ∀ i₀ : Fin 3 × G, ψ i₀ ≤ 0 := fun i₀ ↦ by
      by_contra hpos; push Not at hpos
      let t : ℝ := max 0 (((∑ i : Fin 3 × G, ψ i) + M * μ - v) / ψ i₀) + 1
      have ht_nn : 0 ≤ t := by positivity
      have ht_gt : ((∑ i : Fin 3 × G, ψ i) + M * μ - v) / ψ i₀ < t := by
        dsimp [t]; linarith [le_max_right 0 (((∑ i : Fin 3 × G, ψ i) + M * μ - v) / ψ i₀)]
      let b : E := (fun i ↦ if i = i₀ then 1 - t else 1, M)
      have hfb := hfv b ⟨fun i ↦ by by_cases hi : i = i₀ <;> simp [b, hi, ht_nn], le_rfl⟩
      rw [hf_eq] at hfb
      have hsum : (∑ i : Fin 3 × G, b.1 i * ψ i) = (∑ i : Fin 3 × G, ψ i) - t * ψ i₀ := by
        rw [show (∑ i : Fin 3 × G, b.1 i * ψ i) =
            ∑ i : Fin 3 × G, (ψ i - if i = i₀ then t * ψ i₀ else 0) from
          Finset.sum_congr rfl fun i _ ↦
            if hi : i = i₀ then by simp [b, hi]; ring else by simp [b, hi],
          Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
      rw [hsum] at hfb; linarith [(div_lt_iff₀ hpos).mp ht_gt]
    have h0_lt_u : (0 : ℝ) < u := by simpa using hfu 0 ⟨0, fun _ _ ↦ ⟨le_rfl, hB⟩, by simp⟩
    have hv_lt_1 : v < (∑ i : Fin 3 × G, ψ i) + M * μ := by
      have h := hfv ((fun _ : Fin 3 × G ↦ (1 : ℝ)), M) ⟨fun _ ↦ le_rfl, le_rfl⟩
      rw [hf_eq] at h; simpa using h
    have hμ_pos : 0 < μ := pos_of_mul_pos_right
      (by linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hψ_nonpos i]) hM.le
    let α₁ : G → ℝ := fun x ↦ -ψ (0, x) / μ
    let α₂ : G → ℝ := fun y ↦ -ψ (1, y) / μ
    let α₃ : G → ℝ := fun z ↦ -ψ (2, z) / μ
    let lam : (G × G × G) → ℝ := fun q ↦ max 0 (1 - (α₁ q.1 + α₂ q.2.1 + α₃ q.2.2))
    refine ⟨α₁, α₂, α₃, lam,
      fun x ↦ div_nonneg (neg_nonneg.mpr (hψ_nonpos (0, x))) hμ_pos.le,
      fun y ↦ div_nonneg (neg_nonneg.mpr (hψ_nonpos (1, y))) hμ_pos.le,
      fun z ↦ div_nonneg (neg_nonneg.mpr (hψ_nonpos (2, z))) hμ_pos.le,
      fun _ ↦ le_max_left _ _,
      fun q _ ↦ by linarith [le_max_right (0 : ℝ) (1 - (α₁ q.1 + α₂ q.2.1 + α₃ q.2.2))], ?_⟩
    let wStar : T → ℝ :=
      fun q ↦ if 0 < 1 - (α₁ q.val.1 + α₂ q.val.2.1 + α₃ q.val.2.2) then B else 0
    have hfw : f (L wStar) < (∑ i : Fin 3 × G, ψ i) + M * μ :=
      (hfu (L wStar) ⟨wStar, fun q _ ↦ by
        dsimp [wStar]; split_ifs <;> [exact ⟨hB, le_rfl⟩; exact ⟨le_rfl, hB⟩], rfl⟩).trans
        (huv.trans hv_lt_1)
    rw [hf_eq] at hfw
    have hsum_i : ∀ (g : Fin 3 × G → ℝ), ∑ i : Fin 3 × G, g i =
        (∑ x : G, g (0, x)) + (∑ y : G, g (1, y)) + (∑ z : G, g (2, z)) := fun g ↦ by
      rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    have hcoord_sum : ∀ k : Fin 3,
        ∑ g : G, (L wStar).1 (k, g) * ψ (k, g) = ∑ q : T, wStar q * ψ (k, tripleCoord k q.val) :=
      fun k ↦ by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hL_eval : (∑ i : Fin 3 × G, (L wStar).1 i * ψ i) + (L wStar).2 * μ =
        μ * (B * ∑ q ∈ T, lam q) := by
      rw [hsum_i, hcoord_sum 0, hcoord_sum 1, hcoord_sum 2,
        show (L wStar).2 * μ = ∑ q : T, wStar q * μ by simp [L, Finset.sum_mul],
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_coe_sort T (fun q ↦ lam q), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [show wStar q * ψ (0, tripleCoord 0 q.val) + wStar q * ψ (1, tripleCoord 1 q.val) +
          wStar q * ψ (2, tripleCoord 2 q.val) + wStar q * μ =
          wStar q * (μ * (1 - (α₁ q.val.1 + α₂ q.val.2.1 + α₃ q.val.2.2))) by
        simp only [tripleCoord, α₁, α₂, α₃]; field_simp [hμ_pos.ne']; ring]
      dsimp [wStar, lam]; split_ifs with hpos_q
      · rw [max_eq_right hpos_q.le]; ring
      · push Not at hpos_q; rw [max_eq_left hpos_q]; ring
    have hψ_sum : ∑ i : Fin 3 × G, ψ i =
        -μ * ((∑ x : G, α₁ x) + (∑ y : G, α₂ y) + (∑ z : G, α₃ z)) := by
      rw [hsum_i]; dsimp [α₁, α₂, α₃]
      simp_rw [div_eq_mul_inv, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      field_simp [hμ_pos.ne']; ring
    rw [hL_eval, hψ_sum] at hfw; exact lt_of_mul_lt_mul_left (by linarith) hμ_pos.le
  · left
    rw [Set.not_disjoint_iff] at hdisj; rcases hdisj with ⟨p, ⟨w, hw_cube, rfl⟩, hS⟩
    let w' : (G × G × G) → ℝ := fun q ↦ if hq : q ∈ T then w ⟨q, hq⟩ else 0
    have hcoord_le : ∀ (k : Fin 3) (g : G),
        ∑ q ∈ T.filter (fun q ↦ tripleCoord k q = g), w' q ≤ 1 := fun k g ↦ by
      rw [Finset.sum_filter, ← Finset.sum_coe_sort T]
      exact (Finset.sum_congr rfl fun q _ ↦ by simp [w', q.property]).trans_le (hS.1 (k, g))
    refine ⟨w', fun q hq ↦ by simp [w', hq], fun q ↦ by
      by_cases hq : q ∈ T
      · simpa [w', hq] using hw_cube ⟨q, hq⟩ (Set.mem_univ _)
      · simp [w', hq, hB],
      hcoord_le 0, hcoord_le 1, hcoord_le 2, ?_⟩
    rw [← Finset.sum_coe_sort T]
    exact hS.2.trans_eq (Finset.sum_congr rfl fun q _ ↦ by simp [w', q.property])

/-! ### 2. Second-Moment Affine Subspace Sampling -/

private def evalLin {p d n : ℕ} (φ : Fin d → Fin n → ZMod p) (u : Fin d → ZMod p) :
    Fin n → ZMod p :=
  ∑ r : Fin d, u r • φ r

private lemma evalLin_add {p d n : ℕ} (φ : Fin d → Fin n → ZMod p) (u v : Fin d → ZMod p) :
    evalLin φ (u + v) = evalLin φ u + evalLin φ v := by
  simp only [evalLin, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma evalLin_sub {p d n : ℕ} (φ : Fin d → Fin n → ZMod p) (u v : Fin d → ZMod p) :
    evalLin φ (u - v) = evalLin φ u - evalLin φ v := by
  simp only [evalLin, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma sum_affine_pair {p d n : ℕ} [NeZero p]
    (u v : Fin d → ZMod p) (g : (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ) :
    ∑ ω : (Fin d → Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p),
        g (ω.2.1 + evalLin ω.1 u) (ω.2.2 + evalLin ω.1 v) =
      (p : ℝ) ^ (d * n) * ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p, g x y := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ φ : Fin d → Fin n → ZMod p,
      ∑ ab : (Fin n → ZMod p) × (Fin n → ZMod p),
          g (ab.1 + evalLin φ u) (ab.2 + evalLin φ v) =
        ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p, g x y := fun φ ↦
    (Fintype.sum_prod_type _).trans <|
      Fintype.sum_equiv (Equiv.addRight (evalLin φ u)) _ _ fun _ ↦
        Fintype.sum_equiv (Equiv.addRight (evalLin φ v)) _ _ fun _ ↦ rfl
  simp_rw [hinner]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, mul_comm, Nat.cast_pow]

private lemma sum_affine_triple_row {p d n : ℕ} [Fact p.Prime]
    (u v₁ v₂ : Fin d → ZMod p) (hne : v₁ ≠ v₂)
    (f : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ) :
    ∑ ω : (Fin d → Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p),
        f (ω.2.1 + evalLin ω.1 u) (ω.2.2 + evalLin ω.1 v₁) (ω.2.2 + evalLin ω.1 v₂) =
      (p : ℝ) ^ ((d - 1) * n) *
        ∑ x : Fin n → ZMod p, ∑ y₁ : Fin n → ZMod p, ∑ y₂ : Fin n → ZMod p, f x y₁ y₂ := by
  obtain ⟨r₀, hc⟩ : ∃ r₀ : Fin d, v₂ r₀ - v₁ r₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (funext fun r ↦ (sub_eq_zero.mp (hall r)).symm)
  let c : ZMod p := v₂ r₀ - v₁ r₀
  let rest : (Fin d → Fin n → ZMod p) → (Fin n → ZMod p) :=
    fun φ ↦ ∑ r ∈ Finset.univ.erase r₀, (v₂ r - v₁ r) • φ r
  have heval_diff : ∀ φ : Fin d → Fin n → ZMod p,
      evalLin φ v₂ - evalLin φ v₁ = c • φ r₀ + rest φ := fun φ ↦ by
    rw [← evalLin_sub]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ r₀)).symm
  let Ω := (Fin d → Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)
  let fwd : Ω → Ω := fun ω ↦
    (fun r ↦ if r = r₀ then ω.2.2 + evalLin ω.1 v₂ else ω.1 r,
     ω.2.1 + evalLin ω.1 u, ω.2.2 + evalLin ω.1 v₁)
  let bwd : Ω → Ω := fun ω' ↦
    let φ : Fin d → Fin n → ZMod p :=
      fun r ↦ if r = r₀ then c⁻¹ • (ω'.1 r₀ - ω'.2.2 - rest ω'.1) else ω'.1 r
    (φ, ω'.2.1 - evalLin φ u, ω'.2.2 - evalLin φ v₁)
  have hrest_eq : ∀ (φ : Fin d → Fin n → ZMod p) (w : Fin n → ZMod p),
      rest (fun r ↦ if r = r₀ then w else φ r) = rest φ := fun φ w ↦
    Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1]
  have hleft : Function.LeftInverse bwd fwd := fun ⟨φ, a, b⟩ ↦ by
    have hrest1 : rest (fwd (φ, a, b)).1 = rest φ := hrest_eq φ _
    have hφ0 : c⁻¹ • (evalLin φ v₂ - evalLin φ v₁ - rest φ) = φ r₀ := by
      rw [show evalLin φ v₂ - evalLin φ v₁ - rest φ = c • φ r₀ by rw [heval_diff φ]; abel,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hφ_eq : (bwd (fwd (φ, a, b))).1 = φ := funext fun r ↦
      if hr : r = r₀ then by subst hr; simp [bwd, fwd, hrest1, hφ0] else by simp [bwd, fwd, hr]
    exact Prod.ext hφ_eq (Prod.ext
      (by change _ + _ - evalLin (bwd (fwd (φ, a, b))).1 _ = _; rw [hφ_eq]; abel)
      (by change _ + _ - evalLin (bwd (fwd (φ, a, b))).1 _ = _; rw [hφ_eq]; abel))
  have hright : Function.RightInverse bwd fwd := fun ⟨φ', x, y₁⟩ ↦ by
    let φ : Fin d → Fin n → ZMod p :=
      fun r ↦ if r = r₀ then c⁻¹ • (φ' r₀ - y₁ - rest φ') else φ' r
    have hdiff_φ : evalLin φ v₂ - evalLin φ v₁ = φ' r₀ - y₁ := by
      rw [heval_diff φ, hrest_eq φ' _, show φ r₀ = c⁻¹ • (φ' r₀ - y₁ - rest φ') by simp [φ],
        smul_smul, mul_inv_cancel₀ hc, one_smul]; abel
    refine Prod.ext (funext fun r ↦ ?_) (Prod.ext
      (by change (_ - evalLin φ _) + evalLin φ _ = _; abel)
      (by change (_ - evalLin φ _) + evalLin φ _ = _; abel))
    by_cases hr : r = r₀
    · subst hr
      have hval : (y₁ - evalLin φ v₁) + evalLin φ v₂ = φ' r := by
        rw [show (y₁ - evalLin φ v₁) + evalLin φ v₂ = y₁ + (evalLin φ v₂ - evalLin φ v₁) by abel,
          hdiff_φ]; abel
      simpa [fwd, bwd, φ] using hval
    · simp [fwd, bwd, hr]
  let e : Ω ≃ Ω := ⟨fwd, bwd, hleft, hright⟩
  have hsum_eq : ∑ ω : Ω,
      f (ω.2.1 + evalLin ω.1 u) (ω.2.2 + evalLin ω.1 v₁) (ω.2.2 + evalLin ω.1 v₂) =
      ∑ ω' : Ω, f ω'.2.1 ω'.2.2 (ω'.1 r₀) := Fintype.sum_equiv e _ _ fun ω ↦ by simp [e, fwd]
  rw [hsum_eq, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (φ' : Fin d → Fin n → ZMod p) (y₁ : Fin n → ZMod p) ↦ f _ y₁ (φ' r₀))]
  have hfiber : ∀ (x y₁ : Fin n → ZMod p),
      ∑ φ' : Fin d → Fin n → ZMod p, f x y₁ (φ' r₀) =
        (p : ℝ) ^ ((d - 1) * n) * ∑ y₂ : Fin n → ZMod p, f x y₁ y₂ := fun x y₁ ↦ by
    let splitEquiv : (Fin d → Fin n → ZMod p) ≃
        (Fin n → ZMod p) × ({r : Fin d // r ≠ r₀} → Fin n → ZMod p) :=
      ⟨fun φ' ↦ (φ' r₀, fun r ↦ φ' r.val), fun q r ↦ if h : r = r₀ then q.1 else q.2 ⟨r, h⟩,
       fun φ' ↦ funext fun r ↦ by by_cases h : r = r₀ <;> simp [h],
       fun ⟨w, g⟩ ↦ Prod.ext (by simp) (funext fun r ↦ by simp [r.property])⟩
    rw [Fintype.sum_equiv splitEquiv (fun φ' ↦ f x y₁ (φ' r₀)) (fun q ↦ f x y₁ q.1) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rw [← Finset.mul_sum]; congr 1
    have hcard_sub : Fintype.card {r : Fin d // r ≠ r₀} = d - 1 := by
      simp [Fintype.card_subtype_compl, Fintype.card_unique]
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, hcard_sub,
      ← pow_mul, mul_comm, Nat.cast_pow]
  simp_rw [hfiber, ← Finset.mul_sum]

private lemma sum_affine_triple_col {p d n : ℕ} [Fact p.Prime]
    (u₁ u₂ v : Fin d → ZMod p) (hne : u₁ ≠ u₂)
    (f : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ) :
    ∑ ω : (Fin d → Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p),
        f (ω.2.1 + evalLin ω.1 u₁) (ω.2.1 + evalLin ω.1 u₂) (ω.2.2 + evalLin ω.1 v) =
      (p : ℝ) ^ ((d - 1) * n) *
        ∑ x₁ : Fin n → ZMod p, ∑ x₂ : Fin n → ZMod p, ∑ y : Fin n → ZMod p, f x₁ x₂ y := by
  let Ω := (Fin d → Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)
  let sw : Ω ≃ Ω := ⟨fun ω ↦ (ω.1, ω.2.2, ω.2.1), fun ω ↦ (ω.1, ω.2.2, ω.2.1),
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [Fintype.sum_equiv sw
      (fun ω ↦ f (ω.2.1 + evalLin ω.1 u₁) (ω.2.1 + evalLin ω.1 u₂) (ω.2.2 + evalLin ω.1 v))
      (fun ω ↦ f (ω.2.2 + evalLin ω.1 u₁) (ω.2.2 + evalLin ω.1 u₂) (ω.2.1 + evalLin ω.1 v))
      (fun _ ↦ rfl), sum_affine_triple_row v u₁ u₂ hne (fun y x₁ x₂ ↦ f x₁ x₂ y)]
  congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_affine_triple_diag {p d n : ℕ} [Fact p.Prime]
    (s u₁ u₂ : Fin d → ZMod p) (hne : u₁ ≠ u₂)
    (f : (Fin n → ZMod p) → (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ) :
    ∑ ω : (Fin d → Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p),
        f (ω.2.1 + evalLin ω.1 u₁) (ω.2.1 + evalLin ω.1 u₂)
          (ω.2.1 + ω.2.2 + evalLin ω.1 s) =
      (p : ℝ) ^ ((d - 1) * n) *
        ∑ x₁ : Fin n → ZMod p, ∑ x₂ : Fin n → ZMod p, ∑ z : Fin n → ZMod p, f x₁ x₂ z := by
  let Ω := (Fin d → Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)
  let sh : Ω ≃ Ω := ⟨fun ω ↦ (ω.1, ω.2.1, ω.2.1 + ω.2.2), fun ω ↦ (ω.1, ω.2.1, ω.2.2 - ω.2.1),
    fun ⟨_, _, _⟩ ↦ by ext <;> simp, fun ⟨_, _, _⟩ ↦ by ext <;> simp⟩
  rw [Fintype.sum_equiv sh
      (fun ω ↦ f (ω.2.1 + evalLin ω.1 u₁) (ω.2.1 + evalLin ω.1 u₂)
        (ω.2.1 + ω.2.2 + evalLin ω.1 s))
      (fun ω ↦ f (ω.2.1 + evalLin ω.1 u₁) (ω.2.1 + evalLin ω.1 u₂) (ω.2.2 + evalLin ω.1 s))
      (fun _ ↦ rfl)]
  exact sum_affine_triple_col u₁ u₂ s hne f

private lemma card_add_triples_eq {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (X Y Z : Finset G) :
    (#((X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2) : ℝ) =
      ∑ x : G, ∑ y : G, if x ∈ X ∧ y ∈ Y ∧ x + y ∈ Z then (1 : ℝ) else 0 := by
  have hcard : #((X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2) =
      #((Finset.univ ×ˢ Finset.univ : Finset (G × G)).filter
        fun xy ↦ xy.1 ∈ X ∧ xy.2 ∈ Y ∧ xy.1 + xy.2 ∈ Z) :=
    Finset.card_bij (fun q _ ↦ (q.1, q.2.1))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨hq.1.1, hq.1.2.1, hq.2 ▸ hq.1.2.2⟩)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by
        simp only [Finset.mem_filter] at hq₁ hq₂; rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext h1 (Prod.ext h2 (by rw [← hq₁.2, ← hq₂.2, h1, h2])))
      (fun xy hxy ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hxy
        exact ⟨(xy.1, xy.2, xy.1 + xy.2), by simp [hxy.1, hxy.2.1, hxy.2.2], rfl⟩)
  rw [hcard, Finset.card_filter, Nat.cast_sum, Finset.sum_product]; simp

private lemma exists_subspace_weighted_triples
    {p n d : ℕ} [Fact p.Prime] (hd : d ≤ n) (X Y Z : Finset (Fin n → ZMod p))
    (W : (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ)
    (hW_supp : ∀ x y, W x y ≠ 0 → x ∈ X ∧ y ∈ Y ∧ x + y ∈ Z)
    (hW_nonneg : ∀ x y, 0 ≤ W x y) (hW_le : ∀ x y, W x y ≤ ((p : ℝ) ^ (n - d))⁻¹)
    (hW_row : ∀ x, ∑ y : Fin n → ZMod p, W x y ≤ 1)
    (hW_col : ∀ y, ∑ x : Fin n → ZMod p, W x y ≤ 1)
    (hW_diag : ∀ z, ∑ x : Fin n → ZMod p, W x (z - x) ≤ 1) (lamC : ℝ) :
    let ν : ℝ := ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p, W x y
    let t : ℕ := #((X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2)
    ∃ (X' Y' Z' : Finset (Fin d → ZMod p)) (w' : (Fin d → ZMod p) → (Fin d → ZMod p) → ℝ),
      (∀ u v, w' u v ≠ 0 → u ∈ X' ∧ v ∈ Y' ∧ u + v ∈ Z') ∧ (∀ u v, 0 ≤ w' u v) ∧
      (∀ u, ∑ v : Fin d → ZMod p, w' u v ≤ 12) ∧ (∀ v, ∑ u : Fin d → ZMod p, w' u v ≤ 12) ∧
      (∀ s, ∑ u : Fin d → ZMod p, w' u (s - u) ≤ 12) ∧
      (1 / 2 : ℝ) * ((p : ℝ) ^ d / (p : ℝ) ^ n) * ν -
          lamC * ((p : ℝ) ^ (2 * d) / (p : ℝ) ^ (2 * n)) * (t : ℝ) ≤
        (∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p, w' u v) -
          lamC * (#((X' ×ˢ Y' ×ˢ Z').filter fun q ↦ q.1 + q.2.1 = q.2.2) : ℝ) := by
  classical
  intro ν t
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpnd_pos : (0 : ℝ) < (p : ℝ) ^ (n - d) := pow_pos hp_pos _
  have hν_nn : 0 ≤ ν := Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hW_nonneg x y
  let Ω := (Fin d → Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)
  let wTilde : Ω → (Fin d → ZMod p) → (Fin d → ZMod p) → ℝ :=
    fun ω u v ↦ (p : ℝ) ^ (n - d) * W (ω.2.1 + evalLin ω.1 u) (ω.2.2 + evalLin ω.1 v)
  let R : Ω → (Fin d → ZMod p) → ℝ := fun ω u ↦ ∑ v : Fin d → ZMod p, wTilde ω u v
  let C : Ω → (Fin d → ZMod p) → ℝ := fun ω v ↦ ∑ u : Fin d → ZMod p, wTilde ω u v
  let D : Ω → (Fin d → ZMod p) → ℝ := fun ω s ↦ ∑ u : Fin d → ZMod p, wTilde ω u (s - u)
  let wCap : Ω → (Fin d → ZMod p) → (Fin d → ZMod p) → ℝ :=
    fun ω u v ↦ if R ω u ≤ 12 ∧ C ω v ≤ 12 ∧ D ω (u + v) ≤ 12 then wTilde ω u v else 0
  let Xω : Ω → Finset (Fin d → ZMod p) :=
    fun ω ↦ Finset.univ.filter fun u ↦ ω.2.1 + evalLin ω.1 u ∈ X
  let Yω : Ω → Finset (Fin d → ZMod p) :=
    fun ω ↦ Finset.univ.filter fun v ↦ ω.2.2 + evalLin ω.1 v ∈ Y
  let Zω : Ω → Finset (Fin d → ZMod p) :=
    fun ω ↦ Finset.univ.filter fun s ↦ ω.2.1 + ω.2.2 + evalLin ω.1 s ∈ Z
  let Tω : Ω → ℕ := fun ω ↦ #((Xω ω ×ˢ Yω ω ×ˢ Zω ω).filter fun q ↦ q.1 + q.2.1 = q.2.2)
  have hwT_nn : ∀ ω u v, 0 ≤ wTilde ω u v := fun ω u v ↦ mul_nonneg hpnd_pos.le (hW_nonneg _ _)
  have hpow_nd_d : (p : ℝ) ^ (n - d) * (p : ℝ) ^ d = (p : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hsum_wT : ∑ ω : Ω, ∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p, wTilde ω u v =
      (p : ℝ) ^ (d * n + n + d) * ν := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (ω : Ω) (v : Fin d → ZMod p) ↦ wTilde ω _ v)]
    have hpt : ∀ u v : Fin d → ZMod p,
        ∑ ω : Ω, wTilde ω u v = (p : ℝ) ^ (n - d) * ((p : ℝ) ^ (d * n) * ν) := fun u v ↦ by
      simp only [wTilde, ← Finset.mul_sum]; rw [sum_affine_pair u v W]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    rw [← show d + d + (n - d) + d * n = d * n + n + d by omega]; simp only [pow_add]; ring
  have hsum_W_sq : ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p, W x y ^ 2 ≤
      ((p : ℝ) ^ (n - d))⁻¹ * ν := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦
      (sq (W x y)).symm ▸ mul_le_mul_of_nonneg_right (hW_le x y) (hW_nonneg x y)
  have hsum_sq_le : ∀ (f : (Fin n → ZMod p) → ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      ∑ x : Fin n → ZMod p, f x ^ 2 ≤ ∑ x : Fin n → ZMod p, f x := fun f hnn hle ↦
    Finset.sum_le_sum fun x _ ↦ by nlinarith [hnn x, hle x]
  have hsum_row_sq : ∑ x : Fin n → ZMod p, (∑ y : Fin n → ZMod p, W x y) ^ 2 ≤ ν :=
    hsum_sq_le _ (fun x ↦ Finset.sum_nonneg fun y _ ↦ hW_nonneg x y) hW_row
  have hsum_col_sq : ∑ y : Fin n → ZMod p, (∑ x : Fin n → ZMod p, W x y) ^ 2 ≤ ν := by
    rw [show ν = ∑ y : Fin n → ZMod p, ∑ x : Fin n → ZMod p, W x y from Finset.sum_comm]
    exact hsum_sq_le _ (fun y ↦ Finset.sum_nonneg fun x _ ↦ hW_nonneg x y) hW_col
  have hsum_diag_sq : ∑ z : Fin n → ZMod p, (∑ x : Fin n → ZMod p, W x (z - x)) ^ 2 ≤ ν := by
    have hdiag_eq : ∑ z : Fin n → ZMod p, ∑ x : Fin n → ZMod p, W x (z - x) = ν :=
      Finset.sum_comm.trans <| Finset.sum_congr rfl fun x _ ↦
        Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ ↦ rfl
    rw [← hdiag_eq]
    exact hsum_sq_le _ (fun z ↦ Finset.sum_nonneg fun x _ ↦ hW_nonneg x (z - x)) hW_diag
  have hwT_sq_le : ∀ u v : Fin d → ZMod p, ∑ ω : Ω, (wTilde ω u v) ^ 2 ≤
      ((p : ℝ) ^ (n - d)) ^ 2 * ((p : ℝ) ^ (d * n) * (((p : ℝ) ^ (n - d))⁻¹ * ν)) := fun u v ↦ by
    have hsq : ∀ ω : Ω, (wTilde ω u v) ^ 2 = ((p : ℝ) ^ (n - d)) ^ 2 *
        (W (ω.2.1 + evalLin ω.1 u) (ω.2.2 + evalLin ω.1 v)) ^ 2 := fun ω ↦ by dsimp [wTilde]; ring
    simp_rw [hsq, ← Finset.mul_sum]; rw [sum_affine_pair u v (fun x y ↦ W x y ^ 2)]; gcongr
  have hsq_bound : ∀ (F : Ω → (Fin d → ZMod p) → (Fin d → ZMod p) → ℝ),
      (∀ a b, ∑ ω : Ω, (F ω a b) ^ 2 ≤
        ((p : ℝ) ^ (n - d)) ^ 2 * ((p : ℝ) ^ (d * n) * (((p : ℝ) ^ (n - d))⁻¹ * ν))) →
      (∀ a b₁ b₂, b₁ ≠ b₂ → ∑ ω : Ω, F ω a b₁ * F ω a b₂ ≤
        ((p : ℝ) ^ (n - d)) ^ 2 * ((p : ℝ) ^ ((d - 1) * n) * ν)) →
      ∑ ω : Ω, ∑ a : Fin d → ZMod p, (∑ b : Fin d → ZMod p, F ω a b) ^ 2 ≤
        2 * (p : ℝ) ^ (d * n + n + d) * ν := fun F hdiag_pt hoff_pt ↦ by
    rw [Finset.sum_comm]
    have hper : ∀ a : Fin d → ZMod p,
        ∑ ω : Ω, (∑ b : Fin d → ZMod p, F ω a b) ^ 2 ≤ 2 * (p : ℝ) ^ (d * n + n) * ν := fun a ↦ by
      have hexp : ∀ ω : Ω, (∑ b : Fin d → ZMod p, F ω a b) ^ 2 =
          (∑ b : Fin d → ZMod p, (F ω a b) ^ 2) +
            ∑ b₁ : Fin d → ZMod p, ∑ b₂ ∈ Finset.univ.erase b₁, F ω a b₁ * F ω a b₂ := fun ω ↦ by
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        have hsplit : ∀ b₁ : Fin d → ZMod p, ∑ b₂ : Fin d → ZMod p, F ω a b₁ * F ω a b₂ =
            (F ω a b₁) ^ 2 + ∑ b₂ ∈ Finset.univ.erase b₁, F ω a b₁ * F ω a b₂ := fun b₁ ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁), sq]
        simp_rw [hsplit, Finset.sum_add_distrib]
      simp_rw [hexp, Finset.sum_add_distrib]
      have hdiag_le : ∑ ω : Ω, ∑ b : Fin d → ZMod p, (F ω a b) ^ 2 ≤
          (p : ℝ) ^ (d * n + n) * ν := by
        rw [Finset.sum_comm]
        calc ∑ b : Fin d → ZMod p, ∑ ω : Ω, (F ω a b) ^ 2
            ≤ ∑ _b : Fin d → ZMod p, ((p : ℝ) ^ (n - d)) ^ 2 *
                ((p : ℝ) ^ (d * n) * (((p : ℝ) ^ (n - d))⁻¹ * ν)) :=
              Finset.sum_le_sum fun b _ ↦ hdiag_pt a b
          _ = ((p : ℝ) ^ (n - d) * (p : ℝ) ^ d) * (p : ℝ) ^ (d * n) * ν := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
              field_simp [hpnd_pos.ne']
          _ = (p : ℝ) ^ (d * n + n) * ν := by rw [hpow_nd_d, ← pow_add, add_comm n (d * n)]
      have hoff_le : ∑ ω : Ω, ∑ b₁ : Fin d → ZMod p, ∑ b₂ ∈ Finset.univ.erase b₁,
            F ω a b₁ * F ω a b₂ ≤ (p : ℝ) ^ (d * n + n) * ν := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ)
          (f := fun (ω : Ω) (b₂ : Fin d → ZMod p) ↦ F ω a _ * F ω a b₂)]
        by_cases hd0 : d = 0
        · subst hd0
          have hemp : ∀ b₁ : Fin 0 → ZMod p, (Finset.univ.erase b₁ : Finset _) = ∅ := fun b₁ ↦ by
            ext b₂; simp [Subsingleton.elim b₂ b₁]
          simp only [hemp, Finset.sum_empty, Finset.sum_const_zero]; positivity
        · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
          have hcard_er : ∀ b₁ : Fin d → ZMod p, (#(Finset.univ.erase b₁) : ℝ) ≤ (p : ℝ) ^ d := by
            intro b₁
            have hle : #(Finset.univ.erase b₁) ≤ Fintype.card (Fin d → ZMod p) :=
              Finset.card_erase_le.trans (by simp)
            have hcard : Fintype.card (Fin d → ZMod p) = p ^ d := by simp [ZMod.card]
            exact_mod_cast hcard ▸ hle
          calc ∑ b₁ : Fin d → ZMod p, ∑ b₂ ∈ Finset.univ.erase b₁, ∑ ω : Ω, F ω a b₁ * F ω a b₂
              ≤ ∑ b₁ : Fin d → ZMod p, ∑ _b₂ ∈ Finset.univ.erase b₁,
                  ((p : ℝ) ^ (n - d)) ^ 2 * ((p : ℝ) ^ ((d - 1) * n) * ν) :=
                Finset.sum_le_sum fun b₁ _ ↦ Finset.sum_le_sum fun b₂ hb₂ ↦
                  hoff_pt a b₁ b₂ (Finset.mem_erase.mp hb₂).1.symm
            _ ≤ ∑ _b₁ : Fin d → ZMod p, (p : ℝ) ^ d *
                  (((p : ℝ) ^ (n - d)) ^ 2 * ((p : ℝ) ^ ((d - 1) * n) * ν)) :=
                Finset.sum_le_sum fun b₁ _ ↦ by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (hcard_er b₁) (by positivity)
            _ = (p : ℝ) ^ (d * n + n) * ν := by
                have hexp : d + d + (n - d) + (n - d) + (d - 1) * n = d * n + n := by
                  have hmul : (d - 1) * n + n = d * n := by
                    calc (d - 1) * n + n = (d - 1 + 1) * n := by ring
                      _ = d * n := by rw [Nat.sub_add_cancel hd1]
                  omega
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
                rw [← hexp]; simp only [sq, pow_add]; ring
      linarith
    exact (Finset.sum_le_sum fun a _ ↦ hper a).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]; rw [pow_add]; ring)
  have hsum_sq_pair : ∀ (g : (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ),
      ∑ x₁ : Fin n → ZMod p, ∑ x₂ : Fin n → ZMod p, ∑ z : Fin n → ZMod p, g z x₁ * g z x₂ =
        ∑ z : Fin n → ZMod p, (∑ x : Fin n → ZMod p, g z x) ^ 2 := fun g ↦ by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (x₁ z : Fin n → ZMod p) ↦ g z x₁ * g z _)]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hR_sq : ∑ ω : Ω, ∑ u : Fin d → ZMod p, (R ω u) ^ 2 ≤
      2 * (p : ℝ) ^ (d * n + n + d) * ν := by
    refine hsq_bound wTilde hwT_sq_le fun u v₁ v₂ hne ↦ ?_
    have hfac : ∀ ω : Ω, wTilde ω u v₁ * wTilde ω u v₂ = ((p : ℝ) ^ (n - d)) ^ 2 *
        (W (ω.2.1 + evalLin ω.1 u) (ω.2.2 + evalLin ω.1 v₁) *
          W (ω.2.1 + evalLin ω.1 u) (ω.2.2 + evalLin ω.1 v₂)) := fun ω ↦ by dsimp [wTilde]; ring
    simp_rw [hfac, ← Finset.mul_sum]
    rw [sum_affine_triple_row u v₁ v₂ hne (fun x y₁ y₂ ↦ W x y₁ * W x y₂)]
    have htri : ∑ x : Fin n → ZMod p, ∑ y₁ : Fin n → ZMod p, ∑ y₂ : Fin n → ZMod p,
        W x y₁ * W x y₂ = ∑ x : Fin n → ZMod p, (∑ y : Fin n → ZMod p, W x y) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [htri]; gcongr
  have hC_sq : ∑ ω : Ω, ∑ v : Fin d → ZMod p, (C ω v) ^ 2 ≤
      2 * (p : ℝ) ^ (d * n + n + d) * ν := by
    refine hsq_bound (fun ω v u ↦ wTilde ω u v) (fun v u ↦ hwT_sq_le u v) fun v u₁ u₂ hne ↦ ?_
    have hfac : ∀ ω : Ω, wTilde ω u₁ v * wTilde ω u₂ v = ((p : ℝ) ^ (n - d)) ^ 2 *
        (W (ω.2.1 + evalLin ω.1 u₁) (ω.2.2 + evalLin ω.1 v) *
          W (ω.2.1 + evalLin ω.1 u₂) (ω.2.2 + evalLin ω.1 v)) := fun ω ↦ by dsimp [wTilde]; ring
    simp_rw [hfac, ← Finset.mul_sum]
    rw [sum_affine_triple_col u₁ u₂ v hne (fun x₁ x₂ y ↦ W x₁ y * W x₂ y),
      hsum_sq_pair (fun y x ↦ W x y)]; gcongr
  have hD_sq : ∑ ω : Ω, ∑ s : Fin d → ZMod p, (D ω s) ^ 2 ≤
      2 * (p : ℝ) ^ (d * n + n + d) * ν := by
    refine hsq_bound (fun ω s u ↦ wTilde ω u (s - u)) (fun s u ↦ hwT_sq_le u (s - u))
      fun s u₁ u₂ hne ↦ ?_
    have hsub_eq : ∀ (ω : Ω) (u : Fin d → ZMod p),
        ω.2.2 + evalLin ω.1 (s - u) =
          (ω.2.1 + ω.2.2 + evalLin ω.1 s) - (ω.2.1 + evalLin ω.1 u) := fun ω u ↦ by
      rw [evalLin_sub]; abel
    have hfac : ∀ ω : Ω, wTilde ω u₁ (s - u₁) * wTilde ω u₂ (s - u₂) = ((p : ℝ) ^ (n - d)) ^ 2 *
        (W (ω.2.1 + evalLin ω.1 u₁) ((ω.2.1 + ω.2.2 + evalLin ω.1 s) - (ω.2.1 + evalLin ω.1 u₁)) *
         W (ω.2.1 + evalLin ω.1 u₂) ((ω.2.1 + ω.2.2 + evalLin ω.1 s) - (ω.2.1 + evalLin ω.1 u₂))) :=
      fun ω ↦ by dsimp [wTilde]; rw [hsub_eq ω u₁, hsub_eq ω u₂]; ring
    simp_rw [hfac, ← Finset.mul_sum]
    rw [sum_affine_triple_diag s u₁ u₂ hne (fun x₁ x₂ z ↦ W x₁ (z - x₁) * W x₂ (z - x₂)),
      hsum_sq_pair (fun z x ↦ W x (z - x))]; gcongr
  have htrunc_pt : ∀ ω : Ω,
      (∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p, wTilde ω u v) -
        (∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p, wCap ω u v) ≤
      (1 / 12 : ℝ) * ((∑ u : Fin d → ZMod p, (R ω u) ^ 2) +
        (∑ v : Fin d → ZMod p, (C ω v) ^ 2) + (∑ s : Fin d → ZMod p, (D ω s) ^ 2)) := fun ω ↦ by
    have hdiff : ∀ u v : Fin d → ZMod p, wTilde ω u v - wCap ω u v ≤
        (if 12 < R ω u then wTilde ω u v else 0) + (if 12 < C ω v then wTilde ω u v else 0) +
        (if 12 < D ω (u + v) then wTilde ω u v else 0) := fun u v ↦ by
      have hnn := hwT_nn ω u v; dsimp [wCap]
      by_cases h1 : R ω u ≤ 12 <;> by_cases h2 : C ω v ≤ 12 <;> by_cases h3 : D ω (u + v) ≤ 12 <;>
        simp [h1, h2, h3, not_lt.mpr, not_le.mp] <;> linarith
    have hle := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hdiff u v
    rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
    simp_rw [Finset.sum_add_distrib] at hle
    have h1 : ∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p,
        (if 12 < R ω u then wTilde ω u v else 0) =
        ∑ u : Fin d → ZMod p, if 12 < R ω u then R ω u else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by by_cases hu : 12 < R ω u <;> simp [hu, R]
    have h2 : ∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p,
        (if 12 < C ω v then wTilde ω u v else 0) =
        ∑ v : Fin d → ZMod p, if 12 < C ω v then C ω v else 0 :=
      Finset.sum_comm.trans <| Finset.sum_congr rfl fun v _ ↦ by
        by_cases hv : 12 < C ω v <;> simp [hv, C]
    have h3 : ∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p,
        (if 12 < D ω (u + v) then wTilde ω u v else 0) =
        ∑ s : Fin d → ZMod p, if 12 < D ω s then D ω s else 0 :=
      (Finset.sum_congr rfl fun u _ ↦ Fintype.sum_equiv (Equiv.addLeft u)
        (fun v ↦ if 12 < D ω (u + v) then wTilde ω u v else 0)
        (fun s ↦ if 12 < D ω s then wTilde ω u (s - u) else 0) fun v ↦ by simp).trans <|
      Finset.sum_comm.trans <| Finset.sum_congr rfl fun s _ ↦ by
        by_cases hs : 12 < D ω s <;> simp [hs, D]
    have hcap_sum : ∀ (g : (Fin d → ZMod p) → ℝ),
        ∑ a : Fin d → ZMod p, (if 12 < g a then g a else 0) ≤
          (1 / 12 : ℝ) * ∑ a : Fin d → ZMod p, (g a) ^ 2 := fun g ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ by split_ifs with h <;> [nlinarith; positivity]
    rw [h1, h2, h3] at hle; linarith [hcap_sum (R ω), hcap_sum (C ω), hcap_sum (D ω)]
  have hsum_wCap : (1 / 2 : ℝ) * (p : ℝ) ^ (d * n + n + d) * ν ≤
      ∑ ω : Ω, ∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p, wCap ω u v := by
    have hsum_tr := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) fun ω _ ↦ htrunc_pt ω
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_tr
    simp_rw [Finset.sum_add_distrib] at hsum_tr; linarith [hsum_wT, hR_sq, hC_sq, hD_sq]
  have hsum_T : ∑ ω : Ω, (Tω ω : ℝ) = (p : ℝ) ^ (d * n + 2 * d) * (t : ℝ) := by
    have hT_eq : ∀ ω : Ω, (Tω ω : ℝ) = ∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p,
        if ω.2.1 + evalLin ω.1 u ∈ X ∧ ω.2.2 + evalLin ω.1 v ∈ Y ∧
            (ω.2.1 + evalLin ω.1 u) + (ω.2.2 + evalLin ω.1 v) ∈ Z
        then (1 : ℝ) else 0 := fun ω ↦ by
      rw [card_add_triples_eq]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      have heq : ω.2.1 + ω.2.2 + evalLin ω.1 (u + v) =
          (ω.2.1 + evalLin ω.1 u) + (ω.2.2 + evalLin ω.1 v) := by rw [evalLin_add]; abel
      simp only [Xω, Yω, Zω, Finset.mem_filter, Finset.mem_univ, true_and, heq]
    simp_rw [hT_eq]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (ω : Ω) (v : Fin d → ZMod p) ↦
        if ω.2.1 + evalLin ω.1 _ ∈ X ∧ ω.2.2 + evalLin ω.1 v ∈ Y ∧
            (ω.2.1 + evalLin ω.1 _) + (ω.2.2 + evalLin ω.1 v) ∈ Z then (1 : ℝ) else 0)]
    have hpt : ∀ u v : Fin d → ZMod p, ∑ ω : Ω,
        (if ω.2.1 + evalLin ω.1 u ∈ X ∧ ω.2.2 + evalLin ω.1 v ∈ Y ∧
            (ω.2.1 + evalLin ω.1 u) + (ω.2.2 + evalLin ω.1 v) ∈ Z
          then (1 : ℝ) else 0) = (p : ℝ) ^ (d * n) * (t : ℝ) := fun u v ↦ by
      rw [sum_affine_pair u v (fun x y ↦ if x ∈ X ∧ y ∈ Y ∧ x + y ∈ Z then (1 : ℝ) else 0),
        ← card_add_triples_eq X Y Z]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    rw [show d * n + 2 * d = d + (d + d * n) by omega, pow_add, pow_add]; ring
  let score : Ω → ℝ :=
    fun ω ↦ (∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p, wCap ω u v) - lamC * (Tω ω : ℝ)
  let target : ℝ := (1 / 2 : ℝ) * ((p : ℝ) ^ d / (p : ℝ) ^ n) * ν -
    lamC * ((p : ℝ) ^ (2 * d) / (p : ℝ) ^ (2 * n)) * (t : ℝ)
  have hsum_score : (Fintype.card Ω : ℝ) * target ≤ ∑ ω : Ω, score ω := by
    have hcardΩ : (Fintype.card Ω : ℝ) = (p : ℝ) ^ (d * n + 2 * n) := by
      simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        Nat.cast_mul, Nat.cast_pow]
      rw [show d * n + 2 * n = d * n + n + n by omega, pow_add, pow_add, mul_comm d n, pow_mul]
      ring
    rw [show ∑ ω : Ω, score ω =
        (∑ ω : Ω, ∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p, wCap ω u v) -
          lamC * ∑ ω : Ω, (Tω ω : ℝ) by
      simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum], hsum_T, hcardΩ]
    rw [mul_sub, show (p : ℝ) ^ (d * n + 2 * n) * ((1 / 2 : ℝ) * ((p : ℝ) ^ d / (p : ℝ) ^ n) * ν) =
        (1 / 2 : ℝ) * (p : ℝ) ^ (d * n + n + d) * ν by
      rw [show d * n + 2 * n = d * n + n + n by omega, pow_add, pow_add, pow_add]
      field_simp [(pow_pos hp_pos n).ne']; ring,
      show (p : ℝ) ^ (d * n + 2 * n) * (lamC * ((p : ℝ) ^ (2 * d) / (p : ℝ) ^ (2 * n)) * (t : ℝ)) =
        lamC * ((p : ℝ) ^ (d * n + 2 * d) * (t : ℝ)) by
      rw [pow_add, pow_add]; field_simp [(pow_pos hp_pos (2 * n)).ne']]
    linarith [hsum_wCap]
  obtain ⟨ω, hω⟩ : ∃ ω : Ω, target ≤ score ω := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun (ω : Ω) _ ↦ hall ω
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt; linarith
  have hwCap_le : ∀ u v, wCap ω u v ≤ wTilde ω u v := fun u v ↦ by
    dsimp [wCap]; split_ifs <;> [exact le_rfl; exact hwT_nn _ _ _]
  refine ⟨Xω ω, Yω ω, Zω ω, wCap ω, ?_,
    fun u v ↦ by dsimp [wCap]; split_ifs <;> [exact hwT_nn _ _ _; exact le_rfl],
    fun u ↦ if hu : R ω u ≤ 12 then (Finset.sum_le_sum fun v _ ↦ hwCap_le u v).trans hu else by
      rw [Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun h ↦ (hu h.1).elim]; norm_num,
    fun v ↦ if hv : C ω v ≤ 12 then (Finset.sum_le_sum fun u _ ↦ hwCap_le u v).trans hv else by
      rw [Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun h ↦ (hv h.2.1).elim]; norm_num,
    fun s ↦ if hs : D ω s ≤ 12 then (Finset.sum_le_sum fun u _ ↦ hwCap_le u (s - u)).trans hs
      else by
        rw [Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun h ↦ (hs (by simpa using h.2.2)).elim]
        norm_num, hω⟩
  intro u v hne
  have hW_ne : W (ω.2.1 + evalLin ω.1 u) (ω.2.2 + evalLin ω.1 v) ≠ 0 := fun h0 ↦ hne <| by
    dsimp [wCap, wTilde]; split_ifs <;> simp [h0]
  rcases hW_supp _ _ hW_ne with ⟨hx, hy, hz⟩
  have heq : ω.2.1 + ω.2.2 + evalLin ω.1 (u + v) =
      (ω.2.1 + evalLin ω.1 u) + (ω.2.2 + evalLin ω.1 v) := by rw [evalLin_add]; abel
  simp only [Xω, Yω, Zω, Finset.mem_filter, Finset.mem_univ, true_and, heq]; exact ⟨hx, hy, hz⟩

/-! ### 3. Maximal Matching and Degree-Capped Independent Set Extraction -/

private def IsTripleMatching {G : Type*} (M : Finset (G × G × G)) : Prop :=
  (∀ q₁ ∈ M, ∀ q₂ ∈ M, q₁.1 = q₂.1 → q₁ = q₂) ∧
  (∀ q₁ ∈ M, ∀ q₂ ∈ M, q₁.2.1 = q₂.2.1 → q₁ = q₂) ∧
  (∀ q₁ ∈ M, ∀ q₂ ∈ M, q₁.2.2 = q₂.2.2 → q₁ = q₂)

private lemma exists_maximal_matching {G : Type*} (T : Finset (G × G × G)) :
    ∃ M ⊆ T, IsTripleMatching M ∧
      ∀ q ∈ T, (∃ q' ∈ M, q'.1 = q.1) ∨ (∃ q' ∈ M, q'.2.1 = q.2.1) ∨
        (∃ q' ∈ M, q'.2.2 = q.2.2) := by
  classical
  let ℳ := T.powerset.filter IsTripleMatching
  have hne : ℳ.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim,
       fun _ h ↦ (Finset.notMem_empty _ h).elim⟩⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image ℳ Finset.card hne
  rcases Finset.mem_filter.mp hM_mem with ⟨hM_pow, hM_match⟩
  have hM_sub : M ⊆ T := Finset.mem_powerset.mp hM_pow
  refine ⟨M, hM_sub, hM_match, fun q hq ↦ ?_⟩
  by_contra hnone; push Not at hnone; rcases hnone with ⟨h1, h2, h3⟩
  have hq_not : q ∉ M := fun hqM ↦ h1 q hqM rfl
  have hstep : ∀ {f : (G × G × G) → G},
      (∀ a ∈ M, ∀ b ∈ M, f a = f b → a = b) → (∀ a ∈ M, f a ≠ f q) →
      ∀ a ∈ insert q M, ∀ b ∈ insert q M, f a = f b → a = b := fun hM_f hq_f a ha b hb hab ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · rfl
    · exact (hq_f b hb' hab.symm).elim
    · exact (hq_f a ha' hab).elim
    · exact hM_f a ha' b hb' hab
  have hle := hM_max (insert q M) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hq hM_sub),
      ⟨hstep hM_match.1 h1, hstep hM_match.2.1 h2, hstep hM_match.2.2 h3⟩⟩)
  have hcard : #(insert q M) = #M + 1 := Finset.card_insert_of_notMem hq_not
  omega

private lemma weight_le_of_maximal_matching {G : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] {X Y Z : Finset G} {M : Finset (G × G × G)}
    (hmax : ∀ q ∈ (X ×ˢ Y ×ˢ Z).filter (fun q ↦ q.1 + q.2.1 = q.2.2),
      (∃ q' ∈ M, q'.1 = q.1) ∨ (∃ q' ∈ M, q'.2.1 = q.2.1) ∨ (∃ q' ∈ M, q'.2.2 = q.2.2))
    {w : G → G → ℝ} (hw_supp : ∀ u v, w u v ≠ 0 → u ∈ X ∧ v ∈ Y ∧ u + v ∈ Z)
    (hw_nn : ∀ u v, 0 ≤ w u v) (hrow : ∀ u, ∑ v : G, w u v ≤ 12)
    (hcol : ∀ v, ∑ u : G, w u v ≤ 12) (hdiag : ∀ s, ∑ u : G, w u (s - u) ≤ 12) :
    ∑ u : G, ∑ v : G, w u v ≤ 36 * (#M : ℝ) := by
  let M₁ := M.image (·.1); let M₂ := M.image (·.2.1); let M₃ := M.image (·.2.2)
  have hpt : ∀ u v : G, w u v ≤ (if u ∈ M₁ then w u v else 0) +
      (if v ∈ M₂ then w u v else 0) + (if u + v ∈ M₃ then w u v else 0) := fun u v ↦ by
    by_cases hw0 : w u v = 0
    · simp [hw0]
    · rcases hw_supp u v hw0 with ⟨hu, hv, huv⟩
      have hmem : (u, v, u + v) ∈ (X ×ˢ Y ×ˢ Z).filter (fun q ↦ q.1 + q.2.1 = q.2.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, huv⟩⟩, rfl⟩
      have hnn := hw_nn u v
      rcases hmax _ hmem with ⟨q', hq', h1⟩ | ⟨q', hq', h2⟩ | ⟨q', hq', h3⟩
      · have h : u ∈ M₁ := Finset.mem_image.mpr ⟨q', hq', h1⟩
        simp only [h, ↓reduceIte]; split_ifs <;> linarith
      · have h : v ∈ M₂ := Finset.mem_image.mpr ⟨q', hq', h2⟩
        simp only [h, ↓reduceIte]; split_ifs <;> linarith
      · have h : u + v ∈ M₃ := Finset.mem_image.mpr ⟨q', hq', h3⟩
        simp only [h, ↓reduceIte]; split_ifs <;> linarith
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hpt u v
  simp_rw [Finset.sum_add_distrib] at hsum
  have hslice : ∀ (A : Finset G) (f : G → G → ℝ), (∀ a, ∑ b : G, f a b ≤ 12) →
      ∑ a : G, ∑ b : G, (if a ∈ A then f a b else 0) ≤ 12 * (#A : ℝ) := fun A f hf ↦ by
    have hpull : ∀ a : G, (∑ b : G, if a ∈ A then f a b else 0) =
        if a ∈ A then ∑ b : G, f a b else 0 := fun a ↦ by by_cases ha : a ∈ A <;> simp [ha]
    have hfilt : Finset.univ.filter (fun a : G ↦ a ∈ A) = A := by ext; simp
    simp_rw [hpull, ← Finset.sum_filter, hfilt]
    exact (Finset.sum_le_sum fun a _ ↦ hf a).trans (by simp [mul_comm])
  have h1 := hslice M₁ w hrow
  have h2 : ∑ u : G, ∑ v : G, (if v ∈ M₂ then w u v else 0) ≤ 12 * (#M₂ : ℝ) := by
    rw [Finset.sum_comm]; exact hslice M₂ (fun v u ↦ w u v) hcol
  have h3 : ∑ u : G, ∑ v : G, (if u + v ∈ M₃ then w u v else 0) ≤ 12 * (#M₃ : ℝ) := by
    have hch : ∑ u : G, ∑ v : G, (if u + v ∈ M₃ then w u v else 0) =
        ∑ s : G, ∑ u : G, (if s ∈ M₃ then w u (s - u) else 0) :=
      (Finset.sum_congr rfl fun u _ ↦
        Fintype.sum_equiv (Equiv.addLeft u) _ _ fun v ↦ by simp).trans Finset.sum_comm
    rw [hch]; exact hslice M₃ (fun s u ↦ w u (s - u)) hdiag
  have hc1 : (#M₁ : ℝ) ≤ (#M : ℝ) := by exact_mod_cast Finset.card_image_le
  have hc2 : (#M₂ : ℝ) ≤ (#M : ℝ) := by exact_mod_cast Finset.card_image_le
  have hc3 : (#M₃ : ℝ) ≤ (#M : ℝ) := by exact_mod_cast Finset.card_image_le
  linarith

private lemma exists_tricolored_sumFree_of_matching
    {p d : ℕ} {X Y Z : Finset (Fin d → ZMod p)}
    {M : Finset ((Fin d → ZMod p) × (Fin d → ZMod p) × (Fin d → ZMod p))}
    (hM_sub : M ⊆ (X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2)
    (hM_match : IsTripleMatching M) (hM_pos : 0 < #M) :
    let t : ℕ := #((X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2)
    ∃ (s : ℕ) (x y z : Fin s → Fin d → ZMod p),
      (∀ i j k : Fin s, x i + y j + z k = 0 ↔ i = j ∧ j = k) ∧
      (#M : ℝ) / (2 + 8 * (t : ℝ) / (#M : ℝ)) ≤ (s : ℝ) := by
  classical
  intro t
  let m : ℕ := #M
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hM_pos
  let T := (X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2
  let eM : Fin m ≃ {q // q ∈ M} := M.equivFin.symm
  let u : Fin m → Fin d → ZMod p := fun i ↦ (eM i).val.1
  let v : Fin m → Fin d → ZMod p := fun i ↦ (eM i).val.2.1
  let w : Fin m → Fin d → ZMod p := fun i ↦ (eM i).val.2.2
  have hu_inj : Function.Injective u := fun i j hij ↦
    eM.injective (Subtype.ext (hM_match.1 _ (eM i).property _ (eM j).property hij))
  have hv_inj : Function.Injective v := fun i j hij ↦
    eM.injective (Subtype.ext (hM_match.2.1 _ (eM i).property _ (eM j).property hij))
  have hw_inj : Function.Injective w := fun i j hij ↦
    eM.injective (Subtype.ext (hM_match.2.2 _ (eM i).property _ (eM j).property hij))
  have hmemT : ∀ i : Fin m, (u i, v i, w i) ∈ T := fun i ↦ hM_sub (eM i).property
  have hdiag : ∀ i : Fin m, u i + v i = w i := fun i ↦ (Finset.mem_filter.mp (hmemT i)).2
  let dir : Fin m → Fin m → Prop := fun i j ↦ i ≠ j ∧ ∃ k : Fin m, u k + v i = w j
  let adj : Fin m → Fin m → Prop := fun i j ↦ dir i j ∨ dir j i
  let deg : Fin m → ℕ := fun i ↦ #(Finset.univ.filter fun j : Fin m ↦ adj i j)
  let A := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter fun ij ↦ dir ij.1 ij.2
  have hA_le : #A ≤ t :=
    Finset.card_le_card_of_injOn (fun ij ↦ (w ij.2 - v ij.1, v ij.1, w ij.2))
      (fun ij hij ↦ by
        rcases (Finset.mem_filter.mp hij).2 with ⟨_, k, hk⟩
        have hwk : w ij.2 - v ij.1 = u k := by rw [← hk]; abel
        have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp (hmemT k)).1).1
        have h2 := (Finset.mem_product.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (hmemT ij.1)).1).2).1
        have h3 := (Finset.mem_product.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp (hmemT ij.2)).1).2).2
        dsimp only; rw [hwk]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩,
          hk⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (hv_inj (congrArg (fun q ↦ q.2.1) heq))
        (hw_inj (congrArg (fun q ↦ q.2.2) heq)))
  have hsum_deg : ∑ i : Fin m, deg i ≤ 2 * t := by
    rw [show ∑ i : Fin m, deg i = #((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
      fun ij ↦ adj ij.1 ij.2) by simp only [deg, Finset.card_filter, Finset.sum_product]]
    let B := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter fun ij ↦ dir ij.2 ij.1
    have hsub_u : (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
        (fun ij ↦ adj ij.1 ij.2) ⊆ A ∪ B := fun ij hij ↦
      (Finset.mem_filter.mp hij).2.elim
        (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
        (fun h2 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    have hB_eq : #B = #A := Finset.card_bij (fun ij _ ↦ (ij.2, ij.1))
      (fun ij hij ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      (fun ij hij ↦ ⟨(ij.2, ij.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩, rfl⟩)
    have h1 := (Finset.card_le_card hsub_u).trans (Finset.card_union_le A B); omega
  let cap : ℝ := 4 * (t : ℝ) / (m : ℝ)
  let U : Finset (Fin m) := Finset.univ.filter fun i ↦ (deg i : ℝ) ≤ cap
  have hU_card : (m : ℝ) / 2 ≤ (#U : ℝ) := by
    let Uc : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬ ((deg i : ℝ) ≤ cap)
    have hpart : #U + #Uc = m := by
      have hdisj : Disjoint U Uc := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : U ∪ Uc = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true, U, Uc]; exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    by_cases ht0 : t = 0
    · have hU_eq : U = Finset.univ := by
        ext i; have hle := Finset.single_le_sum (f := deg) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
        simp [U, cap, ht0, show deg i = 0 by omega]
      rw [hU_eq, Finset.card_univ, Fintype.card_fin]; linarith
    · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
      have hUc_mul : (#Uc : ℝ) * cap ≤ 2 * (t : ℝ) :=
        calc (#Uc : ℝ) * cap = ∑ _i ∈ Uc, cap := by simp
          _ ≤ ∑ i ∈ Uc, (deg i : ℝ) :=
              Finset.sum_le_sum fun i hi ↦ by linarith [(Finset.mem_filter.mp hi).2]
          _ ≤ ∑ i : Fin m, (deg i : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
          _ ≤ 2 * (t : ℝ) := by exact_mod_cast hsum_deg
      have hUc_le : (#Uc : ℝ) ≤ (m : ℝ) / 2 := by
        have h2 := mul_le_mul_of_nonneg_right hUc_mul hm_pos.le
        dsimp [cap] at h2; rw [mul_assoc, div_mul_cancel₀ _ hm_pos.ne'] at h2; nlinarith
      linarith [show (#U : ℝ) + (#Uc : ℝ) = (m : ℝ) by exact_mod_cast hpart]
  let 𝒮 := U.powerset.filter fun S ↦ ∀ i ∈ S, ∀ j ∈ S, ¬ adj i j
  have h𝒮_ne : 𝒮.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h ↦ (Finset.notMem_empty _ h).elim⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image 𝒮 Finset.card h𝒮_ne
  rcases Finset.mem_filter.mp hS_mem with ⟨hS_pow, hS_indep⟩
  have hS_sub : S ⊆ U := Finset.mem_powerset.mp hS_pow
  have hcov : U ⊆ S.biUnion fun i ↦ insert i (Finset.univ.filter fun j : Fin m ↦ adj i j) := by
    intro x hxU; by_cases hxS : x ∈ S
    · exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_insert_self _ _⟩
    · by_contra hnot
      have hno_adj : ∀ i ∈ S, ¬ adj i x := fun i hiS hadj ↦ hnot <| Finset.mem_biUnion.mpr
        ⟨i, hiS, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)⟩
      have hle := hS_max (insert x S) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxU hS_sub), fun a ha b hb ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne rfl
          · exact fun h ↦ hno_adj b hb' h.symm
          · exact hno_adj a ha'
          · exact hS_indep a ha' b hb'⟩)
      have hcard : #(insert x S) = #S + 1 := Finset.card_insert_of_notMem hxS; omega
  have hU_le_S : (#U : ℝ) ≤ (#S : ℝ) * (1 + cap) := by
    have hnat : #U ≤ ∑ i ∈ S, (1 + deg i) :=
      (Finset.card_le_card hcov).trans <| Finset.card_biUnion_le.trans <|
        Finset.sum_le_sum fun i _ ↦ by
          have := Finset.card_insert_le i (Finset.univ.filter fun j : Fin m ↦ adj i j)
          dsimp [deg]; omega
    exact (show (#U : ℝ) ≤ ∑ i ∈ S, (1 + (deg i : ℝ)) from by
      simpa [Nat.cast_sum] using Nat.cast_le (α := ℝ).mpr hnat).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ 1 + cap) fun i hi ↦ by
        linarith [(Finset.mem_filter.mp (hS_sub hi)).2]).trans_eq (by simp; ring)
  let eS : Fin #S ≃ {i // i ∈ S} := S.equivFin.symm
  refine ⟨#S, fun i ↦ u (eS i).val, fun j ↦ v (eS j).val, fun k ↦ -w (eS k).val, ?_, ?_⟩
  · intro i j k; refine ⟨fun hsum ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rw [hdiag, add_neg_cancel]⟩
    have heq : u (eS i).val + v (eS j).val = w (eS k).val := by
      rwa [← sub_eq_add_neg, sub_eq_zero] at hsum
    have hjk : j = k := by_contra fun hne_jk ↦ hS_indep _ (eS j).property _ (eS k).property
      (Or.inl ⟨fun h ↦ hne_jk (eS.injective (Subtype.ext h)), (eS i).val, heq⟩)
    subst hjk
    have hu_eq : u (eS i).val = u (eS j).val := by
      rw [show u (eS i).val = w (eS j).val - v (eS j).val by rw [← heq]; abel, ← hdiag]; abel
    exact ⟨eS.injective (Subtype.ext (hu_inj hu_eq)), rfl⟩
  · rw [div_le_iff₀ (add_pos_of_pos_of_nonneg two_pos
      (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))]
    have h2 : 2 * ((#S : ℝ) * (1 + cap)) = (#S : ℝ) * (2 + 8 * (t : ℝ) / (m : ℝ)) := by
      dsimp [cap]; ring
    linarith

/-! ### 4. Strong Induction and the Exact Fox–Lovász Bound -/

private noncomputable def flrC (p : ℕ) : ℝ :=
  (2 : ℝ) ^ (arithmeticRemovalExponent p - 1)

private noncomputable def flrK0 (p : ℕ) : ℝ :=
  1152 * (2 + 9216 * (p : ℝ) * flrC p)

private noncomputable def flrA (p : ℕ) : ℝ :=
  max 1
    (max (((flrK0 p) ^ (1 / capSetExponent p) / flrC p) ^ (1 / arithmeticRemovalExponent p))
      ((3 * (flrK0 p) ^ (1 / capSetExponent p)) ^ (1 / arithmeticRemovalExponent p))) + 1

private lemma one_lt_flrA (p : ℕ) : 1 < flrA p := by
  dsimp [flrA]
  linarith [le_max_left (1 : ℝ)
    (max (((flrK0 p) ^ (1 / capSetExponent p) / flrC p) ^ (1 / arithmeticRemovalExponent p))
      ((3 * (flrK0 p) ^ (1 / capSetExponent p)) ^ (1 / arithmeticRemovalExponent p)))]

private lemma flr_slice_rank_absurd {p d : ℕ} [Fact p.Prime] {ε δ K0 B : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hK0 : 0 < K0) (hB : 0 < B)
    (hε_pow : ε ^ arithmeticRemovalExponent p = (flrA p) ^ arithmeticRemovalExponent p * δ)
    {s : ℕ} (hs_gt : ε * (p : ℝ) ^ d / K0 < (s : ℝ))
    (hs_le : (s : ℝ) ≤ (p : ℝ) ^ ((1 - capSetExponent p) * (d : ℝ)))
    (hpd_ge : B * ε / δ ≤ (p : ℝ) ^ d)
    (hA_gt : K0 ^ (1 / capSetExponent p) / B < (flrA p) ^ arithmeticRemovalExponent p) :
    False := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hc_pos : 0 < capSetExponent p := capSetExponent_pos hp.two_le
  have hpow_split : (p : ℝ) ^ d = (p : ℝ) ^ (capSetExponent p * (d : ℝ)) *
      (p : ℝ) ^ ((1 - capSetExponent p) * (d : ℝ)) := by
    rw [← Real.rpow_natCast (p : ℝ) d, ← Real.rpow_add hp_pos]; congr 1; ring
  have hpcd_lt : (p : ℝ) ^ (capSetExponent p * (d : ℝ)) < K0 / ε := by
    rw [lt_div_iff₀ hε]
    have hmul := (div_lt_iff₀ hK0).mp (hs_gt.trans_le hs_le)
    rw [hpow_split] at hmul; nlinarith [Real.rpow_pos_of_pos hp_pos ((1 - capSetExponent p) * d)]
  have hpd_lt : (p : ℝ) ^ d < (K0 / ε) ^ (1 / capSetExponent p) := by
    have hpow_c := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hpcd_lt (one_div_pos.mpr hc_pos)
    rwa [← Real.rpow_mul hp_pos.le,
      show capSetExponent p * (d : ℝ) * (1 / capSetExponent p) = (d : ℝ) by
        field_simp [hc_pos.ne'], Real.rpow_natCast] at hpow_c
  have hcomb : B * ε / δ < K0 ^ (1 / capSetExponent p) / ε ^ (1 / capSetExponent p) := by
    rw [← Real.div_rpow hK0.le hε.le]; exact hpd_ge.trans_lt hpd_lt
  have hmul := (div_lt_div_iff₀ hδ (Real.rpow_pos_of_pos hε _)).mp hcomb
  have hlhs : ε * ε ^ (1 / capSetExponent p) = ε ^ arithmeticRemovalExponent p := by
    rw [arithmeticRemovalExponent_def, Real.rpow_add hε, Real.rpow_one]
  have h1 : (flrA p) ^ arithmeticRemovalExponent p * B * δ < K0 ^ (1 / capSetExponent p) * δ := by
    rw [mul_assoc, mul_comm B δ, ← mul_assoc, ← hε_pow, ← hlhs]; linarith
  linarith [lt_of_mul_lt_mul_right h1 hδ.le, (div_lt_iff₀ hB).mp hA_gt]

private lemma card_sdiff_filter_lt_le {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset G) (α : G → ℝ) (hα : ∀ g, 0 ≤ α g) :
    (#(A \ A.filter fun g ↦ α g < 1 / 4) : ℝ) ≤ 4 * ∑ g : G, α g := by
  have hle : (#(A \ A.filter fun g ↦ α g < 1 / 4) : ℝ) * (1 / 4 : ℝ) ≤ ∑ g : G, α g :=
    calc (#(A \ A.filter fun g ↦ α g < 1 / 4) : ℝ) * (1 / 4 : ℝ)
        = ∑ _g ∈ A \ A.filter (fun g ↦ α g < 1 / 4), (1 / 4 : ℝ) := by simp
      _ ≤ ∑ g ∈ A \ A.filter (fun g ↦ α g < 1 / 4), α g := Finset.sum_le_sum fun g hg ↦ by
          rcases Finset.mem_sdiff.mp hg with ⟨hgA, hgnot⟩
          linarith [show ¬ (α g < 1 / 4) from fun hlt ↦ hgnot (Finset.mem_filter.mpr ⟨hgA, hlt⟩)]
      _ ≤ ∑ g : G, α g :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ ↦ hα g
  linarith

private lemma flr_primal_absurd {p n d : ℕ} [Fact p.Prime] (hd_le_n : d ≤ n)
    {X Y Z : Finset (Fin n → ZMod p)} {t : ℕ}
    (ht : #((X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2) = t)
    {δ ε : ℝ} (hδ_def : δ = (t : ℝ) / (p : ℝ) ^ (2 * n)) (hδ_pos : 0 < δ) (hε_pos : 0 < ε)
    (hε_pow : ε ^ arithmeticRemovalExponent p = (flrA p) ^ arithmeticRemovalExponent p * δ)
    (hd_ge : flrC p * ε / δ ≤ (p : ℝ) ^ d) (hd_lt : (p : ℝ) ^ d < (p : ℝ) * (flrC p * ε / δ))
    (hA_gt_bound1 : (flrK0 p) ^ (1 / capSetExponent p) / flrC p <
      (flrA p) ^ arithmeticRemovalExponent p)
    {w : ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) → ℝ}
    (hw_supp : ∀ q, q ∉ (X ×ˢ Y ×ˢ Z).filter (fun q ↦ q.1 + q.2.1 = q.2.2) → w q = 0)
    (hw_bnd : ∀ q, 0 ≤ w q ∧ w q ≤ ((p : ℝ) ^ (n - d))⁻¹)
    (hw_row : ∀ x, ∑ q ∈ ((X ×ˢ Y ×ˢ Z).filter (fun q ↦ q.1 + q.2.1 = q.2.2)).filter
      (fun q ↦ q.1 = x), w q ≤ 1)
    (hw_col : ∀ y, ∑ q ∈ ((X ×ˢ Y ×ˢ Z).filter (fun q ↦ q.1 + q.2.1 = q.2.2)).filter
      (fun q ↦ q.2.1 = y), w q ≤ 1)
    (hw_diag : ∀ z, ∑ q ∈ ((X ×ˢ Y ×ˢ Z).filter (fun q ↦ q.1 + q.2.1 = q.2.2)).filter
      (fun q ↦ q.2.2 = z), w q ≤ 1)
    (hw_tot : ε / 8 * (p : ℝ) ^ n ≤
      ∑ q ∈ (X ×ˢ Y ×ˢ Z).filter (fun q ↦ q.1 + q.2.1 = q.2.2), w q) : False := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hC_pos : 0 < flrC p := Real.rpow_pos_of_pos two_pos _
  have hK0_pos : 0 < flrK0 p := by dsimp [flrK0]; positivity
  let T := (X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2
  let W : (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ := fun x y ↦ w (x, y, x + y)
  have hW_supp : ∀ x y, W x y ≠ 0 → x ∈ X ∧ y ∈ Y ∧ x + y ∈ Z := fun x y hne ↦ by
    have hmem : (x, y, x + y) ∈ T := by by_contra hnot; exact hne (hw_supp _ hnot)
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hmem).1 with ⟨hx, hyz⟩
    exact ⟨hx, (Finset.mem_product.mp hyz).1, (Finset.mem_product.mp hyz).2⟩
  have hsum_embed : ∀ {α : Type} [Fintype α] [DecidableEq α]
      (f : α → (Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p))
      (P : ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) → Prop) [DecidablePred P],
      Function.Injective f → (∀ a, f a ∈ T → P (f a)) → (∀ q ∈ T.filter P, ∃ a, f a = q) →
      ∑ a : α, w (f a) = ∑ q ∈ T.filter P, w q := by
    intro α _ _ f P _ hinj hP hsurj
    rw [← Finset.sum_filter_of_ne (p := fun a ↦ f a ∈ T)
      fun a _ hne ↦ by by_contra hnot; exact hne (hw_supp _ hnot)]
    refine Finset.sum_bij (fun a _ ↦ f a)
      (fun a ha ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ha).2, hP a (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h ↦ hinj h) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    rcases hsurj q hq with ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm ▸ (Finset.mem_filter.mp hq).1⟩, ha⟩
  have hW_row : ∀ x, ∑ y : Fin n → ZMod p, W x y ≤ 1 := fun x ↦ by
    refine le_trans (le_of_eq ?_) (hw_row x)
    refine hsum_embed (fun y : Fin n → ZMod p ↦ (x, y, x + y)) (fun q ↦ q.1 = x)
      (fun _ _ h ↦ congrArg (·.2.1) h) (fun _ _ ↦ rfl) fun ⟨qx, qy, qz⟩ hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨hqT, hq1⟩; have hs := (Finset.mem_filter.mp hqT).2
    dsimp at hq1 hs; exact ⟨qy, Prod.ext hq1.symm (Prod.ext rfl (by rw [← hq1, hs]))⟩
  have hW_col : ∀ y, ∑ x : Fin n → ZMod p, W x y ≤ 1 := fun y ↦ by
    refine le_trans (le_of_eq ?_) (hw_col y)
    refine hsum_embed (fun x : Fin n → ZMod p ↦ (x, y, x + y)) (fun q ↦ q.2.1 = y)
      (fun _ _ h ↦ congrArg (·.1) h) (fun _ _ ↦ rfl) fun ⟨qx, qy, qz⟩ hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨hqT, hq2⟩; have hs := (Finset.mem_filter.mp hqT).2
    dsimp at hq2 hs; exact ⟨qx, Prod.ext rfl (Prod.ext hq2.symm (by rw [← hq2, hs]))⟩
  have hW_diag : ∀ z, ∑ x : Fin n → ZMod p, W x (z - x) ≤ 1 := fun z ↦ by
    refine le_trans (le_of_eq ?_) (hw_diag z)
    rw [show ∑ x : Fin n → ZMod p, W x (z - x) = ∑ x : Fin n → ZMod p, w (x, z - x, z) from
      Finset.sum_congr rfl fun x _ ↦ by dsimp [W]; congr 1; ext <;> simp]
    refine hsum_embed (fun x : Fin n → ZMod p ↦ (x, z - x, z)) (fun q ↦ q.2.2 = z)
      (fun _ _ h ↦ congrArg (·.1) h) (fun _ _ ↦ rfl) fun ⟨qx, qy, qz⟩ hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨hqT, hq3⟩; have hs := (Finset.mem_filter.mp hqT).2
    dsimp at hq3 hs; exact ⟨qx, Prod.ext rfl (Prod.ext (by rw [← hq3, ← hs]; abel_nf) hq3.symm)⟩
  have hW_tot : ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p, W x y = ∑ q ∈ T, w q := by
    rw [← Finset.sum_product', ← Finset.filter_true T]
    refine hsum_embed (fun xy : (Fin n → ZMod p) × (Fin n → ZMod p) ↦
        (xy.1, xy.2, xy.1 + xy.2)) (fun _ ↦ True)
      (fun _ _ h ↦ Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h)) (fun _ _ ↦ trivial)
      fun ⟨qx, qy, qz⟩ hq ↦ ?_
    have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    dsimp at hs; exact ⟨(qx, qy), Prod.ext rfl (Prod.ext rfl hs)⟩
  let lamC : ℝ := 1 / (32 * (p : ℝ) * flrC p)
  have hlamC_pos : 0 < lamC := by positivity
  obtain ⟨X', Y', Z', w', hw'_supp, hw'_nn, hw'_row, hw'_col, hw'_diag, hscore⟩ :=
    exists_subspace_weighted_triples hd_le_n X Y Z W hW_supp
      (fun x y ↦ (hw_bnd (x, y, x + y)).1) (fun x y ↦ (hw_bnd (x, y, x + y)).2)
      hW_row hW_col hW_diag lamC
  let T' := (X' ×ˢ Y' ×ˢ Z').filter fun q ↦ q.1 + q.2.1 = q.2.2
  let W1 : ℝ := ∑ u : Fin d → ZMod p, ∑ v : Fin d → ZMod p, w' u v
  have hscore_lb : ε / 32 * (p : ℝ) ^ d < W1 - lamC * (#T' : ℝ) := by
    have h1 : ε / 16 * (p : ℝ) ^ d ≤ (1 / 2 : ℝ) * ((p : ℝ) ^ d / (p : ℝ) ^ n) *
        (∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p, W x y) := by
      rw [hW_tot]
      exact (show ε / 16 * (p : ℝ) ^ d =
          (1 / 2 : ℝ) * ((p : ℝ) ^ d / (p : ℝ) ^ n) * (ε / 8 * (p : ℝ) ^ n) by
        field_simp [(pow_pos hp_pos n).ne']; ring).trans_le (by gcongr)
    have h2 : lamC * ((p : ℝ) ^ (2 * d) / (p : ℝ) ^ (2 * n)) * (t : ℝ) <
        ε / 32 * (p : ℝ) ^ d := by
      have hδpd : δ * (p : ℝ) ^ d < (p : ℝ) * flrC p * ε := by
        have h := mul_lt_mul_of_pos_left hd_lt hδ_pos
        rw [show δ * ((p : ℝ) * (flrC p * ε / δ)) = (p : ℝ) * flrC p * ε by
          field_simp [hδ_pos.ne']] at h; exact h
      calc lamC * ((p : ℝ) ^ (2 * d) / (p : ℝ) ^ (2 * n)) * (t : ℝ)
          = lamC * (δ * (p : ℝ) ^ d * (p : ℝ) ^ d) := by
              rw [hδ_def, show 2 * d = d + d by omega, pow_add]; ring
        _ < lamC * ((p : ℝ) * flrC p * ε * (p : ℝ) ^ d) := by gcongr
        _ = ε / 32 * (p : ℝ) ^ d := by dsimp [lamC]; field_simp [hp_pos.ne', hC_pos.ne']
    rw [ht] at hscore; linarith
  have hW1_gt : ε / 32 * (p : ℝ) ^ d < W1 := by
    linarith [mul_nonneg hlamC_pos.le (Nat.cast_nonneg (α := ℝ) #T')]
  have hT'_lt : (#T' : ℝ) < 32 * (p : ℝ) * flrC p * W1 := by
    have h1 : lamC * (#T' : ℝ) < W1 := by
      linarith [mul_pos (show 0 < ε / 32 by linarith) (pow_pos hp_pos d)]
    have h2 := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 32 * (p : ℝ) * flrC p by positivity)
    rw [show 32 * (p : ℝ) * flrC p * (lamC * (#T' : ℝ)) = (#T' : ℝ) by
      dsimp [lamC]; field_simp [hp_pos.ne', hC_pos.ne']] at h2; exact h2
  obtain ⟨M', hM'_sub, hM'_match, hM'_max⟩ := exists_maximal_matching T'
  have hW1_le : W1 ≤ 36 * (#M' : ℝ) :=
    weight_le_of_maximal_matching hM'_max hw'_supp hw'_nn hw'_row hw'_col hw'_diag
  have hM'_gt : ε * (p : ℝ) ^ d / 1152 < (#M' : ℝ) := by linarith
  have hM'_pos_R : (0 : ℝ) < (#M' : ℝ) :=
    lt_trans (div_pos (mul_pos hε_pos (pow_pos hp_pos d)) (by norm_num)) hM'_gt
  have hT'_lt_M' : (#T' : ℝ) < 1152 * (p : ℝ) * flrC p * (#M' : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hW1_le (show (0 : ℝ) ≤ 32 * (p : ℝ) * flrC p by positivity)]
  obtain ⟨s, x, y, z, htsf, hs_ge⟩ :=
    exists_tricolored_sumFree_of_matching hM'_sub hM'_match (by exact_mod_cast hM'_pos_R)
  have hden_pos : 0 < 2 + 8 * (#T' : ℝ) / (#M' : ℝ) := add_pos_of_pos_of_nonneg two_pos
    (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hden_lt : 2 + 8 * (#T' : ℝ) / (#M' : ℝ) < 2 + 9216 * (p : ℝ) * flrC p := by
    rw [mul_div_assoc]; linarith [(div_lt_iff₀ hM'_pos_R).mpr hT'_lt_M']
  have hs_gt : ε * (p : ℝ) ^ d / flrK0 p < (s : ℝ) := by
    refine lt_of_lt_of_le ?_ hs_ge; rw [div_lt_div_iff₀ hK0_pos hden_pos]
    have h2 := mul_lt_mul_of_pos_left (mul_lt_mul'' hM'_gt hden_lt (by positivity) hden_pos.le)
      (show (0 : ℝ) < 1152 by norm_num)
    dsimp [flrK0]; linarith
  exact flr_slice_rank_absurd hε_pos hδ_pos hK0_pos hC_pos hε_pow hs_gt
    (card_tricolored_sumFree_le hp htsf) hd_ge hA_gt_bound1

private lemma flr_dual_step {p n d : ℕ} [Fact p.Prime] (hd_le_n : d ≤ n)
    {X Y Z : Finset (Fin n → ZMod p)} {t : ℕ} (ht_pos : (0 : ℝ) < (t : ℝ))
    {δ ε : ℝ} (hδ_def : δ = (t : ℝ) / (p : ℝ) ^ (2 * n)) (hδ_pos : 0 < δ) (hε_pos : 0 < ε)
    (hd_ge : flrC p * ε / δ ≤ (p : ℝ) ^ d)
    {α₁ α₂ α₃ : (Fin n → ZMod p) → ℝ}
    {lam : ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) → ℝ}
    (hα1 : ∀ x, 0 ≤ α₁ x) (hα2 : ∀ y, 0 ≤ α₂ y) (hα3 : ∀ z, 0 ≤ α₃ z) (hlam : ∀ q, 0 ≤ lam q)
    (hcov : ∀ q ∈ (X ×ˢ Y ×ˢ Z).filter (fun q ↦ q.1 + q.2.1 = q.2.2),
      1 ≤ α₁ q.1 + α₂ q.2.1 + α₃ q.2.2 + lam q)
    (hcost : (∑ x : Fin n → ZMod p, α₁ x) + (∑ y : Fin n → ZMod p, α₂ y) +
        (∑ z : Fin n → ZMod p, α₃ z) + ((p : ℝ) ^ (n - d))⁻¹ *
        ∑ q ∈ (X ×ˢ Y ×ˢ Z).filter (fun q ↦ q.1 + q.2.1 = q.2.2), lam q < ε / 8 * (p : ℝ) ^ n) :
    ∃ X₁ ⊆ X, ∃ Y₁ ⊆ Y, ∃ Z₁ ⊆ Z,
      (#(X \ X₁) : ℝ) + (#(Y \ Y₁) : ℝ) + (#(Z \ Z₁) : ℝ) ≤ (1 / 2 : ℝ) * ε * (p : ℝ) ^ n ∧
      (#((X₁ ×ˢ Y₁ ×ˢ Z₁).filter fun q ↦ q.1 + q.2.1 = q.2.2) : ℝ) <
        (t : ℝ) / (2 : ℝ) ^ arithmeticRemovalExponent p ∧
      #((X₁ ×ˢ Y₁ ×ˢ Z₁).filter fun q ↦ q.1 + q.2.1 = q.2.2) < t := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hCp_gt2 : 2 < arithmeticRemovalExponent p := two_lt_arithmeticRemovalExponent hp.two_le
  have hCp_pos : 0 < arithmeticRemovalExponent p := by linarith
  have hC_pos : 0 < flrC p := Real.rpow_pos_of_pos two_pos _
  let T := (X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2
  let X₁ := X.filter fun x ↦ α₁ x < 1 / 4; let Y₁ := Y.filter fun y ↦ α₂ y < 1 / 4
  let Z₁ := Z.filter fun z ↦ α₃ z < 1 / 4
  let T₁ := (X₁ ×ˢ Y₁ ×ˢ Z₁).filter fun q ↦ q.1 + q.2.1 = q.2.2
  have hT₁_sub : T₁ ⊆ T := Finset.filter_subset_filter _
    (Finset.product_subset_product (Finset.filter_subset _ _)
      (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
  have hrem_tot : (#(X \ X₁) : ℝ) + (#(Y \ Y₁) : ℝ) + (#(Z \ Z₁) : ℝ) ≤
      (1 / 2 : ℝ) * ε * (p : ℝ) ^ n := by
    have hB_nn : 0 ≤ ((p : ℝ) ^ (n - d))⁻¹ * ∑ q ∈ T, lam q :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hp_pos.le _)) (Finset.sum_nonneg fun q _ ↦ hlam q)
    linarith [card_sdiff_filter_lt_le X α₁ hα1, card_sdiff_filter_lt_le Y α₂ hα2,
      card_sdiff_filter_lt_le Z α₃ hα3]
  have hT₁_le_lam : (#T₁ : ℝ) ≤ 4 * ∑ q ∈ T, lam q := by
    have hle : (#T₁ : ℝ) * (1 / 4 : ℝ) ≤ ∑ q ∈ T, lam q :=
      calc (#T₁ : ℝ) * (1 / 4 : ℝ) = ∑ _q ∈ T₁, (1 / 4 : ℝ) := by simp
        _ ≤ ∑ q ∈ T₁, lam q := Finset.sum_le_sum fun q hq ↦ by
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hq).1 with ⟨hx1, hyz1⟩
            rcases Finset.mem_product.mp hyz1 with ⟨hy1, hz1⟩
            linarith [(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hy1).2,
              (Finset.mem_filter.mp hz1).2, hcov q (hT₁_sub hq)]
        _ ≤ ∑ q ∈ T, lam q := Finset.sum_le_sum_of_subset_of_nonneg hT₁_sub fun q _ _ ↦ hlam q
    linarith
  have hT₁_lt_scaled : (#T₁ : ℝ) < (t : ℝ) / (2 : ℝ) ^ arithmeticRemovalExponent p := by
    have hBlam_lt : ((p : ℝ) ^ (n - d))⁻¹ * ∑ q ∈ T, lam q < ε / 8 * (p : ℝ) ^ n := by
      linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) ↦ hα1 x,
        Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) ↦ hα2 y,
        Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) ↦ hα3 z]
    have hlam_lt : ∑ q ∈ T, lam q < (p : ℝ) ^ (n - d) * (ε / 8 * (p : ℝ) ^ n) := by
      simpa [← mul_assoc, mul_inv_cancel₀ (pow_pos hp_pos (n - d)).ne'] using
        mul_lt_mul_of_pos_left hBlam_lt (pow_pos hp_pos (n - d))
    have h2Cp : 2 * flrC p = (2 : ℝ) ^ arithmeticRemovalExponent p := by
      dsimp [flrC]
      rw [← Real.rpow_one_add' (by positivity : (0 : ℝ) ≤ 2) (by linarith)]; congr 1; ring
    have hT₁_lt2 : (#T₁ : ℝ) < (1 / 2 : ℝ) * ε * (p : ℝ) ^ (2 * n) / (p : ℝ) ^ d :=
      calc (#T₁ : ℝ) ≤ 4 * ∑ q ∈ T, lam q := hT₁_le_lam
        _ < 4 * ((p : ℝ) ^ (n - d) * (ε / 8 * (p : ℝ) ^ n)) := by linarith
        _ = (1 / 2 : ℝ) * ε * (p : ℝ) ^ (2 * n) / (p : ℝ) ^ d := by
            rw [show 2 * n = n + n by omega, pow_add,
              show (p : ℝ) ^ n = (p : ℝ) ^ (n - d) * (p : ℝ) ^ d by
                rw [← pow_add, Nat.sub_add_cancel hd_le_n]]
            field_simp [(pow_pos hp_pos d).ne']; ring
    exact hT₁_lt2.trans_le <|
      (div_le_div_of_nonneg_left (show 0 ≤ (1 / 2 : ℝ) * ε * (p : ℝ) ^ (2 * n) by positivity)
        (by positivity) hd_ge).trans_eq (by
        rw [← h2Cp, hδ_def]; field_simp [hε_pos.ne', hC_pos.ne', (pow_pos hp_pos (2 * n)).ne'])
  exact ⟨X₁, Finset.filter_subset _ _, Y₁, Finset.filter_subset _ _, Z₁, Finset.filter_subset _ _,
    hrem_tot, hT₁_lt_scaled, Nat.cast_lt (α := ℝ).mp <| hT₁_lt_scaled.trans
      (div_lt_self ht_pos (Real.one_lt_rpow (by norm_num) hCp_pos))⟩

private lemma exists_arithmetic_removal_exact {p : ℕ} [Fact p.Prime] (n : ℕ)
    (X Y Z : Finset (Fin n → ZMod p)) :
    let t : ℕ := #((X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2)
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ Z' ⊆ Z,
      (∀ x ∈ X', ∀ y ∈ Y', ∀ z ∈ Z', x + y ≠ z) ∧
      (#(X \ X') : ℝ) + (#(Y \ Y') : ℝ) + (#(Z \ Z') : ℝ) ≤
        flrA p * ((t : ℝ) / (p : ℝ) ^ (2 * n)) ^ ((1 : ℝ) / arithmeticRemovalExponent p) *
          (p : ℝ) ^ n := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hCp_gt2 : 2 < arithmeticRemovalExponent p := two_lt_arithmeticRemovalExponent hp.two_le
  have hCp_pos : 0 < arithmeticRemovalExponent p := by linarith
  have hC_gt2 : 2 < flrC p := by
    dsimp [flrC]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : (1 : ℝ) < arithmeticRemovalExponent p - 1)
  have hK0_pos : 0 < flrK0 p := by dsimp [flrK0]; positivity
  have hA_gt1 : 1 < flrA p := one_lt_flrA p
  have hA_pos : 0 < flrA p := by linarith
  have hA_gt_rpow : ∀ {r : ℝ}, 0 ≤ r → r ^ (1 / arithmeticRemovalExponent p) < flrA p →
      r < (flrA p) ^ arithmeticRemovalExponent p := fun hr hlt ↦ by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hr _) hlt hCp_pos
    rwa [← Real.rpow_mul hr, one_div_mul_cancel hCp_pos.ne', Real.rpow_one] at hpow
  let b1 := ((flrK0 p) ^ (1 / capSetExponent p) / flrC p) ^ (1 / arithmeticRemovalExponent p)
  let b2 := (3 * (flrK0 p) ^ (1 / capSetExponent p)) ^ (1 / arithmeticRemovalExponent p)
  have hA_gt_bound1 : (flrK0 p) ^ (1 / capSetExponent p) / flrC p <
      (flrA p) ^ arithmeticRemovalExponent p :=
    hA_gt_rpow (by positivity) (by
      change b1 < max 1 (max b1 b2) + 1; linarith [le_max_left b1 b2, le_max_right 1 (max b1 b2)])
  have hA_gt_bound2 : 3 * (flrK0 p) ^ (1 / capSetExponent p) <
      (flrA p) ^ arithmeticRemovalExponent p :=
    hA_gt_rpow (by positivity) (by
      change b2 < max 1 (max b1 b2) + 1; linarith [le_max_right b1 b2, le_max_right 1 (max b1 b2)])
  suffices hstrong : ∀ t : ℕ, ∀ X Y Z : Finset (Fin n → ZMod p),
      #((X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2) = t →
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ Z' ⊆ Z,
        (∀ x ∈ X', ∀ y ∈ Y', ∀ z ∈ Z', x + y ≠ z) ∧
        (#(X \ X') : ℝ) + (#(Y \ Y') : ℝ) + (#(Z \ Z') : ℝ) ≤
          flrA p * ((t : ℝ) / (p : ℝ) ^ (2 * n)) ^ ((1 : ℝ) / arithmeticRemovalExponent p) *
            (p : ℝ) ^ n from hstrong _ X Y Z rfl
  intro t; refine Nat.strongRecOn t fun t ih X Y Z ht ↦ ?_
  let T := (X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2
  have hT_card : #T = t := ht
  by_cases ht0 : t = 0
  · have hT_empty : T = ∅ := Finset.card_eq_zero.mp (hT_card.trans ht0)
    refine ⟨X, Finset.Subset.rfl, Y, Finset.Subset.rfl, Z, Finset.Subset.rfl, ?_, ?_⟩
    · intro x hx y hy z hz hsum
      exact Finset.notMem_empty (x, y, z) (hT_empty ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩, hsum⟩)
    · simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero, ht0, zero_div]
      exact mul_nonneg (mul_nonneg hA_pos.le (Real.rpow_nonneg le_rfl _)) (pow_nonneg hp_pos.le n)
  · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
    have ht_le_p2n : t ≤ p ^ (2 * n) := by
      have hinj : #T ≤ Fintype.card ((Fin n → ZMod p) × (Fin n → ZMod p)) := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card_of_injOn (fun q ↦ (q.1, q.2.1))
          (fun _ _ ↦ Finset.mem_univ _) fun q₁ hq₁ q₂ hq₂ heq ↦ ?_
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext h1 (Prod.ext h2
          (by rw [← (Finset.mem_filter.mp hq₁).2, ← (Finset.mem_filter.mp hq₂).2, h1, h2]))
      have hcard_prod : Fintype.card ((Fin n → ZMod p) × (Fin n → ZMod p)) = p ^ (2 * n) := by
        simp [Fintype.card_prod, ZMod.card, show 2 * n = n + n by omega, pow_add]
      omega
    let δ : ℝ := (t : ℝ) / (p : ℝ) ^ (2 * n)
    have hδ_pos : 0 < δ := div_pos ht_pos (pow_pos hp_pos (2 * n))
    have hδ_le1 : δ ≤ 1 := by rw [div_le_one (pow_pos hp_pos (2 * n))]; exact_mod_cast ht_le_p2n
    let ε : ℝ := flrA p * δ ^ ((1 : ℝ) / arithmeticRemovalExponent p)
    have hε_pos : 0 < ε := mul_pos hA_pos (Real.rpow_pos_of_pos hδ_pos _)
    have hε_pow : ε ^ arithmeticRemovalExponent p = (flrA p) ^ arithmeticRemovalExponent p * δ := by
      dsimp [ε]
      rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hδ_pos.le _),
        ← Real.rpow_mul hδ_pos.le, one_div_mul_cancel hCp_pos.ne', Real.rpow_one]
    by_cases hε1 : 1 ≤ ε
    · refine ⟨∅, Finset.empty_subset _, Y, Finset.Subset.rfl, Z, Finset.Subset.rfl,
        fun x hx ↦ (Finset.notMem_empty _ hx).elim, ?_⟩
      simp only [Finset.sdiff_empty, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero]
      have hX_le : (#X : ℝ) ≤ (p : ℝ) ^ n := by
        have h1 : #X ≤ Fintype.card (Fin n → ZMod p) := Finset.card_le_univ X
        have h2 : Fintype.card (Fin n → ZMod p) = p ^ n := by simp [ZMod.card]
        exact_mod_cast h2 ▸ h1
      exact hX_le.trans (by nlinarith [pow_nonneg hp_pos.le n])
    · push Not at hε1
      have hratio_gt1 : 1 < flrC p * ε / δ := by
        rw [one_lt_div hδ_pos]
        have hδ_le_rpow : δ ≤ δ ^ ((1 : ℝ) / arithmeticRemovalExponent p) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1
            ((div_le_one hCp_pos).mpr (by linarith : (1 : ℝ) ≤ arithmeticRemovalExponent p))
        have h1 : δ < ε := hδ_le_rpow.trans_lt (by
          simpa [ε] using mul_lt_mul_of_pos_right hA_gt1
            (Real.rpow_pos_of_pos hδ_pos ((1 : ℝ) / arithmeticRemovalExponent p)))
        nlinarith
      by_cases hsmall : (p : ℝ) ^ n < flrC p * ε / δ
      · obtain ⟨M, hM_sub, hM_match, hM_max⟩ := exists_maximal_matching T
        by_cases h3M : (3 * #M : ℝ) ≤ ε * (p : ℝ) ^ n
        · let X' := X \ M.image fun q ↦ q.1
          let Y' := Y \ M.image fun q ↦ q.2.1
          let Z' := Z \ M.image fun q ↦ q.2.2
          refine ⟨X', Finset.sdiff_subset, Y', Finset.sdiff_subset, Z', Finset.sdiff_subset, ?_, ?_⟩
          · intro x hx y hy z hz hsum
            have hqT : (x, y, z) ∈ T := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hx).1, Finset.mem_product.mpr
                ⟨(Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hz).1⟩⟩, hsum⟩
            rcases hM_max _ hqT with ⟨q', hq', h1⟩ | ⟨q', hq', h2⟩ | ⟨q', hq', h3⟩
            · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨q', hq', h1⟩)
            · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨q', hq', h2⟩)
            · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_image.mpr ⟨q', hq', h3⟩)
          · have hcard_rem : ∀ (A : Finset (Fin n → ZMod p))
                (f : ((Fin n → ZMod p) × (Fin n → ZMod p) × (Fin n → ZMod p)) → Fin n → ZMod p),
                (#(A \ (A \ M.image f)) : ℝ) ≤ (#M : ℝ) := fun A f ↦ by
              exact_mod_cast (Finset.card_le_card fun a ha ↦ by_contra fun hnot ↦
                (Finset.mem_sdiff.mp ha).2
                  (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1, hnot⟩)).trans
                Finset.card_image_le
            linarith [hcard_rem X (·.1), hcard_rem Y (·.2.1), hcard_rem Z (·.2.2)]
        · exfalso; push Not at h3M
          have hM_pos_R : (0 : ℝ) < (#M : ℝ) := by linarith [mul_pos hε_pos (pow_pos hp_pos n)]
          have hM_pos : 0 < #M := by exact_mod_cast hM_pos_R
          have ht_ge_M : (#M : ℝ) ≤ (t : ℝ) := by
            rw [← hT_card]; exact_mod_cast Finset.card_le_card hM_sub
          have ht_eq : (t : ℝ) = δ * (p : ℝ) ^ n * (p : ℝ) ^ n := by
            dsimp [δ]; rw [show 2 * n = n + n by omega, pow_add]
            field_simp [(pow_pos hp_pos n).ne']
          have hpn_ge : (1 / 3 : ℝ) * ε / δ ≤ (p : ℝ) ^ n := by
            rw [div_le_iff₀ hδ_pos]; nlinarith [pow_pos hp_pos n]
          have ht_lt_3CM : (t : ℝ) < 3 * flrC p * (#M : ℝ) := by
            have h1 := mul_lt_mul_of_pos_right ((lt_div_iff₀ hδ_pos).mp hsmall) (pow_pos hp_pos n)
            nlinarith [ht_eq, h1, h3M, hC_gt2]
          obtain ⟨s, x, y, z, htsf, hs_ge⟩ :=
            exists_tricolored_sumFree_of_matching hM_sub hM_match hM_pos
          rw [ht] at hs_ge
          have hden_pos : 0 < 2 + 8 * (t : ℝ) / (#M : ℝ) := add_pos_of_pos_of_nonneg two_pos
            (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          have hden_lt : 2 + 8 * (t : ℝ) / (#M : ℝ) < 2 + 24 * flrC p := by
            rw [mul_div_assoc]; linarith [(div_lt_iff₀ hM_pos_R).mpr ht_lt_3CM]
          have hs_gt : ε * (p : ℝ) ^ n / flrK0 p < (s : ℝ) := by
            have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
            have h3den : 3 * (2 + 24 * flrC p) ≤ flrK0 p := by dsimp [flrK0]; nlinarith
            have h1 : ε * (p : ℝ) ^ n / (3 * (2 + 24 * flrC p)) <
                (#M : ℝ) / (2 + 8 * (t : ℝ) / (#M : ℝ)) := by
              rw [div_lt_div_iff₀ (by positivity) hden_pos]
              linarith [mul_lt_mul'' h3M hden_lt (by positivity) hden_pos.le]
            linarith [div_le_div_of_nonneg_left (show 0 ≤ ε * (p : ℝ) ^ n by positivity)
              (by positivity) h3den]
          exact flr_slice_rank_absurd hε_pos hδ_pos hK0_pos (by norm_num : (0 : ℝ) < 1 / 3)
            hε_pow hs_gt (card_tricolored_sumFree_le hp htsf) hpn_ge
            (by rw [div_eq_mul_inv, inv_div, div_one, mul_comm]; exact hA_gt_bound2)
      · push Not at hsmall
        have hex_d : ∃ k : ℕ, flrC p * ε / δ ≤ (p : ℝ) ^ k := ⟨n, hsmall⟩
        let d : ℕ := Nat.find hex_d
        have hd_ge : flrC p * ε / δ ≤ (p : ℝ) ^ d := Nat.find_spec hex_d
        have hd_le_n : d ≤ n := Nat.find_min' hex_d hsmall
        have hd_pos : 1 ≤ d := by
          by_contra h0
          have hd0 : d = 0 := by omega
          rw [hd0, pow_zero] at hd_ge; linarith
        have hd_lt : (p : ℝ) ^ d < (p : ℝ) * (flrC p * ε / δ) := by
          have hprev : ¬ (flrC p * ε / δ ≤ (p : ℝ) ^ (d - 1)) := Nat.find_min hex_d (by omega)
          push Not at hprev
          rw [show (p : ℝ) ^ d = (p : ℝ) * (p : ℝ) ^ (d - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hd_pos]]
          exact mul_lt_mul_of_pos_left hprev hp_pos
        rcases exists_bounded_matching_or_dual_cover T (B := ((p : ℝ) ^ (n - d))⁻¹)
            (M := ε / 8 * (p : ℝ) ^ n) (inv_nonneg.mpr (pow_nonneg hp_pos.le (n - d)))
            (mul_pos (by linarith) (pow_pos hp_pos n)) with
          ⟨w, hw_supp, hw_bnd, hw_row, hw_col, hw_diag, hw_tot⟩ |
          ⟨α₁, α₂, α₃, lam, hα1, hα2, hα3, hlam, hcov, hcost⟩
        · exact (flr_primal_absurd hd_le_n ht rfl hδ_pos hε_pos hε_pow hd_ge hd_lt hA_gt_bound1
            hw_supp hw_bnd hw_row hw_col hw_diag hw_tot).elim
        · obtain ⟨X₁, hX₁_sub, Y₁, hY₁_sub, Z₁, hZ₁_sub, hrem_tot, hT₁_lt_scaled, hT₁_lt_t⟩ :=
            flr_dual_step hd_le_n ht_pos rfl hδ_pos hε_pos hd_ge hα1 hα2 hα3 hlam hcov hcost
          let T₁ := (X₁ ×ˢ Y₁ ×ˢ Z₁).filter fun q ↦ q.1 + q.2.1 = q.2.2
          obtain ⟨X', hX'1, Y', hY'1, Z', hZ'1, hfree, hrem_ih⟩ := ih #T₁ hT₁_lt_t X₁ Y₁ Z₁ rfl
          refine ⟨X', hX'1.trans hX₁_sub, Y', hY'1.trans hY₁_sub, Z', hZ'1.trans hZ₁_sub, hfree, ?_⟩
          have hsdiff_eq : ∀ {A B C : Finset (Fin n → ZMod p)},
              C ⊆ B → B ⊆ A → (#(A \ C) : ℝ) = (#(A \ B) : ℝ) + (#(B \ C) : ℝ) :=
            fun {A B C} hCB hBA ↦ by
              have hdisj : Disjoint (A \ B) (B \ C) := Finset.disjoint_left.mpr fun x h1 h2 ↦
                (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
              have hunion : A \ C = (A \ B) ∪ (B \ C) := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
                exact ⟨fun ⟨hxA, hxC⟩ ↦
                  if hxB : x ∈ B then Or.inr ⟨hxB, hxC⟩ else Or.inl ⟨hxA, hxB⟩,
                  fun h ↦ h.elim (fun ⟨hxA, hxB⟩ ↦ ⟨hxA, fun hxC ↦ hxB (hCB hxC)⟩)
                    (fun ⟨hxB, hxC⟩ ↦ ⟨hBA hxB, hxC⟩)⟩
              exact_mod_cast (by rw [hunion, Finset.card_union_of_disjoint hdisj] :
                #(A \ C) = #(A \ B) + #(B \ C))
          have hih_le : flrA p * ((#T₁ : ℝ) / (p : ℝ) ^ (2 * n)) ^
                ((1 : ℝ) / arithmeticRemovalExponent p) * (p : ℝ) ^ n ≤
              (1 / 2 : ℝ) * ε * (p : ℝ) ^ n := by
            have hdiv_le : (#T₁ : ℝ) / (p : ℝ) ^ (2 * n) ≤
                δ / (2 : ℝ) ^ arithmeticRemovalExponent p := by
              dsimp [δ]; rw [div_div, mul_comm ((p : ℝ) ^ (2 * n)), ← div_div]
              exact div_le_div_of_nonneg_right hT₁_lt_scaled.le (pow_nonneg hp_pos.le (2 * n))
            have hrpow_le := Real.rpow_le_rpow (by positivity) hdiv_le
              (show (0 : ℝ) ≤ (1 : ℝ) / arithmeticRemovalExponent p by positivity)
            have hrpow_eq : (δ / (2 : ℝ) ^ arithmeticRemovalExponent p) ^
                  ((1 : ℝ) / arithmeticRemovalExponent p) =
                (1 / 2 : ℝ) * δ ^ ((1 : ℝ) / arithmeticRemovalExponent p) := by
              rw [Real.div_rpow hδ_pos.le (Real.rpow_nonneg (by positivity) _),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hCp_pos.ne',
                Real.rpow_one]; ring
            rw [hrpow_eq] at hrpow_le
            have hmul := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrpow_le hA_pos.le) (pow_nonneg hp_pos.le n)
            dsimp [ε]; linarith
          linarith [hsdiff_eq hX'1 hX₁_sub, hsdiff_eq hY'1 hY₁_sub, hsdiff_eq hZ'1 hZ₁_sub]

/-- **Fox–Lovász Tight Arithmetic Triangle Removal Lemma** (J. Fox and L. M. Lovász, "A tight
bound for Green's arithmetic triangle removal lemma in vector spaces", *Adv. Math.* **321**
(2017), 287–297, Theorem 1): for every prime `p` and every `η > 0`, there exists `δ₀ > 0` such
that for every `n : ℕ`, every `δ ∈ Set.Ioo 0 δ₀`, and all subsets `X, Y, Z ⊆ Fin n → ZMod p`
with at most `δ * p ^ (2 * n)` triples `(x, y, z) ∈ X ×ˢ Y ×ˢ Z` satisfying `x + y = z`, there
exist subsets `X' ⊆ X`, `Y' ⊆ Y`, and `Z' ⊆ Z` with no solution to `x + y = z` in
`X' ×ˢ Y' ×ˢ Z'` and
`#(X \ X') + #(Y \ Y') + #(Z \ Z') ≤ δ ^ (1 / ZMod.arithmeticRemovalExponent p - η) * p ^ n`. -/
theorem fox_lovasz_arithmetic_triangle_removal {p : ℕ} [Fact p.Prime] {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (n : ℕ) {δ : ℝ}, 0 < δ → δ < δ₀ →
        ∀ (X Y Z : Finset (Fin n → ZMod p)),
          (#((X ×ˢ Y ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) : ℝ) ≤
            δ * (p : ℝ) ^ (2 * n) →
          ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ Z' ⊆ Z,
            (∀ x ∈ X', ∀ y ∈ Y', ∀ z ∈ Z', x + y ≠ z) ∧
            (#(X \ X') : ℝ) + (#(Y \ Y') : ℝ) + (#(Z \ Z') : ℝ) ≤
              δ ^ ((1 : ℝ) / arithmeticRemovalExponent p - η) * (p : ℝ) ^ n := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hCp_pos : 0 < arithmeticRemovalExponent p := by
    linarith [two_lt_arithmeticRemovalExponent hp.two_le]
  have hA_pos : 0 < flrA p := by linarith [one_lt_flrA p]
  refine ⟨(flrA p) ^ (-(1 : ℝ) / η), Real.rpow_pos_of_pos hA_pos _,
    fun n δ hδ_pos hδ_lt X Y Z htri ↦ ?_⟩
  obtain ⟨X', hX', Y', hY', Z', hZ', hfree, hrem⟩ := exists_arithmetic_removal_exact n X Y Z
  refine ⟨X', hX', Y', hY', Z', hZ', hfree, ?_⟩
  have hdiv_le : (#((X ×ˢ Y ×ˢ Z).filter fun q ↦ q.1 + q.2.1 = q.2.2) : ℝ) /
      (p : ℝ) ^ (2 * n) ≤ δ := (div_le_iff₀ (pow_pos hp_pos (2 * n))).mpr htri
  have hrpow1 := Real.rpow_le_rpow (by positivity) hdiv_le
    (show (0 : ℝ) ≤ (1 : ℝ) / arithmeticRemovalExponent p by positivity)
  have hAδ_le : flrA p * δ ^ η ≤ 1 := by
    have hpow := Real.rpow_lt_rpow hδ_pos.le hδ_lt hη
    rw [← Real.rpow_mul hA_pos.le,
      show -(1 : ℝ) / η * η = -1 by field_simp [hη.ne'], Real.rpow_neg_one] at hpow
    simpa [mul_inv_cancel₀ hA_pos.ne'] using (mul_lt_mul_of_pos_left hpow hA_pos).le
  have hA_bound : flrA p * δ ^ ((1 : ℝ) / arithmeticRemovalExponent p) ≤
      δ ^ ((1 : ℝ) / arithmeticRemovalExponent p - η) := by
    rw [show δ ^ ((1 : ℝ) / arithmeticRemovalExponent p) =
      δ ^ η * δ ^ ((1 : ℝ) / arithmeticRemovalExponent p - η) by
      rw [← Real.rpow_add hδ_pos]; congr 1; ring, ← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right hAδ_le (Real.rpow_nonneg hδ_pos.le _)
  exact hrem.trans <| (by gcongr : flrA p * _ * (p : ℝ) ^ n ≤
    flrA p * δ ^ ((1 : ℝ) / arithmeticRemovalExponent p) * (p : ℝ) ^ n).trans
      (mul_le_mul_of_nonneg_right hA_bound (pow_nonneg hp_pos.le n))

end FoxLovaszProof

end PaperLib.ZMod
