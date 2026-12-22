module

public import PaperLib.Combinatorics.LatticePolytope.SymmetricIDP

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Lattice Polytopes and the Integer Decomposition Property

Proof via unimodular-determinant induction and Carathéodory's theorem that every lattice
polytope in $\mathbb{R}^2$ has the integer decomposition property (IDP), together with the
consequence that every lattice polytope in $\mathbb{R}^3$ lying in a constant-coordinate-sum
hyperplane $\sum_{i=0}^2 x_i = d$ has IDP.

## Main declarations

- `LatticePolytope.latticeTriangleDet2`, `LatticePolytope.latticeTriangleDet2_def`: twice the
  Euclidean area of a lattice triangle in $\mathbb{Z}^2$.
- `LatticePolytope.hasIntegerDecomposition_latticeTriangle_fin_two`: every lattice triangle
  $\mathrm{conv}\{v_0, v_1, v_2\} \subseteq \mathbb{R}^2$ has IDP.
- `LatticePolytope.hasIntegerDecomposition_of_fin_two`: every lattice polytope
  $P \subseteq \mathbb{R}^2$ has IDP.
- `LatticePolytope.hasIntegerDecomposition_of_sum_eq_const_fin_three`: every lattice polytope
  $P \subseteq \mathbb{R}^3$ contained in a hyperplane $\sum_{i=0}^2 x_i = d$ has IDP.
- `LatticePolytope.hasIntegerDecomposition_dilatedUnitSimplex_two`,
  `LatticePolytope.not_isEmptyLatticePolytope_dilatedUnitSimplex_two`,
  `LatticePolytope.hasIntegerDecomposition_standardTriangle_fin_three`: examples.

## References

* Su Ji Hong, George D. Nasr, *IDP for 2-Partition Maximal Symmetric Polytopes*,
  arXiv:2501.04191 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Pointwise

namespace LatticePolytope

/-! ### Twice the area of a planar lattice triangle -/

/-- Twice the Euclidean area $|\det(v_1 - v_0, v_2 - v_0)| \in \mathbb{N}$ of the lattice triangle
with vertices $v_0, v_1, v_2 \in \mathbb{Z}^2$. -/
def latticeTriangleDet2 (v₀ v₁ v₂ : Fin 2 → ℤ) : ℕ :=
  ((v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0)).natAbs

/-- Definitional characterization of `LatticePolytope.latticeTriangleDet2`. -/
theorem latticeTriangleDet2_def (v₀ v₁ v₂ : Fin 2 → ℤ) :
    latticeTriangleDet2 v₀ v₁ v₂ =
      ((v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0)).natAbs := by
  rfl

/-! ### Private helpers for planar triangle decomposition -/

private def det2R (a b c : Fin 2 → ℝ) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma latticeTriangleDet2_cast (a b c : Fin 2 → ℤ) :
    (latticeTriangleDet2 a b c : ℝ) = |det2R (intCast a) (intCast b) (intCast c)| := by
  rw [latticeTriangleDet2_def, det2R, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  push_cast [intCast_apply]
  rfl

private lemma latticeTriangleDet2_cyc (a b c : Fin 2 → ℤ) :
    latticeTriangleDet2 b c a = latticeTriangleDet2 a b c := by
  rw [latticeTriangleDet2_def, latticeTriangleDet2_def]
  congr 1
  ring

private lemma det2R_convex_combo {a b c w : Fin 2 → ℝ} {γ₀ γ₁ γ₂ : ℝ}
    (hγ : γ₀ + γ₁ + γ₂ = 1) (hw : w = γ₀ • a + γ₁ • b + γ₂ • c) :
    det2R w b c = γ₀ * det2R a b c := by
  have hw0 : w 0 = γ₀ * a 0 + γ₁ * b 0 + γ₂ * c 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw 0
  have hw1 : w 1 = γ₀ * a 1 + γ₁ * b 1 + γ₂ * c 1 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw 1
  have hγ2 : γ₂ = 1 - γ₀ - γ₁ := by linarith
  simp only [det2R, hw0, hw1, hγ2]
  ring

private lemma mem_convexHull_triple_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c x : E} :
    x ∈ convexHull ℝ ({a, b, c} : Set E) ↔
      ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
        w 0 • a + w 1 • b + w 2 • c = x := by
  constructor
  · intro hx
    let S : Set E := {y | ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      w 0 • a + w 1 • b + w 2 • c = y}
    have hsub : ({a, b, c} : Set E) ⊆ S := by
      rintro y (rfl | rfl | rfl)
      · refine ⟨![1, 0, 0], fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three], ?_⟩
        simp
      · refine ⟨![0, 1, 0], fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three], ?_⟩
        simp
      · refine ⟨![0, 0, 1], fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three], ?_⟩
        simp
    have hconv : Convex ℝ S := by
      rintro x₁ ⟨w₁, hw₁0, hw₁1, rfl⟩ x₂ ⟨w₂, hw₂0, hw₂1, rfl⟩ u v hu hv huv
      refine ⟨fun j ↦ u * w₁ j + v * w₂ j, fun j ↦ add_nonneg (mul_nonneg hu (hw₁0 j))
        (mul_nonneg hv (hw₂0 j)), ?_, ?_⟩
      · rw [Fin.sum_univ_three] at hw₁1 hw₂1 ⊢
        linear_combination u * hw₁1 + v * hw₂1 + huv
      · simp only [smul_add, add_smul, mul_smul]
        module
    exact convexHull_min hsub hconv hx
  · rintro ⟨w, hw0, hw1, rfl⟩
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set E) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set E) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set E) := subset_convexHull ℝ _ (by simp)
    have hsum : w 0 • a + w 1 • b + w 2 • c =
        ∑ j : Fin 3, w j • (![a, b, c] j) := by
      rw [Fin.sum_univ_three]
      simp [add_assoc]
    rw [hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw0 j) hw1 fun j _ ↦ ?_
    fin_cases j <;> assumption

private lemma convexHull_triple_eq_pair_of_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} (hc : c ∈ convexHull ℝ ({a, b} : Set E)) :
    convexHull ℝ ({a, b, c} : Set E) = convexHull ℝ ({a, b} : Set E) := by
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
                         rcases hx with rfl | rfl <;> tauto))
  rintro x (rfl | rfl | rfl)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · exact hc

private lemma mem_convexHull_pair_of_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} (t₀ t₁ : ℝ) (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht : t₀ + t₁ = 1)
    (hc : c = t₀ • a + t₁ • b) :
    c ∈ convexHull ℝ ({a, b} : Set E) := by
  rw [hc]
  exact (convex_convexHull ℝ ({a, b} : Set E)) (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)) ht₀ ht₁ ht

private lemma set_triple_cyc {α : Type*} (x y z : α) :
    ({y, z, x} : Set α) = {x, y, z} := by
  ext w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma fin2_ext {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i
  rcases i with ⟨_ | _ | _, hi⟩
  · exact h0
  · exact h1
  · omega

private lemma hasIntegerDecomposition_of_det2_zero (v₀ v₁ v₂ : Fin 2 → ℤ)
    (hdet : latticeTriangleDet2 v₀ v₁ v₂ = 0) :
    HasIntegerDecomposition
      (convexHull ℝ ({intCast v₀, intCast v₁, intCast v₂} : Set (Fin 2 → ℝ))) := by
  have hdet_int : (v₁ 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (v₂ 0 - v₀ 0) = 0 :=
    Int.natAbs_eq_zero.mp hdet
  have hdetR : det2R (intCast v₀) (intCast v₁) (intCast v₂) = 0 := by
    rw [det2R]
    have h := congrArg (Int.cast : ℤ → ℝ) hdet_int
    push_cast [intCast_apply] at h ⊢
    exact h
  by_cases h01 : v₁ = v₀
  · rw [h01]
    have hset : ({intCast v₀, intCast v₀, intCast v₂} : Set (Fin 2 → ℝ)) =
        {intCast v₀, intCast v₂} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset]
    exact hasIntegerDecomposition_segment_intCast v₀ v₂
  · have hne_vec : intCast v₁ - intCast v₀ ≠ (0 : Fin 2 → ℝ) := by
      intro h0
      apply h01
      apply intCast_injective
      exact sub_eq_zero.mp h0
    have hex : ∃ s : ℝ, intCast v₂ - intCast v₀ = s • (intCast v₁ - intCast v₀) := by
      by_cases h0 : intCast v₁ 0 - intCast v₀ 0 = 0
      · have h1 : intCast v₁ 1 - intCast v₀ 1 ≠ 0 := by
          intro h1
          apply hne_vec
          exact fin2_ext h0 h1
        refine ⟨(intCast v₂ 1 - intCast v₀ 1) / (intCast v₁ 1 - intCast v₀ 1), fin2_ext ?_ ?_⟩
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [h0, mul_zero]
          rw [det2R, h0, zero_mul, zero_sub] at hdetR
          exact (mul_eq_zero.mp (by linarith)).resolve_left h1
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ h1]
      · refine ⟨(intCast v₂ 0 - intCast v₀ 0) / (intCast v₁ 0 - intCast v₀ 0), fin2_ext ?_ ?_⟩
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ h0]
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [det2R] at hdetR
          field_simp [h0]
          linarith
    rcases hex with ⟨s, hs⟩
    have hs0 : intCast v₂ 0 - intCast v₀ 0 = s * (intCast v₁ 0 - intCast v₀ 0) := by
      simpa using congrFun hs 0
    have hs1 : intCast v₂ 1 - intCast v₀ 1 = s * (intCast v₁ 1 - intCast v₀ 1) := by
      simpa using congrFun hs 1
    by_cases hs_le0 : s ≤ 0
    · have hmem : intCast v₀ ∈ convexHull ℝ ({intCast v₁, intCast v₂} : Set (Fin 2 → ℝ)) := by
        have hpos : 0 < 1 - s := by linarith
        refine mem_convexHull_pair_of_combo (-s / (1 - s)) (1 / (1 - s))
          (div_nonneg (by linarith) hpos.le) (div_nonneg zero_le_one hpos.le)
          (by rw [← add_div, div_eq_one_iff_eq hpos.ne']; ring) (fin2_ext ?_ ?_)
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hpos.ne']
          linarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hpos.ne']
          linarith
      have hset' : ({intCast v₀, intCast v₁, intCast v₂} : Set (Fin 2 → ℝ)) =
          {intCast v₁, intCast v₂, intCast v₀} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset', convexHull_triple_eq_pair_of_mem hmem]
      exact hasIntegerDecomposition_segment_intCast v₁ v₂
    · have hs_gt0 : 0 < s := lt_of_not_ge hs_le0
      by_cases hs_le1 : s ≤ 1
      · have hmem : intCast v₂ ∈ convexHull ℝ ({intCast v₀, intCast v₁} : Set (Fin 2 → ℝ)) := by
          refine mem_convexHull_pair_of_combo (1 - s) s (by linarith) hs_gt0.le (by ring)
            (fin2_ext ?_ ?_)
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linarith
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            linarith
        rw [convexHull_triple_eq_pair_of_mem hmem]
        exact hasIntegerDecomposition_segment_intCast v₀ v₁
      · have hs_gt1 : 1 < s := lt_of_not_ge hs_le1
        have hmem : intCast v₁ ∈ convexHull ℝ ({intCast v₀, intCast v₂} : Set (Fin 2 → ℝ)) := by
          refine mem_convexHull_pair_of_combo ((s - 1) / s) (1 / s)
            (div_nonneg (by linarith) hs_gt0.le) (div_nonneg zero_le_one hs_gt0.le)
            (by rw [← add_div, div_eq_one_iff_eq hs_gt0.ne']; ring) (fin2_ext ?_ ?_)
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hs_gt0.ne']
            linarith
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hs_gt0.ne']
            linarith
        have hset : ({intCast v₀, intCast v₁, intCast v₂} : Set (Fin 2 → ℝ)) =
            {intCast v₀, intCast v₂, intCast v₁} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hset, convexHull_triple_eq_pair_of_mem hmem]
        exact hasIntegerDecomposition_segment_intCast v₀ v₂

private lemma pack_triangle_decomposition {u₀ u₁ u₂ : Fin 2 → ℤ}
    {mnat : Fin 3 → ℕ} {k t : ℕ} {z : Fin 2 → ℤ}
    (hk : ∑ j : Fin 3, mnat j + k = t)
    (p : Fin k → (Fin 2 → ℤ))
    (hp : ∀ l, intCast (p l) ∈
      convexHull ℝ ({intCast u₀, intCast u₁, intCast u₂} : Set (Fin 2 → ℝ)))
    (hsum : (∑ j : Fin 3, (mnat j : ℤ) • (![u₀, u₁, u₂] j)) + ∑ l : Fin k, p l = z) :
    ∃ u : Fin t → (Fin 2 → ℤ),
      (∀ i, intCast (u i) ∈
        convexHull ℝ ({intCast u₀, intCast u₁, intCast u₂} : Set (Fin 2 → ℝ))) ∧
        ∑ i, u i = z := by
  have hcard : Fintype.card (((j : Fin 3) × Fin (mnat j)) ⊕ Fin k) = t := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact hk
  let e : Fin t ≃ (((j : Fin 3) × Fin (mnat j)) ⊕ Fin k) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let g : (((j : Fin 3) × Fin (mnat j)) ⊕ Fin k) → (Fin 2 → ℤ) :=
    Sum.elim (fun s ↦ ![u₀, u₁, u₂] s.1) p
  refine ⟨fun i ↦ g (e i), fun i ↦ ?_, ?_⟩
  · dsimp only
    cases he : e i with
    | inl s =>
      dsimp only [g, Sum.elim_inl]
      refine subset_convexHull ℝ _ ?_
      rcases s with ⟨j, _⟩
      fin_cases j <;> simp
    | inr l =>
      exact hp l
  · dsimp only
    rw [Fintype.sum_equiv e (fun i ↦ g (e i)) g (fun _ ↦ rfl),
      Fintype.sum_sum_type, Fintype.sum_sigma]
    have hg1 : ∀ (j : Fin 3) (_ : Fin (mnat j)),
        g (Sum.inl ⟨j, ‹_›⟩) = ![u₀, u₁, u₂] j := fun _ _ ↦ rfl
    have hg2 : ∀ l : Fin k, g (Sum.inr l) = p l := fun _ ↦ rfl
    simp_rw [hg1, hg2, Finset.sum_const, Finset.card_fin, ← natCast_zsmul]
    exact hsum

private lemma decompose_k_two_subtriangle
    {D : ℕ}
    (ih : ∀ m < D, ∀ u₀ u₁ u₂ : Fin 2 → ℤ, latticeTriangleDet2 u₀ u₁ u₂ = m →
      HasIntegerDecomposition
        (convexHull ℝ ({intCast u₀, intCast u₁, intCast u₂} : Set (Fin 2 → ℝ))))
    {a b c w' z_rem : Fin 2 → ℤ} {γ₀ γ₁ γ₂ θ₀ θ₁ θ₂ : ℝ}
    (hD : latticeTriangleDet2 a b c = D) (hD_pos : 0 < D)
    (hγ0 : 0 < γ₀) (hγ0_lt : γ₀ < 1) (hγ1 : 0 < γ₁) (hγ2 : 0 < γ₂)
    (hγsum : γ₀ + γ₁ + γ₂ = 1)
    (hw' : intCast w' = γ₀ • intCast a + γ₁ • intCast b + γ₂ • intCast c)
    (hθ0 : 0 < θ₀) (hθsum : θ₀ + θ₁ + θ₂ = 1)
    (hmin1 : θ₀ / γ₀ ≤ θ₁ / γ₁) (hmin2 : θ₀ / γ₀ ≤ θ₂ / γ₂)
    (hz_rem : intCast z_rem = (2 : ℝ) • (θ₀ • intCast a + θ₁ • intCast b + θ₂ • intCast c)) :
    ∃ p : Fin 2 → (Fin 2 → ℤ),
      (∀ l, intCast (p l) ∈
        convexHull ℝ ({intCast a, intCast b, intCast c} : Set (Fin 2 → ℝ))) ∧
        ∑ l, p l = z_rem := by
  let Δ := convexHull ℝ ({intCast a, intCast b, intCast c} : Set (Fin 2 → ℝ))
  let Δsub := convexHull ℝ ({intCast w', intCast b, intCast c} : Set (Fin 2 → ℝ))
  have hw'_mem : intCast w' ∈ Δ := by
    rw [mem_convexHull_triple_iff]
    refine ⟨![γ₀, γ₁, γ₂], fun j ↦ match j with | 0 => hγ0.le | 1 => hγ1.le | 2 => hγ2.le,
      by simp [Fin.sum_univ_three, hγsum], ?_⟩
    simpa [add_assoc] using hw'.symm
  have hsub : Δsub ⊆ Δ := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro y (rfl | rfl | rfl)
    · exact hw'_mem
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
  have hlt : latticeTriangleDet2 w' b c < D := by
    have hdet_eq : det2R (intCast w') (intCast b) (intCast c) =
        γ₀ * det2R (intCast a) (intCast b) (intCast c) :=
      det2R_convex_combo hγsum hw'
    have hcast : (latticeTriangleDet2 w' b c : ℝ) < (D : ℝ) := by
      rw [latticeTriangleDet2_cast, hdet_eq, abs_mul, abs_of_pos hγ0,
        ← latticeTriangleDet2_cast, hD]
      exact mul_lt_of_lt_one_left (Nat.cast_pos.mpr hD_pos) hγ0_lt
    exact Nat.cast_lt.mp hcast
  have hidp : HasIntegerDecomposition Δsub := ih _ hlt w' b c rfl
  let s : ℝ := θ₀ / γ₀
  have hs0 : 0 ≤ s := div_nonneg hθ0.le hγ0.le
  have hc1 : 0 ≤ θ₁ - s * γ₁ := by
    have : s * γ₁ ≤ θ₁ := (le_div_iff₀ hγ1).mp hmin1
    linarith
  have hc2 : 0 ≤ θ₂ - s * γ₂ := by
    have : s * γ₂ ≤ θ₂ := (le_div_iff₀ hγ2).mp hmin2
    linarith
  have hsγ0 : s * γ₀ = θ₀ := div_mul_cancel₀ θ₀ hγ0.ne'
  have hcsum : s + (θ₁ - s * γ₁) + (θ₂ - s * γ₂) = 1 := by
    linear_combination hθsum - s * hγsum + hsγ0
  have hx_mem : (θ₀ • intCast a + θ₁ • intCast b + θ₂ • intCast c) ∈ Δsub := by
    rw [mem_convexHull_triple_iff]
    refine ⟨![s, θ₁ - s * γ₁, θ₂ - s * γ₂],
      fun j ↦ match j with | 0 => hs0 | 1 => hc1 | 2 => hc2,
      by simp [Fin.sum_univ_three, hcsum], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hw']
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination intCast a i * hsγ0
  have hz_mem : intCast z_rem ∈ (2 : ℝ) • Δsub :=
    ⟨θ₀ • intCast a + θ₁ • intCast b + θ₂ • intCast c, hx_mem, hz_rem.symm⟩
  obtain ⟨p, hp_mem, hp_sum⟩ := hasIntegerDecomposition_iff.mp hidp 2 z_rem hz_mem
  exact ⟨p, fun l ↦ hsub (hp_mem l), hp_sum⟩

/-! ### Main planar IDP theorems -/

/-- Every lattice triangle $\mathrm{conv}\{v_0, v_1, v_2\} \subseteq \mathbb{R}^2$ has the
integer decomposition property. -/
theorem hasIntegerDecomposition_latticeTriangle_fin_two (v₀ v₁ v₂ : Fin 2 → ℤ) :
    HasIntegerDecomposition
      (convexHull ℝ ({intCast v₀, intCast v₁, intCast v₂} : Set (Fin 2 → ℝ))) := by
  have hstrong : ∀ D : ℕ, ∀ u₀ u₁ u₂ : Fin 2 → ℤ, latticeTriangleDet2 u₀ u₁ u₂ = D →
      HasIntegerDecomposition
        (convexHull ℝ ({intCast u₀, intCast u₁, intCast u₂} : Set (Fin 2 → ℝ))) := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro u₀ u₁ u₂ hdet
      rcases Nat.eq_zero_or_pos D with rfl | hD_pos
      · exact hasIntegerDecomposition_of_det2_zero u₀ u₁ u₂ hdet
      · rw [hasIntegerDecomposition_iff_pos]
        intro t ht z hz
        rcases hz with ⟨x, hx, hzx⟩
        rw [mem_convexHull_triple_iff] at hx
        rcases hx with ⟨w, hw0, hw1, hwx⟩
        let u : Fin 3 → (Fin 2 → ℤ) := ![u₀, u₁, u₂]
        let α : Fin 3 → ℝ := fun j ↦ (t : ℝ) * w j
        have hα0 : ∀ j, 0 ≤ α j := fun j ↦ mul_nonneg (Nat.cast_nonneg t) (hw0 j)
        have hα_sum : ∑ j : Fin 3, α j = (t : ℝ) := by
          simp only [α, ← Finset.mul_sum, hw1, mul_one]
        have hz_eq : intCast z = ∑ j : Fin 3, α j • intCast (u j) := by
          rw [← hzx, ← hwx, Fin.sum_univ_three]
          simp only [u, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            smul_add, smul_smul, add_assoc]
        let m : Fin 3 → ℤ := fun j ↦ ⌊α j⌋
        let mnat : Fin 3 → ℕ := fun j ↦ (m j).toNat
        have hm0 : ∀ j, 0 ≤ m j := fun j ↦ Int.floor_nonneg.mpr (hα0 j)
        have hmnat_cast : ∀ j, (mnat j : ℝ) = (m j : ℝ) := fun j ↦ by
          have : (mnat j : ℤ) = m j := Int.toNat_of_nonneg (hm0 j)
          exact_mod_cast this
        let β : Fin 3 → ℝ := fun j ↦ α j - (mnat j : ℝ)
        have hβ0 : ∀ j, 0 ≤ β j := fun j ↦ by
          dsimp only [β]
          rw [hmnat_cast]
          exact sub_nonneg.mpr (Int.floor_le (α j))
        have hβ1 : ∀ j, β j < 1 := fun j ↦ by
          dsimp only [β]
          rw [hmnat_cast]
          exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (α j))
        have hβ_sum : ∑ j : Fin 3, β j = (t : ℝ) - ((∑ j : Fin 3, mnat j : ℕ) : ℝ) := by
          simp only [β, Finset.sum_sub_distrib, hα_sum, Nat.cast_sum]
        have hβ_lt3 : ∑ j : Fin 3, β j < 3 := by
          rw [Fin.sum_univ_three]
          linarith [hβ1 0, hβ1 1, hβ1 2]
        have hβ_nonneg : 0 ≤ ∑ j : Fin 3, β j := Finset.sum_nonneg fun j _ ↦ hβ0 j
        have hm_le_t : ∑ j : Fin 3, mnat j ≤ t := by
          have : ((∑ j : Fin 3, mnat j : ℕ) : ℝ) ≤ (t : ℝ) := by linarith
          exact Nat.cast_le.mp this
        let k : ℕ := t - ∑ j : Fin 3, mnat j
        have hk_eq : ∑ j : Fin 3, mnat j + k = t := Nat.add_sub_of_le hm_le_t
        have hk_cast : (k : ℝ) = ∑ j : Fin 3, β j := by
          have : (t : ℝ) = ((∑ j : Fin 3, mnat j : ℕ) : ℝ) + (k : ℝ) := by
            exact_mod_cast hk_eq.symm
          linarith
        have hk_lt3 : k < 3 := by
          exact_mod_cast (hk_cast ▸ hβ_lt3 : (k : ℝ) < (3 : ℕ))
        let z_rem : Fin 2 → ℤ := z - ∑ j : Fin 3, (mnat j : ℤ) • u j
        have hz_rem_eq : intCast z_rem = ∑ j : Fin 3, β j • intCast (u j) := by
          rw [intCast_sub, hz_eq, intCast_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intCast_zsmul, Int.cast_natCast, ← sub_smul]
        have hcomb : (∑ j : Fin 3, (mnat j : ℤ) • u j) + z_rem = z := by
          simp [z_rem]
        have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk012 with hk0 | hk1 | hk2
        · have hβ_sum0 : ∑ j : Fin 3, β j = 0 := by rw [← hk_cast, hk0, Nat.cast_zero]
          have hβ_zero : ∀ j : Fin 3, β j = 0 := fun j ↦
            (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hβ0 i).mp hβ_sum0 j (Finset.mem_univ j)
          have hz_rem0 : z_rem = 0 := intCast_injective (by
            rw [hz_rem_eq, intCast_zero]
            simp [hβ_zero])
          have hk_eq0 : ∑ j : Fin 3, mnat j + 0 = t := hk0 ▸ hk_eq
          have hsum0 : (∑ j : Fin 3, (mnat j : ℤ) • (![u₀, u₁, u₂] j)) +
              ∑ l : Fin 0, Fin.elim0 l = z := by
            simpa [u, hz_rem0] using hcomb
          exact pack_triangle_decomposition hk_eq0 Fin.elim0 (fun l ↦ Fin.elim0 l) hsum0
        · have hβ_sum1 : ∑ j : Fin 3, β j = 1 := by rw [← hk_cast, hk1, Nat.cast_one]
          have hz_rem_mem : intCast z_rem ∈
              convexHull ℝ ({intCast u₀, intCast u₁, intCast u₂} : Set (Fin 2 → ℝ)) := by
            rw [mem_convexHull_triple_iff]
            refine ⟨β, hβ0, hβ_sum1, ?_⟩
            rw [hz_rem_eq, Fin.sum_univ_three]
            simp [u, add_assoc]
          have hk_eq1 : ∑ j : Fin 3, mnat j + 1 = t := hk1 ▸ hk_eq
          have hsum1 : (∑ j : Fin 3, (mnat j : ℤ) • (![u₀, u₁, u₂] j)) +
              ∑ _ : Fin 1, z_rem = z := by
            simpa [u, Fin.sum_univ_one] using hcomb
          exact pack_triangle_decomposition hk_eq1 (fun _ ↦ z_rem) (fun _ ↦ hz_rem_mem) hsum1
        · have hβ_sum2 : ∑ j : Fin 3, β j = 2 := by rw [← hk_cast, hk2]; norm_num
          rw [Fin.sum_univ_three] at hβ_sum2
          have hβ_pos : ∀ j, 0 < β j := fun j ↦ match j with
            | 0 => by linarith [hβ1 0, hβ1 1, hβ1 2]
            | 1 => by linarith [hβ1 0, hβ1 1, hβ1 2]
            | 2 => by linarith [hβ1 0, hβ1 1, hβ1 2]
          let w' : Fin 2 → ℤ := u₀ + u₁ + u₂ - z_rem
          let γ : Fin 3 → ℝ := fun j ↦ 1 - β j
          have hγ_pos : ∀ j, 0 < γ j := fun j ↦ sub_pos.mpr (hβ1 j)
          have hγ_lt : ∀ j, γ j < 1 := fun j ↦ sub_lt_self 1 (hβ_pos j)
          have hγ_sum : γ 0 + γ 1 + γ 2 = 1 := by
            dsimp only [γ]
            linarith
          have hw'_cast : intCast w' =
              γ 0 • intCast u₀ + γ 1 • intCast u₁ + γ 2 • intCast u₂ := by
            simp only [w', γ, intCast_sub, intCast_add, hz_rem_eq, Fin.sum_univ_three, u,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_smul, one_smul]
            abel
          let θ : Fin 3 → ℝ := fun j ↦ β j / 2
          have hθ_pos : ∀ j, 0 < θ j := fun j ↦ half_pos (hβ_pos j)
          have hθ_sum : θ 0 + θ 1 + θ 2 = 1 := by
            dsimp only [θ]
            linarith
          have hz_rem_2 : intCast z_rem =
              (2 : ℝ) • (θ 0 • intCast u₀ + θ 1 • intCast u₁ + θ 2 • intCast u₂) := by
            rw [hz_rem_eq, Fin.sum_univ_three]
            simp only [u, θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              smul_add, smul_smul]
            have h2 : ∀ j, (2 : ℝ) * (β j / 2) = β j := fun j ↦ by ring
            simp only [h2, add_assoc]
          let s : ℝ := min (θ 0 / γ 0) (min (θ 1 / γ 1) (θ 2 / γ 2))
          have hs0 : s ≤ θ 0 / γ 0 := min_le_left _ _
          have hs1 : s ≤ θ 1 / γ 1 := (min_le_right _ _).trans (min_le_left _ _)
          have hs2 : s ≤ θ 2 / γ 2 := (min_le_right _ _).trans (min_le_right _ _)
          obtain ⟨p, hp_mem, hp_sum⟩ : ∃ p : Fin 2 → (Fin 2 → ℤ),
              (∀ l, intCast (p l) ∈
                convexHull ℝ ({intCast u₀, intCast u₁, intCast u₂} : Set (Fin 2 → ℝ))) ∧
                ∑ l, p l = z_rem := by
            rcases min_choice (θ 0 / γ 0) (min (θ 1 / γ 1) (θ 2 / γ 2)) with hs_eq0 | hs_eq12
            · have h01 : θ 0 / γ 0 ≤ θ 1 / γ 1 := hs_eq0 ▸ hs1
              have h02 : θ 0 / γ 0 ≤ θ 2 / γ 2 := hs_eq0 ▸ hs2
              exact decompose_k_two_subtriangle ih hdet hD_pos (hγ_pos 0) (hγ_lt 0)
                (hγ_pos 1) (hγ_pos 2) hγ_sum hw'_cast (hθ_pos 0) hθ_sum h01 h02 hz_rem_2
            · rcases min_choice (θ 1 / γ 1) (θ 2 / γ 2) with hs_eq1 | hs_eq2
              · have hs_eq : s = θ 1 / γ 1 := hs_eq12.trans hs_eq1
                have h12 : θ 1 / γ 1 ≤ θ 2 / γ 2 := hs_eq ▸ hs2
                have h10 : θ 1 / γ 1 ≤ θ 0 / γ 0 := hs_eq ▸ hs0
                have hcyc : latticeTriangleDet2 u₁ u₂ u₀ = D := by
                  rw [latticeTriangleDet2_cyc, hdet]
                have hγ_sum' : γ 1 + γ 2 + γ 0 = 1 := by linarith
                have hw'_cast' : intCast w' =
                    γ 1 • intCast u₁ + γ 2 • intCast u₂ + γ 0 • intCast u₀ := by
                  rw [hw'_cast]; abel
                have hθ_sum' : θ 1 + θ 2 + θ 0 = 1 := by linarith
                have hz_rem_2' : intCast z_rem =
                    (2 : ℝ) • (θ 1 • intCast u₁ + θ 2 • intCast u₂ + θ 0 • intCast u₀) := by
                  rw [hz_rem_2]; congr 1; abel
                obtain ⟨p, hp_mem, hp_sum⟩ := decompose_k_two_subtriangle ih hcyc hD_pos
                  (hγ_pos 1) (hγ_lt 1) (hγ_pos 2) (hγ_pos 0) hγ_sum' hw'_cast'
                  (hθ_pos 1) hθ_sum' h12 h10 hz_rem_2'
                exact ⟨p, fun l ↦ by simpa [set_triple_cyc] using hp_mem l, hp_sum⟩
              · have hs_eq : s = θ 2 / γ 2 := hs_eq12.trans hs_eq2
                have h20 : θ 2 / γ 2 ≤ θ 0 / γ 0 := hs_eq ▸ hs0
                have h21 : θ 2 / γ 2 ≤ θ 1 / γ 1 := hs_eq ▸ hs1
                have hcyc : latticeTriangleDet2 u₂ u₀ u₁ = D := by
                  rw [latticeTriangleDet2_cyc, latticeTriangleDet2_cyc, hdet]
                have hγ_sum' : γ 2 + γ 0 + γ 1 = 1 := by linarith
                have hw'_cast' : intCast w' =
                    γ 2 • intCast u₂ + γ 0 • intCast u₀ + γ 1 • intCast u₁ := by
                  rw [hw'_cast]; abel
                have hθ_sum' : θ 2 + θ 0 + θ 1 = 1 := by linarith
                have hz_rem_2' : intCast z_rem =
                    (2 : ℝ) • (θ 2 • intCast u₂ + θ 0 • intCast u₀ + θ 1 • intCast u₁) := by
                  rw [hz_rem_2]; congr 1; abel
                obtain ⟨p, hp_mem, hp_sum⟩ := decompose_k_two_subtriangle ih hcyc hD_pos
                  (hγ_pos 2) (hγ_lt 2) (hγ_pos 0) (hγ_pos 1) hγ_sum' hw'_cast'
                  (hθ_pos 2) hθ_sum' h20 h21 hz_rem_2'
                exact ⟨p, fun l ↦ by
                  have := hp_mem l
                  rw [set_triple_cyc, set_triple_cyc] at this
                  exact this, hp_sum⟩
          have hk_eq2 : ∑ j : Fin 3, mnat j + 2 = t := hk2 ▸ hk_eq
          have hsum2 : (∑ j : Fin 3, (mnat j : ℤ) • (![u₀, u₁, u₂] j)) +
              ∑ l : Fin 2, p l = z := by
            rw [hp_sum]
            exact hcomb
          exact pack_triangle_decomposition hk_eq2 p hp_mem hsum2
  exact hstrong _ v₀ v₁ v₂ rfl

/-- Every lattice polytope $P \subseteq \mathbb{R}^2$ has the integer decomposition property. -/
theorem hasIntegerDecomposition_of_fin_two {P : Set (Fin 2 → ℝ)} (hP : IsLatticePolytope P) :
    HasIntegerDecomposition P := by
  classical
  rw [isLatticePolytope_iff] at hP
  rcases hP with ⟨S, rfl⟩
  rw [hasIntegerDecomposition_iff_pos]
  intro t ht z hz
  rcases hz with ⟨x, hx, hzx⟩
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  rcases hx with ⟨T, hTS, hIndep, hxT⟩
  have hcard : T.card ≤ 3 := by
    have h1 := hIndep.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → (Fin 2 → ℝ)))) ≤
        Module.finrank ℝ (Fin 2 → ℝ) := Submodule.finrank_le _
    rw [Fintype.card_coe] at h1
    rw [Module.finrank_fin_fun] at h2
    omega
  have hne : T.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.coe_empty, convexHull_empty] at hxT
    exact hxT
  have hsubP : convexHull ℝ (T : Set (Fin 2 → ℝ)) ⊆
      convexHull ℝ (intCast '' (S : Set (Fin 2 → ℤ))) := convexHull_mono hTS
  have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr hne
  have hcases : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  rcases hcases with hc1 | hc2 | hc3
  · rcases Finset.card_eq_one.mp hc1 with ⟨a, rfl⟩
    have ha_mem : a ∈ intCast '' (S : Set (Fin 2 → ℤ)) := hTS (by simp)
    rcases ha_mem with ⟨u₀, _, rfl⟩
    have hz_sing : intCast z ∈ (t : ℝ) • ({intCast u₀} : Set (Fin 2 → ℝ)) := by
      refine ⟨x, ?_, hzx⟩
      simpa using hxT
    obtain ⟨v, hv_mem, hv_sum⟩ :=
      hasIntegerDecomposition_iff.mp (hasIntegerDecomposition_singleton_intCast u₀) t z hz_sing
    refine ⟨v, fun i ↦ hsubP ?_, hv_sum⟩
    simpa using hv_mem i
  · rcases Finset.card_eq_two.mp hc2 with ⟨a, b, _, rfl⟩
    have ha_mem : a ∈ intCast '' (S : Set (Fin 2 → ℤ)) := hTS (by simp)
    have hb_mem : b ∈ intCast '' (S : Set (Fin 2 → ℤ)) := hTS (by simp)
    rcases ha_mem with ⟨u₀, _, rfl⟩
    rcases hb_mem with ⟨u₁, _, rfl⟩
    have hz_seg : intCast z ∈
        (t : ℝ) • convexHull ℝ ({intCast u₀, intCast u₁} : Set (Fin 2 → ℝ)) :=
      ⟨x, by simpa using hxT, hzx⟩
    obtain ⟨v, hv_mem, hv_sum⟩ :=
      hasIntegerDecomposition_iff.mp (hasIntegerDecomposition_segment_intCast u₀ u₁) t z hz_seg
    refine ⟨v, fun i ↦ hsubP ?_, hv_sum⟩
    simpa using hv_mem i
  · rcases Finset.card_eq_three.mp hc3 with ⟨a, b, c, _, _, _, rfl⟩
    have ha_mem : a ∈ intCast '' (S : Set (Fin 2 → ℤ)) := hTS (by simp)
    have hb_mem : b ∈ intCast '' (S : Set (Fin 2 → ℤ)) := hTS (by simp)
    have hc_mem : c ∈ intCast '' (S : Set (Fin 2 → ℤ)) := hTS (by simp)
    rcases ha_mem with ⟨u₀, _, rfl⟩
    rcases hb_mem with ⟨u₁, _, rfl⟩
    rcases hc_mem with ⟨u₂, _, rfl⟩
    have hz_tri : intCast z ∈
        (t : ℝ) • convexHull ℝ ({intCast u₀, intCast u₁, intCast u₂} : Set (Fin 2 → ℝ)) :=
      ⟨x, by simpa using hxT, hzx⟩
    obtain ⟨v, hv_mem, hv_sum⟩ :=
      hasIntegerDecomposition_iff.mp
        (hasIntegerDecomposition_latticeTriangle_fin_two u₀ u₁ u₂) t z hz_tri
    refine ⟨v, fun i ↦ hsubP ?_, hv_sum⟩
    simpa using hv_mem i

/-- Every lattice polytope $P \subseteq \mathbb{R}^3$ contained in a constant-coordinate-sum
hyperplane $\sum_{i=0}^2 x_i = d$ has the integer decomposition property. -/
theorem hasIntegerDecomposition_of_sum_eq_const_fin_three {P : Set (Fin 3 → ℝ)}
    (hP : IsLatticePolytope P) (d : ℝ) (hd : ∀ x ∈ P, ∑ i, x i = d) :
    HasIntegerDecomposition P := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact hasIntegerDecomposition_empty
  · have hc_ex : ∃ c : ℤ, d = (c : ℝ) := by
      rcases isLatticePolytope_iff.mp hP with ⟨S, rfl⟩
      have hS : S.Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.coe_empty, Set.image_empty,
          convexHull_empty] at hne
        exact hne.ne_empty rfl
      rcases hS with ⟨z₀, hz₀⟩
      have hz₀P : intCast z₀ ∈ convexHull ℝ (intCast '' (S : Set (Fin 3 → ℤ))) :=
        subset_convexHull ℝ _ ⟨z₀, hz₀, rfl⟩
      refine ⟨∑ i : Fin 3, z₀ i, ?_⟩
      have hsum := (hd _ hz₀P).symm
      simpa [intCast_apply] using hsum
    rcases hc_ex with ⟨c, rfl⟩
    let Umat : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]]
    let Vmat : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, -1, 1]]
    have hUV : Umat * Vmat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Umat, Vmat, Matrix.mul_apply, Fin.sum_univ_three]
    have hVU : Vmat * Umat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Umat, Vmat, Matrix.mul_apply, Fin.sum_univ_three]
    let U : Matrix.GeneralLinearGroup (Fin 3) ℤ := ⟨Umat, Vmat, hUV, hVU⟩
    let f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ) := matrixAffineEquiv U 0
    have hf_unimod : IsUnimodularAffineEquiv f :=
      isUnimodularAffineEquiv_matrixAffineEquiv U 0
    have hf_coord : ∀ x : Fin 3 → ℝ,
        f x 0 = x 0 ∧ f x 1 = x 1 ∧ f x 2 = ∑ i : Fin 3, x i := fun x ↦ by
      have hf_apply : f x = (Umat.map (Int.cast : ℤ → ℝ)) *ᵥ x := by
        simp [f, matrixAffineEquiv_apply, U, intCast_zero]
      rw [hf_apply]
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Umat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    let proj : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun y i ↦ y i.castSucc
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let Q : Set (Fin 2 → ℝ) := proj '' (f '' P)
    have hP'_lat : IsLatticePolytope (f '' P) := hP.image_affineEquiv hf_unimod
    have hQ_lat : IsLatticePolytope Q := by
      rcases isLatticePolytope_iff.mp hP'_lat with ⟨S', hS'⟩
      refine isLatticePolytope_iff.mpr ⟨S'.image fun z i ↦ z i.castSucc, ?_⟩
      change proj '' (f '' P) = _
      rw [hS', proj.image_convexHull]
      congr 1
      ext y
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨fun i ↦ z i.castSucc, ⟨z, hz, rfl⟩, funext fun i ↦ by simp [proj, intCast_apply]⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨intCast z, ⟨z, hz, rfl⟩, funext fun i ↦ by simp [proj, intCast_apply]⟩
    have hQ_idp : HasIntegerDecomposition Q := hasIntegerDecomposition_of_fin_two hQ_lat
    let e : Option (Fin 2) ≃ Fin 3 :=
      { toFun := fun o ↦ match o with | none => 2 | some j => j.castSucc
        invFun := ![some 0, some 1, none]
        left_inv := fun o ↦ by
          rcases o with _ | j
          · rfl
          · fin_cases j <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    have h_eq : f '' P = reindexPolytope e (constCoordPolytope Q c) := by
      ext y
      rw [mem_reindexPolytope, mem_constCoordPolytope]
      constructor
      · rintro ⟨x, hxP, rfl⟩
        refine ⟨⟨f x, ⟨x, hxP, rfl⟩, rfl⟩, ?_⟩
        change f x (e none) = (c : ℝ)
        have he0 : e none = 2 := rfl
        rw [he0, (hf_coord x).2.2]
        exact hd x hxP
      · rintro ⟨⟨y', ⟨x, hxP, rfl⟩, hy'⟩, hy_none⟩
        have he0 : e none = 2 := rfl
        have hy2 : y 2 = (c : ℝ) := by simpa [he0] using hy_none
        have hfx2 : f x 2 = (c : ℝ) := (hf_coord x).2.2.trans (hd x hxP)
        have h0 : f x 0 = y 0 := by simpa [proj, e] using congrFun hy' 0
        have h1 : f x 1 = y 1 := by simpa [proj, e] using congrFun hy' 1
        have hfx_eq : f x = y := by
          ext i
          fin_cases i
          · exact h0
          · exact h1
          · exact hfx2.trans hy2.symm
        exact ⟨x, hxP, hfx_eq⟩
    have h_fP_idp : HasIntegerDecomposition (f '' P) := by
      rw [h_eq]
      exact (hQ_idp.constCoordPolytope c).reindexPolytope e
    have h_symm_unimod : IsUnimodularAffineEquiv f.symm := by
      rw [isUnimodularAffineEquiv_iff] at hf_unimod ⊢
      exact ⟨hf_unimod.2, hf_unimod.1⟩
    have hP_eq : f.symm '' (f '' P) = P := by
      ext x
      simp only [Set.mem_image, exists_exists_and_eq_and, AffineEquiv.symm_apply_apply,
        exists_eq_right]
    rw [← hP_eq]
    exact h_fP_idp.image_affineEquiv h_symm_unimod

/-! ### Examples -/

/-- The dilated $2$-simplex $\mathrm{conv}\{(0, 0), (2, 0), (0, 2)\} \subseteq \mathbb{R}^2$ has
the integer decomposition property. -/
theorem hasIntegerDecomposition_dilatedUnitSimplex_two :
    HasIntegerDecomposition
      (convexHull ℝ ({intCast ![0, 0], intCast ![2, 0], intCast ![0, 2]} : Set (Fin 2 → ℝ))) :=
  hasIntegerDecomposition_latticeTriangle_fin_two ![0, 0] ![2, 0] ![0, 2]

/-- The dilated $2$-simplex $\mathrm{conv}\{(0, 0), (2, 0), (0, 2)\} \subseteq \mathbb{R}^2$
contains the non-vertex lattice point $(1, 0)$ and hence is not an empty lattice polytope. -/
theorem not_isEmptyLatticePolytope_dilatedUnitSimplex_two :
    ¬ IsEmptyLatticePolytope
      (convexHull ℝ ({intCast ![0, 0], intCast ![2, 0], intCast ![0, 2]} : Set (Fin 2 → ℝ))) := by
  intro ⟨_, hExt⟩
  have h10_mem : intCast (![1, 0] : Fin 2 → ℤ) ∈
      convexHull ℝ ({intCast ![0, 0], intCast ![2, 0], intCast ![0, 2]} : Set (Fin 2 → ℝ)) := by
    rw [mem_convexHull_triple_iff]
    refine ⟨![1 / 2, 1 / 2, 0], fun j ↦ by fin_cases j <;> norm_num,
      by simp [Fin.sum_univ_three]; norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num [intCast_apply]
  have h10_seg : intCast (![1, 0] : Fin 2 → ℤ) ∈
      openSegment ℝ (intCast (![0, 0] : Fin 2 → ℤ)) (intCast (![2, 0] : Fin 2 → ℤ)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num [intCast_apply]
  have h00_mem : intCast (![0, 0] : Fin 2 → ℤ) ∈
      convexHull ℝ ({intCast ![0, 0], intCast ![2, 0], intCast ![0, 2]} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have h20_mem : intCast (![2, 0] : Fin 2 → ℤ) ∈
      convexHull ℝ ({intCast ![0, 0], intCast ![2, 0], intCast ![0, 2]} : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have h00_eq := (mem_extremePoints_iff_left.mp (hExt ![1, 0] h10_mem)).2
    _ h00_mem _ h20_mem h10_seg
  have h0_eq : (0 : ℝ) = 1 := by
    simpa [intCast_apply] using congrFun h00_eq 0
  norm_num at h0_eq

/-- The standard $2$-simplex $\mathrm{conv}\{e_0, e_1, e_2\} \subseteq \mathbb{R}^3$ has the
integer decomposition property. -/
theorem hasIntegerDecomposition_standardTriangle_fin_three :
    HasIntegerDecomposition
      (convexHull ℝ
        ({intCast ![1, 0, 0], intCast ![0, 1, 0], intCast ![0, 0, 1]} : Set (Fin 3 → ℝ))) := by
  have hlat : IsLatticePolytope
      (convexHull ℝ
        ({intCast ![1, 0, 0], intCast ![0, 1, 0], intCast ![0, 0, 1]} : Set (Fin 3 → ℝ))) := by
    refine isLatticePolytope_iff.mpr ⟨{![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}, ?_⟩
    congr 1
    ext x
    simp
  refine hasIntegerDecomposition_of_sum_eq_const_fin_three hlat 1 ?_
  intro x hx
  have hconv : Convex ℝ {y : Fin 3 → ℝ | ∑ i, y i = 1} := by
    intro u hu v hv a b _ _ hab
    change ∑ i, (a • u + b • v) i = 1
    have hu' : ∑ i, u i = 1 := hu
    have hv' : ∑ i, v i = 1 := hv
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hu', hv', mul_one]
    exact hab
  refine convexHull_min ?_ hconv hx
  rintro y (rfl | rfl | rfl) <;> norm_num [Fin.sum_univ_three, intCast_apply]

end LatticePolytope
