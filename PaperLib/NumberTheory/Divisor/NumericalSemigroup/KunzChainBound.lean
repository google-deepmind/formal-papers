module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation

/-!
# Transfer-Matrix Chain Bounds for Kunz Reflection Pairs

This module establishes the finite-state transfer-matrix bounds along stride-`a₁` residue chains
for Kunz reflection pairs in conductor-multiplicity ratios `D ∈ {3, 4}`. Using four-step rational
sub-eigenvector dominance and `120`-th power rational certificates at base `323 / 200 < φ`, we
prove that the rescaled pair-chain partition function `(z⁻¹)^g * Z_A(z) * Z_B(z)` (`z = 3 / 5`
when `D = 3` and `9 g ≤ 20 m`, and `z = 5 / 8` when `20 m ≤ 9 g` or `D = 4`) is uniformly bounded
by `8 * (323 / 200)^g`.

## Main definitions

- `PaperLib.AddSubmonoid.kunzPairChainSetA`: admissible Type-A reflection-pair tuples on `Fin P₁`
  with stride-`a₁` Kunz subadditivity and head positivity constraints below `a₁`.
- `PaperLib.AddSubmonoid.kunzPairChainSetB`: admissible Type-B reflection-pair tuples on `Fin P₂`
  with stride-`a₁` Kunz subadditivity and head positivity constraints below `a₁`.

## Main results

- `PaperLib.AddSubmonoid.prod_kunzPairChain_D3_hi_le`,
  `PaperLib.AddSubmonoid.prod_kunzPairChain_D3_lo_le`,
  `PaperLib.AddSubmonoid.prod_kunzPairChain_D4_le`:
  uniform `8 * (323 / 200)^g` bounds across all three `(D, z)` regimes.

## References

- E. Kunz, *Über die Klassifikation numerischer Halbgruppen*, Regensburger Mathematische Schriften
  **11**, Universität Regensburg, 1987.
- A. Zhai, *Fibonacci-like growth of numerical semigroups of a given genus*, Semigroup Forum **86**
  (2013), no. 3, 634–662.
* Sogol Cyrusian, Nathan Kaplan, *Ordinarization numbers of numerical semigroups*,
  arXiv:2506.10222 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.AddSubmonoid

section GenericChainFactorization

/-- Admissible Type-A reflection-pair configurations on `Fin ((r₀ - 1) / 2)` for Frobenius residue
`r₀`, quotient `D`, and minimal zero-coordinate residue `a₁`. -/
def kunzPairChainSetA (D r₀ a₁ : ℕ) :
    Finset (Fin ((r₀ - 1) / 2) → Fin (D + 1) × Fin (D + 1)) :=
  (Fintype.piFinset fun _ : Fin ((r₀ - 1) / 2) ↦
    (Finset.univ : Finset (Fin (D + 1) × Fin (D + 1)))).filter
    (fun f ↦
      (∀ k : Fin ((r₀ - 1) / 2), D - 1 ≤ (f k).1.val + (f k).2.val) ∧
      (∀ k : Fin ((r₀ - 1) / 2), k.val + 1 = a₁ → (f k).1.val = 0) ∧
      (∀ k : Fin ((r₀ - 1) / 2), k.val + 1 < a₁ → 1 ≤ (f k).1.val) ∧
      (∀ k : Fin ((r₀ - 1) / 2), k.val + 1 < a₁ → r₀ - (k.val + 1) < a₁ → 1 ≤ (f k).2.val) ∧
      (∀ k k' : Fin ((r₀ - 1) / 2), k'.val = k.val + a₁ →
        (f k').1.val ≤ (f k).1.val + 1 ∧ (f k).2.val ≤ (f k').2.val + 1))

/-- Admissible Type-B reflection-pair configurations on `Fin ((m - 1 - r₀) / 2)` for multiplicity
`m`, Frobenius residue `r₀`, quotient `D`, and minimal zero-coordinate residue `a₁`. -/
def kunzPairChainSetB (D m r₀ a₁ : ℕ) :
    Finset (Fin ((m - 1 - r₀) / 2) → Fin D × Fin D) :=
  (Fintype.piFinset fun _ : Fin ((m - 1 - r₀) / 2) ↦
    (Finset.univ : Finset (Fin D × Fin D))).filter
    (fun f ↦
      (∀ k : Fin ((m - 1 - r₀) / 2), D - 2 ≤ (f k).1.val + (f k).2.val) ∧
      (∀ k : Fin ((m - 1 - r₀) / 2), r₀ + k.val + 1 < a₁ → 1 ≤ (f k).1.val) ∧
      (∀ k k' : Fin ((m - 1 - r₀) / 2), k'.val = k.val + a₁ →
        (f k').1.val ≤ (f k).1.val + 1 ∧ (f k).2.val ≤ (f k').2.val + 1))

/-- Membership criterion for `kunzPairChainSetA`. -/
theorem mem_kunzPairChainSetA {D r₀ a₁ : ℕ}
    {f : Fin ((r₀ - 1) / 2) → Fin (D + 1) × Fin (D + 1)} :
    f ∈ kunzPairChainSetA D r₀ a₁ ↔
      (∀ k : Fin ((r₀ - 1) / 2), D - 1 ≤ (f k).1.val + (f k).2.val) ∧
      (∀ k : Fin ((r₀ - 1) / 2), k.val + 1 = a₁ → (f k).1.val = 0) ∧
      (∀ k : Fin ((r₀ - 1) / 2), k.val + 1 < a₁ → 1 ≤ (f k).1.val) ∧
      (∀ k : Fin ((r₀ - 1) / 2), k.val + 1 < a₁ → r₀ - (k.val + 1) < a₁ → 1 ≤ (f k).2.val) ∧
      (∀ k k' : Fin ((r₀ - 1) / 2), k'.val = k.val + a₁ →
        (f k').1.val ≤ (f k).1.val + 1 ∧ (f k).2.val ≤ (f k').2.val + 1) := by
  simp [kunzPairChainSetA]

/-- Membership criterion for `kunzPairChainSetB`. -/
theorem mem_kunzPairChainSetB {D m r₀ a₁ : ℕ}
    {f : Fin ((m - 1 - r₀) / 2) → Fin D × Fin D} :
    f ∈ kunzPairChainSetB D m r₀ a₁ ↔
      (∀ k : Fin ((m - 1 - r₀) / 2), D - 2 ≤ (f k).1.val + (f k).2.val) ∧
      (∀ k : Fin ((m - 1 - r₀) / 2), r₀ + k.val + 1 < a₁ → 1 ≤ (f k).1.val) ∧
      (∀ k k' : Fin ((m - 1 - r₀) / 2), k'.val = k.val + a₁ →
        (f k').1.val ≤ (f k).1.val + 1 ∧ (f k).2.val ≤ (f k').2.val + 1) := by
  simp [kunzPairChainSetB]

private def gridStep {M : ℕ} (sum_lb : ℕ) (z : ℝ) (v : Fin M → Fin M → ℝ) (qx qy : Fin M) : ℝ :=
  if sum_lb ≤ qx.val + qy.val then
    z ^ (2 + qx.val + qy.val) *
      ∑ px : Fin M, ∑ py : Fin M,
        if sum_lb ≤ px.val + py.val ∧ qx.val ≤ px.val + 1 ∧ py.val ≤ qy.val + 1 then v px py else 0
  else 0

private def iterGridStep {M : ℕ} (sum_lb : ℕ) (z : ℝ) :
    ℕ → (Fin M → Fin M → ℝ) → (Fin M → Fin M → ℝ)
  | 0, v => v
  | n + 1, v => gridStep sum_lb z (iterGridStep sum_lb z n v)

private theorem gridStep_mono {M : ℕ} (sum_lb : ℕ) {z : ℝ} (hz : 0 ≤ z)
    {v w : Fin M → Fin M → ℝ} (hvw : ∀ x y, v x y ≤ w x y) (qx qy : Fin M) :
    gridStep sum_lb z v qx qy ≤ gridStep sum_lb z w qx qy := by
  dsimp only [gridStep]
  split_ifs
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun px _ ↦
      Finset.sum_le_sum fun py _ ↦ ?_) (pow_nonneg hz _)
    split_ifs
    · exact hvw px py
    · exact le_rfl
  · exact le_rfl

private theorem gridStep_const_mul {M : ℕ} (sum_lb : ℕ) (z c : ℝ) (v : Fin M → Fin M → ℝ)
    (qx qy : Fin M) :
    gridStep sum_lb z (fun x y ↦ c * v x y) qx qy = c * gridStep sum_lb z v qx qy := by
  dsimp only [gridStep]
  split_ifs
  · have hsum : (∑ px : Fin M, ∑ py : Fin M,
        if sum_lb ≤ px.val + py.val ∧ qx.val ≤ px.val + 1 ∧
          py.val ≤ qy.val + 1 then c * v px py else 0) =
        c * ∑ px : Fin M, ∑ py : Fin M,
          if sum_lb ≤ px.val + py.val ∧ qx.val ≤ px.val + 1 ∧
            py.val ≤ qy.val + 1 then v px py else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun px _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun py _ ↦ ?_
      split_ifs
      · rfl
      · rw [mul_zero]
    rw [hsum]
    ring
  · rw [mul_zero]

private theorem iterGridStep_dom_u {M : ℕ} (sum_lb : ℕ) {z l : ℝ} (hz : 0 ≤ z) (hl : 0 ≤ l)
    {v u : Fin M → Fin M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ x y, v x y ≤ C * u x y)
    (hu_eig : ∀ x y, gridStep sum_lb z u x y ≤ l * u x y) :
    ∀ (k : ℕ) (x y : Fin M), iterGridStep sum_lb z k v x y ≤ C * l ^ k * u x y
  | 0, x, y => by
    simp only [iterGridStep, pow_zero, mul_one]
    exact hdom x y
  | k + 1, x, y => by
    dsimp only [iterGridStep]
    calc
      gridStep sum_lb z (iterGridStep sum_lb z k v) x y
          ≤ gridStep sum_lb z (fun px py ↦ C * l ^ k * u px py) x y :=
            gridStep_mono sum_lb hz (iterGridStep_dom_u sum_lb hz hl hC hdom hu_eig k) x y
      _ = C * l ^ k * gridStep sum_lb z u x y := gridStep_const_mul sum_lb z (C * l ^ k) u x y
      _ ≤ C * l ^ k * (l * u x y) :=
            mul_le_mul_of_nonneg_left (hu_eig x y) (mul_nonneg hC (pow_nonneg hl k))
      _ = C * l ^ (k + 1) * u x y := by ring

private theorem iterGridStep_sum_le_of_midpoint {M : ℕ} (sum_lb : ℕ) {z l wH KH sum_u : ℝ}
    {v₀ v₂ u : Fin M → Fin M → ℝ}
    (hcert : 0 ≤ z ∧ 0 ≤ l ∧ 0 ≤ wH ∧ 0 ≤ KH ∧ 0 < sum_u ∧
      (∑ x : Fin M, ∑ y : Fin M, u x y = sum_u) ∧
      (∀ x y, gridStep sum_lb z u x y ≤ l * u x y) ∧
      (∑ x : Fin M, ∑ y : Fin M, v₀ x y ≤ wH) ∧
      (∑ x : Fin M, ∑ y : Fin M, gridStep sum_lb z v₀ x y ≤ wH * KH * l ^ 1) ∧
      (∀ x y, gridStep sum_lb z (gridStep sum_lb z v₀) x y ≤ v₂ x y) ∧
      (∑ x : Fin M, ∑ y : Fin M, v₂ x y ≤ wH * KH * l ^ 2) ∧
      (∑ x : Fin M, ∑ y : Fin M, gridStep sum_lb z v₂ x y ≤ wH * KH * l ^ 3) ∧
      (∀ x y, gridStep sum_lb z (gridStep sum_lb z v₂) x y * sum_u ≤ wH * KH * l ^ 4 * u x y)) :
    ∀ n : ℕ, ∑ x : Fin M, ∑ y : Fin M, iterGridStep sum_lb z n v₀ x y ≤
      if n = 0 then wH else wH * KH * l ^ n := by
  rcases hcert with ⟨hz, hl, hwH, hKH, hsum_u_pos, hsum_u, hu_eig, hs0, hs1, hv2, hs2, hs3, hv4⟩
  have step2 : ∀ x y, iterGridStep sum_lb z 2 v₀ x y ≤ v₂ x y := hv2
  have step3 : ∀ x y, iterGridStep sum_lb z 3 v₀ x y ≤ gridStep sum_lb z v₂ x y :=
    gridStep_mono sum_lb hz step2
  have step4 : ∀ x y, iterGridStep sum_lb z 4 v₀ x y ≤ (wH * KH * l ^ 4 / sum_u) * u x y := by
    intro x y
    have hle : iterGridStep sum_lb z 4 v₀ x y ≤ gridStep sum_lb z (gridStep sum_lb z v₂) x y :=
      gridStep_mono sum_lb hz step3 x y
    refine hle.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hsum_u_pos]
    exact hv4 x y
  intro n
  rcases n with _ | _ | _ | _ | m
  · simp only [↓reduceIte, iterGridStep]
    exact hs0
  · simp only [Nat.succ_ne_zero, ↓reduceIte, iterGridStep]
    exact hs1
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ step2 x y).trans hs2
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ step3 x y).trans hs3
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hiter_eq : ∀ k x y, iterGridStep sum_lb z (k + 4) v₀ x y =
        iterGridStep sum_lb z k (iterGridStep sum_lb z 4 v₀) x y := by
      intro k
      induction k with
      | zero =>
        intro _ _
        rfl
      | succ k ih =>
        intro x y
        dsimp only [Nat.succ_add, iterGridStep]
        congr 1
        funext px py
        exact ih px py
    have hC : 0 ≤ wH * KH * l ^ 4 / sum_u :=
      div_nonneg (mul_nonneg (mul_nonneg hwH hKH) (pow_nonneg hl 4)) hsum_u_pos.le
    have hdom_m := iterGridStep_dom_u sum_lb hz hl hC step4 hu_eig m
    calc
      ∑ x : Fin M, ∑ y : Fin M, iterGridStep sum_lb z (m + 4) v₀ x y
          ≤ ∑ x : Fin M, ∑ y : Fin M, (wH * KH * l ^ 4 / sum_u * l ^ m * u x y) := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
            rw [hiter_eq m x y]
            exact hdom_m x y
      _ = (wH * KH * l ^ 4 / sum_u * l ^ m) * ∑ x : Fin M, ∑ y : Fin M, u x y := by
            simp_rw [← Finset.mul_sum]
      _ = wH * KH * l ^ (m + 4) := by
            rw [hsum_u]
            have hne : sum_u ≠ 0 := hsum_u_pos.ne'
            field_simp
            ring

private theorem iterGridStep_sum_le_of_zero_step {M : ℕ} (sum_lb : ℕ) {z l C sum_u : ℝ}
    {v₀ u : Fin M → Fin M → ℝ}
    (hcert : 0 ≤ z ∧ 0 ≤ l ∧ 0 ≤ C ∧ 0 < sum_u ∧
      (∑ x : Fin M, ∑ y : Fin M, u x y = sum_u) ∧
      (∀ x y, gridStep sum_lb z u x y ≤ l * u x y) ∧
      (∀ x y, v₀ x y * sum_u ≤ C * u x y)) (n : ℕ) :
    ∑ x : Fin M, ∑ y : Fin M, iterGridStep sum_lb z n v₀ x y ≤ C * l ^ n := by
  rcases hcert with ⟨hz, hl, hC, hsum_u_pos, hsum_u, hu_eig, hv0⟩
  have hdom0 : ∀ x y, v₀ x y ≤ (C / sum_u) * u x y := fun x y ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsum_u_pos]
    exact hv0 x y
  have hdom_n := iterGridStep_dom_u sum_lb hz hl (div_nonneg hC hsum_u_pos.le) hdom0 hu_eig n
  calc
    ∑ x : Fin M, ∑ y : Fin M, iterGridStep sum_lb z n v₀ x y
        ≤ ∑ x : Fin M, ∑ y : Fin M, (C / sum_u * l ^ n * u x y) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hdom_n x y
    _ = (C / sum_u * l ^ n) * ∑ x : Fin M, ∑ y : Fin M, u x y := by
          simp_rw [← Finset.mul_sum]
    _ = C * l ^ n := by
          rw [hsum_u]
          have hne : sum_u ≠ 0 := hsum_u_pos.ne'
          field_simp

private def oneChainFinset {M : ℕ} (sum_lb : ℕ) (H : Fin M → Fin M → Prop)
    [∀ x y, Decidable (H x y)] (n : ℕ) : Finset (Fin (n + 1) → Fin M × Fin M) :=
  (Fintype.piFinset fun _ : Fin (n + 1) ↦ (Finset.univ : Finset (Fin M × Fin M))).filter
    (fun g ↦
      H (g 0).1 (g 0).2 ∧
      (∀ t : Fin (n + 1), sum_lb ≤ (g t).1.val + (g t).2.val) ∧
      (∀ t : Fin n, (g t.succ).1.val ≤ (g t.castSucc).1.val + 1 ∧
        (g t.castSucc).2.val ≤ (g t.succ).2.val + 1))

private theorem sum_oneChainFinset_end_eq {M : ℕ} (sum_lb : ℕ) (z : ℝ)
    (H : Fin M → Fin M → Prop) [∀ x y, Decidable (H x y)] :
    ∀ (n : ℕ) (q : Fin M × Fin M),
      ∑ g ∈ (oneChainFinset sum_lb H n).filter (fun g ↦ g (Fin.last n) = q),
        ∏ t : Fin (n + 1), z ^ (2 + (g t).1.val + (g t).2.val) =
        iterGridStep sum_lb z n
          (fun x y ↦ if sum_lb ≤ x.val + y.val ∧ H x y then z ^ (2 + x.val + y.val) else 0) q.1 q.2
  | 0, q => by
    dsimp only [iterGridStep]
    by_cases hok : sum_lb ≤ q.1.val + q.2.val ∧ H q.1 q.2
    · rw [ite_eq_left hok]
      have hsing : (oneChainFinset sum_lb H 0).filter (fun g ↦ g (Fin.last 0) = q) =
          {fun _ ↦ q} := by
        ext g
        simp only [oneChainFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ,
          implies_true, true_and, IsEmpty.forall_iff, and_true, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hlast⟩
          funext t
          rw [Fin.eq_zero t]
          exact hlast
        · rintro rfl
          exact ⟨⟨hok.2, fun _ ↦ hok.1⟩, rfl⟩
      rw [hsing, Finset.sum_singleton, Fin.prod_univ_one]
    · rw [ite_eq_right hok]
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      rw [oneChainFinset, Finset.mem_filter, Finset.mem_filter] at hg
      have hg0 : g 0 = q := hg.2
      have h1 := hg.1.2.1
      have h2 := hg.1.2.2.1 0
      rw [hg0] at h1 h2
      exact (hok ⟨h2, h1⟩).elim
  | n + 1, q => by
    dsimp only [iterGridStep, gridStep]
    by_cases hq : sum_lb ≤ q.1.val + q.2.val
    · rw [ite_eq_left hq]
      set S_cur := (oneChainFinset sum_lb H (n + 1)).filter (fun g ↦ g (Fin.last (n + 1)) = q)
      set S_prev := (oneChainFinset sum_lb H n).filter
        (fun g' ↦ q.1.val ≤ (g' (Fin.last n)).1.val + 1 ∧ (g' (Fin.last n)).2.val ≤ q.2.val + 1)
      have hbij : ∑ g ∈ S_cur, ∏ t : Fin (n + 2), z ^ (2 + (g t).1.val + (g t).2.val) =
          z ^ (2 + q.1.val + q.2.val) *
            ∑ g' ∈ S_prev, ∏ t : Fin (n + 1), z ^ (2 + (g' t).1.val + (g' t).2.val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun g _ ↦ Fin.init g) ?_ ?_ ?_ ?_
        · intro g hg
          rw [Finset.mem_filter, oneChainFinset, Finset.mem_filter] at hg
          rw [Finset.mem_filter, oneChainFinset, Finset.mem_filter, Fintype.mem_piFinset]
          have hinit0 : Fin.init g 0 = g 0 := rfl
          have hstep_last := hg.1.2.2.2 (Fin.last n)
          have hsucc_last : (Fin.last n).succ = Fin.last (n + 1) := rfl
          rw [hsucc_last, hg.2] at hstep_last
          refine ⟨⟨fun _ ↦ Finset.mem_univ _, hinit0.symm ▸ hg.1.2.1,
            fun t ↦ hg.1.2.2.1 t.castSucc, fun t ↦ ?_⟩, hstep_last⟩
          exact hg.1.2.2.2 t.castSucc
        · intro g₁ hg₁ g₂ hg₂ heq
          rw [Finset.mem_filter] at hg₁ hg₂
          funext t
          rcases Fin.eq_castSucc_or_eq_last t with ⟨i, rfl⟩ | rfl
          · exact congr_fun heq i
          · exact hg₁.2.trans hg₂.2.symm
        · intro g' hg'
          rw [Finset.mem_filter, oneChainFinset, Finset.mem_filter] at hg'
          let g : Fin (n + 2) → Fin M × Fin M := Fin.snoc g' q
          refine ⟨g, ?_, by
            dsimp only [g]
            exact Fin.init_snoc (α := fun _ ↦ Fin M × Fin M) q g'⟩
          rw [Finset.mem_filter, oneChainFinset, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨⟨fun _ ↦ Finset.mem_univ _, ?_, ?_, ?_⟩,
            Fin.snoc_last (α := fun _ ↦ Fin M × Fin M) q g'⟩
          · have hg0 : g (0 : Fin (n + 1)).castSucc = g' 0 :=
              Fin.snoc_castSucc (α := fun _ ↦ Fin M × Fin M) q g' 0
            have h0eq : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
            rw [h0eq, hg0]
            exact hg'.1.2.1
          · intro t
            rcases Fin.eq_castSucc_or_eq_last t with ⟨i, rfl⟩ | rfl
            · dsimp only [g]
              rw [Fin.snoc_castSucc]
              exact hg'.1.2.2.1 i
            · dsimp only [g]
              rw [Fin.snoc_last]
              exact hq
          · intro t
            dsimp only [g]
            rcases Fin.eq_castSucc_or_eq_last t with ⟨i, rfl⟩ | rfl
            · have hcs : i.castSucc.succ = i.succ.castSucc := rfl
              rw [Fin.snoc_castSucc, hcs, Fin.snoc_castSucc]
              exact hg'.1.2.2.2 i
            · have hls : (Fin.last n).succ = Fin.last (n + 1) := rfl
              rw [Fin.snoc_castSucc, hls, Fin.snoc_last]
              exact hg'.2
        · intro g hg
          rw [Finset.mem_filter] at hg
          rw [Fin.prod_univ_castSucc, hg.2, mul_comm]
          rfl
      rw [hbij]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun g' ↦ g' (Fin.last n)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun px _ ↦ Finset.sum_congr rfl fun py _ ↦ ?_
      by_cases hp_ok : sum_lb ≤ px.val + py.val ∧ q.1.val ≤ px.val + 1 ∧ py.val ≤ q.2.val + 1
      · rw [ite_eq_left hp_ok, ← sum_oneChainFinset_end_eq sum_lb z H n (px, py)]
        congr 1
        ext g'
        simp only [S_prev, Finset.mem_filter]
        refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
        rw [h.2]
        exact ⟨hp_ok.2.1, hp_ok.2.2⟩
      · rw [ite_eq_right hp_ok]
        refine Finset.sum_eq_zero fun g' hg' ↦ ?_
        rw [Finset.mem_filter] at hg'
        have hmem := hg'.1
        rw [Finset.mem_filter, oneChainFinset, Finset.mem_filter] at hmem
        have hlb := hmem.1.2.2.1 (Fin.last n)
        have hst := hmem.2
        rw [hg'.2] at hlb hst
        exact (hp_ok ⟨hlb, hst.1, hst.2⟩).elim
    · rw [ite_eq_right hq]
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      rw [Finset.mem_filter, oneChainFinset, Finset.mem_filter] at hg
      have hlb := hg.1.2.2.1 (Fin.last (n + 1))
      rw [hg.2] at hlb
      exact (hq hlb).elim

private theorem sum_oneChainFinset_eq {M : ℕ} (sum_lb : ℕ) (z : ℝ)
    (H : Fin M → Fin M → Prop) [∀ x y, Decidable (H x y)] (n : ℕ) :
    ∑ g ∈ oneChainFinset sum_lb H n, ∏ t : Fin (n + 1), z ^ (2 + (g t).1.val + (g t).2.val) =
      ∑ x : Fin M, ∑ y : Fin M, iterGridStep sum_lb z n
        (fun px py ↦ if sum_lb ≤ px.val + py.val ∧
          H px py then z ^ (2 + px.val + py.val) else 0) x y := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun g ↦ g (Fin.last n)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    sum_oneChainFinset_end_eq sum_lb z H n (x, y)

private theorem sum_stride_pair_chains_le {M P a₁ sum_lb : ℕ} (ha₁ : 1 ≤ a₁) {z : ℝ} (hz : 0 ≤ z)
    (H : ℕ → Fin M → Fin M → Prop) [∀ c x y, Decidable (H c x y)]
    {bnd : ℕ → ℝ}
    (hbnd : ∀ c < min P a₁,
      ∑ x : Fin M, ∑ y : Fin M, iterGridStep sum_lb z ((P - 1 - c) / a₁)
        (fun px py ↦ if sum_lb ≤ px.val + py.val ∧ H c px py then z ^ (2 + px.val + py.val) else 0)
          x y ≤ bnd c) :
    let Ω := (Fintype.piFinset fun _ : Fin P ↦ (Finset.univ : Finset (Fin M × Fin M))).filter
      (fun f ↦
        (∀ k : Fin P, sum_lb ≤ (f k).1.val + (f k).2.val) ∧
        (∀ k : Fin P, k.val < a₁ → H k.val (f k).1 (f k).2) ∧
        (∀ k k' : Fin P, k'.val = k.val + a₁ →
          (f k').1.val ≤ (f k).1.val + 1 ∧ (f k).2.val ≤ (f k').2.val + 1))
    ∑ f ∈ Ω, ∏ k : Fin P, z ^ (2 + (f k).1.val + (f k).2.val) ≤
      ∏ c ∈ Finset.range (min P a₁), bnd c := by
  intro Ω
  classical
  set K := min P a₁
  let nLen : Fin K → ℕ := fun c ↦ (P - 1 - c.val) / a₁
  have hidx_lt : ∀ (c : Fin K) (q : Fin (nLen c + 1)), c.val + q.val * a₁ < P := by
    intro c q
    have hc := c.isLt
    have hq : q.val ≤ (P - 1 - c.val) / a₁ := Nat.le_of_lt_succ q.isLt
    have hmul : q.val * a₁ ≤ P - 1 - c.val := (Nat.le_div_iff_mul_le ha₁).mp hq
    dsimp only [K] at hc
    omega
  let Ψ : (Fin P → Fin M × Fin M) → ∀ c : Fin K, Fin (nLen c + 1) → Fin M × Fin M :=
    fun f c q ↦ f ⟨c.val + q.val * a₁, hidx_lt c q⟩
  let chainFam : ∀ c : Fin K, Finset (Fin (nLen c + 1) → Fin M × Fin M) :=
    fun c ↦ oneChainFinset sum_lb (H c.val) (nLen c)
  have hle_pi : ∑ f ∈ Ω, ∏ k : Fin P, z ^ (2 + (f k).1.val + (f k).2.val) ≤
      ∑ G ∈ Fintype.piFinset chainFam,
        ∏ c : Fin K, ∏ q : Fin (nLen c + 1), z ^ (2 + (G c q).1.val + (G c q).2.val) := by
    refine Finset.sum_le_sum_of_injOn Ψ ?_ (Finset.image_subset_iff.mpr ?_) (fun f _ ↦ ?_)
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz _)
    · intro f₁ _ f₂ _ heq
      funext k
      have hk := k.isLt
      have hc_lt : k.val % a₁ < K :=
        lt_min (lt_of_le_of_lt (Nat.mod_le k.val a₁) hk) (Nat.mod_lt k.val ha₁)
      have hdiv_le : k.val / a₁ ≤ (P - 1 - k.val % a₁) / a₁ := by
        refine (Nat.le_div_iff_mul_le ha₁).mpr ?_
        have hdm := Nat.div_add_mod k.val a₁
        have hmc : a₁ * (k.val / a₁) = (k.val / a₁) * a₁ := mul_comm _ _
        omega
      let c : Fin K := ⟨k.val % a₁, hc_lt⟩
      let q : Fin (nLen c + 1) := ⟨k.val / a₁, Nat.lt_succ_of_le hdiv_le⟩
      have hval := congr_fun (congr_fun heq c) q
      dsimp only [Ψ] at hval
      have hk_eq : (⟨c.val + q.val * a₁, hidx_lt c q⟩ : Fin P) = k := Fin.ext (by
        dsimp only [c, q]
        rw [mul_comm, add_comm, Nat.div_add_mod])
      rwa [hk_eq] at hval
    · intro f hf
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
      rw [Fintype.mem_piFinset]
      intro c
      dsimp only [chainFam, oneChainFinset]
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      have hc_lt : c.val < a₁ := (lt_min_iff.mp c.isLt).2
      refine ⟨fun _ ↦ Finset.mem_univ _, ?_, fun q ↦ hf.2.1 _, fun q ↦ ?_⟩
      · dsimp only [Ψ]
        have hidx0 : (⟨c.val + (0 : Fin (nLen c + 1)).val * a₁, hidx_lt c 0⟩ : Fin P) =
            ⟨c.val, (lt_min_iff.mp c.isLt).1⟩ := Fin.ext (by simp)
        rw [hidx0]
        exact hf.2.2.1 ⟨c.val, (lt_min_iff.mp c.isLt).1⟩ hc_lt
      · dsimp only [Ψ]
        refine hf.2.2.2 ⟨c.val + q.castSucc.val * a₁, hidx_lt c q.castSucc⟩
          ⟨c.val + q.succ.val * a₁, hidx_lt c q.succ⟩ ?_
        dsimp only [Fin.val_castSucc, Fin.val_succ]
        ring
    · refine le_of_eq ?_
      simp_rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [Finset.sum_sigma' (Finset.univ : Finset (Fin K))
        (fun c ↦ (Finset.univ : Finset (Fin (nLen c + 1))))]
      symm
      refine Finset.sum_bij (fun s _ ↦ ⟨s.1.val + s.2.val * a₁, hidx_lt s.1 s.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨c₁, q₁⟩ _ ⟨c₂, q₂⟩ _ heq
        have hv : c₁.val + q₁.val * a₁ = c₂.val + q₂.val * a₁ := congr_arg Fin.val heq
        have hc₁ : c₁.val < a₁ := (lt_min_iff.mp c₁.isLt).2
        have hc₂ : c₂.val < a₁ := (lt_min_iff.mp c₂.isLt).2
        have hmod₁ : (c₁.val + q₁.val * a₁) % a₁ = c₁.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc₁]
        have hmod₂ : (c₂.val + q₂.val * a₁) % a₁ = c₂.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc₂]
        have hc_eq : c₁ = c₂ :=
          Fin.ext (hmod₁.symm.trans ((congr_arg (· % a₁) hv).trans hmod₂))
        subst hc_eq
        have hq_eq : q₁ = q₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right ha₁ (by omega))
        rw [hq_eq]
      · intro k _
        have hk := k.isLt
        have hc_lt : k.val % a₁ < K := lt_min
          (lt_of_le_of_lt (Nat.mod_le k.val a₁) hk) (Nat.mod_lt k.val ha₁)
        have hdiv_le : k.val / a₁ ≤ (P - 1 - k.val % a₁) / a₁ := by
          refine (Nat.le_div_iff_mul_le ha₁).mpr ?_
          have hdm := Nat.div_add_mod k.val a₁
          have hmc : a₁ * (k.val / a₁) = (k.val / a₁) * a₁ := mul_comm _ _
          omega
        refine ⟨⟨⟨k.val % a₁, hc_lt⟩, ⟨k.val / a₁, Nat.lt_succ_of_le hdiv_le⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        exact Fin.ext (by
          dsimp only
          rw [mul_comm, add_comm, Nat.div_add_mod])
  refine hle_pi.trans ?_
  rw [← Finset.prod_univ_sum chainFam
    (fun c g ↦ ∏ q : Fin (nLen c + 1), z ^ (2 + (g q).1.val + (g q).2.val))]
  have haux : ∀ (m : ℕ) (u v : ℕ → ℝ),
      (∀ i < m, 0 ≤ u i) → (∀ i < m, u i ≤ v i) →
      ∏ i ∈ Finset.range m, u i ≤ ∏ i ∈ Finset.range m, v i := by
    intro m u v hu0 huv
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hmv0 : 0 ≤ ∏ i ∈ Finset.range m, v i :=
        Finset.prod_nonneg fun i hi ↦
          (hu0 i (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self m))).trans
            (huv i (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self m)))
      exact mul_le_mul
        (ih (fun i hi ↦ hu0 i (by omega)) (fun i hi ↦ huv i (by omega)))
        (huv m (Nat.lt_succ_self m)) (hu0 m (Nat.lt_succ_self m)) hmv0
  let uFn : ℕ → ℝ := fun c ↦ if hc : c < K then
    ∑ g ∈ chainFam ⟨c, hc⟩, ∏ q : Fin (nLen ⟨c, hc⟩ + 1), z ^ (2 + (g q).1.val + (g q).2.val) else 0
  have h1 : (∏ c : Fin K,
      ∑ g ∈ chainFam c, ∏ q : Fin (nLen c + 1), z ^ (2 + (g q).1.val + (g q).2.val)) =
      ∏ c ∈ Finset.range K, uFn c := by
    have hcongr : (∏ c : Fin K,
        ∑ g ∈ chainFam c, ∏ q : Fin (nLen c + 1), z ^ (2 + (g q).1.val + (g q).2.val)) =
        ∏ c : Fin K, uFn c.val :=
      Finset.prod_congr rfl fun c _ ↦ by
        dsimp only [uFn]
        rw [dite_eq_left c.isLt]
    rw [hcongr, Fin.prod_univ_eq_prod_range uFn K]
  rw [h1]
  refine haux K uFn bnd (fun c hc ↦ ?_) (fun c hc ↦ ?_)
  · dsimp only [uFn]
    rw [dite_eq_left hc]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz _
  · dsimp only [uFn]
    rw [dite_eq_left hc, sum_oneChainFinset_eq]
    exact hbnd c hc

end GenericChainFactorization

section PresburgerAndMasterCert

private theorem sum_range_ite_lt (H U : ℕ) (A B : ℤ) :
    ∑ c ∈ Finset.range H, (if c < U then A else B) =
      ((min H U : ℕ) : ℤ) * A + ((H - min H U : ℕ) : ℤ) * B := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hlt : H < U
    · have hm1 : min H U = H := min_eq_left hlt.le
      have hm2 : min (H + 1) U = H + 1 := min_eq_left (by omega)
      rw [ite_eq_left hlt, hm1, hm2]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
      ring
    · have hm1 : min H U = U := min_eq_right (by omega)
      have hm2 : min (H + 1) U = U := min_eq_right (by omega)
      have hsub : H + 1 - U = (H - U) + 1 := by omega
      rw [ite_eq_right hlt, hm1, hm2, hsub]
      push_cast
      ring

private theorem sum_range_div_stride {a₁ : ℕ} (ha₁ : 1 ≤ a₁) :
    ∀ P : ℕ, ∑ c ∈ Finset.range (min P a₁), (((P - 1 - c) / a₁ : ℕ) : ℤ) =
      ((P - a₁ : ℕ) : ℤ) := by
  intro P
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    by_cases hle : P ≤ a₁
    · have hmin : min P a₁ = P := min_eq_left hle
      have hsub : P - a₁ = 0 := by omega
      rw [hmin, hsub, Nat.cast_zero]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mem_range] at hc
      have hlt : P - 1 - c < a₁ := by omega
      simp [Nat.div_eq_of_lt hlt]
    · have hmin : min P a₁ = a₁ := min_eq_right (by omega)
      rw [hmin]
      by_cases h2 : P - a₁ < a₁
      · have hsplit : ∑ c ∈ Finset.range a₁, (((P - 1 - c) / a₁ : ℕ) : ℤ) =
            ∑ c ∈ Finset.range a₁, (if c < P - a₁ then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [Finset.mem_range] at hc
          by_cases hc_lt : c < P - a₁
          · rw [ite_eq_left hc_lt]
            have hdiv1 : (P - 1 - c) / a₁ = 1 := by
              have hge : a₁ ≤ P - 1 - c := by omega
              obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
              have hr_lt : r < a₁ := by omega
              have hr' : P - 1 - c = r + 1 * a₁ := by omega
              rw [hr', Nat.add_mul_div_right _ _ ha₁, Nat.div_eq_of_lt hr_lt]
            simp [hdiv1]
          · rw [ite_eq_right hc_lt]
            have hlt : P - 1 - c < a₁ := by omega
            simp [Nat.div_eq_of_lt hlt]
        rw [hsplit, sum_range_ite_lt a₁ (P - a₁) 1 0, min_eq_right h2.le]
        ring
      · have hge2 : a₁ ≤ P - a₁ := by omega
        have hmin2 : min (P - a₁) a₁ = a₁ := min_eq_right hge2
        have hstep : ∑ c ∈ Finset.range a₁, (((P - 1 - c) / a₁ : ℕ) : ℤ) =
            ∑ c ∈ Finset.range a₁, ((((P - a₁) - 1 - c) / a₁ : ℕ) + 1 : ℤ) := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [Finset.mem_range] at hc
          have heq : P - 1 - c = ((P - a₁) - 1 - c) + 1 * a₁ := by omega
          rw [heq, Nat.add_mul_div_right _ _ ha₁]
          push_cast
          ring
        have hih := ih (P - a₁) (by omega)
        rw [hmin2] at hih
        rw [hstep, Finset.sum_add_distrib, hih, Finset.sum_const, Finset.card_range]
        have hsub_add : (P - a₁ - a₁) + a₁ = P - a₁ := by omega
        have hcast : (((P - a₁ - a₁ : ℕ) : ℤ) + (a₁ : ℤ)) = ((P - a₁ : ℕ) : ℤ) := by
          rw [← Nat.cast_add, hsub_add]
        simpa using hcast

private def pow120Cond (b : ℝ) (q : ℤ) : Prop :=
  if 0 ≤ q then b ^ 120 ≤ ((323 : ℝ) / 200) ^ q.toNat
  else b ^ 120 * ((323 : ℝ) / 200) ^ (-q).toNat ≤ 1

private theorem pow_120_le_zpow_rho {b : ℝ} {q : ℤ} (hq : pow120Cond b q) :
    b ^ 120 ≤ ((323 : ℝ) / 200) ^ q := by
  dsimp only [pow120Cond] at hq
  have hρ : (0 : ℝ) < 323 / 200 := by norm_num
  by_cases h0 : 0 ≤ q
  · rw [ite_eq_left h0] at hq
    have hq_eq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg h0
    rw [← hq_eq, zpow_natCast]
    exact hq
  · rw [ite_eq_right h0] at hq
    have hq_eq : -((-q).toNat : ℤ) = q := by omega
    rw [← hq_eq, zpow_neg, zpow_natCast]
    have hpos_pow : 0 < ((323 : ℝ) / 200) ^ (-q).toNat := pow_pos hρ _
    calc
      b ^ 120 = b ^ 120 * (((323 : ℝ) / 200) ^ (-q).toNat *
          (((323 : ℝ) / 200) ^ (-q).toNat)⁻¹) := by
        rw [mul_inv_cancel₀ hpos_pow.ne', mul_one]
      _ = (b ^ 120 * ((323 : ℝ) / 200) ^ (-q).toNat) *
          (((323 : ℝ) / 200) ^ (-q).toNat)⁻¹ := by ring
      _ ≤ 1 * (((323 : ℝ) / 200) ^ (-q).toNat)⁻¹ :=
        mul_le_mul_of_nonneg_right hq (inv_nonneg.mpr hpos_pow.le)
      _ = (((323 : ℝ) / 200) ^ (-q).toNat)⁻¹ := one_mul _

private theorem prod_range_pow_120_le_zpow {N : ℕ} {b : ℕ → ℝ} {q : ℕ → ℤ}
    (hb0 : ∀ c < N, 0 ≤ b c)
    (hbq : ∀ c < N, b c ^ 120 ≤ ((323 : ℝ) / 200) ^ (q c)) :
    (∏ c ∈ Finset.range N, b c) ^ 120 ≤ ((323 : ℝ) / 200) ^ (∑ c ∈ Finset.range N, q c) := by
  have hρ : (0 : ℝ) < 323 / 200 := by norm_num
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, mul_pow, Finset.sum_range_succ, zpow_add₀ hρ.ne']
    exact mul_le_mul
      (ih (fun c hc ↦ hb0 c (by omega)) (fun c hc ↦ hbq c (by omega)))
      (hbq N (Nat.lt_succ_self N))
      (pow_nonneg (hb0 N (Nat.lt_succ_self N)) 120)
      (zpow_nonneg hρ.le _)

private theorem master_kunzPairChain_le {D g m r₀ a₁ : ℕ} (ha₁_pos : 1 ≤ a₁)
    {z z_inv lA lB wA1 KA1 wA2 KA2 wB0 KB0 wB1 KB1 : ℝ}
    {qz_inv qlA qlB qwA1 qKA1 qwA2 qKA2 qwB0 qKB0 qwB1 qKB1 : ℤ}
    (hbase : 0 < z ∧ 0 < z_inv ∧ 0 ≤ lA ∧ 0 ≤ lB ∧ 0 ≤ wA1 ∧ 0 ≤ KA1 ∧
      0 ≤ wA2 ∧ 0 ≤ KA2 ∧ 0 ≤ wB0 ∧ 0 ≤ KB0 ∧ 0 ≤ wB1 ∧ 0 ≤ KB1 ∧
      pow120Cond z_inv qz_inv ∧ pow120Cond lA qlA ∧ pow120Cond lB qlB ∧
      pow120Cond wA1 qwA1 ∧ pow120Cond KA1 qKA1 ∧ pow120Cond wA2 qwA2 ∧
      pow120Cond KA2 qKA2 ∧ pow120Cond wB0 qwB0 ∧ pow120Cond KB0 qKB0 ∧
      pow120Cond wB1 qwB1 ∧ pow120Cond KB1 qKB1)
    (hchainAexc : ∀ n, ∑ x : Fin (D + 1), ∑ y : Fin (D + 1),
      iterGridStep (D - 1) z n
        (fun px py ↦ if D - 1 ≤ px.val + py.val ∧ px.val = 0 then z ^ (2 + px.val + py.val) else 0)
        x y ≤ 2 * lA ^ n)
    (hchainA1 : ∀ n, ∑ x : Fin (D + 1), ∑ y : Fin (D + 1),
      iterGridStep (D - 1) z n
        (fun px py ↦ if D - 1 ≤ px.val + py.val ∧ 1 ≤ px.val then z ^ (2 + px.val + py.val) else 0)
        x y ≤ if n = 0 then wA1 else wA1 * KA1 * lA ^ n)
    (hchainA2 : ∀ n, ∑ x : Fin (D + 1), ∑ y : Fin (D + 1),
      iterGridStep (D - 1) z n
        (fun px py ↦ if D - 1 ≤ px.val + py.val ∧ (1 ≤ px.val ∧ 1 ≤ py.val) then
          z ^ (2 + px.val + py.val) else 0)
        x y ≤ if n = 0 then wA2 else wA2 * KA2 * lA ^ n)
    (hchainB0 : ∀ n, ∑ x : Fin D, ∑ y : Fin D,
      iterGridStep (D - 2) z n
        (fun px py ↦ if D - 2 ≤ px.val + py.val ∧ True then z ^ (2 + px.val + py.val) else 0)
        x y ≤ if n = 0 then wB0 else wB0 * KB0 * lB ^ n)
    (hchainB1 : ∀ n, ∑ x : Fin D, ∑ y : Fin D,
      iterGridStep (D - 2) z n
        (fun px py ↦ if D - 2 ≤ px.val + py.val ∧ 1 ≤ px.val then z ^ (2 + px.val + py.val) else 0)
        x y ≤ if n = 0 then wB1 else wB1 * KB1 * lB ^ n)
    (hexp :
      let P₁ := (r₀ - 1) / 2
      let P₂ := (m - 1 - r₀) / 2
      qz_inv * (g : ℤ) +
        (((min P₁ (a₁ - 1) - (min P₁ (a₁ - 1) - (r₀ - a₁)) : ℕ) : ℤ) * qwA1 +
          ((min P₁ (a₁ - 1) - (r₀ - a₁) : ℕ) : ℤ) * qwA2 +
          ((min (P₁ - a₁) (a₁ - 1) - (min (P₁ - a₁) (a₁ - 1) - (r₀ - a₁)) : ℕ) : ℤ) * qKA1 +
          ((min (P₁ - a₁) (a₁ - 1) - (r₀ - a₁) : ℕ) : ℤ) * qKA2 +
          ((P₁ - a₁ : ℕ) : ℤ) * qlA) +
        (((min P₂ a₁ - min P₂ (a₁ - 1 - r₀) : ℕ) : ℤ) * qwB0 +
          ((min P₂ (a₁ - 1 - r₀) : ℕ) : ℤ) * qwB1 +
          ((min (P₂ - a₁) a₁ - min (min (P₂ - a₁) a₁) (a₁ - 1 - r₀) : ℕ) : ℤ) * qKB0 +
          ((min (min (P₂ - a₁) a₁) (a₁ - 1 - r₀) : ℕ) : ℤ) * qKB1 +
          ((P₂ - a₁ : ℕ) : ℤ) * qlB) ≤ 120 * (g : ℤ) + 210) :
    z_inv ^ g *
      (∑ fA ∈ kunzPairChainSetA D r₀ a₁,
        ∏ k : Fin ((r₀ - 1) / 2), z ^ (2 + (fA k).1.val + (fA k).2.val)) *
      (∑ fB ∈ kunzPairChainSetB D m r₀ a₁,
        ∏ k : Fin ((m - 1 - r₀) / 2), z ^ (2 + (fB k).1.val + (fB k).2.val)) ≤
      8 * ((323 : ℝ) / 200) ^ g := by
  rcases hbase with ⟨hz_pos, hz_inv_pos, hlA, hlB, hwA1, hKA1, hwA2, hKA2, hwB0, hKB0,
    hwB1, hKB1, cz, clA, clB, cwA1, cKA1, cwA2, cKA2, cwB0, cKB0, cwB1, cKB1⟩
  have hpow_z := pow_120_le_zpow_rho cz
  have hpow_lA := pow_120_le_zpow_rho clA
  have hpow_lB := pow_120_le_zpow_rho clB
  have hpow_wA1 := pow_120_le_zpow_rho cwA1
  have hpow_KA1 := pow_120_le_zpow_rho cKA1
  have hpow_wA2 := pow_120_le_zpow_rho cwA2
  have hpow_KA2 := pow_120_le_zpow_rho cKA2
  have hpow_wB0 := pow_120_le_zpow_rho cwB0
  have hpow_KB0 := pow_120_le_zpow_rho cKB0
  have hpow_wB1 := pow_120_le_zpow_rho cwB1
  have hpow_KB1 := pow_120_le_zpow_rho cKB1
  set P₁ := (r₀ - 1) / 2
  set P₂ := (m - 1 - r₀) / 2
  set ρ : ℝ := 323 / 200
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  let HA : ℕ → Fin (D + 1) → Fin (D + 1) → Prop := fun c x y ↦
    if c + 1 = a₁ then x.val = 0
    else if r₀ - (c + 1) < a₁ then 1 ≤ x.val ∧ 1 ≤ y.val
    else 1 ≤ x.val
  let bndA : ℕ → ℝ := fun c ↦
    let n := (P₁ - 1 - c) / a₁
    if c + 1 = a₁ then 2 * lA ^ n
    else if r₀ - (c + 1) < a₁ then
      if n = 0 then wA2 else wA2 * KA2 * lA ^ n
    else
      if n = 0 then wA1 else wA1 * KA1 * lA ^ n
  have hsumA : ∑ fA ∈ kunzPairChainSetA D r₀ a₁,
      ∏ k : Fin P₁, z ^ (2 + (fA k).1.val + (fA k).2.val) ≤
      ∏ c ∈ Finset.range (min P₁ a₁), bndA c := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz_pos.le _)).trans
      (sum_stride_pair_chains_le (sum_lb := D - 1) ha₁_pos hz_pos.le HA fun c _ ↦ ?_)
    · intro fA hfA
      rw [kunzPairChainSetA, Finset.mem_filter, Fintype.mem_piFinset] at hfA
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun _ ↦ Finset.mem_univ _, hfA.2.1, fun k hk ↦ ?_, hfA.2.2.2.2.2⟩
      dsimp only [HA]
      split_ifs with heq h2
      · exact hfA.2.2.1 k heq
      · have hlt : k.val + 1 < a₁ := by omega
        exact ⟨hfA.2.2.2.1 k hlt, hfA.2.2.2.2.1 k hlt h2⟩
      · have hlt : k.val + 1 < a₁ := by omega
        exact hfA.2.2.2.1 k hlt
    · dsimp only [HA, bndA]
      by_cases heq : c + 1 = a₁
      · simpa only [ite_eq_left heq] using hchainAexc ((P₁ - 1 - c) / a₁)
      · by_cases h2 : r₀ - (c + 1) < a₁
        · simpa only [ite_eq_right heq, ite_eq_left h2] using hchainA2 ((P₁ - 1 - c) / a₁)
        · simpa only [ite_eq_right heq, ite_eq_right h2] using hchainA1 ((P₁ - 1 - c) / a₁)
  let HB : ℕ → Fin D → Fin D → Prop := fun c x _ ↦
    if r₀ + c + 1 < a₁ then 1 ≤ x.val else True
  let bndB : ℕ → ℝ := fun c ↦
    let n := (P₂ - 1 - c) / a₁
    if r₀ + c + 1 < a₁ then
      if n = 0 then wB1 else wB1 * KB1 * lB ^ n
    else
      if n = 0 then wB0 else wB0 * KB0 * lB ^ n
  have hsumB : ∑ fB ∈ kunzPairChainSetB D m r₀ a₁,
      ∏ k : Fin P₂, z ^ (2 + (fB k).1.val + (fB k).2.val) ≤
      ∏ c ∈ Finset.range (min P₂ a₁), bndB c := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz_pos.le _)).trans
      (sum_stride_pair_chains_le (sum_lb := D - 2) ha₁_pos hz_pos.le HB fun c _ ↦ ?_)
    · intro fB hfB
      rw [kunzPairChainSetB, Finset.mem_filter, Fintype.mem_piFinset] at hfB
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun _ ↦ Finset.mem_univ _, hfB.2.1, fun k _ ↦ ?_, hfB.2.2.2⟩
      dsimp only [HB]
      by_cases h1 : r₀ + k.val + 1 < a₁
      · rw [ite_eq_left h1]
        exact hfB.2.2.1 k h1
      · rw [ite_eq_right h1]
        trivial
    · dsimp only [HB, bndB]
      by_cases h1 : r₀ + c + 1 < a₁
      · simpa only [ite_eq_left h1] using hchainB1 ((P₂ - 1 - c) / a₁)
      · simpa only [ite_eq_right h1] using hchainB0 ((P₂ - 1 - c) / a₁)
  let bndA' : ℕ → ℝ := fun c ↦
    if c + 1 = a₁ then lA ^ ((P₁ - 1 - c) / a₁) else bndA c
  have hbA'_nn : ∀ c, 0 ≤ bndA' c := fun c ↦ by
    dsimp only [bndA', bndA]
    split_ifs
    all_goals positivity
  have hprodA_two : ∏ c ∈ Finset.range (min P₁ a₁), bndA c ≤
      2 * ∏ c ∈ Finset.range (min P₁ a₁), bndA' c := by
    by_cases ha1_le : a₁ ≤ P₁
    · have hmem : a₁ - 1 ∈ Finset.range (min P₁ a₁) := Finset.mem_range.mpr (by omega)
      rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ bndA' hmem, ← mul_assoc]
      have heq_head : bndA (a₁ - 1) = 2 * bndA' (a₁ - 1) := by
        dsimp only [bndA, bndA']
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      rw [heq_head]
      refine mul_le_mul_of_nonneg_left (le_of_eq (Finset.prod_congr rfl fun c hc ↦ ?_))
        (mul_nonneg zero_le_two (hbA'_nn (a₁ - 1)))
      rw [Finset.mem_erase] at hc
      dsimp only [bndA']
      rw [ite_eq_right (by omega)]
    · have heq_prod : ∏ c ∈ Finset.range (min P₁ a₁), bndA c =
          ∏ c ∈ Finset.range (min P₁ a₁), bndA' c := by
        refine Finset.prod_congr rfl fun c hc ↦ ?_
        rw [Finset.mem_range] at hc
        dsimp only [bndA']
        rw [ite_eq_right (by omega)]
      rw [heq_prod]
      have hnn : 0 ≤ ∏ c ∈ Finset.range (min P₁ a₁), bndA' c :=
        Finset.prod_nonneg fun c _ ↦ hbA'_nn c
      linarith
  let qA : ℕ → ℤ := fun c ↦
    let n := (P₁ - 1 - c) / a₁
    if c + 1 = a₁ then (n : ℤ) * qlA
    else if r₀ - (c + 1) < a₁ then
      qwA2 + (if n = 0 then 0 else qKA2 + (n : ℤ) * qlA)
    else
      qwA1 + (if n = 0 then 0 else qKA1 + (n : ℤ) * qlA)
  let qB : ℕ → ℤ := fun c ↦
    let n := (P₂ - 1 - c) / a₁
    if r₀ + c + 1 < a₁ then
      qwB1 + (if n = 0 then 0 else qKB1 + (n : ℤ) * qlB)
    else
      qwB0 + (if n = 0 then 0 else qKB0 + (n : ℤ) * qlB)
  have hzpow_nat : ∀ {base : ℝ} {q : ℤ} (hb : 0 ≤ base) (hq : base ^ 120 ≤ ρ ^ q) (n : ℕ),
      (base ^ n) ^ 120 ≤ ρ ^ ((n : ℤ) * q) := by
    intro base q hb hq n
    rw [← pow_mul, mul_comm n 120, pow_mul, mul_comm (n : ℤ) q, zpow_mul, zpow_natCast]
    exact pow_le_pow_left₀ (pow_nonneg hb 120) hq n
  have hqA_bound : ∀ c < min P₁ a₁, bndA' c ^ 120 ≤ ρ ^ (qA c) := by
    intro c _
    dsimp only [bndA', bndA, qA]
    set n := (P₁ - 1 - c) / a₁
    by_cases heq : c + 1 = a₁
    · simp only [heq, ↓reduceIte]
      exact hzpow_nat hlA hpow_lA n
    · simp only [heq, ↓reduceIte]
      by_cases h2 : r₀ - (c + 1) < a₁
      · simp only [h2, ↓reduceIte]
        by_cases hn0 : n = 0
        · simp only [hn0, ↓reduceIte, add_zero]
          exact hpow_wA2
        · simp only [hn0, ↓reduceIte]
          rw [mul_pow, mul_pow, ← add_assoc, zpow_add₀ hρ_pos.ne', zpow_add₀ hρ_pos.ne']
          exact mul_le_mul (mul_le_mul hpow_wA2 hpow_KA2 (pow_nonneg hKA2 120)
            (zpow_nonneg hρ_pos.le _)) (hzpow_nat hlA hpow_lA n) (by positivity)
            (mul_nonneg (zpow_nonneg hρ_pos.le _) (zpow_nonneg hρ_pos.le _))
      · simp only [h2, ↓reduceIte]
        by_cases hn0 : n = 0
        · simp only [hn0, ↓reduceIte, add_zero]
          exact hpow_wA1
        · simp only [hn0, ↓reduceIte]
          rw [mul_pow, mul_pow, ← add_assoc, zpow_add₀ hρ_pos.ne', zpow_add₀ hρ_pos.ne']
          exact mul_le_mul (mul_le_mul hpow_wA1 hpow_KA1 (pow_nonneg hKA1 120)
            (zpow_nonneg hρ_pos.le _)) (hzpow_nat hlA hpow_lA n) (by positivity)
            (mul_nonneg (zpow_nonneg hρ_pos.le _) (zpow_nonneg hρ_pos.le _))
  have hqB_bound : ∀ c < min P₂ a₁, bndB c ^ 120 ≤ ρ ^ (qB c) := by
    intro c _
    dsimp only [bndB, qB]
    set n := (P₂ - 1 - c) / a₁
    by_cases h1 : r₀ + c + 1 < a₁
    · simp only [h1, ↓reduceIte]
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte, add_zero]
        exact hpow_wB1
      · simp only [hn0, ↓reduceIte]
        rw [mul_pow, mul_pow, ← add_assoc, zpow_add₀ hρ_pos.ne', zpow_add₀ hρ_pos.ne']
        exact mul_le_mul (mul_le_mul hpow_wB1 hpow_KB1 (pow_nonneg hKB1 120)
          (zpow_nonneg hρ_pos.le _)) (hzpow_nat hlB hpow_lB n) (by positivity)
          (mul_nonneg (zpow_nonneg hρ_pos.le _) (zpow_nonneg hρ_pos.le _))
    · simp only [h1, ↓reduceIte]
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte, add_zero]
        exact hpow_wB0
      · simp only [hn0, ↓reduceIte]
        rw [mul_pow, mul_pow, ← add_assoc, zpow_add₀ hρ_pos.ne', zpow_add₀ hρ_pos.ne']
        exact mul_le_mul (mul_le_mul hpow_wB0 hpow_KB0 (pow_nonneg hKB0 120)
          (zpow_nonneg hρ_pos.le _)) (hzpow_nat hlB hpow_lB n) (by positivity)
          (mul_nonneg (zpow_nonneg hρ_pos.le _) (zpow_nonneg hρ_pos.le _))
  have hsum_qA : ∑ c ∈ Finset.range (min P₁ a₁), qA c =
      ((min P₁ (a₁ - 1) - (min P₁ (a₁ - 1) - (r₀ - a₁)) : ℕ) : ℤ) * qwA1 +
      ((min P₁ (a₁ - 1) - (r₀ - a₁) : ℕ) : ℤ) * qwA2 +
      ((min (P₁ - a₁) (a₁ - 1) - (min (P₁ - a₁) (a₁ - 1) - (r₀ - a₁)) : ℕ) : ℤ) * qKA1 +
      ((min (P₁ - a₁) (a₁ - 1) - (r₀ - a₁) : ℕ) : ℤ) * qKA2 +
      ((P₁ - a₁ : ℕ) : ℤ) * qlA := by
    have hsplit_qA : ∀ c ∈ Finset.range (min P₁ a₁), qA c =
        (if c < a₁ - 1 then (if c < r₀ - a₁ then qwA1 else qwA2) else 0) +
        (if c < min (P₁ - a₁) (a₁ - 1) then
          (if c < r₀ - a₁ then qKA1 else qKA2) else 0) +
        (((P₁ - 1 - c) / a₁ : ℕ) : ℤ) * qlA := by
      intro c hc
      rw [Finset.mem_range] at hc
      dsimp only [qA]
      have hn_pos_iff : ((P₁ - 1 - c) / a₁ ≠ 0) ↔ c < P₁ - a₁ := by
        constructor
        · intro hne
          have hle := (Nat.le_div_iff_mul_le ha₁_pos).mp (Nat.pos_of_ne_zero hne)
          omega
        · intro hlt
          have hge1 : 1 ≤ (P₁ - 1 - c) / a₁ := (Nat.le_div_iff_mul_le ha₁_pos).mpr (by omega)
          omega
      by_cases heq : c + 1 = a₁
      · rw [ite_eq_left heq, ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
      · have hc_lt : c < a₁ - 1 := by omega
        rw [ite_eq_right heq, ite_eq_left hc_lt]
        have hlt_iff : (r₀ - (c + 1) < a₁) ↔ ¬ (c < r₀ - a₁) := by omega
        have hmin_iff : (c < min (P₁ - a₁) (a₁ - 1)) ↔ ((P₁ - 1 - c) / a₁ ≠ 0) := by
          rw [lt_min_iff, and_iff_left hc_lt, hn_pos_iff]
        by_cases h2 : c < r₀ - a₁
        · rw [ite_eq_right (mt hlt_iff.mp (not_not_intro h2)), ite_eq_left h2, ite_eq_left h2]
          by_cases hn0 : (P₁ - 1 - c) / a₁ = 0
          · rw [ite_eq_left hn0, ite_eq_right (mt hmin_iff.mp (not_not_intro hn0)), hn0]
            simp
          · rw [ite_eq_right hn0, ite_eq_left (hmin_iff.mpr hn0)]
            ring
        · rw [ite_eq_left (hlt_iff.mpr h2), ite_eq_right h2, ite_eq_right h2]
          by_cases hn0 : (P₁ - 1 - c) / a₁ = 0
          · rw [ite_eq_left hn0, ite_eq_right (mt hmin_iff.mp (not_not_intro hn0)), hn0]
            simp
          · rw [ite_eq_right hn0, ite_eq_left (hmin_iff.mpr hn0)]
            ring
    rw [Finset.sum_congr rfl hsplit_qA, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_range_div_stride ha₁_pos P₁]
    have hs1 : ∑ c ∈ Finset.range (min P₁ a₁),
        (if c < a₁ - 1 then (if c < r₀ - a₁ then qwA1 else qwA2) else 0) =
        ∑ c ∈ Finset.range (min P₁ (a₁ - 1)), (if c < r₀ - a₁ then qwA1 else qwA2) := by
      have hle : min P₁ (a₁ - 1) ≤ min P₁ a₁ := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hle]
      have hzero : ∑ c ∈ Finset.Ico (min P₁ (a₁ - 1)) (min P₁ a₁),
          (if c < a₁ - 1 then (if c < r₀ - a₁ then qwA1 else qwA2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        rw [Finset.mem_Ico] at hc
        exact ite_eq_right (by omega)
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_range] at hc
      exact ite_eq_left (by omega)
    have hs2 : ∑ c ∈ Finset.range (min P₁ a₁),
        (if c < min (P₁ - a₁) (a₁ - 1) then (if c < r₀ - a₁ then qKA1 else qKA2) else 0) =
        ∑ c ∈ Finset.range (min (P₁ - a₁) (a₁ - 1)), (if c < r₀ - a₁ then qKA1 else qKA2) := by
      have hle : min (P₁ - a₁) (a₁ - 1) ≤ min P₁ a₁ := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hle]
      have hzero : ∑ c ∈ Finset.Ico (min (P₁ - a₁) (a₁ - 1)) (min P₁ a₁),
          (if c < min (P₁ - a₁) (a₁ - 1) then
            (if c < r₀ - a₁ then qKA1 else qKA2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        rw [Finset.mem_Ico] at hc
        exact ite_eq_right (by omega)
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_range] at hc
      exact ite_eq_left hc
    rw [hs1, hs2, sum_range_ite_lt (min P₁ (a₁ - 1)) (r₀ - a₁),
      sum_range_ite_lt (min (P₁ - a₁) (a₁ - 1)) (r₀ - a₁)]
    have heq1 : min (min P₁ (a₁ - 1)) (r₀ - a₁) =
        min P₁ (a₁ - 1) - (min P₁ (a₁ - 1) - (r₀ - a₁)) := by omega
    have heq2 : min (min (P₁ - a₁) (a₁ - 1)) (r₀ - a₁) =
        min (P₁ - a₁) (a₁ - 1) - (min (P₁ - a₁) (a₁ - 1) - (r₀ - a₁)) := by omega
    have heq3 : min P₁ (a₁ - 1) - min (min P₁ (a₁ - 1)) (r₀ - a₁) =
        min P₁ (a₁ - 1) - (r₀ - a₁) := by omega
    have heq4 : min (P₁ - a₁) (a₁ - 1) - min (min (P₁ - a₁) (a₁ - 1)) (r₀ - a₁) =
        min (P₁ - a₁) (a₁ - 1) - (r₀ - a₁) := by omega
    rw [heq3, heq4, heq1, heq2]
    ring
  have hsum_qB : ∑ c ∈ Finset.range (min P₂ a₁), qB c =
      ((min P₂ a₁ - min P₂ (a₁ - 1 - r₀) : ℕ) : ℤ) * qwB0 +
      ((min P₂ (a₁ - 1 - r₀) : ℕ) : ℤ) * qwB1 +
      ((min (P₂ - a₁) a₁ - min (min (P₂ - a₁) a₁) (a₁ - 1 - r₀) : ℕ) : ℤ) * qKB0 +
      ((min (min (P₂ - a₁) a₁) (a₁ - 1 - r₀) : ℕ) : ℤ) * qKB1 +
      ((P₂ - a₁ : ℕ) : ℤ) * qlB := by
    have hsplit_qB : ∀ c ∈ Finset.range (min P₂ a₁), qB c =
        (if c < a₁ - 1 - r₀ then qwB1 else qwB0) +
        (if c < min (P₂ - a₁) a₁ then (if c < a₁ - 1 - r₀ then qKB1 else qKB0) else 0) +
        (((P₂ - 1 - c) / a₁ : ℕ) : ℤ) * qlB := by
      intro c hc
      rw [Finset.mem_range] at hc
      dsimp only [qB]
      have hn_pos_iff : ((P₂ - 1 - c) / a₁ ≠ 0) ↔ c < min (P₂ - a₁) a₁ := by
        rw [lt_min_iff, and_iff_left (lt_of_lt_of_le hc (min_le_right P₂ a₁))]
        constructor
        · intro hne
          have hle := (Nat.le_div_iff_mul_le ha₁_pos).mp (Nat.pos_of_ne_zero hne)
          omega
        · intro hlt
          have hge1 : 1 ≤ (P₂ - 1 - c) / a₁ := (Nat.le_div_iff_mul_le ha₁_pos).mpr (by omega)
          omega
      have h1_iff : (r₀ + c + 1 < a₁) ↔ (c < a₁ - 1 - r₀) := by omega
      by_cases h1 : c < a₁ - 1 - r₀
      · rw [ite_eq_left (h1_iff.mpr h1), ite_eq_left h1, ite_eq_left h1]
        by_cases hn0 : (P₂ - 1 - c) / a₁ = 0
        · rw [ite_eq_left hn0, ite_eq_right (mt hn_pos_iff.mpr (not_not_intro hn0)), hn0]
          simp
        · rw [ite_eq_right hn0, ite_eq_left (hn_pos_iff.mp hn0)]
          ring
      · rw [ite_eq_right (mt h1_iff.mp h1), ite_eq_right h1, ite_eq_right h1]
        by_cases hn0 : (P₂ - 1 - c) / a₁ = 0
        · rw [ite_eq_left hn0, ite_eq_right (mt hn_pos_iff.mpr (not_not_intro hn0)), hn0]
          simp
        · rw [ite_eq_right hn0, ite_eq_left (hn_pos_iff.mp hn0)]
          ring
    rw [Finset.sum_congr rfl hsplit_qB, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_range_div_stride ha₁_pos P₂,
      sum_range_ite_lt (min P₂ a₁) (a₁ - 1 - r₀)]
    have hs2 : ∑ c ∈ Finset.range (min P₂ a₁),
        (if c < min (P₂ - a₁) a₁ then (if c < a₁ - 1 - r₀ then qKB1 else qKB0) else 0) =
        ∑ c ∈ Finset.range (min (P₂ - a₁) a₁), (if c < a₁ - 1 - r₀ then qKB1 else qKB0) := by
      have hle : min (P₂ - a₁) a₁ ≤ min P₂ a₁ := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hle]
      have hzero : ∑ c ∈ Finset.Ico (min (P₂ - a₁) a₁) (min P₂ a₁),
          (if c < min (P₂ - a₁) a₁ then
            (if c < a₁ - 1 - r₀ then qKB1 else qKB0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        rw [Finset.mem_Ico] at hc
        exact ite_eq_right (by omega)
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_range] at hc
      exact ite_eq_left hc
    rw [hs2, sum_range_ite_lt (min (P₂ - a₁) a₁) (a₁ - 1 - r₀)]
    have heq_b : min (min P₂ a₁) (a₁ - 1 - r₀) = min P₂ (a₁ - 1 - r₀) := by omega
    rw [heq_b]
    ring
  have hexp_le : qz_inv * (g : ℤ) + (∑ c ∈ Finset.range (min P₁ a₁), qA c) +
      (∑ c ∈ Finset.range (min P₂ a₁), qB c) ≤ 120 * (g : ℤ) + 210 := by
    rw [hsum_qA, hsum_qB]
    exact hexp
  set prodA := ∑ fA ∈ kunzPairChainSetA D r₀ a₁,
    ∏ k : Fin P₁, z ^ (2 + (fA k).1.val + (fA k).2.val)
  set prodB := ∑ fB ∈ kunzPairChainSetB D m r₀ a₁,
    ∏ k : Fin P₂, z ^ (2 + (fB k).1.val + (fB k).2.val)
  have hprodB_nn : 0 ≤ prodB :=
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz_pos.le _
  have hbB_nn : ∀ c < min P₂ a₁, 0 ≤ bndB c := fun c _ ↦ by
    dsimp only [bndB]
    split_ifs
    all_goals positivity
  have h120_A := prod_range_pow_120_le_zpow (fun c _ ↦ hbA'_nn c) hqA_bound
  have h120_B := prod_range_pow_120_le_zpow hbB_nn hqB_bound
  have h120_z : (z_inv ^ g) ^ 120 ≤ ρ ^ (qz_inv * (g : ℤ)) := by
    rw [mul_comm qz_inv (g : ℤ)]
    exact hzpow_nat hz_inv_pos.le hpow_z g
  have hscaled : z_inv ^ g * prodA * prodB ≤
      z_inv ^ g * (2 * ∏ c ∈ Finset.range (min P₁ a₁), bndA' c) *
        (∏ c ∈ Finset.range (min P₂ a₁), bndB c) := by
    refine mul_le_mul
      (mul_le_mul_of_nonneg_left (hsumA.trans hprodA_two) (pow_nonneg hz_inv_pos.le g))
      hsumB hprodB_nn (mul_nonneg (pow_nonneg hz_inv_pos.le g)
        (mul_nonneg zero_le_two (Finset.prod_nonneg fun c _ ↦ hbA'_nn c)))
  have h120_all : (z_inv ^ g * prodA * prodB) ^ 120 ≤ (8 * ρ ^ g) ^ 120 := by
    calc
      (z_inv ^ g * prodA * prodB) ^ 120
          ≤ (z_inv ^ g * (2 * ∏ c ∈ Finset.range (min P₁ a₁), bndA' c) *
              (∏ c ∈ Finset.range (min P₂ a₁), bndB c)) ^ 120 :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg (pow_nonneg hz_inv_pos.le g)
              (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz_pos.le _))
              hprodB_nn) hscaled 120
      _ = 2 ^ 120 * ((z_inv ^ g) ^ 120 *
            ((∏ c ∈ Finset.range (min P₁ a₁), bndA' c) ^ 120 *
              (∏ c ∈ Finset.range (min P₂ a₁), bndB c) ^ 120)) := by ring
      _ ≤ 2 ^ 120 * (ρ ^ (qz_inv * (g : ℤ)) *
            (ρ ^ (∑ c ∈ Finset.range (min P₁ a₁), qA c) *
              ρ ^ (∑ c ∈ Finset.range (min P₂ a₁), qB c))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul h120_z (mul_le_mul h120_A h120_B
                (pow_nonneg (Finset.prod_nonneg fun c hc ↦ hbB_nn c (Finset.mem_range.mp hc)) 120)
                (zpow_nonneg hρ_pos.le _))
                (mul_nonneg
                  (pow_nonneg (Finset.prod_nonneg fun c _ ↦ hbA'_nn c) 120)
                  (pow_nonneg (Finset.prod_nonneg fun c hc ↦ hbB_nn c (Finset.mem_range.mp hc))
                    120))
                (zpow_nonneg hρ_pos.le _))
              (by positivity)
      _ = 2 ^ 120 * ρ ^ (qz_inv * (g : ℤ) +
            (∑ c ∈ Finset.range (min P₁ a₁), qA c) +
            (∑ c ∈ Finset.range (min P₂ a₁), qB c)) := by
            rw [← zpow_add₀ hρ_pos.ne', ← zpow_add₀ hρ_pos.ne', add_assoc]
      _ ≤ 2 ^ 120 * ρ ^ (120 * (g : ℤ) + 210) :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num [ρ]) hexp_le)
              (by positivity)
      _ = (2 ^ 120 * ρ ^ (210 : ℕ)) * (ρ ^ g) ^ 120 := by
            have h210 : (210 : ℤ) = ((210 : ℕ) : ℤ) := rfl
            rw [zpow_add₀ hρ_pos.ne', h210, zpow_natCast, mul_comm (120 : ℤ) (g : ℤ), zpow_mul,
              zpow_natCast, show (120 : ℤ) = ((120 : ℕ) : ℤ) from rfl, zpow_natCast]
            ring
      _ ≤ 8 ^ 120 * (ρ ^ g) ^ 120 := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (pow_nonneg hρ_pos.le g) 120)
            norm_num [ρ]
      _ = (8 * ρ ^ g) ^ 120 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num : 120 ≠ 0) (by positivity) h120_all

end PresburgerAndMasterCert

section ConcreteRegimeCertificates
private def u_D3_hi_A : Fin 4 → Fin 4 → ℝ := ![![0, 0, 214, 128], ![0, 162, 128, 77], ![75, 70,
  51, 30], ![24, 19, 13, 8]]

private def u_D3_hi_B : Fin 3 → Fin 3 → ℝ := ![![0, 256, 154], ![185, 154, 92], ![72, 54, 33]]

private def u_D3_lo_A : Fin 4 → Fin 4 → ℝ := ![![0, 0, 208, 130], ![0, 155, 130, 81], ![71, 70,
  54, 34], ![24, 21, 15, 9]]

private def u_D3_lo_B : Fin 3 → Fin 3 → ℝ := ![![0, 249, 156], ![177, 156, 97], ![72, 58, 36]]

private def u_D4_A : Fin 5 → Fin 5 → ℝ := ![![0, 0, 0, 189, 118], ![0, 0, 144, 118, 74], ![0,
  73, 68, 51, 32], ![27, 28, 23, 16, 10], ![8, 7, 6, 4, 2]]

private def u_D4_B : Fin 4 → Fin 4 → ℝ := ![![0, 0, 208, 130], ![0, 155, 130, 81], ![71, 70,
  54, 34], ![24, 21, 15, 9]]

private noncomputable def v2_D3_hi_A1 : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 69810844 / 1000000000, 41886507 / 1000000000],
    ![0, 54898716 / 1000000000, 41886507 / 1000000000, 25131904 / 1000000000],
    ![30045170 / 1000000000, 25832123 / 1000000000, 18309081 / 1000000000, 10985449 / 1000000000],
    ![11841557 / 1000000000, 9229388 / 1000000000, 6302437 / 1000000000, 3781462 / 1000000000]]

private theorem chain_bound_D3_hi_A1 (n : ℕ) :
    ∑ x : Fin 4, ∑ y : Fin 4, iterGridStep 2 ((3 : ℝ) / 5) n
      (fun px py ↦ if 2 ≤ px.val + py.val ∧ (1 ≤ px.val) then
        ((3 : ℝ) / 5) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (275481 : ℝ) / 390625
      else ((275481 : ℝ) / 390625) * (2657 / 2000) * ((1249 : ℝ) / 2000) ^ n :=
  iterGridStep_sum_le_of_midpoint 2 (sum_u := 999) (u := u_D3_hi_A) (v₂ := v2_D3_hi_A1)
    (by norm_num [gridStep, u_D3_hi_A, v2_D3_hi_A1, Fin.forall_fin_succ, Fin.sum_univ_four]) n

private noncomputable def v2_D3_hi_A2 : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 45285996 / 1000000000, 27171598 / 1000000000],
    ![0, 34921079 / 1000000000, 27171598 / 1000000000, 16302959 / 1000000000],
    ![17646217 / 1000000000, 15935251 / 1000000000, 11486258 / 1000000000, 6891755 / 1000000000],
    ![6491897 / 1000000000, 5297388 / 1000000000, 3683243 / 1000000000, 2209946 / 1000000000]]

private theorem chain_bound_D3_hi_A2 (n : ℕ) :
    ∑ x : Fin 4, ∑ y : Fin 4, iterGridStep 2 ((3 : ℝ) / 5) n
      (fun px py ↦ if 2 ≤ px.val + py.val ∧ (1 ≤ px.val ∧ 1 ≤ py.val) then
        ((3 : ℝ) / 5) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (194481 : ℝ) / 390625
      else ((194481 : ℝ) / 390625) * (2299 / 2000) * ((1249 : ℝ) / 2000) ^ n :=
  iterGridStep_sum_le_of_midpoint 2 (sum_u := 999) (u := u_D3_hi_A) (v₂ := v2_D3_hi_A2)
    (by norm_num [gridStep, u_D3_hi_A, v2_D3_hi_A2, Fin.forall_fin_succ, Fin.sum_univ_four]) n

private noncomputable def v2_D3_hi_Ball : Fin 3 → Fin 3 → ℝ :=
  ![![0, 191743243 / 1000000000, 115045946 / 1000000000],
    ![139098004 / 1000000000, 115045946 / 1000000000, 69027568 / 1000000000],
    ![54822022 / 1000000000, 41536258 / 1000000000, 24921755 / 1000000000]]

private theorem chain_bound_D3_hi_Ball (n : ℕ) :
    ∑ x : Fin 3, ∑ y : Fin 3, iterGridStep 1 ((3 : ℝ) / 5) n
      (fun px py ↦ if 1 ≤ px.val + py.val ∧ (True) then
        ((3 : ℝ) / 5) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (15984 : ℝ) / 15625
      else ((15984 : ℝ) / 15625) * (1021 / 1000) * ((17 : ℝ) / 20) ^ n :=
  iterGridStep_sum_le_of_midpoint 1 (sum_u := 1000) (u := u_D3_hi_B) (v₂ := v2_D3_hi_Ball)
    (by norm_num [gridStep, u_D3_hi_B, v2_D3_hi_Ball, Fin.forall_fin_succ, Fin.sum_univ_three]) n

private noncomputable def v2_D3_hi_B1 : Fin 3 → Fin 3 → ℝ :=
  ![![0, 140387305 / 1000000000, 84232383 / 1000000000],
    ![103221407 / 1000000000, 84232383 / 1000000000, 50539430 / 1000000000],
    ![42970651 / 1000000000, 32335725 / 1000000000, 19401435 / 1000000000]]

private theorem chain_bound_D3_hi_B1 (n : ℕ) :
    ∑ x : Fin 3, ∑ y : Fin 3, iterGridStep 1 ((3 : ℝ) / 5) n
      (fun px py ↦ if 1 ≤ px.val + py.val ∧ (1 ≤ px.val) then
        ((3 : ℝ) / 5) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (10584 : ℝ) / 15625
      else ((10584 : ℝ) / 15625) * (1139 / 1000) * ((17 : ℝ) / 20) ^ n :=
  iterGridStep_sum_le_of_midpoint 1 (sum_u := 1000) (u := u_D3_hi_B) (v₂ := v2_D3_hi_B1)
    (by norm_num [gridStep, u_D3_hi_B, v2_D3_hi_B1, Fin.forall_fin_succ, Fin.sum_univ_three]) n

private noncomputable def v2_D3_lo_A1 : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 122995013 / 1000000000, 76871883 / 1000000000],
    ![0, 95548362 / 1000000000, 76871883 / 1000000000, 48044927 / 1000000000],
    ![51633720 / 1000000000, 47088397 / 1000000000, 35218265 / 1000000000, 22011416 / 1000000000],
    ![21390022 / 1000000000, 17696259 / 1000000000, 12750589 / 1000000000, 7969119 / 1000000000]]

private theorem chain_bound_D3_lo_A1 (n : ℕ) :
    ∑ x : Fin 4, ∑ y : Fin 4, iterGridStep 2 ((5 : ℝ) / 8) n
      (fun px py ↦ if 2 ≤ px.val + py.val ∧ (1 ≤ px.val) then
        ((5 : ℝ) / 8) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (14560625 : ℝ) / 16777216
      else ((14560625 : ℝ) / 16777216) * (631 / 500) * ((771 : ℝ) / 1000) ^ n :=
  iterGridStep_sum_le_of_midpoint 2 (sum_u := 1002) (u := u_D3_lo_A) (v₂ := v2_D3_lo_A1)
    (by norm_num [gridStep, u_D3_lo_A, v2_D3_lo_A1, Fin.forall_fin_succ, Fin.sum_univ_four]) n

private noncomputable def v2_D3_lo_A2 : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 80777373 / 1000000000, 50485858 / 1000000000],
    ![0, 61484464 / 1000000000, 50485858 / 1000000000, 31553662 / 1000000000],
    ![30615810 / 1000000000, 29406686 / 1000000000, 22391603 / 1000000000, 13994752 / 1000000000],
    ![11862053 / 1000000000, 10309793 / 1000000000, 7574874 / 1000000000, 4734296 / 1000000000]]

private theorem chain_bound_D3_lo_A2 (n : ℕ) :
    ∑ x : Fin 4, ∑ y : Fin 4, iterGridStep 2 ((5 : ℝ) / 8) n
      (fun px py ↦ if 2 ≤ px.val + py.val ∧ (1 ≤ px.val ∧ 1 ≤ py.val) then
        ((5 : ℝ) / 8) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (10400625 : ℝ) / 16777216
      else ((10400625 : ℝ) / 16777216) * (277 / 250) * ((771 : ℝ) / 1000) ^ n :=
  iterGridStep_sum_le_of_midpoint 2 (sum_u := 1002) (u := u_D3_lo_A) (v₂ := v2_D3_lo_A2)
    (by norm_num [gridStep, u_D3_lo_A, v2_D3_lo_A2, Fin.forall_fin_succ, Fin.sum_univ_four]) n

private noncomputable def v2_D3_lo_Ball : Fin 3 → Fin 3 → ℝ :=
  ![![0, 295552528 / 1000000000, 184720330 / 1000000000],
    ![211491714 / 1000000000, 184720330 / 1000000000, 115450207 / 1000000000],
    ![87613528 / 1000000000, 70185026 / 1000000000, 43865641 / 1000000000]]

private theorem chain_bound_D3_lo_Ball (n : ℕ) :
    ∑ x : Fin 3, ∑ y : Fin 3, iterGridStep 1 ((5 : ℝ) / 8) n
      (fun px py ↦ if 1 ≤ px.val + py.val ∧ (True) then
        ((5 : ℝ) / 8) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (313625 : ℝ) / 262144
      else ((313625 : ℝ) / 262144) * (2051 / 2000) * ((987 : ℝ) / 1000) ^ n :=
  iterGridStep_sum_le_of_midpoint 1 (sum_u := 1001) (u := u_D3_lo_B) (v₂ := v2_D3_lo_Ball)
    (by norm_num [gridStep, u_D3_lo_B, v2_D3_lo_Ball, Fin.forall_fin_succ, Fin.sum_univ_three]) n

private noncomputable def v2_D3_lo_B1 : Fin 3 → Fin 3 → ℝ :=
  ![![0, 218558117 / 1000000000, 136598824 / 1000000000],
    ![158513648 / 1000000000, 136598824 / 1000000000, 85374265 / 1000000000],
    ![69281526 / 1000000000, 55119300 / 1000000000, 34449562 / 1000000000]]

private theorem chain_bound_D3_lo_B1 (n : ℕ) :
    ∑ x : Fin 3, ∑ y : Fin 3, iterGridStep 1 ((5 : ℝ) / 8) n
      (fun px py ↦ if 1 ≤ px.val + py.val ∧ (1 ≤ px.val) then
        ((5 : ℝ) / 8) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (209625 : ℝ) / 262144
      else ((209625 : ℝ) / 262144) * (2297 / 2000) * ((987 : ℝ) / 1000) ^ n :=
  iterGridStep_sum_le_of_midpoint 1 (sum_u := 1001) (u := u_D3_lo_B) (v₂ := v2_D3_lo_B1)
    (by norm_num [gridStep, u_D3_lo_B, v2_D3_lo_B1, Fin.forall_fin_succ, Fin.sum_univ_three]) n

private noncomputable def v2_D4_A1 : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, 52737477 / 1000000000, 32960923 / 1000000000],
    ![0, 0, 42640361 / 1000000000, 32960923 / 1000000000, 20600577 / 1000000000],
    ![0, 26484976 / 1000000000, 22207455 / 1000000000, 16088388 / 1000000000,
      10055243 / 1000000000],
    ![13473251 / 1000000000, 12588864 / 1000000000, 9666548 / 1000000000, 6744135 / 1000000000,
      4215085 / 1000000000],
    ![5222174 / 1000000000, 4320376 / 1000000000, 3146390 / 1000000000, 2140773 / 1000000000,
      1337983 / 1000000000]]

private theorem chain_bound_D4_A1 (n : ℕ) :
    ∑ x : Fin 5, ∑ y : Fin 5, iterGridStep 3 ((5 : ℝ) / 8) n
      (fun px py ↦ if 3 ≤ px.val + py.val ∧ (1 ≤ px.val) then
        ((5 : ℝ) / 8) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (839215625 : ℝ) / 1073741824
      else ((839215625 : ℝ) / 1073741824) * (2597 / 2000) * ((149 : ℝ) / 250) ^ n :=
  iterGridStep_sum_le_of_midpoint 3 (sum_u := 998) (u := u_D4_A) (v₂ := v2_D4_A1)
    (by norm_num [gridStep, u_D4_A, v2_D4_A1, Fin.forall_fin_succ, Fin.sum_univ_five]) n

private noncomputable def v2_D4_A2 : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, 38895896 / 1000000000, 24309935 / 1000000000],
    ![0, 0, 30923857 / 1000000000, 24309935 / 1000000000, 15193710 / 1000000000],
    ![0, 18168595 / 1000000000, 15765555 / 1000000000, 11576199 / 1000000000, 7235125 / 1000000000],
    ![8341925 / 1000000000, 8272040 / 1000000000, 6535039 / 1000000000, 4617608 / 1000000000,
      2886005 / 1000000000],
    ![2896010 / 1000000000, 2517040 / 1000000000, 1882788 / 1000000000, 1297695 / 1000000000,
      811059 / 1000000000]]

private theorem chain_bound_D4_A2 (n : ℕ) :
    ∑ x : Fin 5, ∑ y : Fin 5, iterGridStep 3 ((5 : ℝ) / 8) n
      (fun px py ↦ if 3 ≤ px.val + py.val ∧ (1 ≤ px.val ∧ 1 ≤ py.val) then
        ((5 : ℝ) / 8) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (672815625 : ℝ) / 1073741824
      else ((672815625 : ℝ) / 1073741824) * (437 / 400) * ((149 : ℝ) / 250) ^ n :=
  iterGridStep_sum_le_of_midpoint 3 (sum_u := 998) (u := u_D4_A) (v₂ := v2_D4_A2)
    (by norm_num [gridStep, u_D4_A, v2_D4_A2, Fin.forall_fin_succ, Fin.sum_univ_five]) n

private noncomputable def v2_D4_Ball : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 141792477 / 1000000000, 88620298 / 1000000000],
    ![0, 108482460 / 1000000000, 88620298 / 1000000000, 55387687 / 1000000000],
    ![55186434 / 1000000000, 51563984 / 1000000000, 38896421 / 1000000000, 24310263 / 1000000000],
    ![21390022 / 1000000000, 17696259 / 1000000000, 12750589 / 1000000000, 7969119 / 1000000000]]

private theorem chain_bound_D4_Ball (n : ℕ) :
    ∑ x : Fin 4, ∑ y : Fin 4, iterGridStep 2 ((5 : ℝ) / 8) n
      (fun px py ↦ if 2 ≤ px.val + py.val ∧ (True) then
        ((5 : ℝ) / 8) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (18720625 : ℝ) / 16777216
      else ((18720625 : ℝ) / 16777216) * (2161 / 2000) * ((771 : ℝ) / 1000) ^ n :=
  iterGridStep_sum_le_of_midpoint 2 (sum_u := 1002) (u := u_D4_B) (v₂ := v2_D4_Ball)
    (by norm_num [gridStep, u_D4_B, v2_D4_Ball, Fin.forall_fin_succ, Fin.sum_univ_four]) n

private noncomputable def v2_D4_B1 : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 122995013 / 1000000000, 76871883 / 1000000000],
    ![0, 95548362 / 1000000000, 76871883 / 1000000000, 48044927 / 1000000000],
    ![51633720 / 1000000000, 47088397 / 1000000000, 35218265 / 1000000000, 22011416 / 1000000000],
    ![21390022 / 1000000000, 17696259 / 1000000000, 12750589 / 1000000000, 7969119 / 1000000000]]

private theorem chain_bound_D4_B1 (n : ℕ) :
    ∑ x : Fin 4, ∑ y : Fin 4, iterGridStep 2 ((5 : ℝ) / 8) n
      (fun px py ↦ if 2 ≤ px.val + py.val ∧ (1 ≤ px.val) then
        ((5 : ℝ) / 8) ^ (2 + px.val + py.val) else 0) x y ≤
      if n = 0 then (14560625 : ℝ) / 16777216
      else ((14560625 : ℝ) / 16777216) * (631 / 500) * ((771 : ℝ) / 1000) ^ n :=
  iterGridStep_sum_le_of_midpoint 2 (sum_u := 1002) (u := u_D4_B) (v₂ := v2_D4_B1)
    (by norm_num [gridStep, u_D4_B, v2_D4_B1, Fin.forall_fin_succ, Fin.sum_univ_four]) n

private theorem chain_bound_D3_hi_Aexc (n : ℕ) :
    ∑ x : Fin 4, ∑ y : Fin 4, iterGridStep 2 ((3 : ℝ) / 5) n
      (fun px py ↦ if 2 ≤ px.val + py.val ∧ px.val = 0 then
        ((3 : ℝ) / 5) ^ (2 + px.val + py.val) else 0) x y ≤
      2 * ((1249 : ℝ) / 2000) ^ n :=
  iterGridStep_sum_le_of_zero_step 2 (sum_u := 999) (u := u_D3_hi_A)
    (by norm_num [gridStep, u_D3_hi_A, Fin.forall_fin_succ, Fin.sum_univ_four]) n

private theorem chain_bound_D3_lo_Aexc (n : ℕ) :
    ∑ x : Fin 4, ∑ y : Fin 4, iterGridStep 2 ((5 : ℝ) / 8) n
      (fun px py ↦ if 2 ≤ px.val + py.val ∧ px.val = 0 then
        ((5 : ℝ) / 8) ^ (2 + px.val + py.val) else 0) x y ≤
      2 * ((771 : ℝ) / 1000) ^ n :=
  iterGridStep_sum_le_of_zero_step 2 (sum_u := 1002) (u := u_D3_lo_A)
    (by norm_num [gridStep, u_D3_lo_A, Fin.forall_fin_succ, Fin.sum_univ_four]) n

private theorem chain_bound_D4_Aexc (n : ℕ) :
    ∑ x : Fin 5, ∑ y : Fin 5, iterGridStep 3 ((5 : ℝ) / 8) n
      (fun px py ↦ if 3 ≤ px.val + py.val ∧ px.val = 0 then
        ((5 : ℝ) / 8) ^ (2 + px.val + py.val) else 0) x y ≤
      2 * ((149 : ℝ) / 250) ^ n :=
  iterGridStep_sum_le_of_zero_step 3 (sum_u := 998) (u := u_D4_A)
    (by norm_num [gridStep, u_D4_A, Fin.forall_fin_succ, Fin.sum_univ_five]) n

/-- Rescaled `(D = 3, z = 3 / 5)` reflection-pair partition bound for `D3_hi`. -/
theorem prod_kunzPairChain_D3_hi_le {g m r₀ a₁ : ℕ} (_hr₀_pos : 1 ≤ r₀) (_hr₀_lt : r₀ < m)
    (ha₁_pos : 1 ≤ a₁) (_ha₁_lt : a₁ < m) (hg_hi : 9 * g ≤ 20 * m) :
    ((5 : ℝ) / 3) ^ g *
      (∑ fA ∈ kunzPairChainSetA 3 r₀ a₁,
        ∏ k : Fin ((r₀ - 1) / 2), ((3 : ℝ) / 5) ^ (2 + (fA k).1.val + (fA k).2.val)) *
      (∑ fB ∈ kunzPairChainSetB 3 m r₀ a₁,
        ∏ k : Fin ((m - 1 - r₀) / 2), ((3 : ℝ) / 5) ^ (2 + (fB k).1.val + (fB k).2.val)) ≤
      8 * ((323 : ℝ) / 200) ^ g :=
  master_kunzPairChain_le ha₁_pos
    (qz_inv := 128) (qlA := -117) (qlB := -40) (qwA1 := -87) (qKA1 := 72)
    (qwA2 := -174) (qKA2 := 35) (qwB0 := 6) (qKB0 := 6)
    (qwB1 := -97) (qKB1 := 33)
    (by norm_num [pow120Cond])
    chain_bound_D3_hi_Aexc chain_bound_D3_hi_A1 chain_bound_D3_hi_A2
    chain_bound_D3_hi_Ball chain_bound_D3_hi_B1
    (by
      dsimp only
      omega)

/-- Rescaled `(D = 3, z = 5 / 8)` reflection-pair partition bound for `D3_lo`. -/
theorem prod_kunzPairChain_D3_lo_le {g m r₀ a₁ : ℕ} (_hr₀_pos : 1 ≤ r₀) (_hr₀_lt : r₀ < m)
    (ha₁_pos : 1 ≤ a₁) (_ha₁_lt : a₁ < m) (hg_lo : 20 * m ≤ 9 * g) :
    ((8 : ℝ) / 5) ^ g *
      (∑ fA ∈ kunzPairChainSetA 3 r₀ a₁,
        ∏ k : Fin ((r₀ - 1) / 2), ((5 : ℝ) / 8) ^ (2 + (fA k).1.val + (fA k).2.val)) *
      (∑ fB ∈ kunzPairChainSetB 3 m r₀ a₁,
        ∏ k : Fin ((m - 1 - r₀) / 2), ((5 : ℝ) / 8) ^ (2 + (fB k).1.val + (fB k).2.val)) ≤
      8 * ((323 : ℝ) / 200) ^ g :=
  master_kunzPairChain_le ha₁_pos
    (qz_inv := 118) (qlA := -65) (qlB := -3) (qwA1 := -35) (qKA1 := 59)
    (qwA2 := -119) (qKA2 := 26) (qwB0 := 45) (qKB0 := 7)
    (qwB1 := -55) (qKB1 := 35)
    (by norm_num [pow120Cond])
    chain_bound_D3_lo_Aexc chain_bound_D3_lo_A1 chain_bound_D3_lo_A2
    chain_bound_D3_lo_Ball chain_bound_D3_lo_B1
    (by
      dsimp only
      omega)

/-- Rescaled `(D = 4, z = 5 / 8)` reflection-pair partition bound for `D4`. -/
theorem prod_kunzPairChain_D4_le {g m r₀ a₁ : ℕ} (_hr₀_pos : 1 ≤ r₀) (_hr₀_lt : r₀ < m)
    (ha₁_pos : 1 ≤ a₁) (_ha₁_lt : a₁ < m) :
    ((8 : ℝ) / 5) ^ g *
      (∑ fA ∈ kunzPairChainSetA 4 r₀ a₁,
        ∏ k : Fin ((r₀ - 1) / 2), ((5 : ℝ) / 8) ^ (2 + (fA k).1.val + (fA k).2.val)) *
      (∑ fB ∈ kunzPairChainSetB 4 m r₀ a₁,
        ∏ k : Fin ((m - 1 - r₀) / 2), ((5 : ℝ) / 8) ^ (2 + (fB k).1.val + (fB k).2.val)) ≤
      8 * ((323 : ℝ) / 200) ^ g :=
  master_kunzPairChain_le ha₁_pos
    (qz_inv := 118) (qlA := -129) (qlB := -65) (qwA1 := -61) (qKA1 := 66)
    (qwA2 := -117) (qKA2 := 23) (qwB0 := 28) (qKB0 := 20)
    (qwB1 := -35) (qKB1 := 59)
    (by norm_num [pow120Cond])
    chain_bound_D4_Aexc chain_bound_D4_A1 chain_bound_D4_A2
    chain_bound_D4_Ball chain_bound_D4_B1
    (by
      dsimp only
      omega)
end ConcreteRegimeCertificates

end PaperLib.AddSubmonoid
