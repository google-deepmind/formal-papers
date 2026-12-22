module

public import PaperLib.Analysis.Spectral.FormPerturbation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Degenerate Courant–Fischer Perturbation Theory with Quadratic Remainder

Variational first-order perturbation theory for families of real bilinear forms `(D_ε, M_ε)` on a
submodule `U` of a real vector space `X`, proved via spectral-gap coercivity and Cauchy–Schwarz
completion of the square without eigenvector or resolvent correctors:
1. **Block offsets**: `blockOffset`, `dipoleBlockOffset`, `blockOffset_two_mul_add_one`.
2. **Intermediate spectral gap**: `tail_gap_of_ortho_le` on `(H_{≤ l})^⊥ ∩ U` for `l ≤ L`.
3. **Degenerate first-order splitting**: `courantFischer_block_firstOrder_approx` and
   `courantFischer_sphereBlock_firstOrder_approx` (`O(ε²)` block bounds and `O(ε)` tail bound).
4. **Degenerate witness**: `threeDiagForm`, `unitThreeForm`, and
   `witness_courantFischer_block_firstOrder_approx` on `Fin 3 → ℝ`.

## Main declarations

* `TauCeti.Manifold.blockOffset`, `TauCeti.Manifold.dipoleBlockOffset`,
  `TauCeti.Manifold.blockOffset_def`, `TauCeti.Manifold.blockOffset_zero`,
  `TauCeti.Manifold.blockOffset_succ`, `TauCeti.Manifold.blockOffset_mono`,
  `TauCeti.Manifold.blockOffset_two_mul_add_one`, `TauCeti.Manifold.dipoleBlockOffset_eq`.
* `TauCeti.Manifold.tail_gap_of_ortho_le`,
  `TauCeti.Manifold.courantFischer_block_firstOrder_approx`,
  `TauCeti.Manifold.courantFischer_sphereBlock_firstOrder_approx`.
* `TauCeti.Manifold.threeDiagForm`, `TauCeti.Manifold.unitThreeForm`,
  `TauCeti.Manifold.witness_courantFischer_block_firstOrder_approx`.

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/

public section
noncomputable section
open LinearMap (BilinForm)

namespace TauCeti.Manifold

/-! ### 1. Block Index Offsets and Multiplicity Sums -/

section BlockOffset

/-- Cumulative dimension `∑ r ∈ Finset.range l, d r` of all spectral blocks strictly below `l`. -/
@[expose] def blockOffset (d : ℕ → ℕ) (l : ℕ) : ℕ := ∑ r ∈ Finset.range l, d r

/-- Ground producer evaluating `blockOffset` on multiplicities `2r + 1` at level `l = 2`. -/
@[expose] def dipoleBlockOffset : ℕ := blockOffset (fun r ↦ 2 * r + 1) 2

/-- Definitional expansion of `blockOffset`. -/
theorem blockOffset_def (d : ℕ → ℕ) (l : ℕ) : blockOffset d l = ∑ r ∈ Finset.range l, d r := rfl

/-- At level `0`, the cumulative block offset vanishes. -/
@[scoped simp] theorem blockOffset_zero (d : ℕ → ℕ) : blockOffset d 0 = 0 :=
  Finset.sum_range_zero (d ·)

/-- Stepping from block `l` to `l + 1` adds `d l` to `blockOffset d l`. -/
theorem blockOffset_succ (d : ℕ → ℕ) (l : ℕ) : blockOffset d (l + 1) = blockOffset d l + d l :=
  Finset.sum_range_succ d l

/-- Monotonicity of `blockOffset d` in the block index `l`. -/
theorem blockOffset_mono (d : ℕ → ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    blockOffset d l₁ ≤ blockOffset d l₂ := Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- For spherical-harmonic block dimensions `d r = 2 * r + 1`, `blockOffset` equals `l ^ 2`. -/
theorem blockOffset_two_mul_add_one (l : ℕ) : blockOffset (fun r ↦ 2 * r + 1) l = l ^ 2 := by
  induction l with
  | zero => simp [blockOffset_zero]
  | succ m ih =>
      rw [blockOffset_succ, ih]
      ring

/-- Explicit value `dipoleBlockOffset = 4`. -/
theorem dipoleBlockOffset_eq : dipoleBlockOffset = 4 := by
  norm_num [dipoleBlockOffset, blockOffset_two_mul_add_one]

private def sigmaSuccEquiv (d : ℕ → ℕ) (l : ℕ) :
    ((r : Fin (l + 1)) × Fin (d r.val)) ≃ ((r : Fin l) × Fin (d r.val)) ⊕ Fin (d l) where
  toFun p := if hr : p.1.val < l then Sum.inl ⟨⟨p.1.val, hr⟩, p.2⟩
    else Sum.inr (Fin.cast (congrArg d (by omega : p.1.val = l)) p.2)
  invFun | Sum.inl ⟨r, s⟩ => ⟨⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, s⟩
         | Sum.inr s => ⟨⟨l, Nat.lt_succ_self l⟩, s⟩
  left_inv := by
    rintro ⟨⟨rv, rlt⟩, s⟩
    dsimp only
    split_ifs with hr
    · rfl
    · have hreq : rv = l := by omega
      subst hreq
      rfl
  right_inv := by
    rintro (⟨⟨rv, rlt⟩, s⟩ | s)
    · simp only [rlt, ↓reduceDIte]
    · simp only [Nat.lt_irrefl l, ↓reduceDIte, Fin.cast_refl, id_eq]

private def blockSigmaEquiv (d : ℕ → ℕ) :
    (l : ℕ) → ((r : Fin l) × Fin (d r.val)) ≃ Fin (blockOffset d l)
  | 0 => { toFun := fun p ↦ Fin.elim0 p.1,
           invFun := fun q ↦ Fin.elim0 (Fin.cast (blockOffset_zero d) q),
           left_inv := fun p ↦ Fin.elim0 p.1,
           right_inv := fun q ↦ Fin.elim0 (Fin.cast (blockOffset_zero d) q) }
  | l + 1 => (sigmaSuccEquiv d l).trans ((Equiv.sumCongr (blockSigmaEquiv d l) (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (blockOffset_succ d l).symm)))
end BlockOffset

/-! ### 2. Bilinear Orthogonality, Young's Inequality, and Intermediate Gap -/
section SpectralHelpers
private theorem symm_apply_add_self {X : Type*} [AddCommGroup X] [Module ℝ X]
    {q : BilinForm ℝ X} (hq : q.IsSymm) (x y : X) :
    q (x + y) (x + y) = q x x + 2 * q x y + q y y := by
  simp only [map_add, LinearMap.add_apply, hq.eq y x]
  ring

private theorem symm_apply_add_of_ortho {X : Type*} [AddCommGroup X] [Module ℝ X]
    {q : BilinForm ℝ X} (hq : q.IsSymm) {x y : X} (hxy : q x y = 0) :
    q (x + y) (x + y) = q x x + q y y := by linarith [symm_apply_add_self hq x y]

private theorem bilin_sum_smul_diag {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    [Fintype ι] [DecidableEq ι] (q : BilinForm ℝ X) (v : ι → X) (w : ι → ℝ)
    (hdiag : ∀ i j, q (v i) (v j) = if i = j then w i else 0) (c : ι → ℝ) :
    q (∑ i, c i • v i) (∑ j, c j • v j) = ∑ i, w i * c i ^ 2 := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hdiag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : (∑ x : ι, c x * if x = i then w x else 0) = c i * w i := by simp [mul_ite]
  rw [hinner]
  ring

private theorem eig_sum_smul_eq {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    [Fintype ι] [DecidableEq ι] {U : Submodule ℝ X} {D₀ M₀ : BilinForm ℝ X}
    (v : ι → X) (w : ι → ℝ) (hvU : ∀ i, v i ∈ U)
    (hortho : ∀ i j, M₀ (v i) (v j) = if i = j then 1 else 0)
    (heig : ∀ i, ∀ z ∈ U, D₀ (v i) z = w i * M₀ (v i) z) (c : ι → ℝ) :
    M₀ (∑ i, c i • v i) (∑ j, c j • v j) = ∑ i, c i ^ 2 ∧
      D₀ (∑ i, c i • v i) (∑ j, c j • v j) = ∑ i, w i * c i ^ 2 := by
  have hM := bilin_sum_smul_diag M₀ v (fun _ ↦ 1) hortho c
  simp only [one_mul] at hM
  refine ⟨hM, bilin_sum_smul_diag D₀ v w (fun i j ↦ ?_) c⟩
  simp [heig i (v j) (hvU j), hortho i j]

private theorem bilin_sum_left_eq_zero {X ι : Type*} [AddCommGroup X] [Module ℝ X] [Fintype ι]
    (q : BilinForm ℝ X) (v : ι → X) (c : ι → ℝ) {z : X} (hz : ∀ i, q (v i) z = 0) :
    q (∑ i, c i • v i) z = 0 := by simp [map_sum, map_smul, hz]

private theorem bilin_sum_right_eq_zero {X ι : Type*} [AddCommGroup X] [Module ℝ X] [Fintype ι]
    (q : BilinForm ℝ X) (v : ι → X) (c : ι → ℝ) {x : X} (hx : ∀ i, q x (v i) = 0) :
    q x (∑ i, c i • v i) = 0 := by simp [map_sum, map_smul, hx]

private theorem young_sqrt_bound {a b γ B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 < γ) :
    B * Real.sqrt a * Real.sqrt b ≤ (γ / 4) * a + (B ^ 2 / γ) * b := by
  have hsq : 0 ≤ (γ * Real.sqrt a - 2 * B * Real.sqrt b) ^ 2 := sq_nonneg _
  have hexp : (γ * Real.sqrt a - 2 * B * Real.sqrt b) ^ 2 = γ ^ 2 * Real.sqrt a ^ 2 -
      4 * γ * (B * Real.sqrt a * Real.sqrt b) + 4 * B ^ 2 * Real.sqrt b ^ 2 := by ring
  rw [hexp, Real.sq_sqrt ha, Real.sq_sqrt hb] at hsq
  have hrhs : 4 * γ * ((γ / 4) * a + (B ^ 2 / γ) * b) = γ ^ 2 * a + 4 * B ^ 2 * b := by
    field_simp [hγ.ne']
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 4 * γ)

private theorem lam₀_nonneg_of_le_succ {L : ℕ} {lam₀ : ℕ → ℝ}
    (hlam₀ : ∀ l ≤ L, 0 ≤ lam₀ l ∧ lam₀ l < lam₀ (l + 1)) {m : ℕ} (hm : m ≤ L + 1) :
    0 ≤ lam₀ m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hlt
  · linarith [(hlam₀ L le_rfl).1, (hlam₀ L le_rfl).2]
  · exact (hlam₀ m (Nat.lt_succ_iff.mp hlt)).1

private theorem lam₀_strictMono_of_le_succ {L : ℕ} {lam₀ : ℕ → ℝ}
    (hlam₀ : ∀ l ≤ L, 0 ≤ lam₀ l ∧ lam₀ l < lam₀ (l + 1)) :
    ∀ {r m : ℕ}, r < m → m ≤ L + 1 → lam₀ r < lam₀ m := by
  intro r m hrm hm
  induction m with
  | zero => omega
  | succ k ih =>
      have hkL : k ≤ L := Nat.le_of_succ_le_succ hm
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hrm) with rfl | hrk
      · exact (hlam₀ r hkL).2
      · exact (ih hrk (Nat.le_succ_of_le hkL)).trans (hlam₀ k hkL).2

private theorem lam₀_mono_of_le_succ {L : ℕ} {lam₀ : ℕ → ℝ}
    (hlam₀ : ∀ l ≤ L, 0 ≤ lam₀ l ∧ lam₀ l < lam₀ (l + 1)) {r m : ℕ}
    (hrm : r ≤ m) (hm : m ≤ L + 1) : lam₀ r ≤ lam₀ m := by
  rcases Nat.eq_or_lt_of_le hrm with rfl | hlt
  · exact le_rfl
  · exact (lam₀_strictMono_of_le_succ hlam₀ hlt hm).le

private theorem sigma_fin_eq_iff {d : ℕ → ℕ} {n : ℕ} (p q : (r : Fin n) × Fin (d r.val)) :
    p = q ↔ p.1.val = q.1.val ∧ p.2.val = q.2.val := by
  rcases p with ⟨⟨r₁, _⟩, ⟨s₁, _⟩⟩
  rcases q with ⟨⟨r₂, _⟩, ⟨s₂, _⟩⟩
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hr, hs⟩ ↦ ?_⟩
  dsimp only at hr hs
  subst hr
  subst hs
  rfl

/-- **Intermediate block spectral gap**: if `z ∈ U` is `M₀`-orthogonal to all basis vectors
`b r j` in blocks `r ≤ l` (`l ≤ L`), then `lam₀ (l + 1) * M₀ z z ≤ D₀ z z`. -/
theorem tail_gap_of_ortho_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U : Submodule ℝ X} {D₀ M₀ : BilinForm ℝ X} {L : ℕ} {d : ℕ → ℕ} {lam₀ : ℕ → ℝ}
    {b : (l : ℕ) → Fin (d l) → X} (hD₀_symm : D₀.IsSymm) (hM₀_symm : M₀.IsSymm)
    (hM₀_pos : M₀.IsPosDefOn U) (hlam₀ : ∀ l ≤ L, 0 ≤ lam₀ l ∧ lam₀ l < lam₀ (l + 1))
    (hb_mem : ∀ l ≤ L, ∀ j : Fin (d l), b l j ∈ U)
    (hM₀_ortho : ∀ l₁ ≤ L, ∀ l₂ ≤ L, ∀ (j₁ : Fin (d l₁)) (j₂ : Fin (d l₂)),
      M₀ (b l₁ j₁) (b l₂ j₂) = if l₁ = l₂ ∧ j₁.val = j₂.val then 1 else 0)
    (hD₀_eig : ∀ l ≤ L, ∀ j : Fin (d l), ∀ v ∈ U, D₀ (b l j) v = lam₀ l * M₀ (b l j) v)
    (htail : ∀ z ∈ U, (∀ l ≤ L, ∀ j : Fin (d l), M₀ (b l j) z = 0) →
      lam₀ (L + 1) * M₀ z z ≤ D₀ z z)
    {l : ℕ} (hl : l ≤ L) {z : X} (hz : z ∈ U)
    (horth : ∀ r ≤ l, ∀ j : Fin (d r), M₀ (b r j) z = 0) : lam₀ (l + 1) * M₀ z z ≤ D₀ z z := by
  let coeff : ((r : Fin (L + 1)) × Fin (d r.val)) → ℝ :=
    fun p ↦ if l < p.1.val then M₀ (b p.1.val p.2) z else 0
  let w : X := ∑ p : (r : Fin (L + 1)) × Fin (d r.val), coeff p • b p.1.val p.2
  let zt : X := z - w
  have hw_mem : w ∈ U := Submodule.sum_mem U fun p _ ↦
    U.smul_mem (coeff p) (hb_mem p.1.val (Nat.lt_succ_iff.mp p.1.isLt) p.2)
  have hzt_mem : zt ∈ U := U.sub_mem hz hw_mem
  have hp_ortho : ∀ p q : (r : Fin (L + 1)) × Fin (d r.val),
      M₀ (b p.1.val p.2) (b q.1.val q.2) = if p = q then 1 else 0 := fun p q ↦ by
    rw [hM₀_ortho p.1.val (Nat.lt_succ_iff.mp p.1.isLt) q.1.val
        (Nat.lt_succ_iff.mp q.1.isLt) p.2 q.2]
    simp only [← sigma_fin_eq_iff p q]
  have hzt_orth : ∀ r₀ ≤ L, ∀ j₀ : Fin (d r₀), M₀ (b r₀ j₀) zt = 0 := fun r₀ hr₀ j₀ ↦ by
    let p₀ : (r : Fin (L + 1)) × Fin (d r.val) := ⟨⟨r₀, Nat.lt_succ_of_le hr₀⟩, j₀⟩
    have hw_eval : M₀ (b r₀ j₀) w = coeff p₀ := by
      change M₀ (b p₀.1.val p₀.2) (∑ p, coeff p • b p.1.val p.2) = coeff p₀
      simp only [map_sum, map_smul, smul_eq_mul, hp_ortho p₀]
      simp [mul_ite]
    change M₀ (b r₀ j₀) (z - w) = 0
    rw [map_sub, hw_eval]
    dsimp only [coeff, p₀]
    split_ifs with hlt
    · ring
    · rw [horth r₀ (by omega) j₀, sub_zero]
  have hM_w_zt : M₀ w zt = 0 := bilin_sum_left_eq_zero M₀ (fun p ↦ b p.1.val p.2) coeff fun p ↦
    hzt_orth p.1.val (Nat.lt_succ_iff.mp p.1.isLt) p.2
  have hD_w_zt : D₀ w zt = 0 := bilin_sum_left_eq_zero D₀ (fun p ↦ b p.1.val p.2) coeff fun p ↦ by
    rw [hD₀_eig p.1.val (Nat.lt_succ_iff.mp p.1.isLt) p.2 zt hzt_mem,
      hzt_orth p.1.val (Nat.lt_succ_iff.mp p.1.isLt) p.2, mul_zero]
  obtain ⟨hMw, hDw⟩ := eig_sum_smul_eq (fun p : (r : Fin (L + 1)) × Fin (d r.val) ↦ b p.1.val p.2)
    (fun p ↦ lam₀ p.1.val) (fun p ↦ hb_mem p.1.val (Nat.lt_succ_iff.mp p.1.isLt) p.2) hp_ortho
    (fun p v hv ↦ hD₀_eig p.1.val (Nat.lt_succ_iff.mp p.1.isLt) p.2 v hv) coeff
  have hw_gap : lam₀ (l + 1) * M₀ w w ≤ D₀ w w := by
    rw [hMw, hDw, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hlt : l < p.1.val
    · exact mul_le_mul_of_nonneg_right
        (lam₀_mono_of_le_succ hlam₀ (Nat.succ_le_of_lt hlt) (Nat.le_of_lt p.1.isLt))
        (sq_nonneg (coeff p))
    · simp [coeff, hlt]
  have hzt_gap : lam₀ (l + 1) * M₀ zt zt ≤ D₀ zt zt :=
    (mul_le_mul_of_nonneg_right (lam₀_mono_of_le_succ hlam₀ (Nat.succ_le_succ hl) le_rfl)
      (hM₀_pos.isNonnegOn zt hzt_mem)).trans (htail zt hzt_mem hzt_orth)
  rw [(add_sub_cancel w z).symm, symm_apply_add_of_ortho hM₀_symm hM_w_zt,
    symm_apply_add_of_ortho hD₀_symm hD_w_zt, mul_add]
  exact add_le_add hw_gap hzt_gap

end SpectralHelpers
/-! ### 3. First-Order Degenerate Courant–Fischer Perturbation Theorem -/
section BlockPerturbHelpers

private theorem self_bilin_le_of_sqrt_cs {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U : Submodule ℝ X} {Q Q₀ : BilinForm ℝ X} {C₀ : ℝ} (hQ₀ : Q₀.IsNonnegOn U)
    (hcs : ∀ u ∈ U, ∀ v ∈ U, |Q u v| ≤ C₀ * Real.sqrt (Q₀ u u) * Real.sqrt (Q₀ v v))
    {u : X} (hu : u ∈ U) : |Q u u| ≤ C₀ * Q₀ u u := by
  have h := hcs u hu u hu
  rwa [mul_assoc, Real.mul_self_sqrt (hQ₀ u hu)] at h

private theorem shift_abs_bound {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U : Submodule ℝ X} {D₀ M₀ D₁ M₁ : BilinForm ℝ X} {L : ℕ} {d : ℕ → ℕ} {lam₀ : ℕ → ℝ}
    {b : (l : ℕ) → Fin (d l) → X} {μ : (l : ℕ) → Fin (d l) → ℝ} {C₀ Λ_max : ℝ}
    (hM₀_pos : M₀.IsPosDefOn U) (hD₀_nonneg : D₀.IsNonnegOn U)
    (hlam₀ : ∀ l ≤ L, 0 ≤ lam₀ l ∧ lam₀ l < lam₀ (l + 1))
    (hb_mem : ∀ l ≤ L, ∀ j : Fin (d l), b l j ∈ U)
    (hM₀_ortho : ∀ l₁ ≤ L, ∀ l₂ ≤ L, ∀ (j₁ : Fin (d l₁)) (j₂ : Fin (d l₂)),
      M₀ (b l₁ j₁) (b l₂ j₂) = if l₁ = l₂ ∧ j₁.val = j₂.val then 1 else 0)
    (hD₀_eig : ∀ l ≤ L, ∀ j : Fin (d l), ∀ v ∈ U, D₀ (b l j) v = lam₀ l * M₀ (b l j) v)
    (hD₁_diag : ∀ l ≤ L, ∀ i j : Fin (d l),
      D₁ (b l i) (b l j) - lam₀ l * M₁ (b l i) (b l j) = if i = j then μ l i else 0)
    (hM₁_cs : ∀ u ∈ U, ∀ v ∈ U, |M₁ u v| ≤ C₀ * Real.sqrt (M₀ u u) * Real.sqrt (M₀ v v))
    (hD₁_cs : ∀ u ∈ U, ∀ v ∈ U, |D₁ u v| ≤ C₀ * Real.sqrt (D₀ u u) * Real.sqrt (D₀ v v))
    {l : ℕ} (hl : l ≤ L) (hΛ : lam₀ l ≤ Λ_max) (j : Fin (d l)) : |μ l j| ≤ 2 * C₀ * Λ_max := by
  have hmem : b l j ∈ U := hb_mem l hl j
  have hM1 : M₀ (b l j) (b l j) = 1 := by simpa using hM₀_ortho l hl l hl j j
  have hD1 : D₀ (b l j) (b l j) = lam₀ l := by rw [hD₀_eig l hl j (b l j) hmem, hM1, mul_one]
  have hD₁_le : |D₁ (b l j) (b l j)| ≤ C₀ * lam₀ l := by
    simpa [hD1] using self_bilin_le_of_sqrt_cs hD₀_nonneg hD₁_cs hmem
  have hM₁_le : |M₁ (b l j) (b l j)| ≤ C₀ := by
    simpa [hM1] using self_bilin_le_of_sqrt_cs hM₀_pos.isNonnegOn hM₁_cs hmem
  have hlam_nn : 0 ≤ lam₀ l := (hlam₀ l hl).1
  rw [show μ l j = D₁ (b l j) (b l j) - lam₀ l * M₁ (b l j) (b l j) by
    simpa using (hD₁_diag l hl j j).symm]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hlam_nn]
  nlinarith [mul_le_mul_of_nonneg_left hM₁_le hlam_nn,
    mul_le_mul_of_nonneg_left hΛ ((abs_nonneg _).trans hM₁_le)]

private theorem perturbed_form_diff_bounds {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U : Submodule ℝ X} {D₀ M₀ D₁ M₁ Dε Mε : BilinForm ℝ X} {C₀ ε lam μ_val Λ_max M_μ K : ℝ}
    (hM₀_pos : M₀.IsPosDefOn U)
    (hM₁_cs : ∀ u ∈ U, ∀ v ∈ U, |M₁ u v| ≤ C₀ * Real.sqrt (M₀ u u) * Real.sqrt (M₀ v v))
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1) (hM_μ_pos : 0 < M_μ) (hK_pos : 0 < K)
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ Λ_max) (hμ_bd : |μ_val| ≤ M_μ)
    (hMε_half : ∀ u ∈ U, (1 / 2) * M₀ u u ≤ Mε u u)
    (hM_rem_ε : ∀ u ∈ U, |Mε u u - (M₀ u u + ε * M₁ u u)| ≤ C₀ * ε ^ 2 * M₀ u u)
    (hD_rem_ε : ∀ u ∈ U, |Dε u u - (D₀ u u + ε * D₁ u u)| ≤ C₀ * ε ^ 2 * D₀ u u)
    {u : X} (huU : u ∈ U) :
    (Dε u u - (lam + μ_val * ε + K * ε ^ 2) * Mε u u ≤
      (D₀ u u - lam * M₀ u u) + ε * (D₁ u u - lam * M₁ u u - μ_val * M₀ u u) +
        C₀ * ε ^ 2 * D₀ u u + (Λ_max + 2 * M_μ) * C₀ * ε ^ 2 * M₀ u u -
        (K / 2) * ε ^ 2 * M₀ u u) ∧
    ((D₀ u u - lam * M₀ u u) + ε * (D₁ u u - lam * M₁ u u - μ_val * M₀ u u) -
        C₀ * ε ^ 2 * D₀ u u - (Λ_max + 2 * M_μ) * C₀ * ε ^ 2 * M₀ u u +
        (K / 2) * ε ^ 2 * M₀ u u ≤
      Dε u u - (lam + μ_val * ε - K * ε ^ 2) * Mε u u) := by
  set R_M : ℝ := Mε u u - (M₀ u u + ε * M₁ u u)
  have hMε_eq : M₀ u u + ε * M₁ u u + R_M = Mε u u := add_sub_cancel _ _
  have hlam_μ_abs : |lam + μ_val * ε| ≤ Λ_max + M_μ := (abs_add_le _ _).trans (by
    rw [abs_of_nonneg hlam_nn, abs_mul, abs_of_pos hε_pos]
    nlinarith)
  have hRM_abs : |(lam + μ_val * ε) * R_M| ≤ (Λ_max + M_μ) * C₀ * ε ^ 2 * M₀ u u := by
    rw [abs_mul]
    exact (mul_le_mul hlam_μ_abs (hM_rem_ε u huU) (abs_nonneg _) (by linarith)).trans_eq (by ring)
  have hμM₁_abs : |ε ^ 2 * μ_val * M₁ u u| ≤ M_μ * C₀ * ε ^ 2 * M₀ u u := by
    rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hε_pos)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hμ_bd (sq_nonneg ε))
      (self_bilin_le_of_sqrt_cs hM₀_pos.isNonnegOn hM₁_cs huU)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hK_abs : (K / 2) * ε ^ 2 * M₀ u u ≤ K * ε ^ 2 * Mε u u := by
    linarith [mul_le_mul_of_nonneg_left (hMε_half u huU) (mul_nonneg hK_pos.le (sq_nonneg ε))]
  obtain ⟨hD_lo, hD_hi⟩ := abs_le.mp (hD_rem_ε u huU)
  obtain ⟨hRM_lo, hRM_hi⟩ := abs_le.mp hRM_abs
  obtain ⟨hμM_lo, hμM_hi⟩ := abs_le.mp hμM₁_abs
  have hlin_M : (lam + μ_val * ε) * Mε u u = lam * M₀ u u +
      ε * (lam * M₁ u u + μ_val * M₀ u u) + (lam + μ_val * ε) * R_M + ε ^ 2 * μ_val * M₁ u u := by
    rw [← hMε_eq]
    ring
  have hexp_hi := add_mul (lam + μ_val * ε) (K * ε ^ 2) (Mε u u)
  have hexp_lo := sub_mul (lam + μ_val * ε) (K * ε ^ 2) (Mε u u)
  exact ⟨by linarith, by linarith⟩

section WithBlockContext

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
  {U : Submodule ℝ X} {D₀ M₀ D₁ M₁ : BilinForm ℝ X} {L : ℕ} {d : ℕ → ℕ} {lam₀ : ℕ → ℝ}
  {b : (l : ℕ) → Fin (d l) → X} {μ : (l : ℕ) → Fin (d l) → ℝ} {C₀ : ℝ}
  (hD₀_symm : D₀.IsSymm) (hM₀_symm : M₀.IsSymm) (hD₁_symm : D₁.IsSymm) (hM₁_symm : M₁.IsSymm)
  (hM₀_pos : M₀.IsPosDefOn U) (hD₀_nonneg : D₀.IsNonnegOn U)
  (hlam₀ : ∀ l ≤ L, 0 ≤ lam₀ l ∧ lam₀ l < lam₀ (l + 1))
  (hb_mem : ∀ l ≤ L, ∀ j : Fin (d l), b l j ∈ U) (hμ_mono : ∀ l ≤ L, Monotone (μ l))
  (hM₀_ortho : ∀ l₁ ≤ L, ∀ l₂ ≤ L, ∀ (j₁ : Fin (d l₁)) (j₂ : Fin (d l₂)),
    M₀ (b l₁ j₁) (b l₂ j₂) = if l₁ = l₂ ∧ j₁.val = j₂.val then 1 else 0)
  (hD₀_eig : ∀ l ≤ L, ∀ j : Fin (d l), ∀ v ∈ U, D₀ (b l j) v = lam₀ l * M₀ (b l j) v)
  (hD₁_diag : ∀ l ≤ L, ∀ i j : Fin (d l),
    D₁ (b l i) (b l j) - lam₀ l * M₁ (b l i) (b l j) = if i = j then μ l i else 0)
  (hM₁_cs : ∀ u ∈ U, ∀ v ∈ U, |M₁ u v| ≤ C₀ * Real.sqrt (M₀ u u) * Real.sqrt (M₀ v v))
  (hD₁_cs : ∀ u ∈ U, ∀ v ∈ U, |D₁ u v| ≤ C₀ * Real.sqrt (D₀ u u) * Real.sqrt (D₀ v v))
  (hC₀ : 0 < C₀)

include hD₀_symm hM₀_symm hD₁_symm hM₁_symm hM₀_pos hD₀_nonneg hlam₀ hb_mem hμ_mono
  hM₀_ortho hD₀_eig hD₁_diag hM₁_cs hD₁_cs hC₀

private theorem block_upper_rayleigh {Dε Mε : BilinForm ℝ X} {ε Λ_max γ_min M_μ K : ℝ}
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1) (hΛ_pos : 0 < Λ_max) (hγ_pos : 0 < γ_min)
    (hM_μ_pos : 0 < M_μ) (hK_pos : 0 < K) (hγ_le : ∀ m ≤ L, γ_min ≤ lam₀ (m + 1) - lam₀ m)
    (hA₁_ε_le : (2 * C₀ * Λ_max + M_μ) * ε ≤ γ_min / 4)
    (hK_up : C₀ * Λ_max + (Λ_max + 2 * M_μ) * C₀ + (4 * C₀ * Λ_max) ^ 2 / γ_min ≤ K / 2)
    (hMε_half : ∀ u ∈ U, (1 / 2) * M₀ u u ≤ Mε u u)
    (hMε_pos : Mε.IsPosDefOn U) (hDε_nonneg : Dε.IsNonnegOn U)
    (hM_rem_ε : ∀ u ∈ U, |Mε u u - (M₀ u u + ε * M₁ u u)| ≤ C₀ * ε ^ 2 * M₀ u u)
    (hD_rem_ε : ∀ u ∈ U, |Dε u u - (D₀ u u + ε * D₁ u u)| ≤ C₀ * ε ^ 2 * D₀ u u)
    {l : ℕ} (hl : l ≤ L) (hlam_l_le : lam₀ l ≤ Λ_max) (j : Fin (d l)) (hμ_bound : |μ l j| ≤ M_μ) :
    (Dε.courantFischerSet Mε U (blockOffset d l + j.val)).Nonempty ∧
      Dε.courantFischer Mε U (blockOffset d l + j.val) ≤ lam₀ l + μ l j * ε + K * ε ^ 2 := by
  set k : ℕ := blockOffset d l + j.val
  have hlam_l_nn : 0 ≤ lam₀ l := (hlam₀ l hl).1
  let eUpIdx : (((r : Fin l) × Fin (d r.val)) ⊕ Fin (j.val + 1)) ≃ Fin (k + 1) :=
    (Equiv.sumCongr (blockSigmaEquiv d l) (Equiv.refl (Fin (j.val + 1)))).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_assoc (blockOffset d l) j.val 1).symm))
  let rawUp : (((r : Fin l) × Fin (d r.val)) ⊕ Fin (j.val + 1)) → X
    | Sum.inl p => b p.1.val p.2
    | Sum.inr t => b l ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩
  let eUp : Fin (k + 1) → X := fun p ↦ rawUp (eUpIdx.symm p)
  have hraw_mem : ∀ q, rawUp q ∈ U := by
    rintro (p | t)
    · exact hb_mem p.1.val (p.1.isLt.le.trans hl) p.2
    · exact hb_mem l hl ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩
  have hp_ortho : ∀ p₁ p₂ : (r : Fin l) × Fin (d r.val),
      M₀ (b p₁.1.val p₁.2) (b p₂.1.val p₂.2) = if p₁ = p₂ then 1 else 0 := fun p₁ p₂ ↦ by
    rw [hM₀_ortho p₁.1.val (p₁.1.isLt.le.trans hl) p₂.1.val (p₂.1.isLt.le.trans hl) p₁.2 p₂.2]
    simp only [← sigma_fin_eq_iff p₁ p₂]
  have ht_ortho : ∀ t₁ t₂ : Fin (j.val + 1), M₀ (b l ⟨t₁.val, Nat.lt_of_lt_of_le t₁.isLt j.isLt⟩)
      (b l ⟨t₂.val, Nat.lt_of_lt_of_le t₂.isLt j.isLt⟩) = if t₁ = t₂ then 1 else 0 := fun t₁ t₂ ↦ by
    simpa [Fin.ext_iff] using hM₀_ortho l hl l hl ⟨t₁.val, Nat.lt_of_lt_of_le t₁.isLt j.isLt⟩
      ⟨t₂.val, Nat.lt_of_lt_of_le t₂.isLt j.isLt⟩
  have hraw_ortho : ∀ q₁ q₂, M₀ (rawUp q₁) (rawUp q₂) = if q₁ = q₂ then 1 else 0 := by
    rintro (p₁ | t₁) (p₂ | t₂)
    · simpa [rawUp] using hp_ortho p₁ p₂
    · simpa [rawUp, ne_of_lt p₁.1.isLt] using
        hM₀_ortho p₁.1.val (p₁.1.isLt.le.trans hl) l hl p₁.2 ⟨t₂.val, Nat.lt_of_lt_of_le t₂.isLt
            j.isLt⟩
    · simpa [rawUp, ne_of_gt p₂.1.isLt] using
        hM₀_ortho l hl p₂.1.val
            (p₂.1.isLt.le.trans hl) ⟨t₁.val, Nat.lt_of_lt_of_le t₁.isLt j.isLt⟩ p₂.2
    · simpa [rawUp] using ht_ortho t₁ t₂
  have heUp_ortho : ∀ p₁ p₂ : Fin (k + 1),
      M₀ (eUp p₁) (eUp p₂) = if p₁ = p₂ then 1 else 0 := fun p₁ p₂ ↦ by
    simpa [eUp, eUpIdx.symm.injective.eq_iff] using hraw_ortho (eUpIdx.symm p₁) (eUpIdx.symm p₂)
  have hli_up := LinearMap.BilinForm.linearIndependent_of_b_orthonormal M₀ heUp_ortho
  let W_up : Submodule ℝ X := Submodule.span ℝ (Set.range eUp)
  have hW_up_U : W_up ≤ U := Submodule.span_le.mpr (by
    rintro _ ⟨p, rfl⟩
    exact hraw_mem (eUpIdx.symm p))
  have hW_up_fin : Module.Finite ℝ W_up := Module.Finite.span_of_finite ℝ (Set.finite_range eUp)
  have hW_up_dim : Module.finrank ℝ W_up = k + 1 :=
    (finrank_span_eq_card hli_up).trans (Fintype.card_fin _)
  have hcf_ne : (Dε.courantFischerSet Mε U k).Nonempty :=
    ⟨Dε.subspaceRayleighSup Mε W_up, W_up, ⟨hW_up_U, hW_up_fin, hW_up_dim⟩, rfl⟩
  have hcf_bdd := LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg hDε_nonneg hMε_pos k
  refine ⟨hcf_ne, LinearMap.BilinForm.courantFischer_le_of_subspace hW_up_U hW_up_dim hMε_pos
    hcf_bdd fun u huW ↦ ?_⟩
  have huU : u ∈ U := hW_up_U huW
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huW
  let c_lo : ((r : Fin l) × Fin (d r.val)) → ℝ := fun p ↦ c (eUpIdx (Sum.inl p))
  let c_hi : Fin (j.val + 1) → ℝ := fun t ↦ c (eUpIdx (Sum.inr t))
  let x : X := ∑ p : (r : Fin l) × Fin (d r.val), c_lo p • b p.1.val p.2
  let y : X := ∑ t : Fin (j.val + 1), c_hi t • b l ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩
  have hu_eq : (∑ p : Fin (k + 1), c p • eUp p) = x + y := by
    rw [Fintype.sum_equiv eUpIdx.symm (fun p : Fin (k + 1) ↦ c p • rawUp (eUpIdx.symm p))
      (fun q ↦ c (eUpIdx q) • rawUp q) (fun p ↦ by simp), Fintype.sum_sum_type]
  have hxU : x ∈ U :=
    Submodule.sum_mem U fun p _ ↦ U.smul_mem (c_lo p) (hb_mem p.1.val (p.1.isLt.le.trans hl) p.2)
  have hyU : y ∈ U := Submodule.sum_mem U fun t _ ↦
    U.smul_mem (c_hi t) (hb_mem l hl ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩)
  have hpy_zero : ∀ p : (r : Fin l) × Fin (d r.val), M₀ (b p.1.val p.2) y = 0 := fun p ↦
    bilin_sum_right_eq_zero M₀ (fun t : Fin (j.val +
        1) ↦ b l ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩)
      c_hi fun t ↦ by
        simpa [ne_of_lt p.1.isLt] using
          hM₀_ortho p.1.val (p.1.isLt.le.trans hl) l hl p.2 ⟨t.val, Nat.lt_of_lt_of_le t.isLt
              j.isLt⟩
  have hM_xy : M₀ x y = 0 := bilin_sum_left_eq_zero M₀ (fun p ↦ b p.1.val p.2) c_lo hpy_zero
  have hD_xy : D₀ x y = 0 := bilin_sum_left_eq_zero D₀ (fun p ↦ b p.1.val p.2) c_lo fun p ↦ by
    rw [hD₀_eig p.1.val (p.1.isLt.le.trans hl) p.2 y hyU, hpy_zero p, mul_zero]
  obtain ⟨hM_xx, hD_xx⟩ := eig_sum_smul_eq (fun p : (r : Fin l) × Fin (d r.val) ↦ b p.1.val p.2)
    (fun p ↦ lam₀ p.1.val) (fun p ↦ hb_mem p.1.val (p.1.isLt.le.trans hl) p.2) hp_ortho
    (fun p v hv ↦ hD₀_eig p.1.val (p.1.isLt.le.trans hl) p.2 v hv) c_lo
  obtain ⟨hM_yy, hD_yy_sum⟩ := eig_sum_smul_eq
    (fun t : Fin (j.val + 1) ↦ b l ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩) (fun _ ↦ lam₀ l)
    (fun t ↦ hb_mem l hl ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩) ht_ortho
    (fun t v hv ↦ hD₀_eig l hl ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩ v hv) c_hi
  have hD_yy : D₀ y y = lam₀ l * M₀ y y := by rw [hD_yy_sum, hM_yy, Finset.mul_sum]
  have hD_xx_gap : D₀ x x ≤ (lam₀ l - γ_min) * M₀ x x := by
    rw [hD_xx, hM_xx, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hlt_l : p.1.val < l := p.1.isLt
    have h1 : lam₀ p.1.val ≤ lam₀ (l - 1) := lam₀_mono_of_le_succ hlam₀ (by omega) (by omega)
    have hg := hγ_le (l - 1) (by omega)
    rw [show l - 1 + 1 = l by omega] at hg
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (c_lo p))
  have hMx_nn : 0 ≤ M₀ x x := hM₀_pos.isNonnegOn x hxU
  have hMy_nn : 0 ≤ M₀ y y := hM₀_pos.isNonnegOn y hyU
  have hD_xx_le : D₀ x x ≤ Λ_max * M₀ x x :=
    hD_xx_gap.trans (mul_le_mul_of_nonneg_right (by linarith) hMx_nn)
  have hD_yy_le : D₀ y y ≤ Λ_max * M₀ y y :=
    hD_yy.trans_le (mul_le_mul_of_nonneg_right hlam_l_le hMy_nn)
  have hD₁_yy : D₁ y y - lam₀ l * M₁ y y ≤ μ l j * M₀ y y := by
    have ht_Q : ∀ t₁ t₂ : Fin (j.val + 1),
        (D₁ - lam₀ l • M₁) (b l ⟨t₁.val, Nat.lt_of_lt_of_le t₁.isLt j.isLt⟩)
          (b l ⟨t₂.val, Nat.lt_of_lt_of_le t₂.isLt j.isLt⟩) =
        if t₁ = t₂ then μ l ⟨t₁.val, Nat.lt_of_lt_of_le t₁.isLt j.isLt⟩ else 0 := fun t₁ t₂ ↦ by
      simpa [Fin.ext_iff] using
        hD₁_diag l hl ⟨t₁.val, Nat.lt_of_lt_of_le t₁.isLt j.isLt⟩ ⟨t₂.val, Nat.lt_of_lt_of_le
            t₂.isLt j.isLt⟩
    change (D₁ - lam₀ l • M₁) y y ≤ μ l j * M₀ y y
    rw [bilin_sum_smul_diag (D₁ - lam₀ l • M₁)
      (fun t ↦ b l ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩)
      (fun t ↦ μ l ⟨t.val, Nat.lt_of_lt_of_le t.isLt j.isLt⟩) ht_Q c_hi, hM_yy, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
      (hμ_mono l hl (Fin.mk_le_of_le_val (Nat.lt_succ_iff.mp t.isLt))) (sq_nonneg (c_hi t))
  rw [hu_eq] at huU ⊢
  have hM_uu : M₀ (x + y) (x + y) = M₀ x x + M₀ y y := symm_apply_add_of_ortho hM₀_symm hM_xy
  have hD_uu : D₀ (x + y) (x + y) = D₀ x x + D₀ y y := symm_apply_add_of_ortho hD₀_symm hD_xy
  have hD_uu_le : D₀ (x + y) (x + y) ≤ Λ_max * M₀ (x + y) (x + y) :=
    hD_uu.trans_le ((add_le_add hD_xx_le hD_yy_le).trans_eq (by rw [hM_uu, mul_add]))
  have hxx_lin : D₁ x x - lam₀ l * M₁ x x - μ l j * M₀ x x ≤ (2 * C₀ * Λ_max + M_μ) * M₀ x x := by
    have h1 : D₁ x x ≤ C₀ * Λ_max * M₀ x x := by
      linarith [le_abs_self (D₁ x x), self_bilin_le_of_sqrt_cs hD₀_nonneg hD₁_cs hxU,
        mul_le_mul_of_nonneg_left hD_xx_le hC₀.le,
        show C₀ * (Λ_max * M₀ x x) = C₀ * Λ_max * M₀ x x by ring]
    have h2 : -(lam₀ l * M₁ x x) ≤ C₀ * Λ_max * M₀ x x := by
      have hm := (neg_le_abs _).trans (self_bilin_le_of_sqrt_cs hM₀_pos.isNonnegOn hM₁_cs hxU)
      linarith [(mul_le_mul_of_nonneg_left hm hlam_l_nn).trans
        (mul_le_mul_of_nonneg_right hlam_l_le (mul_nonneg hC₀.le hMx_nn)),
        show Λ_max * (C₀ * M₀ x x) = C₀ * Λ_max * M₀ x x by ring,
        show lam₀ l * (-M₁ x x) = -(lam₀ l * M₁ x x) by ring]
    have h3 : -(μ l j * M₀ x x) ≤ M_μ * M₀ x x := by
      linarith [mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hμ_bound) hMx_nn,
        show (-μ l j) * M₀ x x = -(μ l j * M₀ x x) by ring]
    linarith [show (2 * C₀ * Λ_max + M_μ) * M₀ x x =
      2 * (C₀ * Λ_max * M₀ x x) + M_μ * M₀ x x by ring]
  have hcross : 2 * ε * (D₁ x y - lam₀ l * M₁ x y) ≤
      (γ_min / 4) * M₀ x x + ((4 * C₀ * Λ_max) ^ 2 / γ_min) * ε ^ 2 * M₀ y y := by
    have hsq_x := (Real.sqrt_le_sqrt hD_xx_le).trans_eq (Real.sqrt_mul hΛ_pos.le _)
    have hsq_y := (Real.sqrt_le_sqrt hD_yy_le).trans_eq (Real.sqrt_mul hΛ_pos.le _)
    have hd_xy : |D₁ x y| ≤ C₀ * Λ_max * Real.sqrt (M₀ x x) * Real.sqrt (M₀ y y) :=
      calc |D₁ x y| ≤ C₀ * (Real.sqrt (D₀ x x) * Real.sqrt (D₀ y y)) := by
              linarith [hD₁_cs x hxU y hyU]
        _ ≤ C₀ * ((Real.sqrt Λ_max * Real.sqrt (M₀ x x)) *
              (Real.sqrt Λ_max * Real.sqrt (M₀ y y))) := mul_le_mul_of_nonneg_left
                (mul_le_mul hsq_x hsq_y (Real.sqrt_nonneg _) (by positivity)) hC₀.le
        _ = C₀ * (Real.sqrt Λ_max * Real.sqrt Λ_max) *
              Real.sqrt (M₀ x x) * Real.sqrt (M₀ y y) := by ring
        _ = C₀ * Λ_max * Real.sqrt (M₀ x x) * Real.sqrt (M₀ y y) := by
              rw [Real.mul_self_sqrt hΛ_pos.le]
    have hm_xy : lam₀ l * |M₁ x y| ≤ C₀ * Λ_max * Real.sqrt (M₀ x x) * Real.sqrt (M₀ y y) := by
      linarith [(mul_le_mul_of_nonneg_left (hM₁_cs x hxU y hyU) hlam_l_nn).trans
        (mul_le_mul_of_nonneg_right hlam_l_le (by positivity)),
        show Λ_max * (C₀ * Real.sqrt (M₀ x x) * Real.sqrt (M₀ y y)) =
          C₀ * Λ_max * Real.sqrt (M₀ x x) * Real.sqrt (M₀ y y) by ring]
    have habs : D₁ x y - lam₀ l * M₁ x y ≤
        2 * C₀ * Λ_max * Real.sqrt (M₀ x x) * Real.sqrt (M₀ y y) := by
      have h2 : lam₀ l * (-M₁ x y) ≤ lam₀ l * |M₁ x y| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) hlam_l_nn
      linarith [le_abs_self (D₁ x y), show -(lam₀ l * M₁ x y) = lam₀ l * (-M₁ x y) by ring]
    have hcomb : 2 * ε * (D₁ x y - lam₀ l * M₁ x y) ≤
        (4 * C₀ * Λ_max * ε) * Real.sqrt (M₀ x x) * Real.sqrt (M₀ y y) := by
      linarith [mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2 * ε),
        show 2 * ε * (2 * C₀ * Λ_max * Real.sqrt (M₀ x x) * Real.sqrt (M₀ y y)) =
          (4 * C₀ * Λ_max * ε) * Real.sqrt (M₀ x x) * Real.sqrt (M₀ y y) by ring]
    linarith [hcomb.trans (young_sqrt_bound hMx_nn hMy_nn hγ_pos (B := 4 * C₀ * Λ_max * ε)),
      show (4 * C₀ * Λ_max * ε) ^ 2 / γ_min * M₀ y y =
        ((4 * C₀ * Λ_max) ^ 2 / γ_min) * ε ^ 2 * M₀ y y by ring]
  have hstep1 := (perturbed_form_diff_bounds hM₀_pos hM₁_cs hε_pos hε_lt_one hM_μ_pos hK_pos
    hlam_l_nn hlam_l_le hμ_bound hMε_half hM_rem_ε hD_rem_ε huU).1
  have h0_part : D₀ (x + y) (x + y) - lam₀ l * M₀ (x + y) (x + y) ≤ -γ_min * M₀ x x := by
    rw [hD_uu, hM_uu, hD_yy]
    linarith [hD_xx_gap]
  have h1_part : ε * (D₁ (x + y) (x + y) - lam₀ l * M₁ (x + y) (x + y) -
      μ l j * M₀ (x + y) (x + y)) ≤
      (γ_min / 2) * M₀ x x + ((4 * C₀ * Λ_max) ^ 2 / γ_min) * ε ^ 2 * M₀ y y := by
    have hD₁_exp : D₁ (x + y) (x + y) - lam₀ l * M₁ (x + y) (x + y) -
        μ l j * M₀ (x + y) (x + y) = (D₁ y y - lam₀ l * M₁ y y - μ l j * M₀ y y) +
          (D₁ x x - lam₀ l * M₁ x x - μ l j * M₀ x x) + 2 * (D₁ x y - lam₀ l * M₁ x y) := by
      rw [symm_apply_add_self hD₁_symm x y, symm_apply_add_self hM₁_symm x y, hM_uu]
      ring
    rw [hD₁_exp, mul_add, mul_add]
    have hyy_nonpos : ε * (D₁ y y - lam₀ l * M₁ y y - μ l j * M₀ y y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε_pos.le (by linarith [hD₁_yy])
    have hxx_ep : ε * (D₁ x x - lam₀ l * M₁ x x - μ l j * M₀ x x) ≤ (γ_min / 4) * M₀ x x := by
      linarith [mul_le_mul_of_nonneg_left hxx_lin hε_pos.le,
        mul_le_mul_of_nonneg_right hA₁_ε_le hMx_nn,
        show ε * ((2 * C₀ * Λ_max + M_μ) * M₀ x x) =
          (2 * C₀ * Λ_max + M_μ) * ε * M₀ x x by ring]
    linarith [hcross, show ε * (2 * (D₁ x y - lam₀ l * M₁ x y)) =
      2 * ε * (D₁ x y - lam₀ l * M₁ x y) by ring]
  have hCD_part : C₀ * ε ^ 2 * D₀ (x + y) (x + y) ≤ C₀ * Λ_max * ε ^ 2 * M₀ (x + y) (x + y) := by
    linarith [mul_le_mul_of_nonneg_left hD_uu_le (by positivity : 0 ≤ C₀ * ε ^ 2),
      show C₀ * ε ^ 2 * (Λ_max * M₀ (x + y) (x + y)) =
        C₀ * Λ_max * ε ^ 2 * M₀ (x + y) (x + y) by ring]
  have hB_uu : ((4 * C₀ * Λ_max) ^ 2 / γ_min) * ε ^ 2 * M₀ y y ≤
      ((4 * C₀ * Λ_max) ^ 2 / γ_min) * ε ^ 2 * M₀ (x + y) (x + y) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hK_mul := mul_le_mul_of_nonneg_right hK_up
    (mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ M₀ (x + y) (x + y)))
  linarith [hstep1, h0_part, h1_part, hCD_part, hB_uu, hK_mul,
    mul_nonpos_of_nonpos_of_nonneg (by linarith : -(γ_min / 2) ≤ 0) hMx_nn]

private theorem block_lower_rayleigh
    (htail : ∀ z ∈ U, (∀ l ≤ L, ∀ j : Fin (d l), M₀ (b l j) z = 0) →
      lam₀ (L + 1) * M₀ z z ≤ D₀ z z)
    {Dε Mε : BilinForm ℝ X} {ε Λ_max γ_min θ M_μ K : ℝ}
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1) (hΛ_pos : 0 < Λ_max) (hγ_pos : 0 < γ_min)
    (hθ_pos : 0 < θ) (hθ_lt_half : θ < 1 / 2) (hM_μ_pos : 0 < M_μ) (hK_pos : 0 < K)
    (hθ_mul : θ * Λ_max = γ_min / 2) (hγ_le : ∀ m ≤ L, γ_min ≤ lam₀ (m + 1) - lam₀ m)
    (hδ_le_θ : C₀ * ε + C₀ * ε ^ 2 ≤ θ / 2)
    (hA₁_ε_le : (2 * C₀ * Λ_max + M_μ) * ε ≤ γ_min / 4)
    (hK_lo : C₀ * Λ_max + (Λ_max + 2 * M_μ) * C₀ +
      4 * C₀ ^ 2 * Λ_max / θ + 4 * Λ_max ^ 2 * C₀ ^ 2 / γ_min ≤ K / 2)
    (hMε_half : ∀ u ∈ U, (1 / 2) * M₀ u u ≤ Mε u u) (hMε_pos : Mε.IsPosDefOn U)
    (hM_rem_ε : ∀ u ∈ U, |Mε u u - (M₀ u u + ε * M₁ u u)| ≤ C₀ * ε ^ 2 * M₀ u u)
    (hD_rem_ε : ∀ u ∈ U, |Dε u u - (D₀ u u + ε * D₁ u u)| ≤ C₀ * ε ^ 2 * D₀ u u)
    {l : ℕ} (hl : l ≤ L) (hlam_l_le : lam₀ l ≤ Λ_max) (hlam_l1_le : lam₀ (l + 1) ≤ Λ_max)
    (j : Fin (d l)) (hμ_bound : |μ l j| ≤ M_μ)
    (hcf_ne : (Dε.courantFischerSet Mε U (blockOffset d l + j.val)).Nonempty) :
    lam₀ l + μ l j * ε - K * ε ^ 2 ≤ Dε.courantFischer Mε U (blockOffset d l + j.val) := by
  set k : ℕ := blockOffset d l + j.val
  have hlam_l_nn : 0 ≤ lam₀ l := (hlam₀ l hl).1
  let eLoIdx : (((r : Fin l) × Fin (d r.val)) ⊕ Fin j.val) ≃ Fin k :=
    (Equiv.sumCongr (blockSigmaEquiv d l) (Equiv.refl (Fin j.val))).trans finSumFinEquiv
  let rawLo : (((r : Fin l) × Fin (d r.val)) ⊕ Fin j.val) → X
    | Sum.inl p => b p.1.val p.2
    | Sum.inr t => b l ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩
  let φLo : Fin k → X →ₗ[ℝ] ℝ := fun p ↦ M₀ (rawLo (eLoIdx.symm p))
  refine LinearMap.BilinForm.le_courantFischer_of_forall_ker_le hMε_pos hcf_ne φLo
    fun u huU hker ↦ ?_
  have hker_lo : ∀ r : Fin l, ∀ s : Fin (d r.val), M₀ (b r.val s) u = 0 := fun r s ↦ by
    simpa [φLo, rawLo] using hker (eLoIdx (Sum.inl ⟨r, s⟩))
  have hker_mid : ∀ s : Fin (d l), s.val < j.val → M₀ (b l s) u = 0 := fun s hs ↦ by
    simpa [φLo, rawLo] using hker (eLoIdx (Sum.inr ⟨s.val, hs⟩))
  let cy : Fin (d l) → ℝ := fun s ↦ if j.val ≤ s.val then M₀ (b l s) u else 0
  let y : X := ∑ s : Fin (d l), cy s • b l s
  let z : X := u - y
  have hyU : y ∈ U := Submodule.sum_mem U fun s _ ↦ U.smul_mem (cy s) (hb_mem l hl s)
  have hzU : z ∈ U := U.sub_mem huU hyU
  have hs_ortho : ∀ s₁ s₂ : Fin (d l),
      M₀ (b l s₁) (b l s₂) = if s₁ = s₂ then 1 else 0 := fun s₁ s₂ ↦ by
    simpa [Fin.ext_iff] using hM₀_ortho l hl l hl s₁ s₂
  have hz_orth : ∀ r ≤ l, ∀ s₀ : Fin (d r), M₀ (b r s₀) z = 0 := fun r hr s₀ ↦ by
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · have hy_eval : M₀ (b r s₀) y = cy s₀ := by
        simp only [y, map_sum, map_smul, smul_eq_mul, hs_ortho s₀]
        simp [mul_ite]
      change M₀ (b r s₀) (u - y) = 0
      rw [map_sub, hy_eval]
      dsimp only [cy]
      split_ifs with hjs
      · ring
      · rw [hker_mid s₀ (by omega), sub_zero]
    · have hy_eval : M₀ (b r s₀) y = 0 := bilin_sum_right_eq_zero M₀ (b l) cy fun s ↦ by
        simpa [ne_of_lt hlt] using hM₀_ortho r (hlt.le.trans hl) l hl s₀ s
      change M₀ (b r s₀) (u - y) = 0
      rw [map_sub, hy_eval, sub_zero]
      exact hker_lo ⟨r, hlt⟩ s₀
  have hz_gap : lam₀ (l + 1) * M₀ z z ≤ D₀ z z :=
    tail_gap_of_ortho_le hD₀_symm hM₀_symm hM₀_pos hlam₀ hb_mem hM₀_ortho hD₀_eig htail
      hl hzU hz_orth
  have hM_yz : M₀ y z = 0 := bilin_sum_left_eq_zero M₀ (b l) cy fun s ↦ hz_orth l le_rfl s
  have hD_yz : D₀ y z = 0 := bilin_sum_left_eq_zero D₀ (b l) cy fun s ↦ by
    rw [hD₀_eig l hl s z hzU, hz_orth l le_rfl s, mul_zero]
  have hu_split : u = y + z := (add_sub_cancel y u).symm
  have hM_uu : M₀ u u = M₀ y y + M₀ z z := hu_split ▸ symm_apply_add_of_ortho hM₀_symm hM_yz
  have hD_uu : D₀ u u = D₀ y y + D₀ z z := hu_split ▸ symm_apply_add_of_ortho hD₀_symm hD_yz
  obtain ⟨hM_yy, hD_yy_sum⟩ := eig_sum_smul_eq (b l) (fun _ ↦ lam₀ l) (hb_mem l hl) hs_ortho
    (fun s v hv ↦ hD₀_eig l hl s v hv) cy
  have hD_yy : D₀ y y = lam₀ l * M₀ y y := by rw [hD_yy_sum, hM_yy, Finset.mul_sum]
  have hD₁_yy : μ l j * M₀ y y ≤ D₁ y y - lam₀ l * M₁ y y := by
    change μ l j * M₀ y y ≤ (D₁ - lam₀ l • M₁) y y
    rw [bilin_sum_smul_diag (D₁ - lam₀ l • M₁) (b l) (μ l) (hD₁_diag l hl) cy, hM_yy,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hjs : j.val ≤ s.val
    · exact mul_le_mul_of_nonneg_right (hμ_mono l hl (Fin.mk_le_of_le_val hjs)) (sq_nonneg (cy s))
    · have hc0 : cy s = 0 := by simp only [cy, hjs, ↓reduceIte]
      rw [hc0]
      linarith
  have hMy_nn : 0 ≤ M₀ y y := hM₀_pos.isNonnegOn y hyU
  have hMz_nn : 0 ≤ M₀ z z := hM₀_pos.isNonnegOn z hzU
  have hDy_nn : 0 ≤ D₀ y y := hD₀_nonneg y hyU
  have hDz_nn : 0 ≤ D₀ z z := hD₀_nonneg z hzU
  have hD_yy_le : D₀ y y ≤ Λ_max * M₀ y y :=
    hD_yy.trans_le (mul_le_mul_of_nonneg_right hlam_l_le hMy_nn)
  have hgap_split : θ * D₀ z z + (γ_min / 2) * M₀ z z ≤ D₀ z z - lam₀ l * M₀ z z := by
    have hθ_lam := (mul_le_mul_of_nonneg_left hlam_l1_le hθ_pos.le).trans_eq hθ_mul
    linarith [mul_le_mul_of_nonneg_left hz_gap (by linarith : 0 ≤ 1 - θ),
      mul_le_mul_of_nonneg_right (by linarith [hγ_le l hl] :
        γ_min / 2 ≤ (1 - θ) * lam₀ (l + 1) - lam₀ l) hMz_nn]
  have hD₁_zz : -(C₀ * D₀ z z) ≤ D₁ z z :=
    neg_le_of_abs_le (self_bilin_le_of_sqrt_cs hD₀_nonneg hD₁_cs hzU)
  have hzz_lin : -((2 * C₀ * Λ_max + M_μ) * M₀ z z) ≤ -lam₀ l * M₁ z z - μ l j * M₀ z z := by
    have hm : |lam₀ l * M₁ z z| ≤ C₀ * Λ_max * M₀ z z := by
      rw [abs_mul, abs_of_nonneg hlam_l_nn]
      linarith [mul_le_mul hlam_l_le (self_bilin_le_of_sqrt_cs hM₀_pos.isNonnegOn hM₁_cs hzU)
        (abs_nonneg _) hΛ_pos.le, show Λ_max * (C₀ * M₀ z z) = C₀ * Λ_max * M₀ z z by ring]
    linarith [(abs_le.mp hm).2,
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hμ_bound) hMz_nn,
      (by positivity : 0 ≤ C₀ * Λ_max * M₀ z z),
      show (2 * C₀ * Λ_max + M_μ) * M₀ z z = 2 * (C₀ * Λ_max * M₀ z z) + M_μ * M₀ z z by ring]
  have hcross_D₁ : -((θ / 4) * D₀ z z + (4 * C₀ ^ 2 * Λ_max / θ) * ε ^ 2 * M₀ y y) ≤
      2 * ε * D₁ y z := by
    have hcs : 2 * ε * |D₁ y z| ≤ (2 * C₀ * ε) * Real.sqrt (D₀ z z) * Real.sqrt (D₀ y y) := by
      linarith [mul_le_mul_of_nonneg_left (hD₁_cs y hyU z hzU) (by positivity : 0 ≤ 2 * ε),
        show 2 * ε * (C₀ * Real.sqrt (D₀ y y) * Real.sqrt (D₀ z z)) =
          (2 * C₀ * ε) * Real.sqrt (D₀ z z) * Real.sqrt (D₀ y y) by ring]
    have hdy_bd : ((2 * C₀ * ε) ^ 2 / θ) * D₀ y y ≤
        (4 * C₀ ^ 2 * Λ_max / θ) * ε ^ 2 * M₀ y y := by
      linarith [mul_le_mul_of_nonneg_left hD_yy_le (by positivity : 0 ≤ (2 * C₀ * ε) ^ 2 / θ),
        show ((2 * C₀ * ε) ^ 2 / θ) * (Λ_max * M₀ y y) =
          (4 * C₀ ^ 2 * Λ_max / θ) * ε ^ 2 * M₀ y y by ring]
    linarith [hcs.trans (young_sqrt_bound hDz_nn hDy_nn hθ_pos (B := 2 * C₀ * ε)), hdy_bd,
      mul_le_mul_of_nonneg_left (neg_le_of_abs_le (le_rfl : |D₁ y z| ≤ |D₁ y z|))
        (by positivity : 0 ≤ 2 * ε)]
  have hcross_M₁ :
      -((γ_min / 4) * M₀ z z + (4 * Λ_max ^ 2 * C₀ ^ 2 / γ_min) * ε ^ 2 * M₀ y y) ≤
        -(2 * ε * lam₀ l * M₁ y z) := by
    have hcs : 2 * ε * lam₀ l * |M₁ y z| ≤
        (2 * Λ_max * C₀ * ε) * Real.sqrt (M₀ z z) * Real.sqrt (M₀ y y) := by
      linarith [mul_le_mul_of_nonneg_left (hM₁_cs y hyU z hzU) (by positivity : 0 ≤ 2 * ε * lam₀ l),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_l_le (by positivity : 0 ≤ 2 * ε))
          (by positivity : 0 ≤ C₀ * Real.sqrt (M₀ y y) * Real.sqrt (M₀ z z)),
        show 2 * ε * Λ_max * (C₀ * Real.sqrt (M₀ y y) * Real.sqrt (M₀ z z)) =
          (2 * Λ_max * C₀ * ε) * Real.sqrt (M₀ z z) * Real.sqrt (M₀ y y) by ring]
    linarith [hcs.trans (young_sqrt_bound hMz_nn hMy_nn hγ_pos (B := 2 * Λ_max * C₀ * ε)),
      mul_le_mul_of_nonneg_left (le_abs_self (M₁ y z)) (by positivity : 0 ≤ 2 * ε * lam₀ l),
      show (2 * Λ_max * C₀ * ε) ^ 2 / γ_min * M₀ y y =
        (4 * Λ_max ^ 2 * C₀ ^ 2 / γ_min) * ε ^ 2 * M₀ y y by ring]
  have hstep1 := (perturbed_form_diff_bounds hM₀_pos hM₁_cs hε_pos hε_lt_one hM_μ_pos hK_pos
    hlam_l_nn hlam_l_le hμ_bound hMε_half hM_rem_ε hD_rem_ε huU).2
  have h0_part : θ * D₀ z z + (γ_min / 2) * M₀ z z ≤ D₀ u u - lam₀ l * M₀ u u := by
    rw [hD_uu, hM_uu, hD_yy]
    linarith [hgap_split]
  have h1_part :
      -(C₀ * ε * D₀ z z) - (γ_min / 4) * M₀ z z - (θ / 4) * D₀ z z - (γ_min / 4) * M₀ z z -
        (4 * C₀ ^ 2 * Λ_max / θ + 4 * Λ_max ^ 2 * C₀ ^ 2 / γ_min) * ε ^ 2 * M₀ y y ≤
      ε * (D₁ u u - lam₀ l * M₁ u u - μ l j * M₀ u u) := by
    have hD₁_exp : D₁ u u - lam₀ l * M₁ u u - μ l j * M₀ u u =
        (D₁ y y - lam₀ l * M₁ y y - μ l j * M₀ y y) + D₁ z z +
          (-lam₀ l * M₁ z z - μ l j * M₀ z z) + 2 * D₁ y z - 2 * lam₀ l * M₁ y z := by
      rw [hu_split, symm_apply_add_self hD₁_symm y z, symm_apply_add_self hM₁_symm y z,
        ← hu_split, hM_uu]
      ring
    have hzz_ep : -((γ_min / 4) * M₀ z z) ≤ ε * (-lam₀ l * M₁ z z - μ l j * M₀ z z) := by
      linarith [mul_le_mul_of_nonneg_left hzz_lin hε_pos.le,
        mul_le_mul_of_nonneg_right hA₁_ε_le hMz_nn,
        show -(ε * ((2 * C₀ * Λ_max + M_μ) * M₀ z z)) =
          -((2 * C₀ * Λ_max + M_μ) * ε * M₀ z z) by ring]
    rw [hD₁_exp]
    have hyy_nn := mul_nonneg hε_pos.le
      (by linarith [hD₁_yy] : 0 ≤ D₁ y y - lam₀ l * M₁ y y - μ l j * M₀ y y)
    linarith [hyy_nn, mul_le_mul_of_nonneg_left hD₁_zz hε_pos.le, hzz_ep, hcross_D₁, hcross_M₁,
      show ε * ((D₁ y y - lam₀ l * M₁ y y - μ l j * M₀ y y) + D₁ z z +
          (-lam₀ l * M₁ z z - μ l j * M₀ z z) + 2 * D₁ y z - 2 * lam₀ l * M₁ y z) =
        ε * (D₁ y y - lam₀ l * M₁ y y - μ l j * M₀ y y) + ε * D₁ z z +
          ε * (-lam₀ l * M₁ z z - μ l j * M₀ z z) + 2 * ε * D₁ y z -
          2 * ε * lam₀ l * M₁ y z by ring]
  have hCD_y : -(C₀ * Λ_max * ε ^ 2 * M₀ y y) ≤ -(C₀ * ε ^ 2 * D₀ y y) := by
    linarith [mul_le_mul_of_nonneg_left hD_yy_le (by positivity : 0 ≤ C₀ * ε ^ 2),
      show C₀ * ε ^ 2 * (Λ_max * M₀ y y) = C₀ * Λ_max * ε ^ 2 * M₀ y y by ring]
  have hMy_le_Mu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith : M₀ y y ≤ M₀ u u) (sq_nonneg ε))
    (by positivity : 0 ≤ C₀ * Λ_max + 4 * C₀ ^ 2 * Λ_max / θ + 4 * Λ_max ^ 2 * C₀ ^ 2 / γ_min)
  have hK_mul := mul_le_mul_of_nonneg_right hK_lo
    (mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ M₀ u u))
  have hCD_split : C₀ * ε ^ 2 * D₀ u u = C₀ * ε ^ 2 * D₀ y y + C₀ * ε ^ 2 * D₀ z z := by
    rw [hD_uu, mul_add]
  linarith [hstep1, h0_part, h1_part,
    mul_nonneg (by linarith [hδ_le_θ, hθ_pos] : 0 ≤ θ - C₀ * ε - C₀ * ε ^ 2 - θ / 4) hDz_nn,
    hCD_y, hCD_split, hMy_le_Mu, hK_mul]

end WithBlockContext
end BlockPerturbHelpers
section FirstOrderBlockPerturbation

/-- **First-order degenerate Courant–Fischer perturbation theorem with `O(ε²)` remainder**:
under `M₀`-orthonormality, weak `D₀`-eigenvalue identities up to block `L`, within-block
first-order diagonalization with monotone shifts `μ l`, tail spectral gap `lam₀ (L + 1)` on
`(H_{≤ L})^⊥ ∩ U`, uniform `O(ε²)` quadratic form expansions, and Cauchy–Schwarz bounds on
`(D₁, M₁)`, there exist `ε₀ ∈ (0, ε₁]` and `K > 0` such that for all `ε ∈ (0, ε₀)`:
1. every eigenvalue `(blockOffset d l + j.1)` (`l ≤ L`, `j : Fin (d l)`) satisfies
   `|(D_ε ε).courantFischer (M_ε ε) U (blockOffset d l + j.1) - (lam₀ l + μ l j * ε)| ≤ K * ε ^ 2`,
2. every tail eigenvalue `i ≥ blockOffset d (L + 1)` with nonempty Courant–Fischer set satisfies
   `lam₀ (L + 1) - K * ε ≤ (D_ε ε).courantFischer (M_ε ε) U i`. -/
theorem courantFischer_block_firstOrder_approx {X : Type*} [AddCommGroup X] [Module ℝ X]
    (U : Submodule ℝ X) (D₀ M₀ D₁ M₁ : BilinForm ℝ X) (D_ε M_ε : ℝ → BilinForm ℝ X)
    (L : ℕ) (d : ℕ → ℕ) (lam₀ : ℕ → ℝ) (b : (l : ℕ) → Fin (d l) → X)
    (μ : (l : ℕ) → Fin (d l) → ℝ) {C₀ ε₁ : ℝ}
    (hD₀_symm : D₀.IsSymm) (hM₀_symm : M₀.IsSymm) (hD₁_symm : D₁.IsSymm) (hM₁_symm : M₁.IsSymm)
    (hM₀_pos : M₀.IsPosDefOn U) (hD₀_nonneg : D₀.IsNonnegOn U)
    (hlam₀ : ∀ l ≤ L, 0 ≤ lam₀ l ∧ lam₀ l < lam₀ (l + 1))
    (hb_mem : ∀ l ≤ L, ∀ j : Fin (d l), b l j ∈ U) (hμ_mono : ∀ l ≤ L, Monotone (μ l))
    (hM₀_ortho : ∀ l₁ ≤ L, ∀ l₂ ≤ L, ∀ (j₁ : Fin (d l₁)) (j₂ : Fin (d l₂)),
      M₀ (b l₁ j₁) (b l₂ j₂) = if l₁ = l₂ ∧ j₁.val = j₂.val then 1 else 0)
    (hD₀_eig : ∀ l ≤ L, ∀ j : Fin (d l), ∀ v ∈ U, D₀ (b l j) v = lam₀ l * M₀ (b l j) v)
    (hD₁_diag : ∀ l ≤ L, ∀ i j : Fin (d l),
      D₁ (b l i) (b l j) - lam₀ l * M₁ (b l i) (b l j) = if i = j then μ l i else 0)
    (htail : ∀ z ∈ U, (∀ l ≤ L, ∀ j : Fin (d l), M₀ (b l j) z = 0) →
      lam₀ (L + 1) * M₀ z z ≤ D₀ z z)
    (hC₀ : 0 < C₀) (hε₁ : 0 < ε₁)
    (hM_rem : ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ u ∈ U,
      |M_ε ε u u - (M₀ u u + ε * M₁ u u)| ≤ C₀ * ε ^ 2 * M₀ u u)
    (hD_rem : ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ u ∈ U,
      |D_ε ε u u - (D₀ u u + ε * D₁ u u)| ≤ C₀ * ε ^ 2 * D₀ u u)
    (hM₁_cs : ∀ u ∈ U, ∀ v ∈ U, |M₁ u v| ≤ C₀ * Real.sqrt (M₀ u u) * Real.sqrt (M₀ v v))
    (hD₁_cs : ∀ u ∈ U, ∀ v ∈ U, |D₁ u v| ≤ C₀ * Real.sqrt (D₀ u u) * Real.sqrt (D₀ v v)) :
    ∃ ε₀ ∈ Set.Ioc 0 ε₁, ∃ K > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      (∀ l ≤ L, ∀ j : Fin (d l),
        |(D_ε ε).courantFischer (M_ε ε) U (blockOffset d l + j.val) -
          (lam₀ l + μ l j * ε)| ≤ K * ε ^ 2) ∧
      (∀ i : ℕ, blockOffset d (L + 1) ≤ i → (D₀.courantFischerSet M₀ U i).Nonempty →
        lam₀ (L + 1) - K * ε ≤ (D_ε ε).courantFischer (M_ε ε) U i) := by
  let Λ_max : ℝ := lam₀ (L + 1) + 1
  have hlam_L1_nn : 0 ≤ lam₀ (L + 1) := lam₀_nonneg_of_le_succ hlam₀ le_rfl
  have hΛ_pos : 0 < Λ_max := add_pos_of_nonneg_of_pos hlam_L1_nn zero_lt_one
  have hrange_ne : (Finset.range (L + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L)⟩
  let γ_min : ℝ := (Finset.range (L + 1)).inf' hrange_ne (fun m ↦ lam₀ (m + 1) - lam₀ m)
  have hγ_pos : 0 < γ_min := (Finset.lt_inf'_iff hrange_ne).mpr fun m hm ↦ by
    linarith [(hlam₀ m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).2]
  have hγ_le : ∀ m ≤ L, γ_min ≤ lam₀ (m + 1) - lam₀ m := fun m hm ↦
    Finset.inf'_le (fun r ↦ lam₀ (r + 1) - lam₀ r) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  let θ : ℝ := γ_min / (2 * Λ_max)
  have hθ_pos : 0 < θ := div_pos hγ_pos (by positivity)
  have hθ_mul : θ * Λ_max = γ_min / 2 := by
    dsimp only [θ]
    field_simp [hΛ_pos.ne']
  have hθ_lt_half : θ < 1 / 2 := by
    dsimp only [θ, Λ_max]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith [hγ_le 0 (Nat.zero_le L), (hlam₀ 0 (Nat.zero_le L)).1,
      lam₀_mono_of_le_succ hlam₀ (Nat.succ_le_succ (Nat.zero_le L)) le_rfl]
  let M_μ : ℝ := 2 * C₀ * Λ_max
  have hM_μ_pos : 0 < M_μ := by positivity
  let A₁ : ℝ := 2 * C₀ * Λ_max + M_μ
  have hA₁_pos : 0 < A₁ := by positivity
  let ε₀ : ℝ :=
    min ε₁ (min (1 / (4 * (C₀ + 1))) (min (θ / (4 * (C₀ + 1))) (γ_min / (4 * (A₁ + 1)))))
  have hε₀_pos : 0 < ε₀ :=
    lt_min hε₁ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε₀_le : ε₀ ≤ ε₁ := min_le_left _ _
  let K : ℝ := 2 * (C₀ * Λ_max + (Λ_max + 2 * M_μ) * C₀ + (4 * C₀ * Λ_max) ^ 2 / γ_min +
    4 * C₀ ^ 2 * Λ_max / θ + 4 * Λ_max ^ 2 * C₀ ^ 2 / γ_min + 4 * C₀ * Λ_max + 1)
  have hK_pos : 0 < K := by positivity
  have hK_up : C₀ * Λ_max + (Λ_max + 2 * M_μ) * C₀ + (4 * C₀ * Λ_max) ^ 2 / γ_min ≤ K / 2 := by
    dsimp only [K]
    linarith [(by positivity : 0 ≤ 4 * C₀ ^ 2 * Λ_max / θ +
      4 * Λ_max ^ 2 * C₀ ^ 2 / γ_min + 4 * C₀ * Λ_max + 1)]
  have hK_lo : C₀ * Λ_max + (Λ_max + 2 * M_μ) * C₀ +
      4 * C₀ ^ 2 * Λ_max / θ + 4 * Λ_max ^ 2 * C₀ ^ 2 / γ_min ≤ K / 2 := by
    dsimp only [K]
    linarith [(by positivity : 0 ≤ (4 * C₀ * Λ_max) ^ 2 / γ_min + 4 * C₀ * Λ_max + 1)]
  have hK_tail : 4 * C₀ * Λ_max ≤ K / 2 := by
    dsimp only [K]
    linarith [(by positivity : 0 ≤ C₀ * Λ_max + (Λ_max + 2 * M_μ) * C₀ +
      (4 * C₀ * Λ_max) ^ 2 / γ_min + 4 * C₀ ^ 2 * Λ_max / θ + 4 * Λ_max ^ 2 * C₀ ^ 2 / γ_min + 1)]
  refine ⟨ε₀, ⟨hε₀_pos, hε₀_le⟩, K, hK_pos, fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_⟩
  have hε_lt_ε₁ : ε < ε₁ := hε_lt.trans_le hε₀_le
  have hε_lt_c : ε < (1 : ℝ) / (4 * (C₀ + 1)) :=
    hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_θ : ε < θ / (4 * (C₀ + 1)) :=
    hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_lt_A₁ : ε < γ_min / (4 * (A₁ + 1)) :=
    hε_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε_lt_one : ε < 1 := hε_lt_c.trans_le (div_le_one_of_le₀ (by linarith) (by positivity))
  have hδ_le_two : C₀ * ε + C₀ * ε ^ 2 ≤ 2 * C₀ * ε := by
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : ε ^ 2 ≤ ε) hC₀.le]
  have hδ_le_half : C₀ * ε + C₀ * ε ^ 2 ≤ 1 / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C₀ + 1))).mp hε_lt_c.le, hδ_le_two]
  have hδ_le_θ : C₀ * ε + C₀ * ε ^ 2 ≤ θ / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C₀ + 1))).mp hε_lt_θ.le, hδ_le_two]
  have hA₁_ε_le : (2 * C₀ * Λ_max + M_μ) * ε ≤ γ_min / 4 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (A₁ + 1))).mp hε_lt_A₁.le]
  have hM_rel : ∀ u ∈ U, |M_ε ε u u - M₀ u u| ≤ (C₀ * ε + C₀ * ε ^ 2) * M₀ u u := fun u hu ↦ by
    rw [show M_ε ε u u - M₀ u u = (M_ε ε u u - (M₀ u u + ε * M₁ u u)) + ε * M₁ u u by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hε_pos]
    linarith [hM_rem ε hε_pos hε_lt_ε₁ u hu,
      mul_le_mul_of_nonneg_left (self_bilin_le_of_sqrt_cs hM₀_pos.isNonnegOn hM₁_cs hu) hε_pos.le,
      show C₀ * ε ^ 2 * M₀ u u + ε * (C₀ * M₀ u u) = (C₀ * ε + C₀ * ε ^ 2) * M₀ u u by ring]
  have hD_rel : ∀ u ∈ U, |D_ε ε u u - D₀ u u| ≤ (C₀ * ε + C₀ * ε ^ 2) * D₀ u u := fun u hu ↦ by
    rw [show D_ε ε u u - D₀ u u = (D_ε ε u u - (D₀ u u + ε * D₁ u u)) + ε * D₁ u u by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hε_pos]
    linarith [hD_rem ε hε_pos hε_lt_ε₁ u hu,
      mul_le_mul_of_nonneg_left (self_bilin_le_of_sqrt_cs hD₀_nonneg hD₁_cs hu) hε_pos.le,
      show C₀ * ε ^ 2 * D₀ u u + ε * (C₀ * D₀ u u) = (C₀ * ε + C₀ * ε ^ 2) * D₀ u u by ring]
  have hMε_half : ∀ u ∈ U, (1 / 2) * M₀ u u ≤ M_ε ε u u := fun u hu ↦ by
    linarith [(abs_le.mp (hM_rel u hu)).1,
      mul_le_mul_of_nonneg_right hδ_le_half (hM₀_pos.isNonnegOn u hu)]
  have hMε_pos : (M_ε ε).IsPosDefOn U := fun u hu hune ↦
    lt_of_lt_of_le (mul_pos (by norm_num) (hM₀_pos u hu hune)) (hMε_half u hu)
  have hDε_nonneg : (D_ε ε).IsNonnegOn U := fun u hu ↦ by
    linarith [(abs_le.mp (hD_rel u hu)).1, hD₀_nonneg u hu,
      mul_le_mul_of_nonneg_right hδ_le_half (hD₀_nonneg u hu)]
  refine ⟨fun l hl j ↦ ?_, fun i hi hne₀ ↦ ?_⟩
  · have hlam_l_le : lam₀ l ≤ Λ_max := (lam₀_mono_of_le_succ hlam₀ (Nat.le_succ_of_le hl)
      le_rfl).trans (le_add_of_nonneg_right zero_le_one)
    have hlam_l1_le : lam₀ (l + 1) ≤ Λ_max := (lam₀_mono_of_le_succ hlam₀ (Nat.succ_le_succ hl)
      le_rfl).trans (le_add_of_nonneg_right zero_le_one)
    have hμ_bound : |μ l j| ≤ M_μ := shift_abs_bound hM₀_pos hD₀_nonneg hlam₀ hb_mem hM₀_ortho
      hD₀_eig hD₁_diag hM₁_cs hD₁_cs hl hlam_l_le j
    obtain ⟨hcf_ne, hup⟩ := block_upper_rayleigh hD₀_symm hM₀_symm hD₁_symm hM₁_symm hM₀_pos
      hD₀_nonneg hlam₀ hb_mem hμ_mono hM₀_ortho hD₀_eig hD₁_diag hM₁_cs hD₁_cs hC₀ hε_pos
      hε_lt_one hΛ_pos hγ_pos hM_μ_pos hK_pos hγ_le hA₁_ε_le hK_up hMε_half hMε_pos hDε_nonneg
      (hM_rem ε hε_pos hε_lt_ε₁) (hD_rem ε hε_pos hε_lt_ε₁) hl hlam_l_le j hμ_bound
    have hlo := block_lower_rayleigh hD₀_symm hM₀_symm hD₁_symm hM₁_symm hM₀_pos hD₀_nonneg hlam₀
      hb_mem hμ_mono hM₀_ortho hD₀_eig hD₁_diag hM₁_cs hD₁_cs hC₀ htail hε_pos hε_lt_one hΛ_pos
      hγ_pos hθ_pos hθ_lt_half hM_μ_pos hK_pos hθ_mul hγ_le hδ_le_θ hA₁_ε_le hK_lo hMε_half
      hMε_pos (hM_rem ε hε_pos hε_lt_ε₁) (hD_rem ε hε_pos hε_lt_ε₁) hl hlam_l_le hlam_l1_le j
      hμ_bound hcf_ne
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨r₀, W, ⟨hWU, hFin, hDim⟩, rfl⟩ := hne₀
    have hne_ε : ((D_ε ε).courantFischerSet (M_ε ε) U i).Nonempty :=
      ⟨(D_ε ε).subspaceRayleighSup (M_ε ε) W, W, ⟨hWU, hFin, hDim⟩, rfl⟩
    let eAll : Fin (blockOffset d (L + 1)) → X := fun p ↦
      b ((blockSigmaEquiv d (L + 1)).symm p).1.val ((blockSigmaEquiv d (L + 1)).symm p).2
    let φTail : Fin i → X →ₗ[ℝ] ℝ := fun p ↦
      if hp : p.val < blockOffset d (L + 1) then M₀ (eAll ⟨p.val, hp⟩) else 0
    refine LinearMap.BilinForm.le_courantFischer_of_forall_ker_le hMε_pos hne_ε φTail
      fun v hvU hker ↦ ?_
    have hv_orth : ∀ l ≤ L, ∀ j : Fin (d l), M₀ (b l j) v = 0 := fun l hl j ↦ by
      let p₀ : Fin (blockOffset d (L + 1)) :=
        blockSigmaEquiv d (L + 1) ⟨⟨l, Nat.lt_succ_of_le hl⟩, j⟩
      have hk := hker ⟨p₀.val, Nat.lt_of_lt_of_le p₀.isLt hi⟩
      simp only [φTail, p₀.isLt, ↓reduceDIte] at hk
      change M₀ (eAll p₀) v = 0 at hk
      dsimp only [eAll, p₀] at hk
      rwa [Equiv.symm_apply_apply] at hk
    set δ : ℝ := C₀ * ε + C₀ * ε ^ 2
    have hD_lo : (1 - δ) * (lam₀ (L + 1) * M₀ v v) ≤ D_ε ε v v :=
      (mul_le_mul_of_nonneg_left (htail v hvU hv_orth) (by linarith [hδ_le_half])).trans
        (by linarith [(abs_le.mp (hD_rel v hvU)).1])
    have hlam_M : lam₀ (L + 1) * M_ε ε v v ≤ lam₀ (L + 1) * ((1 + δ) * M₀ v v) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hM_rel v hvU)).2]) hlam_L1_nn
    have hK_M : (K / 2) * ε * M₀ v v ≤ K * ε * M_ε ε v v := by
      linarith [mul_le_mul_of_nonneg_left (hMε_half v hvU) (mul_nonneg hK_pos.le hε_pos.le)]
    have hδ_lam : 2 * δ * lam₀ (L + 1) ≤ 4 * C₀ * Λ_max * ε := by
      linarith [mul_le_mul (by linarith [hδ_le_two] : 2 * δ ≤ 4 * C₀ * ε)
        (le_add_of_nonneg_right zero_le_one : lam₀ (L + 1) ≤ Λ_max) hlam_L1_nn (by positivity),
        show (4 * C₀ * ε) * Λ_max = 4 * C₀ * Λ_max * ε by ring]
    have hcoeff_nn : 0 ≤ ((K / 2) * ε - 2 * δ * lam₀ (L + 1)) * M₀ v v :=
      mul_nonneg (by linarith [hδ_lam, mul_le_mul_of_nonneg_right hK_tail hε_pos.le])
        (hM₀_pos.isNonnegOn v hvU)
    linarith [show (1 - δ) * (lam₀ (L + 1) * M₀ v v) - lam₀ (L + 1) * ((1 + δ) * M₀ v v) =
      -(2 * δ * lam₀ (L + 1)) * M₀ v v by ring]

/-- Specialization of `courantFischer_block_firstOrder_approx` to spherical-harmonic block
multiplicities `d r = 2 * r + 1`, rewriting `blockOffset` directly to `l ^ 2`. -/
theorem courantFischer_sphereBlock_firstOrder_approx {X : Type*} [AddCommGroup X] [Module ℝ X]
    (U : Submodule ℝ X) (D₀ M₀ D₁ M₁ : BilinForm ℝ X) (D_ε M_ε : ℝ → BilinForm ℝ X)
    (L : ℕ) (lam₀ : ℕ → ℝ) (b : (l : ℕ) → Fin (2 * l + 1) → X)
    (μ : (l : ℕ) → Fin (2 * l + 1) → ℝ) {C₀ ε₁ : ℝ}
    (hD₀_symm : D₀.IsSymm) (hM₀_symm : M₀.IsSymm) (hD₁_symm : D₁.IsSymm) (hM₁_symm : M₁.IsSymm)
    (hM₀_pos : M₀.IsPosDefOn U) (hD₀_nonneg : D₀.IsNonnegOn U)
    (hlam₀ : ∀ l ≤ L, 0 ≤ lam₀ l ∧ lam₀ l < lam₀ (l + 1))
    (hb_mem : ∀ l ≤ L, ∀ j : Fin (2 * l + 1), b l j ∈ U) (hμ_mono : ∀ l ≤ L, Monotone (μ l))
    (hM₀_ortho : ∀ l₁ ≤ L, ∀ l₂ ≤ L, ∀ (j₁ : Fin (2 * l₁ + 1)) (j₂ : Fin (2 * l₂ + 1)),
      M₀ (b l₁ j₁) (b l₂ j₂) = if l₁ = l₂ ∧ j₁.val = j₂.val then 1 else 0)
    (hD₀_eig : ∀ l ≤ L, ∀ j : Fin (2 * l + 1), ∀ v ∈ U, D₀ (b l j) v = lam₀ l * M₀ (b l j) v)
    (hD₁_diag : ∀ l ≤ L, ∀ i j : Fin (2 * l + 1),
      D₁ (b l i) (b l j) - lam₀ l * M₁ (b l i) (b l j) = if i = j then μ l i else 0)
    (htail : ∀ z ∈ U, (∀ l ≤ L, ∀ j : Fin (2 * l + 1), M₀ (b l j) z = 0) →
      lam₀ (L + 1) * M₀ z z ≤ D₀ z z)
    (hC₀ : 0 < C₀) (hε₁ : 0 < ε₁)
    (hM_rem : ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ u ∈ U,
      |M_ε ε u u - (M₀ u u + ε * M₁ u u)| ≤ C₀ * ε ^ 2 * M₀ u u)
    (hD_rem : ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ u ∈ U,
      |D_ε ε u u - (D₀ u u + ε * D₁ u u)| ≤ C₀ * ε ^ 2 * D₀ u u)
    (hM₁_cs : ∀ u ∈ U, ∀ v ∈ U, |M₁ u v| ≤ C₀ * Real.sqrt (M₀ u u) * Real.sqrt (M₀ v v))
    (hD₁_cs : ∀ u ∈ U, ∀ v ∈ U, |D₁ u v| ≤ C₀ * Real.sqrt (D₀ u u) * Real.sqrt (D₀ v v)) :
    ∃ ε₀ ∈ Set.Ioc 0 ε₁, ∃ K > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      (∀ l ≤ L, ∀ j : Fin (2 * l + 1),
        |(D_ε ε).courantFischer (M_ε ε) U (l ^ 2 + j.val) - (lam₀ l + μ l j * ε)| ≤ K * ε ^ 2) ∧
      (∀ i : ℕ, (L + 1) ^ 2 ≤ i → (D₀.courantFischerSet M₀ U i).Nonempty →
        lam₀ (L + 1) - K * ε ≤ (D_ε ε).courantFischer (M_ε ε) U i) := by
  obtain ⟨ε₀, hε₀, K, hK, hall⟩ := courantFischer_block_firstOrder_approx U D₀ M₀ D₁ M₁ D_ε M_ε
    L (fun r ↦ 2 * r + 1) lam₀ b μ hD₀_symm hM₀_symm hD₁_symm hM₁_symm hM₀_pos hD₀_nonneg hlam₀
    hb_mem hμ_mono hM₀_ortho hD₀_eig hD₁_diag htail hC₀ hε₁ hM_rem hD_rem hM₁_cs hD₁_cs
  refine ⟨ε₀, hε₀, K, hK, fun ε hε ↦ ?_⟩
  obtain ⟨hblk, htl⟩ := hall ε hε
  refine ⟨fun l hl j ↦ ?_, fun i hi hne ↦ htl i (by rwa [blockOffset_two_mul_add_one]) hne⟩
  simpa only [blockOffset_two_mul_add_one] using hblk l hl j

end FirstOrderBlockPerturbation
/-! ### 4. Concrete Three-Dimensional Degenerate-Block and Tail Witness -/
section ConcreteThreeWitness

/-- Diagonal bilinear form `(u, v) ↦ w₀ u₀ v₀ + w₁ u₁ v₁ + w₂ u₂ v₂` on `Fin 3 → ℝ`. -/
@[expose] def threeDiagForm (w₀ w₁ w₂ : ℝ) : BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ w₀ * u 0 * v 0 + w₁ * u 1 * v 1 + w₂ * u 2 * v 2)
    (fun _ _ _ ↦ by
      simp only [Pi.add_apply]
      ring)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    (fun _ _ _ ↦ by
      simp only [Pi.add_apply]
      ring)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)

/-- Standard Euclidean inner-product bilinear form on `Fin 3 → ℝ` (ground producer). -/
@[expose] def unitThreeForm : BilinForm ℝ (Fin 3 → ℝ) := threeDiagForm 1 1 1

@[scoped simp] private theorem threeDiagForm_apply (w₀ w₁ w₂ : ℝ) (u v : Fin 3 → ℝ) :
    threeDiagForm w₀ w₁ w₂ u v = w₀ * u 0 * v 0 + w₁ * u 1 * v 1 + w₂ * u 2 * v 2 := rfl

private theorem isSymm_threeDiagForm (w₀ w₁ w₂ : ℝ) : (threeDiagForm w₀ w₁ w₂).IsSymm :=
  ⟨fun u v ↦ by
    simp only [threeDiagForm_apply]
    ring⟩

private theorem forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 2, P j :=
  fun j ↦ by
    fin_cases j
    · exact h0
    · exact h1

/-- Concrete non-vacuity witness on `Fin 3 → ℝ` for `courantFischer_block_firstOrder_approx`:
a two-dimensional ground block (`lam₀ 0 = 1`) with shifts `(-1, 2)` and a higher tail mode
(`lam₀ 1 = 4`) splits at `O(ε)` with `O(ε²)` remainder while preserving the tail lower bound. -/
theorem witness_courantFischer_block_firstOrder_approx :
    ∃ ε₀ ∈ Set.Ioc (0 : ℝ) 1, ∃ K > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      (∀ j : Fin 2,
        |(threeDiagForm 1 1 4 + ε • threeDiagForm (-1) 2 0).courantFischer unitThreeForm ⊤ j.val -
          (1 + (if j.val = 0 then (-1 : ℝ) else 2) * ε)| ≤ K * ε ^ 2) ∧
      4 - K * ε ≤
        (threeDiagForm 1 1 4 + ε • threeDiagForm (-1) 2 0).courantFischer unitThreeForm ⊤ 2 := by
  let D₀ : BilinForm ℝ (Fin 3 → ℝ) := threeDiagForm 1 1 4
  let M₀ : BilinForm ℝ (Fin 3 → ℝ) := unitThreeForm
  let D₁ : BilinForm ℝ (Fin 3 → ℝ) := threeDiagForm (-1) 2 0
  let lam₀ : ℕ → ℝ := fun r ↦ if r = 0 then 1 else 4
  let b : ℕ → Fin 2 → (Fin 3 → ℝ) := fun _ j ↦ if j = 0 then Pi.single 0 1 else Pi.single 1 1
  let μ : ℕ → Fin 2 → ℝ := fun _ j ↦ if j.val = 0 then -1 else 2
  have hM₀_pos : M₀.IsPosDefOn ⊤ := fun u _ hune ↦ by
    change 0 < 1 * u 0 * u 0 + 1 * u 1 * u 1 + 1 * u 2 * u 2
    by_contra hle
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    apply hune
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hD₀_nn : D₀.IsNonnegOn ⊤ := fun u _ ↦ by
    change 0 ≤ 1 * u 0 * u 0 + 1 * u 1 * u 1 + 4 * u 2 * u 2
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hD₁_cs : ∀ u ∈ (⊤ : Submodule ℝ (Fin 3 → ℝ)), ∀ v ∈ (⊤ : Submodule ℝ (Fin 3 → ℝ)),
      |D₁ u v| ≤ 3 * Real.sqrt (D₀ u u) * Real.sqrt (D₀ v v) := fun u _ v _ ↦ by
    rw [← Real.sqrt_sq_eq_abs, mul_assoc, ← Real.sqrt_mul (hD₀_nn u Submodule.mem_top),
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_mul (sq_nonneg 3)]
    refine Real.sqrt_le_sqrt ?_
    change (-1 * u 0 * v 0 + 2 * u 1 * v 1 + 0 * u 2 * v 2) ^ 2 ≤ 3 ^ 2 *
      ((1 * u 0 * u 0 + 1 * u 1 * u 1 + 4 * u 2 * u 2) *
        (1 * v 0 * v 0 + 1 * v 1 * v 1 + 4 * v 2 * v 2))
    nlinarith [sq_nonneg (2 * u 0 * v 0 + u 1 * v 1), sq_nonneg (u 0 * v 0), sq_nonneg (u 1 * v 1),
      sq_nonneg (u 0 * v 1), sq_nonneg (u 1 * v 0), sq_nonneg (u 0 * v 2), sq_nonneg (u 1 * v 2),
      sq_nonneg (u 2 * v 0), sq_nonneg (u 2 * v 1), sq_nonneg (u 2 * v 2)]
  obtain ⟨ε₀, hε₀, K, hK, hall⟩ := courantFischer_block_firstOrder_approx
    (U := ⊤) D₀ M₀ D₁ 0 (fun ε ↦ D₀ + ε • D₁) (fun _ ↦ M₀) 0 (fun _ ↦ 2) lam₀ b μ
    (C₀ := 3) (ε₁ := 1) (isSymm_threeDiagForm 1 1 4) (isSymm_threeDiagForm 1 1 1)
    (isSymm_threeDiagForm (-1) 2 0) ⟨fun _ _ ↦ rfl⟩ hM₀_pos hD₀_nn
    (fun l hl ↦ by
      rcases Nat.eq_zero_of_le_zero hl with rfl
      norm_num [lam₀])
    (fun _ _ _ ↦ Submodule.mem_top)
    (fun _ _ ↦ forall_fin_two
      (forall_fin_two (fun _ ↦ by norm_num [μ]) (fun _ ↦ by norm_num [μ]))
      (forall_fin_two (fun h ↦ absurd h (by simp)) (fun _ ↦ by norm_num [μ])))
    (fun l₁ hl₁ l₂ hl₂ ↦ by
      rcases Nat.eq_zero_of_le_zero hl₁ with rfl
      rcases Nat.eq_zero_of_le_zero hl₂ with rfl
      exact forall_fin_two
        (forall_fin_two (by simp [M₀, unitThreeForm, b]) (by simp [M₀, unitThreeForm, b]))
        (forall_fin_two (by simp [M₀, unitThreeForm, b]) (by simp [M₀, unitThreeForm, b])))
    (fun l hl ↦ by
      rcases Nat.eq_zero_of_le_zero hl with rfl
      exact forall_fin_two (fun v _ ↦ by simp [D₀, M₀, unitThreeForm, b, lam₀])
        (fun v _ ↦ by simp [D₀, M₀, unitThreeForm, b, lam₀]))
    (fun l hl ↦ by
      rcases Nat.eq_zero_of_le_zero hl with rfl
      exact forall_fin_two (forall_fin_two (by simp [D₁, b, μ]) (by simp [D₁, b, μ]))
        (forall_fin_two (by simp [D₁, b, μ]) (by simp [D₁, b, μ])))
    (fun z _ hz ↦ by
      have hz0 : z 0 = 0 := by simpa [M₀, unitThreeForm, b] using hz 0 le_rfl 0
      have hz1 : z 1 = 0 := by simpa [M₀, unitThreeForm, b] using hz 0 le_rfl 1
      change (if (1 : ℕ) = 0 then (1 : ℝ) else 4) *
          (1 * z 0 * z 0 + 1 * z 1 * z 1 + 1 * z 2 * z 2) ≤
        1 * z 0 * z 0 + 1 * z 1 * z 1 + 4 * z 2 * z 2
      rw [hz0, hz1]
      simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, zero_add]
      linarith)
    (by norm_num) (by norm_num)
    (fun ε _ _ u _ ↦ by
      simp only [LinearMap.zero_apply, mul_zero, add_zero, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (hM₀_pos.isNonnegOn u Submodule.mem_top))
    (fun ε _ _ u _ ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (hD₀_nn u Submodule.mem_top))
    (fun _ _ _ _ ↦ by
      simp only [LinearMap.zero_apply, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    hD₁_cs
  refine ⟨ε₀, hε₀, K, hK, fun ε hε ↦ ?_⟩
  obtain ⟨hblk, htl⟩ := hall ε hε
  refine ⟨fun j ↦ by simpa [blockOffset_zero, D₀, D₁, M₀, lam₀, μ] using hblk 0 le_rfl j, ?_⟩
  have hdim : Module.finrank ℝ (⊤ : Submodule ℝ (Fin 3 → ℝ)) = 3 := by
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hne : (D₀.courantFischerSet M₀ ⊤ 2).Nonempty :=
    ⟨D₀.subspaceRayleighSup M₀ ⊤, ⊤, ⟨le_rfl, inferInstance, hdim⟩, rfl⟩
  have hoff : blockOffset (fun _ ↦ 2) 1 ≤ 2 := by rw [blockOffset_succ, blockOffset_zero]
  simpa [D₀, D₁, M₀, lam₀] using htl 2 hoff hne
end ConcreteThreeWitness
end TauCeti.Manifold
end
